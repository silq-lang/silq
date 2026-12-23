// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

import util.path;
import util.optparse;
import util.terminal;
import std.array, std.string, std.algorithm, std.conv, std.traits;
import util, util.io;
import ast.lexer, ast.parser, ast.expression, ast.declaration, ast.error, help;
import astopt;
import options, ast.scope_, ast.modules, ast.summarize;
import hqir=hqir;
import lsp=lsp;

extern(C) __gshared string[] rt_options=["gcopt=cleanup:none minPoolSize:64"]; // skip gc at program exit; large pools: fewer collections

static this(){
	version(WASI) enum exeDir="/"; // (an executable has no path there: who runs it can provide the library as `/library`)
	else auto exeDir=dirName(file.thisExePath);
	astopt.importPath ~= buildPath(exeDir,"library");
	static if(language==psi) astopt.importPath ~= buildPath(exeDir,"..","..","..","..","ras","psi","library"); // TODO: remove
}

class Backend {
	abstract int run(FunctionDef fun, MapSX!(string,FunctionDef) functions, ErrorHandler err);
}

scope class SummarizeBackend: Backend {
	string[] entries;

	override int run(FunctionDef fun, MapSX!(string,FunctionDef) functions, ErrorHandler err) {
		try{
			foreach(fd;functions)
				writefln(getSummary(fd,entries).join(","));
		}catch(Exception e){
			stderr.writeln("error: ",e.msg);
			return 1;
		}
		return 0;
	}
}

scope class QSimBackend: Backend {
	ulong numRuns = 1;

	override int run(FunctionDef fun, MapSX!(string,FunctionDef) functions, ErrorHandler err) {
		import qsim, std.json;
		if(!fun){
			auto pfun = functions.getPtr("main");
			if(!pfun) return 0;
			fun=*pfun;
		}
		auto be=new QSim(fun.loc.source.name);
		foreach(i;0..numRuns){
			QState qstate;
			auto error=be.run(fun,err,qstate);
			final switch(opt.printFormat){
				case PrintFormat.pretty:
					if("`value" in qstate.vars)
						writeln(qstate.formatQValue(qstate.vars["`value"],fun.ftype?fun.ftype.cod:null));
					if(opt.projectForget){
						auto total=qstate.totalProb();
						if(total>zeroThreshold)
							writefln("Pr[error] = %f",1.0L-total);
					}
					break;
				case PrintFormat.jsonStream:
					auto event=error is null?qstate.toJSON():JSONValue(["event": "error", "message": error]);
					writeln(event.toString());
					break;
			}
		}
		return !!err.nerrors;
	}
}

scope class HQIRBackend: Backend {
	hqir.Options opt;
	File outFile;
	bool outClose;
	string compileFunc;

	this() {
		this.outFile = stdout;
		this.outClose = false;
	}

	override int run(FunctionDef fun, MapSX!(string,FunctionDef) functions, ErrorHandler err) {
		auto be = new hqir.Writer(outFile, opt);
		if(!fun){
			auto pfun = functions.getPtr(compileFunc);
			if(pfun) fun = *pfun;
		}
		if(fun){
			be.dump([fun]);
		}else{
			be.dump(functions.byValue().array);
		}
		return !!err.nerrors;
	}

	~this() {
		if(outClose) {
			outFile.close();
		}
	}
}

int run(Backend backend, string path, ErrorHandler err){
	path = getActualPath(path);
	if(!path.startsWith("/dev/")){
		auto ext = path.extension;
		if(ext != (language==astopt.silq?".slq":".psi")){ // TODO: support only language==silq
			stderr.writeln(path~": unrecognized extension: "~ext);
			return 1;
		}
	}
	TopScope sc=null;
	Expression[] exprs;
	if(auto r=importModule(path,err,exprs,sc,Location.init))
		return r;
	assert(!!sc);
	return run(backend, exprs, sc);
}

int importModuleFromPath(string path, Scope sc, Location loc){
	auto ctsc=cast(TopScope)sc;
	if(!ctsc){
		sc.error("nested imports not supported", loc);
		return 1;
	}
	Expression[] exprs;
	TopScope tsc;
	if(importModule(path,sc.handler,exprs,tsc,loc))
		return 1;
	if(tsc) ctsc.import_(tsc);
	return 0;
}

int run(Backend backend, Expression[] exprs, Scope sc, FunctionDef fun=null){
	if(sc.handler.nerrors) return 1;
	MapSX!(string,FunctionDef) functions;
	foreach(expr;exprs){
		if(cast(ErrorExp)expr) continue;
		if(auto fd=cast(FunctionDef)expr){
			if(fd.name.name=="main")
				fd.isMain=true;
			functions[fd.name.name]=fd;
		}else if(!cast(Declaration)expr&&!cast(DefineExp)expr&&!cast(CommaExp)expr)
			sc.error("top level expression must be declaration",expr.loc);
	}
	if(opt.check){
		foreach(expr;exprs){
			if(auto fd=cast(FunctionDef)expr){
				import ast.checker:checkFunction;
				checkFunction(fd);
			}
		}
	}
	// TODO: add some backends
	if(sc.handler.nerrors) return 1;
	if(!backend) return 0;
	return backend.run(fun, functions, sc.handler);
}

int main_(string[] args){
	Backend backend = null;
	Source runExp = null, runOn = null, runOnEach = null;
	bool useStdin = false;
	bool languageServer = false;
	string stdinFilename = "stdin";
	scope auto qsimBackend = new QSimBackend();
	scope auto summarizeBackend = new SummarizeBackend();
	scope auto hqirBackend = new HQIRBackend();

	string jsonOut = null;

	int r = OptParser()
		.add!("help")(() {
			stderr.writeln(help.help);
			return 1;
		})
		.add!("noboundscheck")(() {
			stderr.writeln("warning: --noboundscheck is deprecated and has no effect");
			return 0;
		})
		.add!("trace")((bool v) {
			opt.trace = v;
			return 0;
		})
		.add!("dump-reverse")((bool v) {
			astopt.dumpReverse = v;
			return 0;
		})
		.add!("dump-loops")((bool v) {
			astopt.dumpLoops = v;
			return 0;
		})
		.addOptional!("error-json", 'j')((string path) {
			if(path is null) {
				jsonOut = "/dev/stderr";
			} else {
				jsonOut = path;
			}
			return 0;
		})
		.add!("repeat")((string arg) {
			backend = qsimBackend;
			if(arg) {
				qsimBackend.numRuns = to!ulong(arg);
			}
			return 0;
		})
		.addOptional!("run")((string arg) {
			backend = qsimBackend;
			if(arg) {
				arg ~= "\0\0\0\0";
				runExp = new Source(".cli", arg);
				runOn = runOnEach = null;
			}
			return 0;
		})
		.add!("run-on")((string arg) {
			backend = qsimBackend;
			arg ~= "\0\0\0\0";
			runOn = new Source(".cli", arg);
			runExp = runOnEach = null;
			return 0;
		})
		.add!("run-on-each")((string arg) {
			backend = qsimBackend;
			arg ~= "\0\0\0\0";
			runOnEach = new Source(".cli", arg);
			runExp = runOn = null;
			return 0;
		})
		.add!("stdin")((bool v) {
			useStdin = true;
			return 0;
		})
		.add!("lsp")((bool v) {
			languageServer = v;
			return 0;
		})
		// Accepted and ignored. It is the conventional flag for "speak LSP over
		// stdin/stdout", and standard clients append it unprompted: VSCode's
		// vscode-languageclient adds it whenever its transport is stdio, and then
		// the server exits with "unknown option --stdio" before saying a word.
		// Since that is the only transport `--lsp` offers, there is nothing to
		// select and nothing to reject.
		.add!("stdio")((bool v) {
			return 0;
		})
		.add!("stdin-as")((string v) {
			useStdin = true;
			stdinFilename = v;
			return 0;
		})
		.add!("inference-limit")((string v) {
			astopt.inferenceLimit = to!int(v);
			return 0;
		})
		.add!("unsafe-capture-const")((bool v) {
			astopt.allowUnsafeCaptureConst = v;
			return 0;
		})
		.add!("remove-loops")((bool v) {
			astopt.removeLoops = v;
			return 0;
		})
		.add!("split-components")((bool v) {
			astopt.splitComponents = v;
			return 0;
		})
		.add!("arithmetic-default")(() {
			astopt.arithmetic = astopt.Arithmetic.default_;
			return 0;
		})
		.add!("arithmetic-mbu")(() {
			astopt.arithmetic = astopt.Arithmetic.mbu;
			return 0;
		})
		.add!("arithmetic-no-mbu")(() {
			astopt.arithmetic = astopt.Arithmetic.noMbu;
			return 0;
		})
		.add!("check")((bool v) {
			opt.check = v;
			return 0;
		})
		.add!("project-forget")((bool v) {
			opt.projectForget = v;
			return 0;
		})
		.addOptional!("compile")((string arg) {
			backend = hqirBackend;
			hqirBackend.compileFunc = arg;
			astopt.removeLoops = true;
			return 0;
		})
		.add!("output", 'o')((string arg) {
			if(hqirBackend.outClose) {
				hqirBackend.outFile.close();
			}
			if(arg == "-") {
				hqirBackend.outFile = stdout;
				hqirBackend.outClose = false;
			} else if(arg.startsWith("/dev/fd/")) {
				// Don't bother reopening; reuse the file descriptor instead.
				int fd = to!int(arg["/dev/fd/".length..$]);
				hqirBackend.outFile.fdopen(fd, "w");
				hqirBackend.outClose = true;
			} else {
				hqirBackend.outFile.open(arg, "w");
				hqirBackend.outClose = true;
			}
			return 0;
		})
		.add!("summarize")((string arg) {
			import std.regex: regex, match;
			auto r=regex(r"^\[(([-a-z])*,)*([-a-z])*,?\]$");
			if(match(arg,r)){
				arg=arg[1..$-1];
				if(arg.endsWith(",")) arg=arg[0..$-1];
				summarizeBackend.entries=arg.split(',');
			}else{
				stderr.writeln("error: summary specification needs to be of format [key1,key2,...]");
				return 1;
			}
			return 0;
		})
		.add!("seed")((string arg) {
			import std.random;
			try{
				rndGen.seed(to!uint(arg));
			}catch(Exception){
				stderr.writeln("error: random seed must be 32-bit unsigned integer");
				return 1;
			}
			return 0;
		})
		.add!("fmt")((string arg) {
			auto args=arg.split("-");
			bool success=true;
			foreach(a;args){
				bool ok=false;
				try{ opt.style=to!Style(a); ok=true; }catch(Exception){}
				try{ opt.amplitudeFormat=to!AmplitudeFormat(a); ok=true; }catch(Exception){}
				if(!ok){ stderr.writeln("error: unknown formatting option `",a,"`"); }
				success&=ok;
			}
			return !success;
		})
		.add!("style")((string arg) {
			try{
				opt.style=to!Style(arg);
				return 0;
			}catch(Exception){
				stderr.writeln("error: unknown quantum state style `",arg,"` (valid options are: ",[EnumMembers!Style].map!text.join(" | "),")");
				return 1;
			}
		})
		.add!("coords")((string arg) {
			try{
				opt.amplitudeFormat=to!AmplitudeFormat(arg);
				return 0;
			}catch(Exception){
				stderr.writeln("error: unknown amplitude format `",arg,"` (valid options are: ",[EnumMembers!AmplitudeFormat].map!text.join(" | "),")");
				return 1;
			}
		})
		.add!("print-format")((string arg) {
			switch(arg){
				case "pretty": opt.printFormat=PrintFormat.pretty; return 0;
				case "json-stream": opt.printFormat=PrintFormat.jsonStream; return 0;
				default:
					stderr.writeln("error: unknown print format `",arg,"` (valid options are: pretty | json-stream)");
					return 1;
			}
		})
		.addOptional!("top")((string arg) {
			if(arg.length){
				try opt.topk=to!size_t(arg);
				catch(Exception){
					stderr.writeln("error: k for top-k must be integer in range 0..2^",size_t.sizeof*8,);
					return 1;
				}
			}else opt.topk=size_t.max;
			opt.top=true;
			return 0;
		}).parse(args);
	if(r) return r;

	// --summarize, if not empty, overrides any other backend choice.
	if(summarizeBackend.entries) {
		backend = summarizeBackend;
	}

	try{
		args.popFront();
		// The language server owns its own error handling (it collects
		// diagnostics per document instead of printing them), so it takes over
		// before the one-shot error handler below is chosen.
		if(languageServer) return lsp.runLanguageServer();
		ErrorHandler err;
		File errFile;
		if(!jsonOut) {
			if(isATTy(stderr)){
				err = new FormattingErrorHandler();
			} else {
				err = new VerboseErrorHandler();
			}
		} else if(jsonOut == "-") {
			err = new JSONErrorHandler(stdout, false);
		} else if(jsonOut == "/dev/stderr") {
			err = new JSONErrorHandler();
		} else {
			err = new JSONErrorHandler(File(jsonOut, "w"), true);
		}
		scope(exit) err.finalize();

		FunctionDef toRun = null;
		void runFromBody(CompoundExp body_, Location loc){
			auto name = new Identifier(Id.s!"`main");
			toRun = new FunctionDef(name,[],true,null,body_);
			toRun.loc = loc;
		}
		void runFromExp(Expression exp){
			import ast.semantic_:makeLambdaBody;
			auto body_ = makeLambdaBody(exp, exp.loc);
			runFromBody(body_, exp.loc);
		}
		if(runExp) {
			auto exp = parseExpression(runExp, err);
			runFromExp(exp);
		} else if(runOn) {
			auto arg = parseExpression(runOn, err);
			auto mn = new Identifier(Id.s!"main");
			mn.loc = arg.loc;
			auto ce = new CallExp(mn, arg, false, false);
			ce.loc = arg.loc;
			runFromExp(ce);
		} else if(runOnEach) {
			auto arg = parseExpression(runOnEach, err);
			auto id = new Identifier(Id.s!"args");
			id.loc = arg.loc;
			auto def = new DefineExp(id, arg);
			def.loc = arg.loc;
			Expression[] s;
			auto scaffolding = new Source("`--run-on-each=` scaffolding", "{\nn := args.length;\nresults := ();\nfor i in 0..n {\n	(arg,) ~ args := args;\n	results ~= (main(arg),);\n}\n() := args;\nreturn results;\n}\0\0\0\0");
			auto body_ = parseCompoundExp(scaffolding, err);
			body_.s = def ~ body_.s;
			runFromBody(body_, arg.loc);
		}
		if(toRun) {
			auto sc = new TopScope(".cli",err);
			sc.import_(getPreludeScope(err, toRun.loc));
			foreach(path; args) {
				r = importModuleFromPath(path, sc, toRun.loc);
				if(r) return r;
			}
			import ast.semantic_:semantic;
			auto exprs = semantic([cast(Expression)toRun], sc);
			run(backend, exprs, sc, toRun);
		} else {
			if(args.length+useStdin == 0) {
				stderr.writeln("error: no input files");
				return 1;
			}else if(backend is qsimBackend && args.length+useStdin > 1) {
				stderr.writeln("error: can only run one file at a time");
				return 1;
			}
			if(useStdin) {
				ubyte[] data;
				foreach(ubyte[] chunk;chunks(stdin,4096))
					data~=chunk;
				data~=[0,0,0,0];
				auto source = new Source(stdinFilename, cast(string)data);
				//auto source = new Source("stdin", text(stdin.byLine.joiner("\n"),"\0\0\0\0")); // TODO: why does this not work?
				auto sc=new TopScope(stdinFilename==""?".stdin":moduleName(stdinFilename),err);
				Expression[] exprs;
				r=importModule(source,err,exprs,sc,Location.init);
				if(r) return r;
				r=run(backend, exprs, sc);
				if(r) return r;
			}
			foreach(x; args) {
				r = run(backend, x, err);
				if(r) return r;
			}
		}
		return 0;
	}catch(Throwable e){
		stderr.writeln(e.toString());
		import core.stdc.signal:SIGABRT;
		return 128+SIGABRT;
	}
}

version(Emscripten){
	extern(C) int main(int argc, char** argv){
		import core.runtime : rt_init, rt_term;
		if(!rt_init()) return 1;
		//scope(exit) rt_term(); // crashes
		import core.memory; GC.disable();
		import std.range, core.stdc.string;
		auto args=iota(argc).map!(i=>argv[i][0..strlen(argv[i])].text).array;
		return main_(args);
	}
}else int main(string[] args)=>main_(args);
