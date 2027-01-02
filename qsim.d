import std.conv: text, to;
import std.format: format;
import std.string: split;
import std.algorithm, std.range;
import std.array: array;
import std.range: iota, repeat, walkLength;
import util.range: zip;
import std.string: startsWith,join;
import util.tuple: q=tuple,Q=Tuple;
import std.exception: enforce;
import core.lifetime: emplace;

import options;
import astopt;
import util.hashtable,util;
import util.maybe:Maybe,just,none;
import ast.expression,ast.declaration,ast.type;
import ast.lexer,ast.semantic_,ast.reverse,ast.scope_,ast.error;
import util, util.io;

import std.random;
import std.complex;
import std.json;
import util.math;

private{
	size_t stackSegmentBase=0; // address near the start of the current stack segment (0: not yet known)
	size_t stackSegmentBudget=0; // number of bytes of the current segment calls may use
	enum fiberStackSize=size_t(64)<<20;
	// runs `dg`, on a new fiber if the current stack segment is filling up
	void runWithStack(scope void delegate() dg){
		version(WebAssembly) return dg();
		else{
			static size_t currentStackAddress(){
				int local;
				return cast(size_t)&local;
			}
			static size_t mainStackBudget(){
				version(Posix){
					import core.sys.posix.sys.resource:rlimit,getrlimit,RLIMIT_STACK,RLIM_INFINITY;
					rlimit rl;
					if(getrlimit(RLIMIT_STACK,&rl)==0&&rl.rlim_cur!=RLIM_INFINITY) return cast(size_t)rl.rlim_cur/4;
				}
				return size_t(2)<<20;
			}
			auto sp=currentStackAddress();
			if(!stackSegmentBase){
				stackSegmentBase=sp;
				stackSegmentBudget=mainStackBudget();
			}
			auto used=stackSegmentBase>sp?stackSegmentBase-sp:sp-stackSegmentBase;
			if(used<stackSegmentBudget) return dg();
			import core.thread:Fiber;
			auto oldBase=stackSegmentBase,oldBudget=stackSegmentBudget;
			stackSegmentBase=0;
			scope(exit){
				stackSegmentBase=oldBase;
				stackSegmentBudget=oldBudget;
			}
			auto fiber=new Fiber((){
					stackSegmentBase=currentStackAddress();
					stackSegmentBudget=fiberStackSize/4*3;
					dg();
				},fiberStackSize);
			scope(exit) destroy(fiber); // release the fiber's stack
			fiber.call();
		}
	}
}

struct FrameInfo {
	FunctionDef fd;
	Location loc; // location within caller, not `fd`
}

class LocalizedException: Exception{
	Location loc;
	FrameInfo[] stackTrace;
	this(Exception e,Location loc){
		super(e.msg,e.file,e.line,e);
		this.loc=loc;
	}
}
Exception localizedException(Exception e,Location loc){
	if(cast(LocalizedException)e||!loc.line) return e; // (the latter in an expression without a location, e.g., the length `x.length sub 1` of `x[1..x.length]` in an inferred type: at the expression around it)
	return new LocalizedException(e,loc);
}
version=LOCALIZE;
version(LOCALIZE){}else pragma(msg,"NOTE: error messages not formatted");

class QSim{
	this(string sourceFile){
		this.sourceFile=sourceFile;
	}
	/// Returns null or error message, final state in `ret`.
	string run(FunctionDef def,ErrorHandler err,out QState ret){
		ret=QState.empty();
		if(!def.params.all!(p=>p.vtype&&p.vtype==unit)){ // (parameters of type `𝟙` have only one argument, e.g., that of a `lifted` main function without parameters, see `ast.parser.liftParameters`)
			auto error="use `--run-on=args` or `--run-on-each=[args_1,...,args_n]` to run main function with parameters";
			err.run_error(error,def.loc);
			return error;
		}
		/+MapX!(string,DExpr) fields;
		foreach(i,a;def.params) fields[a.getName]=dVar(a.getName);
		DExpr init=dRecord(fields);+/
		auto init=QState.unit();
		foreach(p;def.params) init.passParameter(p.getName,p.isConst,QState.makeTuple(unit,[]));
		auto interpreter=Interpreter!QState(def,def.body_,init,false);
		try{
			interpreter.runFun(ret);
		}catch(LocalizedException ex){
			Location loc = ex.loc;
			size_t i=0;
			// Suppress stack frames in prelude
			while(i<ex.stackTrace.length && ex.stackTrace[i].fd.boolAttribute(Id.s!"artificial")) {
				loc=ex.stackTrace[i].loc;
				i++;
			}
			err.run_error(ex.msg,loc);
			for(;i<ex.stackTrace.length;i++){
				err.note("called from here",ex.stackTrace[i].loc);
			}
			ret=QState.empty();
			return ex.msg;
		}
		if(ret.nothingLeft) ret=QState.empty();
		assert(!!def.ftype);
		return null;
	}
private:
	string sourceFile;
}

private alias FormattingOptions=QState.Value.FormattingOptions;
private alias FormattingType=QState.Value.FormattingOptions.FormattingType;

Q!(QState.Σ,QState.C)[] sortedByValue(QState qs, QState.Value value){
	Q!(QState.Value,Q!(QState.Σ,QState.C))[] keyed;
	keyed.reserve(qs.state.length);
	foreach(k,v;qs.state) keyed~=q(value.classicalValue(k),q(k,v));
	typeof(keyed[0])*[] order;
	order.reserve(keyed.length);
	foreach(ref k;keyed) order~=&k;
	order.sort!((a,b)=>(*a)[0].classicalCompare!"<"((*b)[0]));
	return order.map!(k=>(*k)[1]).array;
}

string formatQValue(QState qs, QState.Value value, Expression view=null){ // (`view`: the static type of the value, see `toStringImpl`)
	if(value.isClassical())
		return value.toStringImpl(FormattingOptions.init,view);
	if(!qs.state.length)
		return "0";
	string padLeft(string s, size_t width){
		if(s.length>=width) return s;
		return repeat(' ',width-s.length).text~s;
	}
	string padRight(string s, size_t width){
		if(s.length>=width) return s;
		return s~repeat(' ',width-s.length).text;
	}
	QState.R argNorm(QState.R a){
		if(a<=-PI) a+=2*PI;
		else if(a>PI) a-=2*PI;
		return a;
	}
	bool argClose(QState.R a, QState.R b, QState.R tol = 1e-6){
		auto diff=argNorm(a-b);
		return abs(diff)<tol||abs(diff-2*PI)<tol;
	}
	auto state=qs.sortedByValue(value);
	bool truncated=false;
	auto origState=state;
	if(opt.top){
		state.sort!((kv0,kv1)=>abs(kv0[1])>abs(kv1[1]),SwapStrategy.stable);
		if(opt.topk<state.length){
			state=state[0..opt.topk];
			truncated=true;
		}
	}
	// TODO: sort the basis vectors
	if(opt.amplitudeFormat==AmplitudeFormat.polar){
		static struct Term{
			string lead;
			string magnitude;
			string angle;
			string basis;
		}
		Term[] terms;
		terms.reserve(qs.state.length);
		bool first=true;
		QState.R arg0=0.0;
		QState.R maxAbs=0.0;
		foreach(k,v;origState.map!(x=>x)){
			auto a=abs(v);
			if(a>maxAbs) maxAbs=a;
			if (first){
				//arg0=arg(v);
				first=false;
			}
		}
		QState.R arg1=argNorm(arg0+PI);
		bool anyArg=false;
		foreach(k,v;origState.map!(x=>x)){
			QState.R θ=arg(v);
			if(!(argClose(arg0,θ)||argClose(arg1,θ))){
				anyArg=true;
				break;
			}
		}
		if(anyArg) arg0=0.0;
		QState.R maxAbsSq=maxAbs*maxAbs;
		int exp=0;
		QState.R expScale=1.0;
		auto expSuffix="";
		if(maxAbsSq>0.0){
			exp=cast(int)floor(-log10(maxAbsSq));
			if(exp>0){
				expScale=pow(10.0,exp);
				expSuffix=format("e-%s",exp);
			}
		}
		bool isFirst=true;
		foreach(k,v;state.map!(x=>x)){
			QState.R r=abs(v);
			QState.R θ=arg(v);
			//QState.R valArg=argNorm(θ-arg0);
			QState.R valArg=argNorm(θ);
			bool valSign;
			if(valArg>PI/2+1e-15){
				valSign=true;
				valArg-=PI;
			}else if(valArg<=-PI/2+1e-15){
				valSign=true;
				valArg+=PI;
			}else{
				valSign=false;
			}
			if(!anyArg&&abs(valArg)<1e-5) valArg=0;
			auto lead=valSign?"-":(isFirst?" ":"+");
			QState.R scaledProb=(r*r)*expScale;
			auto magnitude=format("√%.07f%s",scaledProb,expSuffix);
			auto angle=anyArg?format("%.7f",valArg):"";
			auto basisStr=value.classicalValue(k).toBasisStringImpl(view);
			terms~=Term(lead,magnitude,angle,basisStr);
			isFirst=false;
		}
		if(opt.style==Style.compact){
			auto result="";
			foreach(i,t;terms){
				if(i!=0||t.lead!=" ") result~=t.lead;
				if(t.angle.length) result~="(";
				auto m=t.magnitude;
				result~=m;
				if(t.angle.length){
					result~="∠"~t.angle;
					result~=")";
				}
				result~="·"~t.basis;
			}
			return result.length?truncated?result~"+⋯":result:truncated?"⋯":"0";
		}else{
			struct Row{string c1;string c2;string c3;}
			Row[] rows;
			rows.reserve(terms.length);
			foreach(t;terms)
				rows~=Row(t.lead~t.magnitude,t.angle," · "~t.basis);
			size_t w1=0,w2=0,w3=0;
			foreach(r;rows){
				if(r.c1.length>w1) w1=r.c1.length;
				if(r.c2.length>w2) w2=r.c2.length;
				if(r.c3.length>w3) w3=r.c3.length;
			}
			auto result="";
			foreach(i,r;rows){
				result~=padLeft(r.c1,w1);
				if(w2>0) result~="∠"~padLeft(r.c2,w2);
				result~=padRight(r.c3,w3);
				if(i+1<rows.length) result~="\n";
			}
			if(truncated){
				if(result.length) result~="\n+⋯";
				else result="⋯";
			}
			return result;
		}
	}
	if(opt.style==Style.compact){
		string result;
		foreach(k,v;state.map!(x=>x)){
			if(result.length) result~="+";
			auto basisStr=value.classicalValue(k).toBasisStringImpl(view);
			result~=text("(", v, ")·",basisStr);
		}
		return result.length?truncated?result~"+⋯":result:truncated?"⋯":"";
	}else{
		struct Row{string c1,c3;}
		Row[] rows;
		rows.reserve(qs.state.length);
		bool isFirst=true;
		foreach(k,v;state.map!(x=>x)){
			auto lead=isFirst?" ":"+";
			auto c1=text(lead,"(",v,")");
			auto basisStr=value.classicalValue(k).toBasisStringImpl(view);
			auto c3=" · "~basisStr;
			rows~=Row(c1, c3);
			isFirst=false;
		}
		size_t w1=0,w3=0;
		foreach(r;rows){
			if(r.c1.length>w1) w1=r.c1.length;
			if(r.c3.length>w3) w3=r.c3.length;
		}
		string result;
		foreach(i,r;rows){
			result~=padLeft(r.c1, w1)~padRight(r.c3, w3);
			if(i+1<rows.length) result~="\n";
		}
		if(truncated){
			if(result.length) result~="\n+⋯";
			else result="⋯";
		}
		return result;
	}
}

ptrdiff_t smallValue(ℤ value){
	if(ptrdiff_t.min<=value&&value<=ptrdiff_t.max) return to!ptrdiff_t(value);
	enforce(0,"value too large");
	assert(0);
}

enum zeroThreshold=1e-15; // TODO: make configurable
bool isToplevelClassical(Expression ty)in{
	assert(!!ty);
}do{
	return ty.isClassical()||cast(TupleTy)ty||cast(ArrayTy)ty||cast(VectorTy)ty||cast(ContextTy)ty||cast(ProductTy)ty||cast(UnionTy)ty;
}

void hadamardUnitary(alias add,QState)(QState.Value x){
	alias C=QState.C;
	enforce(x.tag==QState.Value.Tag.bval,"bad input for H");
	enum norm=C(sqrt(1.0/2.0));
	if(!x.bval){ add(x,norm); add(x.eqZ,norm); }
	else{    add(x.eqZ,norm);    add(x,-norm); }
}
void xUnitary(alias add,QState)(QState.Value x){
	alias C=QState.C;
	enforce(x.tag==QState.Value.Tag.bval,"bad input for X");
	add(x.eqZ,C(1.0));
}
void yUnitary(alias add,QState)(QState.Value x){
	alias C=QState.C;
	enforce(x.tag==QState.Value.Tag.bval,"bad input for Y");
	add(x.eqZ,C(0.0,x.eqZImpl?1.0:-1.0));
}
void zUnitary(alias add,QState)(QState.Value x){
	alias C=QState.C;
	enforce(x.tag==QState.Value.Tag.bval,"bad input for Z");
	add(x,C(x.eqZImpl?1.0:-1.0));
}
// (string mixin as workaround for DMD compiler bug)
enum rotUnitary(string D)=mixin(X!q{
	void r@(D)Unitary(alias add,QState)(QState.Value x,QState.R φ){
		alias C=QState.C;
		enforce(x.tag==QState.Value.Tag.bval,"bad input for rot@(D)");
		add(x,C(cos(0.5*φ),0.0));
		@(lowerf(D))Unitary!((k,v)=>add(k,C(0.0,-sin(0.5*φ))*v))(x);
	}
});
mixin(rotUnitary!"X");
mixin(rotUnitary!"Y");
mixin(rotUnitary!"Z");

Expression simConcatType(Expression t1,Expression t2){
	if(auto r=concatType(t1,t2)) return r;
	// TODO: fix
	if(auto tpl1=cast(TupleTy)t1) return t2;
	return t1;
}




struct QState{
	MapX!(Σ,C) state;
	Record vars;
	QVar[] popFrameCleanup;
	bool unreachable=false;
	size_t ghostDepth=0; // (the number of branches around the code whose control has amplitude zero: it runs with copies of the basis states before the branch, which the merge with the other branch discards, so that its classical code computes its values)
	bool nothingLeft=false; // (with `--project-forget`: a `forget` failed for all basis states, and the code after it runs with copies of them, see `Interpreter.project`)
	@property bool ghost(){ return ghostDepth>0; }

	static Value dupValue(Value v){
		if(!v.type) return Value.init;
		auto tt=v.tag;
		if(tt==QState.Value.Tag.array_) v.array_=dupValue(v.array_);
		if(tt==QState.Value.Tag.record) v.record=dupValue(v.record);
		if(tt==QState.Value.Tag.quval) v.quval=dupValue(v.quval);
		return v;
	}
	static Value[] dupValue(QState.Value[] r){
		r=r.dup;
		foreach(ref v;r) v=dupValue(v);
		return r;
	}
	static Record dupValue(Record r){
		r=r.dup;
		foreach(k,ref v;r) v=dupValue(v);
		return r;
	}
	static QVal dupValue(QVal v){
		return v.dealias();
	}
	string toString(int skipFrames=0){
		FormattingOptions opt={type: FormattingType.dump};
		string r="/────────\nQUANTUM STATE\n";
		Q!(string,Σ.Sortable)[] vk;
		if(!nothingLeft) foreach(k,v;state)
			vk~=q(text("(",v,")·"),k.toSortable());
		sort!"a[1]<b[1]"(vk);
		if(vk.length){
			auto maxlen=vk.map!(x=>x[0].displayWidth).reduce!max;
			foreach(ref t;vk) t[0]=text(' '.repeat(maxlen-t[0].displayWidth),t[0]);
		}
		bool first=true;
		foreach(t;vk){
			if(first){
				first=false;
				if(state.length>1) r~=" ";
			}else r~="\n+";
			r~=text(t[0],t[1].toStringImpl(opt));
		}
		r~="\n\nVARIABLES\n";
		alias Mapping=Q!(string,Value);
		Mapping[] mappings;
		Record nvars=vars;
		foreach(i;0..skipFrames){
			if("`parent" in nvars){
				auto frame=vars["`parent"];
				if(frame.tag!=Value.Tag.record) break;
				nvars=frame.record;
			}
		}
		foreach(var,val;nvars) mappings~=q(var,val);
		bool special(string name){
			return name.length&&name[0]=='`';
		}
		bool compare(Mapping a,Mapping b){
			return q(special(a[0]),a[0])<q(special(b[0]),b[0]);
		}
		sort!compare(mappings);
		foreach(i,t;mappings){
			if(i&&special(t[0])&&!special(mappings[i-1][0]))
				r~="\n";
			r~=text(t[0]," ↦ ",t[1].toStringImpl(opt),"\n");
		}
		r~="────────/";
		return r;
	}

	void dump(int skipFrames){
		writeln(toString(skipFrames));
	}

	QState dup(){
		return QState(state.dup,dupValue(vars),popFrameCleanup,unreachable,ghostDepth,nothingLeft);
	}
	void copyNonState(ref QState rhs){
		this.tupleof[1..$]=rhs.tupleof[1..$];
	}
	void add(Σ k,C v){
		state.alter!((old){
			auto nv=(old?old.get:C(0))+v;
			return abs(nv)<=zeroThreshold?none!C:just(nv);
		})(k);
	}
	void prepareMerge(ref Value to,ref Value from,ref QState qstateFrom){
		if(!to.type) return;
		if(to.type!=from.type){
			if(auto join=joinTypes(to.type,from.type)){
				if(to.type!=join) to=to.consumeOnRead().convertTo(join).toVar(this,false);
				if(from.type!=join) from=from.consumeOnRead().convertTo(join).toVar(qstateFrom,false);
			}
		}
		auto tag=to.tag;
		enforce(tag==from.tag,"value type mismatch on merge");
		final switch(tag){
			case Value.Tag.array_:
				enforce(to.array_.length==from.array_.length,"encountered quantum-dependent tuple length");
				foreach(i;0..to.array_.length)
					prepareMerge(to.array_[i],from.array_[i],qstateFrom);
				break;
			case Value.Tag.record:
				foreach(k,ref v;to.record)
					prepareMerge(v,from.record[k],qstateFrom);
				break;
			case Value.Tag.quval:
				break;
			case Value.Tag.closure:
				break;
			case Value.Tag.cval,Value.Tag.fval,Value.Tag.qval,Value.Tag.zval,Value.Tag.uintval,Value.Tag.intval,Value.Tag.zmodval,Value.Tag.bval:
				if(!ghost&&to!=from) if(auto type=to.type.getQuantum()){ // (values with a quantum type that are classical in both branches, but differ, e.g., the first components of `if q then (z+1,w) else (z+2,w)` for a parameter `z:uint[2]` whose argument is `2:!uint[2]`)
					to=to.convertTo(type).toVar(this,false);
					from=from.convertTo(type).toVar(qstateFrom,false);
				}
				break;
			case Value.Tag.tval:
				break;
		}
	}
	void updateRelabeling(ref MapSX!(Σ.Ref,Σ.Ref) relabeling,Value to,Value from){
		if(!to.type) return;
		auto tag=to.tag;
		enforce(tag==from.tag,text("value type mismatch on merge: `",to.type,"` vs. `",from.type,"`"));
		final switch(tag){
			case Value.Tag.array_:
				enforce(to.array_.length==from.array_.length,"encountered quantum-dependent tuple length");
				foreach(i;0..to.array_.length)
					updateRelabeling(relabeling,to.array_[i],from.array_[i]);
				break;
			case Value.Tag.record:
				foreach(k,v;to.record)
					updateRelabeling(relabeling,v,from.record[k]);
				break;
			case Value.Tag.quval:
				auto tquvar=cast(QVar)to.quval;
				auto fquvar=cast(QVar)from.quval;
				if(tquvar&&fquvar&&fquvar.ref_!=tquvar.ref_) relabeling[fquvar.ref_]=tquvar.ref_;
				break;
			case Value.Tag.closure:
				/+if(to.closure.context&&from.closure.context)
					updateRelabeling(relabeling,*to.closure.context,*from.closure.context);+/
				break;
			case Value.Tag.cval,Value.Tag.fval,Value.Tag.qval,Value.Tag.zval,Value.Tag.uintval,Value.Tag.intval,Value.Tag.zmodval,Value.Tag.bval,Value.Tag.tval:
				break;
		}
	}
	void opOpAssign(string op:"+")(QState r){
		if(r.unreachable) return;
		if(unreachable||state.length==0&&!ghost){ this=r; return; }
		if(r.ghostDepth>ghostDepth) return; // (quantum effects of ghost states are discarded)
		if(ghostDepth>r.ghostDepth){ this=r; return; }
		if(ghost){ // (both branches of a conditional in a ghost state, or nothing is left in the branch with the basis states)
			auto none=nothingLeft||r.nothingLeft;
			scope(exit) nothingLeft=none;
			if(!r.state.length) return;
			if(!state.length){ this=r; return; }
		}
		foreach(k,ref v;r.vars){
			if(k in vars) prepareMerge(vars[k],v,r);
			else vars[k]=v;
		}
		MapSX!(Σ.Ref,Σ.Ref) relabeling;
		foreach(k,ref v;r.vars){
			updateRelabeling(relabeling,vars[k],v);
		}
		foreach(k,v;r.state){
			k.relabel(relabeling);
			if(ghost&&k in state) continue; // (both states can be copies of the same one, e.g., after `if x { if y { return; } }` with `x=y=1`)
			add(k,v);
		}
	}
	// basis states are updated in place, so a ghost state gets its own copies
	static MapX!(Σ,C) ghostCopy(MapX!(Σ,C) state){
		MapX!(Σ,C) r;
		foreach(k,v;state) r[k.dup]=v;
		return r;
	}
	Q!(QState,QState) split(Value cond,bool quantumControl=false){
		QState then,othw;
		then.copyNonState(this);
		othw.copyNonState(this);
		othw.vars=dupValue(othw.vars);
		if(cond.isClassical()&&!quantumControl){
			if(cond.asBoolean) then=this;
			else othw=this;
			if(!then.state.length) then.unreachable=true;
			if(!othw.state.length) othw.unreachable=true;
		}else{
			foreach(k,v;state){
				bool value;
				if(ghost){ // (see `map`)
					try value=cond.classicalValue(k).asBoolean;
					catch(Exception) continue;
				}else value=cond.classicalValue(k).asBoolean;
				if(value) then.add(k,v);
				else othw.add(k,v);
			}
			// a branch whose control has amplitude zero is executed in a ghost state
			if(!then.state.length){ then.state=ghostCopy(state); then.ghostDepth++; }
			if(!othw.state.length){ othw.state=ghostCopy(state); othw.ghostDepth++; }
		}
		return q(then,othw);
	}
	QState project(Value cond){ // (the part of the state for which `cond` holds, see `--project-forget`)
		if(cond.isClassical()&&cond.asBoolean) return this;
		QState r;
		r.copyNonState(this);
		if(!cond.isClassical()) foreach(k,v;state) if(cond.classicalValue(k.dup()).asBoolean) r.add(k,v);
		return r;
	}
	R totalProb(){ return state.values.map!sqAbs.sum; }
	QState map(alias f,bool checkInterference=true,T...)(T args){
		QState new_;
		new_.copyNonState(this);
		foreach(k,v;state){
			Σ nk;
			if(ghost){ // (failures that depend on quantum values of a ghost state do not matter: drop the basis state)
				try nk=f(k,args);
				catch(Exception) continue;
			}else nk=f(k,args);
			static if(checkInterference){
				if(ghost){ new_.add(nk,v); continue; }
				if(opt.projectForget){ new_.state.alter!(old=>!old||abs(old.get)<abs(v)?just(v):old)(nk); continue; }
				bool fresh=true;
				new_.state.alter!((old){ fresh=!old; return fresh?just(v):old; })(nk);
				enforce(fresh,"bad forget"); // TODO: good error reporting, e.g. for forget
			}else new_.add(nk,v);
		}
		return new_;
	}
	version(EXTENDED_PRECISION){
		alias R=real;
		alias C=Complex!real;
	}else{
		alias R=double;
		alias C=Complex!double;
	}
	static R toR(T)(T x){ // (the nearest value of type `R` to an exact number, which conversions to `real` and then to `double` do not always give)
		static if(is(R==double)) return toDouble(x);
		else return toReal(x);
	}
	static abstract class QVal{
		override string toString(){ return text("_ (",typeid(this),")"); }
		abstract Value get(ref Σ);
		QVar dup(ref QState state,Value self){
			auto nref_=Σ.curRef++;
			state.assignTo(nref_,self);
			return new QVar(nref_);
		}
		void forget(ref QState state,Value rhs){ // (a computed value, e.g., a promoted classical value, has no variable: only the check)
			static Σ checkImpl(Σ σ,QVal self,Value rhs){
				auto lhs=self.get(σ);
				enforce(lhs.isRepresentedBy(rhs.classicalValue(σ)),"bad forget"); // TODO: better error reporting
				return σ;
			}
			state=state.map!checkImpl(this,rhs);
		}
		void forget(ref QState state){ }
		final void forgetConverted(ref QState state,Value value,Value rhs){ // (`this` is the value `value` in another type: `rhs` must be equal to it in that type, as the conversion back can lose information, e.g., of `2` for `x as uint[2]` with `x:𝔹`)
			static Σ checkImpl(Σ σ,QVal self,Value rhs){
				auto copy=σ.dup; // (reads can remove variables, see `QVar.consumeOnRead`)
				enforce(self.get(copy).isRepresentedBy(rhs.classicalValue(copy)),"bad forget");
				return σ;
			}
			state=state.map!checkImpl(this,rhs);
			value.forget(state,value.tag==Value.Tag.quval?rhs.convertTo(value.type):rhs);
		}
		QVal consumeOnRead(){
			return this;
		}
		Value toVar(ref QState state,Value self,bool cleanUp){
			auto r=state.makeQVar(self);
			if(cleanUp){
				auto var=cast(QVar)r.quval;
				assert(!!var);
				state.popFrameCleanup~=var;
			}
			return r;
		}
		QVal dealias(){
			enforce(0,text("QVal not committed before dealias: ",typeid(this)," ",this));
			assert(0);
		}
		void removeVar(ref Σ σ){}
		final Value applyUnitary(alias unitary,T...)(ref QState qs,Expression type,T controls){
			// TODO: get rid of code duplication
			QState nstate;
			nstate.copyNonState(qs);
			auto ref_=Σ.curRef++; // TODO: reuse reference of x if possible
			foreach(k,v;qs.state){
				void add(Value nk,C nv){
					auto σ=k.dup;
					σ.assign(ref_,nk);
					removeVar(σ);
					nstate.add(σ,nv*v);
				}
				unitary!(add,QState)(get(k),controls);
			}
			auto r=makeQuval(type,new QVar(ref_));
			qs=nstate;
			return r;
		}
		static Value applyUnitaryToClassical(alias unitary,T...)(ref QState qs,Value value,Expression type,T controls){
			// TODO: get rid of code duplication
			QState nstate;
			nstate.copyNonState(qs);
			auto ref_=Σ.curRef++; // TODO: reuse reference of x if possible
			foreach(k,v;qs.state){
				void add(Value nk,C nv){
					auto σ=k.dup;
					σ.assign(ref_,nk);
					nstate.add(σ,nv*v);
				}
				unitary!(add,QState)(value,controls);
			}
			auto r=makeQuval(type,new QVar(ref_));
			qs=nstate;
			return r;
		}
	}
	static class QConst: QVal{
		Value constant;
		override string toString(){ return constant.toStringImpl(FormattingOptions.init); }
		this(Value constant){ this.constant=constant; }
		override Value get(ref Σ){ return constant; }
	}
	static class QVar: QVal{
		Σ.Ref ref_;
		bool consumedOnRead=false;
		override string toString(){ return text("ref(",ref_,")"); }
		this(Σ.Ref ref_){ this.ref_=ref_; }
		override Value get(ref Σ s){
			if(astopt.allowUnsafeCaptureConst) enforce(ref_ in s.qvars, "dangling reference");
			auto r=s.qvars[ref_];
			if(consumedOnRead) removeVar(s);
			return r;
		}
		override void removeVar(ref Σ s){
			s.qvars.remove(ref_);
		}
		void assign(ref QState state,Value rhs){
			state.assignTo(ref_,rhs);
		}
		override QVar dup(ref QState state,Value self){
			if(consumedOnRead){ consumedOnRead=false; return this; }
			return super.dup(state,self);
		}
		override QVar dealias(){
			auto nqv=new QState.QVar(ref_);
			nqv.consumedOnRead=consumedOnRead;
			return nqv;
		}
		override void forget(ref QState state,Value rhs){
			state.forget(ref_,rhs);
		}
		override void forget(ref QState state){
			state.forget(ref_);
		}
		override QVar consumeOnRead(){
			consumedOnRead=true;
			return this;
		}
		override Value toVar(ref QState state,Value self,bool cleanUp){
			if(consumedOnRead){
				consumedOnRead=false;
				if(cleanUp) state.popFrameCleanup~=this;
			}
			return self;
		}
	}
	static class ConvertQVal: QVal{
		Value value;
		Expression ntype;
		this(Value value,Expression ntype){ this.value=value; this.ntype=ntype.getClassical(); }
		override Value get(ref Σ σ){ return value.classicalValue(σ).convertTo(ntype); }
		override void removeVar(ref Σ σ){
			value.removeVar(σ);
		}
		override void forget(ref QState state,Value rhs){
			forgetConverted(state,value,rhs);
		}
		override void forget(ref QState state){
			value.forget(state);
		}
	}
	static class ConvertedComponentQVal: QVal{ // (component `i` of the values of `value` converted to `type`, e.g., a bit of a value of `uint[3]` for `𝔹^3`, see `Value.forget`)
		Value value;
		Expression type;
		size_t i;
		this(Value value,Expression type,size_t i){ this.value=value; this.type=type.getClassical(); this.i=i; }
		override Value get(ref Σ σ){
			auto v=value.classicalValue(σ).convertTo(type);
			enforce(v.tag==Value.Tag.array_&&i<v.array_.length,"incompatible values for array forget");
			return v.array_[i];
		}
	}
	static class BoolToFixedQVal: QVal{
		Value value;
		Expression ntype;
		int nbits;
		this(Value value,Expression ntype,int nbits){ this.value=value; this.ntype=ntype.getClassical(); this.nbits=nbits; }
		override Value get(ref Σ σ){
			auto b=value.classicalValue(σ).asℤ();
			if(isInt(ntype)) return makeInt(ntype,BitInt!true(nbits,b));
			assert(isUint(ntype));
			return makeUint(ntype,BitInt!false(nbits,b));
		}
		override void removeVar(ref Σ σ){
			value.removeVar(σ);
		}
		override void forget(ref QState state,Value rhs){
			forgetConverted(state,value,rhs);
		}
		override void forget(ref QState state){
			value.forget(state);
		}
	}
	static class IndexQVal: QVal{
		Value value,i;
		this(Value value,Value i){ this.value=value; this.i=i; }
		override Value get(ref Σ σ){ return value.classicalValue(σ)[i.classicalValue(σ)]; }
	}
	static class BoundsCheckQVal: QVal{
		Value value,i;
		size_t length;
		this(Value value,Value i,size_t length){ this.value=value; this.i=i; this.length=length; }
		override Value get(ref Σ σ){
			auto index=i.classicalValue(σ).asℤ();
			enforce(0<=index&&index<length,"index out of bounds");
			return value.classicalValue(σ);
		}
	}
	static class ClassicalLookupQVal: QVal{ // (an element of a classical array of scalars at a quantum index, see `opIndex`)
		Value[] table;
		Value i;
		this(Value[] table,Value i){ this.table=table; this.i=i; }
		override Value get(ref Σ σ){
			auto index=i.classicalValue(σ).asℤ();
			enforce(0<=index&&index<table.length,"index out of bounds");
			return table[to!size_t(index)];
		}
	}
	static class IteQVal: QVal{
		Value cond,then,othw;
		this(Value cond,Value then,Value othw){
			this.cond=cond, this.then=then, this.othw=othw;
		}
		override Value get(ref Σ s){
			return cond.classicalValue(s).asBoolean?then.classicalValue(s):othw.classicalValue(s);
		}
	}
	static class UnOpQVal(string op):QVal{
		Value value;
		this(Value value){ this.value=value; }
		override Value get(ref Σ σ){ return value.classicalValue(σ).opUnary!op; }
	}
	static class BinOpQVal(string op):QVal{
		Value l,r;
		this(Value l,Value r){ this.l=l; this.r=r; }
		override Value get(ref Σ σ){ return l.classicalValue(σ).opBinary!op(r.classicalValue(σ)); }
	}
	static class MemberFunctionQVal(string fun,T...):QVal{
		Value value;
		T args;
		this(Value value,T args){ this.value=value; this.args=args; }
		override Value get(ref Σ σ){ return mixin(`value.classicalValue(σ).`~fun)(args); }
	}
	static class FunctionQVal(alias fun,T...):QVal{
		Value value;
		T args;
		this(Value value,T args){ this.value=value; this.args=args; }
		override Value get(ref Σ σ){ return fun(value.classicalValue(σ),args); }
	}
	static class CompareQVal(string op):QVal{
		Value l,r;
		this(Value l,Value r){ this.l=l; this.r=r; }
		override Value get(ref Σ σ){ return l.classicalValue(σ).compare!op(r.classicalValue(σ)); }
	}
	alias Record=HashMap!(string,Value,(a,b)=>a==b,(a)=>typeid(a).getHash(&a),Storage.stable);
	struct Closure{
		FunctionDef fun;
		Value* context;
		this(FunctionDef fun,Value* context){
			this.fun=fun; this.context=context;
		}
		hash_t toHash(){ return context?q(fun,*context).toHash():fun.toHash(); }
		bool opEquals(Closure rhs){ return fun==rhs.fun && (context is rhs.context || context&&rhs.context&&*context==*rhs.context); }
		Value*[] captures(){ // (the captured values in the order in which the analysis of the function first sees the captures, as the code generator packs them)
			if(!context||context.tag!=Value.Tag.record) return [];
			auto decls=contextDecls(fun);
			auto r=decls.map!(d=>context.record.getPtr(d.getName)).filter!(v=>!!v).array;
			if(r.length!=context.record.length){ // (e.g., the reversal of a function, whose context can have more entries)
				auto names=context.record.byKey.array.sort.release;
				r~=names.filter!(n=>!decls.any!(d=>d.getName==n)).map!(n=>context.record.getPtr(n)).array;
			}
			return r;
		}
		string[] captureNames(){ return contextDecls(fun).map!(d=>d.getName).array; }
		private static FunctionDef callee(FunctionDef fd){ // (`f` for `λx. f(x)`, for the comparison of functions without captures)
			for(int i=0;i<16&&fd&&!isPrimitive(fd)&&fd.body_&&fd.body_.s.length==1;i++){
				auto ret=cast(ReturnExp)fd.body_.s[0];
				auto ce=ret?cast(CallExp)unwrap(ret.e):null;
				auto id=ce&&!ce.isSquare?cast(Identifier)unwrap(ce.e):null;
				auto ofd=id?cast(FunctionDef)id.meaning:null;
				if(!ofd||fd.isSquare) break;
				auto tpl=cast(TupleExp)unwrap(ce.arg);
				auto args=fd.isTuple&&tpl?tpl.e:[ce.arg];
				if(args.length!=fd.params.length) break;
				bool same=true;
				foreach(j,arg;args){
					auto aid=cast(Identifier)unwrap(arg);
					auto decl=aid?aid.meaning:null;
					while(decl&&decl.splitFrom) decl=decl.splitFrom;
					if(decl !is fd.params[j]){ same=false; break; }
				}
				if(!same) break;
				fd=ofd;
			}
			return fd;
		}
		bool clearlyDiffers(Closure rhs){ // (functions without captures: whether two functions compute the same is undecidable in general, but different primitives do not)
			auto a=callee(fun),b=callee(rhs.fun);
			if(!a||!b||a is b) return false;
			auto p=isPrimitive(a),q=isPrimitive(b);
			return p&&q&&p!=q;
		}
	}
	struct Value{
		private Expression type_;
		private Tag tag_;
		@property inout(Expression) type()inout{ return type_; }
		@property void type(Expression type){
			if(type !is type_) tag_=type?getTag(type):Tag.init;
			type_=type;
		}
		enum Tag:ubyte{
			array_,
			record,
			closure,
			quval,
			cval,
			fval,
			qval,
			zval,
			intval,
			uintval,
			zmodval,
			bval,
			tval,
		}
		static Tag getTag(Expression type){
			assert(!!type);
			if(cast(ArrayTy)type||cast(VectorTy)type||cast(TupleTy)type||cast(VariadicTy)type||cast(UnionTy)type) return Tag.array_; // (a value of a union type is the pair of the witness and the value of the member, see `Interpreter.convertUnion`)
			if(cast(ContextTy)type) return Tag.record;
			if(cast(ProductTy)type) return Tag.closure;
			if(!type.isClassical()&&!cast(Identifier)type){
				assert(!type.isToplevelClassical());
				return Tag.quval;
			}
			if(type==ℂ(true)) return Tag.cval;
			if(type==ℝ(true)) return Tag.fval;
			if(type==ℚt(true)) return Tag.qval;
			if(type==ℤt(true)) return Tag.zval;
			if(type==Bool(true)) return Tag.bval;
			if(auto intTy=isFixedIntTy(type)) return intTy.isSigned ? Tag.intval : Tag.uintval;
			if(auto zmodTy=isℤmodTy(type)) return Tag.zmodval;
			if(type==typeTy||type==ctypeTy||type==qtypeTy) return Tag.tval; // (optimization)
			if(isTypeTy(type)||isQNumericTy(type)) return Tag.tval; // TODO: ok?
			enforce(0,text("TODO: representation for type ",type," ",typeid(type)));
			assert(0);
		}
		@property Tag tag()const{
			assert(!!type_);
			return tag_;
		}
		bool isValid(){ return !!type; }
		void opAssign(Value rhs){
			destroy(this);
			type_=rhs.type_;
			tag_=rhs.tag_;
			if(!type) return;
			Lswitch:final switch(tag){
				import std.traits:EnumMembers;
				static foreach(t;EnumMembers!Tag){
					case t: mixin(`emplace(&this.`~text(t)~`,rhs.`~text(t)~`);`); break Lswitch;
				}
			}
		}
		version(DigitalMars){} // TODO: causes segfaults with DMD, why?
		else ~this(){
			if(!type) return;
			Lswitch:final switch(tag){
				import std.traits:EnumMembers,hasElaborateDestructor;
				static foreach(t;EnumMembers!Tag){
					case t:
						if(hasElaborateDestructor!(typeof(mixin(`this.`~text(t))))){
							mixin(`destroy(this.`~text(t)~`);`);
						}
						break Lswitch;
				}
			}
			emplace(&this,Value.init);
		}
		Value dup(ref QState state){
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						return this;
				}
				case Tag.closure:
					return state.makeClosure(type,Closure(closure.fun,closure.context?[closure.context.dup(state)].ptr:null));
				case Tag.array_: return state.makeArray(type,array_.map!(x=>x.isValid?x.dup(state):x).array); // (as for `convertTo`)
				case Tag.record:
					Record nrecord;
					foreach(k,v;record) nrecord[k]=v.dup(state);
					return state.makeRecord(type,nrecord);
				case Tag.quval: return state.makeQuval(type,quval.dup(state,this));
			}
		}
		Value toVar(ref QState state,bool cleanUp){
			if(isClassical) return this;
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						assert(0);
				}
				case Tag.closure:
					return state.makeClosure(type,Closure(closure.fun,closure.context?[closure.context.toVar(state,cleanUp)].ptr:null));
				case Tag.array_:
					return makeArray(type,array_.map!(v=>v.toVar(state,cleanUp)).array); // TODO: this can be inefficient, avoid
				case Tag.record: // TODO: get rid of this
					Record nrecord;
					foreach(k,v;record) nrecord[k]=v.toVar(state,cleanUp);
					return state.makeRecord(type,nrecord);
				case Tag.quval: return quval.toVar(state,this,cleanUp);
			}
		}
		bool opEquals(Value rhs){
			if(type!=rhs.type) return false;
			if(!type) return true;
			assert(tag==rhs.tag);
			final switch(tag){
				import std.traits:EnumMembers;
				static foreach(t;EnumMembers!Tag){
					case t:
						return mixin(`this.`~text(t)~`==rhs.`~text(t));
				}
			}
		}
		hash_t toHash(){
			if(!type) return 0;
			final switch(tag){
				import std.traits:EnumMembers;
				static foreach(t;EnumMembers!Tag){
					case t:
						static if(t==Tag.cval){
							return q(t,cval.re,cval.im).toHash();
						}else{
							return q(t,mixin(text(t))).toHash();
						}
				}
			}
		}
		this(ref inout(Value) r)inout{
			this.type_=r.type_;
			this.tag_=r.tag_;
			if(!type) return;
			auto tt=(cast()this).tag;
			Lswitch:final switch(tt){
				import std.traits:EnumMembers;
				static foreach(t;EnumMembers!Tag){
					case t:
						static if(is(typeof(mixin(`r.`~text(t)))==struct))
							mixin(`emplace(&(cast()this).`~text(t)~`,cast()r.`~text(t)~`);`);
						else mixin(`(cast()this).`~text(t)~`=(cast()r).`~text(t)~`;`);
						break Lswitch;
				}
			}
		}
		void assign(ref QState state,Value rhs){
			if(!type){ this=rhs.toVar(state,false); return; }
			if(isClassical()){
				if(rhs.isClassical) this=rhs;
				else this=rhs.toVar(state,false);
				return;
			}
			if(rhs.isClassical()||tag!=rhs.tag){
				rhs=rhs.toVar(state,false);
				forget(state);
				this=rhs;
				return;
			}
			assert(tag==rhs.tag);
			Lswitch: final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						this=rhs;
						break Lswitch;
				}
				case Tag.closure:
					enforce(rhs.tag==Tag.closure,"incompatible values for closure assignment");
					closure.fun=rhs.closure.fun;
					if(closure.context&&rhs.closure.context&&closure.context!is rhs.closure.context)
						(*closure.context).assign(state,*rhs.closure.context);
					this.type=rhs.type;
					return;
				case Tag.array_:
					enforce(rhs.tag==Tag.array_,"incompatible values for array assignment");
					if(array_.length==rhs.array_.length){
						if(array_ !is rhs.array_)
							foreach(i;0..array_.length)
								array_[i].assign(state,rhs.array_[i]);
						this.type=rhs.type;
					}else{
						rhs=rhs.toVar(state,false);
						forget(state);
						this=rhs;
					}
					return;
				case Tag.record:
					enforce(rhs.tag==Tag.record,"incompatible values for record assignment");
					if(record is rhs.record) return;
					bool ok=true;
					foreach(k,v;rhs.record) if(k !in record) ok=false;
					foreach(k,v;record) if(k !in rhs.record) ok=false;
					if(ok){
						foreach(k,ref v;record) v.assign(state,rhs.record[k]);
						this.type=rhs.type;
					}else{
						rhs=rhs.toVar(state,false);
						forget(state);
						this=rhs;
					}
					return;
				case Tag.quval:
					if(rhs.tag==Tag.quval&&quval is rhs.quval){
						this.type=rhs.type;
						return;
					}
					if(auto quvar=cast(QVar)quval){ // TODO: ok?
						scope(success) rhs.forget(state);
						this.type=rhs.type;
						return quvar.assign(state,rhs);
					}
			}
			assert(0,text("can't assign to constant ",this," ",rhs));
		}
		void removeVar(ref Σ σ){
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						assert(isClassical);
						return;
				}
				case Tag.closure:
					if(closure.context) return closure.context.removeVar(σ);
					return;
				case Tag.array_:
					foreach(i,ref x;array_) x.removeVar(σ);
					return;
				case Tag.record:
					foreach(k,v;record) v.removeVar(σ);
					return;
				case Tag.quval:
					return quval.removeVar(σ);
			}
		}
		bool comparable(ref Value rhs){ // (captured values of two functions, which can be of other kinds or sizes, e.g., `n:!𝔹^2` for `λx. x&(n[0]==1)` and `m:!uint[2]` for `λx. x&(m==1)`: then, the functions differ, as do those of a quantum and of a classical value)
			if(!isValid||!rhs.isValid) return isValid==rhs.isValid;
			if(tag==Tag.array_&&cast(UnionTy)type) return array_[1].comparable(rhs); // (as for `classicalCompare`)
			if(rhs.tag==Tag.array_&&cast(UnionTy)rhs.type) return comparable(rhs.array_[1]);
			if(tag==Tag.array_&&rhs.tag==Tag.array_)
				return array_.length==rhs.array_.length&&iota(array_.length).all!(i=>array_[i].comparable(rhs.array_[i]));
			if(tag==Tag.closure&&rhs.tag==Tag.closure){
				auto a=closure.captures,b=rhs.closure.captures;
				return a.length==b.length&&iota(a.length).all!(i=>a[i].comparable(*b[i]));
			}
			if(tag==Tag.quval&&rhs.tag==Tag.quval) return getTag(type.getClassical())==getTag(rhs.type.getClassical())&&sameSize(type,rhs.type);
			static bool isNumber(Tag t){ return !util.among(t,Tag.array_,Tag.record,Tag.closure,Tag.quval,Tag.tval); }
			static bool isFixed(Tag t){ return t==Tag.intval||t==Tag.uintval; }
			if(isNumber(tag)&&isNumber(rhs.tag)) return !(isFixed(tag)&&rhs.tag==Tag.zmodval||isFixed(rhs.tag)&&tag==Tag.zmodval); // (by value, but those have no comparison)
			return tag==rhs.tag;
		}
		private static bool sameSize(Expression a,Expression b){ // (of quantum values)
			static Expression size(Expression type){
				if(auto intTy=isFixedIntTy(type)) return intTy.bits;
				if(auto zmodTy=isℤmodTy(type)) return zmodTy.N;
				return null;
			}
			auto k=size(a),l=size(b);
			if(!k||!l) return true;
			auto m=k.asIntegerConstant(),n=l.asIntegerConstant();
			return !m||!n||m.get()==n.get();
		}
		bool hasOtherFunction(ref Value rhs){ // (than the component of `rhs`, e.g., for `(f,x)` and `(g,x)`)
			if(tag==Tag.closure&&rhs.tag==Tag.closure) return !comparable(rhs);
			return tag==Tag.array_&&rhs.tag==Tag.array_&&array_.length==rhs.array_.length&&iota(array_.length).any!(i=>array_[i].hasOtherFunction(rhs.array_[i]));
		}
		bool isRepresentedBy(Value rhs)in{ // (a value of a variable by the one that a `forget` states for it: numbers of other types compare by value, as a conversion can lose information)
			assert(isClassical&&rhs.isClassical);
		}do{
			if(type==rhs.type||tag!=rhs.tag||util.among(tag,Tag.array_,Tag.closure,Tag.record)) return this==rhs.convertTo(type);
			return classicalCompare!"=="(rhs);
		}
		string otherCaptures(ref Value rhs){ // (for the error message if a `forget` fails for two functions: their captures are compared in order, e.g., `q,r` and `r,q` for `λx. x&q&r` and `λx. x&r&q`)
			if(tag!=Tag.closure||rhs.tag!=Tag.closure) return "";
			auto l=closure.captureNames,r=rhs.closure.captureNames;
			if(l==r||(l~r).any!(n=>n.startsWith("__"))) return "";
			static string list(string[] names){ return names.length?format("`%s`",names.join(",")):"nothing"; }
			return format(": the function captures %s, but the value captures %s",list(l),list(r));
		}
		void forget(ref QState state,Value rhs){
			if(cast(UnionTy)type&&tag==Tag.array_) return array_[1].forget(state,cast(UnionTy)rhs.type&&rhs.tag==Tag.array_?rhs.array_[1]:rhs); // (the member, see `Interpreter.convertUnion`)
			if(cast(UnionTy)rhs.type&&rhs.tag==Tag.array_) return forget(state,rhs.array_[1]);
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						assert(isClassical);
						static Σ checkImpl(Σ σ,Value lhs,Value rhs){
							enforce(lhs.compare!"=="(rhs.classicalValue(σ)).neqZImpl,"bad forget"); // TODO: better error reporting (the values can have smaller types than the variables, e.g., `1:!𝔹` and `2:!ℤ` for the type `!ℕ`, so that a conversion to the type of `lhs` can change `rhs`)
							return σ;
						}
						state=state.map!checkImpl(this,rhs);
						return;
				}
				case Tag.closure:
					enforce(rhs.tag==Tag.closure,"incompatible values for closure forget");
					auto lcap=closure.captures,rcap=rhs.closure.captures;
					enforce(comparable(rhs),"bad forget"~otherCaptures(rhs));
					enforce(lcap.length||!closure.clearlyDiffers(rhs.closure),"bad forget");
					try foreach(i;0..lcap.length) lcap[i].forget(state,*rcap[i]);
					catch(Exception ex){
						auto message=otherCaptures(rhs);
						if(ex.msg!="bad forget"||!message.length) throw ex;
						enforce(0,"bad forget"~message);
					}
					return;
				case Tag.array_:
					if(rhs.tag==Tag.quval&&array_.all!(x=>!x.isValid||getTag(x.type)==Tag.quval)){ // (a quantum value of another representation, e.g., of `uint[3]` for a value of `𝔹^3` converted to it, `forget(w coerce uint[3]=x coerce uint[3])` in the inverse of a `with` transformation: the components of its values in each basis state)
						foreach(i,ref x;array_) if(x.isValid) x.forget(state,makeQuval(x.type,new ConvertedComponentQVal(rhs,type,i)));
						return;
					}
					enforce(rhs.tag==Tag.array_,"incompatible values for array forget");
					enforce(array_.length==rhs.array_.length,"inconsistent array lengths for forget"); // TODO: good error reporting
					foreach(i,ref x;array_) if(x.isValid||rhs.array_[i].isValid) x.forget(state,rhs.array_[i]); // (as for `convertTo`)
					return;
				case Tag.record:
					enforce(rhs.tag==Tag.record,"incompatible values for record forget");
					foreach(k,v;rhs.record) enforce(k in record,format("missing key `%s` for record forget",k));
					foreach(k,v;record) v.forget(state,rhs.record[k]);
					return;
				case Tag.quval:
					return quval.forget(state,rhs);
			}
		}
		void forget(ref QState state){
			// TODO: get rid of code duplication
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						assert(isClassical);
						return;
				}
				case Tag.closure:
					if(closure.context) return closure.context.forget(state);
					return;
				case Tag.array_:
					foreach(i,ref x;array_) if(x.isValid) x.forget(state); // (as for `convertTo`)
					return;
				case Tag.record:
					foreach(k,v;record) v.forget(state);
					return;
				case Tag.quval:
					return quval.forget(state);
			}
		}
		Value consumeOnRead(){ // TODO: do this in-place
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						assert(isClassical);
						return this;
				}
				case Tag.closure:
					Closure nclosure=this.closure;
					if(nclosure.context) *nclosure.context=(*closure.context).consumeOnRead();
					return makeClosure(type,nclosure);
				case Tag.array_: return makeArray(type,array_.map!(x=>x.isValid?x.consumeOnRead():x).array); // (as for `convertTo`)
				case Tag.record:
					Record nrecord;
					foreach(k,v;record) nrecord[k]=v.consumeOnRead();
					return makeRecord(type,nrecord);
				case Tag.quval: return makeQuval(type,quval.consumeOnRead());
			}
		}
		Value applyUnitary(alias unitary,T...)(ref QState qs,Expression type,T controls){
			if(this.isClassical()) return QVal.applyUnitaryToClassical!unitary(qs,this,type,controls);
			enforce(tag==Tag.quval,"bad value type for unitary application");
			return quval.applyUnitary!unitary(qs,type,controls);
		}
		union{
			Value[] array_;
			Record record;
			Closure closure;
			QVal quval;
			C cval;
			R fval;
			ℚ qval;
			ℤ zval;
			BitInt!true intval;
			BitInt!false uintval;
			ℤmod zmodval;
			bool bval;
			Expression tval;
			ubyte[max(array_.sizeof,record.sizeof,quval.sizeof,max(cval.sizeof,cval.alignof),max(fval.sizeof,fval.alignof),qval.sizeof,zval.sizeof,intval.sizeof,uintval.sizeof,zmodval.sizeof,bval.sizeof,tval.sizeof)] bits;
		}
		bool isClassical(){
			if(!type) return true; // TODO: can we get rid of this?
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						return true;
				}
				case Tag.closure:
					if(closure.context) return (*closure.context).isClassical();
					return true;
				case Tag.array_:
					foreach(ref x;array_) if(!x.isClassical()) return false;
					return true;
				case Tag.record:
					foreach(k,v;record) if(!v.isClassical()) return false;
					return true;
				case Tag.quval: return false;
			}
		}
		bool isToplevelClassical(){
			return type.isToplevelClassical();
		}

		Value convertTo(Expression ntype){
			enforce(!isEmpty(ntype),text("cannot convert `",type,"` to `",ntype,"`")); // (there is no value of an empty type, e.g., for `x coerce ⊥`)
			if(cast(UnionTy)ntype||cast(UnionTy)type){ // (see `Interpreter.convertTo`)
				if(type==ntype) return this;
				enforce(0,text("cannot convert `",type,"` to `",ntype,"` here"));
			}
			if(ntype==ℕt(true)) ntype=ℤt(true);
			try{ getTag(ntype); }catch(Exception){ // TODO: get rid of this
				Expression nntype=type;
				if(isQuantum(ntype))
					if(auto q=nntype.getQuantum)
						nntype=q;
				ntype=nntype;
			}
			// TODO: do this in-place?
			auto otag=tag, ntag=getTag(ntype);
			if(ntag==tag.quval){
				if(isClassical()){
					auto constant=convertTo(ntype.getClassical());
					return makeQuval(ntype,new QConst(constant));
				}else return makeQuval(ntype,new ConvertQVal(this,ntype));
			}else if(isClassical()&&type==ntype) return this;
			final switch(otag){
				case Tag.array_:
					if(ntag==Tag.array_){
						static Value convertElement(Value v,Expression ntype)=>v.isValid?v.convertTo(ntype):v; // (an invalid element is a component that is being replaced, e.g., by `t:=x[0]` in the transformation of a `with` statement)
						if(auto arr=cast(ArrayTy)ntype){
							return makeArray(ntype,array_.map!(v=>convertElement(v,arr.next)).array);
						}else if(auto vec=cast(VectorTy)ntype){
							return makeArray(ntype,array_.map!(v=>convertElement(v,vec.next)).array);
						}else if(auto tpl=ntype.isTupleTy()){
							assert(array_.length==tpl.length);
							return makeArray(ntype,iota(array_.length).map!(i=>convertElement(array_[i],tpl[i])).array);
						}else assert(0);
					}
					if(ntag==Tag.intval||ntag==Tag.uintval){
						ℤ r=0;
						foreach(i,ref v;array_){
							assert(v.tag==Tag.bval);
							if(v.bval) r+=ℤ(1)<<i;
						}
						if(ntag==Tag.intval) return makeInt(ntype,BitInt!true(array_.length,r));
						return makeUint(ntype,BitInt!false(array_.length,r));
					}
					break;
				case Tag.record:
					break;
				case Tag.closure:
					enforce(ntag==Tag.closure,text("cannot convert `",type,"` to `",ntype,"`"));
					return makeClosure(ntype,closure);
				case Tag.quval:
					// can happen when converting from int[n]/uint[n] to array (TODO: store n classically?)
					break;
				case Tag.cval:
					if(ntag==Tag.cval) return this;
					if(ntag==Tag.bval) return neqZ;
					enforce(cval.im==0,text("cannot convert `",cval,"` to `",ntype,"`"));
					if(ntag==Tag.zval||ntag==Tag.qval){
						auto r=cval.re.toℚ;
						if(ntag==Tag.qval) return makeRational(r);
						if(ntag==Tag.zval) return makeInteger(.floor(r+ℚ(1,2)));
					}
					if(ntag==Tag.fval) return makeReal(cval.re);
					break;
				case Tag.fval:
					if(ntag==Tag.bval) return neqZ;
					if(ntag==Tag.zval||ntag==Tag.qval){
						auto r=fval.toℚ;
						if(ntag==Tag.qval) return makeRational(r);
						if(ntag==Tag.zval) return makeInteger(.floor(r+ℚ(1,2)));
					}
					if(ntag==Tag.fval) return this;
					if(ntag==Tag.cval) return makeComplex(C(fval));
					break;
				case Tag.qval:
					if(ntag==Tag.bval) return neqZ;
					if(ntag==Tag.zval) return makeInteger(.floor(qval+ℚ(1,2)));
					if(ntag==Tag.qval) return this;
					if(ntag==Tag.fval) return makeReal(toR(qval));
					if(ntag==Tag.cval) return makeComplex(C(toR(qval)));
					break;
				case Tag.zval:
					if(ntag==Tag.bval) return neqZ;
					if(ntag==Tag.zval) return this;
					if(ntag==Tag.qval) return makeRational(ℚ(zval));
					if(ntag==Tag.fval) return makeReal(toR(zval));
					if(ntag==Tag.cval) return makeComplex(C(toR(zval)));
					if(ntag==Tag.zmodval){
						if(auto zmod=isℤmodTy(ntype)){
							if(auto v=zmod.N.asIntegerConstant()){
								auto N=v.get();
								auto nval=zval%N;
								if(nval<0) nval+=N;
								if(zmod.isStar){
									enforce(gcd(N,nval)==1,format("`%s` is not a unit modulo `%s`",nval,N));
								}
								return makeℤmod(ntype,ℤmod(N,nval));
							}
						}
					}
					break;
				case Tag.intval,Tag.uintval:
					if(ntag==Tag.bval) return neqZ;
					if(ntag==Tag.zval) return makeInteger(otag==Tag.intval?intval.val:uintval.val);
					if(ntag==Tag.qval) return makeRational(ℚ(otag==Tag.intval?intval.val:uintval.val));
					if(ntag==Tag.fval) return makeReal(toR(otag==Tag.intval?intval.val:uintval.val));
					if(ntag==Tag.cval) return makeComplex(C(toR(otag==Tag.intval?intval.val:uintval.val)));
					if(ntag==tag){
						auto r=this;
						r.type=ntype;
						return r;
					}
					if(ntag==Tag.array_||ntag==Tag.intval||ntag==Tag.uintval){
						size_t nbits=0;
						ℤ val=0;
						if(otag==Tag.intval){
							nbits=intval.nbits;
							val=intval.val;
						}else{
							nbits=uintval.nbits;
							val=uintval.val;
						}
						if(ntag==Tag.array_)
							return makeArray(ntype.getClassical(),iota(nbits).map!(i=>makeBool(!!(val&(ℤ(1)<<i)))).array).convertTo(ntype);
						if(ntag==Tag.intval) return makeInt(ntype,BitInt!true(nbits,val));
						assert(ntag==Tag.uintval);
						return makeUint(ntype,BitInt!false(nbits,val));
					}
					if(tag==Tag.uintval&&ntag==Tag.zmodval){
						if(auto zmod=isℤmodTy(ntype)){
							ℤ val;
							size_t nbits;
							if(otag==Tag.intval){
								val=intval.val;
								nbits=intval.nbits;
							}else{
								val=uintval.val;
								nbits=uintval.nbits;
							}
							if(auto v=zmod.N.asIntegerConstant()){
								auto N=v.get();
								enforce(0<=val && val<N,format("`%s` is not a canonical representative modulo `%s`",val,N));
								size_t gnb=0;
								ℤ k=1;
								while(k<N){
									k*=2;
									gnb+=1;
								}
								enforce(nbits==gnb,format("incompatible number of bits for `pun`: `%s` vs `%s`",nbits,gnb));
								break; // use default path via !ℤ
							}
						}
					}
					break;
				case Tag.zmodval:
					if(ntag==Tag.bval) return neqZ;
					if(ntag==Tag.zval) return makeInteger(zmodval.val);
					if(ntag==Tag.qval) return makeRational(ℚ(zmodval.val));
					if(ntag==Tag.fval) return makeReal(toR(zmodval.val));
					if(ntag==Tag.cval) return makeComplex(C(toR(zmodval.val)));
					if(ntag==tag){
						auto r=this;
						r.type=ntype;
						if(auto zmod1=isℤmodTy(type)){
							if(auto zmod2=isℤmodTy(ntype)){
								if(auto v2=zmod2.N.asIntegerConstant()){
									auto N1=zmodval.N,N2=v2.get();
									enforce(N1==N2,format("inconsistent moduli in conversion: `%s` vs `%s`",type,ntype));
									if(!zmod1.isStar&&zmod2.isStar){
										enforce(gcd(N2,zmodval.val)==1,format("`%s` is not a unit modulo `%s`",zmodval.val,N2));
									}
								}else break;
							}else break;
						}else break;
						return r;
					}
					if(ntag==Tag.intval||ntag==Tag.uintval){
						if(auto fit=isFixedIntTy(ntype)){
							if(auto v=fit.bits.asIntegerConstant()){
								auto nbits=smallValue(v.get());
								if(auto zmod=isℤmodTy(type)){
									if(auto Nv=zmod.N.asIntegerConstant()){
										auto N=Nv.get();
										size_t gnb=0;
										ℤ k=1;
										while(k<N){
											k*=2;
											gnb+=1;
										}
										enforce(gnb==nbits,format("incompatible number of bits for `pun`: `%s` vs `%s`",gnb,nbits));
										return ntag==Tag.intval?makeInt(ntype,BitInt!true(nbits,zmodval.val)):makeUint(ntype,BitInt!false(nbits,zmodval.val));
									}
								}
							}
						}
					}
					break;
				case Tag.bval:
					if(ntag==Tag.bval) return this;
					if(ntag==Tag.zval) return makeInteger(ℤ(cast(int)bval));
					if(ntag==Tag.qval) return makeRational(ℚ(cast(int)bval));
					if(ntag==Tag.fval) return makeReal(to!R(bval));
					if(ntag==Tag.cval) return makeComplex(C(to!R(bval)));
					break;
				case Tag.tval:
					if(ntag==Tag.tval){ // (e.g., a different kind)
						auto r=this;
						r.type=ntype;
						return r;
					}
					break;
			}
			if(ntag==Tag.bval) return neqZ;
			if(ntag==Tag.zmodval&&tag!=Tag.zval&&tag!=Tag.zmodval) return convertTo(ℤt(true)).convertTo(ntype);
			enforce(0,text("converting ",type," to ",ntype," not yet supported"));
			assert(0);
		}

		Value inFrame(){
			return this;
		}
		Value opIndex(ℤ i)in{
			assert(tag==Tag.array_||isFixedIntTy(type));
		}do{
			final switch(tag){
				case Tag.array_: enforce(0<=i&&i<array_.length,"index out of bounds"); return array_[to!size_t(i)];
				case Tag.quval:
					assert(isFixedIntTy(type));
					return makeQuval(Bool(false),new IndexQVal(this,makeInteger(ℤ(i))));
				case Tag.uintval:
					enforce(0<=i&&i<uintval.nbits,"index out of bounds");
					return makeBool((uintval.val&(ℤ(1)<<to!size_t(i)))!=0);
				case Tag.intval:
					enforce(0<=i&&i<intval.nbits,"index out of bounds");
					return makeBool((intval.val&(ℤ(1)<<to!size_t(i)))!=0);
				case Tag.zmodval: enforce(0,"bad aggregate type for index"); assert(0);
				case Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.bval,Tag.tval: enforce(0,"bad aggregate type for index"); assert(0);
				case Tag.record,Tag.closure: enforce(0,"bad aggregate type for index"); assert(0);
			}
		}
		Value opIndex(Value i){
			if(i.isℤ()) return this[i.asℤ()];
			/+if(cast(ArrayTy)i.type||cast(VectorTy)i.type||cast(TupleTy)i.type){
				if(cast(TupleTy)type){
					auto values=i.array_.map!(v=>this[v]).array;
					auto ntype=tupleTy(values.map!(v=>v.type).array);
					return makeTuple(ntype,values);
				}
				auto values=i.array_.map!(v=>this[v]).array;
				auto ntype=!values.length?ast.type.unit:values.map!(v=>v.type).fold!joinTypes;
				if(cast(ArrayTy)i.type) ntype=arrayTy(ntype);
				if(auto vt=cast(VectorTy)i.type) ntype=vectorTy(ntype,vt.num);
				return makeArray(arrayTy(ntype),values);
			}+/
			enforce(i.tag==Value.Tag.quval&&cast(QVar)i.quval&&!(cast(QVar)i.quval).consumedOnRead,"index operation currently unsupported");
			final switch(tag){
				case Tag.array_:
					if(isClassical()){ // (a table of classical scalars: look up the element in each basis state instead of building a selection tree over all elements)
						Expression next=null;
						if(auto at=cast(ArrayTy)type) next=at.next;
						else if(auto vt=cast(VectorTy)type) next=vt.next;
						if(next&&next.isClassical()){
							auto ntag=getTag(next);
							auto qnext=next.getQuantum();
							if(qnext&&ntag!=Tag.array_&&ntag!=Tag.record&&ntag!=Tag.closure){
								enforce(array_.length,"array index out of bounds");
								return makeQuval(qnext,new ClassicalLookupQVal(array_,i));
							}
						}
					}
					Value build(Value[] array_,size_t offset){ // TODO: this is a hack
						if(array_.length==1) return array_[0];
						auto cond=i.compare!"<"(makeInteger(ℤ(offset+array_.length/2)));
						return ite(cond,build(array_[0..$/2],offset),build(array_[$/2..$],offset+array_.length/2));
					}
					enforce(array_.length,"array index out of bounds");
					static Value checked(Value r,Value i,size_t length){
						if(!r.isValid) return r; // (a hole, see `ite`)
						auto type=r.type.getQuantum(); // (the result depends on the quantum index)
						enforce(!!type,"index operation currently unsupported");
						if(r.tag==Tag.array_){
							Value[] elements;
							foreach(e;r.array_) elements~=checked(e,i,length);
							return makeArray(type,elements);
						}
						return makeQuval(type,new BoundsCheckQVal(r,i,length));
					}
					return checked(build(array_,0),i,array_.length);
				case Tag.uintval,Tag.intval,Tag.quval:
					assert(isFixedIntTy(type));
					return makeQuval(Bool(false),new IndexQVal(this,i));
				case Tag.zmodval:
					assert(isℤmodTy(type));
					return makeQuval(Bool(false),new IndexQVal(this,i));
				case Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.bval,Tag.tval: enforce(0,"bad aggregate type for index"); assert(0);
				case Tag.record,Tag.closure: enforce(0,"bad aggregate type for index"); assert(0);
			}
		}
		Value opSlice(ℤ l,ℤ r)in{
			assert(tag==Tag.array_);
		}do{
			enforce(r<=array_.length,"slice upper bound exceeds array length");
			enforce(l<=r,"slice lower bound exceeds slice upper bound");
			enforce(0<=l,"slice lower bound is negative");
			return makeArray(type,array_[to!size_t(l)..to!size_t(r)]);
		}
		Value opSlice(Value l,Value r){
			if(l.isℤ()&&r.isℤ()) return this[l.asℤ()..r.asℤ()];
			enforce(0,text("slicing for types ",this.type,", ",l.type," and ",r.type," is not yet supported"));
			assert(0);
		}
		static Expression unaryType(string op)(Expression t){
			static if(op=="+") return plusType(t);
			else static if(op=="-") return minusType(t);
			else static if(op=="~") return bitNotType(t);
			else static if(op=="!") return handleUnary!notType(t);
			else{
				enforce(0,text("`",op,"` for type ",t," is not yet supported"));
				assert(0);
			}
		}
		Value opUnary(string op)(){
			auto ntype=unaryType!op(type);
			if(!ntype.isToplevelClassical()) return makeQuval(ntype,new UnOpQVal!op(this));
			static if(op=="+"||op=="-"||op=="~"){
				static if(is(typeof(mixin(op~` cval`))))
					if(type==ℂ(true)) return makeComplex(mixin(op~` cval`));
				static if(is(typeof(mixin(op~` fval`))))
					if(type==ℝ(true)) return makeReal(mixin(op~` fval`));
				static if(is(typeof(mixin(op~` qval`))))
					if(type==ℚt(true)) return makeRational(mixin(op~` qval`));
				static if(is(typeof(mixin(op~` zval`))))
					if(type==ℤt(true))
						return makeInteger(mixin(op~` zval`)); // TODO: wraparound
				if(auto intTy=isFixedIntTy(type)){
					if(intTy.isSigned) return makeInt(type,mixin(op~` intval`));
					else return makeUint(type,mixin(op~` uintval`));
				}
				if(isℤmodTy(type)&&isℤmodTy(ntype)){
					return makeℤmod(ntype,mixin(op~` zmodval`));
				}
				if(type==Bool(true)) return makeInteger(mixin(op~` ℤ(cast(int)bval)`)); // (also `~`, whose result is an integer, see `ast.semantic_.bitNotType`)
			}else static if(op=="!"){
				if(type==ℂ(true)) return makeBool(mixin(op~` cval`));
				if(type==ℝ(true)) return makeBool(mixin(op~` fval`));
				if(type==ℚt(true)) return makeBool(mixin(op~` qval`));
				if(type==ℤt(true)) return makeBool(mixin(op~` zval`));
				if(type==Bool(true)) return makeBool(mixin(op~` bval`));
			}
			enforce(0,text("`",op,"` for type ",this.type," is not yet supported"));
			assert(0);
		}
		static Expression binaryType(string op)(Expression t1,Expression t2){
			static if(op=="+") return arithmeticType!false(t1,t2);
			else static if(op=="-") return subtractionType(t1,t2);
			else static if(op=="sub") return nSubType(t1,t2);
			else static if(op=="*") return arithmeticType!true(t1,t2);
			else static if(op=="/") return divisionType(t1,t2);
			else static if(op=="div"){
				if(t1==ℤt(true)){
					if(auto ft=isFixedIntTy(t2))
						if(!ft.isSigned)
							t1=ℕt(true); // TODO: this is a hack
				}
				return iDivType(t1,t2);
			}else static if(op=="%"){
				if(t2==ℤt(true)){
					if(auto ft=isFixedIntTy(t1))
						if(!ft.isSigned)
							t2=ℕt(true); // TODO: this is a hack
				}
				return moduloType(t1,t2);
			}else static if(op=="^^") return powerType(t1,t2);
			else static if(op=="|") return bitwiseType(t1,t2);
			else static if(op=="^") return bitwiseType(t1,t2);
			else static if(op=="&") return bitAndType(t1,t2);
			else static if(op=="~") return simConcatType(t1,t2);
			else static if(op=="<<"||op==">>") return arithmeticType!false(arithmeticType!false(t1,t1),t2); // TODO: add function to semantic instead
			else{
				enforce(0,text("`",op,"` for types ",t1," and ",t2," is not yet supported"));
				assert(0);
			}
		}
		Value opBinary(string op)(Value r){
			// % does not work for ℚ
			// |,& don't work for ℚ, ℝ
			// ^^ needs special handling
			// ~ needs special handling
			auto ntype=binaryType!op(type,r.type);
			if(!ntype){
				// TODO: this is a hack
				ntype=type;
				if(!r.type.isClassical){
					if(ntype.isClassical){
						if(ntype==ℕt(true)) ntype=ℕt(false);
						else if(ntype==ℤt(true)) ntype=ℤt(false);
						else if(ntype==ℚt(true)) ntype=ℚt(false);
						else if(ntype==ℂ(true)) ntype=ℂ(false);
						else ntype=ntype.getQuantum();
						enforce(!!ntype,text("`",op,"` for types ",type," and ",r.type," is not supported"));
					}
				}
			}
			if(ntype==ℕt(true)) ntype=ℤt(true);
			if(!ntype.isToplevelClassical()) return makeQuval(ntype,new BinOpQVal!op(this,r));
			assert(!!ntype);
			static if(op=="&"){
				if(ntype==Bool(true)){
					if(type!=ntype) return (this&1).neqZ&r;
					if(r.type!=ntype) return this&(r&1).neqZ;
				}
			}
			static if(op=="sub"){
				enforce(this.ge(r).neqZImpl,"result of sub is negative");
				if(isNumericTy(ntype)==NumericType.Bool) return this.gt(r);
				auto difference=this-r;
				if(auto intTy=isFixedIntTy(ntype)) if(!intTy.isSigned&&difference.tag==Tag.intval) return makeUint(ntype,BitInt!false(difference.intval.nbits,difference.intval.val)); // (e.g., `7`, not `-1`, for `3 sub x` with `x=-4:int[3]`, a `uint[3]`)
				return difference;
			}else static if(op=="^^"){
				auto t1=type,t2=r.type;
				if(t1==Bool(true)&&isSubtype(t2,ℕt(true))) return makeBool(asBoolean||!r.asBoolean);
				//if(cast(ℂTy)t1||cast(ℂTy)t2) return t1^^t2; // ?
				if(util.among(t1,Bool(true),ℕt(true),ℤt(true),ℚt(true))&&isSubtype(t2,ℤt(false))){
					auto p=r.asℤ();
					if(t1!=ℚt(true)&&p>=0) return makeInteger(pow(asℤ(),p)); // TODO: this is a hack
					enforce(p>=0||neqZImpl,"division by zero");
					return makeRational(pow(asℚ(),p));
				}
				if(t1==ℂ(true)){
					if(r.isℤ){
						auto res=C(1),cur=cval,exp=r.asℤ();
						if(exp<0){ // (as `__pow_CZ`)
							enforce(neqZImpl,"division by zero");
							cur=C(1)/cur;
							exp=-exp;
						}
						for(ℤ i=exp;i;i>>=1,cur*=cur)
							if(i&1) res*=cur;
						return makeComplex(res);
					}
				}
				if(tag==Tag.zmodval && (util.among(t2,Bool(true),ℕt(true),ℤt(true))||isInt(t2)||isUint(t2))){
					return makeℤmod(type,zmodval^^r.asℤ());
				}
				if(t1==ℝ(true)&&t2==ℝ(true)){
					enforce(fval!=0||r.fval>=0,"division by zero");
					auto res=fval^^r.fval;
					enforce(!isNaN(res),text("cannot take `",fval,"` to the power of `",r.fval,"`"));
					return makeReal(res);
				}
				return convertTo(ℝ(true))^^r.convertTo(ℝ(true));
			}else static if(op=="~"){
				enforce(tag==Tag.array_&&r.tag==Tag.array_,"incompatible values for concatentation");
				return makeArray(ntype,array_~r.array_);
			}else static if(op=="<<"||op==">>"){
				if(type==ℤt(true)) return makeInteger(mixin(`zval `~op~` smallValue(r.asℤ())`));
				if(type==Bool(true)) return makeInteger(mixin(`ℤ(cast(int)bval) `~op~` smallValue(r.asℤ())`));
				if(auto intTy=isFixedIntTy(type)){
					if(intTy.isSigned) return makeInt(type,mixin(`intval `~op~` smallValue(r.asℤ())`));
					else return makeUint(type,mixin(`uintval `~op~` smallValue(r.asℤ())`));
				}
			}else{
				static if(op=="/"||op=="div"||op=="%") enforce(!r.eqZImpl,"division by zero");
				if(type!=ntype||r.type!=ntype){
					static if(op=="%"||op=="div"){
						size_t nbits=0;
						if(r.tag==Tag.intval) nbits=r.intval.nbits;
						else if(r.tag==Tag.uintval) nbits=r.uintval.nbits;
						if(nbits==0){
							if(tag==Tag.intval) nbits=intval.nbits;
							else if(tag==Tag.uintval) nbits=uintval.nbits;
						}
						static if(op=="%"){
							if(auto intTy=isFixedIntTy(ntype)){
								if(intTy.isSigned) return makeInt(ntype,BitInt!true(nbits, floormod(asℤ, r.asℤ)));
								else return makeUint(ntype,BitInt!false(nbits, floormod(asℤ, r.asℤ)));
							}else if(ntype==Bool(true)) return makeBool(!!floormod(asℤ, r.asℤ));
						}else static if(op=="div"){
							if(isℚ&&r.isℚ){
								if(auto intTy=isFixedIntTy(ntype)){
									if(intTy.isSigned) return makeInt(ntype,BitInt!true(nbits, .floor(asℚ/r.asℚ)));
									else return makeUint(ntype,BitInt!false(nbits, .floor(asℚ/r.asℚ)));
								}else if(ntype==Bool(true)) return makeBool(!!.floor(asℚ/r.asℚ));
								else return makeInteger(.floor(asℚ/r.asℚ));
							}else if(isℝ&&r.isℝ){
								return makeReal(.floor(asℝ/r.asℝ));
							}
						}
					}else{
						if(type==ntype&&util.among(r.type,Bool(true),ℕt(true),ℤt(true))){
							if(auto intTy=isFixedIntTy(type)){
								if(intTy.isSigned) return this.opBinary!op(makeInt(ntype,BitInt!true(intval.nbits,r.asℤ())));
								else return this.opBinary!op(makeUint(ntype,BitInt!false(uintval.nbits,r.asℤ())));
							}
							if(isℤmodTy(type)){
								return this.opBinary!op(makeℤmod(ntype,ℤmod(zmodval.N,r.asℤ())));
							}
						}else if(util.among(type,Bool(true),ℕt(true),ℤt(true))&&r.type==ntype){
							if(auto intTy=isFixedIntTy(r.type)){
								if(intTy.isSigned) return makeInt(ntype,BitInt!true(r.intval.nbits,asℤ())).opBinary!op(r);
								else return makeUint(ntype,BitInt!false(r.uintval.nbits,asℤ())).opBinary!op(r);
							}
							if(isℤmodTy(r.type)){
								return makeℤmod(ntype,ℤmod(r.zmodval.N,asℤ())).opBinary!op(r);
							}
							// TODO: rat
						}
					}
					return this.convertTo(ntype).opBinary!op(r.convertTo(ntype));
				}
				static if(op=="%"){ // TODO: make more efficient
					if(type==ℝ(true)) return makeReal(((fval%r.fval)+r.fval)%r.fval); // TODO: make numerically sound
					alias abs=util.abs;
					alias floor=util.floor;
					if(type==ℚt(true)) return makeRational(qval-ℚ(floor(qval/r.qval))*r.qval);
					if(type==ℤt(true)) return makeInteger(floormod(zval, r.zval));
					if(auto intTy=isFixedIntTy(type)){
						if(intTy.isSigned) return makeInt(ntype,floormod(intval,r.intval));
						else{
							if(r.eqZImpl) return this;
							return makeUint(ntype,uintval%r.uintval);
						}
					}
				}else{
					static if(is(typeof(mixin(`cval `~op~` r.cval`))))
						if(type==ℂ(true)) return makeComplex(mixin(`cval `~op~` r.cval`));
					static if(is(typeof(mixin(`fval `~op~` r.fval`))))
						if(type==ℝ(true)) return makeReal(mixin(`fval `~op~` r.fval`));
					static if(is(typeof(mixin(`qval `~op~` r.qval`))))
						if(type==ℚt(true)) return makeRational(mixin(`qval `~op~` r.qval`));
					static if(op=="&") if(type==ℤt(true)) return makeInteger(bitAnd(zval,r.zval));
					static if(op=="^") if(type==ℤt(true)) return makeInteger(bitXor(zval,r.zval));
					static if(is(typeof(mixin(`zval `~op~` r.zval`))))
						if(type==ℤt(true)) return makeInteger(mixin(`zval `~op~` r.zval`));
					static if(is(typeof(mixin(`intval `~op~` r.intval`))))
						if(isInt(type)) return makeInt(ntype,mixin(`intval `~op~` r.intval`));
					static if(is(typeof(mixin(`uintval `~op~` r.uintval`))))
						if(isUint(type)) return makeUint(ntype,mixin(`uintval `~op~` r.uintval`));
					static if(is(typeof(mixin(`zmodval `~op~` r.zmodval`))))
						if(isℤmodTy(type)) return makeℤmod(ntype,mixin(`zmodval `~op~` r.zmodval`));
				}
				static if(op=="div"){
					final switch(tag){
						case Tag.fval: return (this/r).floor();
						case Tag.qval: return makeInteger(.floor(qval/r.qval));
						case Tag.zval: return makeInteger(floordiv(zval,r.zval));
						case Tag.intval: return makeInt(type,BitInt!true(intval.nbits,floordiv(intval.val,r.intval.val)));
						case Tag.uintval: return makeUint(ntype,uintval/r.uintval);
						case Tag.zmodval: break;
						case Tag.bval: return makeBool(bval/r.bval);
						case Tag.cval,Tag.closure,Tag.array_,Tag.record,Tag.quval,Tag.tval: break;
					}
				}
				static if(is(typeof((bool a,bool b){ bool c=mixin(`a `~op~` b`); })))
					if(type==Bool(true)&&r.type==Bool(true)) return makeBool(mixin(`bval `~op~` r.bval`));
			}
			enforce(0,text("`",op,"` for types ",this.type," and ",r.type," is not yet supported"));
			assert(0);
		}
		Value opBinary(string op)(long b){
			return mixin(`this `~op~` makeInteger(ℤ(b))`);
		}
		Value opBinary(string op)(ℤ b){
			return mixin(`this `~op~` makeInteger(b)`);
		}
		bool eqZImpl(){
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.uintval,Tag.intval,Tag.zmodval,Tag.bval]){
					case t:
						return mixin(text(t,`==0`));
				}
				case Tag.array_,Tag.record,Tag.closure,Tag.tval: break;
				case Tag.quval: break;
			}
			enforce(0,text("`=0`/`≠0` for type ",this.type," is not yet supported"));
			assert(0);
		}
		Value eqZ(){
			if(!isClassical()) return makeQuval(Bool(false),new MemberFunctionQVal!"eqZ"(this));
			return makeBool(eqZImpl());
		}
		bool neqZImpl(){ return !eqZImpl(); }
		Value neqZ(){
			if(!isClassical()) return makeQuval(Bool(false),new MemberFunctionQVal!"neqZ"(this));
			return makeBool(neqZImpl());
		}
		Value compare(string op)(Value r){
			if(!isClassical()||!r.isClassical()) return makeQuval(Bool(false),new CompareQVal!op(this,r));
			return makeBool(classicalCompare!op(r));
		}
		private bool classicalCompare(string op)(auto ref Value r){
			static if(op=="=="||op=="!=") if(tag==Tag.tval&&r.tag==Tag.tval)
				return (op=="!=")^(tval==r.tval);
			static if(language==silq){ // (a value of a union type compares as its member, see `Interpreter.convertUnion`)
				if(tag==Tag.array_&&cast(UnionTy)type&&array_.length==2) return array_[1].classicalCompare!op(r);
				if(r.tag==Tag.array_&&cast(UnionTy)r.type&&r.array_.length==2) return classicalCompare!op(r.array_[1]);
			}
			static bool compareRanges(R,S)(R a,S b){
				static if(op=="==") if(a.length!=b.length) return false;
				static if(op=="!=") if(a.length!=b.length) return true;
				int equalPrefix=0;
				for(;equalPrefix<min(a.length,b.length);equalPrefix++)
					if(a[equalPrefix].classicalCompare!"!="(b[equalPrefix])) break;
				static if(op!="=="&&op!="!="){
					if(util.among(equalPrefix,a.length,b.length)){
						if(a.length==b.length){
							enum equalAllowed=op=="<="||op==">=";
							return equalAllowed;
						}else return mixin(`a.length `~op~` b.length`);
					}else return a[equalPrefix].classicalCompare!op(b[equalPrefix]);
				}else{
					static if(op=="==") return equalPrefix==a.length;
					else return equalPrefix!=a.length;
				}
			}
			if(tag==Tag.array_&&r.tag==Tag.array_)
				return compareRanges(array_,r.array_);
			if(tag==Tag.record&&r.tag==Tag.record){
				auto a=record.byKeyValue.map!(kv=>q(kv.k,kv.v)).array;
				auto b=r.record.byKeyValue.map!(kv=>q(kv.k,kv.v)).array;
				sort!"a[0]<b[0]"(a);
				sort!"a[0]<b[0]"(b);
				return compareRanges(a.map!(x=>x[1]),b.map!(x=>x[1]));
			}
			if(tag==Tag.closure&&r.tag==Tag.closure){ // (by the values that they capture, as copies of a function can have other texts, e.g., copies of nested closures whose captures have other names; also where the texts are equal, as the values distinguish closures of the same function, e.g., the terms of `(λ()⇒q,p)` for `q:=H(0:𝔹); p:=H(0:𝔹);`, which were ordered as they happened to be stored)
				static if(op=="!=") return !classicalCompare!"=="(r); // (consistent with the equality, also for closures in aggregates, see `compareRanges`)
				else{
					static if(op=="==") if(!comparable(r)) return false;
					auto a=closure.captures,b=r.closure.captures;
					static if(op=="==") if(!a.length) return !closure.clearlyDiffers(r.closure);
					return compareRanges(a.map!(x=>*x),b.map!(x=>*x));
				}
			}
			static if(op=="=="||op=="!="){
				enum complexSupported=[Tag.cval];
				enum complexUnsupported=[];
			}else{
				enum complexSupported=[];
				enum complexUnsupported=[Tag.cval];
			}
			enum supportedTags=[Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval]~complexSupported;
			enum unsupportedTags=[Tag.closure,Tag.array_,Tag.record,Tag.quval,Tag.tval]~complexUnsupported;
			static bool compareImpl(S,T)(S a,T b){
				static if(is(S==C)&&is(T==C)){
					return mixin(`a `,op,` b`); // TODO: improve
				}else static if(is(S==C)){
					static if(is(T==BitInt!true)||is(T==BitInt!false)||is(T==ℤmod)){
						return mixin(`a `,op,`C(toR(b.val))`);
					}else static if(is(T==ℤ)||is(T==ℚ)||is(T==BitInt!true)||is(T==BitInt!false))
						return mixin(`a `,op,` C(toR(b))`); // TODO: improve
					else return mixin(`a `,op,` C(b)`);
				}else static if(is(T==C)){
					static if(is(S==BitInt!true)||is(S==BitInt!false)||is(S==ℤmod)){
						return mixin(`C(toR(a.val)) `,op,` b`);
					}else static if(is(S==ℤ)||is(S==ℚ)){
						return mixin(`C(toR(a)) `,op,` b`); // TODO: improve
					}else return mixin(`C(a) `,op,` b`);
				}else static if(is(S==T)||(is(S==ℚ)&&is(T==ℤ)||is(S==ℤ)&&is(T==ℚ))||
				          is(S==BitInt!true)||is(S==BitInt!false)||is(S==ℤmod)||
				          is(T==BitInt!true)||is(T==BitInt!false)||is(T==ℤmod))
					return mixin(text(`a `,op,` b`));
				else static if(is(S==R)){
					static if(is(T==ℚ)||is(T==ℤ)) return mixin(text(`a `,op,` toR(b)`)); // TODO: improve
					else static if(is(T==bool)) return mixin(text(`a `,op,` to!R(b)`));
					else static assert(0);
				}else static if(is(T==R)){
					static if(is(S==ℚ)||is(S==ℤ)) return mixin(text(`toR(a) `,op,` b`));
					else static if(is(S==bool)) return mixin(text(`to!R(a) `,op,` b`));
					else static assert(0);
				}else static if(is(S==bool)) return compareImpl(ℤ(cast(int)a),b);
				else static if(is(T==bool)) return compareImpl(a,ℤ(cast(int)b));
				else static assert(0);
			}
			Louter: final switch(tag){
				static foreach(ltag;supportedTags){
					case ltag:
						final switch(r.tag){
							static foreach(rtag;supportedTags){
								static if((ltag==Tag.uintval||ltag==tag.intval)&&rtag==tag.zmodval||(rtag==Tag.uintval||rtag==Tag.intval)&&ltag==Tag.zmodval){
									case rtag: break Louter;
								}else{
									case rtag: return mixin(text(`compareImpl(`,ltag,`,r.`,rtag,`)`));
								}
							}
							static foreach(rtag;unsupportedTags){
								case rtag: break Louter;
							}
						}
				}
				static foreach(tag;unsupportedTags){
					case tag: break Louter;
				}
			}
			enforce(0,text("`",op,"` for types ",this.type," ",r.type," is not yet supported"));
			assert(0);
		}
		Value lt(Value r){ return compare!"<"(r); }
		Value le(Value r){ return compare!"<="(r); }
		Value gt(Value r){ return compare!">"(r); }
		Value ge(Value r){ return compare!">="(r); }
		Value eq(Value r){ return compare!"=="(r); }
		Value neq(Value r){ return compare!"!="(r); }
		Value floor(){
			final switch(tag){
				case Tag.qval: return makeInteger(.floor(qval));
				case Tag.zval,Tag.bval: return this;
				case Tag.intval,Tag.uintval: break;
				case Tag.zmodval: break;
				case Tag.fval: return makeInteger(.floor(fval.toℚ));
				case Tag.cval: break;
				case Tag.closure,Tag.array_,Tag.record,Tag.tval: break;
				case Tag.quval: return makeQuval(type==ℝ(true)?ℤt(true):type,new MemberFunctionQVal!"floor"(this));
			}
			enforce(0,text("`floor` for type ",this.type," is not yet supported"));
			assert(0);
		}
		Value ceil(){
			final switch(tag){
				case Tag.qval: return makeInteger(.ceil(qval));
				case Tag.zval,Tag.bval: return this;
				case Tag.intval,Tag.uintval: break;
				case Tag.zmodval: break;
				case Tag.fval: return makeInteger(.ceil(fval.toℚ)); // TODO: more efficient variant?
				case Tag.cval: break;
				case Tag.closure,Tag.array_,Tag.record,Tag.tval: break;
				case Tag.quval: return makeQuval(type==ℝ(true)?ℤt(true):type,new MemberFunctionQVal!"ceil"(this));
			}
			enforce(0,text("̈`ceil` for type ",this.type," is not yet supported"));
			assert(0);
		}
		Value realFunction(alias f)(){
			final switch(tag){
				case Tag.qval,Tag.zval,Tag.bval: return convertTo(ℝ(true)).realFunction!f();
				case Tag.fval: return makeReal(f(fval));
				case Tag.cval: break;
				case Tag.intval,Tag.uintval: break;
				case Tag.zmodval: break;
				case Tag.closure,Tag.array_,Tag.record,Tag.tval: break;
				case Tag.quval: return makeQuval(type==ℝ(true)?ℤt(true):type,new FunctionQVal!(v=>v.realFunction!f())(this));
			}
			enforce(0,text("real functions for type ",this.type," are not yet supported"));
			assert(0);
		}
		Value realFunction2(alias f)(Value b){
			auto a=this;
			if(!util.among(a.tag,Tag.qval,Tag.zval,Tag.bval,Tag.fval)||
			   !util.among(b.tag,Tag.qval,Tag.zval,Tag.bval,Tag.fval)){
				enforce(0,text("real binary functions for types `",a.type,"` and `",b.type,"` are not yet supported"));
			}
			if(a.tag!=Tag.fval) a=a.convertTo(ℝ(true));
			if(b.tag!=Tag.fval) b=b.convertTo(ℝ(true));
			enforce(a.tag==Tag.fval&&b.tag==Tag.fval,"cannot convert arguments to real numbers");
			return makeReal(f(a.fval,b.fval));
		}
		Value realFunction3(alias f)(Value b,Value c){
			auto a=this;
			if(!util.among(a.tag,Tag.qval,Tag.zval,Tag.bval,Tag.fval)||
			   !util.among(b.tag,Tag.qval,Tag.zval,Tag.bval,Tag.fval)||
			   !util.among(c.tag,Tag.qval,Tag.zval,Tag.bval,Tag.fval)){
				enforce(0,text("real ternary functions for types `",a.type,"`, `",b.type,"` and `",c.type,"` are not yet supported"));
			}
			if(a.tag!=Tag.fval) a=a.convertTo(ℝ(true));
			if(b.tag!=Tag.fval) b=b.convertTo(ℝ(true));
			if(c.tag!=Tag.fval) c=c.convertTo(ℝ(true));
			enforce(a.tag==Tag.fval&&b.tag==Tag.fval&&c.tag==Tag.fval,"cannot convert arguments to real numbers");
			return makeReal(f(a.fval,b.fval,c.fval));
		}
		Value sqrt(){ return realFunction!(.sqrt)(); }
		Value cbrt(){ return realFunction!(.cbrt)(); }
		Value hypot2(Value b){ return realFunction2!(.hypot)(b); }
		Value hypot3(Value b,Value c){ return realFunction3!(.hypot)(b,c); }
		Value exp(){ return realFunction!(.exp)(); }
		Value exp2(){ return realFunction!(.exp2)(); }
		Value expm1(){ return realFunction!(.expm1)(); }
		Value log(){ return realFunction!(.log)(); }
		Value log1p(){ return realFunction!(.log1p)(); }
		Value log10(){ return realFunction!(.log10)(); }
		Value log2(){ return realFunction!(.log2)(); }
		Value sin(){ return realFunction!(.sin)(); }
		Value asin(){ return realFunction!(.asin)(); }
		//Value csc(){ return realFunction!(.csc)(); }
		//Value acsc(){ return realFunction!(.acsc)(); }
		Value cos(){ return realFunction!(.cos)(); }
		Value acos(){ return realFunction!(.acos)(); }
		//Value sec(){ return realFunction!(.sec)(); }
		//Value asec(){ return realFunction!(.asec)(); }
		Value tan(){ return realFunction!(.tan)(); }
		Value atan(){ return realFunction!(.atan)(); }
		Value atan2(Value x){ return realFunction2!(.atan2)(x); }
		//Value cot(){ return realFunction!(.cot)(); }
		//Value acot(){ return realFunction!(.acot)(); }
		Value sinh(){ return realFunction!(.sinh)(); }
		Value asinh(){ return realFunction!(.asinh)(); }
		Value cosh(){ return realFunction!(.cosh)(); }
		Value acosh(){ return realFunction!(.acosh)(); }
		Value tanh(){ return realFunction!(.tanh)(); }
		Value atanh(){ return realFunction!(.atanh)(); }
		Value erf(){ return realFunction!(.erf)(); }
		Value erfc(){ return realFunction!(.erfc)(); }
		Value tgamma(){ return realFunction!(.tgamma)(); }
		Value lgamma(){ return realFunction!(.lgamma)(); }

		Value realFunctionFP(alias f,bool circular1,R a,R b,bool circular2,R c,R d,T...)(ℤ size,Expression type,T args){
			final switch(tag){
				case Tag.intval:
					enforce(circular1,"signed non-circular fixed-point functions are not yet supported");
					auto m=intval.nbits;
					enforce(0<=size&&size<=size_t.max,"number of bits is too large");
					auto n=size.to!size_t;
					enforce(a==0&&b==2*PI,"input ranges other than [0,2π) are not yet supported for circular signed fixed-point functions");
					static if(is(R==double)){
						auto x=a+intval.val.toDouble()/(2.0^^m-!circular1)*(b-a);
					}else static if(is(R==real)){
						auto x=a+intval.val.toReal()/(2.0^^m-!circular1)*(b-a);
					}
					static if(circular1){
						while(x<a) x+=b-a;
						while(x>b) x-=b-a;
					}
					if(x<a) x=a;
					if(x>b) x=b;
					if(isInt(type)){
						enforce(circular2&&c==0&&d==2*PI,"output ranges other than circular [0,2π) are not yet supported for signed fixed-point functions ");
						return makeInt(type.getClassical(),BitInt!true(n,.round(toℚ((f(x,args)-c)/(d-c))*ℚ(ℤ(2)^^n-ℤ(cast(int)!circular2)))));
					}else return makeUint(type.getClassical(),BitInt!false(n,.round(toℚ((f(x,args)-c)/(d-c))*ℚ(ℤ(2)^^n-ℤ(cast(int)!circular2)))));
				case Tag.uintval:
					auto m=uintval.nbits;
					enforce(0<=size&&size<=size_t.max,"number of bits is too large");
					auto n=size.to!size_t;
					static if(is(R==double)){
						auto x=a+uintval.val.toDouble()/(2.0^^m-!circular1)*(b-a);
					}else static if(is(R==real)){
						auto x=a+uintval.val.toReal()/(2.0^^m-!circular1)*(b-a);
					}else static assert(0);
					static if(circular1){
						while(x<a) x+=b-a;
						while(x>b) x-=b-a;
					}
					if(x<a) x=a;
					if(x>b) x=b;
					if(isInt(type)){
						enforce(circular2&&c==0&&d==2*PI,"output ranges other than circular [0,2π) are not yet supported for signed fixed-point functions ");
						return makeInt(type.getClassical(),BitInt!true(n,.round(toℚ((f(x,args)-c)/(d-c))*ℚ(ℤ(2)^^n-ℤ(cast(int)!circular2)))));
					}else return makeUint(type.getClassical(),BitInt!false(n,.round(toℚ((f(x,args)-c)/(d-c))*ℚ(ℤ(2)^^n-ℤ(cast(int)!circular2)))));
				case Tag.zmodval:
					break;
				case Tag.quval:
					static fun(T...)(Value v,T args){ return v.realFunctionFP!(f,circular1,a,b,circular2,c,d)(args); }
					return makeQuval(type,new FunctionQVal!(fun,ℤ,Expression,T)(this,size,type.getClassical(),args));
				case Tag.qval,Tag.zval,Tag.bval,Tag.fval,Tag.cval: break;
				case Tag.closure,Tag.array_,Tag.record,Tag.tval: break;
			}
			enforce(0,text("fixed-point functions for type ",this.type," are not yet supported"));
			assert(0);
		}
		enum zeroToOne=Seq!(false,0.0,1.0);
		enum minusOneToOne=Seq!(false,-1.0,1.0);
		enum angleRange=Seq!(true,0.0,2*PI);
		Value sinQ(ℤ size,Expression type){ return realFunctionFP!(.sin,angleRange,minusOneToOne)(size,type); }
		Value asinQ(ℤ size,Expression type){ return realFunctionFP!(.asin,minusOneToOne,angleRange)(size,type); }
		Value cosQ(ℤ size,Expression type){ return realFunctionFP!(.cos,angleRange,minusOneToOne)(size,type); }
		Value acosQ(ℤ size,Expression type){ return realFunctionFP!(.acos,minusOneToOne,angleRange)(size,type); }

		Value invQ(ℤ size,Expression type,R c){
			static R divQ(R x,R c){
				if(x<=c) return 1;
				return c/x;
			}
			return realFunctionFP!(divQ,zeroToOne,zeroToOne)(size,type,c);
		}

		Value classicalValue(Σ state){
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval,Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval,Tag.bval,Tag.tval]){
					case t:
						assert(isClassical);
						return this;
				}
				case Tag.closure:
					return makeClosure(type.getClassical(),Closure(closure.fun,closure.context?[closure.context.classicalValue(state)].ptr:null));
				case Tag.array_:
					return makeArray(type.getClassical(),array_.map!(x=>x.classicalValue(state)).array);
				case Tag.record:
					Record nrecord;
					foreach(k,v;record) nrecord[k]=v.classicalValue(state);
					return makeRecord(type.getClassical(),nrecord);
				case Tag.quval: return quval.get(state);
			}
		}
		bool asBoolean()in{
			assert(type==Bool(true),text(type));
		}do{
			return bval;
		}
		bool isℤ(){
			return isClassical()&&(type==ℤt(true)||type==Bool(true)||isFixedIntTy(type)||isℤmodTy(type));
		}
		ℤ asℤ()in{
			assert(isℤ());
		}do{
			if(type==ℤt(true)) return zval;
			if(auto intTy=isFixedIntTy(type)) return intTy.isSigned ? intval.val : uintval.val;
			if(isℤmodTy(type)) return zmodval.val;
			if(type==Bool(true)) return ℤ(cast(int)bval);
			enforce(0,text("converting `",type,"` to `!ℤ` not yet supported"));
			assert(0);
		}
		bool isℚ(){
			return isℤ()||type==ℚt(true);
		}
		ℚ asℚ()in{
			assert(isℚ());
		}do{
			if(type==ℚt(true)) return qval;
			return ℚ(asℤ());
		}
		bool isℝ(){
			return isℚ()||type==ℝ(true);
		}
		R asℝ()in{
			assert(isℝ());
		}do{
			if(type==ℝ(true)) return fval;
			static if(is(R==double)){
				return toDouble(asℚ());
			}else static if(is(R==real)){
				return toReal(asℚ());
			}else static assert(0);
		}
		bool isℂ(){
			return isℝ()||type==ℂ(true);
		}
		C asℂ()in{
			assert(isℂ());
		}do{
			if(type==ℂ(true)) return cval;
			return C(asℝ());
		}
		struct FormattingOptions{
			enum FormattingType{
				default_,
				dump,
			}
			FormattingType type;
		}
		private Expression memberType(Expression type){ // (the static type `type` with the lengths that this value has in place of the bound variables of its unions, e.g., `(𝔹×!𝔹)×!ℕ^1` for `((1,0),[0])` and `⋃[n:!ℕ]. (𝔹×!𝔹)×!ℕ^n`)
			import ast.type:freeIdentifiers;
			if(auto ct=cast(ClassicalTy)type) return memberType(ct.inner);
			if(cast(UnionTy)this.type&&tag==Tag.array_) return array_[1].memberType(type);
			if(auto ut=cast(UnionTy)type) return memberType(ut.cod);
			if(!type.freeIdentifiers.any!(id=>!id.meaning)) return type;
			if(tag==Tag.array_){
				if(auto tt=cast(TupleTy)type) if(tt.length==array_.length) return tupleTy(iota(array_.length).map!(i=>array_[i].memberType(tt[i])).array);
				if(auto vt=cast(VectorTy)type) return vectorTy(array_.length?array_[0].memberType(vt.next):vt.next,LiteralExp.makeInteger(array_.length));
				if(auto at=cast(ArrayTy)type) return arrayTy(array_.length?array_[0].memberType(at.next):at.next);
			}
			auto r=type.isClassical()?this.type.getClassical():this.type.getQuantum(); // (e.g., `uint[2]` for `uint[n]`)
			return r?r:type;
		}
		string toStringImpl(FormattingOptions opt,Expression view=null){ // (`view`: the static type of the value, which can differ from `type`, e.g., `!ℕ^2` for a value of type `!𝔹×!ℕ`)
			if(!type) return "Value.init";
			if(isTypeTy(type)||isQNumericTy(type)) return tag==Tag.tval&&tval?tval.toString():"_";
			if(cast(UnionTy)type&&tag==Tag.array_) return array_[1].toStringImpl(opt,view); // (the member, see `Interpreter.convertUnion`)
			final switch(tag){
				static foreach(t;[Tag.cval,Tag.fval]){
					case t:
						import util.float_:toStringRT;
						return toStringRT(mixin(text(t)));
				}
				static foreach(t;[Tag.qval,Tag.zval,Tag.intval,Tag.uintval,Tag.zmodval]){
					case t:
						return text(mixin(text(t)));
				}
				case Tag.bval: return bval?"1":"0";
				case Tag.tval: return tval?tval.toString():"type";
				case Tag.closure: return text("⟨",text(closure.fun)[4..$],(closure.context?text(",",closure.context.toStringImpl(opt)):""),"⟩");
				case Tag.array_:
					while(cast(ClassicalTy)view) view=(cast(ClassicalTy)view).inner;
					if(cast(UnionTy)view) view=memberType(view);
					if(!(cast(ArrayTy)view||cast(VectorTy)view||cast(TupleTy)view&&(cast(TupleTy)view).length==array_.length)) view=null;
					auto ty=view?view:type;
					Expression elementView(size_t i){
						if(auto at=cast(ArrayTy)view) return at.next;
						if(auto vt=cast(VectorTy)view) return vt.next;
						if(auto tt=cast(TupleTy)view) return tt[i];
						return null;
					}
					auto elements=iota(array_.length).map!(i=>array_[i].toStringImpl(opt,elementView(i))).join(",");
					bool uniform=cast(ArrayTy)ty||cast(VectorTy)ty; // (`[…]` if the elements have the same type, `(…)` for other tuples)
					if(auto tt=cast(TupleTy)ty) uniform=tt.length&&tt.runs.all!(run=>run.type==tt[0]);
					if(uniform) return text("[",elements,"]");
					return text("(",elements,array_.length==1?",":"",")");
				case Tag.record:
					auto r="{";
					foreach(k,v;record) r~=text(k," ↦ ",v.toStringImpl(opt),",");
					return r.length!=1?r[0..$-1]~"}":"{}";
				case Tag.quval: return quval.toString();
			}
		}
		JSONValue toJSON()in{
			assert(isClassical(),text(this));
		}do{
			static JSONValue integer(ℤ x){
				if(long.min<=x&&x<=long.max) return JSONValue(x.toLong());
				return JSONValue(text(x));
			}
			static JSONValue real_(R x){
				return isFinite(x)?JSONValue(cast(double)x):JSONValue(null);
			}
			if(isTypeTy(type)||isQNumericTy(type)) return JSONValue(["type": "type"]);
			if(cast(UnionTy)type&&tag==Tag.array_) return array_[1].toJSON();
			final switch(tag){
				case Tag.cval: return JSONValue(["type": JSONValue("complex"), "re": real_(cval.re), "im": real_(cval.im)]);
				case Tag.fval: return real_(fval);
				case Tag.qval: return JSONValue(["type": "rational", "n": text(qval.num), "d": text(qval.den)]);
				case Tag.zval: return integer(zval);
				case Tag.intval: return integer(intval.val);
				case Tag.uintval: return integer(uintval.val);
				case Tag.zmodval: return integer(zmodval.val);
				case Tag.bval: return JSONValue(bval);
				case Tag.tval: return JSONValue(["type": "type"]);
				case Tag.closure: return JSONValue(["type": "function"]);
				case Tag.array_: return JSONValue(array_.map!(x=>x.toJSON()).array);
				case Tag.record: return JSONValue(["type": "context"]);
				case Tag.quval: assert(0);
			}
		}
		string toBasisStringImpl(Expression view=null)in{
			assert(isClassical(),text(this));
		}do{
			return text("|",toStringImpl(FormattingOptions.init,view),"⟩");
		}
		string toString(){
			return text(toStringImpl(FormattingOptions.init),":",type);
		}
	}
	static assert(Value.type_.offsetof==0&&Value.tag_.offsetof==Type.sizeof);
	static assert(Value.sizeof==Value.bits.offsetof+Value.bits.sizeof);
	static Value makeTuple(Expression type,Value[] tuple)in{
		assert(!!cast(TupleTy)type||cast(ArrayTy)type||cast(VectorTy)type||cast(VariadicTy)type||cast(UnionTy)type);
	}do{
		Value r;
		r.type=type;
		enforce(r.tag==Value.Tag.array_);
		r.array_=tuple;
		return r;
	}
	alias makeArray=makeTuple;
	// `size` evaluates sizes that are not known statically (e.g., generic parameters)
	static Value makeDummy(Expression type,scope Value delegate(Expression) size){
		size_t sizeOf(Expression e){
			if(auto v=e.asIntegerConstant()) return smallValue(v.get());
			return smallValue(size(e).asℤ());
		}
		Value zero(Expression ty){
			if(ty==Bool(false)||ty==Bool(true)) return makeBool(false);
			if(auto it=isFixedIntTy(ty)){
				auto nbits=sizeOf(it.bits);
				if(it.isSigned) return makeInt(ty.getClassical(),BitInt!true(nbits,ℤ(0)));
				return makeUint(ty.getClassical(),BitInt!false(nbits,ℤ(0)));
			}
			if(auto zmodTy=isℤmodTy(ty)){
				auto N=sizeOf(zmodTy.N);
				if(zmodTy.isStar) enforce(N!=0,"argument of `ℤstar` cannot be `0`");
				return makeℤmod(ty.getClassical(),ℤmod(N.ℤ,0.ℤ)); // TODO: use 1 for ℤstar?
			}
			if(auto vec=cast(VectorTy)ty){
				auto n=sizeOf(vec.num);
				return makeArray(ty.getClassical(),iota(n).map!(i=>zero(vec.next)).array);
			}
			if(auto tpl=ty.isTupleTy()){
				auto cty=ty.getClassical();
				return makeTuple(cty,iota(tpl.length).map!(i=>zero(tpl[i])).array);
			}
			if(cast(ArrayTy)ty) return makeArray(ty.getClassical(),[]);
			if(isNumericTy(ty)!=NumericType.none) return makeInteger(ℤ(0)).convertTo(ty.getClassical());
			enforce(0,text("`__dummy` not yet supported for type `",ty,"`"));
			assert(0);
		}
		return zero(type).convertTo(type);
	}
	static bool hasDummy(Expression type){ // (whether `makeDummy` supports the type)
		if(isNumericTy(type)!=NumericType.none||isFixedIntTy(type)||isℤmodTy(type)||cast(ArrayTy)type) return true;
		if(auto vec=cast(VectorTy)type) return hasDummy(vec.next);
		if(auto tpl=type.isTupleTy()) return iota(tpl.length).all!(i=>hasDummy(tpl[i]));
		return false;
	}
	static Value zeroLike(Value v,scope Value delegate(Expression) size){ // (of the shape of `v`, e.g., in place of a component that a quantum index selects)
		if(v.tag==Value.Tag.array_) return makeArray(v.type,v.array_.map!(e=>zeroLike(e,size)).array);
		return makeDummy(v.type,size);
	}
	static Value withDummies(Value v){ // (`v` with dummies in place of its components that are being replaced, e.g., the copy of `x` that a closure captures for `[dup(x[i]) for i in 1..10]` in `with t:=H(x[0]) { … }`, which does not access them, as the copy in HQIR, see `ast.semantic_.captureComponentAggregate`)
		static bool hasHoles(ref Value v){
			if(!v.isValid) return true;
			if(v.tag!=Value.Tag.array_||cast(UnionTy)v.type) return false;
			foreach(ref e;v.array_) if(hasHoles(e)) return true;
			return false;
		}
		if(!v.isValid||!hasHoles(v)) return v;
		ptrdiff_t sibling=-1; // (an element that is not being replaced, whose shape the dummies of a vector or an array take)
		foreach(k,ref e;v.array_) if(e.isValid){ sibling=k; break; }
		auto ty=v.type;
		while(auto ct=cast(ClassicalTy)ty) ty=ct.inner;
		Value[] elements;
		foreach(k,ref e;v.array_){
			if(e.isValid){
				elements~=withDummies(e);
				continue;
			}
			if(!cast(TupleTy)ty&&sibling>=0){
				elements~=dummyLike(withDummies(v.array_[sibling]));
				continue;
			}
			Expression ety=null;
			if(auto at=cast(ArrayTy)ty) ety=at.next;
			else if(auto vt=cast(VectorTy)ty) ety=vt.next;
			else if(auto tt=cast(TupleTy)ty) ety=tt[k];
			enforce(!!ety,text("cannot determine type of dummy value in `",v.type,"`"));
			if(v.isClassical()) ety=ety.getClassical();
			elements~=dummyOfType(ety);
		}
		return makeArray(v.type,elements);
	}
	static Value dummyLike(Value v){ // (zeros of the shape and type of `v`, see `withDummies`: also of classical numbers, unlike `zeroLike`)
		final switch(v.tag){
			case Value.Tag.array_:
				Value[] elements;
				foreach(ref e;v.array_) elements~=dummyLike(e);
				return makeArray(v.type,elements);
			case Value.Tag.zval: return makeInteger(ℤ(0)).convertTo(v.type);
			case Value.Tag.qval: return makeRational(ℚ(0)).convertTo(v.type);
			case Value.Tag.fval: return makeReal(0).convertTo(v.type);
			case Value.Tag.cval: return makeComplex(C(0)).convertTo(v.type);
			case Value.Tag.bval: return makeBool(false).convertTo(v.type);
			case Value.Tag.intval,Value.Tag.uintval,Value.Tag.zmodval,Value.Tag.quval: return dummyOfType(v.type);
			case Value.Tag.tval,Value.Tag.closure,Value.Tag.record: enforce(0,text("dummy value of type `",v.type,"` not yet supported")); assert(0);
		}
	}
	static Value dummyOfType(Expression type){ // (zeros of type `type`, see `withDummies`: also of classical numbers, unlike `makeDummy`)
		if(type==ℕt(true)||type==ℤt(true)) return makeInteger(ℤ(0)).convertTo(type);
		if(type==ℚt(true)) return makeRational(ℚ(0)).convertTo(type);
		if(type==ℝ(true)) return makeReal(0).convertTo(type);
		if(type==ℂ(true)) return makeComplex(C(0)).convertTo(type);
		auto ty=type;
		while(auto ct=cast(ClassicalTy)ty) ty=ct.inner;
		if(auto vec=cast(VectorTy)ty){
			auto n=vec.num.asIntegerConstant();
			enforce(!!n,text("cannot determine size `",vec.num,"` of dummy value"));
			auto ety=type.isClassical()?vec.next.getClassical():vec.next;
			Value[] elements;
			foreach(k;0..smallValue(n.get())) elements~=dummyOfType(ety);
			return makeArray(type,elements);
		}
		if(auto tpl=ty.isTupleTy()){
			Value[] elements;
			foreach(k;0..tpl.length) elements~=dummyOfType(type.isClassical()?tpl[k].getClassical():tpl[k]);
			return makeTuple(type,elements);
		}
		return makeDummy(type,(Expression size){ enforce(0,text("cannot determine size `",size,"` of dummy value")); return Value.init; });
	}
	alias makeVector=makeTuple;
		static Value makeRecord(Record record){
		Value r;
		r.type=contextTy(false);
		enforce(r.tag==Value.Tag.record);
		emplace(&r.record,record);
		return r;
	}
	static Value makeRecord(Expression type,Record record){
		Value r;
		r.type=type;
		enforce(r.tag==Value.Tag.record);
		emplace(&r.record,record);
		return r;
	}
	static Value makeClosure(Expression type,Closure closure){
		Value r;
		r.type=type;
		enforce(r.tag==Value.Tag.closure);
		emplace(&r.closure,closure);
		return r;
	}
	static Value makeQuval(Expression type,QVal quval){
		Value r;
		r.type=type;
		enforce(r.tag==Value.Tag.quval);
		r.quval=quval;
		return r;
	}
	static Value makeComplex(C value){
		enforce(!isNaN(value.re)&&!isNaN(value.im),text("invalid argument"));
		enforce(value.re<R.infinity&&value.im<R.infinity,text("positive floating point overflow"));
		enforce(value.re>-R.infinity&&value.im>-R.infinity,text("negative floating point overflow"));
		Value r;
		r.type=ℂ(true);
		r.cval=value;
		return r;
	}
	static Value makeReal(R value){
		enforce(!isNaN(value),text("invalid argument"));
		enforce(value<R.infinity,text("positive floating point overflow"));
		enforce(value>-R.infinity,text("negative floating point overflow"));
		Value r;
		r.type=ℝ(true);
		r.fval=value;
		return r;
	}
	static Value makeRational(ℚ value){
		Value r;
		r.type=ℚt(true);
		emplace(&r.qval,value);
		return r;
	}
	static Value makeInteger(ℤ value){
		Value r;
		r.type=ℤt(true);
		emplace(&r.zval,value);
		return r;
	}
	static Value makeInt(Expression type,BitInt!true value){
		Value r;
		r.type=type;
		assert(r.tag==Value.Tag.intval,text(type));
		emplace(&r.intval,value);
		return r;
	}
	static Value makeUint(Expression type,BitInt!false value){
		Value r;
		r.type=type;
		assert(r.tag==Value.Tag.uintval);
		emplace(&r.uintval,value);
		return r;
	}
	static Value makeℤmod(Expression type,ℤmod value){
		Value r;
		r.type=type;
		assert(r.tag==Value.Tag.zmodval);
		emplace(&r.zmodval,value);
		return r;
	}
	static Value makeBool(bool value){
		Value r;
		r.type=Bool(true);
		r.bval=value;
		return r;
	}
	static Value nullValue(){
		return Value.init;
	}
	static Value typeValue(Expression value)in{
		assert(isType(value)||isQNumeric(value));
	}do{
		Value r;
		r.type=value.type;
		r.tval=value;
		return r;
	}
	static Value π(){ return makeReal(PI); }

	alias Σ=Sigma;
	struct Sigma{
		alias Ref=size_t;
		HashMap!(Ref,Value,(a,b)=>a==b,a=>a,Storage.compact,false) qvars;
		Σ dup(){ return Σ(qvars.dup); }
		static Ref curRef=0;
		Ref assign(Ref ref_,Value v){
			qvars[ref_]=v.classicalValue(this);
			return ref_;
		}
		void forget(Ref ref_){
			qvars.remove(ref_);
		}
		void forget(Ref ref_,Value v){
			auto val=qvars[ref_];
			enforce(val.isRepresentedBy(v.classicalValue(this)),"bad forget"); // TODO: better error reporting
			forget(ref_);
		}
		hash_t toHash(){ return qvars.toHash(); }
		void relabel(MapSX!(Ref,Ref) relabeling){
			typeof(qvars) nqvars; // TODO: apply permutation in place
			foreach(ref_,qvar;qvars){
				if(auto to = relabeling.getPtr(ref_)) nqvars[*to]=qvar;
				else nqvars[ref_]=qvar;
			}
			qvars=nqvars;
		}
		struct Sortable{
			Q!(Ref,Value)[] values;
			private static int cmp(Value a,Value b){
				enforce(a.type==b.type,format("encountered incomparable values for output sorting: `%s` vs `%s`",a.type,b.type));
				if(util.among(a.tag,Value.Tag.closure,Value.Tag.record)) return 0; // TODO: compare those
				return a.lt(b).neqZImpl?-1:a.eq(b).neqZImpl?0:1;
			}
			int opCmp(Sortable rhs){
				if(values.length!=rhs.values.length) return 0;
				//enforce(values.length==rhs.values.length);
				foreach(i;0..values.length){
					enforce(values[i][0]==rhs.values[i][0],format("encountered incompatible locations for output sorting: `%s` vs `%s`",values[i][0],rhs.values[i][0]));
					int current=cmp(values[i][1],rhs.values[i][1]);
					if(current!=0) return current;
				}
				return 0;
			}
			string toStringImpl(FormattingOptions opt){
				if(!values.length) return "|⟩";
				return values.map!(t=>text("|",t[1].toStringImpl(opt),"⟩",lowNum(t[0]))).join("⊗");
			}
		}
		Sortable toSortable(){
			Q!(Ref,Value)[] values;
			foreach(k,v;qvars) values~=q(k,v);
			sort!"a[0]<b[0]"(values);
			return Sortable(values);
		}
		string toStringImpl(FormattingOptions opt){
			return toSortable().toStringImpl(opt);
		}
		string toString(){ return toStringImpl(FormattingOptions.init); }
	}
	static QState empty(){
		auto r=QState.init;
		r.unreachable=true;
		return r;
	}
	static QState unit(){
		QState qstate;
		qstate.state[Σ.init]=C(1.0);
		return qstate;
	}
	QState pushFrame(){
		Record nvars,nnvars;
		foreach(k,v;vars) nvars[k]=v.inFrame();
		nnvars["`parent"]=makeRecord(nvars);
		return QState(state,nnvars,[],unreachable,ghostDepth,nothingLeft);
	}
	QState popFrame(QVar[] previousPopFrameCleanup){
		foreach(qvar;popFrameCleanup) qvar.forget(this);
		auto frame=vars["`parent"];
		enforce(frame.tag==Value.Tag.record,"frame is a bad value");
		Record nvars=frame.record.dup;
		return QState(state,nvars,previousPopFrameCleanup,unreachable,ghostDepth,nothingLeft);
	}
	static Value inFrame(Value v){
		return v.inFrame();
	}
	void passParameter(string prm,bool isConst,Value rhs){
		enforce(prm!in vars,"parameter already defined");
		bool cleanUp=isConst;
		vars[prm]=rhs.toVar(this,cleanUp); // TODO: this may be inefficient (it iterates over arrays to check whether components are variables)
	}
	void passContext(FunctionDef fd,Value rhs){
		enforce(!!fd.ftype);
		auto captureAnnotation=fd.ftype.captureAnnotation;
		bool isMoved=captureAnnotation==CaptureAnnotation.moved||captureAnnotation==CaptureAnnotation.once;
		enforce(rhs.tag==Value.Tag.record);
		foreach(meaning;contextDecls(fd)){ // (with the component captures that the context holds instead of their aggregates, see `ast.semantic_.captureComponent`)
			auto name=meaning.getName;
			enforce(name in rhs.record,text("missing capture ",name," in ",rhs.record));
			auto val=rhs.record[name];
			if(!cast(ComponentCaptureDecl)meaning&&fd.isConsumedCapture(meaning)){
				if(isMoved) rhs.record.remove(name);
				else val=dupValue(val); // (a classical value, whose components the function can change in place, e.g., `xs` in `f:=()qfree{ xs[0]+=1; return xs; };`, while the context keeps it for the next call)
			}
			vars[name]=val;
		}
		auto ctx=fd.contextName;
		enforce(ctx!in vars,"context already defined");
		vars[ctx]=rhs;
	}
	Value call(FunctionDef fun,Value thisExp,Value arg,Scope sc,Value* context,Expression type,Location loc){
		Value fix(Value arg){ // TODO: improve simulator so this is not needed
			if(type.isClassical()&&!arg.isClassical()) arg=measure(arg,false);
			return arg;
		}
		enforce(!thisExp.isValid,"method calls not yet supported");
		if(string prim=isPrimitive(fun)){
			Expression argType=null; // (the static type of the argument of `print`, e.g., `!ℕ^2` for a value of type `!𝔹×!ℕ`)
			if(prim=="print"&&fun.params.length==1) argType=closeType(fun.params[0].vtype,(Identifier id){
				if(context&&context.tag==Value.Tag.record&&id.name in context.record) return context.record[id.name];
				return Value.init;
			});
			return callPrimitive(prim, arg, type, loc, argType);
		}
		enforce(fun.body_,text("need function body to simulate function ",fun));
		auto vacuum=ghost&&!state.length&&type.isClassical()&&arg.isClassical()&&(!context||context.isClassical()); // (the operations on the quantum data of a ghost state failed, see `map`, but the call does not read them)
		if(vacuum) state[Σ.init]=C(1.0);
		scope(exit) if(vacuum) state=typeof(state).init;
		auto ncur=pushFrame();
		enforce(!fun.isConstructor,"constructor calls not yet supported");
		if(fun.boolAttribute(Id.s!"trace")){
			string[2] paren = fun.isSquare ? ["[", "]"] : arg.tag==Value.Tag.array_ ? ["", ""] : ["(", ")"];
			string name = fun.getName;
			if(name.length==0) {
				auto parent = fun;
				while(parent && parent.getName.length==0) parent = parent.scope_.getFunction();
				name = (parent ? parent.getName : "") ~ ".lambda";
			}
			FormattingOptions opt = {type: FormattingType.dump};
			writeln(name ~ paren[0] ~ arg.toStringImpl(opt) ~ paren[1]);
			stdout.flush();
		}
		if(fun.isNested||context){
			assert(!!context);
			ncur.passContext(fun,*context);
		}
		if(fun.isTuple){
			enforce(arg.tag==Value.Tag.array_,"argument is not a tuple");
			foreach(i,prm;fun.params)
				ncur.passParameter(prm.getName,prm.isConst,inFrame(arg.array_[i])); // TODO: faster: parallel assignment to parameters
		}else{
			assert(fun.params.length==1,"encountered wrong number of parameters");
			ncur.passParameter(fun.params[0].getName,fun.params[0].isConst,inFrame(arg));
		}
		auto intp=Interpreter!QState(fun,fun.body_,ncur,true);
		auto nnstate=QState.empty();
		nnstate.popFrameCleanup=ncur.popFrameCleanup;
		try{
			runWithStack((){ intp.runFun(nnstate); });
		}catch(LocalizedException ex){
			ex.stackTrace~=FrameInfo(fun, loc);
			throw ex;
		}
		this=nnstate.popFrame(this.popFrameCleanup);
		return fix(nnstate.vars["`value"]);
	}
	Value callPrimitive(string prim, Value arg, Expression type, Location loc, Expression argType=null){
		switch(prim){
			case "dump":
				dump(0);
				stdout.flush();
				return makeTuple(.unit,[]);
			case "exit":
				enforce(0, "terminated by exit call");
				assert(0);
			case "dup":
				return arg.dup(this);
			case "captures": // (takes a closure apart, for the reversal of the function that created it, see `ast.reverse.lowerClosureDefine`)
				enforce(arg.tag==Value.Tag.closure,"bad argument to `captures`");
				auto captured=arg.closure.captures;
				auto tt=type.isTupleTy();
				auto separate=tt&&captured.length!=1;
				static string definition(Location loc){ // (without the name of the function)
					import std.string:indexOf,stripRight;
					auto i=loc.rep.indexOf('(');
					return (i<0?loc.rep:loc.rep[i..$]).stripRight(";");
				}
				auto created=definition(arg.closure.fun.loc)==definition(loc); // (`loc`: of the function that the reversed function creates, whose copies keep its text)
				enforce(created&&captured.length&&(!separate||tt.length==captured.length)&&(separate||captured.length==1),"the function is not a result of the reversed function");
				if(!separate) return *captured[0];
				return makeTuple(type,captured.map!(v=>*v).array);
			case "vector":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `vector`");
				return vector(type, arg[ℤ(0)], arg[ℤ(1)]);
			case "M":
				return measure(arg);
			case "H":
				return H(arg);
			case "X":
				return X(arg);
			case "Y":
				return Y(arg);
			case "Z":
				return Z(arg);
			case "P":
				return phase(arg);
			case "rX":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `rX`");
				return rX(arg[ℤ(0)], arg[ℤ(1)]);
			case "rY":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `rY`");
				return rY(arg[ℤ(0)], arg[ℤ(1)]);
			case "rZ":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `rZ`");
				rZ(arg[ℤ(0)], arg[ℤ(1)].dup(this)).forget(this);
				return makeTuple(.unit,[]);
			case "print": {
				final switch(.opt.printFormat){
					case PrintFormat.pretty:
						FormattingOptions opt={type: FormattingType.dump};
						writeln(arg.toStringImpl(opt,argType)); stdout.flush();
						break;
					case PrintFormat.jsonStream:
						JSONValue event=["event": JSONValue("print"), "value": arg.toJSON()];
						writeln(event); stdout.flush();
						break;
				}
				return makeTuple(.unit,[]);
			}
			case "int.gcd":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `gcd`");
				enforce(arg.array_[0].isℤ && arg.array_[1].isℤ,"bad arguments to `gcd`");
				return makeInteger(gcd(arg.array_[0].asℤ,arg.array_[1].asℤ));
			case "rational.qtond":
				switch(arg.tag) with(Value.Tag){
					case qval: return makeTuple(tupleTy([ℤt(true),ℤt(true)]), [makeInteger(arg.qval.num),makeInteger(arg.qval.den)]);
					case zval,bval: return makeTuple(tupleTy([arg.type,ℤt(true)]), [arg,makeInteger(1.ℤ)]);
					default: enforce(0, "bad argument to `qtond`"); assert(0);
				}
			case "rational.qfromnd":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `qfromnd`");
				return arg.array_[0]/arg.array_[1];
			static foreach(f;["floor","ceil","sqrt","cbrt","exp","exp2","expm1","log","log1p","log10","log2","sin","asin","cos","acos","tan","atan","sinh","asinh","cosh","acosh","tanh","atanh","erf","erfc","tgamma","lgamma"]){
				case "real." ~ f:
					return mixin(`arg.`~f)();
			}
			static foreach(f;["atan2","hypot2"]){
				case "real." ~ f:
					enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `"~f~"`");
					return mixin(`arg[ℤ(0)].`~f)(arg[ℤ(1)]);
			}
			static foreach(f;["hypot3"]){
				case "real." ~ f:
					enforce(arg.tag==Value.Tag.array_ && arg.array_.length==3,"wrong number of arguments passed to `"~f~"`");
					return mixin(`arg[ℤ(0)].`~f)(arg[ℤ(1)],arg[ℤ(2)]);
			}
			static foreach(f;["sin","asin","cos","acos"]){
				case "qfixed."~f:
					enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments passed to `rZ`");
					return mixin(`arg[ℤ(1)].`~f~`Q`)(arg[ℤ(0)].asℤ(), type);
			}
			case "complex.ctori":
				enforce(arg.isℂ,"bad argument to `ctori`");
				enforce(type==tupleTy([ℝ(true),ℝ(true)]),"bad type for `ctori` (should be `!ℂ→!ℝ×!ℝ`");
				auto cval=arg.asℂ;
				return makeArray(type,[makeReal(cval.re),makeReal(cval.im)]);
			case "complex.cfromri":
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==2,"wrong number of arguments bassed to `cfromri`");
				enforce(arg.array_[0].isℝ&&arg.array_[1].isℝ,"bad arguments passed to `complex.cfromri`");
				return makeComplex(C(arg.array_[0].asℝ,arg.array_[1].asℝ));
			case "qfixed.inv": {
				enforce(arg.tag==Value.Tag.array_ && arg.array_.length==3,"wrong number of arguments passed to `qfixed.inv`");
				QState.Value n = arg[ℤ(0)];
				QState.Value x = arg[ℤ(1)];
				auto c = arg[ℤ(2)].asℝ();
				enforce(0 <= c, "`invQ` argument negative");
				return x.invQ(n.asℤ(), type, c);
			}
			default:
				enforce(0, text("primitive `",prim,"` not supported"));
				assert(0);
		}
	}
	Value call(Value fun,Value arg,Expression type,Location loc){
		enforce(fun.tag==Value.Tag.closure,"bad value for function in call");
		bool cleanup=false;
		if(auto ft=cast(FunTy)fun.type){
			auto context=fun.closure.context;
			if(context&&ft.captureAnnotation==CaptureAnnotation.const_){ // non-linear function
				if(auto cvar=fun.closure.fun.context){ // can be null if function has no body
					fun=fun.dup(this); // TODO: avoid this
					cleanup=true;
				}
			}
		}
		scope(exit) if(cleanup) fun.forget(this); // TODO: avoid this
		return call(fun.closure.fun,nullValue,arg,null,fun.closure.context,type,loc);
	}
	QState assertTrue(Value val)in{
		assert(val.type==Bool(true));
	}do{
		if(!val.asBoolean) enforce(0,"assertion failure");
		return this;
	}
	Value readLocal(string s,bool constLookup){
		enforce(s in vars,text("variable `",s,"` not found"));
		auto r=vars[s];
		if(!constLookup) vars.remove(s);
		return r;
	}
	static Value readField(Value r,string s,bool constLookup){
		assert(r.type==contextTy(false));
		auto res=r.record[s];
		if(!constLookup&&!res.isClassical()) r.record.remove(s); // TODO: ok?
		return res;
	}
	Value makeFunction(FunctionDef fd,Value* context){
		return makeClosure(fd.ftype,Closure(fd,context));
	}
	Value makeFunction(FunctionDef fd,Scope sc,bool constLookup=false,scope Value delegate(Expression) eval=null,Identifier[] recaptures=null){ // (`eval`: of the expressions of the defining function, for component captures, see `buildContextFor`)
		Value* context=null;
		if(fd.isNested) context=[buildContextFor(this,fd,sc,constLookup,eval,recaptures)].ptr;
		return makeFunction(fd,context);
	}
	void declareFunction(FunctionDef fd,scope Value delegate(Expression) eval=null){
		vars[fd.getName]=nullValue;
		auto result=makeFunction(fd,fd.scope_,false,eval);
		assert(result.tag==Value.Tag.closure);
		if(result.closure.context){
			assert(result.closure.context.tag==Value.Tag.record);
			foreach(k,ref v;result.closure.context.record)
				if(!v.isValid) enforce(0,"invalid nested function");
		}
		vars[fd.getName]=result;
	}
	static Value ite(Value cond,Value then,Value othw)in{
		//assert(then.type.getClassical==othw.type.getClassical,text(then.type," ",othw.type)); // TODO
		assert(cond.type is Bool(false));
	}do{
		if(!then.isValid||!othw.isValid) return Value.init; // (a hole that the replacement of another component left, e.g., at `x[j][1]` for the read of `x[i][0]` with a quantum `i` in `(x[i][0],x[j][1]):=…`, which reads the rows elementwise, see `Value.opIndex`)
		auto type=then.type;
		final switch(Value.getTag(type)){
			case Value.Tag.array_:
				enforce(then.tag==Value.Tag.array_&&othw.tag==Value.Tag.array_,"incompatible values in branches of quantum if-then-else expression");
				enforce(then.array_.length==othw.array_.length,"encountered quantum-dependent tuples lengths");
				if(cast(UnionTy)type){ // (the witness is classical, see `Interpreter.convertUnion`)
					enforce(then.array_[0]==othw.array_[0],"encountered quantum-dependent witness of a union");
					return makeArray(type,[then.array_[0],ite(cond,then.array_[1],othw.array_[1])]);
				}
				//return makeArray(type,zip(then.array_,othw.array_).map!(x=>ite(cond,x[0],x[1])).array);
				Value[] values;
				foreach(i;0..then.array_.length) values~=ite(cond,then.array_[i],othw.array_[i]);
				return makeArray(type,values);
			case Value.Tag.closure: enforce(0,"quantum-conditional closures not yet supported"); assert(0);
			case Value.Tag.record: enforce(0,"quantum-conditional closures not yet supported"); assert(0);
			case Value.Tag.uintval,Value.Tag.intval,Value.Tag.zmodval,Value.Tag.bval:
				type=type.getQuantum();
				enforce(isQuantum(type));
				goto case;
			case Value.Tag.quval: return makeQuval(type,new IteQVal(cond,then.convertTo(type),othw.convertTo(type)));
			case Value.Tag.cval,Value.Tag.fval,Value.Tag.qval,Value.Tag.zval,Value.Tag.tval:
				enforce(0,"bad type for quantum if-then-else expression");
				assert(0);
		}
	}
	Value makeQVar(Value v)in{
		assert(!v.isClassical());
	}do{
		v=v.consumeOnRead();
		auto ref_=Σ.curRef++;
		static Σ addVariable(Σ s,Σ.Ref ref_,Value v){
			enforce(ref_ !in s.qvars,text("tried to redefine variable at location `%s`",ref_));
			s.assign(ref_,v);
			return s;
		}
		this=map!addVariable(ref_,v);
		return makeQuval(v.type,new QVar(ref_));
	}
	private void assignTo(Σ.Ref var,Value rhs){
		static Σ assign(Σ s,Σ.Ref var,Value rhs){
			s.assign(var,rhs);
			return s;
		}
		this=map!(assign,false)(var,rhs);
	}
	private void forget(Σ.Ref var,Value rhs){
		if(ghost) return forget(var); // (the value may differ in a ghost state)
		static Σ forgetImpl(Σ s,Σ.Ref var,Value rhs){
			s.forget(var,rhs);
			return s;
		}
		this=map!forgetImpl(var,rhs);
	}
	private void forget(Σ.Ref var){
		static Σ forgetImpl(Σ s,Σ.Ref var){
			s.forget(var);
			return s;
		}
		this=map!forgetImpl(var);
	}
	void release(Value v){ // (`v` is a computed value that is not read, e.g., `f(x)[1]` for the lookup `f(x)[0]`: the variables that a read of it would remove, see `QVar.consumeOnRead`, leave the state)
		if(!v.isValid||unreachable) return;
		switch(v.tag){
			case Value.Tag.array_: foreach(ref c;v.array_) release(c); return;
			case Value.Tag.record: foreach(k,ref c;v.record) release(c); return;
			case Value.Tag.closure: if(v.closure.context) release(*v.closure.context); return;
			case Value.Tag.quval: break;
			default: return;
		}
		if(auto qvar=cast(QVar)v.quval){
			if(qvar.consumedOnRead) forget(qvar.ref_);
			return;
		}
		if(cast(QConst)v.quval) return;
		static Σ read(Σ s,Value v){
			v.classicalValue(s);
			return s;
		}
		foreach(k,_;state){ // (whether a read removes any variables)
			auto s=k.dup;
			try v.classicalValue(s);
			catch(Exception) break;
			if(s.qvars.length==k.qvars.length) return;
			break;
		}
		this=map!read(v);
	}
	static if(language==silq){
		void forgetVars(Declaration[] forgottenVars,bool keepWitnesses=false){ // (`keepWitnesses`: the classical locals, which `closeScope` forgets after the conversions of the merged variables, which read them for the witnesses of unions, see `readByMerge`)
			if(unreachable) return;
			foreach(var;forgottenVars){
				static if(language==silq) if(readByMerge(var)&&(keepWitnesses||var.getName !in vars)) continue; // (or forgotten by `closeScope`)
				auto name=var.getName;
				vars[name].forget(this);
				vars.remove(name);
			}
		}
	}
	void assignTo(ref Value var,Value rhs){
		var.assign(this,rhs);
	}
	void catAssignTo(ref Value var,Value rhs){
		rhs=rhs.toVar(this,false);
		enforce(var.tag==QState.Value.Tag.array_&&rhs.tag==QState.Value.Tag.array_,"bad values for concat assignment");
		var.type=simConcatType(var.type,rhs.type);
		enforce(var.type&&var.tag==QState.Value.Tag.array_&&rhs.tag==QState.Value.Tag.array_,"bad values for concat assignment");
		var.array_~=rhs.array_;
	}
	void assignTo(string lhs,Value rhs){
		if(lhs in vars) assignTo(vars[lhs],rhs);
		else vars[lhs]=rhs.toVar(this,false);
	}
	void catAssignTo(string lhs,Value rhs){
		enforce(lhs in vars);
		catAssignTo(vars[lhs],rhs);
	}
	Value H(Value x){
		return x.applyUnitary!hadamardUnitary(this,Bool(false));
	}
	Value X(Value x){
		if(x.isClassical()) return x.eqZ;
		return x.applyUnitary!xUnitary(this,Bool(false));
	}
	Value Y(Value x){
		return x.applyUnitary!yUnitary(this,Bool(false));
	}
	Value Z(Value x){
		return x.applyUnitary!zUnitary(this,Bool(false));
	}
	Value phase(Value φ){
		φ=φ.convertTo(ℝ(true));
		typeof(state) new_;
		foreach(k,v;state){
			new_[k]=cast(C)std.complex.expi(φ.fval)*v;
		}
		state=new_;
		return makeTuple(ast.type.unit,[]);
	}
	Value rot(alias unitary)(Value φ, Value x){
		φ=φ.convertTo(ℝ(true));
		return x.applyUnitary!unitary(this,Bool(false),φ.fval);
	}
	Value rX(Value φ, Value x){
		return rot!rXUnitary(φ, x);
	}
	Value rY(Value φ, Value x){
		return rot!rYUnitary(φ, x);
	}
	Value rZ(Value φ, Value x){
		return rot!rZUnitary(φ, x);
	}
	Value array_(Expression type, Value len, Value val){
		enforce(len.isℤ(),"bad array length");
		//return makeArray(type,iota(smallValue(len.asℤ)).map!(i=>val.dup(this)).array);
		Value[] values;
		foreach(i;0..smallValue(len.asℤ)) values~=val.dup(this);
		return makeArray(type,values);
	}
	alias vector=array_;
	Value* reverseClosureContext(FunctionDef rf,Value fv){
		auto fwd=fv.closure.fun;
		auto context=fv.closure.context;
		foreach(d,_;rf.captures){
			if(d is fwd){
				Record nrecord;
				if(context&&(*context).tag==Value.Tag.record)
					foreach(k,v;(*context).record) nrecord[k]=v;
				nrecord[fwd.getName]=fv;
				context=[makeRecord(nrecord)].ptr;
				break;
			}
		}
		static if(language==silq) context=withHeldAggregates(rf,fwd,context);
		return context;
	}
	static if(language==silq) static Value* withHeldAggregates(FunctionDef rf,FunctionDef fwd,Value* context){ // (the context of the reversal `rf` of a closure of `fwd` whose context holds component captures instead of their aggregates, see `ast.semantic_.captureComponent`: the analysis of the reversal captures those aggregates, of which it reads the same components; the others get dummies, as the components that are being replaced, see `withDummies`)
		if(!context||(*context).tag!=Value.Tag.record) return context;
		auto held=contextDecls(fwd).map!(d=>cast(ComponentCaptureDecl)d).filter!(c=>!!c).array;
		if(!held.length) return context;
		Record record;
		foreach(k,v;(*context).record) record[k]=v;
		bool value(Expression e,out ℤ r){ // (of an index or a bound, from the variables of the context)
			if(auto c=e.asIntegerConstant()){ r=c.get(); return true; }
			if(auto id=cast(Identifier)e){
				auto p=id.meaning?record.getPtr(id.meaning.getName):null;
				if(!p||!p.isℤ()) return false;
				r=p.asℤ();
				return true;
			}
			ℤ a,b;
			if(auto ue=cast(UMinusExp)e){ if(!value(ue.e,a)) return false; r=-a; return true; }
			auto be1=cast(AddExp)e,be2=cast(SubExp)e,be3=cast(NSubExp)e,be4=cast(MulExp)e;
			Expression l=be1?be1.e1:be2?be2.e1:be3?be3.e1:be4?be4.e1:null, rr=be1?be1.e2:be2?be2.e2:be3?be3.e2:be4?be4.e2:null;
			if(!l||!value(l,a)||!value(rr,b)) return false;
			r=be1?a+b:be2?a-b:be3?(a>b?a-b:ℤ(0)):a*b;
			return true;
		}
		Value missing(Expression ty){ // (an aggregate of type `ty` whose components are all missing)
			if(auto vt=cast(VectorTy)ty){
				ℤ n;
				if(!value(vt.num,n)||n<0) return Value.init;
				return makeArray(ty,new Value[](smallValue(n)));
			}
			if(auto tt=cast(TupleTy)ty) return makeTuple(ty,new Value[](tt.length));
			return Value.init;
		}
		bool place(ref Value agg,Expression ty,Expression[] path,Value val){ // (`val` at the component that `path` selects in `agg`)
			if(!path.length){ agg=val; return true; }
			if(!agg.isValid) agg=missing(ty);
			if(!agg.isValid||agg.tag!=Value.Tag.array_) return false;
			if(auto ie=cast(IndexExp)path[0]){
				ℤ i;
				if(!value(ie.a,i)||i<0||i>=agg.array_.length) return false;
				auto vt=cast(VectorTy)ty,tt=cast(TupleTy)ty;
				auto ety=vt?vt.next:tt?tt[smallValue(i)]:null;
				return ety&&place(agg.array_[smallValue(i)],ety,path[1..$],val);
			}
			if(auto sl=cast(SliceExp)path[0]){
				ℤ l,r;
				if(path.length!=1||!value(sl.l,l)||!value(sl.r,r)||l<0||l>r||r>agg.array_.length) return false;
				if(val.tag!=Value.Tag.array_||val.array_.length!=r-l) return false;
				foreach(j;0..smallValue(r-l)) agg.array_[smallValue(l)+j]=val.array_[j];
				return true;
			}
			return false;
		}
		bool changed=false;
		foreach(d;contextDecls(rf)){
			auto name=d.getName;
			if(name in record) continue;
			auto comps=held.filter!(c=>c.aggregate.getName==name).array;
			if(!comps.length) continue;
			auto ty=closeType(typeForDecl(comps[0].aggregate),(Identifier id){
				auto p=id.meaning?record.getPtr(id.meaning.getName):null;
				return p?*p:Value.init;
			}).eval();
			Value agg;
			bool ok=true;
			foreach(c;comps){
				auto val=record.getPtr(c.getName);
				Expression[] path;
				for(Expression x=c.access;;){
					if(auto ie=cast(IndexExp)x){ path=ie~path; x=ie.e; continue; }
					if(auto sl=cast(SliceExp)x){ path=sl~path; x=sl.e; continue; }
					break;
				}
				if(!val||!place(agg,ty,path,*val)){ ok=false; break; }
			}
			if(!ok||!agg.isValid) continue; // (the reversal reports the missing capture)
			record[name]=withDummies(agg);
			changed=true;
		}
		return changed?[makeRecord(record)].ptr:context;
	}
	Value reverse(ref QState qstate,Expression type,Value arg){
		import ast.reverse;
		enforce(arg.tag==Value.Tag.closure,text("bad value for reverse: ",arg));
		auto rf=reverseFunction(arg.closure.fun);
		return makeClosure(type,Closure(rf,reverseClosureContext(rf,arg)));
	}
	// a classical value of the shape of `v` (see `zeroLike`), for results that do not matter
	static Value classicalDummy(Value v){
		if(v.isClassical()) return v;
		if(v.tag==Value.Tag.array_) return makeArray(v.type.getClassical(),v.array_.map!classicalDummy.array);
		return makeDummy(v.type.getClassical(),(Expression e){
			enforce(0,text("cannot determine size `",e,"` of dummy value"));
			return Value.init;
		});
	}
	Value measure(Value arg,bool renormalize=true){
		if(!state.length){ // no basis states (a ghost state whose quantum data failed, see `map`): its classical results do not matter
			auto result=classicalDummy(arg);
			arg.forget(this);
			return result;
		}
		MapX!(Value,R) candidates;
		R one=0;
		foreach(k,v;state){
			auto candidate=arg.classicalValue(k);
			if(candidate!in candidates) candidates[candidate]=sqAbs(v);
			else candidates[candidate]+=sqAbs(v);
			one+=sqAbs(v);
		}
		Value result;
		R random=uniform!"[]"(R(0),one);
		R current=0.0;
		bool ok=false;
		foreach(k,v;candidates){
			current+=v;
			if(current>=random){
				result=k;
				ok=true;
				break;
			}
		}
		if(!ok){
			foreach(k,v;candidates){
				result=k; // TODO: distribute rounding error equally among candidates?
				break;
			}
		}
		MapX!(Σ,C) nstate;
		R total=0.0f;
		foreach(k,v;state){
			auto candidate=arg.classicalValue(k);
			if(candidate!=result) continue;
			total+=sqAbs(v);
			nstate[k]=v;
		}
		if(renormalize){
			total=sqrt(total/one); // (the remaining state keeps its probability, see `--project-forget`)
			foreach(k,ref v;nstate) v/=total;
			state=nstate;
		}
		arg.forget(this);
		return result;
	}
	JSONValue toJSON(){
		JSONValue r=["event": "finished"];
		JSONValue[] entries;
		if("`value" in vars){
			auto value=vars["`value"];
			foreach(kv;this.sortedByValue(value)){
				auto basis=value.classicalValue(kv[0]);
				JSONValue amplitude=[JSONValue(cast(double)kv[1].re),JSONValue(cast(double)kv[1].im)];
				entries~=JSONValue(["basis_state": basis.toJSON(), "amplitude": amplitude]);
			}
		}
		r["entries"]=entries;
		r["error_probability"]=opt.projectForget?max(0.0,cast(double)(1.0L-totalProb())):0.0;
		return r;
	}
}


// TODO: move this to semantic_, as a rewrite
QState.Value readVariable(QState)(ref QState qstate,VarDecl var,Scope from,bool constLookup){
	QState.Value r=getContextFor(qstate,var,from);
	if(r) return qstate.readField(r,var.getName,constLookup);
	return qstate.readLocal(var.getName,constLookup);
}
QState.Value getContextFor(QState)(ref QState qstate,Declaration meaning,Scope sc)in{assert(meaning&&sc);}do{
	if(meaning.getName in qstate.vars) return QState.nullValue;
	if(auto fd=sc.getFunction())
		if(fd.context && fd.contextName in qstate.vars)
			return qstate.readLocal(fd.contextName,true);
	return QState.nullValue;
}
static if(language==silq)
QState.Value heldComponentValue(QState)(ref QState qstate,ComponentCaptureDecl comp,Scope sc){ // (the value of the component capture that the function of `sc` holds, see `ast.semantic_.captureComponent`; invalid if it does not hold it)
	auto name=comp.getName;
	if(name in qstate.vars) return qstate.readLocal(name,true);
	auto r=getContextFor(qstate,comp,sc);
	if(r.isValid&&name in r.record) return qstate.readField(r,name,true);
	return QState.Value.init;
}
QState.Value buildContextFor(QState)(ref QState qstate,FunctionDef fd,Scope sc,bool constLookup=false,scope QState.Value delegate(Expression) eval=null,Identifier[] recaptures=null)in{assert(fd&&fd.scope_);}do{
	QState.Record record;
	foreach(decl;contextDecls(fd)){
		auto name=decl.getName;
		static if(language==silq) if(auto comp=cast(ComponentCaptureDecl)decl){ // (held instead of its aggregate, see `ast.semantic_.captureComponent`)
			auto val=heldComponentValue(qstate,comp,sc); // (of an enclosing closure, or of the function itself for a recursive call)
			if(!val.isValid){
				enforce(!!eval,"component capture not available");
				val=eval(comp.access); // (computed by the function of the aggregate)
			}
			record[name]=val.dup(qstate);
			continue;
		}
		auto constCapture=constLookup||!fd.isConsumedCapture(decl); // (e.g., a recursive call borrows the captures)
		auto current=decl;
		static if(language==silq) foreach(id;recaptures) if(id.meaning&&id.meaning.name&&decl.name&&id.meaning.name.id==decl.name.id){ // (the current version, see `ast.scope_.CapturingScope.addCapture`, e.g., a parameter of the function of a lowered loop)
			current=id.meaning;
			if(!id.constLookup) constCapture=id.implicitDup;
			break;
		}
		auto val=lookupMeaning(qstate,current,constCapture,sc);
		if(constCapture) val=QState.withDummies(val.dup(qstate)); // (an aggregate whose other components are being replaced, see `QState.withDummies`)
		record[name]=val;
	}
	return QState.makeRecord(record);
}

Expression classicalArrayExp(QState.Value v,Expression type=null){ // (a classical array or tuple of integers as an expression, e.g., `[2,3]` for `t` in `𝔹^t[0]`, see `closeType`; `type`: the static type of the value, which the expression has where it is the type of an aggregate, as the value can have the type of the argument that it was passed as, e.g., `!ℕ^2` for `t:!ℕ×!ℤ`, which no longer holds after `t[1]=-1`)
	if(v.tag!=QState.Value.Tag.array_||!v.type||!v.isClassical()) return null;
	if(cast(UnionTy)v.type&&v.array_.length==2) return classicalArrayExp(v.array_[1],cast(UnionTy)type?null:type); // (the member, see `Interpreter.convertUnion`)
	import ast.type:freeIdentifiers;
	bool open=false;
	if(type) foreach(id;type.freeIdentifiers){ open=true; break; } // (not with the variables that it mentions, whose values the value has)
	auto tt=cast(TupleTy)type;
	if(open||!(tt&&tt.length==v.array_.length||cast(VectorTy)type||cast(ArrayTy)type)){
		type=v.type;
		tt=cast(TupleTy)type;
	}
	Expression[] es;
	foreach(i,ref e;v.array_){
		Expression etype=tt?tt[i]:cast(VectorTy)type?(cast(VectorTy)type).next:cast(ArrayTy)type?(cast(ArrayTy)type).next:null;
		Expression x=e.tag==QState.Value.Tag.array_?classicalArrayExp(e,etype):e.isℤ()?LiteralExp.makeInteger(e.asℤ()):null;
		if(!x) return null;
		es~=x;
	}
	Expression r=cast(TupleTy)type?new TupleExp(es):new VectorExp(es);
	r.type=type;
	r.setSemCompleted();
	return r;
}
Expression closeType(Expression te,scope QState.Value delegate(Identifier) lookup){
	import ast.type:freeIdentifiers;
	if(!te||!te.isSemCompleted()) return te;
	MapSX!(Id,Expression) subst;
	foreach(id;te.freeIdentifiers){
		if(id.id in subst) continue;
		auto meaning=id.meaning;
		if(!meaning||cast(DatDecl)meaning||cast(FunctionDef)meaning) continue;
		if(!id.type||!id.type.isClassical()) continue;
		QState.Value v;
		try v=lookup(id);
		catch(Exception) continue;
		if(!v.isValid) continue;
		if(v.tag==QState.Value.Tag.tval){
			if(v.tval) subst[id.id]=v.tval;
		}else if(v.isClassical()&&v.isℤ()) subst[id.id]=LiteralExp.makeInteger(v.asℤ());
		else if(v.tag==QState.Value.Tag.closure&&v.closure.fun&&!v.closure.context&&v.closure.fun.scope_&&(v.closure.fun.dataTypeOf||v.closure.fun.name)){
			Declaration decl=v.closure.fun.dataTypeOf?v.closure.fun.dataTypeOf:v.closure.fun;
			auto fid=new Identifier(decl.getId);
			fid.loc=id.loc;
			fid.meaning=decl;
			fid.scope_=decl.scope_;
			fid.type=id.type?id.type:v.type;
			fid.setSemCompleted();
			subst[id.id]=fid;
		}else if(v.tag==QState.Value.Tag.array_&&v.array_.all!(e=>e.tag==QState.Value.Tag.tval&&e.tval)){
			auto le=new VectorExp(v.array_.map!(e=>e.tval).array);
			le.loc=id.loc;
			le.type=id.type?id.type:v.type;
			le.setSemCompleted();
			subst[id.id]=le;
		}else if(auto le=classicalArrayExp(v,id.type)){
			le.loc=id.loc;
			subst[id.id]=le;
		}
	}
	if(!subst.length) return te;
	return te.substitute(subst);
}

QState.Value lookupMeaning(QState)(ref QState qstate,Identifier id,Scope sc=null)in{assert(id && id.scope_,text(id," ",id.loc));}do{
	auto meaning=id.meaning;
	auto constLookup=id.constLookup||id.implicitDup;
	if(!sc) sc=id.scope_;
	if(!meaning||!sc||!meaning.scope_)
		return qstate.readLocal(id.name,constLookup);
	if(id.lazyCapture)
		if(auto fd=cast(FunctionDef)meaning)
			return qstate.makeFunction(fd,sc,constLookup,null,language==silq?id.recaptures:null);
	return lookupMeaning(qstate,meaning,constLookup,sc);
}

QState.Value lookupMeaning(QState)(ref QState qstate,Declaration meaning,bool constLookup,Scope sc)in{assert(!!meaning);}do{
	auto name=meaning.getName;
	if(auto dd=cast(DatDecl)meaning)
		meaning=dd.toFunctionDef();
	auto r=getContextFor(qstate,meaning,sc);
	if(r.isValid){
		assert(r.tag==QState.Value.Tag.record);
		if(name in r.record)
			return qstate.readField(r,name,constLookup);
	}
	if(auto fd=cast(FunctionDef)meaning)
		if(!fd.isNested()||name !in qstate.vars)
			return qstate.makeFunction(fd,sc,constLookup);
	return qstate.readLocal(name,constLookup);
}

static if(language==silq)
struct ClassicalBorrows{ // (the `const` reads of classical arrays, vectors and tuples whose value an expression still uses when a later operand consumes the variable: the value refers to the elements of the variable, which its new owner can change, so the read copies them, as one of a quantum variable, see `Identifier.consumedDuringBorrow`, which the analysis only records for those, e.g., the first `w` of `f(w,w)` with `def f(const a:!ℕ[],b:!ℕ[]){ b[0]=9; return (a[0],b); }`)
	private Identifier[] held; // (of the operands before the current one, also of the enclosing expressions)
	private Expression[] values; // (those operands, if their values are quantum)
	static IdMapSX!(Expression,bool) computed; // (the operands whose values are computed before the next ones, as those consume variables that they read, e.g., `!x` in `(!x,X(x))`; the other values are computed where they are used)
	private static SetX!FunctionDef recorded;
	static void record(FunctionDef fd){
		if(fd in recorded) return;
		recorded.insert(fd);
		ClassicalBorrows().visit(fd.body_);
	}
	private void consume(Declaration decl){
		foreach(read;held) if(read.meaning&&read.meaning.getId==decl.getId) read.consumedDuringBorrow=true;
		static bool reads(Expression e,Declaration decl){
			foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(id.constLookup&&id.type&&!id.type.isClassical()&&id.meaning&&id.meaning.getId==decl.getId) return true;
			return false;
		}
		foreach(value;values) if(value !in computed&&reads(value,decl)) computed[value]=true;
	}
	private void hold(Expression e){ // (the variables to whose elements the value of `e` refers)
		if(!e||!e.type||!e.type.isClassical()||!cast(ArrayTy)e.type&&!cast(VectorTy)e.type&&!e.type.isTupleTy()&&!cast(UnionTy)e.type&&!cast(Identifier)e.type) return;
		if(auto id=cast(Identifier)e){ if(id.constLookup) held~=id; }
		else if(auto idx=cast(IndexExp)e){ if(idx.constLookup) hold(idx.e); }
		else if(auto sl=cast(SliceExp)e){ if(sl.constLookup) hold(sl.e); }
		else if(auto tpl=cast(TupleExp)e){ foreach(x;tpl.e) hold(x); }
		else if(auto vec=cast(VectorExp)e){ foreach(x;vec.e) hold(x); }
		else if(auto ce=cast(CatExp)e){ hold(ce.e1); hold(ce.e2); }
		else if(auto tae=cast(TypeAnnotationExp)e) hold(tae.e);
		else if(auto oe=cast(OpenExp)e) hold(oe.e);
		else if(auto let=cast(LetExp)e) hold(let.e);
		else if(auto ite=cast(IteExp)e) foreach(b;[ite.then,ite.othw]) if(b&&b.s.length) hold(b.s[$-1]);
	}
	private void visit(Expression e){
		if(!e) return;
		if(auto id=cast(Identifier)e){
			if(!id.constLookup&&!id.implicitDup&&id.meaning) consume(id.meaning);
			return;
		}
		auto le=cast(LambdaExp)e;
		if(auto fd=le?le.fd:cast(FunctionDef)e){ // (its body is visited when it runs)
			if(fd.fscope_) foreach(decl;fd.capturedDecls) if(fd.isConsumedCapture(decl)) consume(decl);
			return;
		}
		auto numHeld=held.length,numValues=values.length;
		scope(exit){ held=held[0..numHeld]; values=values[0..numValues]; }
		auto branches=!!cast(IteExp)e; // (only one of them runs)
		foreach(x;e.components){
			visit(x);
			if(branches) continue;
			hold(x);
			if(x&&x.type&&!x.type.isClassical()&&!x.constLookup&&!cast(Identifier)x) values~=x;
		}
	}
}

struct Interpreter(QState){
	FunctionDef functionDef;
	CompoundExp statements;
	QState qstate;
	bool hasFrame=false;
	this(FunctionDef functionDef,CompoundExp statements,QState qstate,bool hasFrame){
		this.functionDef=functionDef;
		this.statements=statements;
		this.qstate=qstate;
		this.hasFrame=hasFrame;
	}
	static MapSX!(void*,QState.Value) globalConstantCache; // (values of top-level constants, see `globalConstantKey`)
	static void* globalConstantKey(Identifier id){ // (`null` if the identifier does not stand for a top-level constant)
		auto vd=cast(VarDecl)id.meaning;
		if(!vd||!vd.scope_||!cast(TopScope)vd.scope_||!vd.isSemFinal()||vd.isSemError()) return null;
		static if(language==silq) if(id.classical) return cast(void*)vd+1; // (its classical version, see `getInitializer`)
		return cast(void*)vd;
	}
	static bool isPlainClassical(QState.Value v){ // (a value that does not refer to the quantum state or to a context)
		if(!v.isValid||!v.isClassical()) return false;
		switch(v.tag){
			case QState.Value.Tag.array_: return v.array_.all!(x=>isPlainClassical(x));
			case QState.Value.Tag.closure,QState.Value.Tag.record,QState.Value.Tag.quval: return false;
			default: return true;
		}
	}
	bool consumeConst(Expression e){
		return !cast(Identifier)e&&!cast(TupleExp)e&&!cast(VectorExp)e&&!cast(IndexExp)e&&!cast(SliceExp)e&&!cast(CatExp)e&&!cast(TypeAnnotationExp)e&&!cast(OpenExp)e&&e.isQfree();
	}
	QState.Value convertTo(Expression e,Expression type){
		auto value=runExp(e);
		if(value.isValid) value=convertTo(value,type,!e.constLookup,false,e.type,null,statedType(e));
		return value;
	}

	QState.Value runBranch(CompoundExp branch,Expression type,bool constLookup,bool implicitDup){
		static if(language==silq){
			if(branch.blscope_)
				qstate.forgetVars(branch.blscope_.forgottenVarsOnEntry);
		}
		auto result=convertTo(branch.s[0],type);
		static if(language==silq){
			if(branch.blscope_){
				if(result.isValid&&!result.isClassical()&&constLookup&&!implicitDup)
					result=result.dup(qstate);
				qstate.forgetVars(branch.blscope_.forgottenVars,true);
			}
		}
		if(branch.blscope_) closeScope(branch.blscope_);
		return result;
	}

	bool inType=false; // (a number in a type is evaluated)
	static MapSX!(string,QState.Value) typeCallCache; // (the values of the calls in types, for each function with its arguments)
	QState.Value runTypeNumber(Expression e){
		auto previous=inType;
		inType=true;
		scope(exit) inType=previous;
		return runExp(e);
	}
	Expression evalType(Expression type){
		type=type.eval();
		if(auto intTy=isFixedIntTy(type)){
			auto len=runTypeNumber(intTy.bits);
			if(!cast(LiteralExp)intTy.bits){ // TODO: this is a hack, store integer bit lengths classically instead
				auto llen=LiteralExp.makeInteger(len.asℤ);
				llen.loc=intTy.bits.loc;
				auto ce=cast(CallExp)type;
				auto ntype=new CallExp(ce.e,llen,ce.isSquare,ce.isClassical_);
				ntype.type=type.type;
				ntype.sstate=SemState.completed;
				ntype.loc=type.loc;
				return ntype.eval();
			}
		}
		if(auto zmodTy=isℤmodTy(type)){
			auto vN=runTypeNumber(zmodTy.N);
			enforce(vN.isℤ,"ill-typed argument to ",zmodTy.isStar?"`ℤstar`":"`ℤmod`");
			auto N=vN.asℤ;
			if(zmodTy.isStar) enforce(N!=0,"argument of `ℤstar` cannot be `0`");
			if(!cast(LiteralExp)zmodTy.N){ // TODO: this is a hack, store modulus classically instead
				auto lN=LiteralExp.makeInteger(N);
				lN.loc=zmodTy.N.loc;
				auto ce=cast(CallExp)type;
				auto ntype=new CallExp(ce.e,lN,ce.isSquare,ce.isClassical_);
				ntype.type=type.type;
				ntype.sstate=SemState.completed;
				ntype.loc=type.loc;
				return ntype.eval();
			}
		}
		if(auto tpl=cast(TupleTy)type){
			ComponentRun[] runs;
			foreach(run;tpl.runs) runs~=ComponentRun(evalType(run.type),run.count);
			return tupleOfRuns(runs);
		}
		if(auto vec=cast(VectorTy)type){
			auto next=evalType(vec.next);
			auto num=runTypeNumber(vec.num);
			auto lnum=LiteralExp.makeInteger(num.asℤ);
			lnum.loc=vec.num.loc;
			return vectorTy(next,lnum);
		}
		if(auto arr=cast(ArrayTy)type) return arrayTy(evalType(arr.next));
		return type;
	}

	static bool closesWithCalls(Expression type){ // (whether `closeSizes` would call functions to evaluate the sizes in `type`, e.g., `g()` in `!𝔹^g()`)
		static bool callsFunctions(Expression e){
			foreach(x;e.subexpressions) if(auto ce=cast(CallExp)x) if(!isType(ce)) return true;
			return false;
		}
		if(auto vt=cast(VectorTy)type) return callsFunctions(vt.num)||closesWithCalls(vt.next);
		if(auto at=cast(ArrayTy)type) return closesWithCalls(at.next);
		if(auto tt=cast(TupleTy)type) return tt.runs.any!(run=>closesWithCalls(run.type));
		if(type.isSemEvaluated()) if(auto intTy=isFixedIntTy(type)) return callsFunctions(intTy.bits);
		return false;
	}
	static bool isClosedForm(Expression closed,Expression type){ // (whether `closed`, the type of a value at run time, has the form of `type` with the sizes that `closeSizes` evaluates, e.g., `!𝔹^3` for `!𝔹^g()`; the other parts are equal)
		if(closed==type) return true;
		if(auto vt=cast(VectorTy)type){
			auto cvt=cast(VectorTy)closed;
			return cvt&&isClosedForm(cvt.next,vt.next)&&(cvt.num==vt.num||!!cvt.num.asIntegerConstant());
		}
		if(auto at=cast(ArrayTy)type){
			auto cat=cast(ArrayTy)closed;
			return cat&&isClosedForm(cat.next,at.next);
		}
		if(auto tt=cast(TupleTy)type){
			auto ctt=cast(TupleTy)closed;
			return ctt&&ctt.length==tt.length&&componentPairs(ctt,tt).all!(pair=>isClosedForm(pair.a,pair.b));
		}
		if(type.isSemEvaluated()) if(auto intTy=isFixedIntTy(type)){
			auto cintTy=isFixedIntTy(closed);
			return cintTy&&cintTy.isSigned==intTy.isSigned&&cintTy.isClassical==intTy.isClassical&&(cintTy.bits==intTy.bits||!!cintTy.bits.asIntegerConstant());
		}
		return false;
	}
	QState.Value convertTo(QState.Value value,Expression type,bool consumeArg,bool checkPositiveWidth=false,Expression from=null,Binding[] bindings=null,Expression stated=null){ // (`from`: the static type of `value`, for the witnesses of unions, see `convertUnion`; `stated`: its type as the program states it, see `statedType`)
		assert(value.type.isSemEvaluated());
		static if(language==silq) if(from&&!bindings.length&&from==type&&closesWithCalls(type)&&isClosedForm(value.type,type)){ // (a conversion to the static type of the value, whose type at run time has that form, is the identity: the sizes in the type are not evaluated, which would call the functions that they mention again, e.g., `g` for the result type `!𝔹^g()` of `vector(g(),0:!𝔹)` at a `return`)
			if(consumeArg) return value;
			return value.dup(qstate).consumeOnRead();
		}
		static if(language==silq) if(from&&!bindings.length&&from!=type&&closesWithCalls(type)&&from.getQuantum()==type&&isClosedForm(value.type,from)) type=value.type.getQuantum(); // (likewise, e.g., `!uint[g()]` to `uint[g()]` for `0:uint[g()]`)
		//if(type.subexpressions.any!(e=>!!cast(VariadicTy)e)) type=closedType(type);
		auto stype=type;
		type=evalType(closedType(bind(type,bindings)));
		assert(type.isSemEvaluated());
		if(value.type==type){
			if(consumeArg) return value;
			return value.dup(qstate).consumeOnRead();
		}
		if(cast(UnionTy)value.type||cast(UnionTy)type) return convertUnion(value,type,stype,from,bindings,consumeArg,checkPositiveWidth,true,stated);
		if(cast(Identifier)type){
			if(consumeArg) value.consumeOnRead(); // TODO: ok?
			return value.convertTo(type);
		}
		static QState.Value default_(QState.Value value,bool consumeArg,Expression type,ref Interpreter self){
			if(consumeArg) value.consumeOnRead(); // TODO: ok?
			if(auto intTy=isFixedIntTy(type)){
				if(value.tag==QState.Value.Tag.array_)
					enforce(qstate.makeInteger(ℤ(value.array_.length)).compare!"=="(self.runExp(intTy.bits)).neqZImpl,"length mismatch for conversion to fixed-size integer");
			}
			if(type==ℕt(true)){
				if(value.type==ℂ(true)) value=value.convertTo(ℝ(true));
				enforce(value.compare!">="(qstate.makeInteger(ℤ(0))).neqZImpl,"negative value not representable as a natural number");
			}
			return value.convertTo(type);
		}
		if(isSubtype(value.type,type)&&!mentionsUnion(type)&&!mentionsUnion(value.type)) return default_(value,consumeArg,type,this); // (the components of union types change their representation, see `convertUnion`)
		if(isSubtype(value.type,ℤt(true))){
			if(auto intTy=isFixedIntTy(type)){
				if(intTy.isSigned)
					return qstate.makeInt(type.getClassical(),BitInt!true(smallValue(runExp(intTy.bits).asℤ()),value.asℤ())).convertTo(type);
				else
					return qstate.makeUint(type.getClassical(),BitInt!false(smallValue(runExp(intTy.bits).asℤ()),value.asℤ())).convertTo(type);
			}
			if(auto zmod=isℤmodTy(type)){
				auto N=runExp(zmod.N).asℤ();
				enforce(N!=0,"cannot convert to ℤmod[0]");
				if(zmod.isStar){
					auto num=value.asℤ();
					enforce(gcd(num,N)==1,format("`%s` is not a unit modulo `%s`",num%N,N));
				}
				return qstate.makeℤmod(type.getClassical(),ℤmod(N,value.asℤ)).convertTo(type);
			}
		}
		if(isNumericTy(value.type)==NumericType.Bool&&!value.type.isClassical()){
			if(auto intTy=isFixedIntTy(type)){
				auto len=runExp(intTy.bits); // TODO: maybe store lengths classically instead
				enforce(len.isℤ(),"fixed-width integer width is not an integer");
				auto nbits=smallValue(len.asℤ());
				enforce(nbits>=0,"fixed-with integer width is negative");
				if(checkPositiveWidth)
					enforce(nbits>0,"conversion from 𝔹 to fixed-width integer requires positive width");
				if(consumeArg) value=value.consumeOnRead();
				return QState.makeQuval(type,new QState.BoolToFixedQVal(value,type.getClassical(),cast(int)nbits));
			}
		}
		if(isUint(value.type)&&isSubtype(ℕt(true),type)){
			assert(value.tag==QState.Value.Tag.uintval);
			return qstate.makeInteger(value.uintval.val).convertTo(type);
		}
		if(isInt(value.type)&&isSubtype(ℤt(true),type)){
			assert(value.tag==QState.Value.Tag.intval);
			return qstate.makeInteger(value.intval.val).convertTo(type);
		}
		if(isℤmodTy(value.type)&&isSubtype(ℤt(true),type)){
			assert(value.tag==QState.Value.Tag.zmodval);
			return qstate.makeInteger(value.zmodval.val).convertTo(type);
		}
		// TODO: rat
		QState.Value element(QState.Value v,size_t i,Expression next){ // (with the static types of the components for unions, see `convertUnion`)
			if(!mentionsUnion(next)) return convertTo(v,next,consumeArg);
			auto snext=component(stype,i);
			return convertTo(v,snext?snext:next,consumeArg,false,component(from,i),bindings);
		}
		QState.Value[] elements(QState.Value[] values,Expression next){
			QState.Value[] r;
			foreach(i,v;values) r~=element(v,i,next);
			return r;
		}
		if(auto tpl=cast(TupleTy)type){
			if(value.tag==QState.Value.Tag.array_){
				enforce(value.array_.length==tpl.length,"length mismatch for conversion to tuple");
				//return qstate.makeTuple(type,iota(tpl.length).map!(i=>convertTo(value.array_[i],tpl[i],consumeArg)).array);
				QState.Value[] values;
				foreach(i;0..tpl.length) values~=element(value.array_[i],i,tpl[i]);
				return qstate.makeTuple(type,values);
			}
		}else if(auto arr=cast(ArrayTy)type){
			if(value.tag==QState.Value.Tag.array_)
				return qstate.makeTuple(type,elements(value.array_,arr.next));
		}else if(auto vec=cast(VectorTy)type){
			if(value.tag==QState.Value.Tag.array_){
				enforce(qstate.makeInteger(ℤ(value.array_.length)).compare!"=="(runExp(vec.num)).neqZImpl,"length mismatch for conversion to vector");
				return qstate.makeTuple(type,elements(value.array_,vec.next));
			}
		}
		if(auto intTy=isFixedIntTy(value.type)){
			if(auto vec=cast(VectorTy)type)
				enforce(runExp(intTy.bits).compare!"=="(runExp(vec.num)).neqZImpl,"length mismatch for conversion to vector");
			if(!intTy.isClassical&&QState.Value.getTag(type)==QState.Value.Tag.array_){
				auto len=runExp(intTy.bits); // TODO: maybe store lengths classically instead
				enforce(len.isℤ(),"fixed-width integer width is not an integer");
				auto nbits=smallValue(len.asℤ());
				enforce(nbits>=0,"fixed-with integer width is negative");
				auto tmp=value.dup(qstate); // TODO: don't do this if value is already a variable
				auto llen=LiteralExp.makeInteger(len.asℤ);
				llen.loc=intTy.bits.loc;
				auto r=qstate.makeTuple(vectorTy(Bool(false),llen),iota(nbits).map!(i=>(tmp&qstate.makeInteger(ℤ(1)<<i)).neqZ).array).convertTo(type).toVar(qstate,false);
				tmp.forget(qstate);
				if(consumeArg) value.forget(qstate);
				else r.consumeOnRead();
				return r;
			}
		}
		if(consumeArg) value.consumeOnRead(); // TODO: ok?
		return default_(value,consumeArg,type,this);
	}
	static bool mentionsUnion(Expression type){ // (`type` is a union or has components of union types)
		if(!type) return false;
		auto c=type.classinfo; // (no casts for other types: this is on the path of every expression, see `runExp`)
		if(c is typeid(UnionTy)) return true;
		if(c is typeid(TupleTy)) return (cast(TupleTy)type).runs.any!(run=>mentionsUnion(run.type));
		if(c is typeid(VectorTy)) return mentionsUnion((cast(VectorTy)type).next);
		if(c is typeid(ArrayTy)) return mentionsUnion((cast(ArrayTy)type).next);
		return false;
	}
	static Expression component(Expression type,size_t i){ // (the static type of a component, see `convertUnion`)
		if(auto tt=cast(TupleTy)type) return i<tt.length?tt[i]:null;
		if(auto vt=cast(VectorTy)type) return vt.next;
		if(auto at=cast(ArrayTy)type) return at.next;
		return null;
	}
	static bool isOpen(Expression e){
		foreach(id;e.freeIdentifiers) return true;
		return false;
	}
	static bool isClassicalSubtype(Expression from,Expression to){ // (of the classical versions of the types, see `convertUnion`)
		auto cf=from.getClassical(),ct=to.getClassical();
		return cf&&ct&&isSubtype(cf,ct);
	}
	static bool isPair(QState.Value v){ return v.tag==QState.Value.Tag.array_&&v.array_.length==2; }
	static Expression witnessExp(QState.Value w){ // (the witness of a pair as an expression, see `convertUnion`)
		if(w.tag==QState.Value.Tag.tval) return w.tval;
		if(w.isClassical()&&w.isℤ()) return LiteralExp.makeInteger(w.asℤ());
		return classicalArrayExp(w);
	}
	static struct Binding{ Id name; Expression witness; } // (a fresh name for the bound variable of an unpacked union, see `convertUnion`)
	static Expression bind(Expression type,Binding[] bindings){
		if(!type||!bindings.length) return type;
		MapSX!(Id,Expression) subst;
		foreach(b;bindings) subst[b.name]=b.witness;
		return type.substitute(subst);
	}
	static Expression valueType(QState.Value v,Expression type){ // (`type` with the lengths of its vectors and arrays from the value, for the witnesses of unions, see `runtimeWitness`, e.g., `!ℕ^2 × !ℕ^2` for `!ℕ^(n+1) × !ℕ^(n+1)` with `n` local to a branch, which may no longer be available, and `!𝔹^1` for `[1]:!𝔹[]`)
		if(v.tag!=QState.Value.Tag.array_||cast(UnionTy)type) return isOpen(type)?v.type:type;
		if(auto tt=cast(TupleTy)type){
			if(tt.length!=v.array_.length) return v.type;
			Expression[] types;
			foreach(i,ref e;v.array_) types~=valueType(e,tt[i]);
			return tupleTy(types);
		}
		auto vt=cast(VectorTy)type,at=cast(ArrayTy)type;
		if(!vt&&!at) return isOpen(type)?v.type:type;
		auto next=vt?vt.next:at.next;
		Expression[] nexts;
		foreach(ref e;v.array_) nexts~=valueType(e,next);
		if(nexts.length&&nexts.all!(t=>t==nexts[0])) next=nexts[0];
		return vectorTy(next,v.array_.length);
	}
	static Expression runtimeWitness(QState.Value value,UnionTy ut,out UnionTy u){ // (the witness of the union for a value, see `unionWitness` and `valueType`: the type of a classical value can be the quantum version, e.g., `!ℕ → !ℕ` for `λ(x:!ℕ). x+1` in `⋃[a:*]. !a × (a !→ a)`)
		auto type=valueType(value,value.type);
		if(auto w=unionWitness(type,ut,u)) return w;
		if(!ut.name||!ut.cod.hasFreeVar(ut.name)) if(auto w=anyWitness(ut.dom)){ // (e.g., for `3` and `⋃[n:!ℕ]. !ℕ`, the value of `⋃[n:!ℕ]. if x then !ℕ^n else !ℕ` where `x` is false)
			u=ut;
			return w;
		}
		if(ut.isClassical()) if(auto c=type.getClassical()) if(auto w=unionWitness(c,ut,u)) return w;
		import ast.conversion:conversionWitness;
		return conversionWitness(type,ut,u); // (e.g., `2` for the conversion of an array of two bits to `⋃[n:!ℕ]. uint[n]`)
	}
	QState.Value convertUnion(QState.Value value,Expression type,Expression stype,Expression from,Binding[] bindings,bool consumeArg,bool checkPositiveWidth,bool convert,Expression stated=null){ // (a value of a union type is the pair of the witness and the value of the member, converted as by `typeExplicitConversion` in conversion.d and `implConvert` in hqir.d: `stype` and `from` are the static types of the result and of `value`, which can mention the fresh names of `bindings`; `convert`: the member is converted, otherwise only its components of union types, see `unionView`)
		auto ut=cast(UnionTy)type;
		if(auto vut=cast(UnionTy)value.type){ // (unpacked, with a fresh name for the bound variable, as `UnionUnpackConversion`)
			enforce(isPair(value),"bad value of a union type");
			auto fu=cast(UnionTy)from;
			if(!fu) fu=vut;
			auto w=witnessExp(value.array_[0]);
			auto lu=fu.relabel(Id.intern(text(fu.freshName().str,"⁽",bindings.length,"⁾")));
			auto mfrom=w?lu.cod:null;
			auto mbindings=w?bindings~Binding(lu.name,w):bindings;
			auto su=cast(UnionTy)stype;
			if(ut&&w){
				if(!su) su=ut;
				if(isSubtype(fu.dom,su.dom)||!convert&&isClassicalSubtype(fu.dom,su.dom)){ // (the members at the same value, see `UnionTy.isSubtypeImpl`; for the representation also the other way, e.g., from the quantum version of a union to the classical version for the result of a call whose arguments are classical, whose value is classical)
					auto ru=su.relabel(lu.name);
					if(isSubtype(lu.cod,ru.cod)||!convert&&isClassicalSubtype(lu.cod,ru.cod)){
						auto member=convert?convertTo(value.array_[1],ru.cod,consumeArg,checkPositiveWidth,mfrom,mbindings):unionView(value.array_[1],evalType(closedType(bind(ru.cod,mbindings))),false,ru.cod,mfrom,mbindings);
						return QState.makeTuple(ut,[value.array_[0],member]);
					}
				}
			}
			if(convert) return convertTo(value.array_[1],stype?stype:type,consumeArg,checkPositiveWidth,mfrom,mbindings);
			return unionView(value.array_[1],type,false,stype,mfrom,mbindings);
		}
		assert(!!ut);
		UnionTy u;
		Expression member=null;
		QState.Value witness;
		auto su=cast(UnionTy)stype;
		if(!su&&stype) su=cast(UnionTy)unfoldTypeVariable(stype); // (also a union that a local type variable holds, e.g., `x:U` after `U:=⋃[n:!ℕ][m:!ℕ]. !ℕ^(n·m+1);`)
		if(from&&su) if(auto w=unionWitness(from,su,u,null,stated)){ // (the witness of the static types, as `UnionPackConversion`, e.g., `2` and `3` for `!ℕ^(a·b+1)` in `⋃[n:!ℕ][m:!ℕ]. !ℕ^(n·m+1)` with `a=2` and `b=3`, which `!ℕ^7` does not determine)
			auto cw=closedType(bind(w,bindings));
			if(!isOpen(cw)||cw.freeIdentifiers.all!(id=>id.meaning&&id.meaning.getName in qstate.vars)){ // (also a variable whose value `closedType` does not substitute, e.g., of a tuple type)
				auto id=cast(Identifier)bind(w,bindings);
				auto v=id&&id.meaning?readInType(id):QState.Value.init; // (a variable with components of union types, whose witnesses the closed expression does not have)
				witness=(v.isValid&&mentionsUnion(v.type)?v:runExp(cw)).dup(qstate); // (a copy: the variables that it reads can change in place, e.g., `t` for `t[0]=5` after `x:=v:⋃[s:!ℕ[]]. 𝔹^s[0]`)
				member=u.cod.substitute(u.name,w);
			}
		}
		if(!member){
			if(auto w=runtimeWitness(value,ut,u)){
				witness=runExp(w);
				member=u.cod.substitute(u.name,w);
			}else{
				enforce(ut.name&&!ut.cod.hasFreeVar(ut.name)&&QState.hasDummy(ut.dom),text("cannot determine the value of `",ut.name,"` for a value of type `",value.type,"` in `",ut,"`"));
				witness=dummyValue(ut.dom); // (any value is a witness, e.g., for `3` and `⋃[v:!ℕ[]]. if x then !ℕ^v.length else !ℕ` where `x` is false)
				member=ut.cod;
			}
		}
		auto mvalue=convert?convertTo(value,member,consumeArg,checkPositiveWidth,from,bindings):unionView(value,evalType(closedType(bind(member,bindings))),false,member,from,bindings);
		if(isOpen(ut)) if(auto cut=cast(UnionTy)evalType(closedType(bind(ut,bindings)))) ut=cut; // (the type of the pair mentions values, not the variables of this scope, e.g., `⋃[t:!ℕ^2]. 𝔹^4 × 𝔹^t[0]` for `⋃[t:!ℕ^2]. 𝔹^t'[0] × 𝔹^t[0]` in the result of a function, which its caller compares with its own type)
		return QState.makeTuple(ut,[witness,mvalue]);
	}
	QState.Value unionView(QState.Value v,Expression type,bool deep=false,Expression stype=null,Expression from=null,Binding[] bindings=null,Expression stated=null){ // (the representation of `v` at the static type `type`: pairs exactly at its components of union types, see `convertUnion`; `deep`: also where the type of `v` is `type`, e.g., after the update of a component; `stype` and `from`: `type` and the type of `v` before closing, for the witnesses)
		if(!v.isValid||!type||!deep&&v.type==type) return v;
		auto ut=cast(UnionTy)type,vut=cast(UnionTy)v.type;
		if(ut&&vut&&vut==ut) return v;
		if(ut||vut) return convertUnion(v,type,stype,from,bindings,true,false,false,stated);
		if(v.tag!=QState.Value.Tag.array_||!mentionsUnion(type)&&!mentionsUnion(v.type)&&(!deep||v.type==type)) return v;
		auto tt=cast(TupleTy)type,vt=cast(VectorTy)type,at=cast(ArrayTy)type;
		if(tt?tt.length!=v.array_.length:!vt&&!at) return v;
		QState.Value[] elements;
		bool changed=deep&&v.type!=type; // (the type before the update of a component)
		foreach(i,e;v.array_){
			elements~=unionView(e,tt?tt[i]:vt?vt.next:at.next,deep,component(stype,i),component(from,i),bindings);
			changed|=elements[$-1]!is e;
		}
		return changed?QState.makeTuple(type,elements):v;
	}
	QState.Value unionArgs(CallExp ce,QState.Value arg){ // (the arguments at the types of the parameters at the call, with the witnesses of the static types, as in hqir.d, see `convertUnion`; otherwise the function converts them, see `runFun`)
		auto ft=cast(ProductTy)ce.e.type;
		if(!ft||ce.isSquare||!arg.isValid||!ft.dom||!mentionsUnion(ft.dom)&&!mentionsUnion(arg.type)||ft.dom.hasAnyFreeVar(ft.names)) return arg;
		QState.Value convert(QState.Value v,Expression type,Expression from,Expression stated){
			if(!mentionsUnion(type)&&!mentionsUnion(v.type)) return v;
			return unionView(v,evalType(closedType(type)),false,type,from,null,stated);
		}
		auto tpl=cast(TupleExp)ce.arg,dom=ft.dom.isTupleTy();
		if(!ft.isTuple||!tpl||!dom||dom.length!=tpl.e.length||arg.tag!=QState.Value.Tag.array_||arg.array_.length!=tpl.e.length) return convert(arg,ft.dom,ce.arg.type,statedType(ce.arg));
		QState.Value[] values;
		bool changed=false;
		foreach(i,a;tpl.e){
			values~=convert(arg.array_[i],dom[i],a.type,statedType(a));
			changed|=values[$-1]!is arg.array_[i];
		}
		return changed?QState.makeTuple(tupleTy(values.map!(v=>v.type).array),values):arg;
	}
	QState.Value catOperand(QState.Value v,Expression e,Expression type){ // (the value `v` of the operand `e` of a concatenation of type `type` whose elements have union types, with the witnesses of the static types, as in hqir.d, see `convertUnion`, e.g., `[y]` with `y:𝔹^(n%3)` in `ys~[y]` with `ys:(⋃[n:!ℕ]. 𝔹^(n%3))[]`)
		static Expression elementType(Expression type){
			if(auto at=cast(ArrayTy)type) return at.next;
			if(auto vt=cast(VectorTy)type) return vt.next;
			return null;
		}
		auto next=type?elementType(type):null;
		if(!next||!mentionsUnion(next)||!v.isValid||e.type&&elementType(e.type)==next) return v;
		return convertTo(v,arrayTy(next),!e.constLookup,false,e.type,null,statedType(e));
	}
	static Declaration assignedVersion(Declaration decl,AAssignExp.Replacement[] replacements){ // (the version of the variable that the assignment defines)
		foreach(r;replacements) if(decl is r.previous) return r.new_;
		return decl;
	}
	static Expression assignedType(Expression lhs,AAssignExp.Replacement[] replacements){ // (the static type of the assigned component `lhs`, or `null` if it depends on the value of an index)
		import ast.semantic_:typeForDecl;
		if(auto id=cast(Identifier)lhs) return id.meaning?typeForDecl(assignedVersion(id.meaning,replacements)):null;
		if(auto sl=cast(SliceExp)lhs){
			auto type=assignedType(sl.e,replacements),next=type&&!cast(TupleTy)type?component(type,0):null;
			return next?arrayTy(next):null;
		}
		auto idx=cast(IndexExp)lhs;
		auto type=idx?assignedType(idx.e,replacements):null;
		if(!type||!cast(TupleTy)type) return type?component(type,0):null;
		auto i=idx.a.asIntegerConstant();
		return i&&0<=i.get()&&i.get()<(cast(TupleTy)type).length?component(type,to!size_t(i.get())):null;
	}
	QState.Value assignedView(Expression lhs,QState.Value rhs,AAssignExp.Replacement[] replacements,Expression from,Expression stated=null){ // (a value of the static type `from` that an assignment writes into components or passes to a reversed function, with its witnesses at components of union types, as in hqir.d, see `convertUnion`, e.g., `vector(a·b+1,0)` for `ys[1]=vector(a·b+1,0);` with `ys:(⋃[n:!ℕ][m:!ℕ]. !ℕ^(n·m+1))[]`)
		if(auto tpl=cast(TupleExp)lhs){
			if(rhs.tag!=QState.Value.Tag.array_||rhs.array_.length!=tpl.e.length||cast(UnionTy)rhs.type) return rhs;
			QState.Value[] values;
			bool changed=false;
			foreach(i,l;tpl.e){
				values~=assignedView(l,rhs.array_[i],replacements,component(from,i),component(stated,i));
				changed|=values[$-1]!is rhs.array_[i];
			}
			return changed?QState.makeTuple(tupleTy(values.map!(v=>v.type).array),values):rhs;
		}
		if(!cast(IndexExp)lhs&&!cast(SliceExp)lhs&&!cast(CallExp)lhs||!rhs.isValid) return rhs;
		auto type=cast(CallExp)lhs?lhs.type:assignedType(lhs,replacements); // (of the result, for the call of a reversed function)
		if(!type||!mentionsUnion(type)&&!mentionsUnion(rhs.type)) return rhs;
		return unionView(rhs,evalType(closedType(type)),false,type,from,null,stated);
	}
	bool changesType(bool isCat)(ref Assignable!isCat ass,QState.Value rhs){ // (whether `rhs`, the value that the assignment `ass` writes, has another type than the component before)
		static if(isCat) return true;
		else{
			if(rhs.tag!=QState.Value.Tag.array_||ass.writeName !in qstate.vars) return false;
			auto type=qstate.vars[ass.writeName].type;
			foreach(i;ass.indices) if(type) type=component(type,i.isClassical()?to!size_t(i.asℤ()):0); // (a quantum index selects components of the same type)
			if(!type||!ass.slice) return !type||type!=rhs.type;
			foreach(k,ref e;rhs.array_) if(e.tag==QState.Value.Tag.array_&&component(type,to!size_t(ass.sliceL)+k)!=e.type) return true;
			return false;
		}
	}
	void unionViewAssigned(Expression lhs,AAssignExp.Replacement[] replacements,bool changesType=false){ // (the components of union types of an updated variable, e.g., after `a[i]=x` for `a:(⋃[n:!ℕ]. !ℕ^(n+1))^2` and `x:!ℕ^3`, see `unionView`)
		if(auto sl=cast(SliceExp)lhs) lhs=sl.e;
		while(auto idx=cast(IndexExp)lhs) lhs=idx.e;
		auto id=cast(Identifier)lhs;
		if(!id||!id.meaning) return;
		auto decl=assignedVersion(id.meaning,replacements);
		auto name=decl.getName;
		if(name !in qstate.vars) return;
		import ast.semantic_:typeForDecl;
		auto type=typeForDecl(decl),v=qstate.vars[name];
		if(!type||!changesType&&!mentionsUnion(type)&&!mentionsUnion(v.type)) return;
		qstate.vars[name]=unionView(v,evalType(closedType(type)),true);
	}
	void closeScope(Scope sc,bool onlyWider=false){
		if(qstate.unreachable) return;
		static if(language==silq) if(auto bs=cast(BlockScope)sc) foreach(w;bs.mergeWitnesses){ // (see `ast.scope_.Scope.mergeWitnesses`)
			auto v=runExp(w[1]).dup(qstate); // (a copy, as for the witnesses of unions, see `convertUnion`)
			if(!isOpen(w[0].vtype)) v=v.convertTo(w[0].vtype); // (with the type of the witness, e.g., `!ℕ` for the static witness `1:!𝔹`)
			qstate.assignTo(w[0].getName,v);
		}
		foreach(merged;sc.mergedVars){
			auto name=merged.getName;
			if(name !in qstate.vars) continue; // TODO: get rid of this
			assert(!!merged.mergedInto);
			import ast.semantic_:typeForDecl;
			auto type=typeForDecl(merged.mergedInto);
			if(onlyWider&&type==typeForDecl(merged)) continue;
			enforce(name in qstate.vars,text("missing variable `",name,"` when closing scope"));
			if(qstate.vars[name].type !is type)
				qstate.vars[name]=convertTo(qstate.vars[name],type,true,false,typeForDecl(merged)).toVar(qstate,false);
		}
		static if(language==silq) foreach(var;sc.forgottenVars) if(readByMerge(var)&&var.getName in qstate.vars){
			qstate.vars[var.getName].forget(qstate);
			qstate.vars.remove(var.getName);
		}
	}
	Expression closedType(Expression te){
		te=closeType(te,&readInType);
		return closeSizes(te);
	}
	QState.Value readInType(Identifier id){ return id.scope_?lookupMeaning(qstate,id.meaning,true,id.scope_):qstate.readLocal(id.meaning.getName,true); } // (an identifier analyzed in a type may have no scope, e.g., in the body of a vector comprehension)
	Expression closeSizes(Expression te){
		static bool isOpen(Expression e){
			foreach(id;e.freeIdentifiers) return true;
			return false;
		}
		if(!te||!isOpen(te)) return te;
		if(te.isSemCompleted()&&!te.isSemEvaluated()) te=te.eval();
		if(auto vt=cast(VectorTy)te){
			auto next=closeSizes(vt.next),num=vt.num;
			if(isOpen(num)){
				auto v=runTypeNumber(num);
				if(v.isValid&&v.isClassical()&&v.isℤ()) num=LiteralExp.makeInteger(v.asℤ());
			}
			if(next is vt.next&&num is vt.num) return te;
			return vectorTy(next,num);
		}
		if(auto at=cast(ArrayTy)te){
			auto next=closeSizes(at.next);
			return next is at.next?te:arrayTy(next);
		}
		if(auto tt=cast(TupleTy)te){
			return mapChanged!(type=>closeSizes(type))(tt);
		}
		if(isFixedIntTy(te)) return evalType(te);
		return te;
	}
	Expression runType(Expression e){ // (the type that a vector type, an array type, a tuple type or a classical type constructs from the values of its parts, each of which is evaluated once, as the functions that a size calls can take long, e.g., `g` for `!𝔹^g()`; null if the state is unreachable)
		Expression part(Expression e){
			auto v=runExp(e);
			return v.isValid?v.tval.eval():null;
		}
		if(auto vt=cast(VectorTy)e){
			auto next=part(vt.next);
			auto num=runTypeNumber(vt.num);
			if(!next||!num.isValid) return null;
			auto lnum=LiteralExp.makeInteger(num.asℤ());
			lnum.loc=vt.num.loc;
			return vectorTy(next,lnum);
		}
		if(auto at=cast(ArrayTy)e){
			auto next=part(at.next);
			return next?arrayTy(next):null;
		}
		if(auto tt=cast(TupleTy)e){
			return mapComponents!part(tt);
		}
		auto ct=cast(ClassicalTy)e;
		assert(!!ct);
		auto inner=part(ct.inner);
		return inner?inner.getClassical():null;
	}
	QState.Value dummyValue(Expression type){ // (of a type that can mention variables, e.g., `qt^n×qt` for `def f[n:!ℕ,qt:qtype](…)`)
		return QState.makeDummy(evalType(closedType(type)),(Expression x)=>runExp(x));
	}
	QState.Value ghostValue(QState.Value value,Expression type){ // (the value of an expression of type `type` in a ghost state, whose quantum values do not matter: a classical number that has a quantum type, e.g., `v` for the argument `4 as !uint[3]` of `def f(v:uint[3],…)`, becomes a quantum one, so that an operation that fails for it, e.g., `xs[v]`, does not fail, as for the other quantum values)
		if(!value.isValid||!type||type.isClassical()) return value;
		switch(value.tag) with(QState.Value.Tag){
			case bval,zval,intval,uintval,zmodval: break;
			default: return value;
		}
		if(evalType(closedType(type)).isClassical()) return value;
		auto ntype=value.type.getQuantum();
		return ntype?value.convertTo(ntype):value;
	}
	QState.Value runExp(Expression e){
		if(qstate.unreachable) return QState.Value.init;
		QState.Value doIt()(Expression e){
			try{
				auto r=doIt2(e);
				if(qstate.ghost) r=ghostValue(r,e.type);
				if((e.constLookup||e.implicitDup)&&consumeConst(e))
					r=r.consumeOnRead();
				if(e.implicitDup) r=r.dup(qstate);
				static if(language==silq) if(ClassicalBorrows.computed.length&&r.isValid&&!r.isClassical()&&e in ClassicalBorrows.computed) r=r.toVar(qstate,false);
				static if(language==silq) if(r.isValid&&e.type&&(mentionsUnion(e.type)||mentionsUnion(r.type))) r=unionView(r,evalType(closedType(e.type))); // (e.g., `t[i]` of type `!ℕ[]` for `t:(⋃[n:!ℕ]. !ℕ^(n+1))×!ℕ^0`)
				return r;
			}catch(Exception ex){
				version(LOCALIZE) throw localizedException(ex,e.loc);
				else throw ex;
			}
		}
		// TODO: get rid of code duplication
		pragma(inline,false) QState.Value doItCall()(CallExp ce){
			auto target=unwrap(ce.e);
			auto id=cast(Identifier)target;
			auto fe=cast(FieldExp)target;
			QState.Value thisExp=QState.nullValue;
			if(fe){
				id=fe.f;
				thisExp=doIt(fe.e);
				enforce(0, "method calls not yet supported");
				assert(0);
			} else {
				final switch(isBuiltIn(id)){
					case BuiltIn.none:
						break;
					case BuiltIn.show,BuiltIn.query:
						return qstate.makeTuple(ast.type.unit,[]);
					case BuiltIn.qabort:
						if(!qstate.state.length) return QState.Value.init;
						failForget();
						return dummyValue(ce.type); // (quantum values of a ghost state do not matter)
					case BuiltIn.dummy:
						return dummyValue(ce.type);
					case BuiltIn.move:
						assert(0,"`move` is resolved during semantic analysis");
					case BuiltIn.pi:
						enforce(0,text("built-in `",id.name,"` not yet supported"));
						assert(0);
				}
				if(id&&cast(DatDecl)id.meaning){
					auto ty=closedType(ce); // TODO: get rid of this
					if(auto zmodTy=isℤmodTy(ty)){
						if(zmodTy.isStar){
							auto vN=doIt(zmodTy.N);
							enforce(vN.isℤ,"ill-typed argument to ",zmodTy.isStar?"`ℤstar`":"`ℤmod`");
							auto N=vN.asℤ;
							enforce(N!=0,"argument of `ℤstar` cannot be `0`");
						}
					}
					return QState.typeValue(ty);
				}
			}
			QState.Value fun,arg;
			static if(language==silq) auto argumentsFirst=ce.argumentsFirst; // (see `ast.semantic_.readsOpenedWitnesses`)
			else enum argumentsFirst=false;
			if(argumentsFirst) arg=doIt(ce.arg);
			try fun=doIt(ce.e);
			catch(Exception ex){
				static if(language==silq) if(!argumentsFirst&&ce.inferredArguments) doIt(ce.arg); // (the reason, e.g., `x[1..x.length]` for the inferred type `!ℕ^(x.length sub 1)` in `dup(x[1..x.length])`)
				throw ex;
			}
			if(!argumentsFirst) arg=doIt(ce.arg);
			static if(language==silq) arg=unionArgs(ce,arg);
			static if(language==silq) if(fun.tag==QState.Value.Tag.closure&&fun.closure.context&&fun.closure.context.tag==QState.Value.Tag.record){ // (the call removes the moved captures from the context of the function, see `passContext`: from a copy, as the value can be shared, e.g., by both branches of a quantum conditional that call it)
				auto context=new QState.Value;
				*context=*fun.closure.context;
				context.record=context.record.dup;
				fun.closure=QState.Closure(fun.closure.fun,context);
			}
			string key; // (of a call in a type)
			if(inType&&id) if(auto fd=cast(FunctionDef)id.meaning) if(cast(TopScope)fd.scope_&&isPlainClassical(arg)) key=text(cast(void*)fd," ",arg.type," ",arg);
			if(key.length) if(auto known=typeCallCache.getPtr(key)) return ce.constLookup?*known:QState.dupValue(*known);
			auto r=qstate.call(fun,arg,ce.type,ce.loc);
			if(key.length&&isPlainClassical(r)) typeCallCache[key]=r;
			if(ce.newFunctionVar) qstate.assignTo(ce.newFunctionVar.getName,fun);
			else if(fun.tag==QState.Value.Tag.closure&&fun.closure.context&&(id?id.name !in qstate.vars:!ce.e.constLookup)) // (the call consumed the function value, e.g., a `once` lambda: its `const` captures are copies)
				fun.forget(qstate);
			return r;
		}
		static bool rootInBounds(Expression e){ // (whether an index or a bound of the lookups consumes the variable that they select from, e.g., `x[0..move(x).length]`, before the component is selected)
			Expression[] bounds;
			for(;;){
				if(auto idx=cast(IndexExp)e){ bounds~=idx.a; e=idx.e; continue; }
				if(auto sl=cast(SliceExp)e){ bounds~=[sl.l,sl.r]; e=sl.e; continue; }
				break;
			}
			auto root=cast(Identifier)e;
			if(root) foreach(b;bounds) foreach(x;b.subexpressions) if(auto id=cast(Identifier)x) if(id.name==root.name&&!id.constLookup&&!id.implicitDup) return true;
			return false;
		}
		static if(language==silq) QState.Value heldComponent()(Expression e){ // (the value of the lookup `e` in a closure whose context holds it as a component capture, or holds the component capture of which it reads a component, see `ast.semantic_.captureComponent`; invalid otherwise)
			ComponentCaptureDecl comp;
			Expression index;
			if(auto idx=cast(IndexExp)e){ comp=idx.componentCapture; index=idx.componentIndex; }
			else if(auto sl=cast(SliceExp)e) comp=sl.componentCapture;
			if(!comp) return QState.Value.init;
			auto root=e;
			for(;;){
				if(auto idx=cast(IndexExp)root){ root=idx.e; continue; }
				if(auto sl=cast(SliceExp)root){ root=sl.e; continue; }
				break;
			}
			auto rid=cast(Identifier)root;
			if(!rid||!rid.scope_) return QState.Value.init;
			auto v=heldComponentValue(qstate,comp,rid.scope_);
			if(v.isValid&&index) v=v[doIt(index)];
			return v;
		}
		static bool isComputed(Expression e){ // (the aggregate of a lookup is not a variable or a component of one, e.g., `f(x)` in `f(x)[0]`)
			for(;;){
				if(auto idx=cast(IndexExp)e){ e=idx.e; continue; }
				if(auto sl=cast(SliceExp)e){ e=sl.e; continue; }
				break;
			}
			return !cast(Identifier)e&&e.type&&!e.type.isClassical();
		}
		static bool atQuantumIndex(Expression e){ // (e.g., `x[j]` in `x[j][0]` with a quantum index `j`, whose value is a copy of the component that `j` selects)
			for(;;){
				if(auto idx=cast(IndexExp)e){
					if(idx.a.type&&!idx.a.type.isClassical()) return true;
					e=idx.e;
				}else if(auto sl=cast(SliceExp)e) e=sl.e;
				else return false;
			}
		}
		void releaseOthers(Expression e,QState.Value a,QState.Value l,QState.Value r){ // (the components of the value `a` of `e` that a lookup of those from `l` to `r` does not read)
			if(!isComputed(e)||a.tag!=QState.Value.Tag.array_||cast(UnionTy)a.type||!l.isClassical()||!r.isClassical()) return;
			auto cl=l.asℤ,cr=r.asℤ;
			foreach(j,ref c;a.array_) if(j<cl||j>=cr) qstate.release(c);
		}
		void hold(Expression e,ref QState.Value a,ref QState.Value[] held){ // (before a lookup in the value `a` of `e` at a quantum index, which reads another component in each basis state: the variables of the components, which are forgotten after it, `held`)
			if(!isComputed(e)||a.tag!=QState.Value.Tag.array_||cast(UnionTy)a.type) return;
			a.array_=a.array_.dup;
			foreach(ref c;a.array_){
				if(!c.isValid) continue;
				if(c.tag==QState.Value.Tag.array_){ hold(e,c,held); continue; }
				if(c.tag!=QState.Value.Tag.quval||cast(QState.QConst)c.quval) continue;
				if(auto qvar=cast(QState.QVar)c.quval) if(!qvar.consumedOnRead) continue; // (of a variable, e.g., for `x:𝔹[]`)
				c=c.toVar(qstate,false);
				held~=c;
			}
		}
		QState.Value component(bool slice)(Expression e,ref QState.Value[] indices,ref bool copy,bool copyRoot){ // (the value of a `const` lookup of an aggregate whose component a lookup selects, without copies of the other components, e.g., for `w[q]` in `w[q][1]` or `w` in `w[0]` if `w` is consumed during the borrow, unless `copyRoot`; it refers to the copies of its quantum indices `indices`; `copy`: the component has to be copied)
			static if(language==silq){
				auto held=heldComponent(e);
				if(held.isValid) return held;
			}
			try{
				if(auto id=cast(Identifier)e) if(id.consumedDuringBorrow&&!id.getInitializer()&&!copyRoot){
					auto r=lookupMeaning(qstate,id);
					enforce(r.isValid,"this identifier lookup is not yet supported");
					copy=true;
					return r;
				}
				if(auto idx=cast(IndexExp)e) if(idx.constLookup){
					auto a=component!false(idx.e,indices,copy,copyRoot),i=doIt(idx.a);
					if(!i.isClassical()){ i=i.dup(qstate); indices~=i; copy=true; hold(idx.e,a,indices); }
					auto r=a[i];
					releaseOthers(idx.e,a,i,i+qstate.makeInteger(ℤ(1)));
					return r;
				}
				if(auto sl=cast(SliceExp)e) if(sl.constLookup){
					auto a=component!true(sl.e,indices,copy,copyRoot),lo=doIt(sl.l),hi=doIt(sl.r);
					auto r=a[lo..hi];
					r.type=evalType(closedType(sl.type));
					releaseOthers(sl.e,a,lo,hi);
					return r;
				}
				return slice||consumeConst(e)?doIt(e):doIt2(e);
			}catch(Exception ex){
				version(LOCALIZE) static if(slice) throw localizedException(ex,e.loc); // (as for `doIt`)
				throw ex;
			}
		}
		pragma(inline,false) QState.Value doIt2Other()(Expression e){
			if(auto id=cast(Identifier)e){
				if(!id.meaning&&util.among(id.name,"π","pi")) return QState.π;
				// the value of a top-level constant does not depend on the state: evaluate its initializer once
				// (e.g., a large table such as a texture, which an index would otherwise rebuild for each lookup)
				auto globalKey=globalConstantKey(id);
				if(globalKey){
					if(auto cached=globalConstantCache.getPtr(globalKey))
						return id.constLookup?*cached:QState.dupValue(*cached);
				}
				if(auto init=id.getInitializer()){
					auto r=doIt2(init);
					if(globalKey&&isPlainClassical(r)){
						globalConstantCache[globalKey]=r;
						if(!id.constLookup) r=QState.dupValue(r);
					}
					return r;
				}
				auto r=lookupMeaning(qstate,id);
				enforce(r.isValid,"this identifier lookup is not yet supported");
				static if(language==silq) if(id.lazyCapture) if(auto fd=cast(FunctionDef)id.meaning) startWithChanged(r,fd,(Declaration d){ auto p=id.recaptures.find!(x=>x.meaning&&x.meaning.name&&d.name&&x.meaning.name.id==d.name.id); return p.length?p[0].type:null; });
				if(id.consumedDuringBorrow){ r=r.dup(qstate).consumeOnRead(); }
				return r;
			}
			if(auto fe=cast(FieldExp)e){
				enforce(fe.type.isClassical||fe.constLookup,"consuming fields is not yet supported");
				if(isBuiltIn(fe)){
					auto ety=unfoldTypeVariable(fe.e.type); // (the structure of the value of a type variable)
					if(cast(ArrayTy)ety||cast(VectorTy)ety||cast(TupleTy)ety||cast(VariadicTy)ety||cast(UnionTy)ety){
						assert(fe.f.name=="length");
						auto r=doIt(fe.e);
						while(cast(UnionTy)r.type&&isPair(r)) r=r.array_[1]; // (the member, in a type, whose expressions are not opened, see `ast.semantic_.openOperand`)
						enforce(r.tag==QState.Value.Tag.array_,"bad value for length lookup");
						auto length=qstate.makeInteger(ℤ(r.array_.length));
						if(isComputed(fe.e)) qstate.release(r);
						return length;
					}
				}
				// TODO: non-constant field lookup
				return qstate.readField(doIt(fe.e),fe.f.name,true);
			}
			if(auto ae=cast(AddExp)e) return doIt(ae.e1)+doIt(ae.e2);
			if(auto me=cast(SubExp)e) return doIt(me.e1)-doIt(me.e2);
			if(auto se=cast(NSubExp)e) return doIt(se.e1).opBinary!"sub"(doIt(se.e2));
			if(auto me=cast(MulExp)e) return doIt(me.e1)*doIt(me.e2);
			if(auto de=cast(DivExp)e) return doIt(de.e1)/doIt(de.e2);
			if(auto de=cast(IDivExp)e) return doIt(de.e1).opBinary!"div"(doIt(de.e2));
			if(auto me=cast(ModExp)e) return doIt(me.e1)%doIt(me.e2);
			if(auto pe=cast(PowExp)e) return doIt(pe.e1)^^doIt(pe.e2);
			if(auto ce=cast(CatExp)e){
				static if(language==silq) if(mentionsUnion(ce.type)){
					auto l=catOperand(doIt(ce.e1),ce.e1,ce.type),r=catOperand(doIt(ce.e2),ce.e2,ce.type);
					return l~r;
				}
				return doIt(ce.e1)~doIt(ce.e2);
			}
			if(auto ce=cast(BitOrExp)e) return doIt(ce.e1)|doIt(ce.e2);
			if(auto ce=cast(BitXorExp)e) return doIt(ce.e1)^doIt(ce.e2);
			if(auto ce=cast(BitAndExp)e) return doIt(ce.e1)&doIt(ce.e2);
			if(auto ce=cast(OrExp)e) return doIt(ce.e1)|doIt(ce.e2);
			if(auto ce=cast(XorExp)e) return doIt(ce.e1)^doIt(ce.e2);
			if(auto ce=cast(AndExp)e) return doIt(ce.e1)&doIt(ce.e2);
			if(auto ume=cast(UPlusExp)e) return +doIt(ume.e);
			if(auto ume=cast(UMinusExp)e) return -doIt(ume.e);
			if(auto ume=cast(UNotExp)e) return doIt(ume.e).eqZ;
			if(auto ume=cast(UBitNotExp)e) return ~doIt(ume.e);
			if(auto let=cast(LetExp)e){
				auto ret=QState.empty();
				static if(language==silq){
					if(let.s.blscope_)
						qstate.forgetVars(let.s.blscope_.forgottenVarsOnEntry);
				}
				import ast.substitute: collectBoundNamesImpl;
				SetX!Id declared,free; // (a `let` expression of a type can declare variables of the names of variables where the type is evaluated)
				foreach(stmt;let.s.s) collectBoundNamesImpl(stmt,declared);
				let.freeVarsImpl((Identifier id){ free.insert(id.id); return 0; }); // (as opposed to a variable that it redefines)
				MapX!(string,QState.Value) shadowed;
				foreach(name;declared) if(name !in free&&name.str in qstate.vars){ shadowed[name.str]=qstate.vars[name.str]; qstate.vars.remove(name.str); }
				foreach(s;let.s.s) runStm(s,ret); // (its scope is closed after the result, which can read its witnesses)
				enforce(!ret.state.length,"early returns from `let` statement not supported yet");
				auto result=doIt(let.e);
				static if(language==silq) if(result.isValid&&let.type!=let.e.type&&(mentionsUnion(let.e.type)||mentionsUnion(let.type))) result=convertTo(result,let.type,!let.e.constLookup,false,let.e.type); // (a union that keeps the values of variables of the `let` expression, see `eliminateVariables`)
				static if(language==silq){
					if(let.s.blscope_){
						// the result of a `let` in a `const` context may alias block-locals;
						// materialize an independent value before those are uncomputed
						// (it is subsequently released via `consumeOnRead`, cf. `consumeConst`)
						if(result.isValid&&!result.isClassical()&&let.constLookup&&!let.implicitDup)
							result=result.dup(qstate);
						else if(result.isValid&&!result.isClassical()&&let.s.blscope_.forgottenVars.length)
							result=result.toVar(qstate,false); // (also a value computed from block-locals, e.g., `a&x` in `let{ a:=t; } in a&x`)
						qstate.forgetVars(let.s.blscope_.forgottenVars);
					}
				}
				if(let.s.blscope_) closeScope(let.s.blscope_);
				foreach(name,v;shadowed) qstate.vars[name]=v;
				return result;
			}
			if(auto le=cast(LambdaExp)e){
				if(!le.fd.scope_&&le.fd.context&&le.fd.capturedDecls.length){ // (a function analyzed in a type has no scope, e.g., in the result of a `let` expression)
					QState.Record record;
					foreach(decl;contextDecls(le.fd)){
						auto name=decl.getName;
						if(auto comp=cast(ComponentCaptureDecl)decl){ record[name]=doIt(comp.access).dup(qstate); continue; } // (as for `buildContextFor`)
						auto constCapture=!le.fd.isConsumedCapture(decl);
						auto val=qstate.readLocal(name,constCapture);
						if(constCapture) val=QState.withDummies(val.dup(qstate)); // (as for `buildContextFor`)
						record[name]=val;
					}
					return qstate.makeFunction(le.fd,[QState.makeRecord(record)].ptr);
				}
				return qstate.makeFunction(le.fd,le.fd.scope_,false,(Expression x)=>doIt(x));
			}
			if(auto vfe=cast(VectorForExp)e){
				enforce(!!vfe.fd,"vector comprehension not analyzed");
				auto ft=cast(FunTy)vfe.fd.ftype;
				enforce(!!ft,"vector comprehension element function has no type");
				auto elemTy=ft.dom, codTy=ft.cod;
				auto fv=qstate.makeFunction(vfe.fd,vfe.fd.scope_,false,(Expression x)=>doIt(x));
				QState.Value[] values;
				if(auto range=vfe.fe.aggr.isRange){
					auto l=runExp(range.left), s=range.step?runExp(range.step):qstate.makeInteger(ℤ(1)), r=runExp(range.right);
					enforce(l.isℤ()&&r.isℤ()&&s.isℤ(),"non-integer vector comprehension ranges not yet supported");
					auto lz=l.asℤ(),rz=r.asℤ(),sz=s.asℤ();
					ℤ mz=range.leftExclusive==range.rightExclusive?floordiv(lz+rz,ℤ(2)):range.leftExclusive?rz:lz;
					auto adj=floormod(mz-lz,sz);
					if(range.leftExclusive&&adj==0) adj=sz;
					lz+=adj;
					enum body_=q{
						auto arg=convertTo(qstate.makeInteger(j),elemTy,false);
						values~=qstate.call(fv,arg,codTy,vfe.loc);
					};
					if(sz>=0){
						for(ℤ j=lz;j+cast(int)range.rightExclusive<=rz;j+=sz) mixin(body_);
					}else{
						for(ℤ j=lz;j-cast(int)range.rightExclusive>=rz;j+=sz) mixin(body_);
					}
				}else{
					auto cnt=vfe.fe.aggr.isContainer();
					assert(!!cnt);
					auto cv=doIt(cnt.e);
					enforce(cv.tag==QState.Value.Tag.array_,"bad value for vector comprehension aggregate");
					auto elemTypes=cv.type.isTupleTy();
					foreach(i,x;cv.array_){
						auto xt=elemTypes?elemTypes[i]:cv.type.elementType;
						if(xt&&xt!=elemTy) x=convertTo(x,elemTy,true);
						values~=qstate.call(fv,x,codTy,vfe.loc);
					}
				}
				fv.forget(qstate);
				return QState.makeArray(vfe.type,values);
			}
			if(auto fe=cast(ForgetExp)e){
				forget(fe);
				return qstate.makeTuple(unit,[]);
			}
			if(auto idx=cast(IndexExp)e){
				static if(language==silq){ // (read from the context, see `ast.semantic_.captureComponent`)
					auto v=heldComponent(idx);
					if(v.isValid) return !idx.constLookup&&!idx.implicitDup?v.dup(qstate):v;
				}
				QState.Value[] indices;
				bool copy=false;
				auto reads=idx.constLookup||idx.implicitDup||atQuantumIndex(idx.e); // (without a copy of the other parts of the component, also where the lookup moves the part out)
				auto a=reads?component!false(idx.e,indices,copy,rootInBounds(idx)):doIt2(idx.e),i=doIt(idx.a);
				if(!i.isClassical()){ i=i.dup(qstate); indices~=i; copy=true; if(reads) hold(idx.e,a,indices); }
				auto r=a[i];
				if(reads) releaseOthers(idx.e,a,i,i+qstate.makeInteger(ℤ(1)));
				if(copy){
					r=r.dup(qstate).consumeOnRead();
					foreach(j;indices) forget(j);
				}
				if(!idx.constLookup&&!idx.implicitDup){
					if(idx.byRef){
						if(!copy&&a.tag==QState.Value.Tag.array_&&i.isℤ()){
							a.array_[i.asℤ.to!size_t]=QState.Value.init;
						}else{
							r=r.dup(qstate).consumeOnRead();
							auto ass=getAssignable!false(idx,[]);
							ass.assign(qstate,QState.zeroLike(r,(Expression x)=>doIt(x))); // TODO: a bit hacky
							ass.release(qstate);
						}
					}else r=r.dup(qstate);
				}
				return r;
			}
			if(auto sl=cast(SliceExp)e){
				static if(language==silq) if(sl.byRef&&!sl.constLookup&&!sl.implicitDup&&atQuantumIndex(sl.e)){ // (as for an index: it leaves zeros in the component that the index selects)
					QState.Value[] indices;
					bool copy=false;
					auto a=component!true(sl.e,indices,copy,rootInBounds(sl)),l=doIt(sl.l),r=doIt(sl.r);
					enforce(l.isℤ()&&r.isℤ(),"bad slice for component replacement");
					auto res=a[l..r];
					releaseOthers(sl.e,a,l,r);
					res.type=evalType(closedType(e.type));
					res=res.dup(qstate).consumeOnRead();
					foreach(j;indices) forget(j);
					auto ass=getAssignable!false(sl,[]);
					ass.assign(qstate,QState.zeroLike(res,(Expression x)=>doIt(x)));
					ass.release(qstate);
					return res;
				}
				static if(language==silq) if(sl.byRef&&!sl.constLookup&&!sl.implicitDup){ // (a replacement moves the slice out of the aggregate, leaving holes, see `ast.semantic_.buildIndexReplacements`)
					auto a=doIt2(sl.e);
					auto l=doIt(sl.l),r=doIt(sl.r);
					enforce(a.tag==QState.Value.Tag.array_&&l.isℤ()&&r.isℤ(),"bad slice for component replacement");
					auto res=a[l..r];
					res.array_=res.array_.dup;
					res.type=evalType(closedType(e.type));
					foreach(j;to!size_t(l.asℤ)..to!size_t(r.asℤ)) a.array_[j]=QState.Value.init;
					return res;
				}
				static if(language==silq){ // (as for an index)
					auto v=heldComponent(sl);
					if(v.isValid) return !sl.constLookup&&!sl.implicitDup?v.dup(qstate):v;
				}
				QState.Value[] indices;
				bool copy=false;
				auto a=sl.constLookup||sl.implicitDup?component!true(sl.e,indices,copy,rootInBounds(sl)):doIt(sl.e),lo=doIt(sl.l),hi=doIt(sl.r);
				auto r=a[lo..hi];
				if(sl.constLookup||sl.implicitDup) releaseOthers(sl.e,a,lo,hi);
				assert(r.tag==QState.Value.Tag.array_);
				assert(QState.Value.getTag(e.type)==QState.Value.Tag.array_);
				r.type=evalType(closedType(e.type));
				if(copy){
					r=r.dup(qstate).consumeOnRead();
					foreach(j;indices) forget(j);
				}
				if(!sl.constLookup&&!sl.implicitDup) r=r.dup(qstate);
				return r;
			}
			if(auto le=cast(LiteralExp)e){
				QState.Value val;
				if(auto v = le.asIntegerConstant()) {
					if(le.type==Bool(true)){
						val = QState.makeBool(v.get() != 0);
					} else {
						val = QState.makeInteger(v.get());
					}
				} else if(auto v = le.asRationalConstant()) {
					auto t = v.get();
					auto num = t[0];
					auto den = t[1];
					if(t[3] < 0) {
						den *= ℤ(t[2])^^(-t[3]);
					} else {
						num *= ℤ(t[2])^^t[3];
					}
					if((isFixedIntTy(le.type)||isℤmodTy(le.type))&&num%den==0) val = QState.makeInteger(num/den); // (scientific notation with integral value)
					else val = QState.makeRational(ℚ(num, den));
				} else if(auto v = le.asImaginaryRationalConstant()) {
					auto t = v.get();
					auto num = t[0];
					auto den = t[1];
					auto base = t[2];
					auto exp = t[3];
					val = QState.makeComplex(QState.C(0,QState.toR(exp<0?ℚ(num,den*ℤ(base)^^(-exp)):ℚ(num*ℤ(base)^^exp,den))));
				}
				if(val.isValid()) {
					return convertTo(val, le.type, false);
				}
			}
			if(auto ite=cast(IteExp)e){
				auto cond=runExp(ite.cond);
				if(cond.isClassical()&&ite.cond.type.isClassical()){
					if(cond.neqZImpl){
						auto thenIntp=Interpreter!QState(functionDef,ite.then,qstate,hasFrame);
						auto then=thenIntp.runBranch(ite.then,ite.type,ite.constLookup,ite.implicitDup);
						qstate=thenIntp.qstate;
						return then;
					}else{
						auto othwIntp=Interpreter!QState(functionDef,ite.othw,qstate,hasFrame);
						auto othw=othwIntp.runBranch(ite.othw,ite.type,ite.constLookup,ite.implicitDup);
						qstate=othwIntp.qstate;
						return othw;
					}
				}else{
					auto thenElse=qstate.split(cond,true);
					qstate=thenElse[0];
					auto thenIntp=Interpreter!QState(functionDef,ite.then,qstate,hasFrame);
					auto then=thenIntp.runBranch(ite.then,ite.type,ite.constLookup,ite.implicitDup);
					auto constLookup=ite.constLookup;
					assert(!!ite.othw);
					assert(ite.then.s[0].constLookup==constLookup&&ite.othw.s[0].constLookup==constLookup);
					auto othwState=thenElse[1];
					auto othwIntp=Interpreter(functionDef,ite.othw,othwState,hasFrame);
					auto othw=othwIntp.runBranch(ite.othw,ite.type,ite.constLookup,ite.implicitDup);
					if(!then.isValid){ qstate=othwIntp.qstate; return othw; } // constant conditions
					if(!othw.isValid){ qstate=thenIntp.qstate; return then; }
					thenIntp.qstate.assignTo("`result",then);
					othwIntp.qstate.assignTo("`result",othw);
					qstate=thenIntp.qstate;
					qstate+=othwIntp.qstate;
					auto var=qstate.vars["`result"];
					qstate.vars.remove("`result");
					return var;
				}
			}else if(auto tpl=cast(TupleExp)e){
				auto values=tpl.e.map!(e=>doIt(e)).array; // DMD bug: map!doIt does not work
				return QState.makeTuple(e.type,values);
			}else if(auto vec=cast(VectorExp)e){
				auto et=vec.type.elementType;
				auto tt=et?null:vec.type.isTupleTy(); // (e.g., `[]` of type `𝟙` for the empty tuple as an array)
				assert(et||tt&&tt.length==vec.e.length);
				auto values=iota(vec.e.length).map!((i){
					auto e=vec.e[i],next=et?et:tt[i];
					auto value=doIt(e);
					if(e.type!=next) value=convertTo(value,next,!e.constLookup,false,e.type);
					return value;
				}).array;
				return QState.makeArray(e.type,values);
			}else if(auto ae=cast(AssertExp)e){
				auto c=runExp(ae.e);
				if(c.isValid){
					qstate=qstate.assertTrue(c);
					return qstate.makeTuple(unit,[]);
				}
			}else if(auto oe=cast(OpenExp)e){
				auto v=doIt(oe.e);
				if(!v.isValid) return v;
				if(oe.scalar){ // (its witness is the value)
					if(oe.declares) qstate.assignTo(oe.witnesses[0].getName,v.dup(qstate));
					return v;
				}
				if(cast(ArrayTy)oe.opened[0]){ // (its length is the witness)
					enforce(v.tag==QState.Value.Tag.array_,"bad value of an array type");
					if(oe.declares) qstate.assignTo(oe.witnesses[0].getName,qstate.makeInteger(ℤ(v.array_.length)));
					auto type=evalType(closedType(oe.type));
					if(oe.constLookup&&!mentionsUnion(type)&&!mentionsUnion(v.type)) return v.convertTo(type); // (a `const` read gives a view of the value, as for a variable, not a copy, which only a read that consumes it would release, e.g., not a length lookup or an index)
					return convertTo(v,type,!oe.constLookup,false,oe.e.type);
				}
				openUnions(oe.witnesses,oe.opened,v,oe.declares);
				return v;
			}else if(auto tae=cast(TypeAnnotationExp)e){
				if(tae.e.type==tae.type) return doIt(tae.e);
				//if(tae.annotationType==TypeAnnotationType.punning) return doIt(tae.e);
				if(cast(FunTy)tae.type) return doIt(tae.e); // TODO: solve properly
				bool consume=!tae.constLookup;
				auto r=convertTo(doIt(tae.e),tae.type,consume,consume,tae.e.type,null,statedType(tae.e)); // (the witnesses of unions also from the type that the program states for the operand, see `convertUnion`)
				//if(tae.constLookup) r=r.consumeOnRead();
				return r;
			} else if(cast(VectorTy)e||cast(ArrayTy)e||cast(TupleTy)e||cast(ClassicalTy)e){
				auto type=runType(e);
				return type?qstate.typeValue(type):QState.Value.init;
			} else if(cast(VariadicTy)e||cast(ProductTy)e||cast(UnionTy)e){
				auto r=qstate.typeValue(closedType(e)); // (before its components run, as they can consume variables that it mentions, e.g., `𝔹^move(n)`)
				if(auto te=cast(VariadicTy)e){
					runExp(te.next);
				}else if(auto te=cast(ProductTy)e){
					foreach(p; te.params) {
						runExp(p.dtype);
					}
				}else if(auto te=cast(UnionTy)e){
					foreach(p; te.params) {
						runExp(p.dtype);
					}
				}
				return r;
			} else if(cast(NumericTy)e || cast(TypeTy)e || cast(QNumericTy)e || cast(BottomTy)e){
				return qstate.typeValue(e);
			}else{
				enum common=q{
					auto e1=doIt(b.e1),e2=doIt(b.e2);
				};
				QState.Value rightOperand(ALogicExp b,bool evaluated){ // (or an invalid value; the variables that its evaluation consumes are forgotten where it is not evaluated, e.g., `x` for `c&&dup(move(x))==1` with `c=false`)
					auto scope_=evaluated?b.blscope_:b.forgetScope;
					if(scope_) qstate.forgetVars(scope_.forgottenVarsOnEntry);
					auto r=evaluated?doIt(b.e2):QState.Value.init;
					if(scope_&&scope_.forgottenVars.length){
						if(r.isValid&&!r.isClassical()) r=r.toVar(qstate,false); // (as for the result of a `let` expression)
						qstate.forgetVars(scope_.forgottenVars);
					}
					return r;
				}
				if(auto b=cast(AndThenExp)e){
					auto e1=doIt(b.e1);
					if(e1.isClassical()&&e1.eqZImpl){ rightOperand(b,false); return e1; }
					return e1&rightOperand(b,true);
				}else if(auto b=cast(OrElseExp)e){
					auto e1=doIt(b.e1);
					if(e1.isClassical()&&e1.neqZImpl){ rightOperand(b,false); return e1; }
					return e1|rightOperand(b,true);
				}else if(auto b=cast(LtExp)e){
					mixin(common);
					return e1.lt(e2);
				}else if(auto b=cast(LeExp)e){
					mixin(common);
					return e1.le(e2);
				}else if(auto b=cast(GtExp)e){
					mixin(common);
					return e1.gt(e2);
				}else if(auto b=cast(GeExp)e){
					mixin(common);
					return e1.ge(e2);
				}else if(auto b=cast(EqExp)e){
					mixin(common);
					return e1.eq(e2);
				}else if(auto b=cast(NeqExp)e){
					mixin(common);
					return e1.neq(e2);
				}
			}
			enforce(0,text("expression `",e,"` of type `",e.type,"` not yet supported"));
			assert(0);
		}
		QState.Value doIt2(Expression e){
			// (dispatch only: keep the frame small, as this is on the path of recursive calls)
			if(auto ce=cast(CallExp)e) return doItCall(ce);
			return doIt2Other(e);
		}
		return doIt(e);
	}
	static struct Assignable(bool isCat){
		string readName;
		string writeName;
		QState.Value[] indices;
		Location[] locations;
		QState.Value[] temps; // (the computed quantum indices, which `read` and `assign` read several times, e.g., `i&3` and `f(i)`)
		bool slice=false; // (the assignment writes the components `sliceL..sliceR` of the component that the indices select, see `getAssignable`)
		ℤ sliceL,sliceR;
		void release(ref QState state){
			foreach(t;temps) t.forget(state);
			temps=[];
		}
		QState.Value read(ref QState state){
			enforce(readName in state.vars,format("missing variable `%s`",readName));
			auto var=state.vars[readName];
			QState.Value doIt(ref QState.Value value,QState.Value[] indices,Location[] locations){
				if(!indices.length) return value;
				noreturn outOfBounds(){
					auto ex=new Exception("index out of bounds");
					version(LOCALIZE) ex=new LocalizedException(ex,locations[0]);
					throw ex;
				}
				if(!indices[0].isClassical()){
					size_t bound=size_t.max;
					switch(value.tag){
						case QState.Value.Tag.array_:
							bound=value.array_.length;
							break;
						case QState.Value.Tag.intval:
							enforce(indices.length==1,"wrong number of indices for indexing fixed-width integer");
							bound=value.intval.nbits;
							break;
						case QState.Value.Tag.uintval:
							enforce(indices.length==1,"wrong number of indices for indexing fixed-width integer");
							bound=value.uintval.nbits;
							break;
						case QState.Value.Tag.quval:
							enforce(indices.length==1,"wrong number of indices for indexing fixed-width integer");
							// TODO: store number of bits classically?
							foreach(k,v;state.state){
								auto cvalue=value.quval.get(k);
								if(cvalue.tag==QState.Value.Tag.intval)
									bound=cvalue.intval.nbits;
								else if(cvalue.tag==QState.Value.Tag.uintval)
									bound=cvalue.uintval.nbits;
								break;
							}
							break;
						default: enforce(0,text("TODO: ",value.tag)); assert(0);
					}
					auto check=indices[0].compare!"<"(state.makeInteger(ℤ(0)))|indices[0].compare!">="(state.makeInteger(ℤ(bound)));
					foreach(k,v;state.state) // TODO: this is very inefficient
						if(check.classicalValue(k).neqZImpl)
							outOfBounds();
					auto elem=value[indices[0]];
					return doIt(elem,indices[1..$],locations[1..$]);
				}
				switch(value.tag){
					case QState.Value.Tag.array_:
						auto index=indices[0].asℤ;
						if(!(0<=index&&index<value.array_.length)) outOfBounds();
						return doIt(value.array_[to!size_t(index)],indices[1..$],locations[1..$]);
					case QState.Value.Tag.intval,QState.Value.Tag.uintval,QState.Value.Tag.zmodval,QState.Value.Tag.quval:
						enforce(indices.length==1);
						auto index=indices[0].asℤ;
						return value[index];
					default: enforce(0,text("TODO: ",value.tag)); assert(0);
				}
			}
			return doIt(var,indices,locations);
		}
		void assign(ref QState state,QState.Value rhs){
			enforce(readName in state.vars,format("missing variable `%s` for assignment",readName,));
			auto var=state.vars[readName];
			void doIt(ref QState.Value value,QState.Value[] indices,Location[] locations,QState.Value condition){
				if(!indices.length&&slice){
					static if(isCat) enforce(0,"cannot concat assign to slice");
					enforce(value.tag==QState.Value.Tag.array_&&rhs.tag==QState.Value.Tag.array_,"bad value for slice assignment");
					enforce(0<=sliceL&&sliceL<=sliceR&&sliceR<=value.array_.length,"slice out of bounds");
					enforce(rhs.array_.length==sliceR-sliceL,"length mismatch in slice assignment");
					foreach(k,elem;rhs.array_){
						auto j=to!size_t(sliceL)+k;
						if(value.array_[j].isValid) elem.consumeOnRead();
						auto nelem=elem;
						if(condition.isValid) // (under a quantum index, elementwise as for an index, e.g., `x[i][l..r]` with a quantum `i`)
							nelem=state.ite(condition,nelem,value.array_[j]);
						state.assignTo(value.array_[j],nelem);
					}
					return;
				}
				if(!indices.length){
					if(value.isValid) rhs.consumeOnRead();
					auto nrhs=rhs;
					if(condition.isValid)
						nrhs=state.ite(condition,nrhs,value);
					static if(isCat) state.catAssignTo(value,nrhs);
					else state.assignTo(value,nrhs);
					return;
				}
				noreturn outOfBounds(){
					auto ex=new Exception("index out of bounds");
					version(LOCALIZE) ex=new LocalizedException(ex,locations[0]);
					throw ex;
				}
				auto tag=value.tag;
				switch(tag){
					case QState.Value.Tag.array_:
						if(indices[0].isClassical()){
							auto index=indices[0].asℤ;
							if(index<0||index>=value.array_.length) outOfBounds();
							doIt(value.array_[to!size_t(index)],indices[1..$],locations[1..$],condition);
						}else{
							foreach(i;0..value.array_.length){
								auto ncond=indices[0].compare!"=="(qstate.makeInteger(ℤ(i)));
								doIt(value.array_[i],indices[1..$],locations[1..$],condition.isValid?condition&ncond:ncond);
							}
							auto check=indices[0].compare!"<"(qstate.makeInteger(ℤ(0)))|indices[0].compare!">="(qstate.makeInteger(ℤ(value.array_.length)));
							auto ccheck=condition.isValid?condition&check:check;
							foreach(k,v;state.state) // TODO: this is very inefficient
								if(ccheck.classicalValue(k).neqZImpl)
									outOfBounds();
						}
						return;
					case QState.Value.Tag.intval,QState.Value.Tag.uintval,QState.Value.Tag.zmodval,QState.Value.Tag.quval:
						enforce(indices.length==1,"wrong number of indices for indexing fixed-width integer");
						size_t nbits=size_t.max;
						switch(tag){
							case QState.Value.Tag.intval:
								nbits=value.intval.nbits;
								break;
							case QState.Value.Tag.uintval:
								nbits=value.uintval.nbits;
								break;
							case QState.Value.Tag.quval:
								// TODO: store number of bits classically?
								foreach(k,v;state.state){
									auto cvalue=value.quval.get(k);
									if(cvalue.tag==QState.Value.Tag.intval)
										nbits=cvalue.intval.nbits;
									else if(cvalue.tag==QState.Value.Tag.uintval)
										nbits=cvalue.uintval.nbits;
									break;
								}
								break;
							default: break;
						}
						if(indices[0].isClassical()){
							auto index=indices[0].asℤ;
							if(index<0||index>=nbits) outOfBounds();
						}else{
							auto check=indices[0].compare!"<"(qstate.makeInteger(ℤ(0)))|indices[0].compare!">="(qstate.makeInteger(ℤ(nbits)));
							auto ccheck=condition.isValid?condition&check:check;
							foreach(k,v;state.state) // TODO: this is very inefficient
								if(ccheck.classicalValue(k).neqZImpl)
									outOfBounds();
						}
						auto index=indices[0];
						rhs.consumeOnRead();
						auto nrhsz=value&~(state.makeInteger(ℤ(1))<<index);
						auto nrhso=nrhsz|state.makeInteger(ℤ(1))<<index;
						auto nrhs=rhs.isClassical()?(rhs.neqZImpl?nrhso:nrhsz):state.ite(rhs,nrhso,nrhsz);
						if(condition.isValid) nrhs=state.ite(condition,nrhs,value);
						value.assign(state,nrhs);
						return;
					default: enforce(0,text("bad value for assignment"));
				}
			}
			doIt(var,indices,locations,state.nullValue);
			state.vars[writeName]=var;
			if(readName!=writeName)
				state.vars.remove(readName);
		}
	}
	Assignable!isCat getAssignable(bool isCat)(Expression lhs,AAssignExp.Replacement[] replacements){
		if(auto id=cast(Identifier)lhs){
			auto readName=id.name,writeName=readName;
			foreach(r;replacements){
				if(id.meaning is r.previous){
					writeName=r.new_.getName;
					break;
				}
			}
			return Assignable!isCat(readName,writeName,[]);
		}
		static if(language==silq) if(auto sl=cast(SliceExp)lhs){ // (the write-back of a replaced slice, see `ast.semantic_.buildIndexReplacements`)
			auto a=getAssignable!isCat(sl.e,replacements);
			auto l=runExp(sl.l),r=runExp(sl.r);
			enforce(l.isℤ()&&r.isℤ(),"bad slice bounds for assignment");
			a.slice=true;
			a.sliceL=l.asℤ;
			a.sliceR=r.asℤ;
			return a;
		}
		if(auto idx=cast(IndexExp)lhs){
			auto a=getAssignable!isCat(idx.e,replacements);
			auto index=runExp(idx.a);
			if(!index.isClassical()&&!(index.tag==QState.Value.Tag.quval&&cast(QState.QVar)index.quval&&!(cast(QState.QVar)index.quval).consumedOnRead)){
				index=index.dup(qstate);
				a.temps~=index;
			}
			a.indices~=index;
			a.locations~=idx.loc;
			return a;
		}
		enforce(0,text("assigning to `",lhs,"` not yet supported"));
		assert(0);
	}
	QState.Value canonicalValue(Expression type){
		if(!isUnit(type)) return QState.Value.init;
		if(auto tt=cast(TupleTy)type){
			auto next=tt.types.map!(ty=>canonicalValue(ty)).array;
			if(next.any!(v=>!v.isValid)) return QState.Value.init;
			return qstate.makeTuple(tt,next);
		}
		if(auto vt=cast(VectorTy)type){
			auto num=vt.num.asIntegerConstant();
			if(!num)
				return QState.Value.init;
			auto next=iota(to!size_t(num.get())).map!(i=>canonicalValue(vt.next)).array;
			return qstate.makeTuple(vt,next);
		}
		if(auto at=cast(ArrayTy)type){
			if(!isEmpty(at.next)) return QState.Value.init;
			return qstate.makeTuple(at,[]);
		}
		return QState.Value.init;
	}
	// Components of `value` that are classical in `type` but quantum in `value` must have the same value in all basis
	// states: they are uncomputed and replaced by that classical value. (Used when reverse-calling a function whose
	// result has classical components: the reversed function takes them as classical arguments.)
	QState.Value classicalize(QState.Value value,Expression type){
		if(!type||value.isClassical()) return value;
		if(type.isClassical()){
			QState.Value result;
			bool first=true;
			foreach(k,_;qstate.state){
				auto v=value.classicalValue(k.dup()); // (without consuming the components that it reads, which the `forget` below needs, as for `QState.project`, e.g., those of a moved variable, see `QVar.consumedOnRead`)
				if(first){
					result=v;
					first=false;
					if(qstate.ghost) break; // (the value may differ in a ghost state)
				}else enforce(v.compare!"=="(result).neqZImpl,"cannot convert quantum value to classical value when reversing a function call: the value differs between basis states");
			}
			if(first){ // no basis states (a ghost state whose quantum data failed)
				qstate.unreachable=true;
				return QState.Value.init;
			}
			forget(value,result);
			return result;
		}
		if(value.tag==QState.Value.Tag.array_){
			QState.Value[] elements;
			if(auto tt=type.isTupleTy()){
				enforce(tt.length==value.array_.length,"length mismatch in reversed function call");
				foreach(i,e;value.array_) elements~=classicalize(e,tt[i]);
			}else if(auto vt=cast(VectorTy)type){
				foreach(e;value.array_) elements~=classicalize(e,vt.next);
			}else if(auto at=cast(ArrayTy)type){
				foreach(e;value.array_) elements~=classicalize(e,at.next);
			}else return value;
			return qstate.makeTuple(type,elements);
		}
		return value;
	}
	void assignTo(bool isCat=false)(Expression lhs,QState.Value rhs,AAssignExp.Replacement[] replacements){
		if(auto tae=cast(TypeAnnotationExp)lhs){
			static bool check(Expression from,Expression to){
				if(!from||!to) return false;
				if(to.isClassical()) return from.isClassical();
				auto ft=from.isTupleTy(),tt=to.isTupleTy();
				if(ft&&tt){
					if(ft.length!=tt.length) return false;
					foreach(i;0..ft.length)
						if(!check(ft[i],tt[i])) return false;
					return true;
				}
				Expression fe,te;
				if(auto fa=cast(ArrayTy)from) fe=fa.next;
				else if(auto fv=cast(VectorTy)from) fe=fv.next;
				if(fe&&!ft&&tt) return iota(tt.length).all!(i=>check(fe,tt[i]));
				if(auto ta=cast(ArrayTy)to) te=ta.next;
				else if(auto tv=cast(VectorTy)to) te=tv.next;
				if(fe&&te) return check(fe,te);
				return true;
			}
			if(tae.annotationType==TypeAnnotationType.coercion&&cast(CallExp)tae.e
			   &&!check(tae.t,tae.e.type))
				rhs=classicalize(rhs,tae.e.type); // (reverse call of a function whose result has classical components)
			return assignTo!isCat(tae.e,convertTo(rhs,tae.e.type,true),replacements);
		}
		if(auto id=cast(Identifier)lhs){
			static if(isCat){
				qstate.catAssignTo(id.name,rhs);
				foreach(r;replacements){
					if(id.meaning is r.previous){
						enforce(id.name in qstate.vars,format("missing variable `%s` for assignment",id.name));
						auto writeName=r.new_.getName;
						if(id.name!=writeName){
							qstate.vars[writeName]=qstate.vars[id.name];
							qstate.vars.remove(id.name);
						}
						break;
					}
				}
				static if(language==silq) unionViewAssigned(lhs,replacements);
			}else qstate.assignTo(id.name,rhs);
		}else if(auto tpl=cast(TupleExp)lhs){
			enforce(!isCat,"cannot concat assign to tuple expression");
			enforce(rhs.tag==QState.Value.Tag.array_,"bad value for assignment");
			enforce(tpl.e.length==rhs.array_.length,"length mismatch for pattern matching against array");
			foreach(i;0..tpl.e.length)
				assignTo!isCat(tpl.e[i],rhs.array_[i],replacements);
		}else if(cast(IndexExp)lhs||cast(SliceExp)lhs){
			auto ass=getAssignable!isCat(lhs,replacements);
			ass.assign(qstate,rhs);
			static if(language==silq) unionViewAssigned(lhs,replacements,changesType(ass,rhs));
			ass.release(qstate);
		}else if(auto ce=cast(CallExp)lhs){
			enforce(!isCat,"cannot concat assign to function call expression");
			bool isAbort=false;
			switch(isBuiltInCall(ce)){
				case BuiltIn.qabort:
					isAbort=true;
					break;
				case BuiltIn.dummy:
					forget(rhs,dummyValue(ce.type));
					return;
				default: break;
			}
			if(isAbort){
				if(qstate.state.length) failForget();
				forget(rhs);
			}else{
				auto f=ce.e,oft=cast(ProductTy)f.type;
				if(oft.annotation>=Annotation.qfree&&oft.nargs&&oft.isConstForReverse.all){ // (also classical parameters that are not `const`, which the reversal takes as inputs, e.g., `n` for `zeros(k):=w` with `def zeros(n:!ℕ)qfree:𝔹^n`, whose reversed function would take a value whose type depends on them)
					auto oldConstLookup=ce.constLookup;
					ce.constLookup=true;
					scope(exit) ce.constLookup=oldConstLookup;
					forget(rhs,runExp(ce));
				}else{
					enforce(!!oft,"reversed function call not yet supported");
					auto fv=runExp(f);
					if(fv.tag==QState.Value.Tag.closure){
						auto ft=fv.closure.fun.ftype;
						enforce(fv.closure.fun.scope_&&ft&&ft.captureAnnotation<=CaptureAnnotation.const_&&ft.annotation>=Annotation.mfree,"reversed function call not yet supported");
						auto constForReverse=constForReversedCall(ft,oft);
						auto rf=reverseFunction(fv.closure.fun,constForReverse), rft=rf.ftype;
						if(constForReverse.length!=ft.nargs){
							if(auto version_=fv.closure.fun.componentParameters) if(version_ !is fv.closure.fun) ft=version_.ftype;
							if(constForReverse.length!=ft.nargs) constForReverse=null;
						}
						auto context=qstate.reverseClosureContext(rf,fv);
						auto rfv=qstate.makeClosure(rft,QState.Closure(rf,context));
						//auto rfv=qstate.makeFunction(rf);
						auto rfret=rft.cod; // TODO: probably semantic analysis has to explicitly compute this
						auto r=reverseCallRewriter(ft,ce.loc,constForReverse); // TODO: would be nice to not require this
						QState.Value constArg;
						Q!(Expression,QState.Value)[] unitArgs; // (defined by the reverse call, see `assignMoved`)
						void handleUnitArg(Expression arg,Expression type){
							// (the parameter type may depend on generic parameters of the function value)
							type=closeType(type,(Identifier id){
								if(fv.closure.context){
									auto ctx=*fv.closure.context;
									if(ctx.tag==QState.Value.Tag.record&&id.name in ctx.record)
										return ctx.record[id.name];
								}
								return QState.Value.init;
							});
							enforce(isUnit(type),"reversed function call not yet supported");
							auto val=canonicalValue(type);
							enforce(val.isValid,"reversed function call not yet supported");
							assignTo(arg,val,[]);
							unitArgs~=q(arg,val);
						}
						auto components=constForReverse.length==1&&!constForReverse[0]&&oft.nargs>1&&iota(oft.nargs).all!(i=>!oft.isConstForReverse[i]||isType(oft.argTy(i).getQuantum())); // (the function takes all arguments as one tuple, e.g., for `f:=g:!𝔹×!𝔹 !→mfree 𝔹×𝔹` with `def g(x:𝔹×𝔹)…`)
						bool given(size_t i){ return (components||!constForReverse[i])&&oft.isConstForReverse[i]; } // (a `moved` quantum argument whose classical value the pattern has, as the static type takes it as a classical one, e.g., `1` in `f(1,0):=y;` for `f:=g:!𝔹×!𝔹 !→mfree 𝔹×𝔹` with `def g(x:𝔹,const y:𝔹)`)
						auto anyGiven=(components||constForReverse.length==oft.nargs)&&iota(oft.nargs).any!given;
						if(oft.nargs&&oft.isConstForReverse.all&&!anyGiven){
							constArg=runExp(ce.arg);
						}else if(!oft.isConstForReverse.any&&!constForReverse.any){
							// no const arg
							enforce(rf.params.length==1&&equal(rft.isConst,only(false))&&!rft.isTuple,"reversed function call not yet supported"); // (the parameter is classical for a classical result)
						}else if(!ft.isTuple||components){
							assert(ft.nargs==1);
							if(constForReverse[0]){
								assert(!oft.isConstForReverse.any);
								handleUnitArg(ce.arg,ft.dom);
								constArg=runExp(ce.arg);
							}else{
								enforce(anyGiven,"reversed function call not yet supported");
							}
						}else{
							enforce(oft.dom.isTupleTy,"reversed function call not yet supported");
							oft=oft.setTuple(true);
							auto tpl=cast(TupleExp)ce.arg;
							enforce(!!tpl&&tpl.length==oft.isConst.length,"reversed function call not yet supported");
							QState.Value[] cargs;
							if(r.constTuple){
								foreach(i,arg;tpl.e){
									if(constForReverse[i]){
										if(!oft.isConstForReverse[i])
											handleUnitArg(arg,ft.argTy(i));
										cargs~=runExp(arg);
									}
								}
							}else{
								enforce(constForReverse.count!(x=>x)==1);
								foreach(i,arg;tpl.e){
									if(constForReverse[i]){
										if(!oft.isConstForReverse[i])
											handleUnitArg(arg,ft.argTy(i));
										constArg=runExp(arg);
										break;
									}
								}
							}
							if(r.constTuple) constArg=qstate.makeTuple(r.constType,cargs);
						}
						void assignMoved(QState.Value result){
							// the function value may have `const` parameters that are not `const` in the static type:
							// the reverse call defines those arguments as their unique values
							scope(success) foreach(ua;unitArgs) assignTo(ua[0],ua[1],replacements);
							void assign(size_t i,Expression arg,QState.Value value){
								if(anyGiven&&given(i)) forget(value,runExp(arg).convertTo(value.type));
								else assignTo(arg,value,replacements);
							}
							if(!constForReverse.any&&!anyGiven) return assignTo(ce.arg,result,replacements);
							if(components){
								if(oft.isConstForReverse.all) return forget(result,runExp(ce.arg).convertTo(result.type));
								auto tpl=cast(TupleExp)ce.arg;
								enforce(tpl&&result.tag==QState.Value.Tag.array_&&tpl.length==result.array_.length,"reversed function call not yet supported");
								foreach(i,arg;tpl.e) assign(i,arg,result.array_[i]);
								return;
							}
							if(!ft.isTuple&&anyGiven) return assign(0,ce.arg,result);
							if(ft.nargs&&constForReverse.all){ // TODO: remove?
								assert(rft.cod is unit);
								return;
							}
							auto tpl=cast(TupleExp)ce.arg;
							enforce(!!tpl);
							if(r.movedTuple){
								enforce(result.tag==QState.Value.Tag.array_,"wrong number of moved arguments to reversed call");
								enforce(constForReverse.count!(x=>!x)==result.array_.length);
								size_t j=0;
								foreach(i,arg;tpl.e){
									if(!constForReverse[i])
										assign(i,arg,result.array_[j++]);
								}
							}else{
								enforce(constForReverse.count!(x=>!x)==1,"wrong number of moved arguments to reversed call");
								foreach(i,arg;tpl.e){
									if(!constForReverse[i]){
										assign(i,arg,result);
										break;
									}
								}
							}
						}
						if(rft.nargs&&rft.isConst.all){
							enforce(rhs.tag==QState.Value.Tag.array_&&rhs.array_.length==0,"bad right-hand side for reversed call");
							// assignment is on unit. can just drop rhs.
							auto result=qstate.call(rfv,constArg,rfret,ce.loc);
							assignMoved(result);
						}else if(!rft.isConst.any){
							assert(!rft.isConst.any);
							auto result=qstate.call(rfv,rhs,rfret,ce.loc);
							assignMoved(result);
						}else if(rf.separateInputs){
							auto args=(r.constTuple?constArg.array_:[constArg])~rhs;
							auto result=qstate.call(rfv,qstate.makeTuple(tupleTy(args.map!(a=>a.type).array),args),rfret,ce.loc);
							assignMoved(result);
						}else if(rf.params.length==2){
							enforce(rft.isConst[0]!=rft.isConst[1],"reversed call not yet supported");
							auto constLast=rft.isConst[1];
							auto args=constLast?[rhs,constArg]:[constArg,rhs];
							auto aty=tupleTy(constLast?[r.movedType,r.constType]:[r.constType,r.movedType]); // TODO: get rid of this
							auto arg=qstate.makeTuple(aty,args);
							auto result=qstate.call(rfv,arg,rfret,ce.loc);
							assignMoved(result);
						}else enforce(0,"reversed call not yet supported");
					}
				}
			}
		}else if(auto ce=cast(CatExp)lhs){
			enforce(!isCat);
			enforce(rhs.tag==QState.Value.Tag.array_, "split not supported in simulator");
			auto len=rhs.array_.length;
			ℤ mid;
			import util.maybe:Maybe,just;
			Maybe!ℤ a,b;
			if(auto l1=knownLength(ce.e1,false)){
				auto len1=runExp(l1).asℤ;
				a=just(len1);
				mid=len1;
			}
			if(auto l2=knownLength(ce.e2,false)){
				auto len2=runExp(l2).asℤ;
				b=just(len2);
				if(!a) mid=len-len2;
			}
			if(!a&&!b) enforce(0, "this split is not yet supported");
			import std.format:format;
			if(a&&!b) enforce(a.get<=len, format("need at least %s elements to split, only got %s",a.get,len));
			if(!a&&b) enforce(b.get<=len, format("need at least %s elements to split, only got %s",b.get,len));
			if(a&&b) enforce(a.get+b.get==len, format("incompatible lengths for split: %s + %s ≠ %s",a.get,b.get,len));
			auto e1=rhs[0.ℤ..mid],e2=rhs[mid.ℤ..len.ℤ];
			void assignPart(Expression lhs,QState.Value part){ // (converted by all annotations, from the outside, e.g., to `!ℤ^1` and then to `!ℕ^1` for `(x coerce !ℕ^1) coerce !ℤ^1`)
				for(;;){
					part=convertTo(part,lhs.type,true);
					auto tae=cast(TypeAnnotationExp)lhs;
					if(!tae) break;
					lhs=tae.e;
				}
				assignTo(lhs,part,replacements);
			}
			assignPart(ce.e1,e1);
			assignPart(ce.e2,e2);
		}else enforce(0,text("assignment to `",lhs,"` is not yet supported"));
	}
	void catAssignTo(Expression lhs,QState.Value rhs,AAssignExp.Replacement[] replacements){
		return assignTo!true(lhs,rhs,replacements);
	}
	void swap(Expression e1,Expression e2,Expression[] lhs){ // TODO: swap Values directly if supported
		auto a1=getAssignable!false(e1,[]);
		auto a2=getAssignable!false(e2,[]);
		auto tmp=a1.read(qstate).dup(qstate);
		auto changed=changesType(a2,tmp);
		a1.assign(qstate,a2.read(qstate).dup(qstate));
		tmp.consumeOnRead();
		a2.assign(qstate,tmp);
		static if(language==silq) foreach(l;lhs) unionViewAssigned(l,[],changed);
		a1.release(qstate);
		a2.release(qstate);
	}
	void failForget(){ // (a `forget` fails for all basis states)
		if(qstate.ghost) return;
		enforce(opt.projectForget,"bad forget");
		// (nothing is left, but the code after it still reports its errors, e.g., for `0:𝔹:=1:𝔹; assert(0);`, and it may not terminate: it runs with the basis states before the `forget`, as a branch that no basis state reaches)
		qstate.ghostDepth++;
		qstate.nothingLeft=true;
	}
	void project(QState.Value cond){ // (for `--project-forget`)
		if(qstate.ghost) return;
		auto rest=qstate.project(cond);
		if(rest.state.length) qstate=rest;
		else failForget();
	}
	void forget(QState.Value lhs,QState.Value rhs){
		if(opt.projectForget){
			project(lhs.hasOtherFunction(rhs)?QState.makeBool(false):lhs.eq(rhs));
			if(qstate.ghost) return lhs.forget(qstate);
		}
		lhs.forget(qstate,rhs);
	}
	void forget(QState.Value lhs){
		lhs.forget(qstate);
	}
	void forget(ForgetExp fe){
		if(fe.var.type&&fe.var.type.isClassical){
			auto var=runExp(fe.var);
			if(fe.val){
				auto val=runExp(fe.val),equal=var.compare!"=="(val);
				if(opt.projectForget) project(equal);
				else if(!equal.neqZImpl) enforce(0,"bad forget"~var.otherCaptures(val));
			}
			void doForget(Expression e){
				if(auto id=cast(Identifier)e){
					if(!id.implicitDup){
						assert(id.name !in qstate.vars,text(id));
						//qstate.vars.remove(id.name);
					}
				}else if(auto tpl=cast(TupleExp)e){
					foreach(t;tpl.e)
						doForget(t);
				}
			}
			doForget(fe.var);
		}else{
			if(fe.val) forget(runExp(fe.var),runExp(fe.val));
			else forget(runExp(fe.var));
		}
	}
	void runStm(Expression e,ref QState retState){
		try{
			runStm2(e,retState);
		}catch(Exception ex){
			version(LOCALIZE) throw localizedException(ex,e.loc);
			else throw ex;
		}
	}
	void runStm2(Expression e,ref QState retState){
		if(qstate.unreachable) return;
		if(opt.trace && !functionDef.boolAttribute(Id.s!"artificial")){
			writeln(qstate);
			writeln();
			writeln("STATEMENT");
			writeln(e);
			writeln();
		}
		if(auto ae=cast(AssignExp)e){
			runStmAssignExp(ae,retState);
		}else if(auto ae=cast(DefineExp)e){
			runStmDefineExp(ae,retState);
		}else if(auto ce=cast(CatAssignExp)e){
			runStmCatAssignExp(ce,retState);
		}else if(isOpAssignExp(e)){
			QState.Value perform(QState.Value a,QState.Value b){
				if(cast(OrElseAssignExp)e) return a|b;
				if(cast(AndThenAssignExp)e) return a&b;
				if(cast(AddAssignExp)e) return a+b;
				if(cast(SubAssignExp)e) return a-b;
				if(cast(NSubAssignExp)e) return a.opBinary!"sub"(b);
				if(cast(MulAssignExp)e) return a*b;
				if(cast(DivAssignExp)e) return a/b;
				if(cast(IDivAssignExp)e) return a.opBinary!"div"(b);
				if(cast(ModAssignExp)e) return a%b;
				if(cast(PowAssignExp)e){
					// TODO: enforce constraints on domain
					return a^^b;
				}
				if(cast(BitOrAssignExp)e) return a|b;
				if(cast(BitXorAssignExp)e) return a^b;
				if(cast(BitAndAssignExp)e) return a&b;
				if(cast(OrAssignExp)e) return a|b;
				if(cast(XorAssignExp)e) return a^b;
				if(cast(AndAssignExp)e) return a&b;
				enforce(0,"unsupported assignment operator");
				assert(0);
			}
			auto ae=cast(AAssignExp)e;
			assert(!!ae);
			auto ass=getAssignable!false(ae.e1,ae.replacements);
			void assignOperand(){ // (a copy of the operand, which the statement only reads, e.g., of `y` for `x[0]||=y`)
				auto rhs=runExp(ae.e2);
				if(rhs.isValid&&!rhs.isClassical()&&ae.e2.constLookup&&!ae.e2.implicitDup) rhs=rhs.dup(qstate);
				ass.assign(qstate,rhs);
			}
			if(cast(OrElseAssignExp)e&&ae.e1.type.isClassical()){
				auto lhs=ass.read(qstate);
				enforce(lhs.isClassical(),"unexpected quantum condition");
				if(!lhs.neqZImpl) assignOperand();
			}else if(cast(AndThenAssignExp)e&&ae.e1.type.isClassical()){
				auto lhs=ass.read(qstate);
				enforce(lhs.isClassical(),"unexpected quantum condition");
				if(lhs.neqZImpl) assignOperand();
			}else{
				auto lhs=ass.read(qstate),rhs=runExp(ae.e2);
				ass.assign(qstate,perform(lhs,rhs));
			}
			ass.release(qstate);
		}else if(auto call=cast(CallExp)e){
			runExp(call).forget(qstate);
		}else if(auto ce=cast(CompoundExp)e){
			foreach(s;ce.s) runStm(s,retState);
			if(ce.blscope_) closeScope(ce.blscope_,true); // (the merged types can be wider, e.g., if they mention a `const` local of the block)
		}else if(auto ite=cast(IteExp)e){
			runStmIteExp(ite,retState);
		}else if(auto with_=cast(WithExp)e){
			runStmWithExp(with_,retState);
		}else if(auto re=cast(RepeatExp)e){
			runStmRepeatExp(re,retState);
		}else if(auto fe=cast(ForExp)e){
			runStmForExp(fe,retState);
		}else if(auto we=cast(WhileExp)e){
			runStmWhileExp(we,retState);
		}else if(auto dw=cast(DoWhileExp)e){
			runStmDoWhileExp(dw,retState);
		}else if(auto re=cast(ReturnExp)e){
			runStmReturnExp(re,retState);
		}else if(auto ae=cast(AssertExp)e){
			runStmAssertExp(ae,retState);
		}else if(auto oe=cast(ObserveExp)e){
			enforce(0,"TODO: observe?");
			assert(0);
		}else if(auto fe=cast(ForgetExp)e){
			forget(fe);
		}else if(auto ce=cast(CommaExp)e){
			runStm(ce.e1,retState);
			runStm(ce.e2,retState);
		}else if(auto fd=cast(FunctionDef)e){
			qstate.declareFunction(fd,(Expression x)=>runExp(x));
			static if(language==silq) if(fd.changedCaptures.length) startWithChanged(qstate.vars[fd.getName],fd,(Declaration d){ import ast.semantic_:typeForDecl; return typeForDecl(d); });
		}else if(cast(Declaration)e){
			// do nothing
		}else{
			enforce(0,text("statement `",e,"` is not yet supported"));
		}
	}
	void assign(ABinaryExp ae,VarDecl[] witnesses,Expression[] opened,AAssignExp.Replacement[] replacements){
		auto rhs=runExp(ae.e2);
		openUnions(witnesses,opened,rhs);
		static if(language==silq) rhs=opened.length?assignedView(ae.e1,rhs,replacements,opened[$-1]):assignedView(ae.e1,rhs,replacements,ae.e2.type,statedType(ae.e2));
		assignTo(ae.e1,rhs,replacements);
	}
	pragma(inline,false) void runStmAssignExp(AssignExp ae,ref QState retState){
			assign(ae,ae.witnesses,ae.opened,ae.replacements);
		}
	void openUnions(VarDecl[] witnesses,Expression[] opened,ref QState.Value rhs,bool define=true,bool consume=true){ // (the witnesses of the unions of the value, from its pairs, see `ast.semantic_.openUnions` and `convertUnion`; without `define`, they are defined already, see `OpenExp`; without `consume`, the value is not consumed, e.g., that of a `const` parameter, which the caller still has, see `runFun`)
			foreach(i,w;witnesses){
				if(cast(ArrayTy)opened[i]){ // (its length is the witness, see `ast.semantic_.declareWitnesses`)
					enforce(rhs.tag==QState.Value.Tag.array_,"bad value of an array type");
					if(define) qstate.assignTo(w.getName,qstate.makeInteger(ℤ(rhs.array_.length)));
					rhs=consume?convertTo(rhs,evalType(closedType(opened[i+1])),true,false,opened[i]):unionView(rhs,evalType(closedType(opened[i+1])),false,opened[i+1],opened[i]); // (a conversion that consumes the value marks its quantum variables as consumed when they are read, which would make them dangling references in the variables that still hold them)
					continue;
				}
				auto type=evalType(closedType(opened[i]));
				if(cast(UnionTy)type){
					rhs=unionView(rhs,type);
					enforce(cast(UnionTy)rhs.type&&isPair(rhs),"bad value of a union type");
					if(define) qstate.assignTo(w.getName,rhs.array_[0]);
					rhs=rhs.array_[1];
					continue;
				}
				if(!define) continue;
				// (a union that the values of the earlier witnesses normalize, e.g., `⋃[m:!ℕ]. 𝔹^(n₍₁₎+m)` to `𝔹[]` for `n₍₁₎=0` (see `unionOf`), whose value is the member: the witness of its type)
				UnionTy u;
				Expression witness=null;
				if(auto su=cast(UnionTy)opened[i]){
					auto cod=closeType(su.cod,&readInType);
					if(cod.isSemCompleted()&&!cod.isSemEvaluated()) cod=cod.eval();
					witness=runtimeWitness(rhs,unionTy(su.name,su.dom,cod),u);
					if(!witness&&su.name&&!cod.freeIdentifiers.any!(id=>id.id==su.name)&&QState.hasDummy(su.dom)){ // (one that they eliminate, e.g., `m` in `⋃[m:!ℕ]. !ℕ^(n₍₁₎·m+1)` for `n₍₁₎=0`: any value is a witness)
						qstate.assignTo(w.getName,dummyValue(su.dom));
						continue;
					}
				}
				enforce(!!witness,text("cannot determine the value of `",w.getName,"` for a value of type `",rhs.type,"` in `",opened[i],"`"));
				qstate.assignTo(w.getName,runExp(witness));
			}
		}
	pragma(inline,false) void runStmDefineExp(DefineExp ae,ref QState retState){
			if(ae.isSwap){
				auto tpl=cast(TupleExp)unwrap(ae.e2),lhs=cast(TupleExp)unwrap(ae.e1);
				enforce(tpl&&lhs);
				swap(tpl.e[0],tpl.e[1],lhs.e);
			}else{
				assign(ae,ae.witnesses,ae.opened,[]);
			}
		}
	pragma(inline,false) void runStmCatAssignExp(CatAssignExp ce,ref QState retState){
			auto lhs=ce.e1,rhs=runExp(ce.e2);
			static if(language==silq){
				auto type=lhs.type;
				import ast.semantic_:typeForDecl;
				if(auto id=cast(Identifier)lhs) foreach(r;ce.replacements) if(id.meaning is r.previous) type=typeForDecl(r.new_); // (its elements can have another type, e.g., `!𝔹[]` after `ys~=[z]` with `z:!𝔹[]`)
				rhs=catOperand(rhs,ce.e2,type);
			}
			catAssignTo(lhs,rhs,ce.replacements);
		}
	pragma(inline,false) void runStmIteExp(IteExp ite,ref QState retState){
			auto cond=runExp(ite.cond);
			if(cond.isClassical()&&ite.cond.type.isClassical()){
				if(cond.neqZImpl){
					auto thenIntp=Interpreter!QState(functionDef,ite.then,qstate,hasFrame);
					thenIntp.run(retState);
					thenIntp.closeScope(ite.then.blscope_);
					qstate=thenIntp.qstate;
				}else{
					auto othwIntp=Interpreter!QState(functionDef,ite.othw,qstate,hasFrame);
					othwIntp.run(retState);
					othwIntp.closeScope(ite.othw.blscope_);
					qstate=othwIntp.qstate;
				}
			}else{
				auto thenOthw=qstate.split(cond,true);
				qstate=thenOthw[0];
				auto othw=thenOthw[1];
				auto thenIntp=Interpreter(functionDef,ite.then,qstate,hasFrame);
				thenIntp.run(retState);
				thenIntp.closeScope(ite.then.blscope_);
				qstate=thenIntp.qstate;
				enforce(!!ite.othw);
				auto othwIntp=Interpreter(functionDef,ite.othw,othw,hasFrame);
				othwIntp.run(retState);
				othwIntp.closeScope(ite.othw.blscope_);
				othw=othwIntp.qstate;
				qstate+=othw;
			}
		}
	pragma(inline,false) void runStmWithExp(WithExp with_,ref QState retState){
			runStm(with_.trans,retState);
			runStm(with_.bdy,retState);
			runStm(with_.itrans,retState);
		}
	static if(language==silq) void startWithChanged(ref QState.Value fun,FunctionDef fd,scope Expression delegate(Declaration) type){ // (the captures that `fd` changes before it calls itself, whose types can be weaker when it starts, see `ast.semantic_.captureChanged`; `type`: of the captured value)
		if(!fd.changedCaptures.length||fun.tag!=QState.Value.Tag.closure||!fun.closure.context) return;
		foreach(decl;contextDecls(fd)){
			auto entry=fd.startType(decl);
			auto v=entry?fun.closure.context.record.getPtr(decl.getName):null;
			auto from=v?type(decl):null;
			if(!from||from==entry) continue;
			*v=convertTo(*v,entry,true,false,from).toVar(qstate,false);
		}
	}
	void convertOnLoopEntry(CompoundExp bdy){ // (the variables from outside whose types the loop weakens at its start, with their static types before the loop for the witnesses of unions, see `ast.semantic_.recordLoopEntryConversions`)
			static if(language==silq) if(auto bs=cast(BlockScope)bdy.blscope_) foreach(c;bs.entryConversions){
				auto name=c[0].getName;
				if(name !in qstate.vars||!mentionsUnion(c[1])&&!mentionsUnion(c[2])) continue; // (other weakenings keep the representation, as the call of the lowered loop, e.g., of `-1e9:!ℤ` for `!ℝ`)
				qstate.vars[name]=convertTo(qstate.vars[name],c[2],true,false,c[1]).toVar(qstate,false);
			}
		}
	pragma(inline,false) void runStmRepeatExp(RepeatExp re,ref QState retState){
			auto rep=runExp(re.num);
			if(rep.isℤ()){
				auto z=rep.asℤ();
				convertOnLoopEntry(re.bdy);
				auto intp=Interpreter(functionDef,re.bdy,qstate,hasFrame);
				for(ℤ x=0;x<z;++x){
					if(opt.trace) writeln("repetition: ",x+1);
					intp.run(retState);
					intp.closeScope(re.bdy.blscope_);
				}
				qstate=intp.qstate;
			}else{
				enforce(0,"TODO?");
				/+auto bound=rep.floor();
				auto intp=Interpreter(functionDef,re.bdy,qstate,hasFrame);
				qstate.state=typeof(qstate.state).init;
				for(ℤ x=0;;++x){
					auto thenOthw=intp.qstate.split(bound.le(QState.makeInteger(x)));
					qstate += thenOthw[0];
					intp.qstate = thenOthw[1];
					//intp.qstate.error = zero;
					if(intp.qstate.unreachable) break;
					if(opt.trace) writeln("repetition: ",x+1);
					intp.run(retState);
					intp.closeScope(re.bdy.blscope_);
				}+/
			}
		}
	pragma(inline,false) void runStmForExp(ForExp fe,ref QState retState){
			if(auto range=fe.aggr.isRange){
				auto l=runExp(range.left), s=range.step?runExp(range.step):qstate.makeInteger(ℤ(1)), r=runExp(range.right);
				if(l.isℤ()&&r.isℤ()&&s.isℤ()){
					auto lz=l.asℤ(),rz=r.asℤ(),sz=s.asℤ();
					convertOnLoopEntry(fe.bdy);
					auto intp=Interpreter(functionDef,fe.bdy,qstate,hasFrame);
					enum body_=q{
						if(opt.trace) writeln("loop-index: ",j);
						intp.qstate.assignTo(fe.loopVar.getName,qstate.makeInteger(j).convertTo(fe.loopVar.vtype));
						intp.run(retState);
						intp.closeScope(fe.bdy.blscope_);
					};
					ℤ mz=range.leftExclusive==range.rightExclusive?floordiv(lz+rz,ℤ(2)):range.leftExclusive?rz:lz;
					auto adj=floormod(mz-lz,sz);
					if(range.leftExclusive&&adj==0) adj=sz;
					lz+=adj;
					if(sz>=0){
						for(ℤ j=lz;j+cast(int)range.rightExclusive<=rz;j+=sz) mixin(body_);
					}else{
						for(ℤ j=lz;j-cast(int)range.rightExclusive>=rz;j+=sz) mixin(body_);
					}
					qstate=intp.qstate;
				}else{ // (rational or real bounds)
					enforce(s.isℤ(),"non-integer step of a loop");
					auto aligned=range.leftExclusive==range.rightExclusive?((l+r)/qstate.makeInteger(ℤ(2))).floor():range.leftExclusive?r:l;
					auto adj=(aligned-l)%s;
					if(range.leftExclusive&&adj.compare!"=="(qstate.makeInteger(ℤ(0))).asBoolean) adj=s;
					auto j=l+adj;
					bool up=s.asℤ()>=0;
					convertOnLoopEntry(fe.bdy);
					auto intp=Interpreter(functionDef,fe.bdy,qstate,hasFrame);
					for(;;j=j+s){
						auto first=up?j:r,second=up?r:j;
						if(!(range.rightExclusive?first.compare!"<"(second):first.compare!"<="(second)).asBoolean) break;
						if(opt.trace) writeln("loop-index: ",j);
						intp.qstate.assignTo(fe.loopVar.getName,j.convertTo(fe.loopVar.vtype));
						intp.run(retState);
						intp.closeScope(fe.bdy.blscope_);
					}
					qstate=intp.qstate;
				}
			}else{
				enforce(0,"non-ranged for loops not yet supported");
			}
		}
	pragma(inline,false) void runStmWhileExp(WhileExp we,ref QState retState){
			convertOnLoopEntry(we.bdy);
			auto intp=Interpreter(functionDef,we.bdy,qstate,hasFrame);
			for(;;){
				if(intp.qstate.unreachable) break;
				auto cond=intp.runExp(we.cond);
				if(!cond.asBoolean) break;
				intp.run(retState);
				intp.closeScope(we.bdy.blscope_);
			}
			qstate=intp.qstate;
		}
	pragma(inline,false) void runStmDoWhileExp(DoWhileExp dw,ref QState retState){
			convertOnLoopEntry(dw.bdy);
			auto intp=Interpreter(functionDef,dw.bdy,qstate,hasFrame);
			auto lsc=dw.bdy.blscope_;
			for(;;){
				if(intp.qstate.unreachable) break;
				intp.qstate.forgetVars(lsc.forgottenVarsOnEntry);
				foreach(s;dw.bdy.s) intp.runStm(s,retState);
				if(intp.qstate.unreachable) break;
				auto cond=intp.runExp(dw.cond);
				if(!cond.asBoolean){
					intp.qstate.forgetVars(dw.exitScope.forgottenVarsOnEntry);
					intp.qstate.forgetVars(dw.exitScope.forgottenVars,true);
					intp.closeScope(dw.exitScope);
					break;
				}
				auto rintp=Interpreter(functionDef,dw.reset,intp.qstate,hasFrame);
				rintp.run(retState);
				rintp.closeScope(dw.reset.blscope_);
				intp.qstate=rintp.qstate;
				intp.qstate.forgetVars(lsc.forgottenVars,true);
				intp.closeScope(lsc);
			}
			qstate=intp.qstate;
		}
	pragma(inline,false) void runStmReturnExp(ReturnExp re,ref QState retState){
			auto value = convertTo(re.e,functionDef.ret);
			if(functionDef.context&&functionDef.contextName.startsWith("this"))
				value = QState.makeTuple(tupleTy([re.e.type,contextTy(true)]),[value,qstate.readLocal(functionDef.contextName,false)]);
			qstate.assignTo("`value",value);
			static if(language==silq) qstate.forgetVars(re.forgottenVars);
			//closeScope(re.scope_);
			if(functionDef.isNested) // caller takes care of context
				qstate.vars.remove(functionDef.contextName);
			string[] locals; // (classical variables that the analysis does not forget where nested branches return: their values can differ between the paths that return, e.g., the length of `ks` for `if a { ks~=[1]; if b { return x; } else { return y; } } else { … }`)
			foreach(name,ref v;qstate.vars) if(!name.startsWith("`")&&(!v.type||v.isClassical())) locals~=name;
			foreach(name;locals) qstate.vars.remove(name);
			if(hasFrame){
				assert("`parent" in qstate.vars);
				//assert(qstate.vars.length==2); // `value and `parent
			}//else assert(qstate.vars.length==1); // only `value
			retState += qstate; // TODO: compute distributions?
			qstate=QState.empty();
		}
	pragma(inline,false) void runStmAssertExp(AssertExp ae,ref QState retState){
			auto cond=runExp(ae.e);
			qstate=qstate.assertTrue(cond);
		}
	void run(ref QState retState){
		static if(language==silq){
			if(statements.blscope_)
				qstate.forgetVars(statements.blscope_.forgottenVarsOnEntry);
		}
		foreach(s;statements.s){
			runStm(s,retState);
			// writeln("cur: ",cur);
		}
		static if(language==silq){
			if(statements.blscope_)
				qstate.forgetVars(statements.blscope_.forgottenVars,true);
		}
	}
	void runFun(ref QState retState){
		static if(language==silq) ClassicalBorrows.record(functionDef);
		static if(language==silq) auto checksTypes=!functionDef.lowersLoop; // (the parameter types of the function of a lowered loop are the types of the values that the loop carries, which are defined before the loop: they are not evaluated again at each iteration, which would call the functions that they mention again, e.g., `f` for `const a:!ℕ^(f()[0])`)
		else enum checksTypes=true;
		if(checksTypes) foreach(p;functionDef.params){
			runExp(p.dtype);
		}
		static if(language==silq) foreach(p;functionDef.params){ // (an argument that the call has not converted, see `unionArgs`)
			if(!p.vtype) continue;
			auto v=qstate.vars.getPtr(p.getName);
			if(v&&(mentionsUnion(p.vtype)||mentionsUnion(v.type))) qstate.vars[p.getName]=unionView(*v,evalType(closedType(p.vtype)));
			if(v&&p.ownWitnesses.length){ // (of a `const` parameter, see `ast.semantic_.openParameters`)
				auto pv=qstate.vars[p.getName];
				openUnions(p.witnesses,p.opened,pv,true,false);
			}
		}
		if(functionDef.rret) runExp(functionDef.rret);
		run(retState);
		retState+=qstate;
		qstate=QState.empty();
	}
}
