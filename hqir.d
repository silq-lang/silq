import core.exception: AssertError;
import util: MapX, MapSX, IdMapSX, SetX;
import std.conv: ConvOverflowException, text, to;
import std.stdio: File, stderr;
import std.array: Appender, appender, array, join;
import std.string: endsWith;
import std.format: format;
import std.functional: partial;
import std.algorithm: map, filter, canFind, count, countUntil, all, any, fold;
import std.range: iota, zip, repeat, chain;
import std.utf: byCodeUnit, byDchar;
import std.bigint: BigInt, toDecimalString;
import std.traits: EnumMembers;
import std.algorithm.mutation: swap, reverse;
import std.math: frexp, isFinite;
import std.meta: AliasSeq;

import util.maybe;

import ast_sem = ast.semantic_;
import ast_exp = ast.expression;
import ast_ty = ast.type;
import ast_decl = ast.declaration;
import ast_scope = ast.scope_;
import ast_lex = ast.lexer;
import ast_conv = ast.conversion;
import ast_low = ast.lowerings;

import ast.lexer: Tok, TokenType;
import ast.expression: Id, Expression, UnaryExp, BinaryExp;
import ast.semantic_: typeForDecl;
import ast.reverse: knownLength;

mixin("alias ast_ty_Nt = ast_ty.\u2115t;");
mixin("alias ast_ty_Zt = ast_ty.\u2124t;");
mixin("alias ast_ty_Qt = ast_ty.\u211at;");
mixin("alias ast_ty_R = ast_ty.\u211d;");
mixin("alias ast_ty_C = ast_ty.\u2102;");

mixin("alias ast_ty_ZmodTy = ast_ty.\u2124modTy;");
mixin("alias ast_ty_isZmodTy = ast_ty.is\u2124modTy;");

mixin("alias ast_ty_NumericType_Nt = ast_ty.NumericType.\u2115t;");
mixin("alias ast_ty_NumericType_Zt = ast_ty.NumericType.\u2124t;");
mixin("alias ast_ty_NumericType_Qt = ast_ty.NumericType.\u211at;");
mixin("alias ast_ty_NumericType_R = ast_ty.NumericType.\u211d;");
mixin("alias ast_ty_NumericType_C = ast_ty.NumericType.\u2102;");

mixin("alias ast_conv_ZtoFixedConversion = ast_conv.\u2124toFixedConversion;");
mixin("alias ast_conv_UintToNConversion = ast_conv.UintTo\u2115Conversion;");
mixin("alias ast_conv_IntToZConversion = ast_conv.IntTo\u2124Conversion;");

mixin("alias ast_conv_ZmodCoercion = ast_conv.\u2124modCoercion;");
mixin("alias ast_conv_ZtoZmodConversion = ast_conv.\u2124to\u2124modConversion;");
mixin("alias ast_conv_ZmodToNConversion = ast_conv.\u2124modTo\u2115Conversion;");
mixin("alias ast_conv_UintToZmodCoercion = ast_conv.UintTo\u2124modCoercion;");
mixin("alias ast_conv_ZmodToUintCoercion = ast_conv.\u2124modToUintCoercion;");

mixin("alias ast_conv_ZstarToZmodConversion = ast_conv.\u2124starTo\u2124modConversion;");
mixin("alias ast_conv_ZmodToZstarCoercion = ast_conv.\u2124modTo\u2124starCoercion;");

static immutable string opComma = ",";
static immutable string opConcat = "~";
static immutable string opDefine = ":=";
static immutable string opAssign = "\u2190";
static immutable string opConcatAssign = opConcat ~ opAssign;

alias Unit = void[0];
enum unit = Unit.init;

alias IdMap(T) = MapSX!(Id,T);
alias IdSet=IdMap!Unit;

static size_t regCtr = 0;
static size_t lambdaCtr = 0;

static immutable size_t MAX_UNROLL_LENGTH = 16;
static immutable size_t MAX_CONSTANT_BITS = 4096; // (of the integers of a table of constants that the code generator evaluates, see `CCGen.constant`)

private string mangleName(ast_exp.Identifier id) {
	auto b = appender!string;
	bool first = true;
	bool esc = false;
	foreach(c; id.name.byCodeUnit) {
		if((!first && c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_') {
			b.put(c);
		} else {
			esc = true;
			if(!first) b.put('.');
			b.put("0123456789abcdef"[c >> 4]);
			b.put("0123456789abcdef"[c & 15]);
		}
		first = false;
	}
	if(!esc) return id.name;
	return b[];
}

private size_t constantComponents(Expression e) { // (the number of literals of an expression that consists of literals only: their negations, the tuples and vectors of such expressions, and their conversions, e.g., a table of constants `([1,-2,3]:!int[32][])`; 0 for any other expression)
	if(cast(ast_exp.LiteralExp) e) return 1;
	if(auto ue = cast(UnaryExp!(Tok!"-")) e) return constantComponents(ue.e);
	if(auto ta = cast(ast_exp.TypeAnnotationExp) e) return constantComponents(ta.e);
	Expression[] es;
	if(auto te = cast(ast_exp.TupleExp) e) es = te.e;
	else if(auto ve = cast(ast_exp.VectorExp) e) es = ve.e;
	else return 0;
	size_t n = 0;
	foreach(x; es) {
		auto k = constantComponents(x);
		if(!k) return 0;
		n += k;
	}
	return n;
}

private bool isReturnLambda(ast_decl.FunctionDef parent, ast_decl.FunctionDef child) {
	if(Id.s!"artificial" !in parent.attributes) return false;
	if(parent.body_.s.length != 1) return false;
	auto ret = cast(ast_exp.ReturnExp)parent.body_.s[0];
	if(!ret) return false;
	auto lam = cast(ast_exp.LambdaExp)ret.e;
	if(!lam) return false;
	return lam.fd is child;
}

static immutable string HEX = "0123456789abcdef";
private void escapeStr(Appender!string* o, string val) {
	o.put('"');
	foreach(c; val.byDchar) {
		if(c == '"' || c == '\\') {
			o.put('\\');
		}
		if(c >= 32 && c <= 126) {
			o.put(c);
			continue;
		}
		o.put('\\');
		if(c < 128) {
			o.put('x');
		} else {
			if(c < (1 << 16)) {
				o.put('u');
			} else {
				o.put('U');
				o.put(HEX[c >> 28]);
				o.put(HEX[(c >> 24) & 15]);
				o.put(HEX[(c >> 20) & 15]);
				o.put(HEX[(c >> 16) & 15]);
			}
			o.put(HEX[(c >> 12) & 15]);
			o.put(HEX[(c >> 8) & 15]);
		}
		o.put(HEX[(c >> 4) & 15]);
		o.put(HEX[c & 15]);
	}
	o.put('"');
}

private static ast_lex.Location locEnd(ast_lex.Location loc) {
	if(!loc.rep) return loc;
	return ast_lex.Location(loc.rep[$-1..$], loc.line + cast(int) loc.rep[0..$-1].byCodeUnit.count!(c => c == '\n'));
}

final class CReg {
	string name;
	immutable size_t index;
	bool unreachable; // (defined under a condition that never holds, see `CodeWriter.writeOp`: a merge ignores it, see `ScopeWriter.valMerge`)

	this() scope @safe {
		this.index = regCtr++;
	}

	override string toString() const @safe {
		if(name) {
			return format("$%s.%d", name, index);
		} else {
			return format("$%d", index);
		}
	}

private:
	string asStr;
}

final class QReg {
	string name;
	immutable size_t index;

	this() scope @safe {
		this.index = regCtr++;
	}

	override string toString() const @safe {
		if(name) {
			return format("%%%s.%d", name, index);
		} else {
			return format("%%%d", index);
		}
	}
}

static immutable string ctypeBitvec = "builtin.bitvec";
static immutable string ctypeQtArray = "builtin.qtypes";
static immutable string ctypeSilqRational = "silq.rational";
static immutable string ctypeSilqComplex = "silq.complex";
static immutable string ctypeSilqTuple = "silq.tuple";
static immutable string ctypeSilqUnion = "silq.union";
static immutable string ctypeSilqArray = "silq.array";
static immutable string ctypeSilqQFunc = "silq.qfunc";
static immutable string ctypeRTTI = "silq.rtti";

static immutable string opCond = "cond";
static immutable string opAbort = "abort";

static immutable string opCallAsClassicalIndirect = "call_as_classical";
static immutable string opCallClassicalIndirect = "classical_call";
static immutable string opCallMeasureIndirect = "call";
static immutable string opCallMfreeIndirect = "mfree_call";
static immutable string opCallQfreeIndirect = "qfree_call";
static immutable string opCallMfreeRevIndirect = "mfree_call_rev";
static immutable string opCallQfreeRevIndirect = "qfree_call_rev";

private string opCallClassical(string name) {
	if(!name.ptr) return opCallClassicalIndirect;
	assert(name.length > 0);
	return format("classical_call[%s]", name);
}

private string opCallMeasure(string name) {
	if(!name.ptr) return opCallMeasureIndirect;
	assert(name.length > 0);
	return format("call[%s]", name);
}

private string opCallMfree(string name) {
	if(!name.ptr) return opCallMfreeIndirect;
	assert(name.length > 0);
	return format("mfree_call[%s]", name);
}

private string opCallQfree(string name) {
	if(!name.ptr) return opCallQfreeIndirect;
	assert(name.length > 0);
	return format("qfree_call[%s]", name);
}

private string opCallMfreeRev(string name) {
	if(!name.ptr) return opCallMfreeRevIndirect;
	assert(name.length > 0);
	return format("mfree_call_rev[%s]", name);
}

private string opCallQfreeRev(string name) {
	if(!name.ptr) return opCallQfreeRevIndirect;
	assert(name.length > 0);
	return format("qfree_call_rev[%s]", name);
}

static immutable string opAllocError = "qfree_call[qbuiltin.error]";
static immutable string opAllocQubit = "qfree_call[silq_builtin.alloc_qubit]";
static immutable string opAllocBitvec = "qfree_call[qbuiltin.alloc_bitvec]";
static immutable string opAllocUint = "qfree_call[silq_builtin.alloc_uint]";
static immutable string opAllocUnit = "qfree_call[qbuiltin.alloc_unit]";
static immutable string opAllocQubit0 = "qfree_call[qbuiltin.alloc_0]";
static immutable string opAllocQubit1 = "qfree_call[qbuiltin.alloc_1]";
static immutable string opDeallocError = "qfree_call_rev[qbuiltin.error]";
static immutable string opDeallocQubit0 = "qfree_call_rev[qbuiltin.alloc_0]";
static immutable string opDeallocQubit1 = "qfree_call_rev[qbuiltin.alloc_1]";
static immutable string opDeallocBitvec = "qfree_call_rev[qbuiltin.alloc_bitvec]";
static immutable string opDeallocUnit = "qfree_call_rev[qbuiltin.alloc_unit]";
static immutable string opInplaceNot = "qfree_call[qbuiltin.X]";
static immutable string opLiftedNot = "qfree_call[qbuiltin.lifted_X]";
static immutable string opDup = "qfree_call[qbuiltin.dup]";
static immutable string opUndup = "qfree_call_rev[qbuiltin.dup]";
static immutable string opMeasureQubit = "call[qbuiltin.measure_qubit]";
static immutable string opMeasureBitvec = "call[qbuiltin.measure_bitvec]";
static immutable string opMeasureUint = "call[silq_builtin.measure_uint]";
static immutable string opForget = "autoforget";
static immutable string opCSplit = "csplit";
static immutable string opQSplit = "qsplit";
static immutable string opCMerge = "cmerge";
static immutable string opQMerge = "qmerge";
static immutable string opCat = "qfree_call[qbuiltin.cat]";
static immutable string opUncat = "qfree_call_rev[qbuiltin.cat]";
static immutable string opIndexDupI = "qfree_call[silq_builtin.cindex_i]";
static immutable string opIndexDupD = "qfree_call[silq_builtin.cindex_d]";
static immutable string opQIndexDup = "qfree_call[silq_builtin.qindex]";
static immutable string opSliceI = "qfree_call[silq_builtin.cslice_i]";
static immutable string opSliceD = "qfree_call[silq_builtin.cslice_d]";
static immutable string opIndexSwapI = "qfree_call[silq_builtin.cswap_i]";
static immutable string opIndexSwapD = "qfree_call[silq_builtin.cswap_d]";
static immutable string opQIndexSwap = "qfree_call[silq_builtin.qswap]";

private string opPack(size_t n) {
	if(n == 0) return opAllocUnit;
	return "qfree_call[qbuiltin.pack]";
}

private string opUnpack(size_t n) {
	if(n == 0) return opDeallocUnit;
	return "qfree_call_rev[qbuiltin.pack]";
}

struct QCapture {
	CReg qtype;
	QReg qreg;
}

struct FunctionValue {
	FunctionInfo info;
	CReg[] cCapR;
	CCGen ccg;
	QCGen qcg;
	ast_ty.CaptureAnnotation captureAnnotation;
	CReg[] qCapConstT;
	QReg[] qCapConstR;
	CReg[] qCapMovedT;
	QReg[] qCapMovedR;
	bool spent = false;

	QReg[] quantumCaptures(bool moved) { // (the quantum parts of the `const` or the moved captures for a direct call, `null` for units: none if the value has no quantum part, see `Value.newFunction`)
		if(qcg) return moved ? qCapMovedR : qCapConstR;
		return (moved ? info.movedCaptures : info.constCaptures).filter!(cap => cap.hasQuantum).map!(cap => cast(QReg) null).array;
	}

	FunctionValue getSpent(CCGen ccg, QCGen qcg) {
		auto r = this;
		r.ccg = ccg;
		r.qcg = qcg;
		r.qCapMovedT = [];
		r.qCapMovedR = [];
		r.spent = true;
		return r;
	}

	QReg moveToQReg() {
		assert(ccg && qcg);
		QReg qregConst = null, qregMoved = null;
		if(hasConstCapture(captureAnnotation)) {
			qregConst = qcg.pack(qCapConstT, qCapConstR);
		}
		if(!spent && hasMovedCapture(captureAnnotation)) {
			qregMoved = qcg.pack(qCapMovedT, qCapMovedR);
		}

		QReg qreg = null;
		if(qregConst && qregMoved) {
			auto qtypeConst = ccg.qtTuple(qCapConstT);
			auto qtypeMoved = ccg.qtTuple(qCapMovedT);
			qreg = qcg.pack([qtypeConst, qtypeMoved], [qregConst, qregMoved]);
		} else if(qregConst) {
			qreg = qregConst;
		} else if(qregMoved) {
			qreg = qregMoved;
		}

		if(!qreg) {
			qreg = qcg.allocUnit();
		}

		this = typeof(this).init;
		return qreg;
	}
}

final class Value {
	CReg _creg = null;
	QReg _qreg = null;

	FunctionValue func;

	@property
	bool hasQuantum() {
		if(func.qcg) return true;
		return !!_qreg;
	}

	@property
	bool hasClassical() {
		return !!_creg;
	}

	@property
	CReg creg() {
		return _creg;
	}

	@property
	QReg qreg() {
		if(func.qcg) {
			assert(!_qreg);
			_qreg = func.moveToQReg();
		}
		return _qreg;
	}

	override string toString() {
		if(func.info) return format("func[%s]", func.info.prettyName);
		return format("(%s,%s)", _creg, _qreg);
	}

	static Value newReg(CReg creg, QReg qreg) {
		auto v = new Value();
		v._creg = creg;
		v._qreg = qreg;
		return v;
	}

	static Value newFunction(ScopeWriter sc, FunctionInfo fi, Value[] constCaptures, Value[] movedCaptures, CReg[] constQTypes, CReg[] movedQTypes, CReg[] typeCalls) { // (`constQTypes`, `movedQTypes`: the quantum types of the captures, as their values were taken, see `getFunc`)
		auto cCapR = appender!(CReg[]);
		void prepareCaptures(CapInfo[] info, Value[] captures, CReg[] qtypes, ref Appender!(CReg[]) qCapT, ref Appender!(QReg[]) qCapR) {
			foreach(i, cap; info) {
				auto val = captures[i];
				if(cap.hasClassical) {
					cCapR.put(val.creg);
				} else if(val.hasClassical) {
					assert(0, "Capture has no classical component but argument does");
				}
				if(val.hasQuantum) {
					assert(cap.hasQuantum, "Capture has no quantum component but argument does");
					assert(val.qreg);
					qCapT.put(qtypes[i] ? qtypes[i] : sc.getQType(typeForDecl(cap.innerDecl), val));
					qCapR.put(val.qreg);
				} else if(cap.hasQuantum) {
					qCapT.put(sc.ctx.qtUnit);
					qCapR.put(null);
				}
			}
		}
		auto qCapConstT = appender!(CReg[]);
		auto qCapConstR = appender!(QReg[]);
		prepareCaptures(fi.constCaptures, constCaptures, constQTypes, qCapConstT, qCapConstR);
		auto qCapMovedT = appender!(CReg[]);
		auto qCapMovedR = appender!(QReg[]);
		prepareCaptures(fi.movedCaptures, movedCaptures, movedQTypes, qCapMovedT, qCapMovedR);
		cCapR.put(typeCalls);

		auto v = new Value();
		v._creg = sc.ccg.funcPack(fi.indirectName, cCapR[]);

		auto qtypeConst = hasConstCapture(fi.captureAnnotation) ? sc.ccg.qtTuple(qCapConstT[]) : null;
		auto qtypeMoved = hasMovedCapture(fi.captureAnnotation) ? sc.ccg.qtTuple(qCapMovedT[]) : null;

		CReg qtype;
		if(qtypeConst && qtypeMoved) {
			qtype = null;
		} else if(qtypeConst) {
			qtype = qtypeConst;
		} else if(qtypeMoved) {
			qtype = qtypeMoved;
		}

		if((!qtype || qtype is sc.ctx.qtUnit) && (!qtypeConst || qtypeConst is sc.ctx.qtUnit) && (!qtypeMoved || qtypeMoved is sc.ctx.qtUnit)) {
			foreach(val; chain(constCaptures, movedCaptures)) {
				if(val.hasQuantum) sc.qcg.deallocUnit(val.qreg);
			}
			if(typeHasQuantum(fi.fd.ftype)) { // (a value of a quantum function type without quantum part, as for `genPromote`: its captures have none, e.g., a function that a coercion makes quantum; the calls of `implCall` pass units for them, see `directCaptures`)
				assert(qtypeConst || qtypeMoved);
				v._creg = qtype ? sc.ccg.qfuncPack(v._creg, qtype) : sc.ccg.qfuncPack2(v._creg, qtypeConst, qtypeMoved);
			}
			v.func = FunctionValue(fi, cCapR[]);
			return v;
		}

		assert(!!qtype ^ (qtypeConst && qtypeMoved));
		v._creg = qtype ? sc.ccg.qfuncPack(v._creg, qtype) : sc.ccg.qfuncPack2(v._creg, qtypeConst, qtypeMoved);
		v.func = FunctionValue(fi, cCapR[], sc.ccg, sc.qcg, fi.captureAnnotation, qCapConstT[], qCapConstR[], qCapMovedT[], qCapMovedR[]);
		return v;
	}

	void setName(ast_exp.Identifier name) {
		if(_creg && !_creg.name) _creg.name = mangleName(name);
		if(_qreg && !_qreg.name) _qreg.name = mangleName(name);
	}
}

private bool valueIsZero(Expression exp) {
	if (auto m = exp.asIntegerConstant(true)) {
		return m.get() == 0;
	}
	return false;
}

private bool emptyByType(Expression ty) { // (a vector of length `0` or an empty tuple, whose values have no components; not an array type, of which `()` is a value as well)
	ty = ast_exp.unfoldTypeVariable(ty);
	if(auto vecTy = cast(ast_ty.VectorTy) ty) return valueIsZero(vecTy.num);
	if(auto tupTy = cast(ast_ty.TupleTy) ty) return !tupTy.length;
	return false;
}

private bool typeHasClassical(Expression ty) {
	assert(ty);
	if(ast_ty.isEmpty(ty)) return true;
	if(cast(ast_ty.ArrayTy) ty) {
		return true; // `⊥[]` carries classical length `0`
	}
	if(auto tupTy = cast(ast_ty.TupleTy) ty) {
		return tupTy.runs.any!(run => typeHasClassical(run.type));
	}
	if(auto vecTy = cast(ast_ty.VectorTy) ty) {
		return !valueIsZero(vecTy.num) && typeHasClassical(vecTy.next);
	}
	if(auto intTy = ast_ty.isFixedIntTy(ty)) {
		return intTy.isClassical;
	}
	if(auto zmodTy = ast_ty_isZmodTy(ty)) {
		return zmodTy.isClassical;
	}
	return ast_ty.hasClassicalComponent(ty);
}

private bool typeHasQuantum(Expression ty) {
	assert(ty);
	if(!ast_ty.hasQuantumComponent(ty)) return false;
	if(auto tupTy = cast(ast_ty.TupleTy) ty) {
		return tupTy.runs.any!(run => typeHasQuantum(run.type));
	}
	if(auto vecTy = cast(ast_ty.VectorTy) ty) {
		return !valueIsZero(vecTy.num) && typeHasQuantum(vecTy.next);
	}
	if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
		return typeHasQuantum(arrTy.next);
	}
	if(auto intTy = ast_ty.isFixedIntTy(ty)) {
		if(intTy.isClassical) return false;
		return !valueIsZero(intTy.bits);
	}
	if(auto intTy = ast_ty_isZmodTy(ty)) {
		return !intTy.isClassical;
	}
	return true;
}

private bool typeHasQDep(Expression ty) {
	assert(ty);
	if(!ast_ty.hasClassicalComponent(ty)) return false;
	if(!ast_ty.hasQuantumComponent(ty)) return false;
	if(auto tupTy = cast(ast_ty.TupleTy) ty) {
		return tupTy.runs.any!(run => typeHasQDep(run.type));
	}
	if(auto vecTy = cast(ast_ty.VectorTy) ty) {
		return !valueIsZero(vecTy.num) && typeHasQDep(vecTy.next);
	}
	if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
		return typeHasQuantum(arrTy.next);
	}
	if(ast_ty.isFixedIntTy(ty)) {
		return false;
	}
	if(ast_ty_isZmodTy(ty)) {
		return false;
	}
	return true;
}

private bool hasMovedCapture(ast_ty.CaptureAnnotation captureAnnotation) {
	final switch(captureAnnotation) with(ast_ty.CaptureAnnotation) {
		case none: return false;
		case const_: return false;
		case moved: return true;
		case once: return true;
		case spent: return false;
	}
}

private bool hasConstCapture(ast_ty.CaptureAnnotation captureAnnotation) {
	final switch(captureAnnotation) with(ast_ty.CaptureAnnotation) {
		case none: return false;
		case const_: return true;
		case moved: return false;
		case once: return true;
		case spent: return true;
	}
}

private void putRet(FunctionInfo fi, ref CReg[] cRet, ref QReg[] qRet, Value v) {
	if(!fi || fi.retHasClassical) {
		cRet = [v.creg];
	} else {
		assert(!v.creg);
	}
	if(!fi || fi.retHasQuantum) {
		qRet = [v.qreg];
	} else {
		assert(!v.qreg, format("callee returns no quantum component but caller wants it"));
	}
}

private enum ConvertFlags {
	noop = 0,
	check = 1,
	classical = 2,
	quantum = 4,
}

private ConvertFlags qpromoteFlags(Expression ty) {
	if(!typeHasQuantum(ty)) {
		return ConvertFlags.noop;
	}
	if(auto tupTy = cast(ast_ty.TupleTy) ty) {
		return tupTy.runs.fold!((v, run) => v | qpromoteFlags(run.type))(ConvertFlags.noop);
	}
	if(auto vecTy = cast(ast_ty.VectorTy) ty) {
		if(valueIsZero(vecTy.num)) return ConvertFlags.noop;
		return qpromoteFlags(vecTy.next);
	}
	if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
		return qpromoteFlags(arrTy.next);
	}
	if(auto prodTy = cast(ast_ty.ProductTy) ty) {
		return ConvertFlags.classical;
	}
	return ConvertFlags.classical | ConvertFlags.quantum;
}

private ConvertFlags conversionFlags(ast_conv.Conversion conv) {
	assert(!!conv);
	static ConvertFlags get(T)(T conv){
		static if(
			is(T == ast_conv.NoOpConversion) ||
			is(T == ast_conv.AnnotationPun) ||
			is(T == ast_conv.TypeConversion) ||
			is(T == ast_conv.ExplosionConversion)
		) {
			return ConvertFlags.noop;
		}else static if(
			is(T == ast_conv_UintToNConversion) ||
			is(T == ast_conv_IntToZConversion)
		) {
			return ConvertFlags.noop;
		}else static if(
			is(T == ast_conv.NumericConversion)
		) {
			auto r = ConvertFlags.classical;
			if(conv.from == ast_ty_Nt() && conv.to == ast_ty_Zt()) r = ConvertFlags.noop;
			return r;
		}else static if(
			is(T == ast_conv.NumericCoercion)
		) {
			auto r = ConvertFlags.classical;
			if(conv.from == ast_ty_Zt() && conv.to == ast_ty_Nt()) r = ConvertFlags.noop;
			if(conv.needsCheck) r |= ConvertFlags.check;
			return r;
		}else static if(
			is(T == ast_conv.QuantumPromotion)
		) {
			assert(!typeHasQuantum(conv.from));
			return qpromoteFlags(conv.to);
		}else static if(
			is(T == ast_conv.TransitiveConversion)
		) {
			return conversionFlags(conv.a) | conversionFlags(conv.b);
		}else static if(
			is(T == ast_conv.TupleConversion)
		) {
			return conv.elements.fold!((v, sub) => v | conversionFlags(sub))(ConvertFlags.noop);
		}else static if(
			is(T == ast_conv.VectorConversion)
		) {
			auto r = conversionFlags(conv.next);
			if(conv.checkLength) r |= ConvertFlags.check;
			return r;
		}else static if(
			is(T == ast_conv.ArrayConversion)
		) {
			return conversionFlags(conv.next);
		}else static if(
			is(T == ast_conv.ArrayToVectorConversion)
		) {
			auto r = ConvertFlags.classical;
			if(conv.checkLength) r |= ConvertFlags.check;
			return r;
		}else static if(
			is(T == ast_conv.VectorToArrayConversion)
		) {
			return ConvertFlags.classical;
		}else static if(
			is(T == ast_conv.FunctionConversion)
		) {
			// annotation conversions are no-op
			auto r = conversionFlags(conv.dom) | conversionFlags(conv.cod);
			auto ffrom = cast(ast_ty.ProductTy)conv.from, fto = cast(ast_ty.ProductTy)conv.to;
			assert(ffrom && fto);
			return r != ConvertFlags.noop || ffrom.captureAnnotation != fto.captureAnnotation ? ConvertFlags.classical : ConvertFlags.noop;
		}else static if(
			is(T == ast_conv.FixedToVectorConversion)
		) {
			auto t = ast_ty.isFixedIntTy(conv.from);
			assert(t);
			auto r = t.isClassical ? ConvertFlags.classical : ConvertFlags.noop;
			if(conv.checkLength) r |= ConvertFlags.check;
			return r;
		}else static if(
			is(T == ast_conv.VectorToFixedConversion)
		) {
			auto t = ast_ty.isFixedIntTy(conv.to);
			assert(t);
			auto r = t.isClassical ? ConvertFlags.classical : ConvertFlags.noop;
			if(conv.checkLength) r |= ConvertFlags.check;
			return r;
		}else static if(
			is(T == ast_conv.BoolToFixedConversion)
		) {
			auto r = ConvertFlags.noop;
			if(typeHasClassical(conv.to)) r |= ConvertFlags.classical;
			if(!ast_ty.isFixedIntTy(conv.to).isClassical) r |= ConvertFlags.quantum;
			if(conv.checkNonzero) r |= ConvertFlags.check;
			return r;
		}else static if(
			is(T == ast_conv.UnmultiplexConversion)
		) {
			return conv.conversions.fold!((v, sub) => v | conversionFlags(sub))(ConvertFlags.noop);
		}else static if(
			is(T == ast_conv.ImplosionCoercion) ||
			is(T == ast_conv_ZtoFixedConversion)
		) {
			auto r = ConvertFlags.noop;
			if(typeHasClassical(conv.to)) r |= ConvertFlags.classical;
			if(typeHasQuantum(conv.to)) r |= ConvertFlags.quantum;
			return r;
		}else static if(is(T == ast_conv_ZtoZmodConversion)) {
			return ConvertFlags.classical;
		}else static if(is(T == ast_conv_ZmodToNConversion)) {
			return ConvertFlags.noop;
		}else static if(
			is(T == ast_conv_ZmodCoercion) ||
			is(T == ast_conv_UintToZmodCoercion) ||
			is(T == ast_conv_ZmodToUintCoercion) ||
			is(T == ast_conv_ZmodToZstarCoercion)
		) {
			auto r = ConvertFlags.noop;
			if(typeHasClassical(conv.to)) r |= ConvertFlags.classical;
			if(typeHasQuantum(conv.to)) r |= ConvertFlags.quantum;
			return r;
		}else static if(
			is(T == ast_conv_ZstarToZmodConversion)
		) {
			return ConvertFlags.noop;
		}else static if(is(T == ast_conv.ConditionalConversion)) {
			return conv.cases[].filter!(sub => !!sub).fold!((v, sub) => v | conversionFlags(sub))(ConvertFlags.noop);
		}else static if(is(T == ast_conv.UnionPackConversion) || is(T == ast_conv.UnionUnpackConversion)) {
			return ConvertFlags.classical | ConvertFlags.quantum;
		}else static assert(0, "TODO: `conversionFlags` for `" ~ T.stringof ~ "`");
	}
	return ast_conv.dispatchConversion!get(conv);
}

struct PureOpKey {
	string op;
	CReg[] args;
}

class ExprInfo {
	immutable size_t id;
	Expression expr;

	this(size_t id, Expression expr) {
		this.id = id;
		this.expr = expr;
	}
}

struct CondC {
	CReg reg;
	bool value = true;

	CondC invert(){ return CondC(reg, !value); }

	bool opCast(T:bool)(){ return !!reg; }
}

struct CondQ {
	QReg reg;
	bool value = true;

	CondQ invert(){ return CondQ(reg, !value); }

	bool opCast(T:bool)(){ return !!reg; }
}

struct CondAny {
	union {
		CReg _creg;
		QReg _qreg;
	};
	bool value;
	bool isQuantum;

	this(CReg r, bool value = true) scope @safe nothrow {
		assert(r);
		this._creg = r;
		this.value = value;
		this.isQuantum = false;
	}

	this(QReg r, bool value = true) scope @safe nothrow {
		assert(r);
		this._qreg = r;
		this.value = value;
		this.isQuantum = true;
	}

	this(CondC c) scope @safe nothrow {
		assert(c.reg);
		this(c.reg, c.value);
	}

	this(CondQ c) scope @safe nothrow {
		assert(c.reg);
		this(c.reg, c.value);
	}

	bool opCast(T:bool)(){ return this !is CondAny.init; }

	@property
	bool isClassical() const pure @safe nothrow {
		return !isQuantum;
	}

	@property
	CReg creg() pure @trusted nothrow {
		assert(!isQuantum);
		return _creg;
	}

	@property
	QReg qreg() pure @trusted nothrow {
		assert(isQuantum);
		return _qreg;
	}

	@property
	CondQ qcond() pure @safe nothrow {
		return CondQ(qreg, value);
	}

	@property
	CondC ccond() pure @safe nothrow {
		return CondC(creg, value);
	}

	CondAny invert() @safe nothrow {
		return isQuantum ? CondAny(qreg, !value) : CondAny(creg, !value);
	}

	string toString(){ return text("CondAny(",isClassical?text(ccond):text(qcond),")"); }
}

class RTTI {
	ScopeWriter sc;
	ExprInfo ei;

	CReg _packed;

	CReg _qtypeF;
	CReg _promoteF;
	CReg _measureF;

	this(ScopeWriter sc, ExprInfo ei) {
		this.sc = sc;
		this.ei = ei;
	}

	static RTTI builtin(Writer ctx, CReg qtypeF, CReg promoteF, CReg measureF) {
		auto r = new RTTI(null, null);
		r._qtypeF = qtypeF;
		r._promoteF = promoteF;
		r._measureF = measureF;
		r._packed = ctx.literalBox(ctypeRTTI, [qtypeF, promoteF, measureF]);
		return r;
	}

	@property
	CReg qtypeF() {
		if(_qtypeF) return _qtypeF;
		auto f = _packed ? sc.ccg.boxIndex(ctypeRTTI, 3, _packed, 0) : sc.genQTypeFunc(ei.expr);
		_qtypeF = f;
		return f;
	}

	@property
	CReg promoteF() {
		if(_promoteF) return _promoteF;
		auto f = _packed ? sc.ccg.boxIndex(ctypeRTTI, 3, _packed, 1) : sc.genPromoteFunc(ei.expr);
		_promoteF = f;
		return f;
	}

	@property
	CReg measureF() {
		if(_measureF) return _measureF;
		auto f = _packed ? sc.ccg.boxIndex(ctypeRTTI, 3, _packed, 2) : sc.genMeasureFunc(ei.expr);
		_measureF = f;
		return f;
	}

	@property
	CReg packed() {
		if(_packed) return _packed;
		auto p = sc.ccg.boxPack(ctypeRTTI, [this.qtypeF, this.promoteF, this.measureF]);
		_packed = p;
		return p;
	}
}

struct CondRetValue {
	CReg condC;
	QReg condQ;

	bool hasClassical(){ return !!condC; }
	bool hasQuantum(){ return !!condQ; }

	bool hasAny(){ return hasClassical||hasQuantum; }

	this(CReg condC) {
		this.condC = condC;
	}
	this(QReg condQ) {
		this.condQ = condQ;
	}
	this(CReg condC, QReg condQ) {
		this.condC = condC;
		this.condQ = condQ;
	}

	static CondRetValue makeConst(bool val, ScopeWriter w) {
		return CondRetValue(val ? w.ctx.boolTrue : null);
	}

	CondRetValue toQuantum(ScopeWriter w) {
		if(hasClassical && hasQuantum) {
			return CondRetValue(w.qcg.cmerge(CondC(condC), condQ, w.qcg.withCond(CondAny(condC)).allocQubit(1)));
		}
		if(hasQuantum) {
			return this;
		}
		if(hasClassical) {
			return CondRetValue(w.qcg.allocQubit(condC));
		}
		return CondRetValue(w.qcg.allocQubit(0));
	}

	CondRetValue dup(ScopeWriter w) {
		return CondRetValue(condC, condQ ? (condC ? w.qcg.withCond(CondAny(condC, false)) : w.qcg).dup(condQ) : null);
	}

	CondRet asCondRet() { return CondRet(CondC(condC), CondQ(condQ)); }
}

struct CondRet {
	CondC condC;
	CondQ condQ;
	bool isAnd = false;

	bool opCast(T:bool)(){ return !!condC||!!condQ; }

	this(CondAny cond) {
		if(cond.isQuantum) {
			condQ = cond.qcond;
		} else {
			condC = cond.ccond;
		}
	}
	this(CondC condC) {
		this.condC = condC;
	}
	this(CondQ condQ) {
		this.condQ = condQ;
	}
	this(CondC condC, CondQ condQ, bool isAnd = false) {
		this.condC = condC;
		this.condQ = condQ;
		this.isAnd = isAnd;
	}

	void forget(ScopeWriter sc) {
		assert(!isAnd);
		if(!condQ) return;
		if(condC) {
			sc.qcg.withCond(CondAny(condC.invert())).forget(condQ.reg);
		} else {
			sc.qcg.forget(condQ.reg);
		}
	}

	CondRet invert() {
		return CondRet(condC.invert(), condQ.invert, !isAnd);
	}

	RetValue valMerge(RetValue v0, RetValue v1, ScopeWriter w) {
		assert(!isAnd);
		assert(v0.classicalRet && !v0.quantumRet);
		assert(v1.classicalRet || v1.quantumRet);
		assert(!!v1.classicalRet == !!condC);
		assert(!!v1.quantumRet == !!condQ);

		auto v = v0.classicalRet;
		if(condQ) {
			assert(v1.quantumRet);
			auto wg = w;
			if(condC) {
				wg = w.withCond(w.nscope, CondAny(condC.invert()));
			}
			v = wg.valMerge(CondAny(condQ), v, v1.quantumRet);
		}
		if(condC) {
			assert(v1.classicalRet);
			v = w.valMerge(CondAny(condC), v, v1.classicalRet);
		}
		return RetValue(v);
	}

	ScopeWriter addToScope(ast_scope.NestedScope nscope, ScopeWriter w) {
		assert(isAnd);
		if(condC) w = w.withCond(nscope, CondAny(condC));
		if(condQ) w = w.withCond(nscope, CondAny(condQ));
		return w;
	}

	CondRetValue asCondRetValue(ScopeWriter w) {
		CReg creg = null;
		if(condC) {
			creg = w.ccg.cond(condC, w.ctx.boolFalse, w.ctx.boolTrue); // TODO: this is overkill
		}
		QReg qreg = null;
		if(condQ) {
			auto wg = w.qcg;
			if(condC) {
				wg = wg.withCond(CondAny(condC.invert()));
			}
			auto rF = wg.withCond(CondAny(condQ.invert())).allocQubit(0);
			auto rT = wg.withCond(CondAny(condQ)).allocQubit(1);
			qreg = wg.qmerge(condQ, rF,rT);
			if(creg) {
				qreg = wg.addCond(CondAny(creg, false), qreg);
				qreg = w.qcg.withCond(CondAny(creg, false))
					.removeCond(CondAny(condC.invert()), qreg);
			}
		}
		return CondRetValue(creg, qreg);
	}

	bool isQuantum() { // TODO: remove
		assert(!!condC ^ !!condQ);
		return !!condQ;
	}

	RetValue updateRetCond(RetValue retv, CondRet previous, ScopeWriter w) {
		if(this is previous) {
			return retv;
		}
		auto cret = retv.classicalRet, qret = retv.quantumRet;
		assert(!!cret == !!condC && !!qret == !!condQ);

		if(!previous) {
			if(cret && condC) {
				cret = w.valAddCond(CondAny(condC), cret);
			}
			if(qret && condQ) {
				if(condC) {
					qret = w.valAddCond(CondAny(condC.invert()), qret);
					qret = w.withCond(w.nscope, CondAny(condC.invert())).valAddCond(CondAny(condQ), qret);
				} else {
					qret = w.valAddCond(CondAny(condQ), qret);
				}
			}
			return RetValue(cret, qret);
		}
		assert(!!condC == !!previous.condC);
		assert(!!condQ == !!previous.condQ);

		if(condC && condQ) {
			assert(cret && qret);
			cret = w.withCond(w.nscope, CondAny(previous.condC))
				.valAddCond(CondAny(condC), cret);
			cret = w.withCond(w.nscope, CondAny(condC))
				.valRemoveCond(CondAny(previous.condC), cret);

			qret = w.withCond(w.nscope, CondAny(previous.condC.invert()))
				.withCond(w.nscope, CondAny(previous.condQ))
				.valAddCond(CondAny(condC.invert()), qret);

			qret = w.withCond(w.nscope, CondAny(previous.condC.invert()))
				.withCond(w.nscope, CondAny(previous.condQ))
				.withCond(w.nscope, CondAny(condC.invert()))
				.valAddCond(CondAny(condQ), qret);
			qret = w.withCond(w.nscope, CondAny(previous.condC.invert()))
				.withCond(w.nscope, CondAny(condC.invert()))
				.withCond(w.nscope, CondAny(condQ))
				.valRemoveCond(CondAny(previous.condQ), qret);

			qret = w.withCond(w.nscope, CondAny(condC.invert()))
				.withCond(w.nscope, CondAny(condQ))
				.valRemoveCond(CondAny(previous.condC.invert()), qret);

			return RetValue(cret, qret);
		}

		assert(!!cret ^ !!qret);
		auto ret = cret ? cret : qret;
		auto cond = condC ? CondAny(condC) : CondAny(condQ);
		auto pcond = previous.condC ? CondAny(previous.condC) : CondAny(previous.condQ);
		auto wRet = w;
		if(previous) {
			wRet = wRet.withCond(wRet.nscope, pcond);
		}
		Value retUnreachable, retReachable;
		wRet.valSplit(cond, retUnreachable, retReachable, ret);
		wRet.withCond(wRet.nscope, cond.invert()).valDeallocError(retUnreachable);
		if(previous) {
			auto wRet2 = w.withCond(w.nscope, cond);
			retUnreachable = Value.newReg(retUnreachable.creg, retReachable.hasQuantum ? wRet2.withCond(wRet.nscope, pcond.invert()).qcg.allocError() : null);
			ret = wRet2.valMerge(pcond, retUnreachable, retReachable);
		} else {
			ret = retReachable;
		}
		if(cret) {
			return RetValue(ret);
		} else {
			return RetValue(null, ret);
		}
	}

	RetValue mergeRet(CondAny cond, RetValue r0, RetValue r1, ScopeWriter w) {
		Value cret = null;
		if(condC) {
			assert(r0.classicalRet && r1.classicalRet);
			auto wc = w.withCond(w.nscope, CondAny(condC));
			cret = wc.valMerge(cond, r0.classicalRet, r1.classicalRet);
		}
		Value qret = null;
		if(condQ) {
			assert(r0.quantumRet && r1.quantumRet);
			auto wcq = w;
			if(condC) wcq = wcq.withCond(wcq.nscope, CondAny(condC.invert()));
			wcq = wcq.withCond(wcq.nscope, CondAny(condQ));
			qret = wcq.valMerge(cond, r0.quantumRet, r1.quantumRet);
		}
		return RetValue(cret, qret);
	}

	ScopeWriter genMerge(CondAny cond, ScopeWriter w0, ScopeWriter w1, ScopeWriter w, ast_decl.Declaration[] merged = null) {
		assert(isAnd);
		if(condC) {
			w = w.withCond(w.nscope, CondAny(condC));
		}
		if(condQ) {
			w = w.withCond(w.nscope, CondAny(condQ));
		}
		w.genMerge(cond, w0, w1, merged);
		return w;
	}

	RetValue allocUnreachableRet(RetValue reachable, ScopeWriter w) {
		Value cret = null, qret = null;
		if(reachable.classicalRet) {
			assert(!!condC);
			cret = Value.newReg(
				reachable.classicalRet.creg,
				reachable.classicalRet.hasQuantum ? w.qcg.withCond(CondAny(condC)).allocError() : null
			);
		}
		if(reachable.quantumRet) {
			assert(!!condQ);
			qret = Value.newReg(
				reachable.quantumRet.creg,
				reachable.quantumRet.hasQuantum ?
				(condC ? w.qcg.withCond(CondAny(condC.invert())) : w.qcg)
				.withCond(CondAny(condQ)).allocError() : null
			);
		}
		return RetValue(cret, qret);
	}

	ScopeWriter replaceCondRet(CondRet previous, ScopeWriter w) {
		assert(condC || condQ);
		assert(!isAnd && !previous.isAnd);

		auto ithis = invert();
		assert(ithis.isAnd);

		auto w1 = w;
		if(ithis.condC) {
			w1 = w1.withCond(w.nscope, CondAny(ithis.condC));
		}
		if(ithis.condQ) {
			w1 = w1.withCond(w.nscope, CondAny(ithis.condQ));
		}
		CondRet iprev;
		auto wpc = w, wpcq = w;
		if(previous) {
			iprev = previous.invert();
			assert(iprev.isAnd);
			if(iprev.condC) {
				wpcq = wpc = wpc.withCond(wpc.nscope, CondAny(iprev.condC));
			}
			if(iprev.condQ) {
				wpcq = wpcq.withCond(wpcq.nscope, CondAny(iprev.condQ));
			}
		}
		auto wg0 = wpcq, wg1 = wg0, wgc = wpc;
		if(ithis.condC) {
			wg1 = wg1.withCond(wg1.nscope, CondAny(ithis.condC));
			wgc = wgc.withCond(wgc.nscope, CondAny(ithis.condC));
		}
		if(ithis.condQ) {
			wgc = wgc.withCond(wgc.nscope, CondAny(ithis.condQ));
		}

		foreach (name, ref var; w.vars) {
			if(!var.value) continue;
			assert(!var.borrowed, format("variable %s borrowed at a conditional return", name.str));
			if(var.carried.length) ScopeWriter.splitCarried(var);
			CReg creg = null;
			if(var.value.hasClassical) {
				creg = var.value.creg;
				if(previous && iprev.condC) {
					creg = w1.ccg.removeCond(iprev.condC, creg);
				}
			}
			QReg qreg = null;
			if(var.value.hasQuantum) {
				qreg = var.value.qreg;
				if(ithis.condC) {
					qreg = wg0.qcg.addCond(CondAny(ithis.condC), qreg);
				}
				if(ithis.condQ) {
					qreg = wg1.qcg.addCond(CondAny(ithis.condQ), qreg);
				}
				if(previous) {
					if(iprev.condQ) {
						qreg = wgc.qcg.removeCond(CondAny(iprev.condQ), qreg);
					}
					if(iprev.condC) {
						qreg = w1.qcg.removeCond(CondAny(iprev.condC), qreg);
					}
				}
			}
			w1.defineVar(var.decl, Value.newReg(creg, qreg));
			var.value = null;
		}

		return w1;
	}
}

struct RetValue {
	Value classicalRet;
	Value quantumRet;

	this(Value cret) {
		this.classicalRet = cret;
	}
	this(Value cret, Value qret) {
		this.classicalRet = cret;
		this.quantumRet = qret;
	}

	bool opCast(T:bool)(){
		return classicalRet || quantumRet;
	}

	RetValue toQuantum(CondRet retCond, CondRet retCondQ, ScopeWriter w) {
		if(!this) {
			return this;
		}
		assert(!!classicalRet == (!!retCond.condC || !retCond));
		assert(!!quantumRet == !!retCond.condQ);
		assert(!retCondQ.condC && retCondQ.condQ);
		if(!classicalRet){
			assert(!!quantumRet);
			assert(!retCond.condC && retCond.condQ);
			CReg creg = quantumRet.creg;
			QReg qreg = quantumRet.qreg;
			if(qreg) {
				qreg = w.qcg.withCond(CondAny(retCond.condQ)).addCond(CondAny(retCondQ.condQ), qreg);
				qreg = w.qcg.withCond(CondAny(retCondQ.condQ)).removeCond(CondAny(retCond.condQ), qreg);
			}
			return RetValue(null, Value.newReg(creg, qreg));
		}
		CReg creg = null;
		if(quantumRet) {
			assert(classicalRet.hasClassical == quantumRet.hasClassical);
		}
		if(classicalRet.hasClassical) {
			if(!quantumRet) {
				creg = classicalRet.creg;
			} else {
				creg = w.ccg.cond(retCond.condC, quantumRet.creg, classicalRet.creg);
			}
		}
		QReg qreg = null;
		if(quantumRet) {
			assert(classicalRet.hasQuantum == quantumRet.hasQuantum);
		}
		if(classicalRet.hasQuantum) {
			qreg = classicalRet.qreg; // [retCond.condC]
			if(!quantumRet) {
				if(retCond.condC) {
					assert(retCondQ.condQ);
					qreg = w.qcg.withCond(CondAny(retCond.condC)).addCond(CondAny(retCondQ.condQ), qreg); // [retCond.condC,retCondQ.condQ]
					qreg = w.qcg.withCond(CondAny(retCondQ.condQ)).removeCond(CondAny(retCond.condC), qreg); // [retCondQ.condQ]
				} else {
					assert(!retCond.condQ);
				}
			} else {
				qreg = w.qcg.withCond(CondAny(retCond.condC)).addCond(CondAny(retCondQ.condQ), qreg); // [retCond.condC,retCondQ.condQ]
				auto qqreg = quantumRet.qreg; // [!retCond.condC,retCond.condQ]
				auto wq = w.withCond(w.nscope, CondAny(retCond.condQ));
				qqreg = wq.qcg.withCond(CondAny(retCond.condC.invert()))
					.addCond(CondAny(retCondQ.condQ), qqreg); // [!retCond.condC,retCond.condQ,retCondQ.condQ]
				qqreg = w.qcg.withCond(CondAny(retCond.condC.invert())).withCond(CondAny(retCondQ.condQ))
					.removeCond(CondAny(retCond.condQ), qqreg); // [!retCond.condC,retCondQ.condQ]
				qreg = w.withCond(w.nscope, CondAny(retCondQ.condQ))
					.qcg.cmerge(retCond.condC, qqreg, qreg); // [retCondQ.condQ]
			}
		}
		return RetValue(null, Value.newReg(creg, qreg));
	}

	static RetValue valMerge(CondAny cond, RetValue r0, RetValue r1, ScopeWriter w) {
		assert(!!r0.classicalRet == !!r1.classicalRet);
		assert(!!r0.quantumRet == !!r1.quantumRet);
		assert(!!r0.classicalRet ^ !!r0.quantumRet);
		Value cret = null;
		if(r0.classicalRet) {
			cret = w.valMerge(cond, r0.classicalRet, r1.classicalRet);
		}
		Value qret = null;
		if(r1.quantumRet) {
			qret = w.valMerge(cond, r0.quantumRet, r1.quantumRet);
		}
		return RetValue(cret, qret);
	}
}


struct Result {
	RetValue retValue;
	bool isReturn() scope @safe nothrow {
		return retValue && !retCond;
	}
	CondRet retCond;
	bool isConditionalReturn() scope @safe nothrow {
		return retValue && retCond;
	}
	CReg abortWitness;
	bool isAbort() scope @safe nothrow {
		return !!abortWitness;
	}

	@property
	bool isPass() scope @safe nothrow {
		return !retValue && !isAbort;
	}

	@property
	bool mayPass() scope @safe nothrow {
		return !(isReturn || isAbort);
	}

	private this() scope @safe nothrow @disable;

	private this(RetValue retValue, CondRet retCond, CReg abortWitness) scope @safe nothrow {
		assert((!retValue && !retCond) || !abortWitness);
		this.retValue = retValue;
		this.retCond = retCond;
		this.abortWitness = abortWitness;
	}

	static Result passes() scope @safe nothrow {
		return Result(RetValue.init, CondRet.init, null);
	}

	static Result returns(RetValue value) scope @safe nothrow {
		return Result(value, CondRet.init, null);
	}

	static Result conditionallyReturns(RetValue value, CondRet cond) scope @safe nothrow {
		return Result(value, cond, null);
	}

	static Result aborts(CReg witness) scope @safe nothrow {
		assert(witness);
		return Result(RetValue.init, CondRet.init, witness);
	}

	RetValue asValue(ScopeWriter sc, Expression abortType) {
		if(isAbort) return RetValue(sc.valError(abortWitness, abortType));
		assert(isReturn);
		return retValue;
	}

	static Result merge(
		CondAny cond,
		Result r0, Result r1,
		Expression abortType,
		ScopeWriter w0, ScopeWriter w1,
		ScopeWriter w,
	) {
		assert(r0.isConditionalReturn || r1.isConditionalReturn);
		RetValue rv0, rv1;
		CondRetValue v0, v1;
		if(r0.isConditionalReturn) {
			rv0 = r0.retValue;
			v0 = r0.retCond.asCondRetValue(w0);
		}else if(r0.isAbort || r0.isReturn) {
			rv0 = r0.asValue(w0, abortType);
			v0 = CondRetValue.makeConst(1, w0);
		}else{
			assert(r0.isPass);
			v0 = CondRetValue.makeConst(0, w0);
		}

		if(r1.isConditionalReturn) {
			rv1 = r1.retValue;
			v1 = r1.retCond.asCondRetValue(w1);
		}else if(r1.isAbort || r1.isReturn) {
			rv1 = r1.asValue(w1, abortType);
			v1 = CondRetValue.makeConst(1, w1);
		}else{
			assert(r1.isPass);
			v1 = CondRetValue.makeConst(0, w1);
		}

		assert(v0.hasAny || v1.hasAny);

		CReg c0 = v0.condC, c1 = v1.condC;
		QReg q0 = v0.condQ, q1 = v1.condQ;
		RetValue rv;
		CondRet retCond;
		if(cond.isQuantum) {
			if(c0 && c1) {
				assert(rv0 && rv1);

				CReg condC = w.ccg.cond(c0, w.ctx.boolFalse, c1);
				auto oc0 = r0.isConditionalReturn ? r0.retCond.condC : CondC(c0); // (`c0` holds if `r0` returns)
				auto oc1 = r1.isConditionalReturn ? r1.retCond.condC : CondC(c1);

				assert(rv0.classicalRet && rv1.classicalRet);
				assert(!rv0.classicalRet.hasClassical && !rv1.classicalRet.hasClassical);
				assert(rv0.classicalRet.hasQuantum == rv1.classicalRet.hasQuantum);
				bool hasQ = rv0.classicalRet.hasQuantum; // (e.g., not for `𝟙`)
				QReg classicalRetQ = null, classicalRetQ0nc = null, classicalRetQ1nc = null;
				if(hasQ) {
					QReg classicalRetQ0 = rv0.classicalRet.qreg; // [!cond, r0.condC]
					QReg classicalRetQ1 = rv1.classicalRet.qreg; // [cond, r1.condC]

					auto s0 = w0.qcg.withCond(CondAny(oc0)).csplit(CondC(condC), classicalRetQ0);
					classicalRetQ0nc = s0[0]; // [!cond, r0.condC, !condC]
					classicalRetQ0 = s0[1];
					classicalRetQ0 = w0.qcg.withCond(CondAny(condC)).removeCond(CondAny(oc0), classicalRetQ0);

					auto s1 = w1.qcg.withCond(CondAny(oc1)).csplit(CondC(condC), classicalRetQ1);
					classicalRetQ1nc = s1[0]; // [cond, r1.condC, !condC]
					classicalRetQ1 = s1[1];
					classicalRetQ1 = w1.qcg.withCond(CondAny(condC)).removeCond(CondAny(oc1), classicalRetQ1);

					classicalRetQ = w.qcg.withCond(CondAny(condC)).merge(cond, classicalRetQ0, classicalRetQ1);
				}
				rv.classicalRet = Value.newReg(null, classicalRetQ);

				QReg condQ = null;
				auto wc0 = w0.withCond(w0.nscope, CondAny(condC, false));
				if(q0) {
					q0 = w0.qcg.withCond(CondAny(c0, false)).addCond(CondAny(condC, false), q0);
				} else {
					q0 = wc0.qcg.withCond(CondAny(c0, false)).allocQubit(0);
				}
				auto o0 = wc0.qcg.withCond(CondAny(c0)).allocQubit(1);
				q0 = wc0.qcg.cmerge(CondC(c0), q0, o0);

				auto wc1 = w1.withCond(w1.nscope, CondAny(condC, false));
				if(q1) {
					q1 = w1.qcg.withCond(CondAny(c1, false)).addCond(CondAny(condC, false), q1);
				} else {
					q1 = wc1.qcg.withCond(CondAny(c1, false)).allocQubit(0);
				}
				auto o1 = wc1.qcg.withCond(CondAny(c1)).allocQubit(1);
				q1 = wc1.qcg.cmerge(CondC(c1), q1, o1);

				auto wc = w.withCond(w.nscope, CondAny(condC, false));
				condQ = wc.qcg.qmerge(cond.qcond, q0, q1);

				QReg quantumRetQ = null;
				if(hasQ) {
					classicalRetQ0nc = w0.qcg.withCond(CondAny(oc0)).withCond(CondAny(condC, false))
						.addCond(CondAny(condQ), classicalRetQ0nc); // [!cond, r0.condC, !condC, condQ]
					classicalRetQ1nc = w1.qcg.withCond(CondAny(oc1)).withCond(CondAny(condC, false))
						.addCond(CondAny(condQ), classicalRetQ1nc); // [cond, r1.condC, !condC, condQ]

					QReg retQ0 = null;
					if(rv0.quantumRet) {
						assert(!rv0.quantumRet.hasClassical && rv0.quantumRet.hasQuantum);
						auto quantumRetQ0 = rv0.quantumRet.qreg; // [!cond, !r0.condC, r0.condQ]
						quantumRetQ0 = w0.qcg.withCond(CondAny(oc0.invert())).withCond(CondAny(r0.retCond.condQ))
							.addCond(CondAny(condC, false), quantumRetQ0);
						quantumRetQ0 = w0.qcg.withCond(CondAny(oc0.invert())).withCond(CondAny(r0.retCond.condQ)).withCond(CondAny(condC, false))
							.addCond(CondAny(condQ), quantumRetQ0);
						quantumRetQ0 = w0.qcg.withCond(CondAny(oc0.invert())).withCond(CondAny(condC, false)).withCond(CondAny(condQ))
							.removeCond(CondAny(r0.retCond.condQ), quantumRetQ0);
						retQ0 = w0.qcg.withCond(CondAny(condC, false)).withCond(CondAny(condQ))
							.cmerge(oc0, quantumRetQ0, classicalRetQ0nc);
					} else {
						retQ0 = w0.qcg.withCond(CondAny(condC, false)).withCond(CondAny(condQ))
							.removeCond(CondAny(oc0), classicalRetQ0nc);
					}
					QReg retQ1 = null;
					if(rv1.quantumRet) {
						assert(!rv1.quantumRet.hasClassical && rv1.quantumRet.hasQuantum);
						auto quantumRetQ1 = rv1.quantumRet.qreg; // [cond, !r1.condC, r1.condQ]
						quantumRetQ1 = w1.qcg.withCond(CondAny(oc1.invert())).withCond(CondAny(r1.retCond.condQ))
							.addCond(CondAny(condC, false), quantumRetQ1);
						quantumRetQ1 = w1.qcg.withCond(CondAny(oc1.invert())).withCond(CondAny(r1.retCond.condQ)).withCond(CondAny(condC, false))
							.addCond(CondAny(condQ), quantumRetQ1);
						quantumRetQ1 = w1.qcg.withCond(CondAny(oc1.invert())).withCond(CondAny(condC, false)).withCond(CondAny(condQ))
							.removeCond(CondAny(r1.retCond.condQ), quantumRetQ1);
						retQ1 = w1.qcg.withCond(CondAny(condC, false)).withCond(CondAny(condQ))
							.cmerge(oc1, quantumRetQ1, classicalRetQ1nc);
					} else {
						retQ1 = w1.qcg.withCond(CondAny(condC, false)).withCond(CondAny(condQ))
							.removeCond(CondAny(oc1), classicalRetQ1nc);
					}
					quantumRetQ = wc.qcg.withCond(CondAny(condQ)).qmerge(cond.qcond, retQ0, retQ1);
				}
				rv.quantumRet = Value.newReg(null, quantumRetQ);
				retCond = CondRetValue(condC, condQ).asCondRet();
			} else {
				auto v0q = v0.dup(w0).toQuantum(w0);
				auto v1q = v1.dup(w1).toQuantum(w1);
				assert(!v0q.hasClassical && !v1q.hasClassical);
				assert(v0q.hasQuantum && v1q.hasQuantum);

				if(rv0) {
					rv0 = rv0.toQuantum(r0.retCond, v0q.asCondRet(), w0);
					assert(!rv0.classicalRet && rv0.quantumRet);
				}
				if(rv1) {
					rv1 = rv1.toQuantum(r1.retCond, v1q.asCondRet(), w1);
					assert(!rv1.classicalRet && rv1.quantumRet);
				}

				v0.asCondRet().forget(w0);
				v1.asCondRet().forget(w1);

				retCond = CondRetValue(null, w.qcg.qmerge(cond.qcond, v0q.dup(w0).condQ, v1q.dup(w1).condQ)).asCondRet();
				if(rv0) {
					rv0 = retCond.updateRetCond(rv0, r0.isConditionalReturn ? v0q.asCondRet() : CondRet.init, w0);
				}
				if(rv1) {
					rv1 = retCond.updateRetCond(rv1, r1.isConditionalReturn ? v1q.asCondRet() : CondRet.init, w1);
				}

				v0q.asCondRet().forget(w0);
				v1q.asCondRet().forget(w1);
			}
		} else {
			CReg condC = null;
			if(c0 && c1){
				condC = w.ccg.cond(cond.ccond, c0, c1);
			} else if(c0) {
				condC = w.ccg.cond(cond.ccond, c0, w.ctx.boolFalse);
			} else if(c1) {
				condC = w.ccg.cond(cond.ccond, w.ctx.boolFalse, c1);
			}
			if(q0 && condC !is c0) {
				if(condC) {
					q0 = (r0.isConditionalReturn && c0 ? w0.qcg.withCond(CondAny(c0, false)) : w0.qcg)
						.addCond(CondAny(condC, false), q0);
				}
				if(r0.isConditionalReturn && c0) {
					q0 = (condC ? w0.qcg.withCond(CondAny(condC, false)) : w0.qcg)
						.removeCond(CondAny(c0, false), q0);
				}
			}
			if(q1 && condC !is c1) {
				if(condC) {
					q1 = (r1.isConditionalReturn && c1 ? w1.qcg.withCond(CondAny(c1, false)) : w1.qcg)
						.addCond(CondAny(condC, false), q1);
				}
				if(r1.isConditionalReturn && c1) {
					q1 = (condC ? w1.qcg.withCond(CondAny(condC, false)) : w1.qcg)
						.removeCond(CondAny(c1, false), q1);
				}
			}
			auto wq = condC ? w.withCond(w.nscope, CondAny(condC, false)) : w;
			QReg condQ = null;
			if(q0 && q1) {
				condQ = wq.qcg.cmerge(cond.ccond, q0, q1);
			} else if(q0) {
				condQ = wq.qcg.cmerge(cond.ccond, q0, (condC ? w1.qcg.withCond(CondAny(condC, false)) : w1.qcg).allocQubit(0));
			} else if(q1) {
				condQ = wq.qcg.cmerge(cond.ccond, (condC ? w0.qcg.withCond(CondAny(condC, false)) : w0.qcg).allocQubit(0), q1);
			}
			retCond = CondRetValue(condC, condQ).asCondRet();

			Value cret = null;
			if(condC) {
				Value buildCside(int side) {
					auto wi = side == 0 ? w0 : w1;
					auto ri = side == 0 ? r0 : r1;
					auto rvi = side == 0 ? rv0 : rv1;
					auto rvOt = side == 0 ? rv1 : rv0;

					if(rvi && rvi.classicalRet) {
						auto cretV = rvi.classicalRet;
						auto oldC = ri.isConditionalReturn ? ri.retCond.condC : CondC.init;
						if(oldC) {
							cretV = wi.withCond(wi.nscope, CondAny(oldC))
								.valAddCond(CondAny(condC), cretV);
							cretV = wi.withCond(wi.nscope, CondAny(condC))
								.valRemoveCond(CondAny(oldC), cretV);
						} else {
							cretV = wi.valAddCond(CondAny(condC), cretV);
						}
						return cretV;
					} else {
						return Value.newReg(
							null,
							rvOt.classicalRet.hasQuantum
							? wi.qcg.withCond(CondAny(condC)).allocError() : null
						);
					}
				}
				Value cret0 = buildCside(0);
				Value cret1 = buildCside(1);
				cret = w.withCond(w.nscope, CondAny(condC)).valMerge(cond, cret0, cret1);
			}
			Value qret = null;
			if(condQ) {
				Value buildQside(int side) {
					auto wi = side == 0 ? w0 : w1;
					auto ri = side == 0 ? r0 : r1;
					auto rvi = side == 0 ? rv0 : rv1;
					auto rvOt = side == 0 ? rv1 : rv0;

					if(rvi && rvi.quantumRet) {
						assert(ri.isConditionalReturn);
						auto oldC = ri.retCond.condC;   // may be null
						auto oldQ = ri.retCond.condQ;
						assert(!!oldQ);
						auto v = rvi.quantumRet;

						// step 1 (only if condC): addCond(!condC) at scope [!oldC?, oldQ].
						if(condC) {
							auto sc = wi;
							if(oldC) sc = sc.withCond(sc.nscope, CondAny(oldC.invert()));
							sc = sc.withCond(sc.nscope, CondAny(oldQ));
							v = sc.valAddCond(CondAny(condC, false), v);
						}

						// step 2: addCond(condQ) at scope [!oldC?, oldQ, !condC?].
						{
							auto sc = wi;
							if(oldC) sc = sc.withCond(sc.nscope, CondAny(oldC.invert()));
							sc = sc.withCond(sc.nscope, CondAny(oldQ));
							if(condC) sc = sc.withCond(sc.nscope, CondAny(condC, false));
							v = sc.valAddCond(CondAny(condQ), v);
						}

						// step 3: removeCond(oldQ) at scope [oldC?, !condC?, condQ].
						{
							auto sc = wi;
							if(oldC) sc = sc.withCond(sc.nscope, CondAny(oldC.invert()));
							if(condC) sc = sc.withCond(sc.nscope, CondAny(condC, false));
							sc = sc.withCond(sc.nscope, CondAny(condQ));
							v = sc.valRemoveCond(CondAny(oldQ), v);
						}

						// step 4 (only if oldC): removeCond(!oldC) at scope [!condC?, condQ].
						if(oldC) {
							auto sc = wi;
							if(condC) sc = sc.withCond(sc.nscope, CondAny(condC, false));
							sc = sc.withCond(sc.nscope, CondAny(condQ));
							v = sc.valRemoveCond(CondAny(oldC.invert()), v);
						}

						return v;
					} else {
						auto sc = wi.qcg;
						if(condC) sc = sc.withCond(CondAny(condC, false));
						sc = sc.withCond(CondAny(condQ));
						return Value.newReg(
							rvOt.quantumRet.creg,
							rvOt.quantumRet.hasQuantum ? sc.allocError() : null
						);
					}
				}
				Value qret0 = buildQside(0);
				Value qret1 = buildQside(1);
				auto wMerge = w;
				if(condC) wMerge = wMerge.withCond(w.nscope, CondAny(condC, false));
				wMerge = wMerge.withCond(w.nscope, CondAny(condQ));
				qret = wMerge.valMerge(cond, qret0, qret1);
			}
			rv = RetValue(cret, qret);
		}

		if(!rv) {
			if(rv0 && rv1) {
				rv = retCond.mergeRet(cond, rv0, rv1, w);
			}else if(rv0) {
				auto rv1Unreachable = retCond.allocUnreachableRet(rv0, w1);
				rv = retCond.mergeRet(cond, rv0, rv1Unreachable, w);
			}else if(rv1) {
				auto rv0Unreachable = retCond.allocUnreachableRet(rv1, w0);
				rv = retCond.mergeRet(cond, rv0Unreachable, rv1, w);
			}else assert(0);
		}

		return Result.conditionallyReturns(rv, retCond);
	}

	void forgetCond(ScopeWriter sc) {
		assert(isConditionalReturn);
		retCond.forget(sc);
	}
}

abstract class IteResult {
	CondAny cond;

	void forgetCond(ScopeWriter sc) {
		if(!cond.isQuantum) return;
		sc.qcg.forget(cond.qreg);
	}
}

final class IteReturn: IteResult {
	RetValue value;

	this(CondAny cond, RetValue value) scope @safe nothrow {
		this.cond = cond;
		this.value = value;
	}
}

final class ItePass: IteResult {
	IdMapSX!(Expression, Value)* condMemo; // TODO: generalize?
	IdMapSX!(Expression, bool) condShared;
	KeptVar[] keptVars; // (of the variables `IteExp.condKept`)
	Expression[2][] keptPairs; // (the reads of the condition that the code after the branches uncomputes from the new versions of their variables, with those reads, see `ScopeWriter.forgetCond`)
	IdMapSX!(Expression, Value)* keptReads; // (their values)
	size_t[] interleave; // (as for `ItePartialReturn`, with the code after the conditional as part of both branches)

	this(CondAny cond) scope @safe nothrow {
		this.cond = cond;
	}
}

final class IteAbort: IteResult {
	CReg witness;

	this(CondAny cond, CReg witness) scope @safe nothrow {
		this.cond = cond;
		this.witness = witness;
	}

	override void forgetCond(ScopeWriter sc) {
		if(!cond.isQuantum) return;
		sc.qcg.deallocError(cond.qreg);
	}
}

final class ItePartialReturn: IteResult {
	RetValue value;
	CondRet retCond_;
	ScopeWriter scCont;
	size_t[] interleave; // (the bounds of the splits and the branches, if the code generator interleaves the code after the conditional with them, as part of the branch `continued`, see `interleaveBranches`)
	int continued;

	this(CondAny cond, RetValue value, ScopeWriter scCont) scope @safe nothrow {
		this.cond = cond;
		this.value = value;
		this.scCont = scCont;
	}

	this(CondRet retCond, RetValue value, ScopeWriter scCont) scope @safe nothrow {
		this.retCond_ = retCond;
		this.value = value;
		this.scCont = scCont;
	}

	CondRet retCond() {
		assert(!cond || !retCond_);
		if(retCond_) {
			return retCond_;
		}
		return CondRet(cond);
	}

	override void forgetCond(ScopeWriter sc) {
		if(retCond_) {
			assert(!cond);
			retCond_.forget(sc);
		}else super.forgetCond(sc);
	}
}

final class ItePartialAbort: IteResult {
	CReg witness;
	ScopeWriter scCont;

	this(CondAny cond, CReg witness, ScopeWriter scCont) scope @safe nothrow {
		this.cond = cond;
		this.witness = witness;
		this.scCont = scCont;
	}

	override void forgetCond(ScopeWriter sc) {
		if(!cond.isQuantum) return;
		auto op = cond.value ? opDeallocQubit0 : opDeallocQubit1;
		sc.qcg.writeQOp(op, [], [], [], [cond.qreg]);
	}
}

class CCGen {
	this(CCGen parent, CodeWriter code, CondC[] condC) {
		this.parent = parent;
		this.code = code;
		this.condC = condC;
		this.constant = parent && parent.constant;
	}

	bool constant; // (in the function of a top-level table of constants, see `ScopeWriter.globalValue`: the operations on literals that make up its items give literals, so that the table is one literal, not a statement or more for each item)

	@property
	Writer ctx() {
		return code.ctx;
	}

	CCGen forSubfunc(CodeWriter subcode) {
		return new CCGen(this, subcode, []);
	}

	CCGen withCond(CReg reg, bool want) {
		if(holds(CondC(reg, want))) return this;
		// condNeverHolds handled in `CodeWriter.writeOp`.
		return new CCGen(this, code, condC ~ [CondC(reg, want)]);
	}

	bool holds(CondC c) { // (also where the guard fixes it, e.g., for `if c { … }` after `if c { assert(false); }`: the statements of the other paths are not written, see `CodeWriter.writeOp`)
		if(ctx.condNeverHolds(c)) return false; // (a constant keeps its value also on a path whose guard assumes otherwise, which does not run, e.g., `true` for the literal `1` of `t[0..1]` in the `else` branch of `if true&&true`)
		return ctx.condAlwaysHolds(c) || condC.canFind!(d => d.reg is c.reg && d.value == c.value);
	}

	bool neverHolds(CondC c) {
		return holds(c.invert());
	}

	void writeCOp(string op, CReg[] cRet, CReg[] cArgs, bool isPure = false) {
		return code.writeOp(condC, null, op, cRet, [], cArgs, [], [], isPure);
	}

	CReg emitPureOp(string op, CReg[] args, scope void delegate(CCGen, CReg) onNew = null) {
		auto key = PureOpKey(op, args);
		for(auto cg = this; cg; cg = cg.parent) {
			if(auto p = cg.cachedPureOps.getPtr(key)) return *p;
		}
		auto r = new CReg();
		writeCOp(op, [r], args, true);
		cachedPureOps[key] = r;
		if(onNew) onNew(this, r);
		return r;
	}

	CReg boxCat(string tag, CReg n1, CReg r1, CReg n2, CReg r2) {
		if(n1 is ctx.intZero) return r2;
		if(n2 is ctx.intZero) return r1;
		if(!r1 && !r2) return null;
		return emitPureOp(format("box_cat[%s]", tag), [n1, r1, n2, r2]);
	}

	CReg boxPack(string tag, CReg[] items) {
		if(items.all!(r => !r)) return null;
		if(constant && items.all!(r => r && ctx.isLiteral(r))) {
			auto r = ctx.literalBox(tag, items);
			cachedBoxItems[r] = items;
			return r;
		}
		return emitPureOp(format("box[%s]", tag), items, (cg, r) {
			cg.cachedBoxItems[r] = items;
		});
	}

	CReg boxRepeat(string tag, CReg n, CReg val) {
		if(n is ctx.intZero) return boxPack(tag, []);
		if(!val) return null;
		if(auto p = ctx.asUnroll(n)) {
			return boxPack(tag, val.repeat(p.get()).array);
		}
		return emitPureOp(format("box_repeat[%s]", tag), [n, val], (cg, r) {
			cg.cachedBoxItems[r] = [val];
		});
	}

	CReg boxIndex(string boxTag, CReg len, CReg box, CReg ix) {
		if(!box) return null;
		for(auto cg = this; cg; cg = cg.parent) {
			if(auto p = cg.cachedBoxItems.getPtr(box)) {
				auto v = *p;
				if(v.length == 0) return null;
				if(v.length == 1) return v[0];
				if(auto ixBig = ctx.intValue.getPtr(ix)) {
					if(*ixBig >= v.length) break;
					auto ixInt = ixBig.to!size_t();
					return v[ixInt];
				} else {
					break;
				}
			}
		}
		return emitPureOp(format("box_index[%s]", boxTag), [len, box, ix]);
	}

	CReg boxReplace(string boxTag, CReg len, CReg box, CReg ix, CReg val) {
		if(!box && !val) return null;
		return emitPureOp(format("box_replace[%s]", boxTag), [len, box, ix, val]);
	}

	CReg boxIndex(string boxTag, CReg len, CReg box, size_t ix) {
		return boxIndex(boxTag, len, box, ctx.literalInt(ix));
	}

	CReg boxIndex(string boxTag, size_t len, CReg box, size_t ix) {
		return boxIndex(boxTag, ctx.literalInt(len), box, ctx.literalInt(ix));
	}

	CReg[] boxUnpack(string boxTag, size_t n, CReg box) {
		auto r = new CReg[n];
		auto len = ctx.literalInt(n);
		foreach(i; iota(n)) {
			r[i] = boxIndex(boxTag, len, box, i);
		}
		return r;
	}

	CReg boxSlice(string boxTag, CReg len, CReg box, CReg ixL, CReg ixR) {
		if(!box || ixL == ixR) return null;
		return emitPureOp(format("box_slice[%s]", boxTag), [len, box, ixL, ixR]);
	}

	CReg funcPack(string name, CReg[] args) {
		if(args.all!(arg => ctx.isLiteral(arg))) {
			return ctx.literalFunc(name, args);
		}
		return emitPureOp(format("func[%s]", name), args);
	}

	CReg funcApply(string func, CReg[] args) {
		return emitPureOp(format("classical_call[%s]", func), args);
	}

	CReg funcApply(CReg func, CReg[] args) {
		return emitPureOp("classical_call", [func] ~ args);
	}

	CReg qtVector(CReg elt, CReg n) {
		assert(n);
		assert(elt);
		if(n is ctx.intZero || elt is ctx.qtUnit) {
			return ctx.qtUnit;
		}
		return emitPureOp("qt_vector", [n, elt]);
	}

	CReg qtTuple(CReg[] items) {
		size_t n = items.length;
		if(n == 0) {
			return ctx.qtUnit;
		}
		if(items.all!(t => t is items[0])) {
			return qtVector(items[0], ctx.literalInt(n));
		}
		return emitPureOp("qt_tuple", items);
	}

	CReg qtArray(CReg n, CReg elts) {
		assert(n);
		if(n is ctx.intZero) {
			return ctx.qtUnit;
		}
		return emitPureOp("qt_array", [n, elts]);
	}

	CReg qtSlice(CReg n, CReg elts, CReg i1, CReg i2) {
		assert(n);
		if(n is ctx.intZero || i1 is i2) {
			return ctx.qtUnit;
		}
		return qtArray(intSub(i2, i1), boxSlice(ctypeQtArray, n, elts, i1, i2));
	}

	CReg cond(CReg cond, CReg c0, CReg c1) {
		if(c0 is c1) return c0;
		if(holds(CondC(cond, false))) return c0;
		if(holds(CondC(cond, true))) return c1;
		return emitPureOp(opCond, [cond, c0, c1]);
	}

	CReg cond(CondC condC, CReg c0, CReg c1) {
		if(!condC.value) {
			swap(c0, c1);
		}
		return cond(condC.reg, c0, c1);
	}

	CReg removeCond(CondC condC, CReg r) {
		if(!r || !code.definedUnder(r, condC)) return r;
		auto x = cond(condC, null, r);
		if(!x) { // (the condition never holds, e.g., in the code after `if true { return 0; } else { … }`)
			x = new CReg();
			x.unreachable = true;
		}
		return x;
	}

	CReg boolNot(CReg a) {
		if(a is ctx.boolTrue) return ctx.boolFalse;
		if(a is ctx.boolFalse) return ctx.boolTrue;
		return emitPureOp("bool_xor", [a, ctx.boolTrue]);
	}

	CReg boolEq(CReg a, CReg b) {
		if(a is ctx.boolTrue) return b;
		if(a is ctx.boolFalse) return boolNot(b);
		if(b is ctx.boolTrue) return a;
		if(b is ctx.boolFalse) return boolNot(a);
		return emitPureOp("bool_xor", [a, b, ctx.boolTrue]);
	}

	CReg boolNe(CReg a, CReg b) {
		if(a is ctx.boolTrue) return boolNot(b);
		if(a is ctx.boolFalse) return b;
		if(b is ctx.boolTrue) return boolNot(a);
		if(b is ctx.boolFalse) return a;
		return emitPureOp("bool_xor", [a, b]);
	}

	CReg intFromBool(CReg r) {
		return cond(r, ctx.intZero, ctx.intOne);
	}

	CReg intNeg(CReg r1) {
		if(auto p1 = ctx.intValue.getPtr(r1)) {
			return ctx.literalInt(-*p1);
		}
		return emitPureOp("int_linear[0,-1]", [r1]);
	}

	CReg intAdd(CReg r1, CReg r2) {
		if(r1 is ctx.intZero) return r2;
		if(r2 is ctx.intZero) return r1;
		if(auto p1 = ctx.intValue.getPtr(r1)) {
			if(auto p2 = ctx.intValue.getPtr(r2)) {
				return ctx.literalInt(*p1 + *p2);
			}
			return emitPureOp(format("int_linear[%s,1]", (*p1).toDecimalString()), [r2]);
		} else if(auto p2 = ctx.intValue.getPtr(r2)) {
			return emitPureOp(format("int_linear[%s,1]", (*p2).toDecimalString()), [r1]);
		}
		return emitPureOp("int_linear[0,1,1]", [r1, r2]);
	}

	CReg intSub(CReg r1, CReg r2) {
		if(r1 is ctx.intZero) return intNeg(r2);
		if(r2 is ctx.intZero) return r1;
		if(r1 is r2) return ctx.intZero;
		if(auto p1 = ctx.intValue.getPtr(r1)) {
			if(auto p2 = ctx.intValue.getPtr(r2)) {
				return ctx.literalInt(*p1 - *p2);
			}
			return emitPureOp(format("int_linear[%s,-1]", (*p1).toDecimalString()), [r2]);
		} else if(auto p2 = ctx.intValue.getPtr(r2)) {
			return emitPureOp(format("int_linear[%s,1]", (-*p2).toDecimalString()), [r1]);
		}
		return emitPureOp("int_linear[0,1,-1]", [r1, r2]);
	}

	CReg intMod(CReg r1, CReg r2) {
		if(r1 is r2) return ctx.intZero;
		if(constant) if(auto p1 = ctx.intValue.getPtr(r1)) if(auto p2 = ctx.intValue.getPtr(r2)) if(*p2 > 0) {
			auto m = *p1 % *p2; // (with the sign of `*p1`)
			return ctx.literalInt(m < 0 ? m + *p2 : m);
		}
		return emitPureOp("int_mod", [r1, r2]);
	}

	CReg intPow(CReg r1, CReg r2) {
		return emitPureOp("int_pow", [r1, r2]);
	}

	CReg intPow2(CReg r2) {
		if(constant) if(auto p = ctx.asIndex(r2, MAX_CONSTANT_BITS + 1)) return ctx.literalInt(BigInt(1) << p.get());
		return emitPureOp("int_pow", [ctx.intTwo, r2]);
	}

	CReg intBitAnd(CReg r1, CReg r2) {
		return emitPureOp("int_bit_and[-1]", [r1, r2]);
	}

	CReg intBitXor(CReg r1, CReg r2) {
		if(r1 is r2) return ctx.intZero;
		if(constant) if(auto p1 = ctx.intValue.getPtr(r1)) if(auto p2 = ctx.intValue.getPtr(r2)) if(*p1 >= 0 && *p2 >= 0) return ctx.literalInt(*p1 ^ *p2);
		return emitPureOp("int_bit_xor[0]", [r1, r2]);
	}

	CReg intCmpEq(CReg r1, CReg r2) {
		if (r1 == r2) return ctx.boolTrue;
		if (ctx.isLiteral(r1) && ctx.isLiteral(r2)) return ctx.boolFalse;
		return emitPureOp("int_cmp_eq", [r1, r2]);
	}

	CReg intCmpNe(CReg r1, CReg r2) {
		return boolNot(intCmpEq(r1, r2));
	}

	CReg intCmpNe0(CReg r1) {
		return intCmpNe(r1, ctx.intZero);
	}

	CReg intCmpLt(CReg r1, CReg r2) {
		if (r1 == r2) return ctx.boolFalse;
		return emitPureOp("int_cmp_lt", [r1, r2]);
	}

	CReg intCmpLe(CReg r1, CReg r2) {
		return boolNot(intCmpLt(r2, r1));
	}

	CReg intMakeSigned(CReg bits, CReg val) {
		CReg half; // (`0` for `int[0]`, for which `2^(bits-1)` has a negative exponent)
		if(auto n = ctx.intValue.getPtr(bits)) half = *n > 0 ? intPow2(ctx.literalInt(*n - 1)) : ctx.intZero;
		else half = emitPureOp("int_div", [intPow2(bits), ctx.intTwo]);
		return intSub(intBitXor(half, val), half);
	}

	CReg intGcd(CReg r1, CReg r2){
		if(r1 == r2) return r1;
		return emitPureOp("int_gcd", [r1, r2]);
	}

	CReg floatFromBool(CReg r) {
		if(r is ctx.boolFalse) return ctx.floatZero;
		if(r is ctx.boolTrue) return ctx.floatOne;
		return emitPureOp("cond", [r, ctx.floatZero, ctx.floatOne]);
	}

	CReg floatFromInt(CReg r1) {
		return emitPureOp("float_from_int", [r1]);
	}

	CReg floatCmpEq(CReg r1, CReg r2) {
		if(r1 is r2) return ctx.boolTrue;
		return emitPureOp("float_cmp_eq", [r1, r2]);
	}

	CReg floatCmpEq0(CReg r1) {
		return floatCmpEq(r1, ctx.floatZero);
	}

	CReg floatCmpNe(CReg r1, CReg r2) {
		return boolNot(floatCmpEq(r1, r2));
	}

	CReg floatCmpNe0(CReg r1) {
		return floatCmpNe(r1, ctx.floatZero);
	}

	CReg floatCmpLt(CReg r1, CReg r2) {
		if(r1 is r2) return ctx.boolFalse;
		return emitPureOp("float_cmp_lt", [r1, r2]);
	}

	CReg floatLog2(CReg r1) {
		return emitPureOp("float_log2", [r1]);
	}

	CReg floatFloorInt(CReg r1) {
		return emitPureOp("float_floor_int", [r1]);
	}

	CReg floatCeilInt(CReg r1) {
		return emitPureOp("float_ceil_int", [r1]);
	}

	CReg intWrap(bool isSigned, CReg bits, CReg val) {
		val = intMod(val, intPow2(bits));
		if(isSigned) val = intMakeSigned(bits, val);
		return val;
	}

	CReg zmodWrap(CReg N, CReg val) {
		return intMod(val, N);
	}

	static size_t residueBits(BigInt N) { // (the least `n` with `2^n≥N`, exactly)
		import core.bitop: bsr;
		if(N <= 1) return 0;
		auto last = N - 1, k = last.uintLength - 1;
		return 32 * k + bsr(last.getDigit!uint(k)) + 1;
	}

	CReg zmodNToBits(CReg N, bool isStar = false) { // (`isStar`: of the type `ℤstar[N]`, for which `N` cannot be `0`)
		if(auto p = ctx.intValue.getPtr(N)) if(*p != 0 || !isStar) return ctx.literalInt(residueBits(*p));
		return emitPureOp(isStar ? "classical_call[silq_builtin.zstar_bits]" : "classical_call[silq_builtin.clog2]", [N]);
	}

	CReg rationalFromBool(CReg r) {
		return rationalFromInt(intFromBool(r));
	}

	CReg rationalFromInt(CReg r) {
		return boxPack(ctypeSilqRational, [r, ctx.literalInt(1)]);
	}

	CReg floatFromRational(CReg r) {
		auto nd = boxUnpack(ctypeSilqRational, 2, r);
		auto num = floatFromInt(nd[0]);
		auto den = floatFromInt(nd[1]);
		return emitPureOp("float_div", [num, den]);
	}

	CReg intFromRational(CReg r) {
		auto nd = boxUnpack(ctypeSilqRational, 2, r);
		auto num = nd[0], den = nd[1];
		auto num2 = emitPureOp("int_mul", [ctx.literalInt(2), num]);
		auto den2 = emitPureOp("int_mul", [ctx.literalInt(2), den]);
		auto nnum = emitPureOp("int_linear[0,1,1]", [num2, den]);
		return emitPureOp("int_div", [nnum, den2]);
	}

	CReg rationalFromFloat(CReg r) {
		auto n = emitPureOp("float_floor_int", [r]);
		auto f = emitPureOp("float_sub", [r, floatFromInt(n)]);
		enum shift = 128;
		auto s = ctx.literalFloat(mixin(`0x1p` ~ text(shift)));
		auto fs = emitPureOp("float_mul", [f, s]);
		auto fsn = emitPureOp("float_floor_int", [fs]);
		auto den = emitPureOp("int_pow", [ctx.literalInt(2), ctx.literalInt(shift)]);
		auto ns = emitPureOp("int_mul", [n, den]);
		auto num = emitPureOp("int_linear[0,1,1]", [fsn, ns]);
		return funcApply("primitive.rational.qfromnd", [num, den]);
	}

	CReg complexFromBool(CReg r) {
		return complexFromFloat(floatFromBool(r));
	}

	CReg complexFromInt(CReg r) {
		return complexFromFloat(floatFromInt(r));
	}

	CReg complexFromFloat(CReg r) {
		return boxPack(ctypeSilqComplex, [r, ctx.floatZero]);
	}

	CReg qfuncPack(CReg func, CReg qtype) {
		return boxPack(ctypeSilqQFunc, [func, qtype]);
	}

	CReg qfuncPack2(CReg func, CReg qtypeConst, CReg qtypeMoved) {
		return boxPack(ctypeSilqQFunc, [func, qtypeConst, qtypeMoved]);
	}

	CReg qfuncInner(CReg r) {
		assert(!!r);
		return boxIndex(ctypeSilqQFunc, 2, r, 0);
	}

	CReg qfuncInner2(CReg r) {
		assert(!!r);
		return boxIndex(ctypeSilqQFunc, 3, r, 0);
	}

	CReg qfuncQType(CReg r) {
		assert(!!r);
		return boxIndex(ctypeSilqQFunc, 2, r, 1);
	}

	CReg[2] qfuncQType2(CReg r) {
		assert(!!r);
		return [boxIndex(ctypeSilqQFunc, 3, r, 1), boxIndex(ctypeSilqQFunc, 3, r, 2)];
	}

	CReg getArrayLength(CReg r) {
		if(!r) {
			return ctx.intZero; // never[] is a utype
		}
		return boxIndex(ctypeSilqArray, 2, r, 0);
	}

	CReg getArrayItems(CReg r) {
		return boxIndex(ctypeSilqArray, 2, r, 1);
	}

	void checkBool(bool isAssert, CReg val) {
		if(!isAssert) return;
		// at node.loc.line
		withCond(val, false).writeCOp(opAbort, [new CReg()], []);
	}

	void checkUnsigned(bool isAssert, CReg val) {
		if(auto p = ctx.intValue.getPtr(val)) {
			if(*p >= 0) return;
		}
		checkBool(isAssert, intCmpLe(ctx.intZero, val));
	}

	CReg checkEqInt(bool isAssert, CReg val1, CReg val2) {
		if(val1 is val2) return val1;
		checkBool(isAssert, intCmpEq(val1, val2));
		if(val1 in ctx.intValue) return val1;
		return val2;
	}

	void checkEqInt(bool isAssert, CReg val1, size_t val2) {
		checkEqInt(isAssert, val1, ctx.literalInt(val2));
	}

	void checkLeInt(bool isAssert, CReg val1, CReg val2) {
		checkBool(isAssert, intCmpLe(val1, val2));
	}

	void checkLtInt(bool isAssert, CReg val1, CReg val2) {
		checkBool(isAssert, intCmpLt(val1, val2));
	}

	CReg assumeEqual(CReg val1, CReg val2) {
		if (val1 is val2) return val1;
		// TODO emit assertion?
		if (val2 in ctx.literalValue) return val2;
		return val1;
	}


private:
	CCGen parent;
	CodeWriter code;
	CondC[] condC;
	MapSX!(PureOpKey,CReg) cachedPureOps;
	MapSX!(CReg,CReg[]) cachedBoxItems;
}

class QCGen {
	CCGen ccg;
	CondQ[] condQ;
	bool inType;

	this(CCGen ccg, CondQ[] condQ) {
		this.ccg = ccg;
		this.condQ = condQ;
		this.inType = false;
	}

	@property
	Writer ctx() {
		return ccg.ctx;
	}

	bool holds(CondQ c) { // (see `CCGen.holds`)
		return condQ.canFind!(d => d.reg is c.reg && d.value == c.value);
	}

	QCGen withCond(CondAny cond) {
		CondQ[] condQ = this.condQ;
		CCGen ccg = this.ccg;
		if(cond.isQuantum) {
			if(inType || holds(cond.qcond())) return this;
			condQ = condQ ~ [cond.qcond()];
		} else {
			ccg = ccg.withCond(cond.creg, cond.value);
		}
		auto r = new QCGen(ccg, condQ);
		r.inType = inType;
		return r;
	}

	QReg[] fixQcNull(QReg[] regs) {
		if(regs.all!(r => !!r)) return regs;
		regs = regs.array;
		foreach(ref r; regs) {
			if(!r) r = ccg.code.qregU;
		}
		return regs;
	}

	QReg[] fixQiNull(QReg[] regs) {
		if(regs.all!(r => !!r)) return regs;
		regs = regs.array;
		foreach(ref r; regs) {
			if(r) continue;
			r = new QReg();
			allocUnit(r);
		}
		return regs;
	}

	QReg[] fixQrNull(QReg[] regs, out QReg[] toDealloc) {
		size_t n = regs.count!(r => !r);
		if(n == 0) return regs;
		toDealloc = new QReg[n];
		regs = regs.array;
		size_t i = 0;
		foreach(ref r; regs) {
			if(!r) r = toDealloc[i++] = new QReg();
		}
		assert(i == n);
		return regs;
	}

	void writeQOp(string op, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs) {
		if(inType) return;
		QReg[] toDealloc;
		qRet = fixQrNull(qRet, toDealloc);
		qcArgs = fixQcNull(qcArgs);
		qiArgs = fixQiNull(qiArgs);
		ccg.code.writeOp(ccg.condC, condQ, op, [], qRet, cArgs, qcArgs, qiArgs);
		foreach(r; toDealloc) deallocUnit(r);
	}

	void writeMOp(string op, CReg[] cRet, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs) {
		assert(!inType, "measurement in quantum-disabled mode");
		assert(condQ.length == 0, "mixed classical/quantum operation in quantum-conditional context");
		QReg[] toDealloc;
		qRet = fixQrNull(qRet, toDealloc);
		qcArgs = fixQcNull(qcArgs);
		qiArgs = fixQiNull(qiArgs);
		ccg.code.writeOp(ccg.condC, null, op, cRet, qRet, cArgs, qcArgs, qiArgs);
		foreach(r; toDealloc) deallocUnit(r);
	}

	void allocUnit(QReg r) {
		if(!r) return;
		if(inType) return;
		ccg.code.writeOp(ccg.condC, condQ, opAllocUnit, [], [r], [], [], []);
	}

	void deallocUnit(QReg r) {
		if(!r) return;
		if(inType) return;
		ccg.code.writeOp(ccg.condC, condQ, opDeallocUnit, [], [], [], [], [r]);
	}

	QReg dup(QReg r) {
		auto r2 = new QReg();
		writeQOp(opDup, [r2], [], [r], []);
		return r2;
	}

	void allocError(QReg r) {
		writeQOp(opAllocError, [r], [], [], []);
	}

	void deallocError(QReg r) {
		writeQOp(opDeallocError, [], [], [], [r]);
	}

	QReg allocUnit() {
		auto r = new QReg();
		allocUnit(r);
		return r;
	}

	QReg allocQubit(bool v) {
		auto r = new QReg();
		writeQOp(v ? opAllocQubit1 : opAllocQubit0, [r], [], [], []);
		return r;
	}

	void deallocQubit(QReg r, bool v) {
		assert(r);
		writeQOp(v ? opDeallocQubit1 : opDeallocQubit0, [], [], [], [r]);
	}

	QReg allocQubit(CReg v) {
		assert(v);
		if(ccg.holds(CondC(v, false))) return allocQubit(false);
		if(ccg.holds(CondC(v, true))) return allocQubit(true);
		if(inType) return new QReg();
		auto r0 = new QReg();
		auto r1 = new QReg();
		auto r = new QReg();
		ccg.code.writeOp(ccg.condC ~ [CondC(v, false)], condQ, opAllocQubit0, [], [r0], [], [], []);
		ccg.code.writeOp(ccg.condC ~ [CondC(v, true)], condQ, opAllocQubit1, [], [r1], [], [], []);
		writeQOp(opCMerge, [r], [v], [], [r0, r1]);
		return r;
	}

	void deallocQubit(QReg r, CReg v) {
		assert(r);
		assert(v);
		if(ccg.holds(CondC(v, false))) return deallocQubit(r, false);
		if(ccg.holds(CondC(v, true))) return deallocQubit(r, true);
		if(inType) return;
		auto r0 = new QReg();
		auto r1 = new QReg();
		writeQOp(opCSplit, [r0, r1], [v], [], [r]);
		ccg.code.writeOp(ccg.condC ~ [CondC(v, false)], condQ, opDeallocQubit0, [], [], [], [], [r0]);
		ccg.code.writeOp(ccg.condC ~ [CondC(v, true)], condQ, opDeallocQubit1, [], [], [], [], [r1]);
	}

	QReg allocError() {
		auto r = new QReg();
		allocError(r);
		return r;
	}

	QReg allocDummy(CReg qt) {
		if(qt is ctx.qtUnit) return null;
		auto qr = new QReg();
		auto cv = ccg.emitPureOp("qt_dummy", [qt]);
		writeQOp(opAllocBitvec, [qr], [qt, cv], [], []);
		return qr;
	}

	void deallocDummy(CReg qt, QReg qr) {
		if(qt is ctx.qtUnit) return deallocUnit(qr);
		auto cv = ccg.emitPureOp("qt_dummy", [qt]);
		writeQOp(opDeallocBitvec, [], [qt, cv], [], [qr]);
	}

	void forget(QReg r) {
		if(!r) return;
		writeQOp(opForget, [], [], [], [r]);
	}

	void forget(QReg[] rs) {
		foreach(r; rs) {
			if(r) writeQOp(opForget, [], [], [], [r]);
		}
	}

	QReg concat(CReg n1, CReg t1, QReg q1, CReg n2, CReg t2, QReg q2) {
		assert(t1);
		assert(t2);
		if(q1 && t1 == ctx.qtUnit) {
			deallocUnit(q1);
			q1 = null;
		}
		if(q2 && t2 == ctx.qtUnit) {
			deallocUnit(q2);
			q2 = null;
		}
		if(!q1 && !q2) return null;
		if(!q1) {
			if(n1 is ctx.intZero) return q2;
			q1 = allocUnit(); // (items without qubits, which the type of the result has as well, e.g., for `[vector(0,0:𝔹)]~ys` with `ys:𝔹[][]`)
		}
		if(!q2) {
			if(n2 is ctx.intZero) return q1;
			q2 = allocUnit();
		}
		auto r = new QReg();
		writeQOp(opCat, [r], [n1, t1, n2, t2], [], [q1, q2]);
		return r;
	}

	QReg pack(CReg[] qtypes, QReg[] qregs) {
		size_t n = qtypes.length;
		assert(qregs.length == n);
		if(qtypes.all!(t => t is ctx.qtUnit)) {
			foreach(r; qregs) {
				if(r) deallocUnit(r);
			}
			return null;
		}
		auto r = new QReg();
		writeQOp(opPack(n), [r], qtypes, [], qregs);
		return r;
	}

	QReg cat(CReg len, CReg qtypes, CReg[] slices, QReg[] qrs) {
		assert(qrs.length == slices.length);

		size_t i = slices.length - 1;
		auto qr = qrs[i];
		CReg rightLen = slices[i];
		while (i--) {
			auto subLen = slices[i];
			if (subLen is ctx.intZero) {
				deallocUnit(qrs[i]);
				continue;
			}
			auto leftLen = ccg.intAdd(subLen, rightLen);
			auto leftOff = ccg.intSub(len, leftLen);
			auto rightOff = ccg.intSub(len, rightLen);
			auto qt0 = ccg.qtSlice(len, qtypes, leftOff, rightOff);
			auto qt1 = ccg.qtSlice(len, qtypes, rightOff, len);
			auto qrc = new QReg();
			writeQOp(opCat, [qrc], [subLen, qt0, rightLen, qt1], [], [qrs[i], qr]);
			qr = qrc;
			rightLen = leftLen;
		}

		return qr;
	}

	QReg[] uncat(CReg len, CReg qtypes, CReg[] slices, QReg qr) {
		auto qrs = appender!(QReg[]);

		CReg leftOff = ctx.intZero;
		for (size_t i = 0; i < slices.length - 1; i++) {
			auto subLen = slices[i];
			if (subLen is ctx.intZero) {
				qrs.put(allocUnit());
				continue;
			}
			auto rightOff = ccg.intAdd(leftOff, subLen);
			auto rightLen = ccg.intSub(len, rightOff);
			auto qt0 = ccg.qtSlice(len, qtypes, leftOff, rightOff);
			auto qt1 = ccg.qtSlice(len, qtypes, rightOff, len);
			auto qr0 = new QReg();
			auto qr1 = new QReg();
			writeQOp(opUncat, [qr0, qr1], [subLen, qt0, rightLen, qt1], [], [qr]);
			qrs.put(qr0);
			qr = qr1;
			leftOff = rightOff;
		}
		qrs.put(qr);

		return qrs[];
	}

	void pack(QReg tup, CReg[] qtypes, QReg[] qregs) {
		size_t n = qtypes.length;
		assert(qregs.length == n);
		if(!tup || qtypes.all!(t => t is ctx.qtUnit)) {
			foreach(r; qregs) {
				if(r) deallocUnit(r);
			}
			if(tup) allocUnit(tup);
			return;
		}
		writeQOp(opPack(n), [tup], qtypes, [], qregs);
	}

	QReg[2] csplit(CondC cond, QReg r) {
		if(ccg.holds(cond)) return [withCond(CondAny(cond.invert())).allocError(), r];
		if(ccg.neverHolds(cond)) return [r, withCond(CondAny(cond)).allocError()];
		auto r0 = new QReg(), r1 = new QReg();
		writeQOp(opCSplit, [r0, r1], [cond.reg], [], [r]);
		if(!cond.value) {
			swap(r0, r1);
		}
		return [r0, r1];
	}
	QReg[2] qsplit(CondQ cond, QReg r) {
		if(holds(cond)) return [withCond(CondAny(cond.invert())).allocError(), r];
		if(holds(cond.invert())) return [r, withCond(CondAny(cond)).allocError()];
		auto r0 = new QReg(), r1 = new QReg();
		writeQOp(opQSplit, [r0, r1], [], [cond.reg], [r]);
		if(!cond.value) {
			swap(r0, r1);
		}
		return [r0, r1];
	}
	QReg[2] split(CondAny cond, QReg r) {
		if(cond.isQuantum) {
			return qsplit(cond.qcond, r);
		} else {
			return csplit(cond.ccond, r);
		}
	}

	QReg cmerge(CondC cond, QReg r0, QReg r1) {
		if(ccg.holds(cond)) {
			withCond(CondAny(cond.invert())).deallocError(r0);
			return r1;
		}
		if(ccg.neverHolds(cond)) {
			withCond(CondAny(cond)).deallocError(r1);
			return r0;
		}
		auto r = new QReg();
		if(!cond.value) {
			swap(r0, r1);
		}
		writeQOp(opCMerge, [r], [cond.reg], [], [r0, r1]);
		return r;
	}
	QReg qmerge(CondQ cond, QReg r0, QReg r1) {
		if(holds(cond)) {
			withCond(CondAny(cond.invert())).deallocError(r0);
			return r1;
		}
		if(holds(cond.invert())) {
			withCond(CondAny(cond)).deallocError(r1);
			return r0;
		}
		auto r = new QReg();
		if(!cond.value) {
			swap(r0, r1);
		}
		writeQOp(opQMerge, [r], [], [cond.reg], [r0, r1]);
		return r;
	}
	QReg merge(CondAny cond, QReg r0, QReg r1) {
		if(cond.isQuantum) {
			return qmerge(cond.qcond, r0, r1);
		} else {
			return cmerge(cond.ccond, r0, r1);
		}
	}

	QReg addCond(CondAny cond, QReg r) {
		assert(cond && r);
		auto rs = split(cond, r);
		withCond(cond.invert).deallocError(rs[0]);
		return rs[1];
	}
	QReg removeCond(CondAny cond, QReg r) {
		assert(cond && r);
		auto rUnreachable = withCond(cond.invert).allocError();
		return merge(cond, rUnreachable, r);
	}
}

struct ArgInfo {
	Expression ty;
	Expression expr;
	Value val;
	bool isConst;
}

struct CallInfo {
	Value target;
	FunctionInfo targetF;
	bool isTuple, hasQuantum;
	ast_ty.CaptureAnnotation captureAnnotation;
	Expression retType;
	Expression convertTo; // (the type of the call, if it is weaker than the result type of the function)
	bool makeClassical;
	ast_exp.Annotation effect;
	ArgInfo[] args;
	ast_decl.Declaration newFunctionVar;
}

struct AbortRoutes { // (the splits and merges of the statements `from .. to` that return the registers, and the error values of the paths that abort there)
	IrStatement[] code;
	MapX!(QReg, size_t) routes;
	MapX!(QReg, Unit) errors;
	this(IrStatement[] code, size_t from, size_t to) {
		this.code = code;
		foreach(k; from .. to) {
			if(code[k].op == opCSplit || code[k].op == opCMerge) { foreach(r; code[k].qRet) if(r) routes[r] = k; }
			else if(code[k].op == "qfree_call[qbuiltin.error]") { foreach(r; code[k].qRet) if(r) errors[r] = unit; }
			else if(code[k].op == "qfree_call_rev[qbuiltin.error]") foreach(r; code[k].qiArgs) if(r) errors[r] = unit;
		}
	}
	QReg[] versions(QReg r) { // (`r`, the last version of a variable in a branch, and the registers from which only splits off the paths that abort and merges with error values lead to it, as those paths of several nested conditionals are combined at the end of the branch, see `combineResults`)
		QReg[] rs;
		while(r) {
			rs ~= r;
			if(r !in routes) break;
			auto route = code[routes[r]];
			auto splits = route.op == opCSplit;
			auto others = (splits ? route.qRet : route.qiArgs).filter!(x => x && x !in errors).array;
			if(others.length != 1) break;
			r = splits ? route.qiArgs[0] : others[0];
		}
		return rs;
	}
}

struct Variable {
	ast_decl.Declaration decl;
	Value value;
	Carried[] carried; // (the splits of the conditionals whose branches abort without consuming it, see `ScopeWriter.carry`)
	bool borrowed; // (the version of a branch that has the value of the version from before the conditional, which an enclosing writer keeps: a use that consumes it, on a path that aborts, gets a copy, see `ScopeWriter.genSplit`)
}

struct KeptVar { // (the value of a variable from before the branches of a quantum conditional)
	ast_decl.Declaration decl; // (its version that the derivation of the condition after the branches mentions)
	Value value;
}

struct Carried {
	CondAny cond; // (of the paths that abort)
	ScopeWriter at; // (the writer of the conditional, which splits the value there)
	ScopeWriter aborts; // (a writer under `cond`, which deallocates the part of those paths)

	bool splits(CondC c) { return cond.isClassical && cond.creg is c.reg && cond.value == c.value; }
}

struct Dummy {
	Expression type;
	CReg creg;
	CReg qtype;
}

struct DummyTypes {
	Expression type;
	DummyTypes[] next;
}

struct Borrow {
	ast_decl.VarDecl var;
	Index[] indices;
	Dummy dummy;
	DummyTypes[] dummyTypes;
	bool slice; // (a slice `sliceL..sliceR` of the variable or of the component that `indices` select, see `ScopeWriter.genSliceRead`)
	CReg sliceL, sliceR;
}

class BorrowScope {
	bool isItrans;
	MapSX!(Id,Borrow) borrows;
}

struct IndexChain {
	ast_exp.Identifier base;
	ast_exp.IndexExp[] ie;

	this(ast_exp.IndexExp at) {
		auto indicesE = appender!(ast_exp.IndexExp[]);
		while(true) {
			indicesE.put(at);
			auto next = cast(ast_exp.IndexExp) at.e;
			if(!next) break;
			at = next;
		}
		base = cast(ast_exp.Identifier) at.e;
		assert(base, format("IndexExp(byRef=true) base not Identifier: %s %s", typeid(at.e).name, at.e));
		ie = indicesE[];
		reverse(ie);
	}
}

struct Index {
	CReg _creg;
	QReg _qreg;

	this(CReg creg) {
		this._creg = creg;
	}

	this(QReg qreg, CReg qlen) {
		this._qreg = qreg;
		this._creg = qlen;
	}

	bool isQuantum() {
		return !!_qreg;
	}
	CReg creg() {
		assert(!isQuantum);
		return _creg;
	}
	CReg qlen() {
		assert(isQuantum);
		return _creg;
	}
	QReg qreg(){
		assert(isQuantum);
		return _qreg;
	}

	void forget(ScopeWriter sc) {
		if(!isQuantum) return;
		sc.qcg.forget(qreg);
	}
}

class ScopeWriter {
	this(ast_decl.FunctionDef fd, Writer ctx) {
		this.nscope = fd.fscope_;
		this.bscope = null;
		this.parent = null;
		this.qcg = new QCGen(new CCGen(null, new CodeWriter(ctx), []), []);
		this.detPassthrough = true;
	}

	this(ast_scope.NestedScope nscope, ScopeWriter parent) {
		this.nscope = nscope;
		this.bscope = null;
		this.parent = parent;
		this.qcg = parent.qcg;
		this.detPassthrough = true;
		this.inStmt = parent.inStmt;

		this.sharesCalls = parent.sharesCalls;
		this.condMemo = parent.condMemo;
		this.condShared = parent.condShared;
		this.recordCond = parent.recordCond;
		this.consultCond = parent.consultCond;
		this.keptReads = parent.keptReads;
	}

	ScopeWriter withBlock(ast_scope.NestedScope nscope) {
		auto sc = new ScopeWriter(nscope, this);
		sc.bscope = bscope;
		sc.scopeFree = scopeFree; // (the blocks within a `let` of a type used in a different scope share the variables of the parents as well, e.g., of the `let` in `uint[let{ m:=dup(k); } in m]` of the body of a lowered loop)
		return sc;
	}

	ScopeWriter withCond(ast_scope.NestedScope nscope, CondAny cond) {
		auto sc = withBlock(nscope);
		sc.qcg = qcg.withCond(cond);
		if(cond.isClassical) sc.detPassthrough = false;
		return sc;
	}

	ScopeWriter typeScope() {
		auto subsc = new ScopeWriter(null, this);
		subsc.qcg = new QCGen(ccg, null);
		subsc.qcg.inType = true;
		subsc.sharesCalls = false;
		subsc.inStmt = false;
		return subsc;
	}

	ScopeWriter subfuncScope(bool detPassthrough) {
		auto subcode = new CodeWriter(ctx, ccg.code);
		auto subsc = new ScopeWriter(nscope, this);
		subsc.qcg = new QCGen(ccg.forSubfunc(subcode), []);
		subsc.detPassthrough = detPassthrough;
		return subsc;
	}

	static bool partialNatural(Expression e) { // (a natural number only by the facts of a scope, e.g., `n-1` in `𝔹^(n-1)` after `if n=0 { return 0; }`: it can be negative outside of the scope, where a type that mentions it has no run-time value)
		static bool nat(Expression ty) { return ty && ast_ty.isSubtype(ty, ast_ty_Nt()); }
		if(!nat(e.type)) return false;
		if(cast(ast_exp.SubExp) e || cast(ast_exp.UMinusExp) e) return true;
		if(auto ae = cast(ast_exp.AddExp) e) return !nat(ae.e1.type) || !nat(ae.e2.type);
		if(auto me = cast(ast_exp.MulExp) e) return !nat(me.e1.type) || !nat(me.e2.type);
		return false;
	}
	ScopeWriter evalScope(ExprInfo ei) {
		if(!parent) return this;
		auto expr = ei.expr;
		bool total = expr.isTotal();
		if(total) foreach(x; expr.subexpressions) if(partialNatural(x)) { total = false; break; }
		if(!total && !detPassthrough) return this;

		IdSet ids;
		foreach(var; expr.freeVars) {
			ids[var.id] = unit;
		}
		auto sc = this;
		while(true) {
			if(ids.byKey().any!(id => id in sc.vars)) break;
			auto par = sc.parent;
			if(!par) break;
			if(!total && !sc.detPassthrough) break;
			sc = par;
		}
		return sc;
	}

	@property
	CCGen ccg() {
		return qcg.ccg;
	}

	@property
	Writer ctx() {
		return qcg.ctx;
	}

	Value valNewC(CReg creg) {
		return Value.newReg(creg, null);
	}

	// a value of a union type is the `silq.union` box of the value of its bound variable (the witness) and the value of
	// the member for it: binds a fresh name for the bound variable to the witness in a sub-scope, and gives the classical
	// part of the value of the member
	CReg unionOpen(ast_ty.UnionTy ut, CReg cc, out ScopeWriter sub, out ast_ty.UnionTy u) {
		u = ut.relabel(Id.intern(format("%s⁽%d⁾", ut.freshName().str, ctx.unionBinders++)));
		sub = withBlock(null);
		sub.vars[u.name] = Variable(u.params[0], valNewC(ccg.boxIndex(ctypeSilqUnion, 2, cc, 0)));
		return typeHasClassical(u.cod) ? ccg.boxIndex(ctypeSilqUnion, 2, cc, 1) : null;
	}

	Value openUnions(ast_decl.VarDecl[] witnesses, Expression[] opened, Value v) { // (the witnesses of the unions that the value is in define their `const` locals, see `ast.semantic_.openUnions`: the member)
		foreach(i, w; witnesses) {
			if(auto arrTy = cast(ast_ty.ArrayTy) opened[i]) { // (its length is the witness, see `ast.semantic_.declareWitnesses`)
				CReg len;
				v = valArrayToVector(arrTy.next, len, v);
				defineVar(w, valNewC(len));
				continue;
			}
			defineVar(w, valNewC(ccg.boxIndex(ctypeSilqUnion, 2, v.creg, 0)));
			v = valNewQ(typeHasClassical(opened[i + 1]) ? ccg.boxIndex(ctypeSilqUnion, 2, v.creg, 1) : null, v.qreg);
		}
		return v;
	}

	Value arrayToUnion(ast_ty.ArrayTy arrTy, Value v) { // (see `ast.type.arrayUnion`)
		CReg len;
		v = valArrayToVector(arrTy.next, len, v);
		return valNewQ(unionPack(len, v.creg), v.qreg);
	}

	CReg unionPack(CReg witness, CReg member) {
		return ccg.boxPack(ctypeSilqUnion, [witness ? witness : ctx.nullReg, member ? member : ctx.nullReg]);
	}

	Value valNewQ(CReg creg, QReg qreg) {
		return Value.newReg(creg, qreg);
	}

	Value valNewQ(CReg creg, Expression ty) {
		if(!typeHasClassical(ty)) creg = null;
		QReg qreg = null;
		if(typeHasQuantum(ty)) qreg = new QReg();
		return valNewQ(creg, qreg);
	}

	Value valNewQ(Expression ty) {
		CReg creg = null;
		if(typeHasClassical(ty)) creg = new CReg();
		QReg qreg = null;
		if(typeHasQuantum(ty)) qreg = new QReg();
		return valNewQ(creg, qreg);
	}

	Value valNewQt(CReg creg, CReg qtype) {
		assert(qtype);
		QReg qreg;
		if(qtype != ctx.qtUnit) qreg = new QReg();
		return Value.newReg(creg, qreg);
	}

	Value valAllocQubit(bool v) {
		return valNewQ(null, qcg.allocQubit(v));
	}

	Value valAllocQubit(CReg r) {
		return valNewQ(null, qcg.allocQubit(r));
	}

	Value valDup(Value v) {
		if(!v.hasQuantum) return v;
		return valNewQ(v.creg, qcg.dup(v.qreg));
	}

	void valUndup(Value v, Value v2) {
		if(v.hasClassical || v2.hasClassical) {
			ccg.assumeEqual(v2.creg, v.creg);
		}
		if(!v.hasQuantum) return;
		if(!v2.hasQuantum) {
			qcg.deallocUnit(v.qreg);
			return;
		}
		qcg.writeQOp(opUndup, [], [], [v2.qreg], [v.qreg]);
	}

	void valForget(Value v) {
		if(!v.hasQuantum) return;
		qcg.forget(v.qreg);
	}

	void forgetVar(ast_decl.Declaration decl, Value v) { // (an implicit forget: the empty register of a variable whose type the facts make classical is deallocated, see `ast.semantic_.classicalUnderFacts`, e.g., `x:𝔹^n` in the branch of `if n=0`)
		if(v.hasQuantum && nscope && decl && ast_sem.classicalUnderFacts(typeForDecl(decl), nscope)) {
			qcg.deallocUnit(v.qreg);
			return;
		}
		valForget(v);
	}

	void valForget(Value[] vs) {
		foreach(v; vs) {
			if(v) valForget(v);
		}
	}

	Value valAllocError() {
		auto qreg = new QReg();
		qcg.allocError(qreg);
		return Value.newReg(null, qreg);
	}

	void valDeallocError(Value v) {
		if(!v.hasQuantum) return;
		qcg.deallocError(v.qreg);
	}

	void carry(CondAny cond, ScopeWriter aborts) { // (where the code after a conditional continues one branch, as the paths under `cond` abort, see `ast.semantic_.statementSemanticImpl(IteExp)`: the quantum variables that the analysis does not split, as those paths do not consume them, are split where they are first consumed, so that the values that the branches or the code after the conditional uncompute from them can read them until then, see `splitCarried`)
		foreach(name, ref var; vars) if(var.value && var.value.hasQuantum) {
			assert(!var.borrowed, format("variable %s borrowed at a conditional return", name.str));
			var.carried ~= Carried(cond, this, aborts);
		}
	}

	static void splitCarried(ref Variable var) { // (the splits that `carry` defers: the parts of the paths that abort are deallocated there)
		foreach(c; var.carried) {
			Value vContinues, vAborts;
			if(c.at.funcSplitCarried(c, vContinues, var.value)) {
				var.value = vContinues;
				continue;
			}
			c.at.valSplit(c.cond, vContinues, vAborts, var.value);
			c.aborts.valDeallocError(vAborts);
			var.value = vContinues;
		}
		var.carried = null;
	}
	bool funcSplit(CondAny cond, ref Value v0, ref Value v1, Value v, ScopeWriter w0, ScopeWriter w1) { // (a function value with `const` and moved quantum captures, split into the branches of a conditional: as for `funcSplitCarried`, its parts are split one by one, and each branch keeps them as the captures of its value, e.g., for calls of `foo:=λ()qfree{ x⊕=y; return x; }` in both branches)
		auto f = v.func;
		if(!f.qcg || f.spent || !hasConstCapture(f.captureAnnotation) || !hasMovedCapture(f.captureAnnotation)) return false;
		void splitParts(QReg[] rs, ref QReg[] r0, ref QReg[] r1) {
			r0 = new QReg[](rs.length);
			r1 = new QReg[](rs.length);
			foreach(i, x; rs) if(x) {
				auto parts = qcg.split(cond, x);
				r0[i] = parts[0];
				r1[i] = parts[1];
			}
		}
		auto f0 = f, f1 = f;
		splitParts(f.qCapConstR, f0.qCapConstR, f1.qCapConstR);
		splitParts(f.qCapMovedR, f0.qCapMovedR, f1.qCapMovedR);
		f0.ccg = w0.ccg;
		f0.qcg = w0.qcg;
		f1.ccg = w1.ccg;
		f1.qcg = w1.qcg;
		v0 = new Value();
		v0._creg = v._creg;
		v0.func = f0;
		v1 = new Value();
		v1._creg = v._creg;
		v1.func = f1;
		v.func = FunctionValue.init;
		return true;
	}
	bool funcSplitCarried(Carried c, ref Value vContinues, Value v) { // (a function value with `const` and moved quantum captures: its parts are split one by one, not as one register of both, so that a call keeps them apart, and the uncomputation of a `const` part after the call does not need the moved ones, e.g., of `y` and `x` for `def foo(){ x⊕=y; return x; }` before `if c { assert(false); }`)
		auto f = v.func;
		if(!f.qcg || f.spent || !hasConstCapture(f.captureAnnotation) || !hasMovedCapture(f.captureAnnotation)) return false;
		QReg[] splitParts(QReg[] rs) {
			auto r = new QReg[](rs.length);
			foreach(i, x; rs) if(x) {
				auto parts = qcg.split(c.cond, x);
				r[i] = parts[0];
				c.aborts.qcg.deallocError(parts[1]);
			}
			return r;
		}
		auto nf = f;
		nf.ccg = ccg;
		nf.qcg = qcg;
		nf.qCapConstR = splitParts(f.qCapConstR);
		nf.qCapMovedR = splitParts(f.qCapMovedR);
		vContinues = new Value();
		vContinues._creg = v._creg;
		vContinues.func = nf;
		v.func = FunctionValue.init;
		return true;
	}

	void splitAllCarried() { // (before the values are transformed or merged)
		foreach(name, ref var; vars) if(var.value && var.carried.length) splitCarried(var);
	}

	bool sameGuard(ScopeWriter w) { return ccg.condC == w.ccg.condC && qcg.condQ == w.qcg.condQ; }

	void valSplit(CondAny cond, ref Value v0, ref Value v1, Value v) {
		if(!v.hasQuantum) {
			v0 = v;
			v1 = v;
			return;
		}
		QReg r0 = null, r1 = null;
		if(v.hasQuantum) {
			auto rs = qcg.split(cond, v.qreg);
			r0 = rs[0];
			r1 = rs[1];
		}
		v0 = valNewQ(v.creg, r0);
		v1 = valNewQ(v.creg, r1);
	}

	Value valMerge(CondAny cond, Value v0, Value v1) {
		assert(cond.isQuantum?!!cond.qreg:!!cond.creg);
		static CReg orUnreachable(CReg r) { // (no path reaches the merge from the branch that has the value, e.g., in the code after `if n<9 { w:=c; … } else { assert(false); }` in a branch that never runs)
			if(r) return r;
			r = new CReg();
			r.unreachable = true;
			return r;
		}
		CReg creg = null;
		CReg r0 = v0.creg && !v0.creg.unreachable ? v0.creg : null; // (the code that defines it is unreachable, e.g., after `if true { return 0; }`)
		CReg r1 = v1.creg && !v1.creg.unreachable ? v1.creg : null;
		if(r0 || r1) {
			if(r0 !is r1) {
				if(cond.isQuantum) { // (classical values do not depend on quantum conditions, e.g., the registers of two values of `⊥[]` hold the same value)
					creg = r0 ? r0 : r1; // (if a branch has no register, it is unreachable)
				} else if(!r0) { // (the other branch is unreachable, or its value has no classical data, e.g., as the items of an empty array)
					creg = v0.creg ? ccg.removeCond(cond.ccond, r1) : orUnreachable(ccg.cond(cond.ccond, null, r1));
				} else if(!r1) {
					creg = v1.creg ? ccg.removeCond(cond.ccond.invert(), r0) : orUnreachable(ccg.cond(cond.ccond, r0, null));
				} else {
					CReg c0 = r0;
					CReg c1 = r1;
					if(!cond.value) swap(c0, c1);
					creg = ccg.cond(cond.creg, c0, c1);
				}
			} else {
				creg = r0;
				if(cond.isClassical) creg = ccg.removeCond(cond.ccond.invert(), ccg.removeCond(cond.ccond, creg)); // (a register of one branch may stand in for the unreachable other one)
			}
		} else creg = v0.creg ? v0.creg : v1.creg; // (unreachable as well)
		QReg qreg;
		if(!v0.hasQuantum && !v1.hasQuantum || cond.isQuantum && (!v0.hasQuantum || !v1.hasQuantum)) {
			qreg = null;
			if(v0.hasQuantum) qcg.withCond(cond.invert()).deallocUnit(v0.qreg);
			if(v1.hasQuantum) qcg.withCond(cond).deallocUnit(v1.qreg);
		} else {
			QReg if0 = v0.qreg;
			QReg if1 = v1.qreg;
			if(cond.isClassical) {
				if(!if0) if0 = qcg.withCond(cond.invert()).allocUnit();
				if(!if1) if1 = qcg.withCond(cond).allocUnit();
			} else {
				assert(if0);
				assert(if1);
			}
			qreg = qcg.merge(cond, if0, if1);
		}
		return valNewQ(creg, qreg);
	}

	Value valAddCond(CondAny cond, Value v) {
		auto creg = v.creg;
		auto qreg = v.qreg ? qcg.addCond(cond, v.qreg) : null;
		return Value.newReg(creg, qreg);
	}

	Value valRemoveCond(CondAny cond, Value v) {
		auto creg = cond.isClassical ? ccg.removeCond(cond.ccond, v.creg) : v.creg;
		auto qreg = v.qreg ? qcg.removeCond(cond, v.qreg) : null;
		return Value.newReg(creg, qreg);
	}

	Value valArrayCat(Expression itemTy, Value lhs, Value rhs) {
		CReg lhsLen = ccg.getArrayLength(lhs.creg);
		CReg rhsLen = ccg.getArrayLength(rhs.creg);

		CReg lhsItems, rhsItems, rItems;
		if(typeHasClassical(itemTy)) {
			lhsItems = ccg.getArrayItems(lhs.creg);
			rhsItems = ccg.getArrayItems(rhs.creg);
			rItems = ccg.boxCat(ctypeSilqTuple, lhsLen, lhsItems, rhsLen, rhsItems);
		}

		CReg rLen = ccg.intAdd(lhsLen, rhsLen);
		CReg rArray = ccg.boxPack(ctypeSilqArray, [rLen, rItems]);

		QReg qr;
		auto lhsQt = getVectorQType(itemTy, lhsLen, lhsItems);
		auto rhsQt = getVectorQType(itemTy, rhsLen, rhsItems);
		if(lhsQt != ctx.qtUnit || rhsQt != ctx.qtUnit) {
			assert(typeHasQuantum(itemTy));
			qr = qcg.concat(lhsLen, lhsQt, lhs.qreg, rhsLen, rhsQt, rhs.qreg);
		} else {
			if(lhs.hasQuantum) qcg.deallocUnit(lhs.qreg); // (their types may not show that they are empty, e.g., `vector(k,0:𝔹)` for `k:=0:!ℕ`)
			if(rhs.hasQuantum) qcg.deallocUnit(rhs.qreg);
			qr = null;
		}
		return valNewQ(rArray, qr);
	}

	void valVectorUncat(out Value lhs, out Value rhs, Expression itemTy, CReg lhsLen, CReg rhsLen, CReg totLen, Value val) {
		CReg lhsC = null, rhsC = null;
		if(typeHasClassical(itemTy)) {
			lhsC = ccg.boxSlice(ctypeSilqTuple, totLen, val.creg, ctx.intZero, lhsLen);
			rhsC = ccg.boxSlice(ctypeSilqTuple, totLen, val.creg, lhsLen, totLen);
		}

		CReg lhsQt, rhsQt;
		if(typeHasQuantum(itemTy) && val.hasQuantum) {
			lhsQt = getVectorQType(itemTy, lhsLen, lhsC);
			rhsQt = getVectorQType(itemTy, rhsLen, rhsC);
		} else {
			lhsQt = ctx.qtUnit;
			rhsQt = ctx.qtUnit;
		}
		lhs = valNewQt(lhsC, lhsQt);
		rhs = valNewQt(rhsC, rhsQt);
		if(typeHasQuantum(itemTy) && val.hasQuantum) {
			qcg.writeQOp(opUncat, [lhs.qreg, rhs.qreg], [lhsLen, lhsQt, rhsLen, rhsQt], [], [val.qreg]);
		}
	}

	Value valPack(Expression[] types, Value[] rhs) {
		assert(types.length == rhs.length);
		auto qtypes = iota(types.length).map!(i => getQType(types[i], rhs[i])).array;
		CReg clhs = ccg.boxPack(ctypeSilqTuple, rhs.map!(r => r.creg).array);
		QReg qr = null;
		if(qtypes.all!(qt => qt is ctx.qtUnit)) {
			foreach(v; rhs) {
				if(v.hasQuantum) qcg.deallocUnit(v.qreg);
			}
		} else {
			qr = qcg.pack(qtypes, rhs.map!(r => r.qreg).array);
		}
		return valNewQ(clhs, qr);
	}

	Value[] valUnpack(Expression[] types, Value rhs) {
		size_t n = types.length;
		// `rhs.type` could be a vector
		auto res = new Value[n];

		for(size_t i = 0; i < n; i++) {
			CReg cres = null;
			if(typeHasClassical(types[i])) {
				cres = ccg.boxIndex(ctypeSilqTuple, n, rhs.creg, i);
			}
			res[i] = valNewQ(cres, types[i]);
		}

		if(res.any!(e => e.hasQuantum)) {
			auto qres = res.map!(e => e.qreg).array;
			auto qtypes = iota(n).map!(i => getQType(types[i], res[i])).array;
			qcg.writeQOp(opUnpack(res.length), qres, qtypes, [], [rhs.qreg]);
		} else if(rhs.hasQuantum) {
			qcg.deallocUnit(rhs.qreg);
			// assert(0, format("unpacking quantum value produced no quantum results; types: %s", types));
		}
		return cast(Value[]) res;
	}

	Value valVectorToArray(CReg n, Value v) {
		// Convert `a: T^n` into `T[]`
		return valNewQ(ccg.boxPack(ctypeSilqArray, [n, v.creg]), v.qreg);
	}

	Value valArrayToVector(ast_ty.Expression innerTy, ref CReg len, Value v) {
		len = ccg.getArrayLength(v.creg);
		auto creg = typeHasClassical(innerTy) ? ccg.getArrayItems(v.creg) : null;
		return valNewQ(creg, v.qreg);
	}

	void debugVar(ast_decl.Declaration d, Value v) {
		ast_decl.FunctionDef varFunc = d.scope_.getFunction();
		ast_decl.FunctionDef refFunc;
		for(auto sc = this; sc && !refFunc; sc = sc.parent)
			if(sc.nscope) refFunc = sc.nscope.getFunction();
		int capLevel = 0;
		bool found = false;
		for(ast_decl.FunctionDef curFunc = refFunc; curFunc; curFunc = curFunc.scope_ ? curFunc.scope_.getFunction() : null) {
			if(curFunc is varFunc) { found = true; break; }
			capLevel += 1;
		}
		if(!found) capLevel = 0;

		int param = -1;
		if(cast(ast_decl.Parameter) d) {
			auto fsc = cast(ast_scope.FunctionScope) d.scope_;
			assert(fsc);
			assert(fsc.fd is varFunc);
			foreach(i, p; varFunc.params) {
				if(p is d) param = cast(int) i;
			}
		}
		ccg.code.vars.put(IrVariable(d, v, ctx.curLoc.loc, capLevel, param));
	}

	void defineOuter(ast_decl.Declaration d, Value v) { // (the part of a version from outside, see `genSplit`)
		v.setName(d.name);
		vars[d.getId] = Variable(d, v);
		debugVar(d, v);
	}

	void defineVar(ast_decl.Declaration d, Value v) {
		v.setName(d.name);
		auto name = d.getId;
		assert(!nscope || d.scope_ is nscope, format("Scope violation for %s", name.str));
		auto p = vars.getPtr(name);
		assert(!p || p.value is null, format("Duplicate definition: %s", name.str));
		vars[name] = Variable(d, v);
		debugVar(d, v);
	}

	Value defineParam(ast_decl.Parameter d) {
		auto v = valNewQ(typeForDecl(d));
		defineVar(d, v);
		return v;
	}

	Value defineCapture(ast_decl.Declaration d) {
		auto v = valNewQ(typeForDecl(d));
		v.setName(d.name);
		auto name = d.getId;
		auto p = vars.getPtr(name);
		assert(!p || p.value is null, format("Duplicate definition: %s", name.str));
		vars[name] = Variable(d, v);
		debugVar(d, v);
		return v;
	}

	Value getVar(ast_decl.Declaration decl, bool isDup, bool strictDecl = true) {
		assert(decl);
		auto name = decl.getId;
		Value v;
		auto p = vars.getPtr(name);
		bool copy = false;
		if(!isDup) {
			if(!p && (nscope is null || scopeFree)) {
				for(auto sc = parent; sc && !p; sc = sc.parent) {
					p = sc.vars.getPtr(name);
					if(p) {
						assert(sc.ccg.code is this.ccg.code || !typeHasQuantum(typeForDecl(decl)), format("Variable %s used in subfunction has quantum component", name.str));
						copy = qcg.inType && !sc.qcg.inType; // (the code of a type recomputes values that the code outside of types consumes, e.g., the moved capture `N` of the closure in `uint[(λ(){ return move(N); })()]`)
					}
				}
			}
			if(!p) {
				for(auto sc = parent; sc; sc = sc.parent) {
					assert(name !in sc.vars, format("Variable %s not split from parent scope", name.str));
				}
				assert(0, format("Variable %s not available at moved use", name.str));
			}
		} else {
			auto cur = this;
			while(!p) {
				assert(cur.parent, format("Variable %s not available at const use", name.str));
				cur = cur.parent;
				p = cur.vars.getPtr(name);
			}
			assert(cur.ccg.code is this.ccg.code || !typeHasQuantum(typeForDecl(decl)), format("Variable %s used in subfunction has quantum component", name.str));
		}
		assert(p.value, format("Variable %s used after being consumed", name.str));
		if(!isDup && p.carried.length) splitCarried(*p);
		v = p.value;
		if (p.decl !is decl && isDup) {
			for(auto d = decl.promotedFrom; d; d = d.promotedFrom) { // TODO: is there a better way to do this?
				if(d is p.decl) {
					assert(!p.borrowed, format("Variable %s promoted while borrowed", name.str));
					auto prev = cast(ast_decl.VarDecl) p.decl, new_ = cast(ast_decl.VarDecl) decl;
					assert(prev && new_);
					auto conv = ast_conv.typeExplicitConversion!true(prev.vtype, new_.vtype, ast_exp.TypeAnnotationType.annotation);
					assert(!!conv);
					v = genConvert(conv, v);
					v.setName(decl.name);
					*p = Variable(decl, v);
					debugVar(decl, v);
					return valDup(v);
				}
			}
		}
		if(isDup || copy) {
			v = valDup(v);
		} else {
			if(p.borrowed) {
				assert(onAbortingPath(name), format("Variable %s consumed while borrowed", name.str));
				v = valDup(v); // (on a path that aborts under quantum control, which does not need the value: a copy, which it deallocates where it aborts, see `genSplit`)
			}
			p.value = null;
			p.borrowed = false;
		}
		if (p.decl !is decl) {
			// (a const use may find a split of the declaration, or a merge of such splits, e.g., in a type that mentions the version from before an `if` statement; or an earlier version with the same value, e.g., in the return type of a function, the merge after an `if` whose branch that changes the variable aborts, `m` in `!𝔹^m` for `if m>0 { m+=1; assert(false); } return vector(m,1:!𝔹);`)
			assert(!strictDecl || (isDup && (p.decl.isSplitFrom(decl) || p.decl.isDerivedFrom(decl) || decl.isDerivedFrom(p.decl) && decl.canonicalSource is p.decl.canonicalSource)) || ((nscope is null || scopeFree) && p.decl.canonicalSource is decl.canonicalSource), format("Variable %s declaration mismatch at %s use; found %s, expected %s\n", name.str, isDup ? "const" : "moved", p.decl.loc, decl.loc));
			assert(typeForDecl(p.decl) == typeForDecl(decl), "Split const decl changed type");
		}
		return v;
	}

	Borrow *defineBorrow(ast_decl.Identifier id, Index[] indices) {
		auto vd = cast(ast_decl.VarDecl) id.meaning;
		assert(vd);
		assert(bscope);
		assert(!bscope.isItrans);

		assert(id.id !in bscope.borrows);
		bscope.borrows[id.id] = Borrow(vd, indices);
		auto b = bscope.borrows.getPtr(id.id);
		assert(b);
		return b;
	}

	Value getBorrow(ast_exp.Identifier id, ref Borrow b) {
		auto vd = cast(ast_decl.VarDecl) id.meaning;
		assert(vd);
		Value v = getVar(vd, false);

		assert(bscope);
		assert(bscope.isItrans);
		auto p = bscope.borrows.getPtr(id.id);
		assert(p);
		b = *p;
		bscope.borrows.remove(id.id);
		return v;
	}

	Value getRawVar(Id name) {
		auto cur = this;
		auto p = vars.getPtr(name);
		while(!p) {
			cur = cur.parent;
			assert(cur, format("Variable %s not available at const use", name.str));
			p = cur.vars.getPtr(name);
		}
		Value v = p.value;
		assert(v, format("Variable %s used after being consumed", name.str));
		return valDup(v);
	}

	CReg[] defineTypeCalls(FunctionInfo fi) { // (the parameters of the code of the function `fi` for the values of `FunctionInfo.typeCalls`)
		return fi.typeCalls.map!((ei) {
			auto r = new CReg();
			cachedCalls[ei] = TypeCall(r, true);
			return r;
		}).array;
	}

	Value getFunc(ast_decl.FunctionDef fd, bool isDup, ast_exp.Identifier[] recaptures) {
		auto fi = ctx.getFunctionInfo(fd);
		Value[] makeCaptures(CapInfo[] info, out CReg[] qtypes) {
			auto caps = new Value[info.length];
			qtypes = new CReg[info.length];
			auto made = new bool[info.length];
			bool reads(size_t j, size_t i) { // (whether the type of capture `j` reads capture `i`)
				foreach(id; ast_ty.freeIdentifiers(typeForDecl(info[j].innerDecl))) if(id.meaning && (id.meaning is info[i].outerDecl || id.meaning is info[i].innerDecl)) return true;
				return false;
			}
			bool readsCapture(size_t j) {
				foreach(i; 0 .. info.length) if(i != j && reads(j, i)) return true;
				return false;
			}
			bool readLater(size_t i) { // (by the type of a capture that is not made yet, e.g., `n` for `x:𝔹^n` where the closure consumes both: that one comes first)
				foreach(j; 0 .. info.length) if(j != i && !made[j] && reads(j, i)) return true;
				return false;
			}
			void make(size_t i) {
				auto cap = info[i];
				bool keep = isDup || cap.innerDecl is cap.outerDecl;
				bool strict = true;
				ast_decl.Declaration outer = cap.outerDecl;
				if (recaptures) {
					strict = false;
					foreach(id; recaptures) if(id.meaning && id.meaning.name.id == outer.name.id) {
						outer = id.meaning; // (the current version, see `ast.semantic_.captureChanged`)
						if(!id.constLookup) keep = id.implicitDup; // (see `ast.scope_.CapturingScope.addCapture`)
						break;
					}
				}
				Value v;
				if(auto comp = cast(ast_decl.ComponentCaptureDecl) cap.outerDecl) {
					if(holdsComponent(comp)) v = getVar(comp, true); // (enclosing closures read it from their contexts)
					else { // (the function of the aggregate computes it, e.g., `x[1]` for `λ()⇒dup(x[1])` in `with t:=H(x[0]) { … }`, see `ast.semantic_.captureComponent`)
						auto prev = borrowSliced;
						borrowSliced = true;
						scope(exit) borrowSliced = prev;
						v = genExpr(comp.access);
					}
				} else v = getVar(outer, keep, strict);
				auto from = typeForDecl(outer), to = typeForDecl(cap.innerDecl);
				if(!cast(ast_decl.ComponentCaptureDecl) cap.outerDecl && from != to) { // (a capture that the function changes, which starts with the types of all of its values)
					auto conv = ast_conv.typeExplicitConversion!true(from, to, ast_exp.TypeAnnotationType.annotation);
					assert(!!conv, format("Cannot convert capture %s from %s to %s", outer.name, from, to));
					v = genConvert(conv, v);
				} else v = genSubtype(v, to, to);
				caps[i] = v;
				if(v.hasQuantum && readsCapture(i)) qtypes[i] = getQType(typeForDecl(cap.innerDecl), v); // (while the captures that it reads are available)
				made[i] = true;
			}
			for(bool progress = true; progress; ) {
				progress = false;
				foreach(i; 0 .. info.length) if(!made[i] && !readLater(i)) { make(i); progress = true; }
			}
			foreach(i; 0 .. info.length) if(!made[i]) make(i);
			return caps;
		}
		CReg[] constQTypes, movedQTypes;
		auto constCaptures = makeCaptures(fi.constCaptures, constQTypes);
		auto movedCaptures = makeCaptures(fi.movedCaptures, movedQTypes);
		return Value.newFunction(this, fi, constCaptures, movedCaptures, constQTypes, movedQTypes, fi.typeCalls.map!(ei => typeCall(ei)).array);
	}

	void checkEmpty(bool isAbort) {
		foreach(name, ref var; vars) {
			if(!var.value) continue;
			if(var.borrowed) { // (an enclosing writer keeps it, see `genSplit`)
				var.value = null;
				var.borrowed = false;
				continue;
			}
			if(!var.value.hasQuantum) continue;
			assert(isAbort, format("variable %s not consumed", name.str));
			if(var.carried.length) splitCarried(var);
			qcg.deallocError(var.value.qreg);
			var.value = null;
		}
	}

	void deallocErrorQuantumRet(CondRet retCond, RetValue retValue) {
		if(!retCond.condQ) return;
		auto w = retCond.condC ? withCond(nscope, CondAny(retCond.condC.invert())) : this;
		w.withCond(w.nscope, CondAny(retCond.condQ)).valDeallocError(retValue.quantumRet);
		w.qcg.deallocError(retCond.condQ.reg);
	}

	void deallocErrorResult(Result r) {
		if(r.isConditionalReturn) {
			auto sc = r.retCond.invert().addToScope(nscope, this);
			sc.vars = vars;
			sc.checkEmpty(true);
			if(r.retCond.condC) withCond(nscope, CondAny(r.retCond.condC)).valDeallocError(r.retValue.classicalRet);
			deallocErrorQuantumRet(r.retCond, r.retValue);
			return;
		}
		checkEmpty(true);
		if(r.isReturn) valDeallocError(r.retValue.classicalRet);
	}

	Value valError(CReg cr, Expression ty) {
		QReg qr;
		if(typeHasQuantum(ty)) qr = qcg.allocError();
		if(!typeHasClassical(ty)) cr = null;
		return valNewQ(cr, qr);
	}

	Value valAbort(Expression ty) {
		auto r = new CReg();
		ccg.writeCOp(opAbort, [r], []);
		return valError(r, ty);
	}

	CondAny genCond(Expression e) {
		CondAny cond;
		auto ty = structureOf(e.type); // (the value of a type variable, e.g., `B` after `B:=dup(B)`)
		auto conditional = !!ast_exp.conditionalType(ty);
		if(conditional) ty = ast_exp.operandType(ty); // (e.g., `𝔹` for `if x then 𝔹 else !𝔹`)
		auto c = conditional ? genSubtype(genExpr(e), e.type, ty) : genNoopConvert(genExpr(e), e.type, ty); // (a type variable of a wider kind has both parts, e.g., `V` after `V:=𝔹 as *`)
		if(ty is ast_ty.Bool(true)) {
			assert(c.creg);
			return CondAny(c.creg);
		} else if(ty is ast_ty.Bool(false)) {
			assert(!c.creg);
			return CondAny(c.qreg);
		} else {
			assert(0, format("bad boolean type: %s", e.type));
		}
	}

	void genSplit(CondAny cond, ref ScopeWriter if0, ast_scope.NestedScope sc0, ref ScopeWriter if1, ast_scope.NestedScope sc1) {
		if(!sc0 && !sc1) {
			if0 = withCond(null, cond.invert());
			if1 = withCond(null, cond);
			return;
		}

		assert(sc0);
		assert(!nscope || sc0.parent is nscope || cast(ast_scope.TypeScope)sc0);
		assert(sc1);
		assert(!nscope || sc1.parent is nscope || cast(ast_scope.TypeScope)sc1);

		if0 = withCond(sc0, cond.invert());
		if1 = withCond(sc1, cond);

		struct Triple {
			ast_decl.Declaration outer, d0, d1;
		}
		IdMap!Triple splitVars;
		foreach(decl; sc1.splitVars) {
			assert(decl.scope_ is sc1);
			auto outer = decl.splitFrom;
			assert(outer.scope_ is nscope);
			splitVars[outer.getId] = Triple(outer, null, decl);
		}
		static bool continuesOther(ast_scope.NestedScope sc) { auto bs = cast(ast_scope.BlockScope) sc; return bs && bs.returningBeforeContinuation; } // (a branch that aborts, where the code after the conditional continues the other one, which may split variables that it only reads, e.g., to forget them there, see `ast.scope_.Scope.closeUnreachable`: it gets their parts as the outer versions, and deallocates them where it aborts)
		foreach(decl; sc0.splitVars) {
			assert(decl.scope_ is sc0);
			auto id = decl.splitFrom.getId;
			Triple* t = splitVars.getPtr(id);
			if(!t && continuesOther(sc1)) { splitVars[id] = Triple(decl.splitFrom, decl, null); continue; }
			assert(t, format("Split variable %s missing in if-true", id.str));
			assert(decl.splitFrom is t.outer, format("Split variable %s splitFrom scope mismatch", id));
			t.d0 = decl;
		}

		Triple[] triples;
		foreach(id, t; splitVars) {
			assert(t.d0 || continuesOther(sc0), format("Split variable %s missing in if-false", id));
			triples ~= t;
		}
		auto bs0 = cast(ast_scope.BlockScope) sc0, bs1 = cast(ast_scope.BlockScope) sc1;
		bool passes(ast_decl.Declaration outer) { // (under quantum control, where no branch returns: a variable whose versions all branches that do not diverge keep and merge, which only paths that abort consume, is not split, as those paths do not need its value, see `getVar`, and the version after the conditional keeps the value of the version from before it, see `keepLent`; the analysis keeps the dependencies on it, see `ast.scope_.Scope.passesThrough`)
			if(!bs0 || !bs1 || !ast_scope.Scope.passesThrough(bs1) || outer.getId !in (bs1.diverges ? bs0 : bs1).keptValues) return false; // (the merge records them for the branches that do not diverge)
			foreach(bs; [bs0, bs1]) if(!bs.diverges && !bs.mergedVars.any!(d => d.mergedInto && d.mergedInto.getId == outer.getId)) return false; // (not one that a branch forgets at its end)
			auto p = vars.getPtr(outer.getId);
			return p && p.value && p.value.hasQuantum && !p.carried.length && p.decl is outer;
		}
		foreach(t; splitOrder(triples.map!(t => t.outer).array, sc0, sc1).map!(i => triples[i])) {
			auto id = t.outer.getId;
			auto d1 = t.d1;
			auto d0 = t.d0;
			auto vtype = typeForDecl(t.outer);
			assert(!d1 || typeForDecl(d1) == vtype, format("Split variable %s changed type in if-true", id));
			assert(!d0 || typeForDecl(d0) == vtype, format("Split variable %s changed type in if-false", id));
			if(passes(t.outer)) {
				auto v = vars[id].value;
				void lend(ScopeWriter w, ast_decl.Declaration d) {
					w.vars[d.getId] = Variable(d, v, null, true);
					w.debugVar(d, v);
				}
				lend(if1, d1 ? d1 : t.outer);
				lend(if0, d0 ? d0 : t.outer);
				continue;
			}
			auto v = getVar(t.outer, false);
			Value v0, v1;
			if(!funcSplit(cond, v0, v1, v, if0, if1)) valSplit(cond, v0, v1, v);
			if(d1) if1.defineVar(d1, v1);
			else if1.defineOuter(t.outer, v1);
			if(d0) if0.defineVar(d0, v0);
			else if0.defineOuter(t.outer, v0);
		}
	}

	static size_t[] splitOrder(ast_decl.Declaration[] outers, ast_scope.NestedScope[] scopes...) { // (a variable whose version in a branch is uncomputed at the split is split before the variables that its dependency there mentions, which its recomputation reads)
		auto before = new size_t[][](outers.length);
		foreach(sc; scopes) foreach(f; sc.dependenciesAtSplit()) {
			if(f[1].isTop) continue;
			ptrdiff_t index(ast_decl.Declaration d) { return outers.countUntil!(u => u is d || u.isSplitFrom(d) || d.isSplitFrom(u)); } // (also an earlier version, from before the variable was split into the enclosing blocks)
			auto i = index(f[0]);
			if(i < 0) continue;
			foreach(d; f[1].dependencies) {
				auto j = index(d);
				if(j >= 0 && j != i) before[j] ~= i;
			}
		}
		size_t[] order;
		auto visited = new bool[](outers.length);
		void visit(size_t i) {
			if(visited[i]) return;
			visited[i] = true;
			foreach(j; before[i]) visit(j);
			order ~= i;
		}
		foreach(i; 0 .. outers.length) visit(i);
		return order;
	}

	static void addMergedVersion(ref IdMap!Expression subst, ast_decl.Declaration decl) { // (the merged types in terms of the versions of the variables in a branch, in which the conversions are generated)
		auto outer = decl.mergedInto;
		if(!outer || outer.getId in subst) return;
		auto nid = new ast_exp.Identifier(decl.getId);
		nid.meaning = decl;
		nid.scope_ = decl.scope_;
		nid.loc = decl.loc;
		nid.type = typeForDecl(decl);
		nid.constLookup = true;
		nid.setSemCompleted();
		subst[outer.getId] = nid;
	}

	static size_t[] mergeOrder(ast_decl.Declaration[] outers, Expression[][] types) { // (a variable is merged before the variables that its types mention, while their versions are available)
		bool mentions(size_t t, size_t u) {
			foreach(ty; types[t])
				if(ty) foreach(fid; ast_ty.freeIdentifiers(ty))
					if(fid.meaning && fid.meaning.getId == outers[u].getId) return true;
			return false;
		}
		size_t[] order, rest = iota(outers.length).array;
		while(rest.length) {
			auto i = rest.countUntil!(t => !rest.any!(u => outers[u] !is outers[t] && mentions(u, t)));
			if(i < 0) i = 0;
			order ~= rest[i];
			rest = rest[0 .. i] ~ rest[i + 1 .. $];
		}
		return order;
	}

	ast_decl.Declaration[] genEagerMerges(CondAny cond, ScopeWriter if0, ScopeWriter if1, size_t i1, size_t i2, size_t i3, Result result0 = Result.passes(), Result result1 = Result.passes()) { // (of the variables whose values merged after them depend on them instead of their versions in the branches, see `eagerIds` in `Scope.merge`: they are merged first, and the reads of those versions read the merged versions instead, see `interleaveBranches`; also where a branch aborts on some of its paths, e.g., `x` for `if c { x:=H(x); if n>4 { assert(false); } t:=dup(x); } else { t:=dup(x); } forget(t);`: the merged version exists on all paths, and is split by the condition of the paths that abort where it is consumed, see `carry`)
		auto bs0 = cast(ast_scope.BlockScope) if0.nscope, bs1 = cast(ast_scope.BlockScope) if1.nscope;
		if(!bs0 || !bs1 || !bs0.eagerMerges.length && !bs1.eagerMerges.length) return null;
		ast_decl.Declaration[] outers;
		static ast_decl.Declaration versionIn(ast_scope.NestedScope sc, ast_decl.Declaration outer) {
			foreach(d; sc.mergedVars) if(d.mergedInto is outer) return d;
			return null;
		}
		foreach(d; chain(bs1.eagerMerges, bs0.eagerMerges)) if(!outers.canFind(d) && (versionIn(bs0, d) || versionIn(bs1, d))) outers ~= d; // (not those that both branches forget, as no later code uses them)
		if(!outers.length) return null;
		static QReg part(ScopeWriter w, ast_decl.Declaration d) {
			auto p = d ? w.vars.getPtr(d.getId) : null;
			return p && p.value ? p.value._qreg : null;
		}
		static Value wholeVar(ScopeWriter w, ast_decl.Declaration d, Result result) { // (the value of the version of a branch on all of its paths)
			if(!result.isConditionalReturn) return w.getVar(d, false);
			assert(!result.retCond.condQ, "eager merge after a return under quantum control");
			auto p = w.vars.getPtr(d.getId);
			if(p.carried.length && p.carried[0].at.sameGuard(w)) { // (the paths that abort did not split it)
				p.carried = null;
				return w.getVar(d, false);
			}
			return w.valRemoveCond(CondAny(result.retCond.condC.invert()), w.getVar(d, false)); // (an error value on the paths that abort, which consumed it or did not define it)
		}
		QReg[2][] parts;
		QReg[] merged;
		foreach(outer; outers) {
			auto d0 = versionIn(bs0, outer), d1 = versionIn(bs1, outer);
			assert(d0 && d1, format("Merged variable %s missing in a branch", outer.getId));
			QReg[2] ps = [part(if0, d0), part(if1, d1)];
			parts ~= ps;
			if(keepLent(outer, if0.vars.getPtr(d0.getId), if1.vars.getPtr(d1.getId))) {
				merged ~= vars[outer.getId].value._qreg;
				continue;
			}
			auto ty = typeForDecl(outer);
			auto r1 = if1.genSubtype(wholeVar(if1, d1, result1), typeForDecl(d1), ty, null, bs1);
			auto r0 = if0.genSubtype(wholeVar(if0, d0, result0), typeForDecl(d0), ty, null, bs0);
			auto val = valMerge(cond, r0, r1);
			defineVar(outer, val);
			merged ~= val._qreg;
		}
		auto code = ccg.code.code[];
		foreach(b, rg; [[i2, i3], [i1, i2]]) {
			if(!(b ? bs1 : bs0).readsMerged) continue;
			MapX!(QReg, Unit) feeds; // (the registers that the merged versions of the branch are computed from: only those computations read the merged versions, the others read the versions of the branch, e.g., the values that the branch forgets)
			foreach(d; (b ? bs1 : bs0).mergedVars) if(auto r = part(b ? if1 : if0, d)) feeds[r] = unit;
			auto routes = AbortRoutes(code, rg[0], rg[1]);
			auto versions = parts.map!(ps => routes.versions(ps[b])).array;
			MapX!(QReg, Unit) later; // (the registers whose computations come after the merges, as they read the merged versions: the statements that use them come after the merges as well, so that they and the values that they read are also computed from the merged versions, e.g., the inverse of the transformation for `with { t:=f(z); } do { if t { y:=X(y); } }`, which reads `z` again)
			auto isLater = new bool[](rg[1] - rg[0]); // (the statements that come after the merges)
			MapX!(QReg, size_t) producers, consumers; // (in the branch)
			foreach(k; rg[0] .. rg[1]) {
				foreach(r; code[k].qRet) if(r) producers[r] = k;
				foreach(r; code[k].qiArgs) if(r) consumers[r] = k;
			}
			bool changed;
			static QReg[] inputs(ref IrStatement s) { return s.qcArgs ~ s.qiArgs ~ s.condQ.map!(c => c.reg).array; }
			void results(size_t k) {
				if(!isLater[k - rg[0]]) {
					isLater[k - rg[0]] = true;
					changed = true;
				}
				foreach(r; code[k].qRet) if(r && r !in later) {
					later[r] = unit;
					changed = true;
				}
			}
			void operands(size_t k) {
				foreach(r; inputs(code[k])) if(r && r !in feeds) {
					feeds[r] = unit;
					changed = true;
				}
				bool readsMerged = false;
				foreach(j, rs; versions) { // (reads of the versions of the branches after their last changes)
					if(!reads(code[k], rs)) continue;
					readInstead(code[k], rs, merged[j]);
					readsMerged = true;
				}
				if(readsMerged) results(k);
			}
			do {
				changed = false;
				foreach_reverse(k; rg[0] .. rg[1]) if(code[k].qRet.any!(r => r && r in feeds)) operands(k);
				foreach(k; rg[0] .. rg[1]) {
					if(!inputs(code[k]).any!(r => r && r in later)) continue;
					operands(k);
					results(k);
				}
				MapX!(QReg, Unit) usedLater;
				foreach(k; rg[0] .. rg[1]) if(isLater[k - rg[0]]) foreach(r; inputs(code[k])) if(r) usedLater[r] = unit;
				foreach(k; rg[0] .. rg[1]) { // (the uncomputations that come after the merges: what consumes the registers that they need comes after them, e.g., the split of `z` for `if q { x:=H(x); if x { z:=X(z); } } else { if z { if x { y:=X(y); } } if x { z:=X(z); } }`, where the branches forget `z`)
					if(code[k].op != opForget) continue;
					auto v = code[k].qiArgs[0];
					if(!v || v !in later && v !in usedLater) continue;
					MapX!(QReg, Unit) needed; // (what the uncomputation computes `v` from: the registers that still exist there)
					for(auto todo = [v]; todo.length;) {
						auto p = producers.get(todo[$ - 1], size_t.max);
						todo = todo[0 .. $ - 1];
						if(p == size_t.max) continue;
						foreach(x; inputs(code[p])) {
							if(!x || x in needed) continue;
							needed[x] = unit;
							auto c = consumers.get(x, size_t.max);
							if(c == size_t.max) continue;
							if(c <= k) todo ~= x; // (computed again as well)
							else if(!isLater[c - rg[0]]) {
								operands(c);
								results(c);
							}
						}
					}
				}
			} while(changed);
		}
		return outers;
	}

	static bool reads(ref IrStatement s, QReg[] rs) { return s.qcArgs.any!(a => a && rs.canFind(a)) || s.condQ.any!(c => c.reg && rs.canFind(c.reg)); }
	static void readInstead(ref IrStatement s, QReg[] rs, QReg r) {
		s.qcArgs = s.qcArgs.dup;
		foreach(ref a; s.qcArgs) if(a && rs.canFind(a)) a = r;
		s.condQ = s.condQ.dup;
		foreach(ref c; s.condQ) if(c.reg && rs.canFind(c.reg)) c.reg = r;
	}

	MapX!(Id, Variable) genWholeVars(CondAny cond, Result result, ScopeWriter branch, size_t from, size_t to) { // (where the code after a conditional continues only `branch`, which aborts on some of its paths: the variables whose last versions in the branch the values of others are computed from, e.g., `x` for `if c { assert(false); } else { if !d { assert(false); } x:=H(x); t:=dup(x); }`. As for `genEagerMerges`, the uncomputations of those values after the conditional, e.g., of `t`, recompute them from the versions that the code after it reads: they exist on all paths, with error values on the ones that abort, and are split by the condition of these paths only where they are consumed, see `carry`)
		MapX!(Id, Variable) wholes;
		auto code = ccg.code.code[];
		MapX!(QReg, Unit) feeds; // (the registers that the values of the variables of the branch are computed from)
		foreach(name, ref var; branch.vars) if(var.value && var.value.hasQuantum) feeds[var.value._qreg] = unit;
		size_t[] computations;
		foreach_reverse(k; from .. to) {
			if(!code[k].qRet.any!(r => r && r in feeds)) continue;
			computations ~= k;
			foreach(r; chain(code[k].qcArgs, code[k].qiArgs)) if(r) feeds[r] = unit;
			foreach(c; code[k].condQ) if(c.reg) feeds[c.reg] = unit;
		}
		auto routes = AbortRoutes(code, from, to);
		bool[] requiredFor(QReg r) { // (the statements of the branch that have to come before the version of a variable on all paths, whose last register is `r`: those that compute it, and the conditions of the paths that abort)
			MapX!(QReg, size_t) qprod;
			MapX!(CReg, size_t) cprod;
			foreach(k; from .. to) {
				foreach(x; code[k].qRet) if(x) qprod[x] = k;
				foreach(x; code[k].cRet) if(x) cprod[x] = k;
			}
			auto required = new bool[](to - from);
			size_t[] todo;
			void q(QReg x) { if(x && x in qprod) todo ~= qprod[x]; }
			void c(CReg x) { if(x && x in cprod) todo ~= cprod[x]; }
			q(r);
			c(result.retCond.condC.reg);
			while(todo.length) {
				auto k = todo[$ - 1];
				todo = todo[0 .. $ - 1];
				if(required[k - from]) continue;
				required[k - from] = true;
				foreach(x; chain(code[k].qcArgs, code[k].qiArgs)) q(x);
				foreach(x; code[k].condQ) q(x.reg);
				foreach(x; code[k].cArgs) c(x);
				foreach(x; code[k].condC) c(x.reg);
			}
			return required;
		}
		foreach(name, ref var; branch.vars) {
			if(!var.value || !var.value.hasQuantum || !var.value._qreg || var.borrowed) continue;
			auto rs = routes.versions(var.value._qreg);
			auto readers = computations.filter!(k => reads(code[k], rs)).array;
			if(!readers.length) continue;
			auto required = requiredFor(var.value._qreg);
			if(readers.any!(k => required[k - from])) continue;
			Value v = var.value;
			if(var.carried.length && var.carried[0].at.sameGuard(branch)) var.carried = null; // (the paths that abort did not split it)
			else {
				if(var.carried.length) splitCarried(var);
				v = branch.valRemoveCond(CondAny(result.retCond.condC.invert()), var.value);
			}
			auto w = withCond(nscope, cond.invert());
			auto whole = valMerge(cond, Value.newReg(null, w.qcg.allocError()), v);
			code = ccg.code.code[];
			foreach(k; readers) readInstead(code[k], rs, whole._qreg);
			wholes[name] = Variable(var.decl, whole);
			var.value = null;
		}
		return wholes;
	}

	Value genWitness(ast_decl.VarDecl witness, Expression value) { // (the value of a witness of a merge in this branch, with the type of the witness, e.g., `!ℕ` for the static witness `1:!𝔹`, see `ast.scope_.Scope.mergeWitnesses`)
		return genSubtype(genExpr(value), value.type, witness.vtype);
	}

	bool keepLent(ast_decl.Declaration outer, Variable*[] versions...) { // (the merged version of a variable that the conditional did not split has the value of the version from before it, see `genSplit`)
		auto lent = versions.filter!(p => p && p.value && p.borrowed).array;
		if(!lent.length) return false;
		assert(lent.length == versions.length, format("Variable %s lent to some branches only", outer.getId.str));
		auto p = vars.getPtr(outer.getId);
		assert(p && p.value is lent[0].value, format("Lent variable %s not kept", outer.getId.str));
		p.decl = outer;
		debugVar(outer, p.value);
		foreach(q; lent) {
			q.value = null;
			q.borrowed = false;
		}
		return true;
	}

	void genMerge(CondAny cond, ScopeWriter if0, ScopeWriter if1, ast_decl.Declaration[] merged = null) {
		auto sc0 = if0.nscope;
		auto sc1 = if1.nscope;
		if0.splitAllCarried();
		if1.splitAllCarried();

		struct Triple {
			ast_decl.Declaration outer, d0, d1;
		}
		IdMap!Triple mergedVars;
		foreach(decl; sc1.mergedVars) {
			mergedVars[decl.mergedInto.getId] = Triple(decl.mergedInto, null, decl);
		}
		foreach(decl; sc0.mergedVars) {
			auto id = decl.mergedInto.getId;
			auto t = mergedVars.getPtr(id);
			assert(t, format("Merged variable %s missing in if-true", id));
			assert(decl.mergedInto is t.outer, format("Merged variable %s splitFrom mismatch", id));
			t.d0 = decl;
		}

		IdMap!Expression subst0, subst1;
		foreach(decl; sc1.mergedVars) addMergedVersion(subst1, decl);
		foreach(decl; sc0.mergedVars) addMergedVersion(subst0, decl);
		if(auto bs1 = cast(ast_scope.BlockScope) sc1) if(auto bs0 = cast(ast_scope.BlockScope) sc0) foreach(i, w; bs1.mergeWitnesses) { // (see `ast.scope_.Scope.mergeWitnesses`)
			auto w0 = bs0.mergeWitnesses[i];
			assert(w0[0] is w[0], "merge witnesses differ");
			subst1[w[0].getId] = w[1];
			subst0[w[0].getId] = w0[1];
			defineVar(w[0], valMerge(cond, if0.genWitness(w[0], w0[1]), if1.genWitness(w[0], w[1])));
		}
		Triple[] triples;
		foreach(id, t; mergedVars) {
			assert(t.d0, format("Merged variable %s missing in if-false", id));
			if(merged.canFind(t.outer)) continue; // (see `genEagerMerges`)
			triples ~= t;
		}
		auto order = mergeOrder(triples.map!(t => t.outer).array, triples.map!(t => [typeForDecl(t.outer), typeForDecl(t.d1), typeForDecl(t.d0)]).array).map!(i => triples[i]);
		foreach(t; order) {
			auto outer = t.outer;
			if(keepLent(outer, if0.vars.getPtr(t.d0.getId), if1.vars.getPtr(t.d1.getId))) continue;
			// TODO types as part of merge result?
			auto ty = typeForDecl(outer);
			auto ty1 = typeForDecl(t.d1), ty0 = typeForDecl(t.d0);
			auto mty1 = subst1.length ? ty.substitute(subst1) : ty, mty0 = subst0.length ? ty.substitute(subst0) : ty;
			auto r1 = if1.genSubtype(if1.getVar(t.d1, false), knownMergedType(ty1, mty1, sc1), mty1, null, sc1);
			auto r0 = if0.genSubtype(if0.getVar(t.d0, false), knownMergedType(ty0, mty0, sc0), mty0, null, sc0);
			auto val = valMerge(cond, r0, r1);
			defineVar(outer, val);
		}
	}

	static Expression knownMergedType(Expression ty, Expression merged, ast_scope.NestedScope branch) { // (the type of the version of a branch, or the merged type where only the known values of the locals of the branch make it that, e.g., `!𝔹^1` for `!𝔹^m` after `m:=0+1`, see `ast.semantic_.knownBranchType`, also in a closure, which `knownForm` does not resolve)
		if(ty == merged || !branch || ast_conv.typeExplicitConversion(ty, merged, ast_exp.TypeAnnotationType.annotation)) return ty;
		MapSX!(Id, Expression) subst;
		foreach(id; ast_ty.freeIdentifiers(ty)) {
			auto vd = cast(ast_decl.VarDecl) id.meaning;
			if(!vd || !vd.scope_ || !vd.scope_.isNestedIn(branch)) continue;
			if(auto kv = ast_decl.knownValueOf(vd)) subst[id.id] = kv;
		}
		if(!subst.length) return ty;
		auto k = ty.substitute(subst);
		if(k.isSemCompleted() && ast_exp.isEqual(k.eval(), merged, null)) return merged;
		return ty;
	}

	Value genCompoundValue(ast_exp.CompoundExp e, ast_exp.Expression fin, Expression ty, bool* aborted=null) {
		assert(e.blscope_ is null || e.blscope_ is nscope || nscope is null);
		assert(fin || e.s.length > 0);

		if(e.blscope_ && e.blscope_ is nscope && !scopeFree) {
			forgetUncomputedAtSplit();
			foreach(decl; e.blscope_.forgottenVarsOnEntry) {
				if(dropLent(decl, nscope.diverges)) continue;
				forgetVar(decl, getVar(decl, false));
			}
		}

		Expression[] stmts = e.s;
		if (!fin) {
			fin = stmts[$-1];
			stmts = stmts[0..$-1];
		}

		foreach(stmt; stmts) {
			Result r = genStmt(stmt);
			if(r.isAbort) {
				if(aborted) *aborted = true;
				pendingAbort = r.abortWitness; // (the remaining statements are not generated, e.g., the forgets after a last use)
				return valError(r.abortWitness, ty);
			}
			assert(!r.isReturn && !r.isConditionalReturn, "early return in compound expression");
		}
		auto outerAbort = pendingAbort;
		auto v = genExpr(fin);
		if(pendingAbort !is outerAbort) { // (a `let` within the final expression aborts: so does the compound, and the code after it does not merge or forget the variables of the compound that the statements of the `let` after the abort would consume, e.g., `t` in `let { t:=dup(a); } in (t,)[1]`, whose analysis forgets `t` in a `let` after the index)
			if(aborted) *aborted = true;
			valDeallocError(v);
			return valError(pendingAbort, ty);
		}
		if(ast_ty.isEmpty(fin.type) && pendingAbort is outerAbort && v.hasClassical) { // (the final expression does not complete, e.g., an index out of bounds, which aborts before it evaluates the indexed value: so does the compound, as a statement that aborts, see `implStmt(ReturnExp)`, and the code after it does not merge the variables that it does not consume, e.g., `x` in the first branch of `if c then (measure(x),)[1] else measure(x)`)
			if(aborted) *aborted = true;
			pendingAbort = v.creg;
			return valError(v.creg, ty);
		}
		auto r = genSubtypeOf(v, fin, ty);
		if(e.blscope_ && e.blscope_ is nscope && !scopeFree) {
			scope loc = PushLocation(ctx, locEnd(e.loc));
			foreach(decl; e.blscope_.forgottenVars) {
				if(ast_ty.readByMerge(decl)) continue; // (see `genCompoundStmt`)
				if(dropLent(decl, false)) continue;
				forgetVar(decl, getVar(decl, false));
			}
		}
		return r;
	}

	Value genExprAs(Expression e, Expression ty) {
		assert(ty, "genExprAs(_, null)");
		return genSubtypeOf(genExpr(e), e, ty);
	}

	Value genSubtypeOf(Value v, Expression e, Expression ty) { // (`v`, the value of `e`, as a value of type `ty`)
		try {
			return genSubtype(v, e.type, ty, e.type == ty ? null : ast_ty.statedType(e)); // (the witnesses of unions also from the type that the program states for `e`, as in the analysis)
		} catch(AssertError exc) {
			exc.msg = format("%s\nin conversion: %s -> %s", exc.msg, e.type, ty);
			throw exc;
		}
	}

	Value genExpr(Expression e) {
		assert(e, "genExpr(null)");
		if(consultCond) {
			if(auto v = condMemo ? condMemo.getPtr(e) : null) {
				auto vr = *v;
				condMemo.remove(e);
				return vr;
			}
			assert(e !in condShared, "shared nondeterministic condition subexpression was not evaluated at entry");
		}
		Value r;
		try {
			r = genValue(e);
		} catch(AssertError exc) {
			exc.msg = format("%s\nat %s, expression: %s", exc.msg, e.loc, e);
			throw exc;
		}
		if (ast_ty.isEmpty(e.type)) {
			assert(!r.hasQuantum || ast_sem.isBuiltInCall(cast(ast_exp.CallExp)e) == ast_sem.BuiltIn.qabort, "quantum component in diverging expression");
			assert(r.hasClassical || ast_sem.isBuiltInCall(cast(ast_exp.CallExp)e) == ast_sem.BuiltIn.qabort, "missing classical component in diverging expression");
		} else {
			assert(!r.hasClassical || typeHasClassical(e.type), format("got a classical component in value of type %s: %s", e.type, e));
			assert(!r.hasQuantum || typeHasQuantum(e.type), format("got a quantum component in value of type %s: %s <%s>", e.type, e, r));
		}
		if(recordCond && (e in condShared)) (*condMemo)[e] = valDup(r); // (with a quantum component for a read of a component that the branches change, see `IteExp.condKeptReads`)
		if(keptReads && r.hasQuantum) if(auto p = keptReads.getPtr(e)) *p = r; // (see `keepCondReads`)
		return r;
	}

	Value genValue(Expression e) {
		assert(e, "genValue(null)");
		scope loc = PushLocation(ctx, e.loc);
		return ast_exp.dispatchExp!((auto ref e){
			Value r = this.implExpr(e);
			assert(r);
			return r;
		})(e);
	}

	Value implExpr(ast_exp.Identifier e) {
		final switch(ast_sem.isBuiltIn(e)) {
			case ast_sem.BuiltIn.none:
				break;
			case ast_sem.BuiltIn.pi:
				return valNewC(ctx.floatPi);
			case ast_sem.BuiltIn.show:
			case ast_sem.BuiltIn.query:
			case ast_sem.BuiltIn.qabort:
			case ast_sem.BuiltIn.dummy:
			case ast_sem.BuiltIn.move:
				assert(0, "Built-in %s cannot be used as first-class value");
		}

		if(auto g = globalValue(e, null)) return g; // (without another evaluation of its initializer)
		if(auto init=e.getInitializer()) {
			if(!e.constLookup && !e.implicitDup && e.meaning)
				if(auto p = vars.getPtr(e.meaning.getId))
					if(p.decl is e.meaning) p.value = null; // (moved, e.g., a type assigned to another variable)
			if(auto g = globalValue(e, init)) return g;
			return genExprAs(init, e.type);
		}
		if(e.classical) {
			auto r = getSimpleRTTI(e);
			assert(r);
			return valNewC(r.packed);
		}

		auto decl = e.meaning;
		if(!decl) {
			assert(e.constLookup || e.implicitDup);
			return getRawVar(e.id);
		}

		auto dty = typeForDecl(decl);
		bool view = ast_sem.isArrayLengthView(e); // (a vector, see `valArrayToVector`)
		assert(e.type == dty || view, format("Different types: %s != %s", e.type, dty));

		bool isDup = e.constLookup || e.implicitDup;

		if(auto dd = cast(ast_decl.DatDecl) decl) {
			auto fd = dd.toFunctionDef();
			decl = fd;
		}

		if(auto fd = cast(ast_decl.FunctionDef) decl) {
			if(!fd.scope_.getFunction()) {
				// global function
				return getFunc(fd, true, null);
			}
			bool inOwnBody = false;
			for(auto w = this; w; w = w.parent)
				if(w.nscope && w.nscope.isNestedIn(fd.fscope_)) { inOwnBody = true; break; }
			if(inOwnBody) {
				// recursive closure
				assert(decl.getId !in vars, format("Recursive closure %s also visible as variable", decl));
				return getFunc(fd, isDup, e.recaptures);
			}
		}

		auto v = getVar(decl, isDup);
		if(ast_exp.conditionalTypes) v = genNoopConvert(v, dty, e.type); // (where the condition of a conditional type is known, the value has only the parts that it has there, see `ast.expression.withKnownKinds`)
		if(view) {
			CReg len;
			return valArrayToVector((cast(ast_ty.ArrayTy) dty).next, len, v);
		}
		return v;
	}

	Value globalValue(ast_exp.Identifier e, Expression init) { // (the value of the use `e` of a top-level variable whose initializer `init` is a table of constants, from the function that computes it, see `Writer.globals`: all uses call that function, instead of a copy of the code of the initializer for each of them, which is as long as the table; `null` for other variables, and without `init` for a variable that has no such function yet)
		if(e.classical || e.byRef || !e.meaning) return null;
		auto vd = cast(ast_decl.VarDecl) e.meaning;
		auto tsc = vd ? cast(ast_scope.TopScope) vd.scope_ : null;
		if(!tsc) return null;
		auto g = ctx.globals.getPtr(vd);
		if(!g) {
			if(!init) return null;
			string name = null;
			if(typeHasClassical(e.type) && !typeHasQuantum(e.type) && constantComponents(init) > MAX_UNROLL_LENGTH) {
				ast_decl.FunctionDef fd = null; // (for the scope in which the operators of the initializer are looked up, as for a copy of its code)
				for(auto sc = this; sc && !fd; sc = sc.parent) if(sc.nscope) fd = sc.nscope.getFunction();
				assert(fd, format("use of top-level variable %s outside of a function", vd.getName));
				auto sc = new ScopeWriter(fd, ctx);
				sc.ccg.constant = true;
				scope loc = PushLocation(ctx, vd.loc);
				auto v = sc.genExprAs(init, e.type);
				assert(v.hasClassical && !v.hasQuantum, format("quantum component in top-level constant %s", vd.getName));
				name = ctx.globalName(vd, tsc);
				MapSX!(Id,Expression) attrs;
				attrs[Id.s!"artificial"] = ast_exp.LiteralExp.makeBoolean(true);
				ctx.output.write(sc.ccg.code.finish(name, null, [v.creg], [], [], [], [], attrs));
			}
			ctx.globals[vd] = Writer.Global(name, e.type);
			g = ctx.globals.getPtr(vd);
		}
		if(!g.name || g.type != e.type) return null;
		return valNewC(ccg.funcApply(g.name, []));
	}

	Value constantNegation(Expression e, Expression operand) { // (the negation `e` of a literal of a classical integer type of fixed width in a table of constants, see `CCGen.constant`, as `__uminus_S` and `__uminus_U` compute it; `null` for other negations)
		if(!ccg.constant || e.type != operand.type) return null;
		auto intTy = ast_ty.isFixedIntTy(e.type);
		auto lit = cast(ast_exp.LiteralExp) operand;
		if(!intTy || !intTy.isClassical || !lit) return null;
		auto v = lit.asIntegerConstant();
		if(!v) return null;
		return valNewC(ccg.intWrap(intTy.isSigned, getNumericBits(intTy), ctx.literalInt(-v.get())));
	}

	Value implExpr(ast_exp.LambdaExp e) {
		return getFunc(e.fd, false, null); // (consumed captures are consumed also if the closure is borrowed, e.g., `(λ()⇒move(x))()`)
	}

	Value implExpr(ast_exp.VectorForExp e) {
		auto lowered = e.lowered ? e.lowered : ast_low.getLowering(e, semContext(e.constLookup));
		assert(lowered, format("Failed to lower expression: %s", e));
		return genExprAs(lowered, e.type);
	}

	Value implExpr(ast_exp.IndexExp e) {
		assert(!e.byRef && !e.replacements.length, "IndexExp(byRef=true) not in simple DefineExp");
		assert(e.e.constLookup || !typeHasQuantum(e.e.type), "Indexed value must be const"); // (a classical value can be consumed by each use, e.g., an argument that is substituted into a return type, see `Identifier.substituteImpl`)
		assert(e.a.constLookup || !typeHasQuantum(e.a.type), "Index must be const");

		if(ast_ty.isEmpty(e.type)) { // (an index out of bounds, which aborts before it evaluates the indexed value: so does the statement, which does not consume the variables that the indexed value would, e.g., `x` in `return (move(x),)[2]==3;`, see `pendingAbort`)
			auto r = valAbort(e.type);
			if(!pendingAbort) pendingAbort = r.creg;
			return r;
		}
		if(e.isClassical_ && ast_ty.isType(e)) {
			return implType(e);
		}
		if(auto comp = e.componentCapture) if(holdsComponent(comp)) return componentRead(comp, e.componentIndex, e.type);
		if(!typeHasQuantum(e.type)) {
			if(auto r = genIndexClassical(e)) return r;
		}

		Value v = null;
		if(auto id = cast(ast_exp.Identifier) e.e) v = borrowVar(id);
		if(auto oe = cast(ast_exp.OpenExp) e.e) // (the member of a variable, without a copy)
			if(auto id = cast(ast_exp.Identifier) oe.e)
				if(auto bv = borrowVar(id)) v = openValue(oe, bv);
		bool borrowed = !!v;
		if(!borrowed) v = genExpr(e.e);
		auto ty = structureOf(e.e.type); // (the structure of the value of a type variable)
		v = opened(v, e.e.type, ty, borrowed);
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			if(e.a.isConstant()) {
				if(borrowed) return indexTupleConst(v, tupTy.types, e.a, e.type);
				return recIndexTuple(valUnpack(tupTy.types, v), e.a, e.type);
			}
		}

		Index i = genIndex(e.a);
		Value r;
		r = implIndexDup(v, e.type, ty, i);
		if(!borrowed) valForget(v);
		i.forget(this);
		return r;
	}

	bool holdsComponent(ast_decl.ComponentCaptureDecl comp) { // (the context of the function holds the component capture, which the closure reads instead of the aggregate, see `ast.semantic_.captureComponent`)
		for(auto cur = this; cur; cur = cur.parent)
			if(auto p = cur.vars.getPtr(comp.getId)) return p.decl is comp;
		return false;
	}

	Value componentRead(ast_decl.ComponentCaptureDecl comp, Expression index, Expression ty) { // (a copy of the component capture, or of its component `index`, of type `ty`, as for the lookup that it stands for)
		if(!index) return getVar(comp, true);
		auto id = new ast_exp.Identifier(comp.getId);
		id.meaning = comp;
		id.type = typeForDecl(comp);
		id.constLookup = true;
		Value v = borrowVar(id);
		bool borrowed = !!v;
		if(!borrowed) v = getVar(comp, true);
		Index i = genIndex(index);
		auto r = implIndexDup(v, ty, structureOf(typeForDecl(comp)), i);
		if(!borrowed) valForget(v);
		i.forget(this);
		return r;
	}

	Value borrowVar(ast_exp.Identifier e) { // (the value of the variable of a `const` use that only reads it, without a copy, e.g., `a` in `a[i]`; `null` for other identifiers)
		if(!e.constLookup && !e.implicitDup || ast_sem.isBuiltIn(e) != ast_sem.BuiltIn.none || e.getInitializer() || e.classical) return null;
		auto decl = e.meaning;
		if(!decl || cast(ast_decl.DatDecl) decl || cast(ast_decl.FunctionDef) decl) return null;
		auto cur = this;
		auto p = vars.getPtr(decl.getId);
		while(!p && cur.parent) {
			cur = cur.parent;
			p = cur.vars.getPtr(decl.getId);
		}
		if(!p || !p.value || p.decl !is decl) return null; // (e.g., a promoted version, see `getVar`)
		if(cur.ccg.code !is ccg.code && typeHasQuantum(typeForDecl(decl))) return null;
		if(ast_sem.isArrayLengthView(e)) {
			CReg len;
			return valArrayToVector((cast(ast_ty.ArrayTy) typeForDecl(decl)).next, len, p.value);
		}
		return p.value;
	}

	Value genClassicalPart(Expression e) { // (the classical part of the value of `e`, without copies of the quantum parts of variables and of their components, e.g., for `a.length` or `a[i][1]` with `a:(𝔹×!ℕ)[]`)
		if(auto id = cast(ast_exp.Identifier) e) {
			if(auto v = borrowVar(id)) return valNewC(v.creg);
		}
		if(auto oe = cast(ast_exp.OpenExp) e) {
			if(auto id = cast(ast_exp.Identifier) oe.e)
				if(auto v = borrowVar(id)) return valNewC(openValue(oe, valNewC(v.creg)).creg);
		}
		if(auto ie = cast(ast_exp.IndexExp) e) {
			if(auto r = genIndexClassical(ie)) return r;
		}
		auto v = genExpr(e);
		valForget(v);
		return valNewC(v.creg);
	}

	Value genIndexClassical(ast_exp.IndexExp e) { // (the classical part of the value of `e`, see `genClassicalPart`; `null` if `e` has a quantum index or indexes another kind of value)
		if(e.byRef || e.replacements.length || ast_ty.isEmpty(e.type) || e.isClassical_ && ast_ty.isType(e) || e in condShared || typeHasQuantum(e.a.type)) return null;
		if(e.componentCapture && holdsComponent(e.componentCapture)) return null; // (read from the context, see `componentRead`)
		auto ty = structureOf(e.e.type);
		auto tupTy = cast(ast_ty.TupleTy) ty;
		auto vecTy = cast(ast_ty.VectorTy) ty;
		auto arrTy = cast(ast_ty.ArrayTy) ty;
		auto intTy = ast_ty.isFixedIntTy(ty);
		size_t k;
		if(tupTy) {
			if(!e.a.isConstant()) return null;
			auto lit = e.a.asIntegerConstant(true);
			if(!lit || lit.get() < 0 || lit.get() >= tupTy.types.length) return null;
			k = lit.get().to!size_t();
		} else if(vecTy) {
			if(e.type != vecTy.next) return null;
		} else if(arrTy) {
			if(e.type != arrTy.next) return null;
		} else if(!intTy || !intTy.isClassical) {
			return null;
		}
		scope loc = PushLocation(ctx, e.loc);
		auto c = genClassicalPart(e.e).creg;
		if(tupTy) return valNewC(typeHasClassical(tupTy.types[k]) ? ccg.boxIndex(ctypeSilqTuple, tupTy.types.length, c, k) : null);
		auto i = genIndex(e.a).creg;
		if(intTy) return implIndexDupCInt(valNewC(c), getNumericBits(intTy), i);
		auto itemTy = vecTy ? vecTy.next : arrTy.next;
		CReg len;
		if(vecTy) {
			len = getVectorLength(vecTy);
		} else {
			len = ccg.getArrayLength(c);
			c = typeHasClassical(itemTy) ? ccg.getArrayItems(c) : null;
		}
		ccg.checkLtInt(true, i, len);
		if(!typeHasClassical(itemTy)) return valNewC(null);
		if(c) return valNewC(ccg.boxIndex(ctypeSilqTuple, len, c, i));
		auto r = new CReg(); // (a vector of length zero: the check fails)
		ccg.writeCOp(opAbort, [r], []);
		return valNewC(r);
	}

	Value indexTupleConst(Value v, Expression[] types, Expression ie, Expression ty) {
		auto lit = ie.asIntegerConstant(true);
		if(!lit && ast_ty.mentionsNegative(ie)) return valAbort(ty); // (code that does not run, e.g., `-1 coerce !ℕ` for `w[w.length-3]` in the branch of `if w.length≥3` for a tuple `w` with 2 components)
		assert(lit, "non-literal tuple indexing");
		auto idx = lit.get();
		if(idx < 0 || idx >= types.length) return valAbort(ty);
		return indexTupleDup(v, types, idx.to!size_t());
	}

	Value indexTupleDup(Value v, Expression[] types, size_t k) { // (a copy of component `k` of the tuple `v`, which this only reads)
		auto n = types.length;
		CReg rc = typeHasClassical(types[k]) ? ccg.boxIndex(ctypeSilqTuple, n, v.creg, k) : null;
		if(!v.hasQuantum || !typeHasQuantum(types[k])) return valNewC(rc);
		auto qts = iota(n).map!(i => getQTypeRaw(types[i], typeHasQDep(types[i]) ? ccg.boxIndex(ctypeSilqTuple, n, v.creg, i) : null)).array;
		auto rq = new QReg();
		if(qts.all!(qt => qt is qts[0])) {
			qcg.writeQOp(opIndexDupI, [rq], [ctx.literalInt(n), qts[0], ctx.literalInt(k)], [v.qreg], []);
		} else {
			qcg.writeQOp(opIndexDupD, [rq], [ctx.literalInt(n), ccg.boxPack(ctypeQtArray, qts), ctx.literalInt(k)], [v.qreg], []);
		}
		return valNewQ(rc, rq);
	}

	Value recIndexTuple(Value[] vs, Expression ie, Expression ty) {
		/+if(auto tup = cast(ast_exp.TupleExp) ie) {
			auto tt = ty.isTupleTy();
			assert(!tt);
			Value[] rs = iota(tup.e.length).map!(i => this.recIndexTuple(vs, tup.e[i], tt[i])).array;
			Expression[] types = tup.e.map!(e => e.type).array;
			return valPack(types, rs);
		}+/
		if(auto lit = ie.asIntegerConstant(true)) {
			auto idx = lit.get();
			Value r;
			if(idx < 0 || idx >= vs.length) {
				r = valAbort(ty);
			} else {
				r = vs[idx.to!size_t()];
				vs[idx.to!size_t()] = null;
			}
			valForget(vs);
			return r;
		}
		assert(0, "non-literal tuple indexing");
	}

	Index genIndex(Expression i) {
		Index r;
		bool check;
		if(ast_ty.isSubtype(i.type, ast_ty_Nt())) {
			r = Index(genExprAs(i, ast_ty_Nt()).creg);
			check = false;
		} else if(ast_ty.isSubtype(i.type, ast_ty_Zt())){
			r = Index(genExprAs(i, ast_ty_Zt()).creg);
			check = true;
		} else if(auto intTy = ast_ty.isFixedIntTy(i.type)) {
			if(intTy.isClassical) {
				ast_conv.Conversion conv;
				if(intTy.isSigned){
					conv = ast_conv.typeExplicitConversion!true(i.type, ast_ty_Zt(), ast_exp.TypeAnnotationType.conversion);
					assert(!!conv, format("cannot convert: %s -> %s", i.type, ast_ty_Zt()));
					check = true;
				} else {
					conv = ast_conv.typeExplicitConversion!true(i.type, ast_ty_Nt(), ast_exp.TypeAnnotationType.conversion);
					assert(!!conv, format("cannot convert: %s -> %s", i.type, ast_ty_Nt()));
					check = false;
				}
				r = Index(genConvert(conv, genExpr(i)).creg);
			} else {
				check = false;
				auto qlen = getNumericBits(intTy);
				auto val = genExpr(i);
				assert(!val.hasClassical);
				auto qreg = val.qreg;
				if(intTy.isSigned) { // 0 := sign
					auto qlenm1 = ccg.emitPureOp("int_linear[-1,1]", [qlen]);
					auto one = ctx.literalInt(1);
					auto nqreg = new QReg();
					auto vsgn = new QReg();
					auto qt0 = ccg.qtVector(ctx.qtQubit, qlenm1);
					auto qt1 = ccg.qtVector(ctx.qtQubit, one);
					qcg.writeQOp(opUncat, [nqreg, vsgn], [qlenm1, qt0, one, qt1], [], [qreg]);
					auto qsgn = new QReg();
					qcg.writeQOp(opUnpack(1), [qsgn], [ctx.qtQubit], [], [vsgn]);
					qcg.deallocQubit(qsgn, 0);
					qlen = qlenm1;
					qreg = nqreg;
				}
				r = Index(qreg, qlen);
			}
		} else if(auto zmodTy = ast_ty_isZmodTy(i.type)){
			if(zmodTy.isClassical){
				auto conv = ast_conv.typeExplicitConversion!true(i.type, ast_ty_Nt(), ast_exp.TypeAnnotationType.conversion);
				assert(!!conv, format("cannot convert: %s -> %s", i.type, ast_ty_Nt));
				check = false;
				r = Index(genConvert(conv, genExpr(i)).creg);
			} else {
				check = false;
				auto N = getZmodN(zmodTy);
				auto qlen = ccg.zmodNToBits(N);
				auto val = genExpr(i);
				assert(!val.hasClassical);
				auto qreg = val.qreg;
				r = Index(qreg, qlen);
			}
		} else if(i.type == ast_ty.Bool(false)) {
			auto val = genExpr(i);
			assert(!val.hasClassical);
			auto qreg = val.qreg;
			auto nqreg = new QReg();
			qcg.writeQOp(opPack(1), [nqreg], [ctx.qtQubit], [], [qreg]);
			auto qlen = ctx.literalInt(1);
			r = Index(nqreg, qlen);
		} else assert(0);
		if(!r.isQuantum) {
			if(r.creg !in ctx.intValue) {
				if(auto lit = i.asIntegerConstant(true)) {
					r = Index(ctx.literalInt(lit.get()));
				}
			}
			ccg.checkLeInt(check, ctx.intZero, r.creg);
		}
		return r;
	}

	Value implIndexDup(Value v, Expression rTy, Expression ty, Index idx) {
		auto outerTy = ty, givenTy = rTy;
		ty = structureOf(ty);
		v = opened(v, outerTy, ty, true);
		if(ast_exp.conditionalTypes) {
			rTy = structureOf(rTy);
			if(rTy !is givenTy) return opened(implIndexDup(v, rTy, ty, idx), rTy, givenTy);
		}
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			if(!idx.isQuantum) {
				if(auto ii = ctx.asIndex(idx.creg, tupTy.types.length)) {
					size_t ix = ii.get();
					return genSubtype(indexTupleDup(v, tupTy.types, ix), tupTy.types[ix], rTy);
				}
			}

			auto ty2 = ast_ty.vectorTy(rTy, tupTy.length);
			auto v2 = genSubtype(valDup(v), ty, ty2);
			auto r = implIndexDupVector(v2, rTy, ctx.literalInt(tupTy.length), idx);
			valForget(v2);
			return r;
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			CReg len = getVectorLength(vecTy);
			assert(rTy == (idx.isQuantum() && ast_ty.hasClassicalComponent(vecTy.next) ? vecTy.next.getQuantum : vecTy.next)); // (as the analysis, see `ast.semantic_.checkIndex`: an element type without classical components is the type of the item, also where it is not a quantum type by its form, e.g., `(λ()⇒𝔹)()`)
			if(idx.isQuantum() && typeHasClassical(vecTy.next)) { // (also of an empty vector, e.g., `!𝔹^0`, whose type has no classical values)
				auto vecTy2 = cast(ast_ty.VectorTy) vecTy.getQuantum();
				assert(vecTy2 && !typeHasClassical(vecTy2));
				auto v2 = genSubtype(valDup(v), vecTy, vecTy2);
				auto r = implIndexDupVector(v2, vecTy2.next, len, idx);
				valForget(v2);
				return r;
			}
			return implIndexDupVector(v, vecTy.next, len, idx);
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			if(idx.isQuantum() && typeHasClassical(arrTy.next)) {
				auto next2 = arrTy.next.getQuantum();
				assert(next2 && !typeHasClassical(next2));
				auto arrTy2 = ast_ty.arrayTy(next2);
				auto v2 = genSubtype(valDup(v), arrTy, arrTy2);
				auto r = implIndexDup(v2, rTy, arrTy2, idx);
				valForget(v2);
				return r;
			}
			CReg len;
			auto v2o = valArrayToVector(arrTy.next, len, v), v2 = v2o;
			Value r = implIndexDupVector(v2, arrTy.next, len, idx);
			return genSubtype(r, arrTy.next, rTy);
		}
		if(auto intTy = ast_ty.isFixedIntTy(ty)) {
			auto bits = getNumericBits(intTy);
			if(intTy.isClassical) {
				if(!idx.isQuantum) {
					assert(rTy == ast_ty.Bool(true));
					return implIndexDupCInt(v, bits, idx.creg);
				} else {
					assert(rTy == ast_ty.Bool(false));
					auto ty2 = ty.getQuantum();
					assert(!!ty2);
					auto v2 = genSubtype(valDup(v), ty, ty2);
					auto r = implIndexDupVector(v2, rTy, bits, idx);
					valForget(v2);
					return r;
				}
			}
			assert(rTy == ast_ty.Bool(false), format("indexing %s results in %s", ty, rTy));
			return implIndexDupVector(v, rTy, bits, idx);
		}
		if(auto varTy = cast(ast_ty.VariadicTy) ty) {
			assert(!idx.isQuantum, format("quantum index for %s", ty));
			CReg len, rttis;
			variadicRTTIs(varTy, len, rttis);
			auto i = idx.creg;
			ccg.checkLtInt(true, i, len);
			CReg rc = v.hasClassical ? ccg.boxIndex(ctypeSilqTuple, len, v.creg, i) : null;
			QReg rq = null;
			if(v.hasQuantum) {
				rq = new QReg();
				auto qts = getVariadicQTypes(len, rttis, v.creg);
				qcg.writeQOp(opIndexDupD, [rq], [len, qts, i], [v.qreg], []);
			}
			return valNewQ(rc, rq);
		}
		assert(false, format("Cannot index %s", ty));
	}

	Value implIndexDupVector(Value v, Expression itemTy, CReg len, Index idx, bool check = true) {
		CReg rc = null;
		QReg rq = null;
		if(!idx.isQuantum) {
			auto i = idx.creg;
			ccg.checkLtInt(check, i, len);
			if(v.hasClassical && typeHasClassical(itemTy)) {
				rc = ccg.boxIndex(ctypeSilqTuple, len, v.creg, i);
			}
			if(v.hasQuantum && typeHasQuantum(itemTy)) {
				rq = new QReg();
				if(typeHasQDep(itemTy)) {
					auto qts = getVectorQTypes(itemTy, len, v.creg);
					qcg.writeQOp(opIndexDupD, [rq], [len, qts, i], [v.qreg], []);
				} else {
					auto qt = getQTypeRaw(itemTy, null);
					qcg.writeQOp(opIndexDupI, [rq], [len, qt, i], [v.qreg], []);
				}
			}
		} else {
			assert(!v.hasClassical && !typeHasClassical(itemTy));
			if(v.hasQuantum) {
				rq = new QReg();
				auto qt = getQTypeRaw(itemTy, null);
				auto ilen = idx.qlen;
				qcg.writeQOp(opQIndexDup, [rq], [len, qt, ilen], [v.qreg, idx.qreg], []);
			} else {
				ccg.checkLtInt(check, ctx.intZero, len);
			}
		}
		if(typeHasClassical(itemTy) && !v.hasClassical || typeHasQuantum(itemTy) && !v.hasQuantum && !typeHasQDep(itemTy) && getQTypeRaw(itemTy, null) !is ctx.qtUnit) {
			return valAbort(itemTy); // (a vector of length zero: the check fails)
		}
		return valNewQ(rc, rq); // (without quantum part if the items have none, e.g., closures whose captures have none, see `valPack`)
	}

	Value implIndexDupCInt(Value v, CReg bits, CReg i) {
		ccg.checkLtInt(true, i, bits);
		auto mask = ccg.intPow2(i);
		return valNewC(ccg.intCmpEq(ccg.intBitAnd(v.creg, mask), mask));
	}

	Value implIndexSwapOut(ref Value v, Expression outerTy, Expression wantTy, Index idx, ref Dummy dummy) {
		Expression gotTy = null;
		auto r = implIndexSwap(v, outerTy, outerTy, idx, (ref Expression ty, CReg rc) {
			gotTy = ty;
			auto qt = getQTypeRaw(ty, rc);
			dummy.type = ty;
			dummy.creg = rc;
			dummy.qtype = qt;
			return valNewQ(rc, qcg.allocDummy(qt));
		});
		assert(gotTy);
		return genSubtype(r, gotTy, wantTy);
	}

	void implIndexSwapIn(ref Value v, Expression outerTy1, Expression outerTy2, Expression valueTy, Index idx, Dummy orig, Value p) {
		Expression dummyTy = null;
		auto r = implIndexSwap(v, outerTy1, outerTy2, idx, (ref Expression ty, CReg rc) {
			dummyTy = ty;
			ty = valueTy;
			return p;
		});
		assert(!!dummyTy);
		auto tmp = valNewQ(orig.creg, qcg.allocDummy(orig.qtype));
		tmp = genSubtype(tmp, orig.type, dummyTy);
		valUndup(r, tmp);
		valForget(tmp);
	}

	Value implIndexSwap(ref Value v, Expression outerTy1, Expression outerTy2, Index idx, Value delegate(ref Expression, CReg) repl) {
		auto givenTy1 = outerTy1, givenTy2 = outerTy2;
		outerTy1 = structureOf(outerTy1);
		outerTy2 = structureOf(outerTy2);
		v = opened(v, givenTy1, outerTy1);
		scope(success) v = opened(v, outerTy2, givenTy2);
		if(auto tupTy1 = cast(ast_ty.TupleTy) outerTy1) {
			return implIndexSwapTuple(v, tupTy1.types, outerTy2, idx, repl);
		}
		if(auto vecTy1 = cast(ast_ty.VectorTy) outerTy1) {
			if(auto vecTy2 = cast(ast_ty.VectorTy) outerTy2) {
				CReg len = getVectorLength(vecTy1);
				auto r = implIndexSwapVector(v, vecTy1.next, vecTy2.next, len, idx, repl);
				if(v.hasQuantum() && !typeHasQuantum(outerTy2)) {
					qcg.deallocUnit(v.qreg);
					v = Value.newReg(v.creg, null);
				}
				if(v.hasClassical && !typeHasClassical(outerTy2)) v = valNewQ(null, v.qreg); // (a vector without components, e.g., `x:!ℕ^0` in the body of `for i in 0..x.length{ x[i]+=1; }`, which does not run)
				return r;
			}
			auto tupTy2 = outerTy2.isTupleTy();
			assert(tupTy2);
			auto types = vecTy1.next.repeat(tupTy2.length).array;
			return implIndexSwapTuple(v, types, outerTy2, idx, repl);
		}
		if(auto arrTy1 = cast(ast_ty.ArrayTy) outerTy1) {
			auto arrTy2 = cast(ast_ty.ArrayTy) outerTy2;
			assert(arrTy2);
			CReg len;
			auto vec0 = valArrayToVector(arrTy1.next, len, v), vec = vec0;
			auto r = implIndexSwapVector(vec, arrTy1.next, arrTy2.next, len, idx, repl);
			if(vec.creg !is vec0.creg) {
				v = valVectorToArray(len, vec);
			} else {
				v = valNewQ(v.creg, vec.qreg);
			}
			return r;
		}
		if(auto intTy1 = ast_ty.isFixedIntTy(outerTy1)) {
			auto intTy2 = ast_ty.isFixedIntTy(outerTy2);
			assert(intTy2);
			assert(intTy1.bits == intTy2.bits);
			assert(intTy1.isSigned == intTy2.isSigned);
			auto bits = getNumericBits(intTy1);
			if(!intTy2.isClassical) {
				if(intTy1.isClassical) {
					v = genSubtype(v, outerTy1, outerTy2);
				}
				auto r = implIndexSwapVector(v, ast_ty.Bool(false), ast_ty.Bool(false), bits, idx, repl);
				if(v.hasQuantum && !typeHasQuantum(outerTy2)) {
					qcg.deallocUnit(v.qreg);
					v = Value.newReg(v.creg, null);
				}
				return r;
			}
			assert(!idx.isQuantum, "attempted quantum index replacement on classical aggregate");
			auto i = idx.creg;
			auto r = implIndexDupCInt(v, bits, i);

			Expression innerTy = ast_ty.Bool(true);
			auto p = repl(innerTy, r.creg);
			assert(innerTy is ast_ty.Bool(true));
			assert(!p.qreg);
			if(p.creg !is r.creg) {
				auto mask = ccg.intPow2(i);
				if(intTy1.isSigned) {
					// negate mask if isSigned && i == bits - 1
					auto isLast = ccg.intCmpEq(i, ccg.intSub(bits, ctx.intOne));
					mask = ccg.cond(isLast, mask, ccg.intNeg(mask));
				}
				auto v0 = v.creg;
				auto v1 = ccg.intBitXor(v0, mask);
				auto isDiff = ccg.boolNe(r.creg, p.creg);
				v = valNewC(ccg.cond(isDiff, v0, v1));
			}
			return r;
		}
		assert(false, format("Cannot index %s", outerTy1));
	}

	Value implIndexSwapTuple(ref Value v, Expression[] types, Expression outerTy2, Index idx, Value delegate(ref Expression, CReg) repl) {
		assert(!idx.isQuantum, "attempted quantum index replacement on tuple");
		auto ix = idx.creg;
		if(auto ii = ctx.asIndex(ix, types.length)) {
			if(0<=ii.get() && ii.get() < types.length) {
				auto vs = valUnpack(types, v);
				auto types2 = types.dup;
				auto r = vs[ii.get()];
				auto p = repl(types2[ii.get()], r.creg);
				vs[ii.get()] = p;
				auto v2 = valPack(types2, vs);
				v = valNewQ(
					p.creg is r.creg ? v.creg : v2.creg,
					v2.qreg,
				);
				v = genSubtype(v, ast_ty.tupleTy(types2), outerTy2);
				return r;
			} else {
				Expression ty = ast_ty.bottom;
				auto r = valAbort(ty);
				auto p = repl(ty, r.creg);
				valDeallocError(p);
				return r;
			}
		} else {
			Expression cty = ast_ty.bottom;
			ast_exp.EqualityContext here; // (the components are at the same point, as for the type of the element, see `ast.semantic_.checkIndex`)
			foreach(ty; types) {
				cty = ast_ty.joinTypes(cty, ty, &here);
				assert(!!cty);
			}
			auto vecTy1 = ast_ty.vectorTy(cty, types.length);
			v = genSubtype(v, ast_ty.tupleTy(types), vecTy1);
			auto len = ctx.literalInt(types.length);
			if(auto vecTy2 = cast(ast_ty.VectorTy) outerTy2) {
				return implIndexSwapVector(v, vecTy1.next, vecTy2.next, len, idx, repl);
			}
			if(auto arrTy2 = cast(ast_ty.ArrayTy) outerTy2) {
				auto r = implIndexSwapVector(v, vecTy1.next, arrTy2.next, len, idx, repl);
				v = genSubtype(v, ast_ty.vectorTy(arrTy2.next, types.length), arrTy2);
				return r;
			}
			assert(0, "dynamic-index tuple swap must result in vector or array");
		}
	}

	Value implIndexSwapVector(ref Value v, Expression itemTy1, Expression itemTy2, CReg len, Index idx, Value delegate(ref Expression, CReg) repl) {
		if(itemTy1 !is itemTy2) {
			auto conv = ast_conv.typeExplicitConversion!true(itemTy1, itemTy2, ast_exp.TypeAnnotationType.annotation);
			if(!conv) {
				auto n = ctx.asUnroll(len);
				assert(n, format("not a subtype: %s -> %s", itemTy1, itemTy2));
				auto types = itemTy1.repeat(n.get()).array;
				return implIndexSwapTuple(v, types, ast_ty.vectorTy(itemTy2, n.get()), idx, repl);
			}
			itemTy1 = itemTy2;
			v = implConvertVector(conv, len, v);
		}
		assert(typeHasClassical(itemTy2) || !v.hasClassical);
		assert(typeHasQuantum(itemTy2) || !v.hasQuantum);

		auto vc = v.creg;
		CReg rc = null;
		if(!idx.isQuantum) {
			auto i = idx.creg;
			ccg.checkLtInt(true, i, len);
			rc = ccg.boxIndex(ctypeSilqTuple, len, vc, i);
			if(!rc) rc = classicalPlaceholder(itemTy1); // (as above: the check fails)
		}else {
			assert(!vc);
		}
		auto p = repl(itemTy1, rc);
		p = genSubtype(p, itemTy1, itemTy2);
		if(!idx.isQuantum) {
			if(p.creg !is rc) {
				auto i = idx.creg;
				vc = ccg.boxReplace(ctypeSilqTuple, len, vc, i, p.creg);
			}
		} else {
			assert(p.creg is null);
		}

		auto vq = v.qreg;
		auto oldQt = getQTypeRaw(itemTy2, rc);
		auto newQt = getQType(itemTy2, p);

		QReg rq = null;
		if(oldQt !is ctx.qtUnit || newQt !is ctx.qtUnit) {
			vq = new QReg();
			rq = new QReg();
			bool qd = typeHasQDep(itemTy2);
			if(idx.isQuantum) {
				assert(!qd);
				auto ilen = idx.qlen, i = idx.qreg;
				qcg.writeQOp(opQIndexSwap, [vq, rq], [len, oldQt, ilen], [i], [v.qreg, p.qreg]);
			}else if(newQt is oldQt && !qd) {
				auto i = idx.creg;
				qcg.writeQOp(opIndexSwapI, [vq, rq], [len, oldQt, i], [], [v.qreg, p.qreg]);
			} else {
				assert(!idx.isQuantum);
				auto i = idx.creg;
				auto qts = qd ? getVectorQTypes(itemTy2, len, v.creg) : ccg.boxRepeat(ctypeQtArray, len, oldQt);
				auto qts2 = newQt is oldQt ? qts : ccg.boxReplace(ctypeQtArray, len, qts, i, newQt);
				qcg.writeQOp(opIndexSwapD, [vq, rq], [len, qts, qts2, i], [], [v.qreg, p.qreg]);
			}
		} else {
			if(p.hasQuantum) qcg.deallocUnit(p.qreg);
			vq = v.qreg;
		}

		v = valNewQ(vc, vq);
		return valNewQ(rc, rq);
	}

	Value implSliceSwapOut(ref Value v, Expression outerTy, Expression sliceTy, CReg li, CReg ri, ref Dummy dummy) { // (moves the slice `li..ri` of the aggregate `v` out, leaving a dummy of its quantum type, as for an index, see `implIndexSwapOut`)
		Expression gotTy = null;
		auto r = implSliceSwap(v, outerTy, outerTy, sliceLength(sliceTy), li, ri, (ref Expression ty, CReg rc, CReg qt) {
			gotTy = ty;
			dummy.type = ty;
			dummy.creg = rc;
			dummy.qtype = qt;
			return valNewQ(rc, qcg.allocDummy(qt));
		});
		assert(gotTy);
		return genSubtype(r, gotTy, sliceTy);
	}

	void implSliceSwapIn(ref Value v, Expression outerTy1, Expression outerTy2, Expression valueTy, CReg li, CReg ri, Dummy orig, Value p) {
		Expression dummyTy = null;
		auto r = implSliceSwap(v, outerTy1, outerTy2, sliceLength(orig.type), li, ri, (ref Expression ty, CReg rc, CReg qt) {
			dummyTy = ty;
			ty = valueTy;
			return p;
		});
		assert(!!dummyTy);
		auto tmp = valNewQ(orig.creg, qcg.allocDummy(orig.qtype));
		tmp = genSubtype(tmp, orig.type, dummyTy);
		valUndup(r, tmp);
		valForget(tmp);
	}

	static Expression sliceLength(Expression sliceTy) { // (of a value of the type of a slice, a vector or a tuple)
		if(auto vt = cast(ast_ty.VectorTy) sliceTy) return vt.num;
		auto tt = cast(ast_ty.TupleTy) sliceTy;
		assert(tt, format("not the type of a slice: %s", sliceTy));
		return ast_exp.LiteralExp.makeInteger(tt.length);
	}

	Value implSliceSwap(ref Value v, Expression outerTy1, Expression outerTy2, Expression sliceLen, CReg li, CReg ri, Value delegate(ref Expression, CReg, CReg) repl) { // (as `implIndexSwap`, for a slice: `repl` replaces the slice, whose type, classical value and quantum type it gets)
		auto givenTy1 = outerTy1, givenTy2 = outerTy2;
		outerTy1 = structureOf(outerTy1);
		outerTy2 = structureOf(outerTy2);
		v = opened(v, givenTy1, outerTy1);
		scope(success) v = opened(v, outerTy2, givenTy2);
		if(auto tupTy2 = cast(ast_ty.TupleTy) outerTy2) { // (constant bounds, see `ast.semantic_.updatedSliceType`)
			Expression[] types1;
			if(auto tupTy1 = cast(ast_ty.TupleTy) outerTy1) {
				types1 = tupTy1.types;
			} else {
				auto vecTy1 = cast(ast_ty.VectorTy) outerTy1;
				assert(vecTy1, format("slicing %s", outerTy1));
				types1 = vecTy1.next.repeat(tupTy2.length).array;
			}
			return implSliceSwapTuple(v, types1, outerTy2, li, ri, repl);
		}
		if(auto vecTy1 = cast(ast_ty.VectorTy) outerTy1) {
			auto vecTy2 = cast(ast_ty.VectorTy) outerTy2;
			assert(vecTy2, format("slice replacement %s -> %s", outerTy1, outerTy2));
			CReg len = getVectorLength(vecTy1);
			auto r = implSliceSwapVector(v, vecTy1.next, vecTy2.next, len, sliceLen, li, ri, repl);
			if(v.hasQuantum && !typeHasQuantum(outerTy2)) { // (as for an index)
				qcg.deallocUnit(v.qreg);
				v = valNewC(v.creg);
			}
			if(v.hasClassical && !typeHasClassical(outerTy2)) v = valNewQ(null, v.qreg);
			return r;
		}
		if(auto arrTy1 = cast(ast_ty.ArrayTy) outerTy1) {
			auto arrTy2 = cast(ast_ty.ArrayTy) outerTy2;
			assert(arrTy2, format("slice replacement %s -> %s", outerTy1, outerTy2));
			CReg len;
			auto vec0 = valArrayToVector(arrTy1.next, len, v), vec = vec0;
			auto r = implSliceSwapVector(vec, arrTy1.next, arrTy2.next, len, sliceLen, li, ri, repl);
			if(vec.creg !is vec0.creg) {
				v = valVectorToArray(len, vec);
			} else {
				v = valNewQ(v.creg, vec.qreg);
			}
			return r;
		}
		if(auto tupTy1 = cast(ast_ty.TupleTy) outerTy1) {
			auto n = tupTy1.types.length;
			if(!ctx.asIndex(li, n + 1) || !ctx.asIndex(ri, n + 1)) { // (bounds that are not constants: the write-back to a tuple that the write-back of another component made of the vector that the read promoted it to, e.g., `t[2..4]` for `(t[0..k],t[2..4])=(v,w)`, is converted to a vector of the join first, see `ast.semantic_.updatedSliceType`)
				auto vecTy2 = cast(ast_ty.VectorTy) outerTy2;
				assert(vecTy2, format("slice replacement %s -> %s", outerTy1, outerTy2));
				Expression cty = ast_ty.bottom;
				ast_exp.EqualityContext here; // (the components are at the same point, as for an index, see `implIndexSwapTuple`)
				foreach(ty; tupTy1.types) {
					cty = ast_ty.joinTypes(cty, ty, &here);
					assert(!!cty);
				}
				auto vecTy1 = ast_ty.vectorTy(cty, n);
				v = genSubtype(v, tupTy1, vecTy1);
				return implSliceSwapVector(v, vecTy1.next, vecTy2.next, ctx.literalInt(n), sliceLen, li, ri, repl);
			}
			return implSliceSwapTuple(v, tupTy1.types, outerTy2, li, ri, repl);
		}
		assert(false, format("Cannot slice %s", outerTy1));
	}

	Value implSliceSwapTuple(ref Value v, Expression[] types, Expression outerTy2, CReg li, CReg ri, Value delegate(ref Expression, CReg, CReg) repl) {
		auto lo = ctx.asIndex(li, types.length + 1), hi = ctx.asIndex(ri, types.length + 1); // (slice bounds may be the length)
		assert(lo && hi, "slice replacement of tuple with dynamic bounds");
		auto l = lo.get(), r = hi.get();
		if(l > r || r > types.length) { // (the slice fails, as for an index that is out of bounds, see `implIndexSwapTuple`)
			Expression ty = ast_ty.bottom;
			auto res = valAbort(ty);
			auto p = repl(ty, res.creg, ctx.qtUnit);
			valDeallocError(p);
			return res;
		}
		auto vs = valUnpack(types, v);
		auto stypes = types[l .. r];
		auto rv = valPack(stypes, vs[l .. r]);
		Expression ty = ast_ty.tupleTy(stypes);
		auto p = repl(ty, rv.creg, getQTypeRaw(ty, rv.creg));
		auto ptt = ty.isTupleTy();
		assert(ptt && ptt.length == r - l, format("slice replacement with %s", ty));
		auto ptypes = iota(ptt.length).map!(i => ptt[i]).array;
		auto ps = valUnpack(ptypes, p);
		auto types2 = types[0 .. l] ~ ptypes ~ types[r .. $];
		auto v2 = valPack(types2, vs[0 .. l] ~ ps ~ vs[r .. $]);
		v = genSubtype(v2, ast_ty.tupleTy(types2), outerTy2);
		return rv;
	}

	Value implSliceSwapVector(ref Value v, Expression itemTy1, Expression itemTy2, CReg len, Expression sliceLen, CReg li, CReg ri, Value delegate(ref Expression, CReg, CReg) repl) {
		ast_conv.Conversion narrowing = null; // (the replacement gives the items a narrower type, e.g., `!𝔹` for `t[0..2]=[1,1]` with `t:!ℕ^2`, as the analysis knows the other items to have it, see `ast.semantic_.updatedSliceType`: the vector is converted after the replacement, as the old values of the slice need not have it)
		if(itemTy1 !is itemTy2) {
			if(auto conv = ast_conv.typeExplicitConversion!true(itemTy1, itemTy2, ast_exp.TypeAnnotationType.annotation)) {
				itemTy1 = itemTy2;
				v = implConvertVector(conv, len, v);
			} else {
				narrowing = ast_conv.typeExplicitConversion!true(itemTy1, itemTy2, ast_exp.TypeAnnotationType.coercion);
				assert(narrowing, format("not a subtype: %s -> %s", itemTy1, itemTy2));
			}
		}
		ccg.checkLeInt(true, li, ri);
		ccg.checkLeInt(true, ri, len);
		auto n1 = ccg.intSub(ri, li), n2 = ccg.intSub(len, ri), n12 = ccg.intSub(len, li);
		Value v0, v12, v1, v2;
		valVectorUncat(v0, v12, itemTy1, li, n12, len, v);
		valVectorUncat(v1, v2, itemTy1, n1, n2, n12, v12);
		Expression ty = ast_ty.vectorTy(itemTy1, sliceLen);
		auto qt = typeHasQuantum(itemTy1) ? getVectorQType(itemTy1, n1, v1.creg) : ctx.qtUnit;
		auto p = repl(ty, v1.creg, qt);
		Expression pItemTy, pLen;
		if(auto pvt = cast(ast_ty.VectorTy) ty) {
			pItemTy = pvt.next;
			pLen = pvt.num;
		} else if(auto ptt = ty.isTupleTy()) {
			pLen = ast_exp.LiteralExp.makeInteger(ptt.length);
		} else assert(false, format("slice replacement with %s", ty));
		if(pItemTy !is itemTy1) p = genSubtype(p, ty, ast_ty.vectorTy(itemTy1, pLen));
		auto p2 = valVectorCat(itemTy1, n1, p, n2, v2);
		v = valVectorCat(itemTy1, li, v0, n12, p2);
		if(narrowing) v = implConvertVector(narrowing, len, v);
		return v1;
	}

	Value valVectorCat(Expression itemTy, CReg lhsLen, Value lhs, CReg rhsLen, Value rhs) { // (as `valArrayCat`, for vectors)
		CReg rItems = null;
		if(typeHasClassical(itemTy)) {
			rItems = ccg.boxCat(ctypeSilqTuple, lhsLen, lhs.creg, rhsLen, rhs.creg);
		}
		QReg qr = null;
		auto lhsQt = typeHasQuantum(itemTy) ? getVectorQType(itemTy, lhsLen, lhs.creg) : ctx.qtUnit;
		auto rhsQt = typeHasQuantum(itemTy) ? getVectorQType(itemTy, rhsLen, rhs.creg) : ctx.qtUnit;
		if(lhsQt != ctx.qtUnit || rhsQt != ctx.qtUnit) {
			qr = qcg.concat(lhsLen, lhsQt, lhs.qreg, rhsLen, rhsQt, rhs.qreg);
		} else {
			if(lhs.hasQuantum) qcg.deallocUnit(lhs.qreg);
			if(rhs.hasQuantum) qcg.deallocUnit(rhs.qreg);
		}
		return valNewQ(rItems, qr);
	}

	Value implExpr(ast_exp.SliceExp e) {
		if(auto comp = e.componentCapture) if(holdsComponent(comp)) return componentRead(comp, null, e.type); // (as for an index)
		Expression arg = e.e;
		assert(arg.constLookup || !typeHasQuantum(arg.type), "TODO non-lifted slicing"); // (as for indexing)
		assert(e.l.constLookup || !typeHasQuantum(e.l.type), "slice left index must be const");
		assert(e.r.constLookup || !typeHasQuantum(e.r.type), "slice right index must be const");

		Value v = null;
		if(borrowSliced) if(auto id = cast(ast_exp.Identifier) arg) if(cast(ast_exp.VectorTy) structureOf(arg.type)) v = borrowVar(id); // (the aggregate of a component capture, without a copy of the other components, see `makeCaptures`)
		bool borrowed = !!v;
		if(!borrowed) v = genExpr(arg);

		Index lidx = genIndex(e.l);
		Index ridx = genIndex(e.r);

		assert(!lidx.isQuantum && !ridx.isQuantum, "TODO quantum slicing");

		CReg li = lidx.creg;
		CReg ri = ridx.creg;
		auto argTy = structureOf(arg.type); // (the structure of the value of a type variable)
		v = opened(v, arg.type, argTy, borrowed);

		if(auto varTy = cast(ast_ty.VariadicTy) argTy) {
			CReg len, rttis;
			variadicRTTIs(varTy, len, rttis);
			ccg.checkLeInt(true, li, len);
			ccg.checkLeInt(true, ri, len);
			ccg.checkLeInt(true, li, ri);
			CReg rc = v.hasClassical ? ccg.boxSlice(ctypeSilqTuple, len, v.creg, li, ri) : null;
			QReg rq = null;
			if(v.hasQuantum) {
				rq = new QReg();
				auto qts = getVariadicQTypes(len, rttis, v.creg);
				qcg.writeQOp(opSliceD, [rq], [len, qts, li, ri], [v.qreg], []);
			}
			valForget(v);
			return valNewQ(rc, rq);
		}

		Expression itemTy;
		CReg len;
		Expression resultItemTy(Expression itemTy) { // (a supertype of the components of the operand, which the slice has, e.g., `!ℤ` for `a[0..i]` with `a:!ℤ[]` where the argument `[2,1]:!ℕ^2` replaced `a` in a type: the operand is converted first, as a tuple is below)
			auto r = ast_ty.elementType(e.type);
			if(!r || r == itemTy || ast_ty.isTypeTy(r) || !ast_ty.isSubtype(itemTy, r)) return null;
			return r;
		}

		if(auto tupTy = cast(ast_ty.TupleTy) argTy) {
			auto lLit = ctx.asIndex(li, tupTy.types.length + 1); // (slice bounds may be the length)
			auto rLit = ctx.asIndex(ri, tupTy.types.length + 1);
			if(lLit && rLit) {
				auto l = lLit.get();
				auto r = rLit.get();
				if(l > r || r > tupTy.types.length) {
					return valAbort(e.type);
				}
				if(l == r) {
					valForget(v);
					return genSubtype(valNewC(null), ast_ty.unit, e.type);
				}
				assert(l < r);
				Value[] vs = valUnpack(tupTy.types, v);
				valForget(vs[0..l]);
				valForget(vs[r..$]);

				return genSubtype(
					valPack(tupTy.types[l..r], vs[l..r]),
					ast_ty.tupleTy(tupTy.types[l..r]),
					e.type,
				);
			}
			itemTy = ast_ty.elementType(e.type);
			len = ctx.literalInt(tupTy.types.length);
			assert(itemTy, format("not a vector/array: %s", e.type));
			auto vecTy = ast_ty.vectorTy(itemTy, tupTy.types.length);
			v = genSubtype(v, argTy, vecTy);
		} else if(auto vecTy = cast(ast_exp.VectorTy) argTy) {
			itemTy = vecTy.next;
			len = getVectorLength(vecTy);
			if(auto rItemTy = resultItemTy(itemTy)) {
				if(borrowed) { v = valDup(v); borrowed = false; }
				v = genSubtype(v, argTy, ast_ty.vectorTy(rItemTy, vecTy.num));
				itemTy = rItemTy;
			}
		} else if(auto arrTy = cast(ast_exp.ArrayTy) argTy) {
			itemTy = arrTy.next;
			if(auto rItemTy = resultItemTy(itemTy)) {
				v = genSubtype(v, argTy, ast_ty.arrayTy(rItemTy));
				itemTy = rItemTy;
			}
			v = valArrayToVector(itemTy, len, v);
		} else {
			assert(false, format("slicing %s", arg.type));
		}

		ccg.checkLeInt(true, li, len);

		if(li is ri && ast_ty.isSubtype(ast_ty.unit, e.type) || emptyByType(e.type)) { // (empty: the same bounds, or by its type, e.g., `!ℕ^0` for `x[a+2..a+2]`, whose bounds are different registers: the value has no components)
			if(li !is ri) {
				ccg.checkLeInt(true, ri, len);
				ccg.checkLeInt(true, li, ri);
			}
			if(!borrowed) valForget(v);
			return genSubtype(valNewC(null), ast_ty.unit, e.type);
		}
		ccg.checkLeInt(true, ri, len);
		ccg.checkLeInt(true, li, ri);

		CReg rLen;
		bool rArray;
		bool sameItems(Expression rItemTy) {
			return rItemTy == itemTy || ast_ty.isTypeTy(rItemTy) && ast_ty.isSubtype(itemTy, rItemTy);
		}
		if(auto vecTy = cast(ast_exp.VectorTy) e.type) {
			assert(sameItems(vecTy.next), format("slicing %s: %s vs %s", e, vecTy.next, itemTy));
			rLen = getVectorLength(vecTy);
			rArray = false;
		} else if(auto arrTy = cast(ast_exp.ArrayTy) e.type) {
			assert(sameItems(arrTy.next), format("slicing %s: %s vs %s", e, arrTy.next, itemTy));
			rLen = ccg.intSub(ri, li);
			rArray = true;
		} else {
			assert(false, format("slicing result %s", e.type));
		}

		CReg rc = null;
		if(typeHasClassical(itemTy)) {
			rc = ccg.boxSlice(ctypeSilqTuple, len, v.creg, li, ri);
		}
		Value r;
		if(!typeHasQDep(itemTy)) {
			auto itemQType = getQTypeRaw(itemTy, null);
			r = valNewQt(rc, ccg.qtVector(itemQType, rLen));
			if(r.hasQuantum) {
				qcg.writeQOp(opSliceI, [r.qreg], [len, itemQType, li, ri], [v.qreg], []);
			}
		} else {
			auto qts = getVectorQTypes(itemTy, len, v.creg);
			r = valNewQ(rc, new QReg());
			qcg.writeQOp(opSliceD, [r.qreg], [len, qts, li, ri], [v.qreg], []);
		}
		if(!borrowed) valForget(v);
		if(rArray) {
			r = valVectorToArray(rLen, r);
		}
		return r;
	}

	Value implExpr(ast_exp.ForgetExp e) {
		assert(!e.var.constLookup);
		if(e.val) {
			Value v = genExpr(e.var);
			Value vf = genExprAs(e.val, e.var.type);
			valUndup(v, vf);
			valForget(vf);
		} else {
			genForget(e.var);
		}
		return valNewC(null);
	}

	void genForget(Expression e) {
		if(auto id = cast(ast_exp.Identifier) e) {
			auto v = genExpr(id);
			forgetVar(id.meaning, v);
			return;
		}
		if(auto tup = cast(ast_exp.TupleExp) e) {
			foreach(sube; tup.e) {
				genForget(sube);
			}
			return;
		}
		assert(false, format("Cannot forget %s %s", typeid(e).name, e));
	}

	static double literalDouble(ast_exp.LiteralExp e,bool imaginary){ // (the nearest `double` to the value of the literal, as for its run, see `util.toDouble`; `std.conv.to` does not always give it, e.g., for `1.387781091909983`)
		import util:ℤ,ℚ,toDouble;
		auto c=(imaginary?e.asImaginaryRationalConstant():e.asRationalConstant()).get();
		auto num=c[0],den=c[1];
		if(c[3]<0) den*=ℤ(c[2])^^(-c[3]);
		else num*=ℤ(c[2])^^c[3];
		return toDouble(ℚ(num,den));
	}
	CReg rationalFromConstant(ast_exp.LiteralExp e) {
		auto cbe = e.asRationalConstant().get();
		auto num = ctx.literalInt(cbe[0]);
		auto den = ctx.literalInt(cbe[1]);
		auto c = ccg.funcApply("primitive.rational.qfromnd", [num, den]);
		auto base = ccg.rationalFromInt(ctx.literalInt(BigInt(cbe[2])));
		auto exp = ctx.literalInt(BigInt(cbe[3]));
		auto d = ccg.funcApply("primitive.rational.powi", [base, exp]);
		return ccg.funcApply("primitive.rational.mul", [c, d]);
	}

	Value implExpr(ast_exp.LiteralExp e) {
		auto ty = e.type;
		switch(ast_ty.isNumericTy(ty)) {
			case ast_ty.NumericType.none:
				break;
			case ast_ty.NumericType.Bool:
				bool val;
				if(e.lit.type == Tok!".0") {
					auto v = e.asNaturalScientificValue();
					assert(v == 0 || v == 1, format("Unknown literal %s", e.lit.str));
					val = v == 1;
				} else {
					auto v = e.asIntegerConstant();
					assert(v && (v.get() == 0 || v.get() == 1), format("Unknown literal %s", e.lit.str));
					val = v.get() == 1;
				}
				if(typeHasClassical(ty)) {
					return valNewC(ctx.literalBool(val));
				}
				return valAllocQubit(val);
			case ast_ty_NumericType_Nt:
			case ast_ty_NumericType_Zt:
				assert(!typeHasQuantum(ty));
				if(auto v = e.asIntegerConstant())
					return valNewC(ctx.literalInt(v.get()));
				// scientific-notation literal with integral value: emit via the factored rational representation
				return valNewC(ccg.intFromRational(rationalFromConstant(e)));
			case ast_ty_NumericType_Qt:
				return valNewC(rationalFromConstant(e));
			case ast_ty_NumericType_R:
				assert(!typeHasQuantum(ty));
				return valNewC(ctx.literalFloat(literalDouble(e,false)));
			case ast_ty_NumericType_C:
				assert(!typeHasQuantum(ty));
				if(!e.lit.str.endsWith("i")) {
					goto default;
				}
				auto val = ctx.literalFloat(literalDouble(e,true));
				auto z = ccg.boxPack(ctypeSilqComplex, [ctx.floatZero, val]);
				return valNewC(z);
			default:
				assert(0, format("unknown numeric literal type: %s", ty));
		}
		CReg integerValue() { // (a scientific-notation literal with integral value uses the factored rational representation)
			if(auto v = e.asIntegerConstant()) return ctx.literalInt(v.get());
			return ccg.intFromRational(rationalFromConstant(e));
		}
		if(auto intTy = ast_ty.isFixedIntTy(ty)) {
			auto bits = getNumericBits(intTy);
			auto val = integerValue();
			if(intTy.isClassical) {
				return valNewC(ccg.intWrap(intTy.isSigned, bits, val));
			}
			auto r = valNewQt(null, ccg.qtVector(ctx.qtQubit, bits));
			if(r.hasQuantum) {
				qcg.writeQOp(opAllocUint, [r.qreg], [bits, val], [], []);
			}
			return r;
		}
		if(auto zmodTy = ast_ty_isZmodTy(ty)) {
			auto N = getZmodN(zmodTy);
			auto val = integerValue();
			if(zmodTy.isClassical) {
				return valNewC(ccg.zmodWrap(N, val));
			}
			auto bits = ccg.zmodNToBits(N);
			auto r = valNewQt(null, ccg.qtVector(ctx.qtQubit, bits));
			if(r.hasQuantum) {
				qcg.writeQOp(opAllocUint, [r.qreg], [bits, val], [], []);
			}
			return r;
		}

		assert(false, format("Literal %s", e.type));
	}

	Value implNondetType(ast_exp.CallExp e) { // (`uint[e]` for an argument that is not deterministic, e.g., `uint[measure(x) as !ℕ]`: the type of this evaluation of it, see `ast_sem.lowerNondeterministicType`)
		auto name = Id.intern(ctx.allocName("__arg"));
		vars[name] = Variable(null, genExpr(e.arg));
		auto arg = new ast_exp.Identifier(name);
		arg.loc = e.arg.loc;
		arg.type = e.arg.type;
		arg.setSemCompleted();
		auto ty = new ast_exp.CallExp(e.e, arg, true, e.isClassical_);
		ty.loc = e.loc;
		ty.type = e.type;
		ty.setSemCompleted();
		return implType(ty);
	}

	Value implType(ast_exp.Expression e) {
		if(ast_ty.isQNumeric(e)) return valNewC(null);
		return valNewC(getRTTI(e).packed);
	}

	Value implExpr(ast_exp.ClassicalTy e) {
		auto r = implType(e); // (before its components consume variables that it mentions, e.g., `𝔹^move(n)`)
		if(!qcg.inType) {
			genExpr(e.inner);
		}
		return r;
	}

	Value implExpr(ast_exp.ArrayTy e) {
		auto r = implType(e);
		if(!qcg.inType) {
			genExpr(e.next);
		}
		return r;
	}

	Value implExpr(ast_exp.VectorTy e) {
		if(sharesCalls) { // (first, as the type uses their values)
			genExpr(e.next);
			genExpr(e.num);
			return implType(e);
		}
		auto r = implType(e);
		if(!qcg.inType) {
			genExpr(e.next);
			genExpr(e.num);
		}
		return r;
	}

	Value implExpr(ast_exp.TupleTy e) {
		auto r = implType(e);
		if(!qcg.inType) {
			foreach(sube; e.types) {
				genExpr(sube);
			}
		}
		return r;
	}

	Value implExpr(ast_exp.ProductTy e) {
		auto r = implType(e);
		if(!qcg.inType) {
			foreach(p; e.params) {
				genExpr(p.dtype);
			}
		}
		return r;
	}

	Value implExpr(ast_exp.UnionTy e) {
		auto r = implType(e);
		if(!qcg.inType) {
			foreach(p; e.params) {
				genExpr(p.dtype);
			}
		}
		return r;
	}

	Value implExpr(ast_exp.VariadicTy e) {
		auto r = implType(e);
		if(!qcg.inType) {
			genExpr(e.next);
		}
		return r;
	}

	Value implExpr(ast_exp.TypeTy e) {
		return implType(e);
	}

	Value implExpr(ast_exp.QNumericTy e) {
		return implType(e);
	}

	Value implExpr(ast_exp.BottomTy e) {
		return implType(e);
	}

	Value implExpr(ast_exp.NumericTy e) {
		return implType(e);
	}

	Value implExpr(ast_exp.StringTy e) {
		return implType(e);
	}

	Value implExpr(ast_exp.OpenExp e) {
		return openValue(e, genExpr(e.e));
	}

	bool definesWitnesses(ast_exp.OpenExp e) { // (in a type, the witnesses of an opening in the block of a `let` expression, which the code of the type evaluates, and whose later statements and result read them, e.g., of `lengths(m)` in `!𝔹^(let { z:=lengths(m)[0]; } in z+1)`)
		if(!e.declares) return false;
		if(!qcg.inType) return true;
		return e.witnesses.all!((w){ auto p = vars.getPtr(w.getId); return w.scope_ is nscope && (!p || p.value is null); });
	}

	Value openValue(ast_exp.OpenExp e, Value v) { // (the value of the member, whose witnesses `e` defines, see `ast.semantic_.openOperand`)
		if(e.scalar) { // (its witness is the value, see `ast.semantic_.witnessParts`)
			if(definesWitnesses(e)) defineVar(e.witnesses[0], valNewC(v.creg));
			return v;
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) e.opened[0]) {
			CReg len;
			auto r = valArrayToVector(arrTy.next, len, v);
			if(definesWitnesses(e)) defineVar(e.witnesses[0], valNewC(len));
			return r;
		}
		if(definesWitnesses(e)) return openUnions(e.witnesses, e.opened, v);
		foreach(i, w; e.witnesses) v = valNewQ(typeHasClassical(e.opened[i + 1]) ? ccg.boxIndex(ctypeSilqUnion, 2, v.creg, 1) : null, v.qreg);
		return v;
	}

	Value implExpr(ast_exp.TypeAnnotationExp e) {
		// assert(e.e.constLookup == e.constLookup);
		auto conv = ast_conv.typeExplicitConversion!true(e.e.type, e.type, e.annotationType, ast_ty.statedType(e.e)); // (the witnesses of unions also from the type that the program states for the operand, as in the analysis)
		assert(conv, format("bad conversion %s -> %s", e.e.type, e.type));
		auto late = ast_sem.readsOpenedWitnesses(e.t, e.e); // (the type mentions the witnesses of values that the expression opens, see `ast_exp.OpenExp`)
		if(!qcg.inType && !late) {
			genTypeExpr(e.t);
		}
		auto v = genExpr(e.e);
		if(!qcg.inType && late) {
			genTypeExpr(e.t);
		}
		return genConvert(conv, v);
	}

	Value implExpr(ast_exp.FieldExp e) {
		assert(e.f.name == "length", format("Unsupported field: %s", e.f.name));
		assert(e.type == ast_ty_Nt());
		assert(e.e.constLookup || !typeHasQuantum(e.e.type)); // (as for indexing)
		return valNewC(genLength(e.e.type, genClassicalPart(e.e)));
	}

	CReg genLength(Expression type, Value v) { // (of a value of type `type` with the classical part `v`)
		CReg r;
		auto ety = structureOf(type); // (the structure of the value of a type variable)
		if(auto tupTy = cast(ast_ty.TupleTy) ety) {
			r = ctx.literalInt(tupTy.types.length);
		} else if(auto vecTy = cast(ast_ty.VectorTy) ety) {
			r = getVectorLength(vecTy);
		} else if(auto arrTy = cast(ast_ty.ArrayTy) ety) {
			r = ccg.getArrayLength(v.creg);
		} else if(auto varTy = cast(ast_ty.VariadicTy) ety) {
			CReg rttis;
			variadicRTTIs(varTy, r, rttis);
		} else if(auto ut = cast(ast_ty.UnionTy) ety) { // (in a type, whose expressions are not opened, see `ast.semantic_.openOperand`)
			ScopeWriter sub;
			ast_ty.UnionTy u;
			auto member = unionOpen(ut, v.creg, sub, u);
			r = sub.genLength(u.cod, valNewC(member));
		} else {
			assert(false, format("Length of type %s", type));
		}
		return r;
	}

	Value implExpr(ast_exp.IteExp e) {
		if(ast_exp.conditionalType(e)) { // (as a value, it has the kind of both branches, see `ast.expression.withKnownKinds`)
			auto kind = ast_ty.joinTypes(ast_exp.branchType(e, true).type, ast_exp.branchType(e, false).type);
			if(kind != e.type) {
				auto wide = new ast_exp.IteExp(e.cond, e.then, e.othw);
				wide.loc = e.loc;
				wide.type = kind;
				wide.constLookup = e.constLookup;
				wide.setSemEvaluated();
				return implExpr(wide);
			}
		}
		// Pin evaluation of lengths etc. outside the if statement
		pinTypeDeep(e.type); // (the RTTI is completed lazily in this writer, possibly after a branch of a later `if` statement consumed a variable that the type mentions)

		if(ast_ty.isEmpty(e.cond.type)) {
			// The condition always aborts (e.g. an index out of bounds), so
			// neither branch runs.
			auto c = genExpr(e.cond);
			return valError(c.creg, e.type);
		}
		auto cond = genCond(e.cond);
		if(pendingAbort) { // (the condition aborts)
			if(cond.isQuantum) qcg.deallocError(cond.qreg);
			return valError(pendingAbort, e.type);
		}
		auto scThen = e.then.blscope_, scOthw = e.othw.blscope_;
		if(scThen && scThen.parent !is nscope && !cast(ast_scope.TypeScope)scThen) scThen = null;
		if(scOthw && scOthw.parent !is nscope && !cast(ast_scope.TypeScope)scOthw) scOthw = null;
		if((scThen is null) != (scOthw is null)) { scThen = null; scOthw = null; }
		ScopeWriter ifTrue, ifFalse;
		auto cw = ccg.code, i0 = cw.code[].length;
		genSplit(cond, ifFalse, scOthw, ifTrue, scThen);
		auto i1 = cw.code[].length;

		auto rTrue = ifTrue.genCompoundValue(e.then, null, e.type);
		auto i2 = cw.code[].length;
		auto rFalse = ifFalse.genCompoundValue(e.othw, null, e.type);
		auto i3 = cw.code[].length;
		auto abortTrue = ifTrue.pendingAbort, abortFalse = ifFalse.pendingAbort; // (a `let` within a branch aborts)
		if(!cond.isQuantum) {
			if(abortTrue || scThen && scThen.diverges) cw.markDiverging(i1, i2);
			if(abortFalse || scOthw && scOthw.diverges) cw.markDiverging(i2, i3);
		}
		ast_decl.Declaration[] eager;
		bool merges = scThen && !abortTrue && !abortFalse; // (as for `if` statements, e.g., the versions of a `once` function that the branches call, which is spent after them)
		if(merges) {
			scope loc = PushLocation(ctx, locEnd(e.loc));
			eager = genEagerMerges(cond, ifFalse, ifTrue, i1, i2, i3);
		}
		if(eager.length) interleaveBranches(cw, i0, i1, i2, i3, cw.code[].length);
		else if(scThen && scThen.interleave) interleaveBranches(cw, i0, i1, i2, i3);
		if(abortTrue && abortFalse || cond.isQuantum && (abortTrue || abortFalse)) { // (classical code under quantum control runs regardless of the condition)
			ifTrue.valDeallocError(rTrue);
			ifFalse.valDeallocError(rFalse);
			ifTrue.checkEmpty(true);
			ifFalse.checkEmpty(true);
			if(cond.isQuantum) {
				qcg.deallocError(cond.qreg);
				pendingAbort = abortTrue ? abortTrue : abortFalse;
			} else {
				if(!cond.value) swap(abortFalse, abortTrue);
				pendingAbort = ccg.cond(cond.creg, abortFalse, abortTrue);
			}
			return valError(pendingAbort, e.type);
		}
		auto r = valMerge(cond, rFalse, rTrue);
		if(scThen) {
			scope loc = PushLocation(ctx, locEnd(e.loc));
			if(abortTrue) mergePartialAbort(new ItePartialAbort(cond, abortTrue, ifFalse)); // (as for `if` statements, the versions of the branch that does not abort, under a classical condition)
			else if(abortFalse) mergePartialAbort(new ItePartialAbort(cond.invert(), abortFalse, ifTrue));
			else genMerge(cond, ifFalse, ifTrue, eager);
		} else {
			assert(!ifTrue.nscope || ifTrue.nscope.mergedVars.length == 0);
			assert(!ifFalse.nscope || ifFalse.nscope.mergedVars.length == 0);
		}
		ifTrue.checkEmpty(!!abortTrue);
		ifFalse.checkEmpty(!!abortFalse);

		if(cond.isQuantum) qcg.forget(cond.qreg);
		return r;
	}

	Value implExpr(ast_exp.LetExp e) {
		if(e.s.blscope_ && e.s.blscope_.parent !is nscope && !cast(ast_scope.TypeScope)e.s.blscope_) {
			auto sub = withBlock(e.s.blscope_); // (nested statements are generated against the `let`'s own scope)
			sub.scopeFree = true;
			bool aborted = false;
			auto r = sub.genCompoundValue(e.s, e.e, e.type, &aborted);
			sub.checkEmpty(aborted);
			if(aborted) pendingAbort = sub.pendingAbort;
			return r;
		}
		if(!e.s.blscope_) return genCompoundValue(e.s, e.e, e.type);
		auto sub = withBlock(e.s.blscope_);
		foreach(decl; sub.nscope.splitVars) {
			assert(decl.scope_ is sub.nscope);
			auto outer = decl.splitFrom;
			assert(outer.scope_ is nscope);
			assert(outer.splitInto == [decl]);
			if(moveLent(this, outer, sub, decl)) continue;
			sub.defineVar(decl, getVar(outer, false));
		}
		bool aborted = false;
		auto r = sub.genCompoundValue(e.s, e.e, e.type, &aborted);
		if(aborted) pendingAbort = sub.pendingAbort;
		if(!aborted) {
			foreach(decl; sub.nscope.mergedVars) {
				assert(decl.scope_ is sub.nscope);
				auto outer = decl.mergedInto;
				assert(outer.scope_ is nscope);
				assert(outer.mergedFrom == [decl]);
				if(moveLent(sub, decl, this, outer)) continue;
				defineVar(outer, sub.getVar(decl, false));
			}
		}
		sub.checkEmpty(aborted);
		return r;
	}

	CReg genDiverging(Expression[] es) {
		// evaluate `const` components first, as they may borrow variables consumed by others
		auto vs = new Value[es.length];
		foreach(i, sube; es) if(sube.constLookup) vs[i] = genExpr(sube);
		foreach(i, sube; es) if(!sube.constLookup) vs[i] = genExpr(sube);
		CReg witness = null;
		foreach(i, v; vs) {
			if(!witness && ast_ty.isEmpty(es[i].type)) witness = v.creg;
			else valDeallocError(v);
		}
		assert(witness, "no diverging component");
		return witness;
	}

	Value implExpr(ast_exp.TupleExp e) {
		if(ast_ty.isEmpty(e.type)) return valError(genDiverging(e.e), e.type);
		foreach(i, sube; e.e) {
			assert(sube.constLookup == e.constLookup || !typeHasQuantum(sube.type), format("tuple constLookup mismatch at %s; inner %s outer %s: %s item %s", sube.loc, sube.constLookup, e.constLookup, e, i));
		}
		Expression[] types;
		auto sub = genComponents(e, types);
		return valPack(types, sub);
	}

	Value[] genComponents(ast_exp.TupleExp e, out Expression[] types) { // (the values of the components of `e`, with the types of the components of its type)
		auto tt = e.type.isTupleTy();
		assert(tt && tt.length == e.e.length);
		types = iota(tt.length).map!(i => tt[i]).array;
		foreach(t; types) {
			if(mentionsTypeVariable(t)) pinType(t); // (before the components consume the type variables, e.g., `(x,a)` with `x:a`)
			else if(mentionsConsumed(t, e.e)) pinTypeDeep(t); // (also the other variables, e.g., `(x,move(n))` with `x:𝔹^n`)
		}
		return iota(e.e.length).map!(i => genExprAs(e.e[i], types[i])).array;
	}

	static bool mentionsConsumed(Expression ty, Expression[] es) { // (whether `es` consume a variable that `ty` mentions)
		ast_decl.Declaration[] mentioned;
		foreach(id; ast_ty.freeIdentifiers(ty)) if(id.meaning) mentioned ~= id.meaning;
		foreach(e; es) foreach(x; e.subexpressions) {
			auto id = cast(ast_exp.Identifier) x;
			if(id && id.meaning && !id.constLookup && !id.implicitDup && mentioned.canFind!(d => d is id.meaning)) return true;
		}
		return false;
	}

	static bool mentionsTypeVariable(Expression ty) { // (a variable whose value is a type, which the RTTI of `ty` reads, see `pinType`)
		foreach(id; ast_ty.freeIdentifiers(ty)) {
			auto vd = cast(ast_decl.VarDecl) id.meaning;
			if(vd && !vd.isToplevelDeclaration() && vd.vtype && ast_ty.isTypeTy(vd.vtype)) return true;
		}
		return false;
	}

	Value implExpr(ast_exp.VectorExp e) {
		auto vecType = cast(ast_ty.VectorTy)e.type;
		assert(vecType);
		// TODO: make second disjunct unnecessary
		assert(e.e.all!(ei => ei.constLookup == e.constLookup || ast_ty.isClassical(ei.type)));
		if(mentionsTypeVariable(vecType.next)) pinType(vecType.next); // (as for tuples)
		auto sub = e.e.map!(ei => genExprAs(ei, vecType.next)).array;
		size_t n = e.e.length;
		auto vec = valPack(vecType.next.repeat(n).array, sub);
		return vec;
	}

	Value implExpr(ast_exp.CallExp e) {
		if(e.isClassical_) {
			auto r = getSimpleRTTI(e);
			assert(r);
			return valNewC(r.packed);
		}

		if(e.isSquare) {
			switch(ast_sem.isPreludeCall(e)) {
				case "int":
				case "uint":
				case "\u2124mod":
				case "\u2124star": {
					if(!e.arg.isDeterministic()) return implNondetType(e);
					if(sharesCalls) genExpr(e.arg);
					auto r = getRTTI(e).packed; // (before its argument consumes variables that it mentions, as for `ast_exp.VectorTy`, e.g., `uint[move(n)]`)
					if(!qcg.inType && !sharesCalls) {
						genExpr(e.arg);
					}
					return valNewC(r);
				}
				default:
					break;
			}
		} else {
			// fast-path `dup`, `measure` to avoid RTTI
			// maybe consider `vector` as well?
			if(auto sube = cast(ast_exp.CallExp) e.e) {
				switch(ast_sem.isPreludeCall(sube)) {
					case "dup":
						assert(sube.isSquare, "non-[] call to dup");
						return genExprAs(e.arg, e.type);
					case "measure":
						assert(sube.isSquare, "non-[] call to measure");
						auto ty = sube.arg.eval();
						assert(e.type == ty.getClassical(), format("typeof(measure[t](e)) != classical(t) : %s != classical(%s)", e.type, ty));
						return valNewC(genMeasure(ty, genExprAs(e.arg, ty)));
					default:
						break;
				}
			}
		}

		bool shares = qcg.inType && !inStmt;
		if((shares || sharesCalls) && isTypeCall(e)) {
			auto ei = ctx.exprEval(e);
			if(isTypeCall(ei.expr)) {
				if(shares) return valNewC(typeCall(ei));
				if(auto p = cachedCall(ei, true)) return valNewC(p.value);
				auto r = genCallValue(e);
				cachedCalls[ei] = TypeCall(r.creg, true);
				return r;
			}
		}
		return genCallValue(e);
	}

	Value genCallValue(ast_exp.CallExp e) {
		final switch(ast_sem.isBuiltInCall(e)) {
			case ast_sem.BuiltIn.none:
				break;
			case ast_sem.BuiltIn.show:
			case ast_sem.BuiltIn.query:
				return valNewC(null);
			case ast_sem.BuiltIn.qabort:
				return valAllocError();
			case ast_sem.BuiltIn.dummy:
				return valNewQ(null, qcg.allocDummy(getQTypeRaw(e.type, null)));
			case ast_sem.BuiltIn.move:
				assert(false, "`move` is resolved during semantic analysis");
			case ast_sem.BuiltIn.pi:
				assert(false, format("cannot call %s", e));
		}

		if(ast_ty.isEmpty(e.arg.type)) {
			// the argument diverges, so the function is not called
			auto args = [e.arg];
			if(auto tpl = cast(ast_exp.TupleExp) e.arg) args = tpl.e;
			if(!e.e.constLookup) args = e.e ~ args;
			auto witness = genDiverging(args);
			if(e.newFunctionVar) defineVar(e.newFunctionVar, valError(witness, typeForDecl(e.newFunctionVar)));
			return valError(witness, e.type);
		}

		CallInfo ci = prepCall(e.e, e.arg, e.type, e.newFunctionVar, false, e.argumentsFirst);

		if(ci.makeClassical) {
			assert(!ci.hasQuantum, "quantum captures in make-classical call");
			auto newFunctionVar = ci.newFunctionVar;
			ci.newFunctionVar = null; // (the `spent` version is defined in this scope, not in the subfunction)

			auto subsc = subfuncScope(true);
			foreach(ref arg; ci.args) {
				arg.val = subsc.genPromote(arg.ty, arg.val.creg);
			}
			auto v = subsc.implCall(ci);
			auto r = subsc.genMeasure(ci.retType, v);
			auto f = subfuncPack("silq_cfunc", subsc, [r], []);

			if(r is ctx.intZero) r = new CReg(); // (the function returns the constant `0` for `uint[0]`, see `genMeasureUnit`)
			ccg.writeCOp(opCallAsClassicalIndirect, [r], [f]);
			if(newFunctionVar) {
				QReg[] qcArgs;
				defineVar(newFunctionVar, spentFunction(ci, qcArgs));
			}
			return valNewC(r);
		}

		auto r = implCall(ci);
		if(ci.convertTo) r = genSubtype(r, ci.retType, ci.convertTo);
		return r;
	}

	Value implCall(CallInfo ci) {
		string nameArg = null;
		CReg[] cArgs;
		QReg[] qcArgs, qiArgs;

		if(ci.targetF) {
			nameArg = ci.targetF.directName;
			auto cAp = appender!(CReg[]);
			auto qcAp = appender!(QReg[]);
			auto qiAp = appender!(QReg[]);
			cAp.put(ci.target.func.cCapR);
			if(hasConstCapture(ci.captureAnnotation)) {
				qcAp.put(ci.target.func.quantumCaptures(false));
			}
			if(hasMovedCapture(ci.captureAnnotation)) {
				qiAp.put(ci.target.func.quantumCaptures(true));
			}

			assert(ci.args.length == ci.targetF.params.length);
			assert(ci.args.length == ci.targetF.fd.params.length);
			foreach(i, param; ci.targetF.params) {
				auto arg = ci.args[i].val;
				if(param.hasClassical) cAp.put(arg.creg);
				if(param.hasQuantum) {
					if(param.isConst) qcAp.put(arg.qreg);
					else qiAp.put(arg.qreg);
				} else if(arg.hasQuantum) {
					// We've constant-folded the function but the frontend
					// hasn't constant-folded its argument type.
					if(!param.isConst) qcg.deallocUnit(arg.qreg);
				}
			}

			cArgs = cAp[];
			qcArgs = qcAp[];
			qiArgs = qiAp[];
		} else {
			packIndirect(ci, cArgs, qcArgs, qiArgs, false);
		}

		CReg[] cRet;
		QReg[] qRet;
		auto ret = valNewQ(ci.retType);
		putRet(ci.targetF, cRet, qRet, ret);

		if(ci.effect <= ast_ty.Annotation.none) {
			qcg.writeMOp(opCallMeasure(nameArg), cRet, qRet, cArgs, qcArgs, qiArgs);
		} else {
			ccg.writeCOp(opCallClassical(nameArg), cRet, cArgs);
			string op = ci.effect >= ast_ty.Annotation.qfree ? opCallQfree(nameArg) : opCallMfree(nameArg);
			qcg.writeQOp(op, qRet, cArgs, qcArgs, qiArgs);
		}
		assert(ci.captureAnnotation != ast_ty.CaptureAnnotation.spent, "attempted to call `spent` function");
		if(ci.newFunctionVar) {
			auto fval = spentFunction(ci, qcArgs);
			assert(fval, text(ci));
			defineVar(ci.newFunctionVar, fval);
		}
		qcg.forget(qcArgs);
		return ret;
	}

	// the `spent` version of the `once` function value called by `ci`, which keeps its `const` quantum captures (removed
	// from `qcArgs`)
	Value spentFunction(ref CallInfo ci, ref QReg[] qcArgs) {
		auto targetC = ci.target.creg;
		CReg spentC() { // (the classical part of the spent version of a quantum function value)
			auto funcC = ccg.qfuncInner2(targetC);
			auto qtypeConst = ccg.qfuncQType2(targetC)[0];
			return ccg.qfuncPack(funcC, qtypeConst);
		}
		if(ci.targetF) {
			assert(ci.target.hasClassical);
			assert(!!ci.target.func.info);
			auto fval = Value.newReg(spentC(), null);
			fval.func = ci.target.func.getSpent(ccg, qcg);
			qcArgs = qcArgs[fval.func.qCapConstR.length .. $];
			return fval;
		}
		assert(!ci.target.func.info);
		if(!ci.hasQuantum) return ci.target;
		auto qcCap = qcArgs[0];
		qcArgs = qcArgs[1 .. $];
		return Value.newReg(spentC(), qcCap);
	}

	ast_sem.ExpSemContext semContext(bool isConst) {
		auto cur = this;
		auto lookupScope = cur.nscope;
		while(!lookupScope) {
			cur = cur.parent;
			lookupScope = cur.nscope;
		}
		return ast_sem.ExpSemContext(
			lookupScope,
			isConst ? ast_sem.ConstResult.yes : ast_sem.ConstResult.no,
			qcg.inType && !inStmt ? ast_sem.InType.yes : ast_sem.InType.no,
		);
	}

	Value implExpr(ast_exp.CatExp e) {
		Value v1 = genExpr(e.e1);
		Value v2 = genExpr(e.e2);
		return genConcat(e.type, v1, e.e1.type, v2, e.e2.type);
	}

	Value genConcat(Expression ty, Value lhsV, Expression lhsTy, Value rhsV, Expression rhsTy) {
		auto outerTy = ty, outerLhsTy = lhsTy, outerRhsTy = rhsTy;
		ty = structureOf(ty);
		lhsTy = structureOf(lhsTy);
		rhsTy = structureOf(rhsTy);
		lhsV = opened(lhsV, outerLhsTy, lhsTy);
		rhsV = opened(rhsV, outerRhsTy, rhsTy);
		if(ast_ty.isEmpty(ty)) {
			if(ast_ty.isEmpty(lhsTy)) return lhsV;
			if(ast_ty.isEmpty(rhsTy)) return rhsV;
			assert(false, "non-bottom concatentation is bottom");
		}
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			return implCatTuple(tupTy, lhsV, lhsTy, rhsV, rhsTy);
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			return implCatVector(vecTy, lhsV, lhsTy, rhsV, rhsTy);
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			return implCatArray(arrTy, lhsV, lhsTy, rhsV, rhsTy);
		}
		assert(false, format("concatenation result %s", ty));
	}

	Value implCatTuple(ast_ty.TupleTy ty, Value lhsV, Expression lhsRawTy, Value rhsV, Expression rhsRawTy) {
		auto lhsTy = lhsRawTy.isTupleTy();
		if (!lhsTy) lhsTy = lhsRawTy.eval().isTupleTy();
		assert(!!lhsTy, format("not a tuple type: %s", lhsRawTy));
		auto rhsTy = rhsRawTy.isTupleTy();
		if (!rhsTy) lhsTy = lhsRawTy.eval().isTupleTy();
		assert(!!rhsTy, format("not a tuple type: %s", rhsRawTy));

		auto lhsTypes = iota(lhsTy.length).map!(i => lhsTy[i]).array;
		auto rhsTypes = iota(rhsTy.length).map!(i => rhsTy[i]).array;
		assert(ty.types == lhsTypes ~ rhsTypes, format("tuple concat: %s ~ %s != %s", lhsTypes, rhsTypes, ty.types));

		Value[] lhsVs = valUnpack(lhsTypes, lhsV);
		Value[] rhsVs = valUnpack(rhsTypes, rhsV);
		return valPack(ty.types, lhsVs ~ rhsVs);
	}

	Value implCatVector(ast_ty.VectorTy ty, Value lhsV, Expression lhsTy, Value rhsV, Expression rhsTy) {
		auto aTy = ast_ty.arrayTy(ty.next);
		auto r = implCatArray(aTy, lhsV, lhsTy, rhsV, rhsTy);
		CReg len;
		return genNoopConvert(valArrayToVector(ty.next, len, r), null, ty); // (the length of the result can be `0` by its type where those of the operands are not, e.g., `𝔹^2 ~ 𝔹^(0 sub 2)`, whose subtraction aborts before)
	}

	Value implCatArray(ast_ty.ArrayTy ty, Value lhsV, Expression lhsTy, Value rhsV, Expression rhsTy) {
		lhsV = genSubtype(lhsV, lhsTy, ty);
		rhsV = genSubtype(rhsV, rhsTy, ty);
		return valArrayCat(ty.next, lhsV, rhsV);
	}

	Value implExpr(TokenType op)(UnaryExp!op e){
		static if(op == Tok!"-") if(auto r = constantNegation(e, e.e)) return r;
		auto lowered = ast_low.getLowering(e, semContext(e.constLookup));
		assert(lowered, format("Failed to lower expression: %s", e));
		return genExprAs(lowered, e.type);
	}

	Value implExpr(TokenType op)(BinaryExp!op e) if(op != Tok!opConcat && op != Tok!opDefine && op != Tok!opComma && !is(BinaryExp!op: ast_exp.AAssignExp)) {
		if(ast_ty.isEmpty(e.type) && ast_ty.isEmpty(e.e1.type)) {
			auto v1 = genExpr(e.e1);
			auto v2 = genExpr(e.e2);
			valDeallocError(v2);
			return v1;
		}
		auto lowered = ast_low.getLowering(e, semContext(e.constLookup));
		assert(lowered, format("Failed to lower expression: %s", e));
		return genExprAs(lowered, e.type);
	}

	Value implExpr(ast_exp.AssertExp e) {
		if(ast_ty.isEmpty(e.type)) {
			return valAbort(e.type);
		}
		assert(e.e.constLookup);
		assert(e.type == ast_ty.unit(), "abort(non-false) must return unit");
		auto v = genExprAs(e.e, ast_ty.Bool(true));
		ccg.checkBool(true, v.creg);
		return valNewC(null);
	}

	Value openedForLhs(Value v, ref Expression rhsType, Expression lhsType) { // (opens the unions whose members the left-hand side has, also in components, e.g., the version after a lowered `do`-`while` loop, which the analysis relates to the witness that the call of the function of the loop declares, see `ast.semantic_.bindExitWitnesses`)
		if(!rhsType || !lhsType || rhsType == lhsType || ast_conv.typeExplicitConversion!true(rhsType, lhsType, ast_exp.TypeAnnotationType.coercion)) return v;
		if(auto ut = cast(ast_ty.UnionTy) rhsType) {
			if(cast(ast_ty.UnionTy) lhsType) return v;
			ast_ty.UnionTy u;
			auto w = ast_ty.unionWitness(lhsType, ut, u);
			if(!w) return v;
			auto member = u.name ? u.cod.substitute(u.name, w) : u.cod;
			v = valNewQ(typeHasClassical(member) ? ccg.boxIndex(ctypeSilqUnion, 2, v.creg, 1) : null, v.qreg);
			rhsType = member;
			return openedForLhs(v, rhsType, lhsType);
		}
		auto rt = rhsType.isTupleTy(), lt = lhsType.isTupleTy();
		if(!rt || !lt || rt.length != lt.length) return v;
		if(!ast_ty.componentPairs(rt, lt).any!(pair => cast(ast_ty.UnionTy) pair.a && !cast(ast_ty.UnionTy) pair.b)) return v;
		auto types = iota(rt.length).map!(i => rt[i]).array;
		auto parts = valUnpack(types, v);
		foreach(i; 0 .. rt.length) parts[i] = openedForLhs(parts[i], types[i], lt[i]);
		rhsType = ast_ty.tupleTy(types);
		return valPack(types, parts);
	}

	static Expression assignedType(Expression lhs) { // (of the variables: the analysis of the copy of an assigned tuple weakens the types of those that mention other variables of the tuple, as for a value, see `ast.semantic_.weakenHeld` and `implStmt(ast_exp.AssignExp)`, e.g., `⋃[n:!ℕ]. !ℕ^(1+n)` for `v:!ℕ^(1+w.length)` in `(v,w)=(u,v);`)
		auto tpl = cast(ast_exp.TupleExp) lhs;
		if(!tpl || !tpl.e.any!(x => cast(ast_exp.TypeAnnotationExp) x || cast(ast_exp.TupleExp) x)) return lhs.type;
		Expression[] types;
		foreach(x; tpl.e) {
			while(auto tae = cast(ast_exp.TypeAnnotationExp) x) x = tae.e;
			types ~= assignedType(x);
		}
		return ast_ty.tupleTy(types);
	}

	void genLhs(Expression lhs, Value rhs, Expression rhsType) {
		while(auto lhsE = cast(ast_exp.TypeAnnotationExp) lhs) {
			lhs = lhsE.e;
			if(cast(ast_exp.TypeAnnotationExp) lhs) { // (first the conversion of the outer annotation, e.g., the check that a value is not negative for `(b coerce !𝔹) coerce !ℕ`)
				rhs = genCoerce(rhs, rhsType, lhsE.type);
				rhsType = lhsE.type;
			}
		}
		if(auto ce = cast(ast_exp.CallExp) lhs)
			return implLhs(ce, rhs, rhsType); // TODO: ok?
		auto lhsType = assignedType(lhs);
		rhs = openedForLhs(rhs, rhsType, lhsType);
		// TODO: Is coerce the right thing here?
		rhs = genCoerce(rhs, rhsType, lhsType);
		return ast_exp.dispatchExp!((auto ref lhs) => this.implLhs(lhs, rhs))(lhs);
	}

	static bool requiresClassicalization(Expression from, Expression to) {
		if(!from || !to) return false;
		if(!typeHasQuantum(to)) return typeHasQuantum(from) && typeHasClassical(to); // (not for a type without components, e.g., `𝔹^0` from a type variable `a` with the value `𝔹^n` where `n=0`: the conversion releases the quantum part, which has length `0`)
		auto ft = from.isTupleTy(), tt = to.isTupleTy();
		if(ft && tt && ft.length == tt.length)
			return ast_ty.componentPairs(ft, tt).any!(pair => requiresClassicalization(pair.a, pair.b));
		Expression fe, te;
		if(auto fa = cast(ast_ty.ArrayTy) from) fe = fa.next;
		else if(auto fv = cast(ast_ty.VectorTy) from) fe = fv.next;
		if(fe && !ft && tt) return tt.runs.any!(run => requiresClassicalization(fe, run.type));
		if(auto ta = cast(ast_ty.ArrayTy) to) te = ta.next;
		else if(auto tv = cast(ast_ty.VectorTy) to) te = tv.next;
		if(fe && te) return requiresClassicalization(fe, te);
		return false;
	}

	Value genReverseCoerceForget(Value v, Expression fromTy, Expression toTy, CReg fwdC) {
		if(fromTy == toTy) return v;
		if(!requiresClassicalization(fromTy, toTy)) return genCoerce(v, fromTy, toTy);
		if(!typeHasQuantum(toTy)) {
			auto tmp = genPromote(fromTy, fwdC);
			valUndup(v, tmp);
			valForget(tmp);
			return valNewC(fwdC);
		}
		auto ft = fromTy.isTupleTy(), tt = toTy.isTupleTy();
		if(!ft && tt) {
			// coerce to a vector of the right length first (e.g., `𝔹[]` to `𝔹^2` for `𝔹 × !𝔹`)
			Expression fe;
			if(auto fa = cast(ast_ty.ArrayTy) fromTy) fe = fa.next;
			else if(auto fv = cast(ast_ty.VectorTy) fromTy) fe = fv.next;
			assert(!!fe);
			auto vecTy = ast_ty.vectorTy(fe, tt.length);
			return genReverseCoerceForget(genCoerce(v, fromTy, vecTy), vecTy, toTy, fwdC);
		}
		if(ft && tt && ft.length == tt.length) {
			size_t n = ft.length;
			auto fromTypes = iota(n).map!(i => ft[i]).array;
			auto toTypes = iota(n).map!(i => tt[i]).array;
			auto items = valUnpack(fromTypes, v);
			foreach(i; 0 .. n) {
				CReg subFwd = typeHasClassical(toTypes[i])
					? ccg.boxIndex(ctypeSilqTuple, n, fwdC, i) : null;
				items[i] = genReverseCoerceForget(items[i], fromTypes[i], toTypes[i], subFwd);
			}
			return valPack(toTypes, items);
		}
		return genCoerce(v, fromTy, toTy);
	}

	void implLhs(ast_exp.Identifier e, Value v) {
		auto var = e.meaning;
		assert(cast(ast_decl.VarDecl) var, "LHS of assignment not VarDecl");
		defineVar(var, v);
	}

	void implLhs(ast_exp.TupleExp e, Value v) {
		auto tupTy = assignedType(e).isTupleTy();
		assert(tupTy);
		size_t n = tupTy.length;
		assert(n == e.length);
		Value[] res = valUnpack(iota(n).map!(i => tupTy[i]).array, v);
		for(size_t i = 0; i < n; i++) {
			genLhs(e.e[i], res[i], tupTy[i]);
		}
	}

	void implLhs(ast_exp.VectorExp e, Value v) {
		auto vecTy = cast(ast_exp.VectorTy)e.type;
		assert(vecTy);
		auto itemTy = vecTy.next;
		size_t n = e.e.length;
		Value[] res = valUnpack(itemTy.repeat(n).array, v);
		for(size_t i = 0; i < n; i++) {
			genLhs(e.e[i], res[i], itemTy);
		}
	}

	void implLhs(ast_exp.CallExp e, Value rhs, Expression rhsType = null) {
		assert(!e.isClassical_);
		assert(!!rhs);
		bool classicalize = rhsType !is null && requiresClassicalization(rhsType, e.type);
		Value ret = classicalize ? rhs : (rhsType !is null ? genCoerce(rhs, rhsType, e.type) : rhs);
		assert(!!ret);

		// fast-path `dup` to avoid RTTI
		if(!e.isSquare) {
			if(auto sube = cast(ast_exp.CallExp) e.e) {
				switch(ast_sem.isPreludeCall(sube)) {
					case "dup":
						assert(sube.isSquare, "non-[] call to dup");
						assert(sube.arg.eval() == e.type, "typeof(dup[t](e)) != t");
						Value tmp = genExprAs(e.arg, e.type);
						if(classicalize) {
							genReverseCoerceForget(rhs, rhsType, e.type, tmp.creg);
						}else{
							valUndup(ret, tmp);
						}
						valForget(tmp);
						return;
					default:
						break;
				}
			}

			switch(ast_sem.isBuiltInCall(e)) {
				case ast_sem.BuiltIn.qabort:
					return valDeallocError(ret);
				case ast_sem.BuiltIn.dummy:
					return qcg.deallocDummy(getQTypeRaw(e.type, null), ret.qreg);
				default:
					break;
			}
		}

		assert(!e.newFunctionVar);
		if(ast_ty.isEmpty(e.arg.type)) {
			auto callTy = cast(ast_ty.ProductTy) e.e.type;
			assert(!!callTy);
			auto isConst = callTy.isConstForReverse();
			Expression[] args = [e.arg], params = [callTy.dom];
			bool split = false;
			if(auto tpl = cast(ast_exp.TupleExp) e.arg) {
				if(auto tdom = callTy.dom.isTupleTy()) {
					if(callTy.isTuple && tpl.e.length == tdom.length) {
						split = true;
						args = tpl.e;
						params = iota(tdom.length).map!(i => tdom[i]).array;
					}
				}
			}
			bool constAt(size_t i) { return split ? isConst[i] : isConst.all; }
			auto constArgs = iota(args.length).filter!constAt.map!(i => args[i]).array;
			if(constArgs.any!(a => ast_ty.isEmpty(a.type))) {
				// a `const` argument diverges, so the function is not called
				auto witness = genDiverging(constArgs);
				valDeallocError(ret);
				foreach(i, arg; args) if(!constAt(i)) genLhs(arg, valError(witness, params[i]), params[i]);
				return;
			}
		}
		CallInfo ci = prepCall(e.e, e.arg, e.type, null, true);
		assert(!ci.makeClassical, "TODO reversed make-classical");

		string nameArg = null;
		CReg[] cArgs;
		QReg[] qcArgs, qiArgs;
		void delegate() unpackCb;
		if(ci.targetF) {
			nameArg = ci.targetF.directName;
			auto cAp = appender!(CReg[]);
			auto qcAp = appender!(QReg[]);
			auto qiAp = appender!(QReg[]);
			cAp.put(ci.target.func.cCapR);
			if(hasConstCapture(ci.captureAnnotation)) {
				qcAp.put(ci.target.func.quantumCaptures(false)); // (e.g., `reverse(f)(z):=…` for `f` with `const` quantum captures)
			}
			assert(!ci.target.func.qCapMovedR.length, "reverse call with moved captures");

			assert(ci.args.length == ci.targetF.params.length);
			assert(ci.args.length == ci.targetF.fd.params.length);
			foreach(i, param; ci.targetF.params) {
				auto arg = ci.args[i].val;
				if(param.hasClassical) cAp.put(arg.creg);
				if(param.hasQuantum) {
					if(param.isConst) qcAp.put(arg.qreg);
					else qiAp.put(arg.qreg);
				} else if(arg.hasQuantum) {
					// We've constant-folded the function but the frontend
					// hasn't constant-folded its argument type.
					if(!param.isConst) qcg.allocUnit(arg.qreg);
				}
			}

			cArgs = cAp[];
			qcArgs = qcAp[];
			qiArgs = qiAp[];
		} else {
			unpackCb = packIndirect(ci, cArgs, qcArgs, qiArgs, true);
		}

		CReg[] cRet, cRet2;
		QReg[] qRet;

		assert(ci.effect > ast_ty.Annotation.none, "reverse call not mfree");

		if(classicalize) {
			assert(typeHasClassical(e.type), "reverse-coerce without classical return component");
			cRet2 = [new CReg()];
			ccg.writeCOp(opCallClassical(nameArg), cRet2, cArgs);
			ret = genReverseCoerceForget(rhs, rhsType, e.type, cRet2[0]);
			putRet(ci.targetF, cRet, qRet, ret);
		} else {
			putRet(ci.targetF, cRet, qRet, ret);

			if (cRet) {
				cRet2 = [new CReg()];
			}
			ccg.writeCOp(opCallClassical(nameArg), cRet2, cArgs);
			if (cRet) {
				ccg.assumeEqual(cRet[0], cRet2[0]);
			}
		}
		if(ci.effect < ast_ty.Annotation.qfree || qRet.any!(r => !!r) || qiArgs[].any!(r => !!r)) {
			string op = ci.effect >= ast_ty.Annotation.qfree ? opCallQfreeRev(nameArg) : opCallMfreeRev(nameArg);
			qcg.writeQOp(op, qiArgs, cArgs, qcArgs, qRet);
		}
		qcg.forget(qcArgs);
		if(unpackCb) unpackCb();

		foreach(i, arg; ci.args) {
			if(!arg.isConst) {
				genLhs(arg.expr, arg.val, arg.ty);
			}
		}
	}

	void implLhs(ast_exp.CatExp e, Value ret) {
		auto ty = structureOf(e.type);
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			return implUncatTuple(tupTy, e.e1, e.e2, ret);
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			return implUncatVector(vecTy, e.e1, e.e2, ret);
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			return implUncatArray(arrTy, e.e1, e.e2, ret);
		}
		if(ast_ty.isEmpty(ty)) { // e.g. splitting a container of uninhabited element type
			// unreachable: the components carry classical error witnesses
			genLhs(e.e1, valAbort(e.e1.type), e.e1.type);
			genLhs(e.e2, valAbort(e.e2.type), e.e2.type);
			return;
		}
		assert(false, format("can't unconcatenate %s", ty));
	}

	void implUncatTuple(ast_ty.TupleTy ty, Expression lhs, Expression rhs, Value ret) {
		auto lhsN = knownLength(lhs, false).asIntegerConstant(true).get().to!size_t();
		auto rhsN = knownLength(rhs, false).asIntegerConstant(true).get().to!size_t();
		assert(lhsN + rhsN == ty.types.length);

		auto items = valUnpack(ty.types, ret);
		auto lhsTy = ty.types[0..lhsN];
		auto rhsTy = ty.types[lhsN..$];
		auto lhsVal = valPack(lhsTy, items[0..lhsN]);
		auto rhsVal = valPack(rhsTy, items[lhsN..$]);
		genLhs(lhs, lhsVal, ast_ty.tupleTy(lhsTy));
		genLhs(rhs, rhsVal, ast_ty.tupleTy(rhsTy));
	}

	void implUncatVector(ast_ty.VectorTy ty, Expression lhs, Expression rhs, Value ret) {
		auto lhsLen = knownLength(lhs, false);
		assert(lhsLen, format("no length for LHS: %s", lhs));
		auto lhsTy = ast_ty.vectorTy(ty.next, lhsLen.eval());
		CReg lhsN = getVectorLength(lhsTy);

		auto rhsLen = knownLength(rhs, false);
		assert(rhsLen, format("no length for RHS: %s", rhs));
		auto rhsTy = ast_ty.vectorTy(ty.next, rhsLen.eval());
		CReg rhsN = getVectorLength(rhsTy);

		CReg totN = getVectorLength(ty);

		Value lhsVal, rhsVal;
		valVectorUncat(lhsVal, rhsVal, ty.next, lhsN, rhsN, totN, ret);
		genLhs(lhs, lhsVal, lhsTy);
		genLhs(rhs, rhsVal, rhsTy);
	}

	void implUncatArray(ast_ty.ArrayTy ty, Expression lhs, Expression rhs, Value ret) {
		void trySetLen(out Expression ty, out CReg len, Expression itemTy, Expression val) {
			auto le = knownLength(val, false);
			if(!le) return;
			auto t = ast_ty.vectorTy(itemTy, le.eval());
			ty = t;
			len = getVectorLength(t);
		}

		Expression lhsTy = null, rhsTy = null;
		CReg lhsN = null, rhsN = null;
		trySetLen(lhsTy, lhsN, ty.next, lhs);
		trySetLen(rhsTy, rhsN, ty.next, rhs);
		assert(lhsN || rhsN);

		CReg totN;
		ret = valArrayToVector(ty.next, totN, ret);
		if(lhsN && rhsN) {
			ccg.checkEqInt(true, totN, ccg.intAdd(lhsN, rhsN));
		}
		if(!lhsN) {
			lhsN = ccg.intSub(totN, rhsN);
			ccg.checkLeInt(true, ctx.intZero, lhsN);
		}
		if(!rhsN) {
			rhsN = ccg.intSub(totN, lhsN);
			ccg.checkLeInt(true, ctx.intZero, rhsN);
		}

		Value lhsVal, rhsVal;
		valVectorUncat(lhsVal, rhsVal, ty.next, lhsN, rhsN, totN, ret);
		if(!lhsTy) {
			lhsVal = valVectorToArray(lhsN, lhsVal);
			lhsTy = ty;
		}
		genLhs(lhs, lhsVal, lhsTy);
		if(!rhsTy) {
			rhsVal = valVectorToArray(rhsN, rhsVal);
			rhsTy = ty;
		}
		genLhs(rhs, rhsVal, rhsTy);
	}

	void implLhs(ast_exp.IndexExp e, Value v) {
		assert(false, format("TODO LHS %s: %s; type=%s, etype=%s", typeid(e).name, e, e.type, e.e.type));
	}

	// expression kinds that cannot appear in lvalue position (asserted
	// unreachable); kinds added to expKinds must be classified here (or given
	// an implLhs overload) for this module to compile
	alias nonLhsKinds=AliasSeq!(
		ast_exp.IteExp,ast_exp.AssertExp,ast_exp.LiteralExp,ast_exp.LetExp,ast_exp.LambdaExp,
		ast_exp.ForgetExp,ast_exp.FieldExp,ast_exp.SliceExp,ast_exp.TypeAnnotationExp,ast_exp.OpenExp,
		ast_exp.UPlusExp,ast_exp.UMinusExp,ast_exp.UNotExp,ast_exp.UBitNotExp,
		ast_exp.AddExp,ast_exp.SubExp,ast_exp.NSubExp,ast_exp.MulExp,ast_exp.DivExp,
		ast_exp.IDivExp,ast_exp.ModExp,ast_exp.PowExp,
		ast_exp.BitOrExp,ast_exp.BitXorExp,ast_exp.BitAndExp,
		ast_exp.AndThenExp,ast_exp.OrElseExp,ast_exp.OrExp,ast_exp.XorExp,ast_exp.AndExp,
		ast_exp.LtExp,ast_exp.LeExp,ast_exp.GtExp,ast_exp.GeExp,ast_exp.EqExp,ast_exp.NeqExp,
		ast_exp.VectorForExp,
		ast_exp.ClassicalTy,ast_exp.ProductTy,ast_exp.ArrayTy,ast_exp.TupleTy,ast_exp.VectorTy,
		ast_exp.VariadicTy,ast_exp.TypeTy,ast_exp.QNumericTy,ast_exp.BottomTy,ast_exp.NumericTy,
		ast_exp.StringTy,ast_exp.UnionTy
	);
	void implLhs(T)(T e, Value v) if(ast_exp.isOneOf!(T,nonLhsKinds)) {
		assert(false, format("unknown LHS %s: %s; type=%s", typeid(e).name, e, e.type));
	}


	void forgetUncomputedAtSplit() { // (the versions that a `forget` after the merges of the branch uncomputes, before the branch consumes what they depend on; their empty placeholders reach the `forget`)
		if(!nscope) return;
		foreach(outer; nscope.uncomputedAtSplitByForget) {
			auto p = vars.getPtr(outer.getId);
			if(!p || !p.value) continue;
			assert(!p.borrowed, format("Variable %s uncomputed while borrowed", outer.getId.str));
			auto d = p.decl;
			auto v = getVar(d, false);
			if(v.hasQuantum) {
				valForget(valNewQ(null, v.qreg));
				v = valNewQ(v.creg, qcg.allocUnit());
			}
			defineVar(d, v);
		}
	}

	Result genCompoundStmt(ast_exp.CompoundExp e) {
		assert(nscope);
		assert(nscope == e.blscope_);
		e.blscope_.numCurrentFacts = e.blscope_.numEntryFacts;
		scope(exit) e.blscope_.numCurrentFacts = size_t.max;
		forgetUncomputedAtSplit();
		foreach(decl; nscope.forgottenVarsOnEntry) {
			if(dropLent(decl, nscope.diverges)) continue;
			forgetVar(decl, getVar(decl, false));
		}
		auto r = genStmts(e.s);
		e.blscope_.numCurrentFacts = size_t.max;
		scope loc = PushLocation(ctx, e.loc);
		auto w = this; // (of the paths that pass: after a conditional return, those under the condition that it does not return, as for the statements after it, see `genStmts`)
		if(r.isConditionalReturn) {
			w = r.retCond.invert().addToScope(nscope, this);
			w.vars = vars;
		}
		if(r.mayPass) foreach(decl; nscope.mergedVars) { // (the merge converts them after the forgets, e.g., from `𝔹^n` for a local `n`)
			auto ty = typeForDecl(decl);
			if(ty) foreach(id; ast_ty.freeIdentifiers(ty)) {
				if(id.meaning && nscope.forgottenVars.canFind!(d => d is id.meaning || d.isSplitFrom(id.meaning))) { // (or for a version of a variable from outside of the block, e.g., `n` in `x:𝔹^n` if the other branch consumes `n`)
					w.pinTypeDeep(ty);
					break;
				}
			}
		}
		if(w !is this) { // (the merge converts them in this writer, after `CondRet.replaceCondRet`)
			auto c = r.retCond.invert();
			carryPinned(w, c.condC ? CondAny(c.condC) : CondAny(c.condQ));
		}
		foreach(decl; nscope.forgottenVars) {
			if(ast_ty.readByMerge(decl)) continue; // (classical: the merge reads it to convert the merged variables whose types mention it into unions, see `ast.type.eliminateVariables`)
			if(!r.mayPass) {
				// (the statements after the return or abort, which may define the variable, are not generated)
				auto p = vars.getPtr(decl.getId);
				if(!p || !p.value || p.decl !is decl) continue;
			}
			if(w.dropLent(decl, !r.mayPass)) continue;
			Value v = w.getVar(decl, false);
			if(!v.hasQuantum) continue;
			if(!r.mayPass) qcg.deallocError(v.qreg);
			else w.forgetVar(decl, v);
		}
		if(w !is this) vars = w.vars;
		return r;
	}

	bool onAbortingPath(Id name) { // (within a block that aborts on all of its paths, nested in the writer that keeps the value of the borrowed variable, see `genSplit`)
		for(auto w = this; w; w = w.parent) {
			if(auto bs = cast(ast_scope.BlockScope) w.nscope) if(bs.diverges) return true;
			auto p = w.vars.getPtr(name);
			if(p && p.value && !p.borrowed) return false;
		}
		return false;
	}

	static bool moveLent(ScopeWriter from, ast_decl.Declaration d, ScopeWriter to, ast_decl.Declaration nd) { // (into or out of a nested block, a version that an enclosing writer keeps, see `genSplit`)
		auto p = from.vars.getPtr(d.getId);
		if(!p || !p.value || !p.borrowed || p.decl !is d) return false;
		to.vars[nd.getId] = Variable(nd, p.value, null, true);
		to.debugVar(nd, p.value);
		p.value = null;
		p.borrowed = false;
		return true;
	}

	void unlend(ref Variable var) { // (a version that an enclosing writer keeps, see `genSplit`, whose components a borrow or a write-back swaps: on a path that aborts under quantum control, those of a copy, as for a use that consumes it, see `getVar`)
		if(!var.borrowed) return;
		assert(onAbortingPath(var.decl.getId), format("Variable %s swapped while borrowed", var.decl.getId.str));
		var.value = valDup(var.value);
		var.borrowed = false;
	}

	bool dropLent(ast_decl.Declaration decl, bool aborts) { // (a version that an enclosing writer keeps, see `genSplit`, which a path that aborts does not need)
		auto p = vars.getPtr(decl.getId);
		if(!p || !p.value || !p.borrowed) return false;
		assert(aborts, format("Variable %s forgotten while borrowed", decl.getId.str));
		p.value = null;
		p.borrowed = false;
		return true;
	}

	Result genStmts(Expression[] stmts, Result result = Result.passes(), ItePartialReturn first = null) {
		assert(nscope || parent);
		Result combineResults(Result ra, Result rb, ScopeWriter scB) {
			if(ra.isReturn || ra.isAbort || rb.isPass) {
				return ra;
			}
			if(ra.isPass) {
				if(rb.isReturn || rb.isAbort) {
					scB.checkEmpty(rb.isAbort);
				}
				return rb;
			}
			assert(ra.isConditionalReturn);
			if(rb.isAbort && ra.retCond.condQ) { // (classical code under quantum control runs regardless of the condition)
				scB.checkEmpty(true);
				deallocErrorQuantumRet(ra.retCond, ra.retValue);
				checkEmpty(false);
				auto ccA = ra.retCond.condC;
				if(!ccA) return Result.aborts(rb.abortWitness);
				auto vb = withCond(nscope, CondAny(ccA.invert())).valError(rb.abortWitness, nscope.getFunction().ret);
				return Result.returns(CondRet(ccA).valMerge(RetValue(vb), RetValue(ra.retValue.classicalRet), this));
			}
			if(rb.isReturn || rb.isAbort) {
				auto vb = rb.asValue(scB, nscope.getFunction().ret);
				scB.checkEmpty(rb.isAbort);
				auto vc = ra.retCond.valMerge(vb, ra.retValue, this);
				ra.forgetCond(this);
				checkEmpty(false);
				return Result.returns(vc);
			}
			assert(rb.isConditionalReturn);
			if(!ra.retValue.quantumRet && !rb.retValue.classicalRet) {
				assert(!ra.retCond.condQ && !rb.retCond.condC);
				return Result.conditionallyReturns(
					RetValue(ra.retValue.classicalRet, rb.retValue.quantumRet),
					CondRet(ra.retCond.condC, rb.retCond.condQ)
				);
			}
			auto cA = ra.retCond, cB = rb.retCond;
			auto rvA = ra.retValue, rvB = rb.retValue;
			if(rvA.quantumRet && cB.condC) { // (where `B` returns classically, the combination returns classically)
				scB.splitAllCarried(); // (before the conditions of the values change)
				// combine the quantum part of `A` with `B` first, then the classical part of `A` with the result
				auto ccA = cA.condC;
				auto w = ccA ? withCond(nscope, CondAny(ccA.invert())) : this;
				auto cqA = cA.condQ, rqA = rvA.quantumRet;   // [cqA] (relative to `w`)
				auto ccB = cB.condC, rcB = rvB.classicalRet; // [!cqA,ccB]
				auto cqB = cB.condQ, rqB = rvB.quantumRet;   // [!cqA,!ccB,cqB]
				assert(cqA && rcB);
				auto qA = CondAny(cqA), inC = CondAny(ccB), outC = CondAny(ccB.invert());
				auto wq = w.withCond(w.nscope, outC), wqB = scB.withCond(scB.nscope, outC);

				Value rqA0, rqA1;
				w.withCond(w.nscope, qA).valSplit(inC, rqA0, rqA1, rqA); // [cqA,!ccB], [cqA,ccB]
				auto cret = w.withCond(w.nscope, inC).valMerge(qA, rcB, rqA1); // [ccB]

				bool v = cqB ? cqB.value : true;
				auto cqF = cqB ? wqB.qcg.dup(cqB.reg) : wqB.qcg.allocQubit(false); // [!cqA,!ccB]
				auto cqT = wq.qcg.withCond(qA).allocQubit(v); // [cqA,!ccB]
				auto condQ = CondQ(wq.qcg.merge(qA, cqF, cqT), v); // [!ccB]
				auto inQ = CondAny(condQ), outQ = CondAny(condQ.invert());

				rqA0 = wq.withCond(wq.nscope, qA).valAddCond(inQ, rqA0); // [!ccB,cqA,condQ]
				if(rqB) {
					rqB = wqB.withCond(wqB.nscope, CondAny(cqB)).valAddCond(inQ, rqB); // [!cqA,!ccB,cqB,condQ]
					rqB = wqB.withCond(wqB.nscope, inQ).valRemoveCond(CondAny(cqB), rqB); // [!cqA,!ccB,condQ]
				} else rqB = Value.newReg(rqA0.creg, rqA0.hasQuantum ? wqB.qcg.withCond(inQ).allocError() : null); // (unreachable)
				auto qret = wq.withCond(wq.nscope, inQ).valMerge(qA, rqB, rqA0); // [!ccB,condQ]

				foreach(name, ref var; scB.vars) {
					if(!var.value || !var.value.hasQuantum) continue;
					auto qreg = var.value.qreg; // [!cqA,!ccB,!cqB]
					if(cqB) {
						qreg = wqB.qcg.withCond(CondAny(cqB.invert())).addCond(outQ, qreg); // [!cqA,!ccB,!cqB,!condQ]
						qreg = wqB.qcg.withCond(outQ).removeCond(CondAny(cqB.invert()), qreg); // [!cqA,!ccB,!condQ]
					} else qreg = wqB.qcg.addCond(outQ, qreg);
					qreg = wq.qcg.withCond(outQ).removeCond(CondAny(cqA.invert()), qreg); // [!ccB,!condQ]
					var.value = Value.newReg(var.value.creg, qreg);
				}
				cB.forget(scB);
				CondRet(cqA).forget(w);
				auto r = Result.conditionallyReturns(RetValue(cret, qret), CondRet(ccB, condQ));
				if(!ccA) return r;
				w.vars = scB.vars;
				r = combineResults(Result.conditionallyReturns(RetValue(rvA.classicalRet), CondRet(ccA)), r, w);
				scB.vars = w.vars;
				return r;
			}
			auto vB = cB.asCondRetValue(scB);
			if(!rvA.quantumRet) {
				assert(!cA.condQ);
				auto ccA = cA.condC, rcA = rvA.classicalRet; // [ccA]
				assert(rcA && ccA);
				auto ccB = cB.condC, rcB = rvB.classicalRet; // [!ccA,ccB]
				auto cqB = cB.condQ, rqB = rvB.quantumRet;   // [!ccA,!ccB,cqB]
				assert(rcB && ccB);
				CReg condC = ccg.cond(ccA, vB.condC, ctx.boolTrue);
				Id[] splitNow; // (the variables that only the paths of `B` carry, from after `A`, see `carry`)
				if(cqB) scB.splitAllCarried();
				else foreach(name, ref var; scB.vars) {
					if(!var.value || !var.carried.length) continue;
					auto n = var.carried.length;
					if(var.carried[n-1].splits(ccB)) n--;
					if(n && var.carried[n-1].splits(ccA) && var.carried[n-1].at.sameGuard(this)) var.carried = var.carried[0 .. n-1] ~ Carried(CondAny(condC), this, withCond(nscope, CondAny(condC))); // (split once, for the paths of both, which the combination returns under `condC`: the code after it reads the value, which is not split yet)
					else splitNow ~= name;
				}
				rcA = withCond(nscope, CondAny(ccA)).valAddCond(CondAny(condC), rcA); // [ccA,condC]

				Value cret = rcA;
				rcB = scB.withCond(scB.nscope, CondAny(cB.condC)).valAddCond(CondAny(condC), rcB); // [!ccA, ccB, condC]
				rcB = scB.withCond(scB.nscope, CondAny(condC)).valRemoveCond(CondAny(cB.condC), rcB); // [!ccA,condC]
				cret = withCond(nscope, CondAny(condC)).valMerge(CondAny(ccA), rcB, rcA); // [condC]

				Value qret = rqB; // [!ccA,!ccB,cqB]
				if(qret) {
					qret = scB.withCond(scB.nscope, CondAny(ccB.invert())).withCond(scB.nscope, CondAny(cqB))
						.valAddCond(CondAny(condC, false), qret); // [!condC,!ccA,!ccB,cqB]
				}

				auto condQ = cqB;
				if(condQ) {
					condQ = CondQ(qcg.withCond(CondAny(ccA.invert())).withCond(CondAny(ccB.invert())).dup(condQ.reg), condQ.value);
					condQ.reg = qcg.withCond(CondAny(ccA.invert())).withCond(CondAny(ccB.invert())).addCond(CondAny(condC, false), condQ.reg); // [!ccA,!ccB,!condC]
					condQ.reg = qcg.withCond(CondAny(ccA.invert())).withCond(CondAny(condC, false)).removeCond(CondAny(cB.condC.invert()), condQ.reg); // [!ccA,!condC]
					condQ.reg = qcg.withCond(CondAny(condC, false)).removeCond(CondAny(ccA.invert()), condQ.reg); // [!condC]
				}

				if(qret) {
					qret = withCond(scB.nscope, CondAny(ccA.invert()))
						.withCond(scB.nscope, CondAny(ccB.invert())).withCond(scB.nscope, CondAny(cqB))
						.withCond(scB.nscope, CondAny(condC, false)).valAddCond(CondAny(condQ), qret); // [!condC,!ccA,!ccB,cqB,condQ]

					qret = withCond(scB.nscope, CondAny(ccA.invert()))
						.withCond(scB.nscope, CondAny(ccB.invert())).withCond(scB.nscope, CondAny(condQ))
						.withCond(scB.nscope, CondAny(condC, false)).valRemoveCond(CondAny(cB.condQ), qret); // [!condC,!ccA,!ccB,condQ]

					qret = withCond(scB.nscope, CondAny(ccA.invert()))
						.withCond(scB.nscope, CondAny(condQ))
						.withCond(scB.nscope, CondAny(condC, false)).valRemoveCond(CondAny(cB.condC.invert()), qret); // [!condC,!ccA,condQ]
					qret = withCond(scB.nscope, CondAny(condQ))
						.withCond(scB.nscope, CondAny(condC, false)).valRemoveCond(CondAny(cA.condC.invert()), qret); // [!condC,condQ]
				}

				void convert(ref Variable var) {
					auto creg = var.value.creg;
					if(creg) {
						creg = qcg.withCond(CondAny(ccA.invert())).withCond(CondAny(condC, false))
							.ccg.removeCond(ccB.invert(), creg); // [!ccA,!condC]
						creg = qcg.withCond(CondAny(condC, false))
							.ccg.removeCond(ccA.invert(), creg); // [!condC]
					}
					if(!var.value.hasQuantum) {
						if(creg !is var.value.creg) var.value = Value.newReg(creg, null);
						return;
					}
					auto qreg = var.value.qreg;
					auto wqc = cqB ? qcg.withCond(CondAny(cB.condQ.invert())) : qcg;
					qreg = wqc.withCond(CondAny(ccA.invert()))
						.withCond(CondAny(ccB.invert()))
						.addCond(CondAny(condC, false), qreg); // [!ccA,!ccB,!cqB,!condC]
					if(cqB) {
						qreg = qcg.withCond(CondAny(ccA.invert()))
							.withCond(CondAny(ccB.invert()))
							.withCond(CondAny(condC, false))
							.withCond(CondAny(cB.condQ.invert()))
							.addCond(CondAny(condQ.invert()), qreg); // [!ccA,!ccB,!condC,!cqB,!condQ]
						qreg = qcg.withCond(CondAny(ccA.invert()))
							.withCond(CondAny(ccB.invert()))
							.withCond(CondAny(condC, false))
							.withCond(CondAny(condQ.invert()))
							.removeCond(CondAny(cB.condQ.invert()), qreg); // [!ccA,!ccB,!condC,!condQ]
					}
					auto wq = cqB ? qcg.withCond(CondAny(condQ.invert())) : qcg;
					qreg = wq.withCond(CondAny(ccA.invert()))
						.withCond(CondAny(condC, false))
						.removeCond(CondAny(ccB.invert()), qreg); // [!ccA,!condC,!condQ]
					qreg = wq.withCond(CondAny(condC, false))
						.removeCond(CondAny(ccA.invert()), qreg); // [!condC,!condQ]
					var.value = Value.newReg(creg, qreg);
				}
				foreach(name, ref var; scB.vars) if(var.value && !var.carried.length) convert(var);
				foreach_reverse(name; splitNow) { // (after the variables from after `B`, and the dependent ones first, so that the uncomputations of their values, after their conversions, read the values that they depend on)
					auto p = scB.vars.getPtr(name);
					ScopeWriter.splitCarried(*p);
					convert(*p);
				}

				vB.asCondRet().forget(scB);
				cB.forget(scB);
				cA.forget(this);
				return Result.conditionallyReturns(RetValue(cret, qret), CondRet(CondC(condC), condQ));
			} else {
				assert(!cB.condC);
				auto vBq = vB.dup(scB).toQuantum(scB);
				rvB = rvB.toQuantum(rb.retCond, vBq.asCondRet(), scB);
				assert(!rvB.classicalRet && rvB.quantumRet);
				vB.asCondRet().forget(scB);
				auto condC = cA.condC, cret = rvA.classicalRet; // [condC]
				auto cqA = cA.condQ, rqA = rvA.quantumRet; // [!condC,cqA]
				auto cqB = vBq.condQ, rqB = rvB.quantumRet; // [!condC,!cqA,cqB]

				CondQ condQ = CondQ.init;
				Value qret = null;
				if(cqA && cqB) {
					assert(rqA && rqB && cA.condQ);
					auto wq = condC ? withCond(nscope, CondAny(condC.invert())) : this;
					auto cqF = wq.qcg.withCond(CondAny(cqA.invert())).dup(cqB);
					auto cqT = wq.qcg.withCond(CondAny(cqA)).allocQubit(1);
					condQ = CondQ(wq.qcg.merge(CondAny(cqA), cqF, cqT));
					rqA = wq.withCond(wq.nscope, CondAny(cA.condQ)).valAddCond(CondAny(condQ), rqA); // [!condC, cqA, condQ]
					rqB = wq.withCond(wq.nscope, CondAny(cA.condQ.invert()))
						.withCond(wq.nscope, CondAny(cqB))
						.valAddCond(CondAny(condQ), rqB); // [!condC, !cqA, cqB, condQ]
					rqB = wq.withCond(wq.nscope, CondAny(cA.condQ.invert()))
						.withCond(wq.nscope, CondAny(condQ))
						.valRemoveCond(CondAny(cqB), rqB); // [!condC, !cqA, condQ]
					qret = wq.withCond(wq.nscope, CondAny(condQ)).valMerge(CondAny(cA.condQ), rqB, rqA); // [!condC, condQ]

					scB.splitAllCarried();
					foreach(name, ref var; scB.vars) {
						if(!var.value || !var.value.hasQuantum) continue;
						auto qreg = var.value.qreg;
						auto wqc = condC ? qcg.withCond(CondAny(condC.invert())) : qcg;

						auto w = wqc.withCond(CondAny(cA.condQ.invert()));
						if(cB.condQ) w = w.withCond(CondAny(cB.condQ.invert()));
						qreg = w.addCond(CondAny(condQ.invert()), qreg);

						if(cB.condQ) {
							auto w2 = wqc.withCond(CondAny(cA.condQ.invert()))
								.withCond(CondAny(condQ.invert()));
							qreg = w2.removeCond(CondAny(cB.condQ.invert()), qreg);
						}

						qreg = wqc.withCond(CondAny(condQ.invert()))
							.removeCond(CondAny(cA.condQ.invert()), qreg);

						var.value = Value.newReg(var.value.creg, qreg);
					}
					vBq.asCondRet().forget(scB);
				}else if(cqA) {
					condQ = cqA;
					qret = rqA;
					vBq.asCondRet().forget(scB);
				}else if(cqB) {
					condQ = CondQ(cqB);
					qret = rqB;
				}
				auto retCond = CondRet(condC, condQ);
				cB.forget(scB);
				cA.forget(this);
				return Result.conditionallyReturns(RetValue(cret, qret), retCond);
			}
		}
		if(stmts.any!(s => isFlatBlock(s))) stmts = flatStatements(stmts);
		foreach(i, sube; stmts) {
			auto sc = this;
			if(result.isConditionalReturn) {
				sc = result.retCond.invert().addToScope(nscope, this);
				sc.vars = vars;
			}
			if(auto iteExp = cast(ast_exp.IteExp) sube) {
				auto ite = first && i == 0 ? first : sc.genIte(iteExp);
				if(auto rv = cast(ItePass) ite) {
					sc.forgetCond(iteExp, ite);
					if(sc !is this) vars = sc.vars;
					if(rv.interleave.length) { // (with the code after the conditional, see `interleaveBranches`)
						ccg.code.pendingSplits ~= [rv.interleave[0], rv.interleave[1]];
						auto r = genStmts(stmts[i + 1 .. $], result);
						ccg.code.pendingSplits = ccg.code.pendingSplits[0 .. $ - 1];
						interleaveBranches(ccg.code, rv.interleave[0], rv.interleave[1], rv.interleave[2], rv.interleave[3], ccg.code.code[].length, 3);
						return r;
					}
					continue;
				}
				if(auto rv = cast(IteAbort) ite) {
					rv.forgetCond(sc);
					if(result.isConditionalReturn) {
						result = combineResults(result, Result.aborts(rv.witness), sc);
						if(sc !is this) vars = sc.vars;
						return result;
					}
					return Result.aborts(rv.witness);
				}
				if(auto rv = cast(IteReturn) ite) {
					rv.forgetCond(sc);
					if(result.isConditionalReturn) {
						result = combineResults(result, Result.returns(rv.value), sc);
						if(sc !is this) vars = sc.vars;
						return result;
					}
					return Result.returns(rv.value);
				}
				if(auto rv = cast(ItePartialReturn) ite) {
					if(sc !is this) { // (its return and the code after it are combined where the earlier statements do not return)
						result = combineResults(result, sc.genStmts(stmts[i..$], Result.passes(), rv), sc);
						vars = sc.vars;
						return result;
					}
					auto scCont = rv.scCont;
					ScopeWriter scTail;
					if(scCont.nscope !is nscope) {
						assert(scCont.nscope.parent is nscope);
						scTail = new ScopeWriter(nscope, scCont);

						// move classical variables so that they can be consumed
						foreach(name, ref var; sc.vars) {
							if(!var.value) continue;
							assert(!var.value.hasQuantum || var.carried.length, format("returning if statement did not split variable %s", name));
							scTail.vars[name] = var;
							if(var.value.hasQuantum) var.value = null;
						}
						sc.checkEmpty(false);

						auto merged = scCont.nscope.mergedVars;
						IdMap!Expression subst;
						foreach(decl; merged) addMergedVersion(subst, decl);
						if(auto bs = cast(ast_scope.BlockScope) scCont.nscope) foreach(w; bs.mergeWitnesses) { // (see `ast.scope_.Scope.mergeWitnesses`)
							subst[w[0].getId] = w[1];
							scTail.defineVar(w[0], scCont.genWitness(w[0], w[1]));
						}
						foreach(j; mergeOrder(merged.map!(d => d.mergedInto).array, merged.map!(d => [typeForDecl(d.mergedInto), typeForDecl(d)]).array)) {
							auto decl = merged[j];
							auto outer = decl.mergedInto;
							assert(outer.scope_ is nscope);
							auto ty = typeForDecl(outer);
							assert(outer.mergedFrom.canFind(decl)); // (the returning branch may merge as well, e.g., if it aborts under quantum control)
							auto version_ = scCont.vars.getPtr(decl.getId);
							if(version_ && version_.value && version_.carried.length && typeForDecl(decl) == ty) { // (its splits stay deferred, see `genWholeVars`)
								auto carried = version_.carried;
								version_.carried = null;
								scTail.defineVar(outer, scCont.getVar(decl, false));
								scTail.vars.getPtr(outer.getId).carried = carried;
								continue;
							}
							scTail.defineVar(outer, scCont.genSubtype(scCont.getVar(decl, false), typeForDecl(decl), subst.length ? ty.substitute(subst) : ty)); // (the merged type can be wider, e.g., if it mentions a `const` local of the branch)
						}
						scCont.checkEmpty(false);
						if(rv.retCond.condQ) {
							if(rv.retCond.condC) {
								assert(rv.value.classicalRet && rv.value.quantumRet);
							} else if(!rv.value.quantumRet) {
								rv.value = RetValue(null, rv.value.classicalRet);
							} else {
								assert(!rv.value.classicalRet);
							}
						}
					}else{
						scTail = scCont;
						// variables the if statement did not split stay available
						foreach(name, ref var; sc.vars) {
							if(!var.value) continue;
							if(auto p = scTail.vars.getPtr(name)) if(p.value) continue;
							scTail.vars[name] = var;
							var.value = null;
						}
					}

					if(rv.interleave.length) ccg.code.pendingSplits ~= [rv.interleave[0], rv.interleave[1]];
					auto contRet = scTail.genStmts(stmts[i+1..$], result);
					if(rv.interleave.length) ccg.code.pendingSplits = ccg.code.pendingSplits[0 .. $-1];
					if(rv.interleave.length) interleaveBranches(ccg.code, rv.interleave[0], rv.interleave[1], rv.interleave[2], rv.interleave[3], ccg.code.code[].length, rv.continued);
					if(contRet.isAbort && rv.retCond.condQ) {
						return combineResults(Result.conditionallyReturns(rv.value, rv.retCond), contRet, scTail);
					}
					if(contRet.isReturn || contRet.isAbort) {
						scTail.checkEmpty(abortsOnly(contRet, stmts[i+1..$]));

						auto r = rv.retCond.valMerge(contRet.asValue(scTail, nscope.getFunction().ret), rv.value, this);
						rv.forgetCond(this);
						return Result.returns(r);
					} else {
						result = combineResults(result, Result.conditionallyReturns(rv.value, rv.retCond), sc);
						result = combineResults(result, contRet, scTail);
						assert(result.isConditionalReturn);
						vars = scTail.vars;
						return result;
					}
				}
				if(auto rv = cast(ItePartialAbort) ite) {
					sc.mergePartialAbort(rv);
					if(sc !is this) vars = sc.vars;
					continue;
				}
				assert(false, "Bad if-then-else result");
			}

			result = combineResults(result, sc.genStmt(sube), sc);
			if(sc !is this) vars = sc.vars;
			if(result.isReturn || result.isAbort) {
				return result;
			}
		}
		return result;
	}

	static Expression[2][] condForgetReads(Expression cond, Expression condForget) { // (the reads of components of variables by `cond`, a quantum condition, whose versions in `condForget`, its derivation after the branches, are other ones, as the branches change other components, paired with those reads in `condForget`, by their locations; `null` if the condition reads such a variable otherwise or has local scopes, or such a read is not `const` or is not read as a whole)
		if(ast_sem.hasLocalScope(cond)) return null;
		static size_t[2] key(Expression x) { return [cast(size_t) x.loc.rep.ptr, x.loc.rep.length]; }
		MapX!(size_t[2], ast_exp.Identifier) laterIds;
		MapX!(size_t[2], ast_exp.IndexExp) laterReads;
		foreach(x; condForget.subexpressions) {
			if(auto id = cast(ast_exp.Identifier) x) laterIds[key(id)] = id;
			else if(auto ie = cast(ast_exp.IndexExp) x) laterReads[key(ie)] = ie;
		}
		bool changed(ast_exp.Identifier id) {
			if(!id.meaning || !cast(ast_decl.VarDecl) id.meaning) return false;
			auto lid = laterIds.get(key(id), null);
			return lid && lid.meaning !is id.meaning;
		}
		Expression[2][] r;
		IdMapSX!(Expression, bool) bases, parted;
		foreach(x; cond.subexpressions) { // (the reads of which the condition reads parts, e.g., `x[0]` for `x[0][1]`: the branches may change their other parts, e.g., `x[0][0]`)
			if(auto ie = cast(ast_exp.IndexExp) x) parted[ie.e] = true;
			else if(auto se = cast(ast_exp.SliceExp) x) parted[se.e] = true;
		}
		foreach(x; cond.subexpressions) if(auto ie = cast(ast_exp.IndexExp) x) {
			auto id = cast(ast_exp.Identifier) ie.e;
			if(!id || !changed(id)) continue;
			auto lie = laterReads.get(key(ie), null);
			if(!lie || !ie.constLookup || !typeHasQuantum(ie.type) || ie in parted) return null;
			r ~= [cast(Expression) ie, cast(Expression) lie];
			bases[id] = true;
		}
		foreach(x; cond.subexpressions) if(auto id = cast(ast_exp.Identifier) x) if(id !in bases && changed(id)) return null; // (also read otherwise)
		return r;
	}

	bool keepCondReads(CondAny cond, size_t condStart, size_t condEnd, Expression[2][] keptPairs, IdMapSX!(Expression, Value)* keptReads, Value[] unused) { // (the reads of `keptPairs` of the quantum condition of a conditional whose branches pass, whose code is from `condStart` to `condEnd`, are kept until after the branches if only their forgets there consume them, which are removed, see `forgetCond`: not if the code of the condition splits values, e.g., for `a&&x[0]`, whose merge consumes the read, nor if the code has been indexed for the interleaving of the branches of a conditional, whose indices the removal would invalidate, see `interleaveBranches`; `unused`: copies of values that are not needed then, as the backend computes them again)
		auto cw = ccg.code;
		if(!cond.isQuantum || cw.numIndexed > condStart || cw.pendingSplits.any!(p => p[1] > condStart)) return false;
		MapX!(QReg, Unit) regs;
		foreach(kp; keptPairs) {
			auto v = (*keptReads)[kp[0]];
			if(!v || !v.hasQuantum || v.qreg is cond.qreg) return false;
			regs[v.qreg] = unit;
		}
		auto code = cw.code[];
		size_t[] forgets;
		foreach(k; condStart .. code.length) {
			auto st = &code[k];
			if(k < condEnd && [opCSplit, opQSplit, opCMerge, opQMerge].canFind(st.op)) return false;
			if(!st.qiArgs.any!(r => r && r in regs)) continue;
			if(k >= condEnd || st.op != opForget || st.qiArgs.length != 1) return false;
			forgets ~= k;
		}
		if(forgets.length != regs.length) return false;
		auto rest = code[condStart .. $].dup;
		cw.code.shrinkTo(condStart);
		foreach(k, st; rest) if(!forgets.canFind(condStart + k) && !(st.op == opDup && unused.any!(v => st.qRet[0] is v.qreg))) cw.code.put(st);
		return true;
	}

	IteResult genIte(ast_exp.IteExp e) {
		Value[] kept; // (the copies of values of the condition that its derivation after the branches uses, see `IteExp.condKept`)
		auto r = genIteKeeping(e, kept);
		if(!cast(ItePass) r) foreach(v; kept) valForget(v); // (the condition is not derived again)
		return r;
	}

	IteResult genIteKeeping(ast_exp.IteExp e, ref Value[] kept) {
		// if the condition temporary will be forgotten by explicit re-derivation
		// (`condForget`), record the values of nondeterministic classical
		// condition subexpressions, so the re-derivation can reuse the entry
		// outcomes instead of re-evaluating them (which would be unsound)
		auto savedCondMemo = condMemo;
		auto savedCondShared = condShared;
		auto savedRecordCond = recordCond;
		auto savedConsultCond = consultCond;
		scope(exit) {
			condMemo = savedCondMemo;
			condShared = savedCondShared;
			recordCond = savedRecordCond;
			consultCond = savedConsultCond;
		}
		condMemo = null;
		condShared = typeof(condShared).init;
		consultCond = false;
		auto savedKeptReads = keptReads;
		scope(exit) keptReads = savedKeptReads;
		keptReads = null;
		Expression[2][] keptPairs;
		if(e.condForget) {
			Expression[] nondeterministic;
			ast_sem.collectNondeterministicSubexpressions(e.cond, nondeterministic);
			if(nondeterministic.length || e.condKeptReads.length) {
				foreach(nd; nondeterministic) condShared[nd] = true;
				foreach(x; e.condKeptReads) condShared[x] = true;
				condMemo = new IdMapSX!(Expression, Value); // (shared by the writers of the condition, e.g., of the branches of an `if` expression within it)
				recordCond = true;
			}
			if(!nondeterministic.length && e.cond.type && typeHasQuantum(e.cond.type)) {
				keptPairs = condForgetReads(e.cond, e.condForget);
				if(keptPairs.length) {
					keptReads = new IdMapSX!(Expression, Value);
					foreach(kp; keptPairs) (*keptReads)[kp[0]] = null;
				}
			}
		}
		if(ast_ty.isEmpty(e.cond.type)) {
			// The condition always aborts (e.g. an index out of bounds), so
			// neither branch runs.
			recordCond = false;
			auto c = genExpr(e.cond);
			return new IteAbort(CondAny(c.creg), c.creg);
		}
		auto condStart = ccg.code.code[].length;
		auto cond = genCond(e.cond);
		recordCond = false;
		if(condMemo) foreach(v; condMemo.byValue) if(v.hasQuantum) kept ~= v;
		if(pendingAbort) return new IteAbort(cond, pendingAbort); // (the condition aborts)
		KeptVar[] keptVars;
		if(e.condForget) foreach(d; e.condKept) {
			auto v = getVar(d[0], true); // (a copy)
			keptVars ~= KeptVar(d[1], v);
			if(v.hasQuantum) kept ~= v;
		}

		ScopeWriter ifTrue, ifFalse;
		auto cw = ccg.code, i0 = cw.code[].length;
		genSplit(cond, ifFalse, e.othw.blscope_, ifTrue, e.then.blscope_);
		auto i1 = cw.code[].length;

		Result rTrue = ifTrue.genCompoundStmt(e.then);
		auto i2 = cw.code[].length;
		Result rFalse = ifFalse.genCompoundStmt(e.othw);
		auto i3 = cw.code[].length;
		if(!cond.isQuantum) { // (also where the analysis finds that it diverges, see `ast.lastuse.checkBranchOrder`)
			if(rTrue.isAbort || rTrue.isReturn || e.then.blscope_.diverges) cw.markDiverging(i1, i2);
			if(rFalse.isAbort || rFalse.isReturn || e.othw.blscope_.diverges) cw.markDiverging(i2, i3);
		}
		bool continues = (rTrue.isReturn || rTrue.isAbort && e.then.blscope_.returningBeforeContinuation) && rFalse.isPass || (rFalse.isReturn || rFalse.isAbort && e.othw.blscope_.returningBeforeContinuation) && rTrue.isPass; // (with the code after the conditional, see `ItePartialReturn`)
		bool continuesPartially = (rTrue.isConditionalReturn || rFalse.isConditionalReturn) && rTrue.mayPass != rFalse.mayPass && !cond.isQuantum; // (with the code after the conditional on the paths of the branch that may pass, e.g., after a nested conditional whose branch aborts)
		ast_decl.Declaration[] eager;
		if(rTrue.mayPass && rFalse.mayPass) {
			scope loc = PushLocation(ctx, locEnd(e.loc));
			eager = genEagerMerges(cond, ifFalse, ifTrue, i1, i2, i3, rFalse, rTrue);
		}
		bool continuesBoth = e.then.blscope_.keptContinued && !cond.isQuantum && rTrue.mayPass && rFalse.mayPass && (!eager.length || rTrue.isConditionalReturn || rFalse.isConditionalReturn); // (with the code after the conditional on the paths of both branches: its uncomputations recompute values from versions from before the split that the analysis continued, see `ast.scope_.BlockScope.keptContinued`)
		if(eager.length && !continuesBoth) interleaveBranches(cw, i0, i1, i2, i3, cw.code[].length);
		else if(e.then.blscope_.interleave && !continues && !continuesPartially && !continuesBoth) interleaveBranches(cw, i0, i1, i2, i3);
		static bool abortsBeforeContinuation(ast_exp.CompoundExp b) { return b.blscope_.returningBeforeContinuation && !ast_sem.containsReturn(b); } // (on every path, and the code after the conditional continues the other branch: the analysis splits only the variables that it consumes into it, see `ast.scope_.Scope.closeUnreachable`; its result is a return of the error values where it aborts in a nested conditional, see `combineResults`)
		ItePartialReturn continuedBy(ItePartialReturn rv, int branch, bool partially = false) { // (`partially`: the code after the conditional continues the paths of the branch that pass, from the parts of its variables that `removeCond` splits off by the condition of the paths that return or abort, after which the uncomputations of the code after the conditional cannot recompute values from the versions that those splits consume, e.g., `y` after `X` for `forget(t)` after `if c { assert(false); } else { y:=X(y); if n>1 { assert(false); } t:=dup(y); }`: the interleaving orders them before those splits)
			if(e.then.blscope_.interleave || partially) {
				rv.interleave = [i0, i1, i2, i3];
				rv.continued = branch;
			}
			return rv;
		}

		if(rTrue.isAbort && rFalse.isAbort) {
			CReg cr;
			if(cond.isClassical) cr = ccg.cond(cond.creg, rFalse.abortWitness, rTrue.abortWitness);
			else cr = rTrue.abortWitness;
			ifTrue.checkEmpty(true); // (the variables of the branches that nested conditionals that abort do not consume)
			ifFalse.checkEmpty(true);
			return new IteAbort(cond, cr);
		}

		if(cond.isQuantum && (rTrue.isAbort || rFalse.isAbort)) { // (classical code under quantum control runs regardless of the condition)
			if(rTrue.isAbort) {
				ifTrue.checkEmpty(true);
				ifFalse.deallocErrorResult(rFalse);
				return new IteAbort(cond, rTrue.abortWitness);
			}
			ifFalse.checkEmpty(true);
			ifTrue.deallocErrorResult(rTrue);
			return new IteAbort(cond, rFalse.abortWitness);
		}

		if(rTrue.isConditionalReturn || rFalse.isConditionalReturn) {
			auto result = Result.merge(
				cond,
				rFalse, rTrue,
				nscope.getFunction().ret,
				ifFalse, ifTrue,
				this,
			);
			auto ret = result.retValue, retCond = result.retCond;
			MapX!(Id, Variable) wholes;
			if(continuesPartially && !retCond.condQ && !ast_sem.containsReturn(e.then) && !(e.othw && ast_sem.containsReturn(e.othw)))
				wholes = rTrue.mayPass ? genWholeVars(cond, rTrue, ifTrue, i1, i2) : genWholeVars(cond.invert(), rFalse, ifFalse, i2, i3);
			if(!retCond.condQ) carry(CondAny(retCond.condC), withCond(nscope, CondAny(retCond.condC))); // (the paths that return or abort, where a branch, or a nested conditional that the code after it continues, aborts, see `carry`; where they return, the branches split all variables)

			auto ifFalseOrig = ifFalse, ifTrueOrig = ifTrue;
			if(rFalse.mayPass) {
				ifFalse = retCond.replaceCondRet(rFalse.retCond, ifFalse);
			}
			if(rTrue.mayPass) {
				ifTrue = retCond.replaceCondRet(rTrue.retCond, ifTrue);
			}

			ScopeWriter removeCond(CondAny cond, ScopeWriter w) {
				auto r = retCond.invert().addToScope(w.nscope, this); // (fresh: `w` caches registers that only exist under `cond`)
				if(!w.detPassthrough) r.detPassthrough = false;
				foreach(name, ref var; w.vars) {
					if(!var.value) continue;
					assert(!var.borrowed, format("variable %s borrowed at a conditional return", name.str));
					if(var.carried.length) splitCarried(var);
					auto valUnreachable = Value.newReg(null, cond.isQuantum && var.value.hasQuantum ? r.withCond(r.nscope, cond.invert()).qcg.allocError() : null);
					r.vars[name] = Variable(var.decl, r.valMerge(cond, valUnreachable, var.value));
					var.value = null;
				}
				foreach(name, var; wholes) {
					var.carried = [Carried(CondAny(retCond.condC), this, withCond(nscope, CondAny(retCond.condC)))];
					r.vars[name] = var;
				}
				r.carryPinned(w, cond);
				return r;
			}

			ScopeWriter reachable;
			if(rFalse.mayPass && rTrue.mayPass) {
				reachable = retCond.invert().genMerge(cond, ifFalse, ifTrue, this, eager);
			}else if(rFalse.mayPass) {
				reachable = removeCond(cond.invert(), ifFalse);
			}else if(rTrue.mayPass) {
				reachable = removeCond(cond, ifTrue);
			}else assert(0);

			if(rTrue.isConditionalReturn()) {
				rTrue.forgetCond(ifTrueOrig);
			}
			if(rFalse.isConditionalReturn()) {
				rFalse.forgetCond(ifFalseOrig);
			}
			if(!rTrue.mayPass && abortsOnly(rTrue, e.then)) ifTrueOrig.checkEmpty(true); // (the variables of a branch that only aborts, see below)
			if(!rFalse.mayPass && abortsOnly(rFalse, e.othw)) ifFalseOrig.checkEmpty(true);

			if(cond.isQuantum) qcg.forget(cond.qreg);
			if(continuesPartially) return continuedBy(new ItePartialReturn(retCond, ret, reachable), rTrue.mayPass ? 1 : 2, true);
			auto rv = new ItePartialReturn(retCond, ret, reachable);
			if(continuesBoth) {
				rv.interleave = [i0, i1, i2, i3];
				rv.continued = 3;
			}
			return rv;
		}

		if(!rTrue.isPass && !rFalse.isPass) {
			RetValue retTrue = rTrue.asValue(ifTrue, nscope.getFunction().ret);
			RetValue retFalse = rFalse.asValue(ifFalse, nscope.getFunction().ret);
			if(abortsOnly(rTrue, e.then)) ifTrue.checkEmpty(true); // (the variables of a branch that only aborts that nested conditionals that abort do not consume, as above; a branch that returns consumes its variables)
			if(abortsOnly(rFalse, e.othw)) ifFalse.checkEmpty(true);
			RetValue ret = RetValue.valMerge(cond, retFalse, retTrue, this);
			return new IteReturn(cond, ret);
		}
		if(rTrue.isAbort) {
			assert(rFalse.isPass);
			ifTrue.checkEmpty(true);
			if(e.then.blscope_.returningBeforeContinuation) { // (the code after the conditional continues the other branch, as after a `return`, see `ast.semantic_.statementSemanticImpl(IteExp)`)
				carry(cond, ifTrue);
				return continuedBy(new ItePartialReturn(cond, rTrue.asValue(ifTrue, nscope.getFunction().ret), ifFalse), 2);
			}
			return new ItePartialAbort(cond, rTrue.abortWitness, ifFalse);
		}
		if(rTrue.isReturn) {
			assert(rFalse.isPass);
			ifTrue.checkEmpty(abortsOnly(rTrue, e.then)); // (a return of the error values of aborts, see `abortsOnly`)
			if(abortsBeforeContinuation(e.then)) carry(cond, ifTrue);
			return continuedBy(new ItePartialReturn(cond, rTrue.retValue, ifFalse), 2);
		}
		if(rFalse.isAbort) {
			assert(rTrue.isPass);
			ifFalse.checkEmpty(true);
			if(e.othw.blscope_.returningBeforeContinuation) { // (as above)
				carry(cond.invert(), ifFalse);
				return continuedBy(new ItePartialReturn(cond.invert(), rFalse.asValue(ifFalse, nscope.getFunction().ret), ifTrue), 1);
			}
			return new ItePartialAbort(cond.invert(), rFalse.abortWitness, ifTrue);
		}
		if(rFalse.isReturn) {
			assert(rTrue.isPass);
			ifFalse.checkEmpty(abortsOnly(rFalse, e.othw)); // (as above)
			if(abortsBeforeContinuation(e.othw)) carry(cond.invert(), ifFalse);
			return continuedBy(new ItePartialReturn(cond.invert(), rFalse.retValue, ifTrue), 1);
		}
		assert(rTrue.isPass && rFalse.isPass);

		scope loc = PushLocation(ctx, locEnd(e.loc));
		genMerge(cond, ifFalse, ifTrue, eager);
		ifTrue.checkEmpty(false);
		ifFalse.checkEmpty(false);
		auto rv = new ItePass(cond);
		rv.condMemo = condMemo;
		rv.condShared = condShared;
		rv.keptVars = keptVars;
		if(keptReads && keepCondReads(cond, condStart, i0, keptPairs, keptReads, kept)) {
			rv.keptPairs = keptPairs;
			rv.keptReads = keptReads;
		}
		if(continuesBoth) rv.interleave = [i0, i1, i2, i3];
		return rv;
	}

	Result genStmt(Expression e) {
		assert(e, "genStmt(null)");
		auto block = cast(ast_scope.BlockScope) nscope;
		if(block) block.enter(e);
		scope(exit) if(block) block.leave(e);
		scope loc = PushLocation(ctx, e.loc);
		auto oldInStmt = inStmt;
		inStmt = true;
		scope(exit) inStmt = oldInStmt;
		auto outerAbort = pendingAbort; // (e.g., of the statement with a `let` whose statements these are)
		pendingAbort = null;
		scope(exit) pendingAbort = outerAbort;
		try {
			auto r = ast_exp.dispatchStm!((auto ref e)=>this.implStmt(e))(e);
			if(pendingAbort && !r.isAbort) {
				if(!r.isPass) deallocErrorResult(r);
				return Result.aborts(pendingAbort);
			}
			return r;
		} catch(AssertError exc) {
			exc.msg = format("%s\nat %s, statement: %s", exc.msg, e.loc, e);
			throw exc;
		}
	}

	static bool isFlatBlock(Expression s) {
		auto ce = cast(ast_exp.CompoundExp) s;
		return ce && !ce.blscope_;
	}

	static Expression[] flatStatements(Expression[] stmts) { // (of blocks without scopes, e.g., of lowered loops, whose statements the analysis analyzes as statements of the enclosing scope: so does the code generator, where the code after a conditional whose other branch returns or aborts continues the branch, also after the block, see `ItePartialReturn`)
		Expression[] r;
		foreach(s; stmts) {
			if(isFlatBlock(s)) r ~= flatStatements((cast(ast_exp.CompoundExp) s).s);
			else r ~= s;
		}
		return r;
	}

	Result implStmt(ast_exp.CompoundExp e) {
		if(!e.blscope_) return genStmts(e.s);

		if(e.blscope_.parent !is nscope && !cast(ast_scope.TypeScope)e.blscope_) {
			auto sub = withBlock(null);
			auto r = sub.genStmts(e.s);
			sub.checkEmpty(!!r.isAbort);
			return r;
		}

		auto sub = withBlock(e.blscope_);
		foreach(decl; sub.nscope.splitVars) {
			assert(decl.scope_ is sub.nscope);
			auto outer = decl.splitFrom;
			assert(outer.scope_ is nscope);
			assert(outer.splitInto == [decl]);
			if(moveLent(this, outer, sub, decl)) continue;
			sub.defineVar(decl, getVar(outer, false));
		}
		if(auto fd = cast(ast_scope.FunctionScope) e.blscope_.parent ? e.blscope_.parent.getFunction() : null) {
			if(fd.body_ is e) foreach(p; fd.params) if(p.ownWitnesses.length) { // (of a `const` parameter, see `ast.semantic_.openParameters`)
				auto pv = vars.getPtr(p.getId);
				assert(pv && pv.value, format("parameter %s not available", p.getName));
				sub.openUnions(p.witnesses, p.opened, valNewC(pv.value.creg));
			}
		}
		auto r = sub.genCompoundStmt(e);
		if(r.mayPass) {
			auto merged = sub.nscope.mergedVars;
			IdMap!Expression subst;
			foreach(decl; merged) addMergedVersion(subst, decl);
			foreach(j; mergeOrder(merged.map!(d => d.mergedInto).array, merged.map!(d => [typeForDecl(d.mergedInto), typeForDecl(d)]).array)) {
				auto decl = merged[j];
				assert(decl.scope_ is sub.nscope);
				auto outer = decl.mergedInto;
				assert(outer.scope_ is nscope);
				assert(outer.mergedFrom == [decl]);
				if(moveLent(sub, decl, this, outer)) continue;
				auto ty = typeForDecl(outer);
				defineVar(outer, sub.genSubtype(sub.getVar(decl, false), typeForDecl(decl), subst.length ? ty.substitute(subst) : ty)); // (the merged type can be wider, e.g., if it mentions a `const` local of the block)
			}
		}
		sub.checkEmpty(abortsOnly(r, e));
		return r;
	}

	bool abortsOnly(Result r, Expression[] stmts...) { // (code in which no `return` of the function returns, whose result does not pass, aborts on all of its paths, also where the results of its nested conditionals combine to a return of their error values, see `combineResults`; a `return` after code that always aborts does not return, e.g., in `if c { if d { assert(false); } assert(false); } else { assert(false); } return x;`)
		if(r.isAbort) return true;
		if(r.mayPass) return false;
		auto fd = nscope.getFunction();
		foreach(s; stmts) foreach(x; s.subexpressions) if(cast(ast_exp.ReturnExp) x) if(ctx.returnsOf.get(cast(void*) x, null) is fd) return false;
		return true;
	}

	Result implStmt(ast_exp.FunctionDef e) {
		defineVar(e, getFunc(e, false, null));
		return Result.passes();
	}

	Result implStmt(ast_exp.CommaExp e) {
		auto r = genStmt(e.e1);
		assert(!r.isReturn && !r.isConditionalReturn, "return in lhs of CommaExp");
		if(r.isAbort) return r;
		return genStmt(e.e2);
	}

	Result implStmt(ast_exp.ReturnExp e) {
		assert(!e.e.constLookup || !ast_ty.hasQuantumComponent(e.e.type));
		Variable[] kept; // (classical variables that the type of the result mentions, which the result can consume, but which the conversion to the return type reads, e.g., `n` for `return (x coerce 𝔹^n,n);` with the return type `𝔹[]×!ℕ`)
		if(e.e.type != nscope.getFunction().ret) foreach(id; ast_ty.freeIdentifiers(e.e.type)) {
			auto p = id.meaning ? vars.getPtr(id.meaning.getId) : null;
			if(p && p.value && !p.value.hasQuantum && !kept.any!(k => k.decl is p.decl)) kept ~= Variable(p.decl, valDup(p.value));
		}
		auto v = genExpr(e.e);
		if(pendingAbort) { // (the remaining statements of a `let` are not generated, e.g., after a call of a function that does not return)
			valDeallocError(v);
			return Result.aborts(pendingAbort);
		}
		if(ast_ty.isEmpty(e.e.type) && v.hasClassical) return Result.aborts(v.creg);
		kept = kept.filter!((k) {
			auto p = vars.getPtr(k.decl.getId);
			if(!p || p.value) return false;
			p.value = k.value;
			return true;
		}).array;
		auto r = genSubtype(v, e.e.type, nscope.getFunction().ret, ast_ty.statedType(e.e), nscope);
		foreach(k; kept) vars.getPtr(k.decl.getId).value = null;
		foreach(decl; e.forgottenVars) {
			forgetVar(decl, getVar(decl, false));
		}
		checkEmpty(false);
		ctx.returnsOf[cast(void*) e] = nscope.getFunction(); // (see `abortsOnly`)
		return Result.returns(RetValue(r));
	}

	void forgetCond(ast_exp.IteExp e, IteResult ite) {
		if(auto pass = cast(ItePass) ite) if(e.condForget && ite.cond.isQuantum && pass.keptPairs.length) {
			// the reads of components of the variables that the branches change that the condition is computed from are
			// kept: the backend uncomputes the condition from them, and they are uncomputed from the new versions, as
			// deriving the condition again would double the cost of its uncomputation, which compounds through recursion
			ite.forgetCond(this);
			foreach(kp; pass.keptPairs) {
				auto kept = (*pass.keptReads)[kp[0]];
				auto vf = genExpr(kp[1]);
				valUndup(kept, vf);
				valForget(vf);
			}
			return;
		}
		if(e.condForget && cast(ItePass) ite && ite.cond.isQuantum) {
			// the condition temporary was derived from a stale version of a
			// borrowed aggregate; forget it explicitly against the new version
			auto pass = cast(ItePass) ite;
			auto savedCondMemo = condMemo;
			auto savedCondShared = condShared;
			auto savedConsultCond = consultCond;
			scope(exit) {
				condMemo = savedCondMemo;
				condShared = savedCondShared;
				consultCond = savedConsultCond;
			}
			condMemo = pass.condMemo;
			condShared = pass.condShared;
			consultCond = true;
			Variable[] current; // (the versions after the branches of the variables `keptVars`)
			foreach(kv; pass.keptVars) {
				auto p = vars.getPtr(kv.decl.getId);
				current ~= p ? *p : Variable.init;
				vars[kv.decl.getId] = Variable(kv.decl, kv.value);
			}
			auto vf = genExpr(e.condForget);
			assert(!condMemo || !condMemo.length, "nondeterministic condition subexpression not consumed by re-derivation");
			valUndup(Value.newReg(null, ite.cond.qreg), vf);
			valForget(vf);
			foreach(i, kv; pass.keptVars) {
				if(current[i].decl) vars[kv.decl.getId] = current[i];
				else vars.remove(kv.decl.getId);
				valForget(kv.value);
			}
		} else ite.forgetCond(this);
	}

	void mergePartialAbort(ItePartialAbort rv) {
		auto scCont = rv.scCont;
		auto scFail = withCond(null, rv.cond);
		bool contUnreachable = rv.cond.isClassical && ccg.holds(rv.cond.ccond); // (e.g., `if true { assert(false); } else { ... }`: the code of the continuation is not generated)
		auto merged = scCont.nscope.mergedVars;
		IdMap!Expression subst;
		foreach(decl; merged) addMergedVersion(subst, decl);
		if(auto bs = cast(ast_scope.BlockScope) scCont.nscope) foreach(w; bs.mergeWitnesses) { // (see `ast.scope_.Scope.mergeWitnesses`)
			subst[w[0].getId] = w[1];
			if(contUnreachable) defineVar(w[0], scFail.valError(rv.witness, w[0].vtype));
			else defineVar(w[0], valMerge(rv.cond, scCont.genWitness(w[0], w[1]), scFail.valError(null, w[0].vtype)));
		}
		foreach(j; mergeOrder(merged.map!(d => d.mergedInto).array, merged.map!(d => [typeForDecl(d.mergedInto), typeForDecl(d)]).array)) {
			auto decl = merged[j];
			auto outer = decl.mergedInto;
			auto ty = typeForDecl(outer);
			assert(outer.mergedFrom.canFind(decl)); // (the aborting branch may merge as well, e.g., if it aborts under quantum control)
			if(keepLent(outer, scCont.vars.getPtr(decl.getId))) continue;
			auto v0 = scCont.getVar(decl, false);
			if(contUnreachable) {
				defineVar(outer, scFail.valError(rv.witness, ty));
				continue;
			}
			v0 = scCont.genSubtype(v0, typeForDecl(decl), subst.length ? ty.substitute(subst) : ty); // (the merged type can be wider, e.g., if the frontend does not know that the other branch aborts)
			auto v1 = scFail.valError(null, ty); // (unreachable: classical values stay those of the continuation)
			defineVar(outer, valMerge(rv.cond, v0, v1));
		}
		scCont.checkEmpty(false);
		rv.forgetCond(this);
	}

	Result implStmt(ast_exp.IteExp e) {
		auto ite = genIte(e);
		if(auto rv = cast(ItePartialAbort) ite) { // (e.g., in the statements of a `let` expression)
			mergePartialAbort(rv);
			return Result.passes();
		}
		forgetCond(e, ite);
		if(cast(ItePass) ite) return Result.passes();
		if(auto rv = cast(IteAbort) ite) return Result.aborts(rv.witness);
		if(auto rv = cast(IteReturn) ite) return Result.returns(rv.value);
		assert(0, "TODO if-then-else with conditional return");
	}

	Result implStmt(ast_exp.DefineExp e) {
		if(e.isSwap) {
			return implSwap(e);
		}
		auto lhs = e.e1;
		auto rhs = e.e2;
		if(auto ie = cast(ast_exp.IndexExp) rhs) {
			if(ie.byRef) {
				return genIndexRead(ie, lhs);
			}
		}
		if(auto sl = cast(ast_exp.SliceExp) rhs) {
			if(sl.byRef) {
				return genSliceRead(sl, lhs);
			}
		}
		if(auto le = cast(ast_exp.LetExp) rhs) {
			if(auto ie = cast(ast_exp.IndexExp) le.isForward(false)) {
				if(ie.byRef) {
					return genIndexRead(ie, lhs);
				}
			}
			if(auto sl = cast(ast_exp.SliceExp) le.isForward(false)) {
				if(sl.byRef) {
					return genSliceRead(sl, lhs);
				}
			}
		}
		if(auto ie = cast(ast_exp.IndexExp) lhs) {
			if(ie.byRef) {
				return genIndexWrite(ie, rhs, e);
			}
		}
		if(auto sl = cast(ast_exp.SliceExp) lhs) {
			if(sl.byRef) {
				return genSliceWrite(sl, rhs, e);
			}
		}

		if(e.witnesses.length) {
			if(ast_ty.isEmpty(lhs.type)) { // (the left-hand side has an empty type, e.g., a tuple with a component of type `⊥` in the union that the definition opens: the definition does not complete)
				valDeallocError(genExpr(rhs));
				auto r = new CReg();
				ccg.writeCOp(opAbort, [r], []);
				return Result.aborts(r);
			}
			if(genComponentwise(e)) return Result.passes();
			auto v = genExpr(rhs);
			if(pendingAbort) { // (the right-hand side aborts within, as below)
				valDeallocError(v);
				return Result.aborts(pendingAbort);
			}
			genLhs(lhs, openUnions(e.witnesses, e.opened, v), e.opened[$ - 1]);
			return Result.passes();
		}
		if(genComponentwise(e)) return Result.passes();
		auto pairs = appender!(Expression[2][]);
		flattenDefine(lhs, rhs, pairs);
		auto values = pairs[].map!(p => genExpr(p[1])).array;

		foreach(i, p; pairs[]) {
			if (ast_ty.isEmpty(p[1].type)) {
				foreach(v; values) {
					valDeallocError(v);
				}
				return Result.aborts(values[i].creg);
			}
		}
		if(pendingAbort) { // (a right-hand side aborts within, e.g., at an index out of bounds in the condition of `q:=if (n,)[2]<1 { q } else { X(q) }`, before it consumes `q`: so does the definition, which does not define the left-hand side, see `genStmt`)
			foreach(v; values) valDeallocError(v);
			return Result.aborts(pendingAbort);
		}

		foreach(i, p; pairs[]) {
			genLhs(p[0], values[i], p[1].type);
		}
		return Result.passes();
	}

	bool genComponentwise(ast_exp.DefineExp e) { // (a definition of a tuple of variables from a tuple whose annotation converts the components on their own, e.g., the decay `(x,y):=(x,y):⋃[n:!ℕ]. …`, see `ast.semantic_.decayTypeMentions`: defines each variable from its own value, on which the analysis lets it depend, see `ast.semantic_.componentwiseDefinition`)
		ast_conv.UnionPackConversion pack;
		auto elements = ast_sem.componentwiseDefinition(e, pack);
		if(!elements) return false;
		auto ltpl = cast(ast_exp.TupleExp) e.e1, tae = cast(ast_exp.TypeAnnotationExp) e.e2, rtpl = cast(ast_exp.TupleExp) tae.e;
		auto lt = (pack ? e.opened[1] : tae.type).isTupleTy(); // (the member that the definition opens)
		auto late = ast_sem.readsOpenedWitnesses(tae.t, rtpl); // (as for the annotation of the tuple, see `implExpr`)
		if(!qcg.inType && !late) genTypeExpr(tae.t);
		Expression[] types;
		auto values = genComponents(rtpl, types);
		if(!qcg.inType && late) genTypeExpr(tae.t);
		if(pendingAbort) { // (the definition aborts within, as others, see `implStmt(DefineExp)`)
			foreach(v; values) valDeallocError(v);
			return true;
		}
		if(pack) { // (as `openUnions` of the value of the tuple in the union, see `implConvert`)
			auto dom = (cast(ast_ty.UnionTy) pack.to).dom, w = genExpr(pack.witness);
			if(pack.witness.type != dom) w = genSubtype(w, pack.witness.type, dom);
			defineVar(e.witnesses[0], valNewC(w.creg));
		}
		foreach(i, x; ltpl.e) genLhs(x, genConvert(elements[i], values[i]), lt[i]);
		return true;
	}

	void flattenDefine(Expression lhs, Expression rhs, ref Appender!(Expression[2][]) ap) {
		if(auto lhsTup = cast(ast_exp.TupleExp)lhs) {
			if(auto rhsTup = cast(ast_exp.TupleExp)rhs) {
				assert(lhsTup.e.length == rhsTup.e.length);
				foreach(i, subl; lhsTup.e) {
					flattenDefine(subl, rhsTup.e[i], ap);
				}
				return;
			}
		}
		Expression[2] p = [lhs, rhs];
		ap.put(p);
	}

	void performUpcastReplacements(ast_exp.AAssignExp.Replacement[] replacements) {
		foreach(repl; replacements) {
			auto prev = cast(ast_decl.VarDecl)repl.previous, new_ = cast(ast_decl.VarDecl)repl.new_;
			assert(prev && new_);
			auto pp = vars.getPtr(new_.getId);
			for(auto sc = parent; !pp && sc; sc = sc.parent) pp = sc.vars.getPtr(new_.getId);
			if(pp && pp.decl is new_ && pp.value) continue; // promotion already performed by an earlier const use (via promotedFrom)
			auto conv = ast_conv.typeExplicitConversion!true(prev.vtype, new_.vtype, ast_exp.TypeAnnotationType.annotation);
			assert(!!conv);
			defineVar(new_, genConvert(conv, getVar(prev, false)));
		}
	}

	Result genIndexRead(ast_exp.IndexExp ie, Expression lhse, ast_exp.SliceExp sl = null) { // (`sl`: a slice of the component `ie`, e.g., `x[i][l..r]`, which is moved out of it instead, see `genSliceRead`)
		performUpcastReplacements(ie.replacements);
		auto readTy = sl ? sl.type : ie.type;
		if(ast_ty.isEmpty(readTy)) {
			auto r = new CReg();
			ccg.writeCOp(opAbort, [r], []);
			return Result.aborts(r);
		}

		auto lhs = cast(ast_exp.Identifier) lhse;
		assert(lhs, "IndexExp(byRef=true) read not into Identifier");
		assert(lhs.type == readTy);

		auto chain = IndexChain(ie);
		auto var = vars.getPtr(chain.base.meaning.getId);
		assert(var && var.value);
		assert(var.decl is chain.base.meaning);
		if(var.carried.length) splitCarried(*var);
		unlend(*var);

		auto indices = chain.ie.map!(at => genIndex(at.a)).array;
		Index li, ri;
		if(sl) {
			li = genIndex(sl.l);
			ri = genIndex(sl.r);
			assert(!li.isQuantum && !ri.isQuantum, "quantum slice bounds");
		}
		auto b = defineBorrow(lhs, indices[]);
		if(sl) {
			b.slice = true;
			b.sliceL = li.creg;
			b.sliceR = ri.creg;
		}

		Value moveOut(ref Value v, Expression baseTy, Index[] indices, out Dummy dummy, out DummyTypes[] dummyTypes, ScopeWriter w) {
			if(!indices.length && sl) { // (the slice of the component, leaving a dummy of the slice's type, whose type the borrow records as for an index)
				auto r = w.implSliceSwapOut(v, baseTy, sl.type, b.sliceL, b.sliceR, dummy);
				dummyTypes ~= DummyTypes(dummy.type);
				dummy.type = null;
				return r;
			}
			if(!indices.length) {
				auto creg = v.creg;
				auto qtype = w.getQTypeRaw(baseTy, creg);
				dummy = Dummy(null, creg, qtype);
				auto r = w.valNewQ(creg, w.qcg.allocDummy(qtype));
				swap(v, r);
				r = w.genSubtype(r, baseTy, ie.type);
				dummyTypes ~= DummyTypes(baseTy);
				return r;
			}
			auto idx = indices[0];
			auto outerTy = baseTy;
			baseTy = structureOf(baseTy);
			v = w.opened(v, outerTy, baseTy);
			if(auto tupTy = cast(ast_ty.TupleTy) baseTy) {
				assert(!idx.isQuantum, "attempted quantum index replacement on tuple");
				auto ix = idx.creg;
				auto types = tupTy.types;
				Value moveOutTuple(ref Value v, size_t i, out Dummy dummy, out DummyTypes dummyTypes, ScopeWriter w) {
					auto vs = w.valUnpack(types, v);
					auto prc = vs[i].creg;
					auto r = moveOut(vs[i], types[i], indices[1..$], dummy, dummyTypes.next , w);
					auto v2 = w.valPack(types, vs);
					v = w.valNewQ(
						prc is r.creg ? v.creg : v2.creg,
						v2.qreg,
					);
					return r;
				}
				if(auto ii = ctx.asIndex(ix, types.length)) {
					dummyTypes ~= DummyTypes(null, []);
					return moveOutTuple(v, ii.get(), dummy, dummyTypes[0], w);
				}
				dummyTypes = new DummyTypes[](types.length);
				Value rec(size_t l, size_t r, ref Value v, out Dummy dummy, ScopeWriter w) {
					if(l + 1 < r) {
						size_t m = l + (r - l) / 2;
						auto cond = CondAny(w.ccg.intCmpLt(ix, w.ctx.literalInt(m)));
						ScopeWriter w0, w1;
						w.genSplit(cond, w0, null, w1, null);
						Value v0, v1;
						w.valSplit(cond, v0, v1, v);
						Dummy dummy0, dummy1;
						auto r0 = rec(m, r, v0, dummy0, w0);
						auto r1 = rec(l, m, v1, dummy1, w1);
						assert(!dummy0.type && !dummy1.type);
						auto creg = w.ccg.cond(cond.creg, dummy0.creg, dummy1.creg);
						auto qtype = w.ccg.cond(cond.creg, dummy0.qtype, dummy1.qtype);
						dummy = Dummy(null, creg, qtype);
						v = w.valMerge(cond, v0, v1);
						auto r_ = w.valMerge(cond, r0, r1);
						w0.checkEmpty(false);
						w1.checkEmpty(false);
						return r_;
					} else {
						auto r_ = moveOutTuple(v, l, dummy, dummyTypes[l], w);
						dummy.type = null;
						return r_;
					}
				}
				return rec(0, types.length, v, dummy, w);
			}
			dummyTypes = [DummyTypes(null, [])];
			Expression itemTy = null;
			if(auto vecTy = cast(ast_ty.VectorTy) baseTy) {
				itemTy = vecTy.next;
			}
			if(auto arrTy = cast(ast_ty.ArrayTy) baseTy) {
				itemTy = arrTy.next;
			}
			if(auto intTy = ast_ty.isFixedIntTy(baseTy)) {
				itemTy = ast_ty.Bool(intTy.isClassical);
			}
			assert(!!itemTy, format("Cannot index %s", baseTy));
			Dummy tmpDummy;
			Value r = w.implIndexSwapOut(v, baseTy, itemTy, idx, tmpDummy);
			Value rr = moveOut(r, itemTy, indices[1..$], dummy, dummyTypes[0].next, w);
			w.implIndexSwapIn(v, baseTy, baseTy, itemTy, idx, tmpDummy, r);
			return rr;
		}
		DummyTypes[] dummyTypes;
		Value r = moveOut(var.value, chain.base.type, indices, b.dummy, dummyTypes, this);
		if(!b.dummy.type) {
			assert(dummyTypes.length);
			b.dummyTypes = dummyTypes;
		}
		assert(b.dummy.type || b.dummyTypes.length);
		defineVar(lhs.meaning, r);
		return Result.passes();
	}

	Result genSliceRead(ast_exp.SliceExp sl, Expression lhse) { // (moves the slice of a variable out, leaving a dummy, as for an index, see `genIndexRead`)
		performUpcastReplacements(sl.replacements); // (e.g., a tuple promoted to a vector for a slice with bounds that are not constants, see `ast.semantic_.promoteQuantumReadAggregates`)
		if(auto ie = cast(ast_exp.IndexExp) sl.e) return genIndexRead(ie, lhse, sl); // (a slice of a component)
		if(ast_ty.isEmpty(sl.type)) {
			auto r = new CReg();
			ccg.writeCOp(opAbort, [r], []);
			return Result.aborts(r);
		}
		auto lhs = cast(ast_exp.Identifier) lhse;
		assert(lhs, "SliceExp(byRef=true) read not into Identifier");
		auto base = cast(ast_exp.Identifier) sl.e;
		assert(base, format("SliceExp(byRef=true) base not Identifier: %s", sl.e));
		auto var = vars.getPtr(base.meaning.getId);
		assert(var && var.value);
		assert(var.decl is base.meaning);
		if(var.carried.length) splitCarried(*var);
		unlend(*var);
		auto li = genIndex(sl.l), ri = genIndex(sl.r);
		assert(!li.isQuantum && !ri.isQuantum, "quantum slice bounds");
		auto b = defineBorrow(lhs, []);
		b.slice = true;
		b.sliceL = li.creg;
		b.sliceR = ri.creg;
		Value r = implSliceSwapOut(var.value, base.type, sl.type, li.creg, ri.creg, b.dummy);
		defineVar(lhs.meaning, r);
		return Result.passes();
	}

	Result genSliceWrite(ast_exp.SliceExp sl, Expression rhse, ast_exp.DefineExp de) { // (writes the slice of a variable back, see `genSliceRead`)
		if(auto ie = cast(ast_exp.IndexExp) sl.e) return genIndexWrite(ie, rhse, de, sl); // (a slice of a component)
		auto rhs = cast(ast_exp.Identifier) rhse;
		assert(rhs, "SliceExp(byRef=true) write not from Identifier");
		if(ast_ty.isEmpty(sl.type)) {
			auto r = new CReg();
			ccg.writeCOp(opAbort, [r], []);
			return Result.aborts(r);
		}
		Borrow b;
		auto rhsv = getBorrow(rhs, b);
		assert(b.slice && !b.indices.length);
		auto base = cast(ast_exp.Identifier) sl.e;
		assert(base, format("SliceExp(byRef=true) base not Identifier: %s", sl.e));
		auto var = vars.getPtr(base.meaning.getId());
		assert(var && var.value);
		if(var.carried.length) splitCarried(*var);
		unlend(*var);
		auto baseTy1 = typeForDecl(var.decl);
		auto baseTy2 = base.type;
		implSliceSwapIn(var.value, baseTy1, baseTy2, rhs.type, b.sliceL, b.sliceR, b.dummy, rhsv);
		void consumeMoved(Expression e) { // (as for an index, see `genIndexWrite`)
			if(cast(ast_exp.LambdaExp)e || cast(ast_decl.FunctionDef)e) return;
			if(auto tae = cast(ast_exp.TypeAnnotationExp)e) return consumeMoved(tae.e);
			if(auto id = cast(ast_exp.Identifier)e) {
				if(id.meaning && cast(ast_decl.VarDecl)id.meaning && !id.meaning.isToplevelDeclaration() && !id.constLookup && !id.implicitDup)
					valForget(genExpr(id));
				return;
			}
			foreach(c; e.components) consumeMoved(c);
		}
		consumeMoved(sl.l);
		consumeMoved(sl.r);
		if(base.type == typeForDecl(base.meaning)) {
			var.decl = base.meaning;
		} else {
			auto vd = new ast_decl.VarDecl(null);
			vd.loc = sl.loc;
			vd.vtype = base.type;
			var.decl = vd;
		}
		return Result.passes();
	}

	Result genIndexWrite(ast_exp.IndexExp ie, Expression rhse, ast_exp.DefineExp de, ast_exp.SliceExp sl = null) { // (`sl`: a slice of the component `ie`, e.g., `x[i][l..r]`, see `genIndexRead`)
		auto rhs = cast(ast_exp.Identifier) rhse;
		assert(rhs, "IndexExp(byRef=true) write not from Identifier");
		if(ast_ty.isEmpty(sl ? sl.type : ie.type)) {
			auto r = new CReg();
			ccg.writeCOp(opAbort, [r], []);
			return Result.aborts(r);
		}

		Borrow b;
		auto rhsv = getBorrow(rhs, b);
		auto indices = b.indices;
		assert(b.slice == !!sl);

		auto chain = IndexChain(ie);
		auto var = vars.getPtr(chain.base.meaning.getId());
		assert(var && var.value);
		if(var.carried.length) splitCarried(*var);
		unlend(*var);

		auto baseTy1 = typeForDecl(var.decl);
		auto baseTy2 = chain.base.type;

		void moveIn(ref Value v, Value rhsv, Expression baseTy1, Expression baseTy2, Index[] indices, DummyTypes[] dummyTypes, ScopeWriter w) {
			if(!indices.length && sl) { // (the slice of the component, see `genIndexRead`)
				assert(b.dummy.type || dummyTypes.length==1 && dummyTypes[0].type);
				auto dummyType = b.dummy.type ? b.dummy.type : dummyTypes[0].type;
				w.implSliceSwapIn(v, baseTy1, baseTy2, rhs.type, b.sliceL, b.sliceR, Dummy(dummyType, b.dummy.creg, b.dummy.qtype), rhsv);
				return;
			}
			if(!indices.length) {
				auto tmp = w.valNewQ(b.dummy.creg, w.qcg.allocDummy(b.dummy.qtype));
				assert(b.dummy.type || dummyTypes.length==1 && dummyTypes[0].type);
				auto dummyType = b.dummy.type ? b.dummy.type : dummyTypes[0].type;
				tmp = w.genSubtype(tmp, dummyType, baseTy1);
				w.valUndup(v, tmp);
				w.valForget(tmp);
				v = w.genSubtype(rhsv, rhs.type, baseTy2);
				return;
			}
			auto idx = indices[0];
			auto outerTy1 = baseTy1, outerTy2 = baseTy2;
			baseTy1 = structureOf(baseTy1);
			baseTy2 = structureOf(baseTy2);
			auto innerTy2 = baseTy2;
			v = w.opened(v, outerTy1, baseTy1);
			scope(success) v = w.opened(v, innerTy2, outerTy2);
			Expression arrayTy2 = null;
			bool makeArray = false;
			if(dummyTypes.length > 1) {
				if(auto at1 = cast(ast_ty.ArrayTy) baseTy1) {
					auto nbaseTy1 = ast_ty.vectorTy(at1.next, dummyTypes.length);
					// TODO: the length check is redundant
					auto conv = ast_conv.typeExplicitConversion!true(baseTy1, nbaseTy1, ast_exp.TypeAnnotationType.coercion);
					baseTy1 = nbaseTy1;
					v = w.genConvert(conv, v);
					makeArray = true;
				}
				if(auto at2 = cast(ast_ty.ArrayTy) baseTy2){
					baseTy2 = ast_ty.vectorTy(at2.next, dummyTypes.length);
					makeArray = true;
					arrayTy2 = at2;
				} else {
					assert(!makeArray);
				}
			}
			if(cast(ast_ty.TupleTy)baseTy1 || cast(ast_ty.TupleTy)baseTy2 || dummyTypes.length != (b.dummy.type ? 0 : 1))
			if(auto tt2 = baseTy2.isTupleTy()) {
				assert(!idx.isQuantum, "attempted quantum index replacement on tuple");
				auto ix = idx.creg;
				if(ast_ty.isSubtype(baseTy1, baseTy2)) {
					v = w.genSubtype(v, baseTy1, baseTy2);
					baseTy1 = baseTy2;
				}
				auto tt1 = baseTy1.isTupleTy();
				assert(!!tt1);
				Expression[] types1, types2;
				if(auto tupTy1 = cast(ast_ty.TupleTy) baseTy1) {
					types1 = tupTy1.types;
				} else {
					types1 = iota(tt1.length).map!(i => tt1[i]).array;
				}
				if(auto tupTy2 = cast(ast_ty.TupleTy) baseTy2) {
					types2 = tupTy2.types;
				} else {
					types2 = iota(tt2.length).map!(i => tt2[i]).array;
				}
				assert(types1.length == types2.length);
				void moveInTuple(ref Value v, Value rhsv, size_t i, DummyTypes dummyTypes, ScopeWriter w) {
					auto vs = w.valUnpack(types1, v);
					auto prc = vs[i].creg;
					moveIn(vs[i], rhsv, types1[i], types2[i], indices[1..$], dummyTypes.next, w);
					Expression[] types3;
					if(types1[i] == types2[i]) {
						types3 = types1;
					} else {
						types3 = iota(types1.length).map!(k => i!=k ? types1[k] : types2[k]).array;
					}
					auto v2 = w.valPack(types3, vs);
					v = w.valNewQ(
						prc is vs[i].creg ? v.creg : v2.creg, // (not the register of `rhsv`, which is the value of the component at the innermost index)
						v2.qreg,
					);
					v = genSubtype(v, ast_ty.tupleTy(types3), baseTy2);
				}
				if(auto ii = ctx.asIndex(ix, types2.length)) {
					assert(dummyTypes.length == 1);
					moveInTuple(v, rhsv, ii.get(), dummyTypes[0], w);
					return;
				}
				if(dummyTypes.length == 1 && types2.length != 1) {
					dummyTypes = repeat(dummyTypes[0], types2.length).array;
				}
				assert(dummyTypes.length == types2.length);
				void rec(size_t l, size_t r, ref Value v, Value rhsv, ScopeWriter w) {
					if(l + 1 < r) {
						size_t m = l + (r - l) / 2;
						auto cond = CondAny(w.ccg.intCmpLt(ix, w.ctx.literalInt(m)));
						ScopeWriter w0, w1;
						w.genSplit(cond, w0, null, w1, null);
						Value v0, v1;
						w.valSplit(cond, v0, v1, v);
						Value rhsv0, rhsv1;
						w.valSplit(cond, rhsv0, rhsv1, rhsv);
						rec(m, r, v0, rhsv0, w0);
						rec(l, m, v1, rhsv1, w1);
						v = w.valMerge(cond, v0, v1);
						w0.checkEmpty(false);
						w1.checkEmpty(false);
					} else {
						moveInTuple(v, rhsv, l, dummyTypes[l], w);
					}
				}
				rec(0, types2.length, v, rhsv, w);
				if(makeArray) {
					assert(!!arrayTy2);
					v = w.genSubtype(v, baseTy2, arrayTy2);
				}
				return;
			}
			assert(dummyTypes.length == (b.dummy.type ? 0 : 1));
			Expression itemTy1 = null;
			if(auto vecTy1 = cast(ast_ty.VectorTy) baseTy1) {
				itemTy1 = vecTy1.next;
			}
			if(auto arrTy1 = cast(ast_ty.ArrayTy) baseTy1) {
				itemTy1 = arrTy1.next;
			}
			if(auto intTy1 = ast_ty.isFixedIntTy(baseTy1)) {
				itemTy1 = ast_ty.Bool(intTy1.isClassical);
			}
			assert(!!itemTy1, format("Cannot index %s", baseTy1));
			Expression itemTy2 = null;
			if(auto vecTy2 = cast(ast_ty.VectorTy) baseTy2) {
				itemTy2 = vecTy2.next;
			}
			if(auto arrTy2 = cast(ast_ty.ArrayTy) baseTy2) {
				itemTy2 = arrTy2.next;
			}
			if(auto intTy2 = ast_ty.isFixedIntTy(baseTy2)) {
				itemTy2 = ast_ty.Bool(intTy2.isClassical);
			}
			assert(!!itemTy2, format("Cannot index %s", baseTy2));
			Value r;
			Dummy dummy;
			if(indices.length == 1 && !sl) {
				r = w.genSubtype(rhsv, rhs.type, itemTy2);
				dummy = b.dummy;
				if(!dummy.type) {
					assert(dummyTypes.length == 1 && dummyTypes[0].next.length == 1);
					dummy.type = dummyTypes[0].next[0].type;
					assert(!!dummy.type);
				}
			} else {
				r = w.implIndexSwapOut(v, baseTy1, itemTy1, idx, dummy);
				DummyTypes[] ndummyTypes;
				if(dummyTypes.length) {
					assert(dummyTypes.length == 1);
					ndummyTypes = dummyTypes[0].next;
				}
				moveIn(r, rhsv, itemTy1, itemTy2, indices[1..$], ndummyTypes, w);
			}
			w.implIndexSwapIn(v, baseTy1, baseTy2, itemTy2, idx, dummy, r);
		}

		moveIn(var.value, rhsv, baseTy1, baseTy2, indices, b.dummyTypes, this);

		foreach(ref index; indices) {
			index.forget(this);
		}
		void consumeMoved(Expression e) { // (the write-back reuses the indices of the borrow, but its index consumes the variables that it moves, e.g., `j` in `xs[h(j)]` at the last use of `j`)
			if(cast(ast_exp.LambdaExp)e || cast(ast_decl.FunctionDef)e) return;
			if(auto tae = cast(ast_exp.TypeAnnotationExp)e) return consumeMoved(tae.e);
			if(auto id = cast(ast_exp.Identifier)e) {
				if(id.meaning && cast(ast_decl.VarDecl)id.meaning && !id.meaning.isToplevelDeclaration() && !id.constLookup && !id.implicitDup)
					valForget(genExpr(id));
				return;
			}
			foreach(c; e.components) consumeMoved(c);
		}
		foreach(at; chain.ie) consumeMoved(at.a);
		if(sl) {
			consumeMoved(sl.l);
			consumeMoved(sl.r);
		}

		if(chain.base.type == typeForDecl(chain.base.meaning)) {
			var.decl = chain.base.meaning;
		} else {
			// Create temporary decl
			auto vd = new ast_decl.VarDecl(null);
			vd.loc = ie.loc;
			vd.vtype = chain.base.type;
			var.decl = vd;
		}
		return Result.passes();
	}

	Result genEmptyAssignment(Expression rhs) { // (an assignment whose right-hand side does not complete, e.g., an index out of bounds, does not complete either, as a definition, see `implStmt(DefineExp)`: the code after it does not merge the variables of its path, e.g., of the branch of the conditional that a `for` loop whose body does not complete an iteration is lowered to, see `ast.looplowering.lowerLoopImpl`)
		auto v = genExpr(rhs);
		valDeallocError(v);
		return Result.aborts(v.creg);
	}

	Result implStmt(ast_exp.AssignExp e) {
		if(ast_ty.isEmpty(e.e2.type)) return genEmptyAssignment(e.e2);
		MapSX!(void*,ast_decl.Declaration) declMap;

		foreach(repl; e.replacements) {
			declMap[cast(void*)repl.previous] = repl.new_;
		}

		auto v = genExpr(e.e2);
		auto vTy = e.e2.type;
		if(e.witnesses.length) {
			v = openUnions(e.witnesses, e.opened, v);
			vTy = e.opened[$ - 1];
		}

		// TODO
		valForget(genExpr(e.e1));

		// HACK?
		auto lhs2 = e.e1.copy(ast_exp.Expression.CopyArgs(true, true));
		assert(lhs2);
		foreach(id; lhs2.freeVars) {
			if (auto d = declMap.getPtr(cast(void*)id.meaning)) {
				id.meaning = *d;
			}
		}
		lhs2 = lhs2.copy(ast_exp.Expression.CopyArgs(false, true));
		ast_sem.expressionSemantic(lhs2, semContext(false));
		genLhs(lhs2, v, vTy);

		return Result.passes();
	}

	Result implStmt(ast_exp.CatAssignExp e) {
		auto lhs = cast(ast_exp.Identifier) e.e1;
		assert(lhs, "TODO AssignExp with non-Identifier LHS");

		auto rhs = e.e2;
		assert(!rhs.constLookup, "CatAssignExp RHS const");

		auto var1 = cast(ast_decl.VarDecl) lhs.meaning;
		assert(var1, "LHS of assignment not VarDecl");
		assert(e.replacements.length == 1);
		assert(e.replacements[0].previous is var1);
		auto var2 = cast(ast_decl.VarDecl) e.replacements[0].new_;
		assert(var2, "LHS of assignment not VarDecl");

		Value rhsV = genExpr(rhs);
		Value lhsV = genExpr(lhs);
		auto v = genConcat(var2.vtype, lhsV, lhs.type, rhsV, rhs.type);
		defineVar(var2, v);
		return Result.passes();
	}

	Result implStmt(TokenType op)(BinaryExp!op e) if(op != Tok!opAssign && op != Tok!opConcatAssign && is(BinaryExp!op: ast_exp.AAssignExp)) {
		if(ast_ty.isEmpty(e.e2.type)) return genEmptyAssignment(e.e2); // (as the lowering, a call of the operator, does not show it)
		auto lowered = ast_low.getLowering!op(e, nscope);
		assert(lowered, format("Failed to lower expression: %s", e));
		return genStmt(lowered);
	}

	Result implStmt(ast_exp.WithExp e) {
		BorrowScope oldBscope;
		auto bsc = new BorrowScope();

		oldBscope = bscope;
		bscope = bsc;
		Result r1 = implStmt(e.trans);
		bscope = oldBscope;
		assert(!r1.isReturn && !r1.isConditionalReturn, "TODO return in with statement");
		if(r1.isAbort) return r1;

		performUpcastReplacements(e.replacements);
		Result r2 = implStmt(e.bdy);
		assert(!r2.isReturn && !r2.isConditionalReturn, "TODO return in with statement");
		if(r2.isAbort) return r2;

		oldBscope = bscope;
		bscope = bsc;
		bsc.isItrans = true;
		Result r3 = implStmt(e.itrans);
		bscope = oldBscope;
		assert(!r3.isReturn && !r3.isConditionalReturn, "TODO return in with statement");
		if(r3.isAbort) return r3;

		return Result.passes();
	}

	Result implSwap(ast_exp.DefineExp orig) {
		auto origVars = cast(ast_exp.TupleExp)orig.e2;
		assert(origVars && origVars.e.length == 2);

		auto ie1 = cast(ast_exp.IndexExp)origVars.e[0];
		assert(!!ie1);
		auto ie2 = cast(ast_exp.IndexExp)origVars.e[1];
		assert(!!ie2);
		performUpcastReplacements(ie1.replacements);
		ie1.replacements = [];

		bool hasQuantumIndices(ast_exp.IndexExp idx) {
			for(; idx; idx = cast(ast_exp.IndexExp)idx.e) {
				if(idx.a.type && !ast_ty.isClassical(idx.a.type)) {
					return true;
				}
			}
			return false;
		}
		bool swapsIndices() { // (the indices on the left are those on the right, swapped)
			auto lhs = cast(ast_exp.TupleExp)orig.e1;
			if(!lhs || lhs.e.length != 2) return false;
			auto ie3 = cast(ast_exp.IndexExp)lhs.e[0], ie4 = cast(ast_exp.IndexExp)lhs.e[1];
			return ie3 && ie4 && ie3.a == ie2.a && ie4.a == ie1.a;
		}
		bool tupleResult() { // (the components keep different types, e.g., `x:!𝔹×!ℕ×!𝔹` with an index that is not known statically)
			auto lhs = cast(ast_exp.TupleExp)orig.e1;
			auto ie3 = lhs ? cast(ast_exp.IndexExp)lhs.e[0] : null;
			return ie3 && !!cast(ast_ty.TupleTy)ie3.e.type;
		}
		if(cast(ast_exp.IndexExp)ie1.e || cast(ast_exp.IndexExp)ie2.e || hasQuantumIndices(ie1) || hasQuantumIndices(ie2) || !swapsIndices() || tupleResult()) {
			auto lowering = ast_low.getSwapLowering(orig, nscope); // TODO just do this for every swap, not just the hard cases?
			assert(!!lowering, format("Failed to lower swap: %s", orig));
			return genStmt(lowering);
		}
		auto arrIn = cast(ast_exp.Identifier)ie1.e;
		assert(arrIn && ie2.e == arrIn);
		auto index1 = ie1.a;
		auto index2 = ie2.a;

		auto origVars2 = cast(ast_exp.TupleExp)orig.e1;
		assert(origVars2);
		assert(origVars2.e.length == 2);
		auto ie3 = cast(ast_exp.IndexExp)origVars2.e[0];
		assert(ie3);
		auto arrOut = cast(ast_exp.Identifier)ie3.e;
		assert(ie3.a == index2);
		auto ie4 = cast(ast_exp.IndexExp)origVars2.e[1];
		assert(ie4);
		assert(ie4.e == arrOut);
		assert(ie4.a == index1);

		assert(arrIn.meaning !is arrOut.meaning);

		auto outTy = typeForDecl(arrOut.meaning);

		assert(arrIn.type == typeForDecl(arrIn.meaning));
		assert(arrOut.type == outTy);

		Value v = getVar(arrIn.meaning, false);

		assert(!cast(ast_ty.TupleTy)outTy);

		Index idx1 = genIndex(index1);
		Index idx2 = genIndex(index2);
		assert(!idx1.isQuantum && !idx2.isQuantum, "TODO quantum index swap");
		CReg i1 = idx1.creg, i2 = idx2.creg;

		v = genSubtype(v, arrIn.type, outTy);

		Expression itemTy;
		CReg len;
		bool packArray;
		if (auto vecTy = cast(ast_ty.VectorTy)outTy) {
			itemTy = vecTy.next;
			len = getVectorLength(vecTy);
			packArray = false;
		} else if (auto arrTy = cast(ast_ty.ArrayTy)outTy) {
			itemTy = arrTy.next;
			v = valArrayToVector(itemTy, len, v);
			packArray = true;
		} else if (auto intTy = ast_ty.isFixedIntTy(outTy)) {
			if (intTy.isClassical) {
				auto bits = getNumericBits(intTy);
				ccg.checkLtInt(true, i1, bits);
				ccg.checkLtInt(true, i2, bits);
				CReg m1 = ccg.intPow2(i1);
				CReg m2 = ccg.intPow2(i2);
				CReg m = ccg.intAdd(m1, m2);
				CReg c1 = ccg.intCmpEq(ccg.intBitAnd(v.creg, m1), m1);
				CReg c2 = ccg.intCmpEq(ccg.intBitAnd(v.creg, m2), m2);
				CReg r = ccg.emitPureOp("cond", [ccg.boolNe(c1, c2), v.creg, ccg.intBitXor(v.creg, m)]);
				if(intTy.isSigned) r = ccg.intMakeSigned(bits, r);
				defineVar(arrOut.meaning, valNewC(r));
				return Result.passes();
			}
			itemTy = ast_ty.Bool(false);
			len = getNumericBits(intTy);
			packArray = false;
		} else {
			assert(0, format("item swap on %s", outTy));
		}

		CReg cr = null;
		if (v.hasClassical) {
			cr = v.creg;
			cr = ccg.boxReplace(ctypeSilqTuple, len, cr, i1, ccg.boxIndex(ctypeSilqTuple, len, v.creg, i2));
			cr = ccg.boxReplace(ctypeSilqTuple, len, cr, i2, ccg.boxIndex(ctypeSilqTuple, len, v.creg, i1));
		}

		QReg qr = null;
		if (v.hasQuantum) {
			CReg qtypes = getVectorQTypes(itemTy, len, v.creg);
			CReg qtypes2;
			if (cr && typeHasQDep(itemTy)) {
				qtypes2 = getVectorQTypes(itemTy, len, cr);
			} else {
				qtypes2 = qtypes;
			}

			CReg isEq = ccg.intCmpEq(i1, i2);
			CReg isLt = ccg.intCmpLt(i1, i2);

			QCGen cgNe = qcg.withCond(CondAny(isEq, false));
			QCGen cgLt = cgNe.withCond(CondAny(isLt, true));
			QCGen cgGt = cgNe.withCond(CondAny(isLt, false));

			// First split into lt/gt
			auto eqSplit = qcg.csplit(CondC(isEq), v.qreg);
			auto qrNe = eqSplit[0], qrEq = eqSplit[1];
			auto ltSplit = cgNe.csplit(CondC(isLt), qrNe);
			auto qrGt = ltSplit[0], qrLt = ltSplit[1];

			qrLt = implSwapQuantum(cgLt, qrLt, len, qtypes, qtypes2, i1, i2);
			qrGt = implSwapQuantum(cgGt, qrGt, len, qtypes, qtypes2, i2, i1);

			qrNe = cgNe.cmerge(CondC(isLt), qrGt, qrLt);
			qr = qcg.cmerge(CondC(isEq), qrNe, qrEq);
		}

		v = valNewQ(cr, qr);
		if (packArray) {
			v = valVectorToArray(len, v);
		}
		defineVar(arrOut.meaning, v);

		return Result.passes();
	}

	static QReg implSwapQuantum(QCGen qcg, QReg qr, CReg len, CReg qtypes, CReg qtypes2, CReg i1, CReg i2) {
		// Swap qr[i1] and qr[i2], where i1 < i2
		auto ccg = qcg.ccg;
		auto ctx = ccg.ctx;

		auto left = new QReg();
		auto v1t = new QReg();
		auto mid = new QReg();
		auto v2t = new QReg();
		auto right = new QReg();

		auto midLen = ccg.intSub(ccg.intSub(i2, i1), ctx.intOne);
		auto rightLen = ccg.intSub(ccg.intSub(len, i2), ctx.intOne);
		auto slices = [i1, ctx.intOne, midLen, ctx.intOne, rightLen];

		auto parts = qcg.uncat(len, qtypes, slices, qr);
		swap(parts[1], parts[3]);
		return qcg.cat(len, qtypes2, slices, parts);
	}

	void genNoopLoop(ast_exp.CompoundExp s) {
		auto sc = s.blscope_;
		assert(sc);

		// stderr.writef("outer scope %s\n", cast(void*)nscope);
		// stderr.writef("inner scope %s\n", cast(void*)sc);
		foreach(inner1; sc.splitVars) {
			auto id = inner1.getId;
			// stderr.writef("var %s\n", id);
			// stderr.writef("  inner1 %s scope %s\n", cast(void*)inner1, cast(void*)inner1.scope_);
			assert(inner1.scope_ is sc);

			assert(!inner1.mergedFrom);
			assert(!inner1.mergedInto);

			auto outer1 = inner1.splitFrom;
			// stderr.writef("  outer1 %s scope %s\n", cast(void*)outer1, cast(void*)outer1.scope_);
			assert(outer1.getId == id);
			assert(outer1.splitInto.length == 2);
			assert(outer1.splitInto[1] is inner1);
			assert(!outer1.mergedInto);
			assert(outer1.scope_ is nscope);

			auto mid = outer1.splitInto[0];
			// stderr.writef("  mid %s scope %s\n", cast(void*)mid, cast(void*)mid.scope_);
			assert(mid.getId == id);
			assert(mid.splitFrom is outer1);

			assert(!mid.splitInto);
			assert(!mid.mergedFrom);

			auto outer2 = mid.mergedInto;
			// stderr.writef("  outer2 %s scope %s\n", cast(void*)outer2, cast(void*)outer2.scope_);
			assert(outer2.scope_ is nscope);
			assert(outer2.getId == id);
			assert(!outer2.splitFrom);
			assert(outer2.mergedFrom.length == 2);
			assert(outer2.mergedFrom[1] is mid);

			auto inner2 = outer2.mergedFrom[0];
			// stderr.writef("  inner2 %s scope %s\n", cast(void*)inner2, cast(void*)inner2.scope_);
			assert(inner2.scope_ is sc);
			assert(inner2.mergedInto is outer2);
			assert(!inner2.splitFrom);
			assert(!inner2.splitInto);

			auto val = getVar(outer1, false);
			val = genSubtype(val, typeForDecl(outer1), typeForDecl(outer2));
			defineVar(outer2, val);
		}
	}

	Result implStmt(ast_exp.ForExp e) {
		assert(ctx.options.compileLoopsAsNoOps, "TODO ForExp");
		assert(e.fescope_ == e.bdy.blscope_);
		if(auto range=e.aggr.isRange()) {
			genExpr(range.left);
			if(range.step) genExpr(range.step);
			genExpr(range.right);
		} else {
			assert(0, "TODO non-ranged ForExp");
		}
		genNoopLoop(e.bdy);
		return Result.passes();
	}

	Result implStmt(ast_exp.WhileExp e) {
		assert(ctx.options.compileLoopsAsNoOps, "TODO WhileExp");
		auto v = genExprAs(e.cond, ast_ty.Bool(true));
		if(v.creg is ctx.boolTrue) {
			auto r = new CReg();
			// at e.loc.line
			ccg.writeCOp(opAbort, [r], []);
			return Result.aborts(r);
		}
		genNoopLoop(e.bdy);
		return Result.passes();
	}

	Result implStmt(ast_exp.DoWhileExp e) {
		assert(0, "TODO DoWhileExp"); // (the body's definitions remain visible after the loop: it is never a no-op)
	}

	Result implStmt(ast_exp.RepeatExp e) {
		assert(ctx.options.compileLoopsAsNoOps, "TODO RepeatExp");
		genExpr(e.num);
		genNoopLoop(e.bdy);
		return Result.passes();
	}

	Result implStmt(T)(T e) if(ast_exp.isOneOf!(T,ast_exp.exprStmKinds)) {
		assert(e.constLookup);
		Value v = genExpr(e);
		if (ast_ty.isEmpty(e.type)) {
			return Result.aborts(v.creg);
		}
		valForget(v);
		return Result.passes();
	}

	CReg getVectorLength(ast_ty.VectorTy ty) {
		try {
			return getExprNat(ty.num);
		} catch(AssertError exc) {
			exc.msg = format("%s\nat %s, vector length: %s", exc.msg, ty.loc, ty);
			throw exc;
		}
	}

	CReg getNumericBits(ast_ty.FixedIntTy intTy) {
		auto e = intTy.bits;
		assert(!!e);
		try {
			return getExprNat(e);
		} catch(AssertError exc) {
			exc.msg = format("%s\nat %s, numeric bits: %s", exc.msg, e.loc, e);
			throw exc;
		}
	}

	CReg getZmodN(ast_ty_ZmodTy zmodTy) {
		auto e = zmodTy.N;
		assert(!!e);
		try {
			return getExprNat(e);
		} catch(AssertError exc) {
			exc.msg = format("%s\nat %s, zmod N: %s", exc.msg, e.loc, e);
			throw exc;
		}
	}

	static struct TypeCall { // (the value of a call in a type)
		CReg value;
		bool run; // (also its effect, i.e., whether it fails)
	}

	static bool isTypeCall(Expression e) { // (a call that types run once, see `typeCall`: not of the functions of the prelude and of operators)
		auto ce = cast(ast_exp.CallExp) e;
		if(!ce || ce.isClassical_ || !ce.isSemCompleted() || !ce.type || ast_ty.isEmpty(ce.type)) return false;
		if(cast(ast_ty.ProductTy) ast_exp.unfoldTypeVariable(ce.type) || !typeHasClassical(ce.type) || typeHasQuantum(ce.type) || !ce.isDeterministic()) return false;
		Expression f = ce.e;
		while(auto sube = cast(ast_exp.CallExp) f) f = sube.e;
		auto id = cast(ast_exp.Identifier) f;
		if(!id || !id.meaning || ast_sem.isBuiltIn(id) != ast_sem.BuiltIn.none) return false;
		auto tsc = cast(ast_scope.TopScope) id.meaning.scope_;
		return !tsc || !util.among(tsc.moduleName, ".prelude", ".operators");
	}

	TypeCall* cachedCall(ExprInfo ei, bool run) {
		for(auto par = this; par; par = par.parent) {
			if(auto p = par.cachedCalls.getPtr(ei)) if(p.run || !run) return p;
		}
		return null;
	}

	CReg typeCall(ExprInfo ei) {
		if(auto p = cachedCall(ei, false)) return p.value;
		auto sc = evalScope(ei);
		auto subsc = sc.typeScope();
		auto r = subsc.genCallValue(cast(ast_exp.CallExp) ei.expr).creg;
		subsc.checkEmpty(false);
		sc.cachedCalls[ei] = TypeCall(r, false);
		return r;
	}

	Value genTypeExpr(Expression e) { // (a type outside of types: its calls run here unless they have been run before)
		bool calls = false;
		if(!qcg.inType) foreach(x; e.subexpressions) {
			auto id = cast(ast_exp.Identifier) x;
			if(cast(ast_exp.LetExp) x || cast(ast_exp.LambdaExp) x || cast(ast_exp.OpenExp) x || id && !id.constLookup && !id.implicitDup && cast(ast_decl.VarDecl) id.meaning) { // (it consumes or defines variables)
				calls = false;
				break;
			}
			if(isTypeCall(x)) calls = true;
		}
		auto prev = sharesCalls;
		sharesCalls = calls;
		scope(exit) sharesCalls = prev;
		return genExpr(e);
	}

	CReg getExprNat(Expression expr) {
		ExprInfo ei = ctx.exprEval(expr);
		for(auto par = this; par; par = par.parent) {
			if(auto p = par.cachedNat.getPtr(ei)) return *p;
		}

		auto sc = evalScope(ei);
		auto subsc = sc.typeScope();
		auto r = subsc.implExprNat(ei.expr);
		subsc.checkEmpty(false);

		sc.cachedNat[ei] = r;
		return r;
	}

	CReg implExprNat(Expression expr) {
		return genExprAs(expr, ast_ty_Nt()).creg;
	}

	void pinType(Expression ty) {
		assert(ast_ty.isType(ty), format("not a type: %s of type %s", ty, ty.type));
		// Make sure the type is evaluated in this scope to remove rendundancy
		// in the sub-scopes.
		getRTTI(ty);
	}

	// evaluates all type-level numeric expressions of `ty` (vector lengths,
	// integer bit widths, zmod moduli) as well as its RTTI, so that later
	// processing of values of this type does not need to evaluate them (the
	// variables they mention may have been consumed in the meantime)
	void pinTypeDeep(Expression ty) {
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			getVectorLength(vecTy);
			pinTypeDeep(vecTy.next);
		} else if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			foreach(run; tupTy.runs) pinTypeDeep(run.type);
		} else if(auto intTy = ast_ty.isFixedIntTy(ty)) {
			getNumericBits(intTy);
		} else if(auto zmodTy = ast_ty_isZmodTy(ty)) {
			getZmodN(zmodTy);
		} else if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			pinTypeDeep(arrTy.next);
		}
		pinType(ty);
	}

	// makes the values that `w` pinned for the types of its merged variables
	// (see `genCompoundStmt`) available in this writer, which continues after
	// `w` under `cond` without seeing its registers
	void carryPinned(ScopeWriter w, CondAny cond) {
		bool mentionsForgotten(Expression e) {
			foreach(id; ast_ty.freeIdentifiers(e))
				if(id.meaning && w.nscope.forgottenVars.canFind!(d => d is id.meaning || d.isSplitFrom(id.meaning))) return true;
			return false;
		}
		void carry(Expression e) {
			if(!mentionsForgotten(e)) return;
			auto ei = ctx.exprEval(e);
			if(ei in cachedNat) return;
			auto creg = w.getExprNat(e);
			cachedNat[ei] = cond.isQuantum ? creg : ccg.removeCond(cond.ccond, creg); // (classical values do not depend on quantum conditions)
		}
		void rec(Expression ty) {
			if(!mentionsForgotten(ty)) return;
			if(auto vecTy = cast(ast_ty.VectorTy) ty) {
				carry(vecTy.num);
				rec(vecTy.next);
			} else if(auto tupTy = cast(ast_ty.TupleTy) ty) {
				foreach(run; tupTy.runs) rec(run.type);
			} else if(auto intTy = ast_ty.isFixedIntTy(ty)) {
				carry(intTy.bits);
			} else if(auto zmodTy = ast_ty_isZmodTy(ty)) {
				carry(zmodTy.N);
			} else if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
				rec(arrTy.next);
			}
			auto ei = ctx.exprEval(ty);
			auto structural = cast(ast_ty.Type) ei.expr || ast_ty.isFixedIntTy(ei.expr) || ast_ty_isZmodTy(ei.expr);
			if(structural && !getSimpleRTTI(ei.expr) && ei !in cachedRTTI) cachedRTTI[ei] = new RTTI(this, ei); // (as `pinType`, evaluated in this writer)
		}
		foreach(decl; w.nscope.mergedVars) if(auto ty = typeForDecl(decl)) rec(ty);
	}

	RTTI getRTTI(Expression ty) {
		assert(ast_ty.isType(ty), format("not a type: %s of type %s", ty, ty.type));
		try {
			if(auto r = getSimpleRTTI(ty)) {
				return r;
			}
			ExprInfo ei = ctx.exprEval(ty);
			ty = ei.expr;
			if(auto r = getSimpleRTTI(ty)) {
				return r;
			}
			for(auto par = this; par; par = par.parent) {
				if(auto p = par.cachedRTTI.getPtr(ei)) return *p;
			}
			auto sc = evalScope(ei);
			assert(ei !in sc.cachedRTTI);

			auto r = new RTTI(sc, ei);
			sc.cachedRTTI[ei] = r;
			if(!cast(ast_ty.Type) ty && !ast_ty.isFixedIntTy(ty) && !ast_ty_isZmodTy(ty)) {
				auto subsc = sc.typeScope();
				r._packed = subsc.genValue(ty).creg;
				subsc.checkEmpty(false);
			}
			return r;
		} catch(AssertError exc) {
			exc.msg = format("%s\nat %s, type: %s", exc.msg, ty.loc, ty);
			throw exc;
		}
	}

	RTTI getSimpleRTTI(Expression ty) {
		ty = ty.eval();
		if(!typeHasQuantum(ty)) {
			if(!typeHasClassical(ty)) {
				return ctx.unitRTTI;
			}
			return ctx.classicalRTTI;
		}
		if(ty == ast_ty.Bool(false)) {
			return ctx.qubitRTTI;
		}
		if(auto prodTy = cast(ast_ty.ProductTy) ty) {
			auto hasConst = hasConstCapture(prodTy.captureAnnotation);
			auto hasMoved = hasMovedCapture(prodTy.captureAnnotation);
			assert(hasConst || hasMoved);
			if(hasConst && hasMoved) return ctx.qfuncOnceRTTI;
			return hasMoved ? ctx.qfuncMovedRTTI : ctx.qfuncConstRTTI;
		}
		return null;
	}

	CReg getVectorQTypes(Expression itemTy, CReg len, CReg cc) {
		if(len is ctx.intZero) {
			return ccg.boxPack(ctypeQtArray, []);
		}
		if(!cc || !typeHasQDep(itemTy)) {
			auto qti = getQTypeRaw(itemTy, null);
			return ccg.boxRepeat(ctypeQtArray, len, qti);
		}
		auto qtf = ccg.funcPack("silq_builtin.qtype_vec_d", [len, getRTTI(itemTy).qtypeF, cc]);
		return ccg.funcApply("silq_builtin.iter_qtypes", [qtf, len]);
	}

	void variadicRTTIs(ast_ty.VariadicTy varTy, out CReg len, out CReg rttis) {
		auto list = genExpr(varTy.next).creg;
		if(auto vecTy = cast(ast_ty.VectorTy) varTy.next.type) {
			len = getVectorLength(vecTy);
			rttis = list;
			return;
		}
		assert(cast(ast_ty.ArrayTy) varTy.next.type, format("unexpected variadic type %s", varTy));
		len = ccg.getArrayLength(list);
		rttis = ccg.getArrayItems(list);
	}

	CReg variadicClassical(CReg len, CReg cc) {
		if(cc && cc !is ctx.nullReg) return cc;
		return ccg.boxRepeat(ctypeSilqTuple, len, ctx.nullReg);
	}

	CReg getVariadicQTypes(CReg len, CReg rttis, CReg cc) {
		auto qtf = ccg.funcPack("silq_builtin.qtype_variadic_d", [len, rttis, variadicClassical(len, cc)]);
		return ccg.funcApply("silq_builtin.iter_qtypes", [qtf, len]);
	}

	CReg getVectorQType(Expression itemTy, CReg len, CReg cc) {
		if(len is ctx.intZero) {
			return ctx.qtUnit;
		}
		if(!cc || !typeHasQDep(itemTy)) {
			auto items = getQTypeRaw(itemTy, null);
			return ccg.qtVector(items, len);
		}
		if(auto p = ctx.asUnroll(len)) {
			auto n = p.get();
			auto items = iota(n).map!(i => getQTypeRaw(itemTy, ccg.boxIndex(ctypeSilqTuple, n, cc, i))).array;
			return ccg.qtTuple(items);
		}
		return ccg.qtArray(len, getVectorQTypes(itemTy, len, cc));
	}

	CReg getQTypeRaw(Expression ty, CReg cc, bool mayUseRTTI = true) {
		assert(ty);
		assert(ty.isSemEvaluated());
		if(!typeHasQuantum(ty)) {
			return ctx.qtUnit;
		}
		if(ty == ast_ty.Bool(false)) {
			return ctx.qtQubit;
		}
		if(auto prodTy = cast(ast_ty.ProductTy) ty) {
			assert(cc);
			if(hasConstCapture(prodTy.captureAnnotation) && hasMovedCapture(prodTy.captureAnnotation)) {
				auto qtypes = ccg.qfuncQType2(cc);
				auto qtypeConst = qtypes[0], qtypeMoved = qtypes[1];
				return ccg.qtTuple([qtypeConst, qtypeMoved]);
			} else {
				return ccg.qfuncQType(cc);
			}
		}
		if(cc && !typeHasQDep(ty)) {
			cc = null;
		}
		ScopeWriter sc;
		if(cc) {
			assert(typeHasClassical(ty));
			sc = this;
		} else {
			auto ei = ctx.exprEval(ty);
			if(mayUseRTTI) {
				for(sc = this; sc; sc = sc.parent) {
					if(ei in sc.cachedRTTI) break;
				}
			}
			if(!sc) sc = evalScope(ei);
		}
		return sc.getQTypeImpl(ty, cc, mayUseRTTI);
	}

	CReg getQTypeImpl(Expression ty, CReg cc, bool mayUseRTTI) {
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			size_t n = tupTy.types.length;
			auto items = iota(n).map!(i => getQTypeRaw(tupTy.types[i], ccg.boxIndex(ctypeSilqTuple, n, cc, i))).array;
			return ccg.qtTuple(items);
		}
		if(auto intTy = ast_ty.isFixedIntTy(ty)) {
			assert(!intTy.isClassical);
			assert(!cc);
			auto bits = getNumericBits(intTy);
			return ccg.qtVector(ctx.qtQubit, bits);
		}
		if(auto zmodTy = ast_ty_isZmodTy(ty)) {
			assert(!zmodTy.isClassical);
			assert(!cc);
			auto zmodBits = ccg.zmodNToBits(getZmodN(zmodTy), zmodTy.isStar);
			return ccg.qtVector(ctx.qtQubit, zmodBits);
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			auto len = getVectorLength(vecTy);
			return getVectorQType(vecTy.next, len, cc);
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			CReg len = ccg.getArrayLength(cc);
			if(typeHasQDep(arrTy.next)) {
				cc = ccg.getArrayItems(cc);
			} else {
				cc = null;
			}
			return getVectorQType(arrTy.next, len, cc);
		}
		if(auto varTy = cast(ast_ty.VariadicTy) ty) {
			CReg len, rttis;
			variadicRTTIs(varTy, len, rttis);
			if(len is ctx.intZero) return ctx.qtUnit;
			return ccg.qtArray(len, getVariadicQTypes(len, rttis, cc));
		}
		if(auto unionTy = cast(ast_ty.UnionTy) ty) {
			ScopeWriter sub;
			ast_ty.UnionTy u;
			auto pc = unionOpen(unionTy, cc, sub, u);
			return sub.getQTypeRaw(u.cod, pc, true); // (the member can mention the bound type variable, whose run-time type information is the witness)
		}
		assert(!cast(ast_ty.Type) ty, format("can't get qtype for %s", ty));
		assert(mayUseRTTI);
		return ccg.funcApply(getRTTI(ty).qtypeF, [cc]);
	}

	CReg getQType(Expression ty, Value val) {
		assert(val);
		if(!val.hasQuantum) return ctx.qtUnit;
		return getQTypeRaw(ty, val.creg);
	}

	Value genVectorPromote(Expression itemTy, CReg len, CReg arg) {
		if(auto p = ctx.asUnroll(len)) {
			auto n = p.get();
			auto items = iota(n).map!(i => genPromote(itemTy, ccg.boxIndex(ctypeSilqTuple, n, arg, i))).array;
			return valPack(itemTy.repeat(n).array, items);
		}
		auto promoteF = getRTTI(itemTy).promoteF;

		auto flags = qpromoteFlags(itemTy);
		assert(!(flags & ConvertFlags.check), "check in promotion");

		CReg cr;
		if(typeHasClassical(itemTy)) {
			if(flags & ConvertFlags.classical) {
				auto bound = ccg.funcPack("silq_builtin.convert_vec_c", [promoteF, len, arg]);
				cr = ccg.funcApply("silq_builtin.iter_tuple", [bound, len]);
			} else {
				cr = arg;
			}
		}
		if(!(flags & ConvertFlags.quantum)) {
			return valNewC(cr);
		}

		string func;
		CReg qt;
		if(!typeHasQDep(itemTy)) {
			func = "silq_builtin.promote_vec_i";
			qt = getQTypeRaw(itemTy, null);
		} else {
			func = "silq_builtin.promote_vec_d";
			qt = getVectorQTypes(itemTy, len, cr);
		}
		auto r = valNewQ(cr, itemTy);
		qcg.writeQOp(format("qfree_call[%s]", func), [r.qreg], [promoteF, len, qt, arg, len], [], []);
		return r;
	}

	Value genPromote(Expression ty, CReg arg, bool mayUseRTTI = true) {
		if(qpromoteFlags(ty) == ConvertFlags.noop) {
			return valNewC(arg);
		}
		if(ty == ast_ty.Bool(false)) {
			return valAllocQubit(arg);
		}
		if(auto prodTy = cast(ast_ty.ProductTy) ty) {
			if(hasConstCapture(prodTy.captureAnnotation) && hasMovedCapture(prodTy.captureAnnotation)) {
				return valNewC(ccg.qfuncPack2(arg, ctx.qtUnit, ctx.qtUnit));
			} else {
				return valNewC(ccg.qfuncPack(arg, ctx.qtUnit));
			}
		}
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			size_t n = tupTy.types.length;
			auto items = iota(n).map!(i => genPromote(tupTy.types[i], ccg.boxIndex(ctypeSilqTuple, n, arg, i))).array;
			return valPack(tupTy.types, items);
		}
		if(auto intTy = ast_ty.isFixedIntTy(ty)) {
			auto bits = getNumericBits(intTy);
			auto r = valNewQt(null, ccg.qtVector(ctx.qtQubit, bits));
			if(r.hasQuantum) {
				qcg.writeQOp(opAllocUint, [r.qreg], [bits, arg], [], []);
			}
			return r;
		}
		if(auto zmodTy = ast_ty_isZmodTy(ty)) {
			auto zmodBits = ccg.zmodNToBits(getZmodN(zmodTy));
			auto r = valNewQt(null, ccg.qtVector(ctx.qtQubit, zmodBits));
			if(r.hasQuantum) {
				qcg.writeQOp(opAllocUint, [r.qreg], [zmodBits, arg], [], []);
			}
			return r;
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			auto len = getVectorLength(vecTy);
			return genVectorPromote(vecTy.next, len, arg);
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			auto len = ccg.getArrayLength(arg);
			arg = ccg.getArrayItems(arg);
			auto r = genVectorPromote(arrTy.next, len, arg);
			return valVectorToArray(len, r);
		}
		if(auto varTy = cast(ast_ty.VariadicTy) ty) {
			CReg len, rttis;
			variadicRTTIs(varTy, len, rttis);
			auto cr = ccg.funcApply("silq_builtin.iter_tuple", [ccg.funcPack("silq_builtin.convert_variadic_c", [len, rttis, arg]), len]);
			auto qt = getVariadicQTypes(len, rttis, cr);
			auto r = valNewQ(cr, ty);
			qcg.writeQOp("qfree_call[silq_builtin.promote_variadic_d]", [r.qreg], [len, rttis, qt, arg, len], [], []);
			return r;
		}
		if(auto unionTy = cast(ast_ty.UnionTy) ty) {
			ScopeWriter sub;
			ast_ty.UnionTy u;
			unionOpen(unionTy, arg, sub, u);
			auto pc = typeHasClassical(u.cod.getClassical()) ? ccg.boxIndex(ctypeSilqUnion, 2, arg, 1) : null; // (the value is classical: the member of the classical version)
			auto r = sub.genPromote(u.cod, pc, true); // (see `getQTypeImpl`)
			return valNewQ(unionPack(ccg.boxIndex(ctypeSilqUnion, 2, arg, 0), r.creg), r.qreg);
		}
		assert(mayUseRTTI);
		auto promoteF = getRTTI(ty).promoteF;
		auto cr = ccg.funcApply(promoteF, [arg]);
		auto r = valNewQ(cr, ty);
		qcg.writeQOp(opCallQfree(null), [r.qreg], [promoteF, arg], [], []);
		return r;
	}

	CReg genVectorMeasure(Expression itemTy, CReg len, Value arg) {
		if(auto p = ctx.asUnroll(len)) {
			auto n = p.get();
			auto elements = valUnpack(itemTy.repeat(n).array, arg);
			auto items = iota(n).map!(i => genMeasure(itemTy, elements[i])).array;
			return ccg.boxPack(ctypeSilqTuple, items);
		}
		auto measureF = getRTTI(itemTy).measureF;
		CReg r = new CReg();
		if(!typeHasQDep(itemTy)) {
			qcg.writeMOp("call[silq_builtin.measure_vec_i]", [r], [], [measureF, len, getQTypeRaw(itemTy, null), arg.creg, len], [], [arg.qreg]);
		} else {
			CReg qtypes = getVectorQTypes(itemTy, len, arg.creg);
			qcg.writeMOp("call[silq_builtin.measure_vec_d]", [r], [], [measureF, len, qtypes, arg.creg, len], [], [arg.qreg]);
		}
		return r;
	}

	// classical value of a quantum type without quantum component (all inhabitants coincide)
	CReg genMeasureUnit(Expression ty) {
		if(ast_ty.isFixedIntTy(ty))
			return ctx.intZero; // int[0]/uint[0]
		if(auto tupTy = cast(ast_ty.TupleTy) ty)
			return ccg.boxPack(ctypeSilqTuple, tupTy.types.map!(t => genMeasureUnit(t)).array);
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			auto len = getVectorLength(vecTy);
			return ccg.boxRepeat(ctypeSilqTuple, len, genMeasureUnit(vecTy.next));
		}
		return null; // unit
	}

	CReg genMeasureExpand(Expression ty, CReg r) {
		if(!typeHasClassical(ty)) return genMeasureUnit(ty);
		if(auto unionTy = cast(ast_ty.UnionTy) ty) {
			ScopeWriter sub;
			ast_ty.UnionTy u;
			auto pc = unionOpen(unionTy, r, sub, u);
			return unionPack(ccg.boxIndex(ctypeSilqUnion, 2, r, 0), sub.genMeasureExpand(u.cod, pc));
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			auto len = ccg.getArrayLength(r);
			auto items = ccg.getArrayItems(r);
			if(!typeHasClassical(arrTy.next))
				return ccg.boxPack(ctypeSilqArray, [len, ccg.boxRepeat(ctypeSilqTuple, len, genMeasureUnit(arrTy.next))]);
			if(auto p = ctx.asUnroll(len)) {
				auto n = p.get();
				auto elems = iota(n).map!(i => genMeasureExpand(arrTy.next, ccg.boxIndex(ctypeSilqTuple, n, items, i))).array;
				return ccg.boxPack(ctypeSilqArray, [len, ccg.boxPack(ctypeSilqTuple, elems)]);
			}
			// dynamic length: map the element repair over the items vector
			auto sub = genMeasureExpandFunc(arrTy.next);
			auto bound = ccg.funcPack("silq_builtin.convert_vec_c", [sub, len, items]);
			return ccg.boxPack(ctypeSilqArray, [len, ccg.funcApply("silq_builtin.iter_tuple", [bound, len])]);
		}
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			auto n = tupTy.types.length;
			auto items = iota(n).map!(i => genMeasureExpand(tupTy.types[i], ccg.boxIndex(ctypeSilqTuple, n, r, i))).array;
			return ccg.boxPack(ctypeSilqTuple, items);
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			auto len = getVectorLength(vecTy);
			if(!typeHasClassical(vecTy.next))
				return ccg.boxRepeat(ctypeSilqTuple, len, genMeasureUnit(vecTy.next));
			if(auto p = ctx.asUnroll(len)) {
				auto n = p.get();
				auto items = iota(n).map!(i => genMeasureExpand(vecTy.next, ccg.boxIndex(ctypeSilqTuple, len, r, i))).array;
				return ccg.boxPack(ctypeSilqTuple, items);
			}
			// dynamic length: map the element repair over the vector
			auto sub = genMeasureExpandFunc(vecTy.next);
			auto bound = ccg.funcPack("silq_builtin.convert_vec_c", [sub, len, r]);
			return ccg.funcApply("silq_builtin.iter_tuple", [bound, len]);
		}
		return r;
	}
	CReg genMeasureExpandFunc(Expression ty) {
		auto subsc = subfuncScope(true);
		auto arg = new CReg();
		auto r = subsc.genMeasureExpand(ty, arg);
		return subfuncPack("silq_measure_expand", subsc, [r], [arg]);
	}

	CReg genMeasure(Expression ty, Value arg, bool mayUseRTTI = true) {
		if(!typeHasQuantum(ty)) {
			qcg.deallocUnit(arg.qreg);
			if(!arg.creg || arg.creg is ctx.nullReg) return genMeasureUnit(ty);
			return genMeasureExpand(ty, arg.creg);
		}
		if(ty == ast_ty.Bool(false)) {
			auto r = new CReg();
			qcg.writeMOp(opMeasureQubit, [r], [], [], [], [arg.qreg]);
			return r;
		}
		if(auto unionTy = cast(ast_ty.UnionTy) ty) {
			ScopeWriter sub;
			ast_ty.UnionTy u;
			auto pc = unionOpen(unionTy, arg.creg, sub, u);
			auto r = sub.genMeasure(u.cod, valNewQ(pc, arg.qreg), true); // (see `getQTypeImpl`)
			return unionPack(ccg.boxIndex(ctypeSilqUnion, 2, arg.creg, 0), r);
		}
		if(auto prodTy = cast(ast_ty.ProductTy) ty) {
			auto hasConst = hasConstCapture(prodTy.captureAnnotation);
			auto hasMoved = hasMovedCapture(prodTy.captureAnnotation);
			assert(hasConst || hasMoved);
			if(hasConst ^ hasMoved) {
				auto cfunc = ccg.qfuncInner(arg.creg);
				if(!arg.hasQuantum) return cfunc;
				auto qtype = ccg.qfuncQType(arg.creg);
				if(qtype is ctx.qtUnit) { // (e.g., a component of a tuple whose value has no quantum part, see `valUnpack`)
					qcg.deallocUnit(arg.qreg);
					return cfunc;
				}
				auto bv = new CReg();
				qcg.writeMOp(opMeasureBitvec, [bv], [], [qtype], [], [arg.qreg]);
				string op = hasMoved ? "silq_builtin.qfunc_moved_bitvec" : "silq_builtin.qfunc_const_bitvec";
				return ccg.funcPack(op, [cfunc, qtype, bv]);
			} else {
				auto cfunc = ccg.qfuncInner2(arg.creg);
				if(!arg.hasQuantum) return cfunc;
				auto qtypes = ccg.qfuncQType2(arg.creg);
				auto qtypeConst = qtypes[0], qtypeMoved = qtypes[1];
				if(qtypeConst is ctx.qtUnit && qtypeMoved is ctx.qtUnit) {
					qcg.deallocUnit(arg.qreg);
					return cfunc;
				}
				auto qcCap = new QReg(), qiCap = new QReg();
				qcg.writeQOp(opUnpack(2), [qcCap, qiCap], [qtypeConst, qtypeMoved], [], [arg.qreg]);
				auto bvConst = new CReg();
				qcg.writeMOp(opMeasureBitvec, [bvConst], [], [qtypeConst], [], [qcCap]);
				auto bvMoved = new CReg();
				qcg.writeMOp(opMeasureBitvec, [bvMoved], [], [qtypeMoved], [], [qiCap]);
				enum op = "silq_builtin.qfunc_once_bitvec";
				return ccg.funcPack(op, [cfunc, qtypeConst, bvConst, qtypeMoved, bvMoved]);
			}
		}
		if(auto tupTy = cast(ast_ty.TupleTy) ty) {
			size_t n = tupTy.types.length;
			auto elements = valUnpack(tupTy.types, arg);
			auto items = iota(n).map!(i => genMeasure(tupTy.types[i], elements[i])).array;
			return ccg.boxPack(ctypeSilqTuple, items);
		}
		if(auto intTy = ast_ty.isFixedIntTy(ty)) {
			auto bits = getNumericBits(intTy);
			auto r = new CReg();
			qcg.writeMOp(opMeasureUint, [r], [], [bits], [], [arg.qreg]);
			if(intTy.isSigned) r = ccg.intMakeSigned(bits, r);
			return r;
		}
		if(auto zmodTy = ast_ty_isZmodTy(ty)) {
			auto zmodBits = ccg.zmodNToBits(getZmodN(zmodTy));
			auto r = new CReg();
			qcg.writeMOp(opMeasureUint, [r], [], [zmodBits], [], [arg.qreg]);
			return r;
		}
		if(auto vecTy = cast(ast_ty.VectorTy) ty) {
			auto len = getVectorLength(vecTy);
			return genVectorMeasure(vecTy.next, len, arg);
		}
		if(auto arrTy = cast(ast_ty.ArrayTy) ty) {
			CReg len;
			arg = valArrayToVector(arrTy.next, len, arg);
			auto r = genVectorMeasure(arrTy.next, len, arg);
			return ccg.boxPack(ctypeSilqArray, [len, r]);
		}
		if(auto varTy = cast(ast_ty.VariadicTy) ty) {
			CReg len, rttis;
			variadicRTTIs(varTy, len, rttis);
			auto r = new CReg();
			auto qtypes = getVariadicQTypes(len, rttis, arg.creg);
			qcg.writeMOp("call[silq_builtin.measure_variadic_d]", [r], [], [len, rttis, qtypes, variadicClassical(len, arg.creg), len], [], [arg.qreg]);
			return r;
		}
		assert(mayUseRTTI);
		auto r = new CReg();
		qcg.writeMOp(opCallMeasureIndirect, [r], [], [getRTTI(ty).measureF, arg.creg], [], [arg.qreg]);
		return r;
	}

	CallInfo prepCall(Expression targetExpr, Expression argExpr, Expression retType, ast_decl.Declaration newFunctionVar, bool isReversed, bool argumentsFirst = false) { // (`argumentsFirst`: see `ast.semantic_.readsOpenedWitnesses`)
		auto callTy = cast(ast_ty.ProductTy) targetExpr.type;
		assert(!!callTy, format("call to non-ProductTy %s", targetExpr));
		assert(!newFunctionVar || !isReversed);

		bool makeClassical = false;
		Expression convertTo = null;
		{
			Expression retExpr = callTy.tryApply(argExpr, callTy.isSquare);
			assert(!!retExpr);
			auto retClassical = retExpr.getClassical();
			if(retType != retExpr && retType != retClassical && !isReversed && ast_ty.isSubtype(retExpr, retType)) {
				convertTo = retType; // (e.g., a function substituted for a parameter of a more general type)
				retType = retExpr;
			}
			if(retType != retExpr) {
				assert(!isReversed, "TODO make-classical reversed call");
				assert(retType == retClassical, format("function result type mismatch: got %s, want %s or %s", retType, retExpr, retClassical));
				assert(!ast_ty.hasQuantumComponent(argExpr.type), format("make-classical call with quantum argument, type: %s", argExpr.type));
				assert(callTy.annotation >= ast_ty.Annotation.qfree, "make-classical call not qfree");
				makeClassical = true;
				retType = retExpr;
			}
		}

		Value target = argumentsFirst ? null : genExpr(targetExpr);
		auto targetF = target ? target.func.info : null;
		bool isTuple = false;
		Expression[] params;
		Expression[] args;
		if(callTy.isTuple || (targetF && targetF.fd.isTuple)) {
			if(auto argTuple = cast(ast_exp.TupleExp) argExpr) {
				if(auto tdom = callTy.dom.isTupleTy()) {
					isTuple = true;
					args = argTuple.e;
					params = iota(tdom.length).map!(i => tdom.opIndex(i)).array;
				}
			}
		}
		if(!isTuple) {
			if(targetF && targetF.fd.isTuple) {
				// Function was defined as isTuple, but we can't call it that way.
				// Do indirect call.
				targetF = null;
			}
			if(callTy.isTuple) {
				callTy = callTy.setTuple(false);
				assert(callTy);
			}
			params = [callTy.dom];
			args = [argExpr];
		} else if(targetF && !targetF.fd.isTuple) {
			// Function was defined as !isTuple, but we might need `isTuple`
			// for the call. Do indirect call instead.
			targetF = null;
		}
		assert(!targetF || isTuple == targetF.fd.isTuple);

		size_t n = params.length;
		assert(args.length == n);
		auto isConst = callTy.isConstForReverse();
		auto ai = new ArgInfo[n];
		auto argGenerated=new bool[n];
		size_t[] convertedLast;
		void convertArg(size_t i) { // (to the type of the parameter)
			auto paramTy=params[i];
			ai[i].val = genSubtypeOf(ai[i].val, args[i], makeClassical ? paramTy.getClassical() : paramTy);
			// the parameter type may be needed to process the argument after
			// later arguments have been generated (e.g. by genPromote in the
			// makeClassical path); evaluate it now, while all variables it
			// mentions are still available
			if(paramTy && ast_ty.freeIdentifiers(paramTy).array.length) pinTypeDeep(paramTy);
		}
		void genArg(size_t i) {
			auto paramTy=params[i];
			bool paramConst = isConst[callTy.isTuple ? i : 0];
			assert(!targetF || paramConst == targetF.params[i].isConst || !ast_ty.hasQuantumComponent(paramTy), format("constness mismatch for call to %s, param #%s/%s of type %s", targetF.prettyName, i, params.length, paramTy));
			assert(paramConst == args[i].constLookup || !ast_ty.hasQuantumComponent(paramTy), format("constness mismatch for call to %s, param #%s/%s of type %s", targetExpr, i, params.length, paramTy));
			ai[i].ty = paramTy;
			ai[i].expr = args[i];
			ai[i].isConst = paramConst;
			argGenerated[i]=true;
			if(isReversed && !paramConst) {
				// Will be handled by `genLhs` later.
				assert(!makeClassical);
				ai[i].val = valNewQ(null, paramTy);
				return;
			}
			ai[i].val = genExpr(args[i]);
			if(argumentsFirst && iota(n).any!(j => !argGenerated[j] && ast_sem.readsOpenedWitnesses(paramTy, args[j]))) { // (the inferred arguments of the function read the witnesses of later arguments, e.g., of `u` in `f([1]~u,u)` for `f[n:!ℕ,m:!ℕ](x:!ℕ^(n+m),y:!ℕ^n)`)
				if(ast_ty.freeIdentifiers(args[i].type).array.length) pinTypeDeep(args[i].type);
				convertedLast ~= i;
			} else convertArg(i);
		}
		// const arguments may refer to variables consumed by moved arguments;
		// generate those first, while the variables are still available
		// TODO: can we simplify this?
		SetX!(ast_decl.Declaration) moved;
		foreach(i, paramTy; params) {
			bool paramConst = isConst[callTy.isTuple ? i : 0];
			if(paramConst||isReversed) continue;
			foreach(id; ast_ty.evaluatedIdentifiers(args[i]))
				if(id.meaning&&!id.constLookup&&!id.implicitDup)
					moved.insert(id.meaning);
		}
		foreach(i, paramTy; params) {
			bool paramConst = isConst[callTy.isTuple ? i : 0];
			if(!paramConst) continue;
			bool aliases=false;
			foreach(id; ast_ty.evaluatedIdentifiers(args[i]))
				if(id.meaning&&(id.constLookup||id.implicitDup)&&id.meaning in moved)
					aliases=true;
			if(aliases) genArg(i);
		}
		foreach(i;0..n) if(!argGenerated[i]) genArg(i);
		foreach(i;convertedLast) convertArg(i);
		if(argumentsFirst) {
			target = genExpr(targetExpr);
			targetF = target.func.info;
			if(targetF && targetF.fd.isTuple != isTuple) targetF = null;
		}

		CallInfo ci;
		ci.target = target;
		ci.targetF = targetF;
		ci.isTuple = isTuple;
		ci.retType = retType;
		ci.convertTo = convertTo;
		ci.makeClassical = makeClassical;
		ci.hasQuantum = typeHasQuantum(callTy);
		ci.captureAnnotation = callTy.captureAnnotation;
		ci.effect = callTy.annotation;
		ci.args = ai;
		ci.newFunctionVar = newFunctionVar;
		if (targetF) {
			assert(ast_ty.captureAnnotationSubtype(targetF.captureAnnotation, ci.captureAnnotation));
			assert(targetF.constCaptures.all!(cap => !cap.hasQuantum) || hasConstCapture(ci.captureAnnotation));
			assert(targetF.movedCaptures.all!(cap => !cap.hasQuantum) || hasMovedCapture(ci.captureAnnotation));
		}
		return ci;
	}

	Value[] unpackIndirect(ref CReg cPacked, ref QReg qcPacked, ref QReg qiPacked, Expression[] types, bool[] isConst, bool isTuple) {
		size_t n = types.length;
		assert(isConst.length == n);
		auto args = types.map!(ty => valNewQ(ty)).array;

		if(!isTuple) {
			assert(n == 1);
			cPacked = args[0].creg;
			if(isConst[0]) {
				qcPacked = new QReg();
				qiPacked = null;
				qcg.writeQOp(opDup, [args[0].qreg], [], [qcPacked], []);
			} else {
				qcPacked = null;
				qiPacked = args[0].qreg;
			}
			return args;
		}

		cPacked = new CReg();
		auto nr = ctx.literalInt(n);
		foreach(i, arg; args) {
			if(!arg.creg) continue;
			ccg.writeCOp(format("box_index[%s]", ctypeSilqTuple), [arg.creg], [nr, cPacked, ctx.literalInt(i)]);
		}

		auto qcTypes = new CReg[n];
		auto qcArgs = new QReg[n];
		auto qiTypes = new CReg[n];
		auto qiArgs = new QReg[n];

		foreach(i, ty; types) {
			auto v = args[i];
			auto qtype = getQType(ty, v);
			if(isConst[i]) {
				qcTypes[i] = qtype;
				qcArgs[i] = v.qreg;
				qiTypes[i] = ctx.qtUnit;
				qiArgs[i] = null;
			} else {
				qcTypes[i] = ctx.qtUnit;
				qcArgs[i] = null;
				qiTypes[i] = qtype;
				qiArgs[i] = v.qreg;
			}
		}
		if(qcArgs.any!(r => !!r)) {
			qcPacked = new QReg();
			QReg tmp = qcg.dup(qcPacked);
			qcg.writeQOp(opUnpack(n), qcArgs, qcTypes, [], [tmp]);
		}
		if(qiArgs.any!(r => !!r)) {
			qiPacked = new QReg();
			qcg.writeQOp(opUnpack(n), qiArgs, qiTypes, [], [qiPacked]);
		}

		return args;
	}

	void delegate() packIndirect(CallInfo ci, ref CReg[] cCall, ref QReg[] qcCall, ref QReg[] qiCall, bool isReversed) {
		auto targetC = ci.target.creg;
		auto targetQ = ci.target.qreg;
		assert(targetC, "failed to evaluate call target");
		QReg qcCap = null, qiCap = null;
		if(ci.hasQuantum) {
			auto hasConst = hasConstCapture(ci.captureAnnotation);
			auto hasMoved = hasMovedCapture(ci.captureAnnotation);
			assert(hasConst || hasMoved);
			if(hasConst ^ hasMoved) {
				targetC = ccg.qfuncInner(targetC);
				if(hasMoved) {
					assert(!isReversed);
					qiCap = targetQ;
				} else {
					qcCap = targetQ;
				}
			} else {
				auto qfuncC = ccg.qfuncInner2(targetC);
				auto qtypes = ccg.qfuncQType2(targetC);
				auto qtypeConst = qtypes[0], qtypeMoved = qtypes[1];
				targetC = qfuncC;
				qcCap = new QReg();
				qiCap = new QReg();
				qcg.writeQOp(opUnpack(2), [qcCap, qiCap], [qtypeConst, qtypeMoved], [], [targetQ]);
			}
		} else {
			assert(!targetQ);
		}

		size_t n = ci.args.length;
		auto cArgs = new CReg[n];
		auto qcArgs = new QReg[n];
		auto qiArgs = new QReg[n];
		auto qcTypes = new CReg[n];
		auto qiTypes = new CReg[n];
		foreach(i, arg; ci.args) {
			auto v = arg.val;
			cArgs[i] = v.creg;
			auto qtype = getQType(arg.ty, v);
			if(arg.isConst) {
				qcTypes[i] = qtype;
				qcArgs[i] = v.qreg;
				qiTypes[i] = ctx.qtUnit;
				qiArgs[i] = null;
			} else {
				qcTypes[i] = ctx.qtUnit;
				qcArgs[i] = null;
				qiTypes[i] = qtype;
				qiArgs[i] = v.qreg;
			}
		}
		if(!ci.isTuple) {
			assert(n == 1);
			cCall = [targetC, cArgs[0]];
			qcCall = [qcCap, qcArgs[0]];
			qiCall = [qiCap, qiArgs[0]];
			return null;
		}

		cCall = [targetC, ccg.boxPack(ctypeSilqTuple, cArgs)];
		qcCall = [qcCap, qcg.pack(qcTypes, qcArgs)];

		if (!isReversed) {
			qiCall = [qiCap, qcg.pack(qiTypes, qiArgs)];
			return null;
		}
		if (qiArgs.all!(arg => !arg)) {
			qiCall = [qiCap, null];
			return null;
		}

		auto qiPacked = new QReg();
		qiCall = [qiCap, qiPacked];
		return () {
			qcg.writeQOp(opUnpack(n), qiArgs, qiTypes, [], [qiPacked]);
		};
	}

	Value genNoopConvert(Value v, Expression fromTy, Expression toTy) {
		if(v.hasQuantum && !typeHasQuantum(toTy)) {
			if(fromTy && ast_ty.isEmpty(fromTy)) {
				qcg.deallocError(v.qreg);
			} else {
				qcg.deallocUnit(v.qreg);
			}
			v = valNewC(v.creg);
		}
		if(!v.hasQuantum && typeHasQuantum(toTy) && fromTy && ast_ty.isEmpty(fromTy)) {
			v = valNewQ(v.creg, qcg.allocError()); // (placeholder for a diverging value)
		}
		if(v.hasClassical && !typeHasClassical(toTy)) {
			v = valNewQ(null, v.qreg);
		}
		if(!v.hasClassical && typeHasClassical(toTy) && ast_exp.hasConditionalType(toTy)) {
			v = valNewQ(classicalPlaceholder(toTy), v.qreg); // (as for the value of a type variable without classical data)
		}
		return v;
	}
	Expression atCurrentFacts(Expression ty) { // (`ty` where the facts of the current scope decide the conditions of the conditional types in it, see `ast.expression.conditionalType`)
		if(!ast_exp.conditionalTypes) return ty;
		auto w = this;
		while(w && !w.nscope) w = w.parent;
		return w ? ast_sem.rescope(ty, w.nscope) : ty;
	}
	private CReg classicalPlaceholder(Expression ty) { // (the classical part of a value of type `ty` whose conditional types stand for types without classical data here, e.g., of `(if x then 𝔹 else !𝔹)^2` in the branch of `if x`)
		if(!typeHasClassical(ty)) return null;
		if(auto tupTy = cast(ast_ty.TupleTy) ty) return ccg.boxPack(ctypeSilqTuple, iota(tupTy.length).map!(i => classicalPlaceholder(tupTy[i])).array);
		if(auto vecTy = cast(ast_ty.VectorTy) ty) return ccg.boxRepeat(ctypeSilqTuple, getVectorLength(vecTy), classicalPlaceholder(vecTy.next));
		return ctx.nullReg;
	}
	Expression structureOf(Expression ty) => ast_exp.unfoldTypeVariable(ast_exp.withKnownConditions(atCurrentFacts(ty))); // (that of the value of a type variable, or of the branch of a conditional type)
	Value opened(Value v, Expression from, Expression ty, bool borrowed = false) { // (`v`, a value of type `from`, as a value of `ty`, the type that it stands for in the current scope, see `structureOf`)
		if(!ast_exp.conditionalTypes || from is ty) return v;
		if(!borrowed) return genNoopConvert(v, from, ty);
		return valNewQ(typeHasClassical(ty) ? v.creg : null, typeHasQuantum(ty) ? v.qreg : null);
	}

	Value genSubtype(Value v, Expression fromTy, Expression toTy, Expression stated = null, ast_scope.Scope facts = null) { // (`stated`: see `ast.type.statedType`; `facts`: the scope whose facts the conversion may need, e.g., the branch of `if n=0` for `!𝔹^1` to `!𝔹^(n+1)` at a merge, as in the analysis, see `ast.semantic_.rescope`)
		assert(fromTy.isSemEvaluated());
		assert(toTy.isSemEvaluated());
		if(fromTy == toTy) return genNoopConvert(v, fromTy, toTy);
		auto conv = ast_conv.typeExplicitConversion!true(fromTy, toTy, ast_exp.TypeAnnotationType.annotation, stated);
		if(!conv && facts) conv = ast_conv.typeExplicitConversion!true(fromTy, ast_sem.rescope(toTy, facts), ast_exp.TypeAnnotationType.annotation, stated);
		if(!conv && ast_exp.conditionalTypes) conv = ast_conv.typeExplicitConversion!true(atCurrentFacts(fromTy), atCurrentFacts(toTy), ast_exp.TypeAnnotationType.annotation, stated);
		if(!conv) conv = ast_conv.typeExplicitConversion!true(withKnownValues(fromTy), toTy, ast_exp.TypeAnnotationType.annotation, stated);
		if(!conv) conv = ast_conv.typeExplicitConversion!true(fromTy, toTy, ast_exp.TypeAnnotationType.coercion, stated); // (the variables that the known values mention can be gone after their last uses: the witness from the length, e.g., `x div 2`)
		assert(conv, format("not a subtype: %s -> %s", fromTy, toTy));
		return genConvert(conv, v);
	}

	Expression withKnownValues(Expression ty) { // (`ty` with the known values of its variables that only mention variables that are available here, e.g., `!𝔹^(2·m)` for `!𝔹^x` after `x:=2·m`, whose conversion to `⋃[k:!ℕ]. !𝔹^(2·k)` has the witness `m`, see `ast.semantic_.returnExpSemantic`)
		return ast_exp.knownForm(ty, null, null, (ast_decl.Declaration d) {
			auto known = ast_decl.knownValueOf(d);
			if(!known) return false;
			foreach(id; ast_ty.freeIdentifiers(known)) {
				if(!id.meaning) return false;
				if(id.meaning.isToplevelDeclaration()) continue;
				auto p = vars.getPtr(id.meaning.getId);
				if(!p || !p.value) return false;
			}
			return true;
		}).eval();
	}

	Value genCoerce(Value v, Expression fromTy, Expression toTy) {
		assert(fromTy && fromTy.isSemEvaluated());
		assert(toTy && toTy.isSemEvaluated());
		if(fromTy == toTy) return genNoopConvert(v, fromTy, toTy);
		auto conv = ast_conv.typeExplicitConversion!true(fromTy, toTy, ast_exp.TypeAnnotationType.coercion);
		if(!conv && ast_exp.conditionalTypes) conv = ast_conv.typeExplicitConversion!true(atCurrentFacts(fromTy), atCurrentFacts(toTy), ast_exp.TypeAnnotationType.coercion);
		assert(conv, format("not a valid coercion: %s -> %s", fromTy, toTy));
		return genConvert(conv, v);
	}

	Value genConvert(ast_conv.Conversion conv, Value v) {
		// `v` was generated with a type that is equal to `conv.from`, but it
		// equal types may differ in `typeHasClassical` / `typeHasQuantum`, for
		// example when `Expression.eval()` on a vector length makes it zero.
		v = genNoopConvert(v, null, conv.from);

		if(ast_ty.isEmpty(conv.to) && !ast_ty.isEmpty(conv.from)) { // (there is no value of the empty type: the conversion aborts, e.g., from `⊥[]` to `⊥^2`)
			auto r = valAbort(conv.to);
			valDeallocError(v);
			return r;
		}

		auto flags = conversionFlags(conv);
		if(flags == ConvertFlags.noop) return genNoopConvert(v, conv.from, conv.to);

		auto v2 = genConvert2(conv, v);
		if(!typeHasQuantum(conv.to) && v2.hasQuantum) {
			assert(typeHasQuantum(conv.from), format("%s %s -> %s produced a quantum component", typeid(conv).name, conv.from, conv.to));
			qcg.deallocUnit(v2.qreg);
			v2 = valNewC(v2.creg);
		}
		if(!typeHasClassical(conv.to)) {
			if(v2.hasClassical) v2 = valNewQ(null, v2.qreg);
		} else if(!(flags & ConvertFlags.classical)) {
			if(v2.creg !is v.creg) v2 = valNewQ(v.creg, v2.qreg);
		}
		return v2;
	}

	Value genConvert2(ast_conv.Conversion conv, Value v) {
		return ast_conv.dispatchConversion!(
			(conv, v, self) => self.implConvert(conv, v)
		)(conv, v, this);
	}

	// no-ops
	Value implConvert(ast_conv.ExplosionConversion conv, Value v) => genNoopConvert(v, conv.from, conv.to);
	Value implConvert(ast_conv.NoOpConversion conv, Value v) => genNoopConvert(v, conv.from, conv.to);
	Value implConvert(ast_conv.TypeConversion conv, Value v) => genNoopConvert(v, conv.from, conv.to);
	Value implConvert(ast_conv.AnnotationPun conv, Value v) => genNoopConvert(v, conv.from, conv.to);
	Value implConvert(ast_conv_UintToNConversion conv, Value v) => genNoopConvert(v, conv.from, conv.to);
	Value implConvert(ast_conv_IntToZConversion conv, Value v) => genNoopConvert(v, conv.from, conv.to);

	Value implConvert(ast_conv.ConditionalConversion conv, Value v) {
		Value convert(ScopeWriter w, ast_conv.Conversion sub, Value v) => w.genNoopConvert(w.genConvert(sub, w.genNoopConvert(v, conv.from, sub.from)), sub.to, conv.to);
		if(!conv.cases[0] || !conv.cases[1]) return convert(this, conv.cases[0] ? conv.cases[0] : conv.cases[1], v); // (the condition is known)
		auto fw = this;
		while(fw && !fw.nscope) fw = fw.parent;
		auto known = fw ? ast_sem.conditionValue(conv.cond, fw.nscope) : -1;
		if(known >= 0) return convert(this, conv.cases[known], v);
		auto cond = genCond(conv.cond);
		ScopeWriter[2] w;
		genSplit(cond, w[0], null, w[1], null);
		Value[2] vs;
		valSplit(cond, vs[0], vs[1], v);
		foreach(k; 0 .. 2) vs[k] = convert(w[k], conv.cases[k], vs[k]);
		auto r = valMerge(cond, vs[0], vs[1]);
		foreach(x; w) x.checkEmpty(false);
		return r;
	}

	Value implConvert(ast_conv.UnionPackConversion conv, Value v) {
		auto dom = (cast(ast_ty.UnionTy) conv.to).dom, w = genExpr(conv.witness);
		if(conv.witness.type != dom) w = genSubtype(w, conv.witness.type, dom); // (the witness can have a subtype of the domain, e.g., `1:!𝔹` for `!ℕ^2` in `⋃[n:!ℕ]. !ℕ^(n+1)`)
		auto r = genConvert(conv.payload, v);
		return valNewQ(unionPack(w.creg, r.creg), r.qreg);
	}

	Value implConvert(ast_conv.UnionUnpackConversion conv, Value v) {
		ScopeWriter sub;
		ast_ty.UnionTy u;
		if(auto arrTy = cast(ast_ty.ArrayTy) conv.from) v = arrayToUnion(arrTy, v);
		auto pc = unionOpen(conv.relabeled, v.creg, sub, u);
		auto payload = ast_conv.typeExplicitConversion!true(u.cod, conv.to, conv.annotationType, null, conv.same ~ ast_ty.varTy(u.name, u.dom)); // (with the fresh name)
		assert(payload, format("bad conversion %s -> %s", u.cod, conv.to));
		return sub.genConvert(payload, valNewQ(pc, v.qreg));
	}

	Value implConvert(ast_conv.ImplosionCoercion conv, Value v) { // (there is no value of the empty type: the coercion aborts)
		auto r = valAbort(conv.to);
		valDeallocError(v);
		return r;
	}

	Value implConvert(ast_conv.TransitiveConversion conv, Value v) {
		return genConvert(conv.b, genConvert(conv.a, v));
	}

	Value implConvert(ast_conv.QuantumPromotion conv, Value v) {
		assert(!typeHasQuantum(conv.from));
		assert(!v.hasQuantum);
		return genPromote(conv.to, v.creg);
	}

	Value implConvert(ast_conv.NumericConversion conv, Value v) {
		assert(!typeHasQuantum(conv.from) && !typeHasQuantum(conv.to), format("quantum numeric conversion %s -> %s", conv.from, conv.to));
		auto wf = ast_ty.isNumericTy(conv.from);
		auto wt = ast_ty.isNumericTy(conv.to);
		switch(wf) {
			case ast_ty.NumericType.Bool:
				switch(wt) {
					case ast_ty_NumericType_Nt:
					case ast_ty_NumericType_Zt:
						return valNewC(ccg.intFromBool(v.creg));
					case ast_ty_NumericType_Qt:
						return valNewC(ccg.rationalFromBool(v.creg));
					case ast_ty_NumericType_R:
						return valNewC(ccg.floatFromBool(v.creg));
					case ast_ty_NumericType_C:
						return valNewC(ccg.complexFromBool(v.creg));
					default:
						assert(0, format("Unsupported numeric conversion: bool -> %s", conv.to));
				}
			case ast_ty_NumericType_Nt:
			case ast_ty_NumericType_Zt:
				switch(wt) {
					case ast_ty_NumericType_Zt:
						// N -> Z
						return v;
					case ast_ty_NumericType_Qt:
						return valNewC(ccg.rationalFromInt(v.creg));
					case ast_ty_NumericType_R:
						return valNewC(ccg.floatFromInt(v.creg));
					case ast_ty_NumericType_C:
						return valNewC(ccg.complexFromInt(v.creg));
					default:
						assert(0, format("Unsupported numeric conversion: int -> %s", conv.to));
				}
			case ast_ty_NumericType_Qt:
				switch(wt) {
					case ast_ty_NumericType_R:
						return valNewC(ccg.floatFromRational(v.creg));
					case ast_ty_NumericType_C:
						return valNewC(ccg.complexFromFloat(ccg.floatFromRational(v.creg)));
					default:
						assert(0, format("Unsupported numeric conversion: float -> %s", conv.to));
				}
			case ast_ty_NumericType_R:
				switch(wt) {
					case ast_ty_NumericType_C:
						return valNewC(ccg.complexFromFloat(v.creg));
					default:
						assert(0, format("Unsupported numeric conversion: float -> %s", conv.to));
				}
			default:
				assert(0, format("Unsupported numeric conversion: %s -> %s", conv.from, conv.to));
		}
	}

	Value implConvert(ast_conv.NumericCoercion conv, Value v) {
		assert(!typeHasQuantum(conv.from));
		assert(!typeHasQuantum(conv.to));
		auto wf = ast_ty.isNumericTy(conv.from);
		auto wt = ast_ty.isNumericTy(conv.to);
		switch(wf) {
			case ast_ty_NumericType_Nt:
			case ast_ty_NumericType_Zt:
				switch(wt) {
					case ast_ty.NumericType.Bool:
						return valNewC(ccg.intCmpNe0(v.creg));
					case ast_ty_NumericType_Nt:
						// Z -> N
						ccg.checkUnsigned(conv.needsCheck, v.creg);
						return v;
					default:
						assert(0, format("Unsupported numeric coercion int -> %s", conv.to));
				}
			case ast_ty_NumericType_Qt:
				switch(wt) {
					case ast_ty.NumericType.Bool:
						auto nd = ccg.boxUnpack(ctypeSilqRational, 2, v.creg);
						return valNewC(ccg.intCmpNe0(nd[0]));
					case ast_ty_NumericType_Nt:
					case ast_ty_NumericType_Zt:
						if(wt == ast_ty_NumericType_Nt) { // (negative values are not rounded to 0)
							ccg.checkUnsigned(conv.needsCheck, ccg.boxUnpack(ctypeSilqRational, 2, v.creg)[0]);
						}
						return valNewC(ccg.intFromRational(v.creg));
					default:
						assert(0, format("Unsupported numeric coercion rational -> %s", conv.to));
				}
			case ast_ty_NumericType_R:
				switch(wt) {
					case ast_ty.NumericType.Bool:
						return valNewC(ccg.floatCmpNe0(v.creg));
					case ast_ty_NumericType_Nt:
					case ast_ty_NumericType_Zt:
						if(wt == ast_ty_NumericType_Nt) {
							ccg.checkBool(conv.needsCheck, ccg.boolNot(ccg.floatCmpLt(v.creg, ctx.floatZero)));
						}
						auto shifted = ccg.emitPureOp("float_add", [v.creg, ctx.literalFloat(0.5)]);
						auto r = ccg.emitPureOp("float_floor_int", [shifted]);
						return valNewC(r);
					case ast_ty_NumericType_Qt:
						return valNewC(ccg.rationalFromFloat(v.creg));
					default:
						assert(0, format("Unsupported numeric coercion float -> %s", conv.to));
				}
			case ast_ty_NumericType_C:
				auto ri = ccg.boxUnpack(ctypeSilqComplex, 2, v.creg);
				ccg.checkBool(conv.needsCheck, ccg.floatCmpEq0(ri[1]));
				auto nconv = ast_conv.numericToNumeric!true(ast_ty_R, conv.to, ast_exp.TypeAnnotationType.coercion);
				assert(!!nconv);
				return genConvert(nconv, valNewC(ri[0]));
			default:
				assert(0, format("Unsupported numeric coercion %s -> %s", conv.from, conv.to));
		}
	}

	Value implConvert(ast_conv.TupleConversion conv, Value v) {
		Expression[] fromTypes = conv.elements.map!(c => c.from).array;
		Expression[] toTypes = conv.elements.map!(c => c.to).array;
		auto items = valUnpack(fromTypes, v);
		bool changed = false;
		foreach(i, c; conv.elements) {
			auto item = items[i];
			auto item2 = genConvert(c, item);
			items[i] = item2;
			if(item2.creg !is item.creg) {
				changed = true;
			}
		}
		auto r = valPack(toTypes, items);
		if(!changed && r.creg !is v.creg) {
			r = valNewQ(v.creg, r.qreg);
		}
		return r;
	}

	Value implConvert(ast_conv.UnmultiplexConversion conv, Value v) {
		auto i = genExpr(conv.index);
		assert(i.hasClassical && !i.hasQuantum);
		Value rec(size_t l, size_t r, Value v, ScopeWriter writer) {
			if(l + 1 < r) {
				size_t m = l + (r - l) / 2;
				auto cond = CondAny(writer.ccg.intCmpLt(i.creg, writer.ctx.literalInt(m)));
				ScopeWriter w0, w1;
				writer.genSplit(cond, w0, null, w1, null);
				Value v0, v1;
				writer.valSplit(cond, v0, v1, v);
				auto res1 = rec(l, m, v1, w1);
				auto res0 = rec(m, r, v0, w0);
				auto res = writer.valMerge(cond, res0, res1);
				w0.checkEmpty(false);
				w1.checkEmpty(false);
				return res;
			}
			return writer.genConvert(conv.conversions[l], v);
		}
		return rec(0, conv.conversions.length, v, this);
	}

	Value implConvert(ast_conv.VectorConversion conv, Value v) {
		auto fromTy = cast(ast_ty.VectorTy) conv.from;
		assert(fromTy);
		auto toTy = cast(ast_ty.VectorTy) conv.to;
		assert(toTy);
		auto len = ccg.checkEqInt(conv.checkLength, getVectorLength(fromTy), getVectorLength(toTy));
		return implConvertVector(conv.next, len, v);
	}

	Value implConvert(ast_conv.ArrayConversion conv, Value v) {
		auto fromTy = cast(ast_ty.ArrayTy) conv.from;
		CReg len;
		v = valArrayToVector(fromTy.next, len, v);
		auto r = implConvertVector(conv.next, len, v);
		return valVectorToArray(len, r);
	}

	CReg subfuncPack(string prefix, ScopeWriter subsc, CReg[] cRet, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs) {
		string f = ctx.allocName(prefix);
		CReg[] cap;
		ctx.output.write(subsc.ccg.code.finish(f, null, cap, cRet, qRet, cArgs, qcArgs, qiArgs, MapSX!(Id,Expression).init));
		return ccg.funcPack(f, cap);
	}

	CReg subfuncPack(string prefix, ScopeWriter subsc, CReg[] cRet, CReg[] cArgs) {
		return subfuncPack(prefix, subsc, cRet, [], cArgs, [], []);
	}

	CReg genQTypeFunc(Expression ty) {
		auto subsc = subfuncScope(true);
		auto cc = new CReg();
		auto r = subsc.getQTypeRaw(ty, cc, false);
		return subfuncPack("silq_qtype", subsc, [r], [cc]);
	}

	CReg genPromoteFunc(Expression ty) {
		auto subsc = subfuncScope(true);
		auto arg = new CReg();
		auto r = subsc.genPromote(ty, arg, false);
		return subfuncPack("silq_promote", subsc, [r.creg], [r.qreg], [arg], [], []);
	}

	CReg genMeasureFunc(Expression ty) {
		auto subsc = subfuncScope(true);
		auto arg = subsc.valNewQ(ty);
		auto r = subsc.genMeasure(ty, arg, false);
		return subfuncPack("silq_measure", subsc, [r], [], [arg.creg], [], [arg.qreg]);
	}

	CReg genSubconverter(ast_conv.Conversion inner) {
		auto subsc = subfuncScope(true);

		auto subv = subsc.valNewQ(inner.from);
		auto subr = subsc.genConvert(inner, subv);

		return subfuncPack("silq_converter", subsc, [subr.creg], [subr.qreg], [subv.creg], [], [subv.qreg]);
	}

	Value implConvertVector(ast_conv.Conversion inner, CReg len, Value v) {
		auto flags = conversionFlags(inner);
		if(flags == ConvertFlags.noop) return v; // length-only conversion

		if(auto p = ctx.asUnroll(len)) {
			auto n = p.get();
			auto items = valUnpack(inner.from.repeat(n).array, v);
			items = items.map!(vi => genConvert(inner, vi)).array;
			return valPack(inner.to.repeat(n).array, items);
		}

		auto sub = genSubconverter(inner);
		CReg cr = null;
		if(typeHasClassical(inner.to)) {
			if(!v.creg || !typeHasClassical(inner.from)) {
				auto item = ccg.funcApply(sub, [null]);
				cr = ccg.boxRepeat(ctypeSilqTuple, len, item);
			} else {
				if(flags & (ConvertFlags.classical | ConvertFlags.check)) {
					auto bound = ccg.funcPack("silq_builtin.convert_vec_c", [sub, len, v.creg]);
					cr = ccg.funcApply("silq_builtin.iter_tuple", [bound, len]);
				}
				if(!(flags & ConvertFlags.classical)) {
					cr = v.creg;
				}
			}
		}
		if(!typeHasQuantum(inner.to)) {
			if(v.hasQuantum) qcg.deallocUnit(v.qreg);
			return valNewC(cr);
		}
		if(!(flags & ConvertFlags.quantum)) {
			return valNewQ(cr, v.qreg);
		}

		QReg qr = new QReg();
		if(cr && typeHasQDep(inner.to)) {
			CReg fromQTypes = getVectorQTypes(inner.from, len, v.creg);
			CReg toQTypes = getVectorQTypes(inner.to, len, cr);
			qcg.writeQOp("qfree_call[silq_builtin.convert_vec_qd]", [qr], [sub, len, fromQTypes, toQTypes, v.creg, len], [], [v.qreg]);
		} else {
			assert(!v.creg || !typeHasQDep(inner.to));
			auto fromQType = getQTypeRaw(inner.from, null);
			auto toQType = getQTypeRaw(inner.to, null);
			qcg.writeQOp("qfree_call[silq_builtin.convert_vec_qi]", [qr], [sub, len, fromQType, toQType, v.creg, len], [], [v.qreg]);
		}
		return valNewQ(cr, qr);
	}

	Value implConvert(ast_conv.VectorToArrayConversion conv, Value v) {
		auto vecTy = cast(ast_ty.VectorTy) conv.from;
		assert(vecTy);
		auto arrTy = cast(ast_ty.ArrayTy) conv.to;
		assert(arrTy);
		auto itemTy = arrTy.next;
		assert(vecTy.next == itemTy);
		auto len = getVectorLength(vecTy);
		return valVectorToArray(len, v);
	}

	Value implConvert(ast_conv.ArrayToVectorConversion conv, Value v) {
		auto arrTy = cast(ast_ty.ArrayTy) conv.from;
		assert(arrTy);
		auto vecTy = cast(ast_ty.VectorTy) conv.to;
		assert(vecTy);
		auto itemTy = vecTy.next;
		assert(arrTy.next == itemTy);
		CReg len;
		auto r = valArrayToVector(itemTy, len, v);
		len = ccg.checkEqInt(conv.checkLength, len, getVectorLength(vecTy));
		return r;
	}

	Value implConvert(ast_conv.FunctionConversion conv, Value v) {
		auto fromTy = cast(ast_ty.ProductTy) conv.from;
		auto toTy = cast(ast_ty.ProductTy) conv.to;

		Id[] names = conv.names;
		assert(fromTy && toTy && fromTy.names == names && names == conv.names);
		bool isTuple = fromTy.isTuple;
		assert(toTy.isTuple == isTuple);

		bool[] isConst = toTy.isConst;
		assert(isConst.length == names.length);

		CReg targetC;
		CReg targetQType = null, targetQTypeConst = null, targetQTypeMoved = null;
		QReg targetQ;
		if(typeHasQuantum(conv.from)) {
			if(hasConstCapture(fromTy.captureAnnotation) && hasMovedCapture(fromTy.captureAnnotation)) {
				targetC = ccg.qfuncInner2(v.creg);
				assert(hasConstCapture(toTy.captureAnnotation) && hasConstCapture(toTy.captureAnnotation));
				auto targetQTypes = ccg.qfuncQType2(v.creg);
				targetQTypeConst = targetQTypes[0];
				targetQTypeMoved = targetQTypes[1];
				targetQ = v.qreg;
			} else if(hasConstCapture(toTy.captureAnnotation) && hasMovedCapture(toTy.captureAnnotation)) {
				targetC = ccg.qfuncInner(v.creg);
				if(hasConstCapture(fromTy.captureAnnotation)) {
					targetQTypeConst = ccg.qfuncQType(v.creg);
					targetQTypeMoved = ctx.qtUnit;
					targetQ = qcg.pack([targetQTypeConst, targetQTypeMoved], [v.qreg, null]);
				}else if(hasMovedCapture(fromTy.captureAnnotation)) {
					targetQTypeConst = ctx.qtUnit;
					targetQTypeMoved = ccg.qfuncQType(v.creg);
					targetQ = qcg.pack([targetQTypeConst, targetQTypeMoved], [null, v.qreg]);
				}else assert(0);
			} else {
				targetC = ccg.qfuncInner(v.creg);
				targetQType = ccg.qfuncQType(v.creg);
				targetQ = v.qreg;
			}
		}else{
			assert(v.creg && !v.qreg);
			targetC = v.creg;
			targetQ = null;
			if(hasConstCapture(toTy.captureAnnotation) && hasMovedCapture(toTy.captureAnnotation)) {
				targetQTypeConst = ctx.qtUnit;
				targetQTypeMoved = ctx.qtUnit;
			} else {
				targetQType = ctx.qtUnit;
			}
		}

		auto subsc = subfuncScope(false);

		auto typesIn = iota(isConst.length).map!(i => toTy.argTy(i)).array;
		auto typesOut = iota(isConst.length).map!(i => fromTy.argTy(i)).array;
		CReg cPackedIn;
		QReg qcPackedIn, qiPackedIn;

		auto args = subsc.unpackIndirect(cPackedIn, qcPackedIn, qiPackedIn, typesIn, isConst, isTuple);

		IdSet freeVars;
		foreach(var; conv.cod.from.freeVars) {
			freeVars[var.id] = unit;
		}
		foreach(var; conv.cod.to.freeVars) {
			freeVars[var.id] = unit;
		}
		foreach(i, arg; args) {
			auto name = names[i];
			if(name !in freeVars) continue;
			assert(!typeHasQuantum(typesIn[i]), format("quantum argument used in codomain type: %s", name));
			subsc.vars[name] = Variable(null, arg);
		}

		if (isTuple) { // (one by one, such that the `const` arguments do not depend on those that the call consumes)
			foreach(i, ref arg; args) arg = subsc.genSubtype(arg, typesIn[i], typesOut[i]);
		} else {
			assert(args.length == 1);
			assert(typesIn.length == 1 && typesOut.length == 1);
			assert(typesIn[0] == conv.dom.from && typesOut[0] == conv.dom.to);
			args[0] = subsc.genConvert(conv.dom, args[0]);
		}

		CReg[] cCall;
		QReg[] qcCall, qiCall;

		CallInfo ci;
		ci.target = valNewC(targetC);
		ci.isTuple = isTuple;
		ci.hasQuantum = false; // arguments forwarded below
		ci.args = iota(args.length).map!(i => ArgInfo(typesOut[i], null, args[i], fromTy.isConst[i])).array; // (as the function takes them, also a classical argument that it takes as a quantum one, see `ast.type.ProductTy.isConstCompatible`)
		subsc.packIndirect(ci, cCall, qcCall, qiCall, false);

		assert(qcCall.length == 2);
		assert(!qcCall[0]);
		auto qcCap = new QReg();
		qcCall[0] = qcCap;

		assert(qiCall.length == 2);
		assert(!qiCall[0]);
		auto qiCap = new QReg();
		qiCall[0] = qiCap;

		auto r = subsc.valNewQ(conv.cod.from);
		if(fromTy.annotation <= ast_ty.Annotation.none) {
			subsc.qcg.writeMOp(opCallMeasureIndirect, [r.creg], [r.qreg], cCall, qcCall, qiCall);
		} else { // (as for the calls of `dumpIndirect`, so that a reversal of the conversion of a `qfree` or `mfree` function can run the call backwards, e.g., `reverse(f)(g,x)` for `f` that calls `g`, a classical function that a coercion makes quantum)
			subsc.ccg.writeCOp(opCallClassical(null), [r.creg], cCall);
			subsc.qcg.writeQOp(fromTy.annotation >= ast_ty.Annotation.qfree ? opCallQfree(null) : opCallMfree(null), [r.qreg], cCall, qcCall, qiCall);
		}
		subsc.qcg.forget(qcCall[1]);
		r = subsc.genConvert(conv.cod, r);

		CReg newC = subfuncPack("silq_funcsubtype", subsc, [r.creg], [r.qreg], [cPackedIn], [qcCap, qcPackedIn], [qiCap, qiPackedIn]);

		if(!typeHasQuantum(conv.to)) {
			assert(!targetQ);
			return valNewC(newC);
		}
		assert(!!targetQType ^ (targetQTypeConst && targetQTypeMoved));
		return valNewQ(targetQType ? ccg.qfuncPack(newC, targetQType) : ccg.qfuncPack2(newC, targetQTypeConst, targetQTypeMoved), targetQ);
	}

	Value implConvert(ast_conv_ZtoFixedConversion conv, Value v) {
		assert(!typeHasQuantum(conv.to));
		auto toInt = ast_ty.isFixedIntTy(conv.to);
		assert(toInt);
		assert(toInt.isClassical);
		auto bits = getNumericBits(toInt);
		return valNewC(ccg.intWrap(toInt.isSigned, bits, v.creg));
	}

	Value implConvert(ast_conv.FixedToVectorConversion conv, Value v) {
		auto fromInt = ast_ty.isFixedIntTy(conv.from);
		assert(fromInt);
		auto len = getNumericBits(fromInt);
		auto vecTy = cast(ast_ty.VectorTy) conv.to;
		assert(vecTy);
		len = ccg.checkEqInt(conv.checkLength, len, getVectorLength(vecTy));
		if(typeHasQuantum(vecTy)) {
			assert(!fromInt.isClassical);
			assert(!v.creg);
			return valNewQ(null, v.qreg);
		}
		assert(fromInt.isClassical);
		assert(!v.hasQuantum);
		return valNewC(ccg.emitPureOp("classical_call[silq_builtin.int_to_bits]", [len, v.creg]));
	}

	Value implConvert(ast_conv.VectorToFixedConversion conv, Value v) {
		auto vecTy = cast(ast_ty.VectorTy) conv.from;
		assert(vecTy);
		auto toInt = ast_ty.isFixedIntTy(conv.to);
		assert(toInt);
		auto len = getNumericBits(toInt);
		len = ccg.checkEqInt(conv.checkLength, len, getVectorLength(vecTy));
		if(typeHasQuantum(vecTy)) {
			assert(!toInt.isClassical);
			assert(!v.creg);
			return valNewQ(null, v.qreg);
		}
		assert(toInt.isClassical);
		assert(!v.hasQuantum);
		auto cval = ccg.emitPureOp("classical_call[silq_builtin.bits_to_int]", [len, v.creg]);
		if(toInt.isSigned) cval = ccg.intMakeSigned(len, cval);
		return valNewC(cval);
	}

	Value implConvert(ast_conv.BoolToFixedConversion conv, Value v) {
		auto toInt = ast_ty.isFixedIntTy(conv.to);
		assert(toInt);
		auto bits = getNumericBits(toInt);
		if(!conv.allowZero)
			ccg.checkLtInt(conv.checkNonzero, ctx.intZero, bits);
		if(typeHasQuantum(conv.to)) {
			assert(!toInt.isClassical);
			assert(!v.hasClassical);
			if(conv.allowZero) {
				auto cond = CondQ(v.qreg);
				auto r0 = new QReg();
				qcg.withCond(CondAny(cond.invert())).writeQOp(opAllocUint, [r0], [bits, ctx.literalInt(0)], [], []);
				auto r1 = new QReg();
				qcg.withCond(CondAny(cond)).writeQOp(opAllocUint, [r1], [bits, ctx.literalInt(1)], [], []);
				auto r = qcg.qmerge(cond, r0, r1);
				qcg.forget(v.qreg);
				return valNewQ(null, r);
			}
			auto r = valNewQt(null, ccg.qtVector(ctx.qtQubit, bits));
			if(r.hasQuantum) {
				auto one = ctx.literalInt(1);
				auto lo = new QReg();
				qcg.writeQOp(opPack(1), [lo], [ctx.qtQubit], [], [v.qreg]);
				auto nm1 = ccg.intSub(bits, one);
				auto zeros = valNewQt(null, ccg.qtVector(ctx.qtQubit, nm1));
				if(zeros.hasQuantum)
					qcg.writeQOp(opAllocUint, [zeros.qreg], [nm1, ctx.literalInt(0)], [], []);
				r = valNewQ(null, qcg.concat(one, ccg.qtVector(ctx.qtQubit, one), lo, nm1, ccg.qtVector(ctx.qtQubit, nm1), zeros.qreg));
			}
			return r;
		}
		if(!toInt.isClassical) {
			valForget(v);
			auto r = valNewQt(null, ccg.qtVector(ctx.qtQubit, bits));
			assert(!r.hasQuantum);
			return r;
		}
		assert(!v.hasQuantum);
		return valNewC(ccg.intWrap(toInt.isSigned, bits, ccg.intFromBool(v.creg)));
	}

	Value implConvert(ast_conv_ZmodCoercion conv, Value v) {
		auto zmodTy1 = ast_ty_isZmodTy(conv.from);
		auto zmodTy2 = ast_ty_isZmodTy(conv.to);
		assert(zmodTy1 && zmodTy2);
		assert(zmodTy1.isStar >= zmodTy2.isStar);
		auto N1 = getZmodN(zmodTy1);
		auto N2 = getZmodN(zmodTy2);
		ccg.checkBool(conv.checkN, ccg.intCmpEq(N1, N2));
		return v;
	}

	Value implConvert(ast_conv_ZtoZmodConversion conv, Value v) {
		assert(!v.hasQuantum);
		auto zmodTy = ast_ty_isZmodTy(conv.to);
		assert(zmodTy.isClassical);
		auto N = getZmodN(zmodTy);
		return valNewC(ccg.zmodWrap(N, v.creg));
	}

	Value implConvert(ast_conv_ZmodToNConversion conv, Value v) {
		return v;
	}

	Value implConvert(ast_conv_UintToZmodCoercion conv, Value v) {
		auto uintTy = ast_ty.isFixedIntTy(conv.from);
		auto zmodTy = ast_ty_isZmodTy(conv.to);
		assert(uintTy && !uintTy.isSigned && zmodTy);
		auto uintBits = getNumericBits(uintTy);
		auto N = getZmodN(zmodTy);
		auto zmodBits = ccg.zmodNToBits(N);
		ccg.checkBool(conv.check, ccg.intCmpEq(uintBits, zmodBits));
		assert(!conv.check || uintTy.isClassical);
		if(uintTy.isClassical) {
			ccg.checkBool(conv.check, ccg.intCmpLt(v.creg, N));
		}
		return v;
	}

	Value implConvert(ast_conv_ZmodToUintCoercion conv, Value v) {
		auto zmodTy = ast_ty_isZmodTy(conv.from);
		auto uintTy = ast_ty.isFixedIntTy(conv.to);
		assert(zmodTy && uintTy && !uintTy.isSigned);
		auto zmodBits = ccg.zmodNToBits(getZmodN(zmodTy));
		auto uintBits = getNumericBits(uintTy);
		ccg.checkBool(conv.checkBits, ccg.intCmpEq(zmodBits, uintBits));
		return v;
	}

	Value implConvert(ast_conv_ZstarToZmodConversion conv, Value v) {
		return v;
	}

	Value implConvert(ast_conv_ZmodToZstarCoercion conv, Value v) {
		auto zmodTy1 = ast_ty_isZmodTy(conv.from);
		auto zmodTy2 = ast_ty_isZmodTy(conv.to);
		assert(zmodTy1 && zmodTy2);
		assert(!zmodTy1.isStar && zmodTy2.isStar);
		assert(zmodTy1.N == zmodTy2.N);
		assert(!conv.checkUnit || zmodTy1.isClassical);
		assert(zmodTy1.isClassical==zmodTy2.isClassical);
		if(conv.checkUnit){
			assert(v.hasClassical && !v.hasQuantum);
			auto N = getZmodN(zmodTy2);
			auto gcd = ccg.intGcd(N, v.creg);
			ccg.checkBool(true, ccg.intCmpEq(gcd, ctx.intOne));
		}
		return v;
	}

private:
	ast_scope.NestedScope nscope;
	bool scopeFree = false; // (e.g., a `let` expression within a type used in a different scope: variables are shared with the parents)
	BorrowScope bscope;
	ScopeWriter parent;
	QCGen qcg;
	IdMap!Variable vars;
	bool detPassthrough;
	bool inStmt = false; // (statements are analyzed outside of types, also within type-level code)
	bool borrowSliced = false; // (a slice of a variable reads the variable without a copy, for a component capture, see `makeCaptures`)
	CReg pendingAbort; // (a `let` within the current statement aborts, so the statement aborts as well)

	MapSX!(ExprInfo,CReg) cachedNat;
	MapSX!(ExprInfo,TypeCall) cachedCalls;
	bool sharesCalls = false; // (outside of types, for the code of a type, see `genTypeExpr`)
	MapSX!(ExprInfo,RTTI) cachedRTTI;

	IdMapSX!(Expression, Value)* condMemo;
	IdMapSX!(Expression, bool) condShared;
	bool recordCond = false, consultCond = false;
	IdMapSX!(Expression, Value)* keptReads; // (the reads of the quantum condition being generated that the code after its branches uncomputes, see `forgetCond`)
}

struct IrStatement {
	CondC[] condC;
	CondQ[] condQ;
	string op;
	CReg[] cRet;
	QReg[] qRet;
	CReg[] cArgs;
	QReg[] qcArgs;
	QReg[] qiArgs;
	ast_lex.Location loc;
	bool isPure; // (a classical value computed from its arguments only, see `CCGen.emitPureOp`)
	uint region; // (the innermost branch that returns or aborts on all of its paths that contains it, see `CodeWriter.markDiverging`)

	void putTo(Appender!string o) {
		o.put("\t");

		if(condC.length > 0 || condQ.length > 0) {
			o.put("if[");
			bool first = true;
			foreach(c; condC) {
				if(!first) o.put(", ");
				first = false;
				o.put(c.reg.toString());
				o.put("=");
				o.put(c.value ? "1" : "0");
			}
			foreach(c; condQ) {
				if(!first) o.put(", ");
				first = false;
				o.put(c.reg.toString());
				o.put("=");
				o.put(c.value ? "1" : "0");
			}
			o.put("] ");
		}

		bool first = true;
		foreach(r; cRet) {
			if(!first) o.put(", ");
			first = false;
			if(!r) {
				r = new CReg();
			}
			o.put(r.toString());
		}
		foreach(r; qRet) {
			if(!first) o.put(", ");
			first = false;
			o.put(r.toString());
		}
		if(!first) o.put(" := ");
		o.put(op);

		o.put("(");
		first = true;
		foreach(r; cArgs) {
			if(!first) o.put(", ");
			first = false;
			o.put(r.toString());
		}
		foreach(r; qcArgs) {
			if(!first) o.put(", ");
			first = false;
			o.put(r.toString());
		}
		o.put(")");

		if(qiArgs.length) {
			o.put(" <- ");
			first = true;
			foreach(r; qiArgs) {
				if(!first) o.put(", ");
				first = false;
				o.put(r.toString());
			}
		}

		o.put(" !loc ");
		escapeStr(&o, loc.source.name);
		o.put(", ");
		o.put(loc.line.text());
		o.put("\n");
	}
}

void interleaveBranches(CodeWriter cw, size_t i0, size_t i1, size_t i2, size_t i3, size_t i4 = size_t.max, int continued = 0) { // (of a conditional whose branches recompute values from versions of variables from before their splits, see `checkBranchOrder`: such a split comes after those uncomputations, and statements before it read the register that it splits; the code after the conditional up to `i4` belongs to the branch `continued`, as the other one returns, see `ItePartialReturn`, or to both branches if `continued` is 3, see `ast.scope_.BlockScope.keptContinued`)
	import std.algorithm: max;
	import std.string: indexOf;
	import std.container.rbtree: redBlackTree;
	import util.tuple: Q = Tuple, q = tuple;
	enum none = size_t.max;
	if(i4 == none) i4 = i3;
	auto code = cw.code[];
	if(cw.numIndexed < i4) {
		cw.index(cw.numIndexed, i4);
		cw.numIndexed = i4;
	}
	auto items = code[i0 .. i4].dup;
	auto n = items.length;
	static string base(string op) { auto i = op.indexOf('['); return i < 0 ? op : op[0 .. i]; }
	static bool qfree(string op) { return [opQSplit, opQMerge, opCSplit, opCMerge, "qfree_call", "qfree_call_rev"].canFind(base(op)); } // (the backend recomputes their results from their arguments)
	size_t branchOf(size_t k) { return k < i1 - i0 ? 0 : k < i2 - i0 ? 1 : k < i3 - i0 ? 2 : continued; }
	bool isSplit(size_t k) { return k != none && branchOf(k) == 0 && [opCSplit, opQSplit].canFind(base(items[k].op)); }
	size_t item(size_t k) { return k != none && k >= i0 && k < i4 ? k - i0 : none; }
	size_t prodAt(QReg r) { auto k = cw.producedAt.get(r, uint.max); return k == uint.max ? none : k; } // (in `code`)
	size_t consAt(QReg r) { auto k = cw.consumedAt.get(r, uint.max); return k == uint.max ? none : k; }
	MapX!(CReg, size_t) cprod;
	foreach(k, ref s; items) foreach(r; s.cRet) if(r) cprod[r] = i0 + k;
	auto edges = new size_t[][](n), reverseEdges = new size_t[][](n);
	Q!(size_t, size_t, QReg)[] carriedReads; // (statement, split, part: the reads in a region that diverges of a register that is split where it is consumed, by the condition of the paths that abort, see `ScopeWriter.carry`, in the code after the conditional or in the branch of the read, and by the conditions of the paths of the read: they come before the split, or read the part of their paths after the splits, which is deallocated there, see `carriedNeeds`)
	bool viaParts = false; // (the reads of `carriedReads` come after their splits, which they need not come before, as they can read the parts of their paths, see `carriedRewrite`)
	bool viaPart(size_t a, size_t b) { return viaParts && carriedReads.canFind!(cr => cr[0] == a && cr[1] == b); } // (the statement `a` need not come before `b`)
	void reaching(bool[] reach, size_t target) { // (adds `target` and the statements that come before it, see `edges`)
		if(reach[target]) return;
		reach[target] = true;
		size_t[] todo = [target];
		while(todo.length) {
			auto k = todo[$ - 1];
			todo = todo[0 .. $ - 1];
			todo.assumeSafeAppend();
			foreach(j; reverseEdges[k]) {
				if(reach[j] || viaPart(j, k)) continue;
				reach[j] = true;
				todo ~= j;
			}
		}
	}
	MapX!(size_t, bool[]) reachMemo; // (the statements that come before a statement, see `reaches`: `edge` keeps them up to date)
	void edge(size_t a, size_t b) {
		if(a == none || b == none || a == b) return;
		edges[a] ~= b;
		reverseEdges[b] ~= a;
		foreach(_, reach; reachMemo) if(reach[b] && !viaPart(a, b)) reaching(reach, a);
	}
	void edgesRemoved() {
		reachMemo = typeof(reachMemo).init;
		foreach(ref e; reverseEdges) e = null;
		foreach(k, e; edges) foreach(l; e) reverseEdges[l] ~= k;
	}
	bool reaches(size_t a, size_t target) { // (`a` is `target` or comes before it)
		if(target == none) return false;
		auto reach = reachMemo.get(target, null);
		if(!reach) {
			reach = new bool[](n);
			reaching(reach, target);
			reachMemo[target] = reach;
		}
		return reach[a];
	}
	bool[] reachingAny(size_t[] targets, bool[] reach = null) { // (`reach`: to use again)
		if(reach) reach[] = false;
		else reach = new bool[](n);
		foreach(k; targets) reaching(reach, k);
		return reach;
	}
	MapSX!(QReg, size_t[]) readers;
	MapX!(QReg, size_t) forgetItem;
	Q!(size_t, size_t, QReg)[] partReads; // (statement, split, part)
	size_t[] partSources; // (of `partReads`: the statements that produce the parts that do not come from the splits, see `routed`)
	MapX!(QReg, QReg) routed; // (the registers that only route the value of a register from before the conditional: its parts and the merges of its parts and of values of paths that do not reach them, e.g., the version of a variable that the code after the conditional continues, or the merged version of a variable that all branches keep, which the reads can read before the split instead)
	foreach(k, ref s; items) {
		auto op = base(s.op);
		QReg source = null;
		if((op == opCSplit || op == opQSplit) && s.qiArgs.length == 1 && s.qiArgs[0]) source = routed.get(s.qiArgs[0], s.qiArgs[0]);
		else if(op == opCMerge || op == opQMerge) {
			foreach(x; s.qiArgs) {
				if(!x) continue;
				auto p = item(prodAt(x));
				if(p != none && ["qfree_call[qbuiltin.error]", "qfree_call[qbuiltin.alloc_unit]"].canFind(items[p].op) && !items[p].qiArgs.length && !items[p].qcArgs.length) continue; // (of a path that does not reach the merge, or a unit, whose value is the one of `source` as well)
				auto y = routed.get(x, x);
				if(source && source !is y) {
					source = null;
					break;
				}
				source = y;
			}
		}
		if(source) foreach(r; s.qRet) if(r) routed[r] = source;
	}
	Q!(size_t, size_t, QReg)[] moreCarried; // (as `carriedReads`, where the conditions of the paths of the read determine a condition of the splits that is not one of them, see `determined`, e.g., the condition of the paths that abort of a conditional that the branch that the code after the conditional continues contains: for `viaParts`)
	Q!(size_t, size_t, QReg)[] liveCarried; // (as `carriedReads`, where the paths of the read continue: the reads can also read the part of their paths, e.g., `t:=dup(x)` in the code after `if d { if c { assert(false); } … } else { assert(false); }`, which splits `x` by the condition of the paths that abort before it changes `x`: for `liveParts`)
	bool abortedPart(QReg part, CReg cond, bool value) { // (see `ScopeWriter.splitCarried`)
		auto d = item(consAt(part));
		return d != none && items[d].op == "qfree_call_rev[qbuiltin.error]" && items[d].condC.canFind!(x => x.reg is cond && x.value == value);
	}
	bool determined(CReg r, CondC[] known, ref bool value, int depth = 0) { // (the value of the condition `r` on the paths where `known` holds, from the literals and the `cond` statements that compute it, as for the conditions of the paths that abort of `ScopeWriter.carry`)
		if(!r || depth > 100) return false;
		auto i = known.countUntil!(c => c.reg is r);
		if(i >= 0) {
			value = known[i].value;
			return true;
		}
		if(auto l = cw.ctx.literalValue.get(r, null)) {
			if(l != "true" && l != "false") return false;
			value = l == "true";
			return true;
		}
		auto p = cprod.get(r, none); // (in this conditional and the code after it)
		if(p == none) { auto k = cw.cProducedAt.get(r, uint.max); if(k != uint.max) p = k; } // (or before it, e.g., the condition `l&&true`, `cond(l, false, true)`, of the conditional itself)
		if(p == none || code[p].op != opCond || code[p].cArgs.length != 3) return false;
		foreach(c; code[p].condC) { // (it is defined on those paths)
			bool v;
			if(!determined(c.reg, known, v, depth + 1) || v != c.value) return false;
		}
		bool c;
		if(determined(code[p].cArgs[0], known, c, depth + 1)) return determined(code[p].cArgs[c ? 2 : 1], known, value, depth + 1);
		if(depth > 10) return false;
		auto sel = code[p].cArgs[0];
		bool a, b; // (the same value for both values of the selector, e.g., the flag of the paths that abort, which is set on the paths of a branch that aborts, whatever the condition of the enclosing conditional, see `infeasible`)
		if(!determined(code[p].cArgs[1], known ~ CondC(sel, false), a, depth + 1) || !determined(code[p].cArgs[2], known ~ CondC(sel, true), b, depth + 1) || a != b) return false;
		value = a;
		return true;
	}
	QReg livePart(size_t k, QReg r) {
		if(branchOf(k) == 0) return null;
		auto c = item(consAt(r));
		if(c == none || branchOf(c) != branchOf(k) || base(items[c].op) != opCSplit || items[c].qiArgs.length != 1 || items[c].qiArgs[0] !is r) return null;
		bool holds(CondC cc) {
			bool v;
			return determined(cc.reg, items[k].condC, v) && v == cc.value;
		}
		bool value;
		if(items[k].cRet.length || !items[c].condC.all!holds || !determined(items[c].cArgs[0], items[k].condC, value)) return null;
		return items[c].qRet[value ? 1 : 0];
	}
	QReg carriedPart(size_t k, QReg r, bool more = false) { // (`more`: see `moreCarried`)
		if(branchOf(k) == 0 || !items[k].region) return null;
		for(auto x = r;;) {
			auto c = item(consAt(x));
			if(c == none || branchOf(c) == 0 || c < i3 - i0 && branchOf(c) != branchOf(k) || base(items[c].op) != opCSplit || items[c].qiArgs.length != 1 || items[c].qiArgs[0] !is x) return null;
			auto cond = items[c].cArgs[0];
			if(items[c].condC.canFind!(y => y.reg is cond)) return null;
			auto known = items[k].condC.countUntil!(y => y.reg is cond);
			bool value;
			if(known >= 0) value = items[k].condC[known].value; // (a condition of the paths of the read, e.g., of a conditional in the code after the conditional or in the branch whose split `ScopeWriter.carry` deferred)
			else if(!more || !determined(cond, items[k].condC, value)) { // (the condition of the paths that abort, by which the code after the conditional splits, of the branch that contains the read, which aborts on all of its paths, see `CodeWriter.markDiverging`)
				if(c < i3 - i0 || !continued || branchOf(k) == continued) return null;
				foreach(v; 0 .. 2) if(abortedPart(items[c].qRet[v], cond, v == 1)) return items[c].qRet[v];
				return null;
			}
			auto part = items[c].qRet[value ? 1 : 0];
			if(abortedPart(part, cond, value)) return part;
			x = part;
		}
	}
	foreach(k, ref s; items) {
		foreach(r; s.qiArgs) if(r) edge(item(prodAt(r)), k);
		void read(QReg r) {
			if(!r) return;
			if(auto part = carriedPart(k, r)) carriedReads ~= q(k, item(consAt(r)), part);
			else if(auto part = carriedPart(k, r, true)) moreCarried ~= q(k, item(consAt(r)), part);
			else if(auto part = livePart(k, r)) liveCarried ~= q(k, item(consAt(r)), part);
			auto p = item(prodAt(r));
			if(isSplit(p)) {
				partReads ~= q(k, p, r);
				partSources ~= none;
			} else if(auto x = routed.get(r, null)) {
				auto c = item(consAt(x));
				if(isSplit(c) && items[c].qiArgs[0] is x) {
					partReads ~= q(k, c, r);
					partSources ~= p;
				} else edge(p, k);
			} else edge(p, k);
			if(auto l = readers.getPtr(r)) *l ~= k;
			else readers[r] = [k];
		}
		foreach(r; s.qcArgs) read(r);
		foreach(c; s.condQ) read(c.reg);
		foreach(r; s.cArgs) if(r) edge(item(cprod.get(r, none)), k);
		foreach(c; s.condC) if(c.reg) edge(item(cprod.get(c.reg, none)), k);
		if(s.op == opForget && branchOf(k) != 0) foreach(r; s.qiArgs) if(r) forgetItem[r] = k;
	}
	foreach(k, ref s; items) foreach(r; s.qiArgs) if(r) foreach(j; readers.get(r, null)) edge(j, k); // (reads come before the consumption)
	bool within(uint r, uint s) { // (the region `r` contains the region `s`, see `CodeWriter.markDiverging`)
		for(; s; s = cw.regionParent[s]) if(s == r) return true;
		return false;
	}
	bool samePaths(size_t c, size_t f) { // (`c` and `f` run on common paths: in the same branch, or one in the code after the conditional, which continues both branches, see `continued`)
		auto b = branchOf(c), g = branchOf(f);
		return b == g || continued == 3 && b != 0 && g != 0 && (b == 3 || g == 3);
	}
	bool infeasible(CondC[] cs) { // (no path satisfies the conditions `cs`, as the others determine the opposite value of one of them, see `determined`, e.g., `l` and the condition of the paths that do not abort of `if l { …; assert(false); }`)
		foreach(c; cs) {
			bool v;
			if(determined(c.reg, cs.filter!(d => d.reg !is c.reg).array, v) && v != c.value) return true;
		}
		return false;
	}
	bool samePath(size_t j, size_t k) { // (`k` can run after `j` on the same path: not in another branch of a conditional, and not after a branch that diverges that contains `j`, e.g., the code after `if l { … assert(false); }`, nor where the conditions of `j` and `k` together hold on no path, e.g., in a branch of a later `if l { … }`)
		if(items[j].region && !within(items[j].region, items[k].region)) return false;
		foreach(c; items[j].condC) foreach(d; items[k].condC) if(c.reg is d.reg && c.value != d.value) return false;
		return !infeasible(items[j].condC ~ items[k].condC);
	}
	bool inOrder(size_t k) { return !items[k].isPure && items[k].op != opForget && ![opCSplit, opQSplit, opCMerge, opQMerge, "qfree_call", "qfree_call_rev", "mfree_call", "mfree_call_rev"].canFind(base(items[k].op)); } // (not the computations of quantum values and the pure classical ones, which only depend on their arguments, nor the uncomputations, which the backend places after the last uses, nor the splits and merges of nested conditionals, which only route the values that their branches use)
	foreach(b; 1 .. 3) { // (each branch in program order, see `inOrder`; only the statements that can run on the same path)
		size_t[] last; // (the statements so far without a later one that runs on all of their paths)
		foreach(k; 0 .. n) {
			if(branchOf(k) != b && branchOf(k) != 3 || !inOrder(k)) continue;
			size_t[] next;
			foreach(j; last) {
				if(!samePath(j, k)) {
					next ~= j;
					continue;
				}
				edge(j, k);
				if(items[j].region != items[k].region || !items[k].condC.all!(c => items[j].condC.canFind!(d => d.reg is c.reg && d.value == c.value))) next ~= j;
			}
			last = next ~ k;
		}
	}
	auto unreachable = new size_t[](n); // (for the allocations and deallocations of error values, on paths that abort before them: the last statement before them that runs on all of their paths, e.g., the `abort`; they come after it where the other constraints allow it, so that a run ends with the abort)
	foreach(k, ref s; items) {
		unreachable[k] = none;
		if(s.op != "qfree_call[qbuiltin.error]" && s.op != "qfree_call_rev[qbuiltin.error]") continue;
		foreach_reverse(j; 0 .. k) {
			if(!inOrder(j) || !items[j].condC.all!(c => s.condC.canFind!(d => d.reg is c.reg && d.value == c.value))) continue;
			unreachable[k] = j;
			break;
		}
	}
	bool liveParts = false; // (also those of `liveCarried`)
	size_t numCarried; // (of `carriedReads`, those before the ones of `liveCarried`)
	enum outer = none - 1, outerMerged = none - 2; // (`outerMerged`: a part that merges with others before it reaches this conditional)
	size_t[size_t][2] splitOfPartMemo; // (by `merged`: the paths through the splits and merges of consecutive conditionals double with each of them)
	size_t splitOfPart(size_t k, int depth = 0, bool merged = false) { // (the split of this conditional of a part of what the split `k` of an enclosing conditional splits: the enclosing conditional orders its split after the uncomputations that come before this one, see `needs`; `outer` if this conditional does not split such a part, e.g., as its condition is constant)
		if(k == none || k >= i0 || depth > 300) return none;
		auto isMerge = [opCMerge, opQMerge].canFind(base(code[k].op));
		if(!isMerge && ![opCSplit, opQSplit].canFind(base(code[k].op))) return none;
		merged |= isMerge;
		if(auto p = k in splitOfPartMemo[merged]) return *p;
		auto result = none;
		foreach(r; code[k].qRet) {
			if(!r) continue;
			auto c = consAt(r);
			if(isSplit(item(c))) {
				if(!merged) {
					result = item(c);
					break;
				}
				result = outerMerged; // (this conditional splits the merged version, not the part, which the uncomputation reads)
				continue;
			}
			auto s = c == none || c >= i0 ? merged ? outerMerged : outer : splitOfPart(c, depth + 1, merged);
			if(s != none && s != outer && s != outerMerged) {
				result = s;
				break;
			}
			if(s == outer || s == outerMerged && result == none) result = s;
		}
		return splitOfPartMemo[merged][k] = result;
	}
	bool pending(size_t k) { // (in the splits, the branches or the merges of an enclosing conditional whose interleaving with the code after it follows, see `ItePartialReturn`, which orders this statement after the uncomputations that need what it consumes, e.g., the split of `x` by the condition of the paths that abort after `x:=H(x)` for `forget(t)` after `if n>4 { assert(false); } else { x:=H(x); if !c { t:=dup(x); } else { assert(false); } } if !c {} else { assert(false); }`)
		foreach(p; cw.pendingSplits) if(p[0] <= k) return true;
		return false;
	}
	MapX!(QReg, size_t[]) placeMemo;
	size_t[] places(QReg r, int depth) { // (the statements after which the backend uncomputes `r`: its definition, its uses, and the uncomputations of the forgotten values computed from it; each of them once, as the places of a value that several of those values are computed from would otherwise be repeated for each of them, and so multiply along a chain of conditionals, e.g., `if a=1 { return f(w); }` again and again before conditionals that update components of `w`)
		if(r in placeMemo) return placeMemo.get(r, null);
		size_t[] result;
		auto listed = new bool[](n);
		void add(size_t k) {
			if(listed[k]) return;
			listed[k] = true;
			result ~= k;
		}
		auto p = item(prodAt(r));
		if(p != none) add(p);
		placeMemo[r] = result;
		foreach(j; readers.get(r, null)) {
			add(j);
			if(depth < 300) foreach(w; items[j].qRet) if(w && w in forgetItem) foreach(k; places(w, depth + 1)) add(k);
		}
		placeMemo[r] = result;
		return result;
	}
	Q!(size_t[], size_t)[] needs; // (statements that come before a split or another consumption)
	Q!(size_t, size_t, size_t[])[] through; // (if the statement reads the register that the split splits, also these statements)
	Q!(size_t, size_t, size_t[])[] carriedNeeds; // (as `through`, for `carriedReads`)
	enum Need { no, yes, deferred } // (`deferred`: if the split of an enclosing conditional comes after the uncomputation, which only orders it so if it interleaves its branches, see `splitOfPart`)
	static struct NeedMemo { Need result; Q!(size_t[], size_t)[] ns; Q!(size_t, size_t, size_t[])[] ts, cs; }
	NeedMemo[] needMemos; // (the results of `need` for an uncomputation, with all the orders that they need: the paths through the splits and merges of consecutive conditionals double with each of them, e.g., for `if x { x=y; }` again and again after a conditional on a constant)
	auto firstResult = new size_t[](i4 + 1), firstRead = new size_t[](n + 1); // (the slots of the registers that the statements produce, and of those that the statements of `items` read)
	foreach(k, ref s; code[0 .. i4]) firstResult[k + 1] = firstResult[k] + s.qRet.length;
	firstRead[0] = firstResult[i4];
	foreach(k, ref s; items) firstRead[k + 1] = firstRead[k] + s.qcArgs.length + s.condQ.length;
	auto memoAt = new Q!(uint, uint)[](firstRead[n]); // (by slot: the number of the uncomputation, and the index in `needMemos`)
	uint numUncomputations = 0;
	bool[][2] reachBuffers = [new bool[](n), new bool[](n)];
	size_t resultSlot(QReg x) {
		auto pk = x ? prodAt(x) : none;
		auto j = pk != none ? code[pk].qRet.countUntil!(y => y is x) : -1;
		return j >= 0 ? firstResult[pk] + j : none;
	}
	size_t[][] ownEdges; // (`edges` without the orders of the uncomputations)
	Q!(size_t, QReg) failed; // (the uncomputation and the value for which `orderUncomputations` found no order)
	Q!(size_t, QReg, size_t[3], size_t[3])[] needRanges; // (the uncomputations, their values, and the ranges of their orders in `needs`, `through` and `carriedNeeds`)
	bool recomputeInBranch(size_t f, QReg r) { // (computes the value of `r` again in the branch, from the parts of the variables on the paths of its uncomputation `f`, uncomputes `r` with it, and undoes the computation, where no order of the branches uncomputes `r` before the splits, e.g., `t` in the second branch of `t:=dup(w); s:=!a; if c { if s { w:=X(w); } } else { if t { a:=X(a); } }`: the uncomputation of `s` comes before the split of `a`, and that of `t` after the change of `a`, so after the change of `w`; false if the computation is not available there)
		auto allEdges = edges;
		edges = ownEdges.dup;
		edgesRemoved();
		auto beforeUses = reachingAny(places(r, 0)); // (what comes before the uses of `r` in every order)
		edges = allEdges;
		edgesRemoved();
		auto at = i0 + f;
		auto uncomputation = code[at];
		IrStatement[] added;
		Q!(QReg, CondC[], CondQ[], QReg)[] memo;
		bool ok, inCodeOrder; // (`inCodeOrder`: from registers that exist at `f` in the order of the code; this order can already be the one of a nested conditional, whose uncomputations came before the splits of this one)
		void put(CondC[] cc, CondQ[] cq, string op, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs) {
			added ~= IrStatement(cc, cq, op, [], qRet, cArgs, qcArgs, qiArgs, uncomputation.loc, false, uncomputation.region);
		}
		bool exists(QReg x, CondC[] cc, CondQ[] cq) { // (under the conditions of its definition)
			auto p = prodAt(x);
			if(p == none) return true;
			auto s = &code[p];
			auto op = base(s.op);
			bool holds(CReg r, bool value) { return cc.canFind!(c => c.reg is r && c.value == value); }
			bool holdsQ(QReg r, bool value) { return cq.canFind!(c => c.reg is r && c.value == value); }
			return s.condC.all!(c => holds(c.reg, c.value)) && s.condQ.all!(c => holdsQ(c.reg, c.value)) && (op != opCSplit || holds(s.cArgs[0], s.qRet[1] is x)) && (op != opQSplit || holdsQ(s.qcArgs[0], s.qRet[1] is x));
		}
		QReg available(QReg x, CondC[] cc, CondQ[] cq) { // (a register that has the value of `x` on the paths `cc` and `cq` after the uses of `r`, if any)
			SetX!QReg seen;
			QReg follow(QReg x) {
				if(!x || x in seen) return null;
				seen.insert(x);
				auto k = consAt(x), c = item(k);
				if(k == at) return null;
				auto later = k == none || k >= i4;
				auto s = later ? null : &code[k];
				auto op = later ? null : base(s.op);
				bool known, value;
				if(isSplit(c) && branchOf(f) != 3) {
					known = true;
					value = branchOf(f) == 1;
				} else if(op == opCSplit || op == opCMerge) known = determined(s.cArgs[0], cc, value);
				else if(op == opQSplit || op == opQMerge) {
					auto i = cq.countUntil!(d => d.reg is s.qcArgs[0]);
					known = i >= 0;
					if(known) value = cq[i].value;
				}
				auto splits = op == opCSplit || op == opQSplit;
				if(splits && known) if(auto y = follow(s.qRet[value ? 1 : 0])) return y; // (the part of the paths: the split does not have to come after the uncomputation)
				if((later || c != none && !isSplit(c) && !beforeUses[c] && (k > at || !inCodeOrder)) && exists(x, cc, cq)) return x;
				if(later) return null;
				if(splits && !known) foreach(y; s.qRet) if(auto z = follow(y)) return z; // (e.g., if the paths of the other part return: the part continues after the conditional, see `routed`)
				if(op != opCMerge && op != opQMerge) return null;
				auto y = s.qRet[0];
				if(!known || s.qiArgs[value ? 1 : 0] !is x) { // (also where the other values that it merges are those of paths that do not reach it, see `routed`)
					auto source = y ? routed.get(y, null) : null;
					if(!source || source !is routed.get(x, x)) return null;
				}
				return follow(y);
			}
			return follow(x);
		}
		QReg compute(QReg x, CondC[] cc, CondQ[] cq, int depth) { // (a register with the value of `x`)
			if(!x || depth > 300 || added.length > 10_000) ok = false;
			if(!ok) return null;
			if(auto y = available(x, cc, cq)) return y;
			if(auto source = routed.get(x, null)) return compute(source, cc, cq, depth + 1); // (its value on these paths)
			foreach(ref m; memo) if(m[0] is x && m[1] == cc && m[2] == cq) return m[3];
			auto p = prodAt(x);
			if(p == none || !qfree(code[p].op) || code[p].cRet.length) {
				ok = false;
				return null;
			}
			auto s = code[p];
			auto op = base(s.op);
			QReg copied(QReg y, CondC[] cc, CondQ[] cq) { // (to be consumed)
				auto z = compute(y, cc, cq, depth + 1);
				if(!ok) return null;
				auto d = new QReg();
				put(cc, cq, "qfree_call[qbuiltin.dup]", [d], [], [z], []);
				return d;
			}
			if(op == opCSplit || op == opQSplit) return compute(s.qiArgs[0], cc, cq, depth + 1); // (on the paths of the part)
			auto qcArgs = s.qcArgs, qiArgs = s.qiArgs;
			if(op == opCMerge) {
				bool value;
				if(determined(s.cArgs[0], cc, value)) return compute(s.qiArgs[value ? 1 : 0], cc, cq, depth + 1);
				qiArgs = [copied(s.qiArgs[0], cc ~ CondC(s.cArgs[0], false), cq), copied(s.qiArgs[1], cc ~ CondC(s.cArgs[0], true), cq)];
			} else if(op == opQMerge) {
				auto c = compute(s.qcArgs[0], cc, cq, depth + 1);
				if(!ok) return null;
				auto i = cq.countUntil!(d => d.reg is c || d.reg is s.qcArgs[0]);
				if(i >= 0) return compute(s.qiArgs[cq[i].value ? 1 : 0], cc, cq, depth + 1);
				qcArgs = [c];
				qiArgs = [copied(s.qiArgs[0], cc, cq ~ CondQ(c, false)), copied(s.qiArgs[1], cc, cq ~ CondQ(c, true))];
			} else {
				qcArgs = s.qcArgs.map!(y => compute(y, cc, cq, depth + 1)).array;
				qiArgs = s.qiArgs.map!(y => copied(y, cc, cq)).array;
			}
			if(!ok) return null;
			auto qRet = s.qRet.map!(y => new QReg()).array;
			put(cc, cq, s.op, qRet, s.cArgs, qcArgs, qiArgs);
			QReg result = null;
			foreach(j, y; s.qRet) {
				if(y) memo ~= q(y, cc, cq, qRet[j]);
				if(y is x) result = qRet[j];
			}
			return result;
		}
		QReg value = null;
		foreach(o; [true, false]) {
			ok = true;
			inCodeOrder = o;
			added = null;
			memo = null;
			value = compute(r, uncomputation.condC, uncomputation.condQ, 0);
			if(ok && value) break;
		}
		if(!ok || !value) return false;
		put(uncomputation.condC, uncomputation.condQ, "qfree_call_rev[qbuiltin.dup]", [], [], [value], [r]);
		MapX!(QReg, QReg) undone; // (the values that the inverses of the statements that consumed them give back)
		foreach_reverse(s; added[0 .. $ - 1]) {
			auto results = s.qiArgs.map!(y => new QReg()).array, args = s.qRet.map!(y => undone.get(y, y)).array;
			auto op = base(s.op), inverse = op == opCMerge ? opCSplit : op == opQMerge ? opQSplit : op == "qfree_call" ? "qfree_call_rev" ~ s.op[op.length .. $] : "qfree_call" ~ s.op[op.length .. $];
			put(s.condC, s.condQ, inverse, results, s.cArgs, s.qcArgs, args);
			foreach(j, y; s.qiArgs) undone[y] = results[j];
		}
		auto rest = code[at + 1 .. $].dup;
		cw.code.shrinkTo(at);
		foreach(s; added) cw.code.put(s);
		foreach(s; rest) cw.code.put(s);
		auto d = added.length - 1;
		cw.numIndexed += d;
		cw.index(i0, cw.numIndexed);
		interleaveBranches(cw, i0, i1, at < i2 ? i2 + d : i2, at < i3 ? i3 + d : i3, i4 + d, continued);
		return true;
	}
	bool orderUncomputations() { // (false if no order of the branches recomputes the values, see `viaParts`)
		foreach(f; 0 .. n) {
			if(items[f].op != opForget || branchOf(f) == 0) continue;
			foreach(r; items[f].qiArgs) {
				if(!r) continue;
				auto uses = places(r, 0), P = uses;
				auto maxP = none;
				foreach(k; P) if(branchOf(k) == branchOf(f)) maxP = maxP == none ? k : max(maxP, k);
				if(maxP != none) P ~= f;
				MapX!(QReg, Unit) uncomputedAfter; // (the registers that the backend uncomputes after `r`, as `r` is a forgotten value computed from them, see `places`)
				for(auto todo = [r]; todo.length; ) {
					auto y = todo[$ - 1];
					todo = todo[0 .. $ - 1];
					if(y in uncomputedAfter) continue;
					uncomputedAfter[y] = unit;
					auto p = item(prodAt(y));
					if(p == none || y !in forgetItem) continue;
					foreach(x; items[p].qcArgs) if(x) todo ~= x;
					foreach(cq; items[p].condQ) if(cq.reg) todo ~= cq.reg;
				}
				bool nestedSplit(size_t c, size_t via) { // (a split of a nested conditional that runs on all paths of the uncomputation where the backend recomputes the value from what the split splits, as the statement of the recomputation that reads it, `via`, runs there, e.g., in a branch of a conditional on a constant, which does not split itself: an uncomputation after it in the same branch or in the code after the conditional can come before it, as before the splits of this conditional)
					auto cs = items[f].condC ~ (via != none ? items[via].condC : []);
					return c != none && branchOf(c) != 0 && [opCSplit, opQSplit].canFind(base(items[c].op)) && items[c].condC.all!(cc => cs.canFind!(d => d.reg is cc.reg && d.value == cc.value) || infeasible(cs ~ cc.invert())); // (also a condition that they imply, e.g., that of the branch for the flag of the paths that abort that the code after it has, see `infeasible`)
				}
				size_t steps = 0;
				static Need both(Need a, Need b) { return a == Need.no || b == Need.no ? Need.no : a == Need.deferred || b == Need.deferred ? Need.deferred : Need.yes; }
				numUncomputations++;
				needMemos.length = 0;
				needMemos.assumeSafeAppend();
				static bool sameOrder(T)(T a, T b) { // (all lists of statements are `P` or `uses`)
					static if(is(typeof(a[0]) == size_t[])) return a[1] == b[1] && a[0] is b[0];
					else return a[0] == b[0] && a[1] == b[1] && a[2] is b[2];
				}
				static void addNew(T)(ref T[] to, T[] from) { foreach(x; from) if(!to.canFind!(y => sameOrder(x, y))) to ~= x; } // (what the recomputations through the parts of a register add again)
				bool[] beforeP, beforeUses; // (the statements that come before one of `P` and `uses`)
				bool reachesP(size_t c) {
					if(!beforeP) beforeP = reachingAny(P, reachBuffers[0]);
					return beforeP[c];
				}
				bool reachesUses(size_t c) {
					if(!beforeUses) beforeUses = reachingAny(uses, reachBuffers[1]);
					return beforeUses[c];
				}
				Need need(QReg x, size_t via, size_t slot, int depth, ref Q!(size_t[], size_t)[] toNs, ref Q!(size_t, size_t, size_t[])[] toTs, ref Q!(size_t, size_t, size_t[])[] toCs) { // (as the backend recomputes `r`, from `x` if it is still available there or else from what its computation read; `via`: the statement that reads `x`; `slot`: that of the read, or else of `x`, see `memoAt`; adds the orders that this needs to `toNs`, `toTs` and `toCs`)
					if(!x) return Need.yes;
					if(slot != none && memoAt[slot][0] == numUncomputations) {
						auto m = needMemos[memoAt[slot][1]];
						addNew(toNs, m.ns);
						addNew(toTs, m.ts);
						addNew(toCs, m.cs);
						return m.result;
					}
					Q!(size_t[], size_t)[] ns; // (all the orders that the recomputation through `x` needs, also those that `toNs` already has, e.g., from another register that the same statement reads: a later statement that reads `x` reuses them, see `needMemos`)
					Q!(size_t, size_t, size_t[])[] ts, cs;
					auto result = () {
						if(depth > 300 || ++steps > 100_000) return Need.no;
						auto pk = prodAt(x), ck = consAt(x);
						auto p = item(pk), c = item(ck);
						if(liveParts && via != none && c != none && carriedReads.canFind!(cr => cr[0] == via && cr[1] == c)) {
							cs ~= q(via, c, P);
							return Need.yes;
						}
						bool unavailable, split = false, deferred = false; // (`split`: available if the split of the conditional comes after the uncomputation; `deferred`: if the split of an enclosing conditional does, which orders it so)
						if(ck != none && ck < i0) {
							unavailable = true;
							auto s = splitOfPart(ck);
							if(s == outer || (s == none || s == outerMerged) && pending(ck)) deferred = true;
							else if(s != none && s != outerMerged) {
								c = s;
								split = !reachesP(c);
							}
						}
						else if(c == none || c == f) unavailable = c == f;
						else if(isSplit(c) || maxP != none && c <= maxP && samePaths(c, f) && nestedSplit(c, via)) {
							unavailable = true;
							split = !reachesP(c);
						} else if(c < i1 - i0) unavailable = true; // (consumed before the branches by a statement of the splits, e.g., the packing of the values that a closure captures, which the split splits: recomputed from what it consumes)
						else if(via != none && carriedReads.canFind!(cr => cr[0] == via && cr[1] == c)) {
							cs ~= q(via, c, P);
							return Need.yes;
						} else if(items[c].op == opForget) unavailable = samePaths(c, f) && x !in uncomputedAfter; // (otherwise, the backend may uncompute `x` before `r`, after its own last use)
						else if(samePaths(c, f) && maxP != none || c >= i3 - i0 && branchOf(c) == 0) { // (in the branch, or by an eager merge, see `genEagerMerges`)
							if(branchOf(c) != 0 && c <= maxP || reachesUses(c)) unavailable = true;
							else ns ~= q(uses, c); // (consumed after the uncomputation)
						}
						if(!unavailable) {
							if(isSplit(p) && via != none) ts ~= q(via, p, P);
							else if(auto rx = routed.get(x, null)) if(via != none) { // (as for a part, if `via` reads the register instead, see `partReads`)
								auto rc = item(consAt(rx));
								if(isSplit(rc) && items[rc].qiArgs[0] is rx) ts ~= q(via, rc, P);
							}
							return Need.yes;
						}
						Q!(size_t[], size_t)[] subNs;
						Q!(size_t, size_t, size_t[])[] subTs, subCs;
						auto rec = pk != none && qfree(code[pk].op) ? Need.yes : Need.no;
						if(rec != Need.no) foreach(y; code[pk].qiArgs) if(rec != Need.no) rec = both(rec, need(y, none, resultSlot(y), depth + 1, subNs, subTs, subCs));
						if(rec != Need.no) foreach(j, y; code[pk].qcArgs) if(rec != Need.no) rec = both(rec, need(y, p, p != none ? firstRead[p] + j : resultSlot(y), depth + 1, subNs, subTs, subCs));
						if(rec != Need.no) foreach(j, cq; code[pk].condQ) if(rec != Need.no) rec = both(rec, need(cq.reg, p, p != none ? firstRead[p] + code[pk].qcArgs.length + j : resultSlot(cq.reg), depth + 1, subNs, subTs, subCs));
						if(rec == Need.yes) { // (recomputed, as the dependency in the frontend)
							addNew(ns, subNs);
							addNew(ts, subTs);
							addNew(cs, subCs);
							return Need.yes;
						}
						if(split) { // (kept until the uncomputation, rather than recomputed from what an enclosing conditional has to keep)
							ns ~= q(P, c);
							return Need.yes;
						}
						if(rec == Need.deferred) {
							addNew(ns, subNs);
							addNew(ts, subTs);
							addNew(cs, subCs);
						}
						return deferred || rec == Need.deferred ? Need.deferred : Need.no;
					}();
					if(slot != none) {
						memoAt[slot] = q(numUncomputations, cast(uint) needMemos.length);
						needMemos ~= NeedMemo(result, ns, ts, cs);
					}
					addNew(toNs, ns);
					addNew(toTs, ts);
					addNew(toCs, cs);
					return result;
				}
				auto numNeeds = needs.length;
				size_t[3] from = [numNeeds, through.length, carriedNeeds.length];
				if(need(r, none, resultSlot(r), 0, needs, through, carriedNeeds) == Need.no) {
					failed = q(f, r);
					return false;
				}
				size_t[3] to = [needs.length, through.length, carriedNeeds.length];
				if(from != to) needRanges ~= q(f, r, from, to);
				foreach(nd; needs[numNeeds .. $]) foreach(k; nd[0]) edge(k, nd[1]); // (the later uncomputations take this order into account)
			}
		}
		return true;
	}
	auto numEdges = edges.map!(e => e.length).array;
	ownEdges = edges.dup;
	if(!orderUncomputations()) { // (the reads in the regions that diverge read the parts of their paths after the splits, also those of `moreCarried`, e.g., as the condition of the nested conditional of a read comes after a consumption in the branch that aborts, which comes after the uncomputation of a value computed from what it consumes)
		bool retry() {
			foreach(k, ref e; edges) e = e[0 .. numEdges[k]];
			edgesRemoved();
			needs = null;
			through = null;
			carriedNeeds = null;
			needRanges = null;
			return orderUncomputations();
		}
		carriedReads ~= moreCarried;
		viaParts = true;
		auto ok = retry();
		if(!ok && liveCarried.length) {
			numCarried = carriedReads.length;
			carriedReads ~= liveCarried;
			liveParts = true;
			ok = retry();
		}
		viaParts = false;
		if(!ok && recomputeInBranch(failed.expand)) return;
		assert(ok, "no order of the branches of the conditional for an uncomputation");
	}
	auto carriedRewrite = new bool[](carriedReads.length);
	size_t[] carriedPlaces(size_t i) { return carriedNeeds.filter!(cn => cn[0] == carriedReads[i][0] && cn[1] == carriedReads[i][1]).map!(cn => cn[2]).join; }
	bool rewriteCarried(size_t i, size_t[] ps) { // (the read reads the part of its paths after the split, unless it comes before it anyway)
		auto cr = carriedReads[i];
		auto e = edges[cr[0]].countUntil(cr[1]); // (the read before the split)
		if(e < 0) return false;
		auto old = edges[cr[0]], last = item(prodAt(cr[2])); // (`last`: the split that defines the part)
		edges[cr[0]] = old[0 .. e] ~ old[e + 1 .. $];
		edgesRemoved();
		if(reaches(cr[0], last)) {
			edges[cr[0]] = old;
			edgesRemoved();
			return false;
		}
		carriedRewrite[i] = true;
		edge(last, cr[0]);
		auto pc = item(consAt(cr[2]));
		edge(cr[0], pc);
		foreach(k; ps) edge(k, pc);
		return true;
	}
	auto unordered = new bool[](carriedReads.length); // (neither rewritten nor ordered before the split with its uncomputations yet)
	auto rewrite = new bool[](partReads.length), decided = new bool[](partReads.length);
	auto wholes = new QReg[](partReads.length); // (the registers that the rewritten reads read)
	void decide(size_t i, bool rw) {
		decided[i] = true;
		rewrite[i] = rw;
		auto pr = partReads[i];
		if(!rw) return edge(partSources[i] != none ? partSources[i] : pr[1], pr[0]);
		foreach(t; through) if(t[0] == pr[0] && t[1] == pr[1]) foreach(k; t[2]) edge(k, pr[1]);
		auto w = items[pr[1]].qiArgs[0];
		for(;;) { // (a part of another split of the conditional, e.g., one that `ScopeWriter.carry` deferred)
			auto p = item(prodAt(w));
			if(!isSplit(p)) break;
			if(!reaches(pr[0], p)) {
				edge(p, pr[0]);
				break;
			}
			w = items[p].qiArgs[0];
		}
		wholes[i] = w;
	}
	auto edgesBefore = edges.map!(e => e.dup).array;
	size_t[] order;
	foreach(attempt; 0 .. 2) { // (if the first attempt leaves no order, the second one makes the reads of `carriedReads` read the parts of their paths wherever it can instead of ordering them before their splits, e.g., `t:=g(v1)` in `v0:=dup(a); v1:=dup(v0); if !l { if !m { y:=measure(a); if p { t:=g(v1); } assert(false); } } else { return (a,false); } if p { t:=g(v1); } if q { t:=g(v0); }`: there, the split of `v1` by the paths that abort comes before the read of the merged `v1` and the uncomputation of `v0`, which come before the split of `a`)
		if(attempt) {
			foreach(k, ref e; edges) e = edgesBefore[k].dup;
			edgesRemoved();
			carriedRewrite[] = false;
			unordered[] = false;
			rewrite[] = false;
			decided[] = false;
			wholes[] = null;
		}
		foreach(i, cr; carriedReads) { // (the split comes after the read and the uncomputations that recompute values from it, unless it comes before one of them anyway, after which the read reads the part of the branch)
			auto ps = carriedPlaces(i);
			if(attempt && rewriteCarried(i, ps)) continue;
			if(!reachingAny(ps)[cr[1]]) {
				foreach(k; ps) edge(k, cr[1]);
				continue;
			}
			unordered[i] = !rewriteCarried(i, ps);
		}
		for(bool changed = true; changed; ) { // (also if the split comes before the read anyway, see `viaParts`, and an unordered read once later reads read their parts, e.g., `t1:=g(v0)`, which reaches the split through the read of `if measure(H(0:𝔹)) { t2:=g(v0); }` after `y:=measure(a)` in a branch that aborts: it reads the part as well, or the split no longer has to come before its uncomputations)
			changed = false;
			foreach(i, cr; carriedReads) {
				if(carriedRewrite[i]) continue;
				auto ps = carriedPlaces(i);
				if(unordered[i] && !reachingAny(ps)[cr[1]]) {
					foreach(k; ps) edge(k, cr[1]);
					unordered[i] = false;
					changed = true;
				} else if((unordered[i] || reaches(cr[1], cr[0])) && rewriteCarried(i, ps)) {
					unordered[i] = false;
					changed = true;
				}
			}
		}
		if(unordered.any && !attempt) continue;
		if(unordered.any) foreach(nr; needRanges) if(carriedNeeds[nr[2][2] .. nr[3][2]].any!(t => iota(carriedReads.length).any!(i => unordered[i] && carriedReads[i][0] == t[0] && carriedReads[i][1] == t[1])) && recomputeInBranch(nr[0], nr[1])) return;
		assert(!unordered.any, "no order of the branches of the conditional for an uncomputation"); // (the read can neither come before the split nor read the part)
		for(bool changed = true; changed;) { // (statements that come before the split anyway read the register that it splits)
			changed = false;
			foreach(i, pr; partReads) {
				if(decided[i] || !reaches(pr[0], pr[1])) continue;
				decide(i, true);
				changed = true;
			}
		}
		foreach(i, pr; partReads) if(!decided[i]) decide(i, reaches(pr[0], pr[1]));
		foreach(afterAborts; [true, false]) { // (see `unreachable`)
			auto indegree = new size_t[](n);
			auto later = new size_t[][](afterAborts ? n : 0);
			foreach(k; 0 .. n) {
				foreach(l; edges[k]) indegree[l]++;
				if(afterAborts && unreachable[k] != none) {
					later[unreachable[k]] ~= k;
					indegree[k]++;
				}
			}
			auto ready = redBlackTree!size_t(iota(n).filter!(k => !indegree[k]).array);
			order = null;
			while(!ready.empty) { // (in the original order where the constraints allow it)
				auto k = ready.front;
				ready.removeFront();
				order ~= k;
				foreach(l; edges[k]) if(!--indegree[l]) ready.insert(l);
				if(afterAborts) foreach(l; later[k]) if(!--indegree[l]) ready.insert(l);
			}
			if(order.length == n) break;
		}
		if(order.length == n) break;
	}
	if(order.length != n) foreach(backward; [true, false]) foreach(nr; needRanges) { // (an uncomputation whose orders are on a cycle, preferably one that comes before a statement that is before it in the code)
		bool onCycle(size_t[] ks, size_t c) { return ks.any!(k => (!backward || k > c) && reaches(c, k)); }
		bool applies = needs[nr[2][0] .. nr[3][0]].any!(nd => onCycle(nd.expand));
		foreach(t; through[nr[2][1] .. nr[3][1]]) applies |= onCycle(t[2], t[1]) && iota(partReads.length).any!(i => rewrite[i] && partReads[i][0] == t[0] && partReads[i][1] == t[1]);
		foreach(t; carriedNeeds[nr[2][2] .. nr[3][2]]) applies |= onCycle(t[2], t[1]) && iota(carriedReads.length).any!(i => !carriedRewrite[i] && carriedReads[i][0] == t[0] && carriedReads[i][1] == t[1]);
		if(applies && recomputeInBranch(nr[0], nr[1])) return;
	}
	assert(order.length == n, "no order of the branches of the conditional");
	auto inserted = new IrStatement[][](n), appended = new IrStatement[][](n); // (before and after the statements)
	MapSX!(QReg, Q!(CondC[], CondQ[])) partConds; // (the conditions under which they produce registers)
	QReg restricted(size_t k, QReg r, CondC[] added) { // (the part of a register that the statement `k` consumes on the paths where the conditions `added` hold, which hold on all of its paths: the other parts do not exist)
		CondC[] cc;
		CondQ[] cq;
		if(auto pc = partConds.getPtr(r)) {
			cc = (*pc)[0];
			cq = (*pc)[1];
		} else {
			auto p = prodAt(r);
			if(p != none) {
				auto s = item(p) != none ? items[item(p)] : code[p];
				auto second = s.qRet.length == 2 && s.qRet[1] is r;
				cc = s.condC;
				cq = s.condQ;
				if(base(s.op) == opCSplit) cc = cc ~ CondC(s.cArgs[0], second);
				else if(base(s.op) == opQSplit) cq = cq ~ CondQ(s.qcArgs[0], second);
			}
		}
		foreach(c; added) {
			if(cc.canFind!(d => d.reg is c.reg)) continue;
			auto parts = [new QReg(), new QReg()];
			auto split = IrStatement(cc, cq, opCSplit, [], parts, [c.reg], [], [r], items[k].loc);
			auto drop = IrStatement(cc ~ CondC(c.reg, !c.value), cq, "qfree_call_rev[qbuiltin.error]", [], [], [], [], [parts[c.value ? 0 : 1]], items[k].loc);
			split.region = drop.region = items[k].region;
			inserted[k] ~= [split, drop];
			r = parts[c.value ? 1 : 0];
			cc = cc ~ c;
			partConds[r] = q(cc, cq);
		}
		return r;
	}
	foreach(i, cr; carriedReads) {
		if(!carriedRewrite[i]) continue;
		auto s = &items[cr[0]], whole = items[cr[1]].qiArgs[0];
		s.qcArgs = s.qcArgs.dup;
		foreach(ref r; s.qcArgs) if(r is whole) r = cr[2];
		s.condQ = s.condQ.dup;
		foreach(ref c; s.condQ) if(c.reg is whole) c.reg = cr[2];
		auto split = &items[item(prodAt(cr[2]))];
		if(liveParts && i >= numCarried) { // (the conditions of the read imply those of the part: it gets them, and on the other paths, which do not run, the results are error values)
			auto added = (split.condC ~ CondC(split.cArgs[0], split.qRet[1] is cr[2])).filter!(c => !s.condC.canFind!(d => d.reg is c.reg)).array;
			foreach(j, c; added) { // (the merge for the first one comes last)
				auto cc = s.condC ~ added[0 .. j];
				auto results = s.qRet.dup;
				foreach(ref r; results) if(r) {
					auto part = new QReg(), error = new QReg();
					auto undefined = IrStatement(cc ~ CondC(c.reg, !c.value), s.condQ, "qfree_call[qbuiltin.error]", [], [error], [], [], [], s.loc);
					auto merge = IrStatement(cc, s.condQ, opCMerge, [], [r], [c.reg], [], c.value ? [error, part] : [part, error], s.loc);
					undefined.region = merge.region = s.region;
					appended[cr[0]] = [undefined, merge] ~ appended[cr[0]];
					r = part;
				}
				s.qRet = results;
			}
			s.condC = s.condC ~ added;
			continue;
		}
		auto conds = split.condC ~ CondC(split.cArgs[0], split.qRet[1] is cr[2]); // (where the part exists, which holds on all paths of the region, see `carriedPart`: the read and the statements of the branch that use what it computes run under them, as the backend only lets a statement use a register under the conditions of its definition)
		MapX!(QReg, Unit) qs;
		MapX!(CReg, Unit) cs;
		foreach(k; order) {
			auto t = &items[k];
			if(k != cr[0] && (branchOf(k) != branchOf(cr[0]) || !t.qiArgs.any!(r => r && r in qs) && !t.qcArgs.any!(r => r && r in qs) && !t.condQ.any!(c => c.reg && c.reg in qs) && !t.cArgs.any!(r => r && r in cs) && !t.condC.any!(c => c.reg && c.reg in cs))) continue;
			auto added = conds.filter!(c => !t.condC.canFind!(d => d.reg is c.reg)).array;
			if(added.length) {
				t.condC = t.condC ~ added;
				if(t.qiArgs.any!(r => r && r !in qs)) t.qiArgs = t.qiArgs.map!(r => r && r !in qs ? restricted(k, r, added) : r).array;
			}
			foreach(r; t.qRet) if(r) qs[r] = unit;
			foreach(r; t.cRet) if(r) cs[r] = unit;
		}
	}
	foreach(i, pr; partReads) {
		if(!rewrite[i]) continue;
		auto s = &items[pr[0]], whole = wholes[i];
		s.qcArgs = s.qcArgs.dup;
		foreach(ref r; s.qcArgs) if(r is pr[2]) r = whole;
		s.condQ = s.condQ.dup;
		foreach(ref c; s.condQ) if(c.reg is pr[2]) c.reg = whole;
	}
	if(!inserted.any!(l => l.length) && !appended.any!(l => l.length)) {
		foreach(j, k; order) code[i0 + j] = items[k];
		cw.index(i0, i4);
		return;
	}
	auto rest = code[i4 .. $].dup;
	cw.code.shrinkTo(i0);
	foreach(k; order) foreach(s; inserted[k] ~ items[k] ~ appended[k]) cw.code.put(s);
	foreach(s; rest) cw.code.put(s);
	foreach(l; inserted) cw.numIndexed += l.length;
	foreach(l; appended) cw.numIndexed += l.length;
	cw.index(i0, cw.numIndexed);
}

struct IrVariable {
	ast_decl.Declaration var;
	Value val;
	ast_lex.Location loc;
	int capLevel;
	int param;

	void putTo(Appender!string o) {
		if(!val._creg && !val._qreg) return;
		o.put("\t!var ");
		escapeStr(&o, var.name.name);
		o.put(" := ");
		if(val._creg) o.put(val._creg.toString());
		if(val._creg && val._qreg) o.put(",");
		if(val._qreg) o.put(val._qreg.toString());

		if(capLevel > 0) {
			o.put(" !capture ");
			o.put(capLevel.text());
		}
		if(param >= 0) {
			o.put(" !param ");
			o.put(param.text());
		}

		o.put(" !loc ");
		escapeStr(&o, loc.source.name);
		o.put(", ");
		o.put(loc.line.text());
		o.put("\n");
	}
}

class CodeWriter {
	Writer ctx;
	Appender!(IrStatement[]) code;
	Appender!(IrVariable[]) vars;
	MapX!(QReg, uint) producedAt, consumedAt; // (the statements of `code` up to `numIndexed` that produce and consume the quantum registers, see `interleaveBranches`)
	MapX!(CReg, uint) cProducedAt; // (the statements of `code` up to `numIndexed` that produce the classical registers, e.g., the conditions of the paths, see `interleaveBranches`)
	size_t numIndexed;
	size_t[2][] pendingSplits; // (the splits of the conditionals whose interleaving with the code after them is pending, see `ItePartialReturn` and `interleaveBranches`)
	uint[] regionParent = [0]; // (of the branches of `markDiverging`: the innermost one that contains them)

	void markDiverging(size_t from, size_t to) { // (the statements of a branch that returns or aborts on all of its paths: the statements after it that it does not contain run on other paths, see `interleaveBranches`)
		auto r = cast(uint) regionParent.length;
		regionParent ~= 0;
		foreach(ref s; code[][from .. to]) {
			if(!s.region) {
				s.region = r;
				continue;
			}
			auto t = s.region;
			while(regionParent[t] && regionParent[t] != r) t = regionParent[t];
			if(t != r) regionParent[t] = r;
		}
	}

	void index(size_t from, size_t to) {
		foreach(k; from .. to) {
			foreach(r; code[][k].qRet) if(r) producedAt[r] = cast(uint) k;
			foreach(r; code[][k].qiArgs) if(r) consumedAt[r] = cast(uint) k;
			foreach(r; code[][k].cRet) if(r) cProducedAt[r] = cast(uint) k;
		}
	}

	this(Writer ctx, CodeWriter parent = null) {
		this.ctx = ctx;
		this.parent = parent;
	}

	CReg[] fixCNull(CReg[] regs, int mode) {
		if(regs.all!(r => !!r)) return regs;
		regs = regs.array;
		foreach(ref r; regs) {
			if(r) continue;
			if(mode >= 0) {
				r = ctx.nullReg;
				continue;
			}
			r = new CReg();
		}
		return regs;
	}

	void writeOp(CondC[] condC, CondQ[] condQ, string op, CReg[] cRet, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs, bool isPure = false) {
		cArgs = fixCNull(cArgs, 0);
		cRet = fixCNull(cRet, -1);
		if(condC.any!(c => ctx.condNeverHolds(c)) || condC.any!(c => condC.canFind!(d => d.reg is c.reg && d.value != c.value)) || condQ.any!(c => condQ.canFind!(d => d.reg is c.reg && d.value != c.value))) { // (also under both values of a register, see `CCGen.holds`)
			foreach(r; cRet) if(r !is ctx.nullReg) r.unreachable = true;
			return;
		}
		if(!qRet.length && !qcArgs.length && !qiArgs.length && cArgs.any!(r => r.unreachable)) { // (a classical operation on a register whose definition is unreachable is unreachable as well, e.g., the boxing of an array for the merge after `if d { if d { return s+1; } y=[d]; }`, whose definition of `y` is under both values of `d`)
			foreach(r; cRet) if(r !is ctx.nullReg) r.unreachable = true;
			return;
		}
		if(condC.length) foreach(r; cRet) cregConds[r] = condC;
		code.put(IrStatement(condC, condQ, op, cRet, qRet, cArgs, qcArgs, qiArgs, ctx.curLoc.loc, isPure));
	}

	bool definedUnder(CReg r, CondC cond) { // (HQIR only allows uses of a classical register under the conditions of its definition)
		if(auto p = cregConds.getPtr(r)) return (*p).canFind(cond);
		return false;
	}

	string finish(string defName, string prettyName, ref CReg[] captures, CReg[] cRet, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs, MapSX!(Id,Expression) attrs) {
		Appender!(IrStatement[]) literals;

		if(_qregU) {
			writeOp([], [], opDeallocUnit, [], [], [], [], [_qregU]);
		}

		{
			Appender!(CReg[]) cap;
			Appender!(CReg[]) lit;
			MapX!(CReg,Unit) seenCRegs;
			foreach(r; cArgs) {
				seenCRegs[r] = unit;
			}
			foreach(stmt; code) {
				foreach(r; stmt.cRet) {
					seenCRegs[r] = unit;
				}
			}
			foreach(stmt; code) {
				foreach(r; stmt.cArgs) {
					if(r in seenCRegs) continue;
					seenCRegs[r] = unit;
					if(r in ctx.literalValue) {
						lit.put(r);
					} else {
						cap.put(r);
					}
				}
				foreach(cond; stmt.condC) {
					auto r = cond.reg;
					assert(r);
					if(r in seenCRegs) continue;
					seenCRegs[r] = unit;
					if(r in ctx.literalValue) {
						lit.put(r);
					} else {
						cap.put(r);
					}
				}
			}
			foreach(r; cRet) {
				if(!r) r = ctx.nullReg;
				if(r in seenCRegs) continue;
				seenCRegs[r] = unit;
				if(r in ctx.literalValue) {
					lit.put(r);
				} else {
					cap.put(r);
				}
			}

			foreach(r; lit[]) {
				literals.put(IrStatement([], [], format("literal[%s]", ctx.literalValue[r]), [r], [], [], [], [], ctx.curLoc.loc));
			}

			if(cap[].length > 0) {
				captures = cap[];
				cArgs = cap[] ~ cArgs;
			}
		}

		Appender!string o;
		o.put("def ");
		o.put(defName);
		{
			auto sep = "(";
			foreach(r; cArgs) {
				if(!r) r = new CReg();
				o.put(sep);
				o.put(r.toString());
				sep = ", ";
			}
			foreach(r; qcArgs) {
				if(!r) r = new QReg();
				o.put(sep);
				o.put(r.toString());
				sep = ", ";
			}
			if(sep != "(") o.put(")");
		}
		{
			auto sep = " <- ";
			foreach(r; qiArgs) {
				if(!r) {
					r = new QReg();
					literals.put(IrStatement([], [], opDeallocUnit, [], [], [], [], [r], ctx.curLoc.loc));
				}
				o.put(sep);
				o.put(r.toString());
				sep = ", ";
			}
		}
		foreach(name, val; attrs) {
			o.put(" [");
			o.put(name.str);
			o.put("]");
		}
		o.put("\n");

		if(prettyName) {
			o.put("!func_name ");
			escapeStr(&o, prettyName);
			o.put("\n");
		}

		foreach(s; literals) {
			s.putTo(o);
		}

		qRet = qRet.array;
		foreach(i, r; qRet) {
			if(r) continue;
			qRet[i] = r = new QReg();
			// TODO use end, not start
			code.put(IrStatement([], [], opAllocUnit, [], [r], [], [], [], ctx.curLoc.loc));
		}

		foreach(s; code) {
			s.putTo(o);
		}

		foreach(v; vars) {
			v.putTo(o);
		}

		{
			o.put("\treturn");
			auto sep = " ";
			foreach(r; cRet) {
				o.put(sep);
				if(!r) r = ctx.nullReg;
				o.put(r.toString());
				sep = ", ";
			}
			foreach(r; qRet) {
				o.put(sep);
				assert(r);
				o.put(r.toString());
				sep = ", ";
			}
		}
		o.put("\n\n");

		return o[];
	}

	string finish(string defName, string prettyName, CReg[] cRet, QReg[] qRet, CReg[] cArgs, QReg[] qcArgs, QReg[] qiArgs, MapSX!(Id,Expression) attrs) {
		assert(!parent);
		CReg[] cap;
		auto r = finish(defName, prettyName, cap, cRet, qRet, cArgs, qcArgs, qiArgs, attrs);
		assert(!cap, format("global captures in function %s: %s\n%s", defName, cap[], r));
		return r;
	}

	@property
	QReg qregU() {
		if(_qregU) return _qregU;
		auto r = new QReg();
		writeOp([], [], opAllocUnit, [], [r], [], [], []);
		_qregU = r;
		return r;
	}

private:
	CodeWriter parent = null;
	QReg _qregU = null;
	MapSX!(CReg,CondC[]) cregConds;
}

struct CapInfo {
	bool hasClassical, hasQuantum;
	ast_decl.Declaration innerDecl, outerDecl;
}
struct ParamInfo {
	bool hasClassical, hasQuantum;
	bool isConst;
}

class FunctionInfo {
	ast_decl.FunctionDef fd;
	string prettyName;
	string directName;
	string indirectName;
	ast_ty.CaptureAnnotation captureAnnotation;
	CapInfo[] constCaptures;
	CapInfo[] movedCaptures;
	ExprInfo[] typeCalls; // (the calls in the types of the captures, and in the types of the parameters and the result of the function of a lowered loop, that only depend on variables from outside: the context holds their values as well, see `ScopeWriter.typeCall`)
	ParamInfo[] params;
	bool retHasClassical, retHasQuantum;
	bool isExtern;
}

enum FunctionMode {
	name,
	direct,
	indirect
}

struct Options {
	bool compileLoopsAsNoOps;
}

struct PushLocation {
	Writer ctx;
	PushLocation* prev;
	ast_lex.Location loc;

	this(Writer ctx, ast_lex.Location loc) {
		this.ctx = ctx;
		this.prev = ctx.curLoc;
		this.loc = loc;
		if(!this.loc.rep.ptr) this.loc = this.prev.loc;
		ctx.curLoc = &this;
	}

	~this() {
		assert(this.ctx.curLoc is &this);
		this.ctx.curLoc = prev;
		this.ctx = null;
		this.prev = null;
	}
}

class Writer {
	this(File output, Options opt) {
		this.options = opt;
		ast_scope.BlockScope.outerFactsOnly = true;
		this.output = output;
		this.byDirectName["silq_function"] = null;

		nullReg = literalRaw("null");
		qtUnit = literalRaw("qt_unit");
		qtQubit = literalRaw("qt_qubit");
		boolFalse = literalRaw("false");
		boolTrue = literalRaw("true");
		intZero = literalInt(0);
		intOne = literalInt(1);
		intTwo = literalInt(2);
		floatZero = literalFloat(0, 0);
		floatOne = literalFloat(1, 0);
		floatPi = literalFloat(3622009729038561421, -60);

		unitRTTI = RTTI.builtin(
			this,
			literalFunc("silq_builtin.qtype_const", [qtUnit]),
			literalFunc("silq_builtin.promote_unit", []),
			literalFunc("silq_builtin.measure_unit", []),
		);
		classicalRTTI = RTTI.builtin(
			this,
			literalFunc("silq_builtin.qtype_const", [qtUnit]),
			literalFunc("silq_builtin.promote_classical", []),
			literalFunc("silq_builtin.measure_classical", []),
		);
		qubitRTTI = RTTI.builtin(
			this,
			literalFunc("silq_builtin.qtype_const", [qtQubit]),
			literalFunc("silq_builtin.promote_qubit", []),
			literalFunc("silq_builtin.measure_qubit", []),
		);
		qfuncMovedRTTI = RTTI.builtin(
			this,
			literalFunc("silq_builtin.qtype_qfunc", []),
			literalFunc("silq_builtin.promote_qfunc", []),
			literalFunc("silq_builtin.measure_qfunc_moved", []),
		);
		qfuncConstRTTI = RTTI.builtin(
			this,
			literalFunc("silq_builtin.qtype_qfunc", []),
			literalFunc("silq_builtin.promote_qfunc", []),
			literalFunc("silq_builtin.measure_qfunc_const", []),
		);
		qfuncOnceRTTI = RTTI.builtin(
			this,
			literalFunc("silq_builtin.qtype_qfunc_once", []),
			literalFunc("silq_builtin.promote_qfunc_once", []),
			literalFunc("silq_builtin.measure_qfunc_once", []),
		);
	}

	FunctionInfo getFunctionInfo(ast_decl.FunctionDef fd) {
		auto fi = functions.require(fd, new FunctionInfo());
		if(fi.fd) return fi;
		fi.fd = fd;
		pending.put(fi);
		ast_exp.Identifier name = fd.rename ? fd.rename : fd.name ? fd.name : null;
		if(ast_decl.FunctionDef parent = fd.fscope_.parent.getFunction()) {
			auto pi = getFunctionInfo(parent);
			fi.prettyName = pi.prettyName;
			if(name) {
				fi.prettyName ~= "." ~ name.id.str;
			} else if(!isReturnLambda(parent, fd)) {
				fi.prettyName ~= ".<lambda>";
			};
			fi.directName = pi.directName;
		} else {
			fi.prettyName = name ? name.id.str : "<unnamed>";
			fi.directName = "silq_function";
		}
		if (name) {
			if(!fd.isMain) {
				if(auto tsc = cast(ast_scope.TopScope)fd.fscope_.parent) {
					if(tsc.moduleName != ".prelude" &&
					   tsc.moduleName != ".operators"
					) {
						fi.directName ~= "." ~ tsc.moduleName;
					}
				}
				fi.directName ~= "." ~ mangleName(name);
			}else fi.directName ~= ".main";
		}
		if (fi.directName in byDirectName) {
			size_t i = 0;
			while (true) {
				string cand = format("%s.%d", fi.directName, i);
				if (cand !in byDirectName) {
					fi.directName = cand;
					break;
				}
				i++;
			}
		}
		byDirectName[fi.directName] = fi;

		if(fd.isSquare) {
			fi.prettyName ~= "[";
		} else {
			fi.prettyName ~= "(";
		}
		if(fd.isTuple) {
			foreach(p; fd.params) {
				fi.prettyName ~= p.name.toString();
				fi.prettyName ~= ",";
			}
		} else {
			fi.prettyName ~= fd.params[0].name.toString();
		}
		if(fd.isSquare) {
			fi.prettyName ~= "]";
		} else {
			fi.prettyName ~= ")";
		}

		fi.indirectName = "silq_indirect." ~ fi.directName[14..$];
		fi.retHasClassical = typeHasClassical(fd.ret);
		fi.retHasQuantum = typeHasQuantum(fd.ret);
		fi.params = fd.params.map!((param) {
			ParamInfo p;
			auto ty = typeForDecl(param);
			p.hasClassical = typeHasClassical(ty);
			p.hasQuantum = typeHasQuantum(ty);
			p.isConst = param.isConst;
			return p;
		}).array;
		if(string externName = fd.stringAttribute(Id.s!"extern")) {
			fi.directName = externName;
			auto at = fd;
			ast_decl.Parameter[] outerParams;
			while(!at.name) {
				auto parent = at.fscope_.parent.getFunction();
				assert(parent, "Internal error: Anonyomous global function?");
				assert(parent.body_, "Internal error: Function parent has empty body?");
				assert(parent.body_.s.length == 1, "Extern functions must have a name");
				auto parentRet = cast(ast_exp.ReturnExp) parent.body_.s[0];
				assert(parentRet, "Extern functions must have a name");
				auto parentRef = cast(ast_exp.LambdaExp) parentRet.e;
				assert(parentRef, "Extern functions must have a name");
				assert(parentRef.fd is at, "Extern functions must have a name");
				outerParams = parent.params ~ outerParams;
				at = parent;
			}
			fi.captureAnnotation = ast_ty.CaptureAnnotation.none;
			fi.constCaptures = outerParams.map!((cap) {
				auto ty = typeForDecl(cap);
				assert(cap.isConst, format("Extern function %s: Outer parameters must be const", fi.prettyName));
				assert(!ast_ty.hasQuantumComponent(ty), format("Extern function %s: Outer parameters must be classical", fi.prettyName));
				assert(ast_ty.hasClassicalComponent(ty), format("Extern function %s: Outer parameters must be classical", fi.prettyName));
				CapInfo c;
				c.hasClassical = true;
				c.hasQuantum = false;
				return c;
			}).array;

			MapSX!(ast_decl.Declaration,size_t) paramI;
			foreach(i, param; outerParams) {
				paramI[param] = i;
			}
			foreach(cap; fd.capturedDecls) {
				auto p = paramI.getPtr(cap);
				if (!p) continue;
				auto i = *p;
				fi.constCaptures[i].innerDecl = cap;
				fi.constCaptures[i].outerDecl = cap;
			}
		} else {
			assert(!!fd.ftype);
			fi.captureAnnotation = fd.ftype.captureAnnotation;
			Appender!(CapInfo[]) constCaptures, movedCaptures;
			foreach(cap; ast_sem.contextDecls(fd)) { // (with the component captures that the context holds instead of their aggregates, see `ast.semantic_.captureComponent`)
				assert(!cap.scope_.isNestedIn(fd.fscope_));
				auto ty = typeForDecl(cap);
				CapInfo c;
				c.outerDecl = cap;
				if(cast(ast_decl.ComponentCaptureDecl) cap) {
					c.innerDecl = cap;
					c.hasClassical = typeHasClassical(ty);
					c.hasQuantum = typeHasQuantum(ty);
					constCaptures ~= c;
					continue;
				}
				if (fd.isConsumedCapture(cap)) {
					assert(cap.splitInto.length == 1);
					c.innerDecl = cap.splitInto[0];
					assert(c.innerDecl.scope_.isNestedIn(fd.fscope_));
					assert(c.innerDecl.splitFrom is cap);
					ty = typeForDecl(c.innerDecl);
					assert(typeForDecl(c.innerDecl) == typeForDecl(c.outerDecl) || cap.name.id in fd.changedCaptures);
				} else {
					c.innerDecl = cap;
				}
				c.hasClassical = typeHasClassical(ty);
				c.hasQuantum = typeHasQuantum(ty);
				(fd.isConsumedCapture(cap) ? movedCaptures : constCaptures) ~= c;
			}
			fi.constCaptures = constCaptures[];
			fi.movedCaptures = movedCaptures[];
			void addCalls(Expression e) {
				if(cast(ast_ty.ProductTy) e || cast(ast_ty.UnionTy) e || cast(ast_exp.LetExp) e || cast(ast_exp.LambdaExp) e) return; // (which bind variables)
				if(!ScopeWriter.isTypeCall(e)) {
					foreach(x; e.components) addCalls(x);
					return;
				}
				foreach(id; ast_ty.freeIdentifiers(e)) if(!id.meaning || !id.meaning.scope_ || id.meaning.scope_.isNestedIn(fd.fscope_)) return;
				auto ei = exprEval(e);
				if(ScopeWriter.isTypeCall(ei.expr) && !fi.typeCalls.canFind!((a, b) => a is b)(ei)) fi.typeCalls ~= ei;
			}
			foreach(cap; chain(fi.constCaptures, fi.movedCaptures)) addCalls(typeForDecl(cap.innerDecl));
			if(fd.lowersLoop) {
				foreach(param; fd.params) addCalls(typeForDecl(param));
				addCalls(fd.ret);
			}
		}
		return fi;
	}

	string allocName(string prefix) {
		return format("%s.%s", prefix, lambdaCtr++);
	}

	// The top-level variables whose uses the code generator has seen. The value of a table of constants is computed by a
	// function `silq_global.m.x` without parameters, which is written once; `name` is `null` for the other variables, whose
	// uses stand for copies of their initializers, see `ScopeWriter.globalValue`.
	static struct Global {
		string name;
		Expression type; // (of the value that the function returns: the type of the first use)
	}
	MapSX!(ast_decl.Declaration,Global) globals;

	string globalName(ast_decl.VarDecl vd, ast_scope.TopScope tsc) {
		auto name = "silq_global." ~ tsc.moduleName ~ "." ~ mangleName(vd.name);
		if(name in byDirectName) {
			for(size_t i = 0; ; i++) {
				auto cand = format("%s.%d", name, i);
				if(cand in byDirectName) continue;
				name = cand;
				break;
			}
		}
		byDirectName[name] = null;
		return name;
	}

	string[] dump(ast_decl.FunctionDef[] rootF) {
		auto r = appender!(string[]);

		output.write(import("__internal/builtins.hqir"));

		foreach(fd; rootF) {
			r.put(getFunctionInfo(fd).directName);
		}

		for(size_t i = 0; i < pending[].length; i++) {
			auto fi = pending[][i];
			if(!fi.fd.body_) {
				// assert(fi.isExtern, format("Non-extern function `%s` has no body", fi.prettyName));
				continue;
			}
			try {
				output.write(dumpDirect(fi));
			} catch(AssertError exc) {
				exc.msg = format("%s\nin function: %s", exc.msg, fi.fd);
				throw exc;
			}
			if (fi.directName == "silq_function.main") {
				output.write(dumpPrint(fi));
			}
			if (auto qtypes = dumpParameterQTypes(fi)) {
				output.write(qtypes);
			}
		}

		foreach(fi; functions) {
			if(!fi.indirectName) continue;
			output.write(dumpIndirect(fi));
		}
		return r[];
	}

	string dumpDirect(FunctionInfo fi) {
		auto fd = fi.fd;
		auto sc = new ScopeWriter(fd, this);
		scope loc = PushLocation(this, fd.loc);

		auto cArgs = appender!(CReg[]);
		auto qcArgs = appender!(QReg[]);
		auto qiArgs = appender!(QReg[]);

		auto typeCalls = sc.defineTypeCalls(fi);
		foreach(cap, isMoved; chain(zip(fi.constCaptures, repeat(false)), zip(fi.movedCaptures, repeat(true)))) {
			if(!cap.innerDecl) {
				assert(fi.isExtern, "only extern functions have fake captures");
				assert(!cap.hasQuantum, "fake capture with quantum component");
				if(cap.hasClassical) cArgs.put(null);
				continue;
			}
			auto v = sc.defineCapture(cap.innerDecl);
			if(cap.hasClassical) cArgs.put(v.creg);
			else assert(!v.hasClassical);
			if(cap.hasQuantum) {
				if(isMoved) qiArgs.put(v.qreg);
				else qcArgs.put(v.qreg);
			} else assert(!v.hasQuantum);
		}
		cArgs.put(typeCalls);
		foreach(i, param; fi.params) {
			auto d = fd.params[i];
			sc.genTypeExpr(d.vtype);
			auto v = sc.defineParam(d);
			if(param.hasClassical) cArgs.put(v.creg);
			if(param.hasQuantum) {
				if(param.isConst) qcArgs.put(v.qreg);
				else qiArgs.put(v.qreg);
			} else {
				assert(!v.hasQuantum);
			}
		}

		sc.genTypeExpr(fd.rret ? fd.rret : fd.ret);

		auto res = sc.genStmt(fd.body_);
		assert(!res.mayPass, format("function %s did not return", fd.name));

		// clear const parameters
		foreach(i, param; fd.params) {
			if(param.isConst) sc.getVar(param, false);
		}
		// clear const captures
		foreach(i, cap; fi.constCaptures) {
			if(cap.innerDecl) sc.getVar(cap.innerDecl, false);
		}
		sc.checkEmpty(sc.abortsOnly(res, fd.body_));

		auto rv = res.asValue(sc, fd.ret);
		assert(rv.classicalRet && !rv.quantumRet);
		auto v = rv.classicalRet;

		CReg[] cRet = null;
		if(typeHasClassical(fd.ret)) cRet = [v.creg];
		QReg[] qRet = null;
		if(typeHasQuantum(fd.ret)) qRet = [v.qreg];

		return sc.ccg.code.finish(fi.directName, fi.prettyName, cRet, qRet, cArgs[], qcArgs[], qiArgs[], fd.attributes);
	}

	string dumpIndirect(FunctionInfo fi) {
		auto fd = fi.fd;
		auto sc = new ScopeWriter(fd, this);
		scope loc = PushLocation(this, fd.loc);

		auto cCap = appender!(CReg[]);
		auto qcCapT = appender!(CReg[]);
		auto qcCapR = appender!(QReg[]);
		auto qiCapT = appender!(CReg[]);
		auto qiCapR = appender!(QReg[]);

		auto typeCalls = sc.defineTypeCalls(fi);
		foreach(cap, isMoved; chain(zip(fi.constCaptures, repeat(false)), zip(fi.movedCaptures, repeat(true)))) {
			if(!cap.innerDecl) {
				assert(!cap.hasQuantum, "fake capture with quantum component");
				assert(cap.hasClassical, "fake capture without classical component");
				cCap.put(new CReg());
				continue;
			}
			auto val = sc.defineCapture(cap.innerDecl);
			if(cap.hasClassical) {
				assert(val.creg);
				cCap.put(val.creg);
			} else if(val.creg) {
				assert(0, "Capture has no classical component but argument does");
			}
			if(cap.hasQuantum) {
				assert(val.qreg);
				auto qt = sc.getQType(typeForDecl(cap.innerDecl), val);
				if(isMoved) {
					qiCapT.put(qt);
					qiCapR.put(val.qreg);
				} else {
					qcCapT.put(qt);
					qcCapR.put(val.qreg);
				}
			} else if(val.hasQuantum) {
				assert(0, "Capture has no quantum component but argument does");
			}
		}
		cCap.put(typeCalls);

		QReg qcCap = new QReg();
		QReg qiCap = new QReg();
		if(qiCapR[].length == 0) {
			sc.qcg.deallocUnit(qiCap);
		} else {
			sc.qcg.writeQOp(opUnpack(qiCapR[].length), qiCapR[], qiCapT[], [], [qiCap]);
		}
		if(qcCapR[].length != 0) {
			auto qr2 = sc.qcg.dup(qcCap);
			sc.qcg.writeQOp(opUnpack(qcCapR[].length), qcCapR[], qcCapT[], [], [qr2]);
		}

		CReg cTuple = null;
		QReg qcTuple = null, qiTuple = null;
		auto args = sc.unpackIndirect(
			cTuple, qcTuple, qiTuple,
			fd.params.map!(decl => typeForDecl(decl)).array,
			fd.params.map!(decl => decl.isConst).array,
			fd.isTuple,
		);

		auto realCArgs = appender!(CReg[]);
		auto realQcArgs = appender!(QReg[]);
		auto realQiArgs = appender!(QReg[]);
		foreach(i, param; fi.params) {
			auto v = args[i];
			sc.defineVar(fd.params[i], v);
			if(param.hasClassical) realCArgs.put(v.creg);
			else assert(!v.hasClassical);
			if(param.hasQuantum) {
				if(param.isConst) realQcArgs.put(v.qreg);
				else realQiArgs.put(v.qreg);
			} else {
				assert(!v.hasQuantum);
			}
		}

		CReg[] cRet;
		QReg[] qRet;
		auto v = sc.valNewQ(fd.ret);
		putRet(fi, cRet, qRet, v);

		string nameArg = fi.directName;
		if(fd.annotation <= ast_ty.Annotation.none) {
			sc.qcg.writeMOp(opCallMeasure(nameArg), cRet, qRet, cCap[] ~ realCArgs[], qcCapR[] ~ realQcArgs[], qiCapR[] ~ realQiArgs[]);
		} else {
			sc.ccg.writeCOp(opCallClassical(nameArg), cRet, cCap[] ~ realCArgs[]);
			string op = fd.annotation >= ast_ty.Annotation.qfree ? opCallQfree(nameArg) : opCallMfree(nameArg);
			sc.qcg.writeQOp(op, qRet, cCap[] ~ realCArgs[], qcCapR[] ~ realQcArgs[], qiCapR[] ~ realQiArgs[]);
		}
		sc.qcg.forget(qcCapR[]);
		sc.qcg.forget(realQcArgs[]);

		if(cRet.length == 0) {
			cRet = [null];
		}
		if(qRet.length == 0) {
			qRet = [null];
		}

		MapSX!(Id,Expression) attrs;
		attrs[Id.s!"artificial"] = ast_exp.LiteralExp.makeBoolean(true);
		return sc.ccg.code.finish(fi.indirectName, null, cRet, qRet, cCap[] ~ [cTuple], [qcCap, qcTuple], [qiCap, qiTuple], attrs);
	}

	// `silq_parameter_qtypes.f` returns the qtypes of the quantum parameters of the toplevel function `silq_function.f`, in
	// the order of its signature (not emitted if one of them depends on the values of parameters)
	string dumpParameterQTypes(FunctionInfo fi) {
		enum prefix = "silq_function.";
		auto fd = fi.fd;
		if(fd.fscope_.parent.getFunction() || fi.directName.length <= prefix.length || fi.directName[0 .. prefix.length] != prefix) return null;
		if(chain(fi.constCaptures, fi.movedCaptures).any!(cap => cap.hasQuantum)) return null;
		Expression[] types;
		foreach(isConst; [true, false]) {
			foreach(i, param; fi.params) {
				if(param.hasQuantum && param.isConst == isConst) types ~= typeForDecl(fd.params[i]);
			}
		}
		foreach(ty; types) {
			if(!ty.isSemEvaluated() || typeHasQDep(ty)) return null;
			foreach(id; ty.freeVars) {
				if(id.meaning && id.meaning.scope_ && id.meaning.scope_.isNestedIn(fd.fscope_)) return null;
			}
		}
		auto sc = new ScopeWriter(fd, this);
		scope loc = PushLocation(this, fd.loc);
		auto qtypes = types.map!(ty => sc.getQTypeRaw(ty, null)).array;
		MapSX!(Id,Expression) attrs;
		return sc.ccg.code.finish("silq_parameter_qtypes." ~ fi.directName[prefix.length .. $], null, qtypes, [], [], [], [], attrs);
	}

	string dumpPrint(FunctionInfo fi) {
		auto fd = fi.fd;
		auto sc = new ScopeWriter(fd, this);
		scope loc = PushLocation(this, fd.loc);
		// sc.nscope = null; // semScope() needs a scope

		auto cIn = fi.retHasClassical ? new CReg() : null;
		auto cArgs = fi.retHasClassical ? [cIn] : [];

		auto qIn = fi.retHasQuantum ? new QReg() : null;
		auto qArgs = fi.retHasQuantum ? [qIn] : [];

		assert(fd.ret);
		CReg r = fi.retHasQuantum ? sc.genMeasure(fd.ret, sc.valNewQ(cIn, qIn)) : cIn;

		MapSX!(Id,Expression) attrs;
		return sc.ccg.code.finish("silq_main_print", null, [r], [], cArgs, [], qArgs, attrs);
	}

	bool isLiteral(CReg r) {
		return !!(r in literalValue);
	}

	bool condAlwaysHolds(CondC c) {
		if(c.reg is boolTrue) return c.value;
		if(c.reg is boolFalse) return !c.value;
		return false;
	}

	bool condNeverHolds(CondC c) {
		if(c.reg is boolTrue) return !c.value;
		if(c.reg is boolFalse) return c.value;
		return false;
	}

	CReg literalRaw(string val) {
		if(auto p = literals.getPtr(val)) return *p;
		auto r = new CReg();
		literalValue[r] = val;
		literals[val] = r;
		return r;
	}

	CReg literalBool(bool val) {
		return val ? boolTrue : boolFalse;
	}

	CReg literalInt(BigInt val) {
		auto r = literalRaw(val.toDecimalString());
		intValue[r] = val;
		return r;
	}

	CReg literalInt(size_t val) {
		return literalInt(BigInt(val));
	}

	CReg literalFloat(long m, int e) {
		if(m == 0) {
			e = 0;
		} else {
			while(!(m & 1)) {
				m >>= 1;
				e++;
			}
		}
		return literalRaw(format("float(%d,%d)", m, e));
	}

	CReg literalFloat(double val) {
		assert(isFinite(val), "literal float not finite");
		int exp;
		val = frexp(val, exp);
		return literalFloat(cast(long)(val * (cast(long)1 << 53)), exp - 53);
	}

	CReg literalFunc(string name, CReg[] args) {
		return literalRaw("func[" ~ name ~ "](" ~ args.map!(arg => literalValue[arg]).join(",") ~ ")");
	}

	CReg literalBox(string tag, CReg[] args) {
		return literalRaw("box[" ~ tag ~ "](" ~ args.map!(arg => literalValue[arg]).join(",") ~ ")");
	}

	Maybe!size_t asIndex(CReg r, size_t bound) {
		auto p = intValue.getPtr(r);
		if(!p) return none!size_t;
		if(*p < 0 || *p >= bound) return none!size_t;
		return just(p.to!size_t);
	}

	Maybe!size_t asUnroll(CReg r) {
		return asIndex(r, MAX_UNROLL_LENGTH + 1);
	}

	ExprInfo exprInfoImpl(Expression expr) {
		foreach(e; exprInfoList[]) {
			ast_exp.EqualityContext ectx; // (as for `==`, but its code finds the variables by name, e.g., not the variable `m''` of a copy of a type for the variable `m'` of which it is a copy)
			ectx.syntactic = true;
			ectx.byName = true;
			if(e.expr is expr || e.expr.isEqualImpl(expr, ectx)) return e;
		}
		auto e = new ExprInfo(exprInfoList[].length, expr);
		exprInfoList.put(e);
		return e;
	}

	ExprInfo exprEval(Expression expr) {
		expr = expr.eval();
		assert(expr.isDeterministic(), format("non-deterministic expression under static evaluation: %s", expr));
		return exprInfoMap.require(cast(void*) expr, exprInfoImpl(expr));
	}

	CReg nullReg;
	CReg qtUnit, qtQubit;
	CReg boolFalse, boolTrue;
	CReg intZero, intOne, intTwo;
	CReg floatZero, floatOne, floatPi;
	RTTI unitRTTI, classicalRTTI, qubitRTTI, qfuncMovedRTTI, qfuncConstRTTI, qfuncOnceRTTI;
	size_t unionBinders; // (for the names of the bound variables of unions, see `ScopeWriter.unionOpen`)
	MapSX!(void*,ast_decl.FunctionDef) returnsOf; // (the functions whose code returns by the `return` statements, keyed by them, see `ScopeWriter.abortsOnly`)

private:
	MapSX!(string,CReg) literals;
	MapX!(CReg,string) literalValue;
	MapSX!(CReg,BigInt) intValue;

	Appender!(ExprInfo[]) exprInfoList;
	MapSX!(void*,ExprInfo) exprInfoMap;

	PushLocation* curLoc;

private:
	MapSX!(ast_decl.FunctionDef,FunctionInfo) functions;
	MapX!(string,FunctionInfo) byDirectName;
	Appender!(FunctionInfo[]) pending;
	File output;
	Options options;
}
