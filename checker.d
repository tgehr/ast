module ast.checker;
static if(imported!"astopt".language==imported!"astopt".silq):

import std.array: Appender, appender, array;
import std.format: format;
import std.algorithm: map, all, any;
import std.range: repeat;

import util.io: stderr;
import util: MapX, MapSX, SetX;

import ast_sem = ast.semantic_;
import ast_low = ast.lowerings;
import ast_exp = ast.expression;
import ast_ty = ast.type;
import ast_decl = ast.declaration;
import ast_scope = ast.scope_;
import ast_conv = ast.conversion;
import ast.lexer: Tok;

alias typeForDecl = ast_sem.typeForDecl;
alias Unit = void[0];
enum unit = Unit.init;

alias Id = ast_exp.Id;
alias IdMap(T) = MapSX!(Id,T);
alias IdSet=IdMap!Unit;

struct AssignOp {
	string aop;
	string binop;
	bool inplace;

	this(string aop, string binop, bool inplace) scope nothrow {
		this.aop = aop;
		this.binop = binop;
		this.inplace = inplace;
	}
}

static immutable string unopPlus = "+";
static immutable string unopMinus = "-";
static immutable string unopNot = "\u00ac";
static immutable string unopBitNot = "~";

static immutable string binopOrElse = "||";
static immutable string binopAndThen = "&&";
static immutable string binopAdd = "+";
static immutable string binopSub = "-";
static immutable string binopNSub = "sub";
static immutable string binopMul = "\u00b7";
static immutable string binopDiv = "/";
static immutable string binopIDiv = "div";
static immutable string binopMod = "%";
static immutable string binopPow = "^";
static immutable string binopCat = "~";
static immutable string binopBitXor = "\u2295";
static immutable string binopBitOr = "|";
static immutable string binopBitAnd = "&";
static immutable string binopXor = "\u22BB";
static immutable string binopOr = "\u2228";
static immutable string binopAnd = "\u2227";
static immutable string binopCmpEq = "=";
static immutable string binopCmpNe = "\u2260";
static immutable string binopCmpLt = "<";
static immutable string binopCmpLe = "\u2264";
static immutable string binopCmpGt = ">";
static immutable string binopCmpGe = "\u2265";
static immutable string binopAssign = "\u2190";

static immutable string[] binops = [
	binopAdd,
	binopSub,
	binopNSub,
	binopMul,
	binopDiv,
	binopIDiv,
	binopMod,
	binopPow,
	binopBitXor,
	binopBitOr,
	binopBitAnd,
	binopXor,
	binopOr,
	binopAnd,
];

static immutable string[] boolops = [
	binopOrElse,
	binopAndThen,
];

static immutable string[] cmpops = [
	binopCmpEq,
	binopCmpNe,
	binopCmpLt,
	binopCmpLe,
	binopCmpGt,
	binopCmpGe,
];

static immutable string[] unops = [
	unopPlus,
	unopMinus,
	unopNot,
	unopBitNot,
];

static immutable AssignOp[] assignOps = [
	AssignOp(binopAssign, null, false),
	AssignOp(binopCat ~ binopAssign, binopCat, false),
] ~ (binops ~ boolops).map!(op => AssignOp(op ~ binopAssign, op, op == binopAdd || op == binopSub || op == binopNSub || op == binopBitXor || op == binopXor)).array;

bool isBinop(string op) pure {
	foreach(r; binops) {
		if(r == op) return true;
	}
	return false;
}

AssignOp getAssignOp(string op) pure {
	foreach(r; assignOps) {
		if(r.aop == op) return r;
	}
	assert(0);
}

enum StmtResult {
	Diverges = 0, // abort or infinite loop
	MayPass = 1,
	MayReturn = 2,
	PassOrReturn = 3,
}

class Checker {
	this(ast_scope.NestedScope nscope, Checker parent = null) {
		this.nscope = nscope;
		this.parent = parent;
		if(parent) inType = parent.inType;
	}

	void visExpr(ast_exp.Expression e) {
		if(isEntryValue(e)) return;
		assert(e.isSemCompleted(), format("expression not fully analyzed: << %s >> in state %s", e, e.sstate));
		assert(e.type && ast_ty.isType(e.type), format("expression type not a type: << %s >> of type %s", e, e.type));
		auto late = mentionsUndefinedWitness(e.type); // (the expression defines it, see `ast_exp.OpenExp`)
		if(!late) visType(e.type);
		ast_exp.dispatchExp!((auto ref e){
			this.implExpr(e);
		})(e);
		if(late) visType(e.type);
		if(e.isDeterministic()) {
			// for assertions
			e.eval();
		}
	}

	bool mentionsUndefinedWitness(ast_exp.Expression type) {
		foreach(id; ast_ty.freeIdentifiers(type)) {
			if(!id.meaning || !ast_ty.isUnionWitness(id.meaning)) continue;
			bool defined = false;
			for(auto cur = this; cur && !defined; cur = cur.parent) defined = !!cur.vars.getPtr(id.meaning.getId);
			if(!defined) return true;
		}
		return false;
	}

	void visType(ast_exp.Expression e) {
		assert(ast_ty.isType(e) || ast_ty.isQNumeric(e), format("expected type: %s", e));
		auto prevInType = inType;
		inType = true;
		scope(exit) inType = prevInType;
		visExprOnce(e);
	}

	void visExprOnce(ast_exp.Expression e) {
		auto p = cast(void*)e;
		if(p in checked) return;
		checked[p] = unit;
		for(auto sc = parent; sc; sc = sc.parent) {
			if(p in sc.checked) return;
		}
		visExpr(e);
	}

	ast_exp.Expression lowerExpr(E)(E from) {
		auto constResult = from.constLookup?ast_sem.ConstResult.yes:ast_sem.ConstResult.no;
		auto to = ast_low.getLowering(from, ast_sem.expSemContext(nscope, constResult, ast_sem.InType.no));
		assert(!!to, format("TODO: lowering for %s (%s): << %s >>", E.stringof, typeid(from).name, from));
		// imported!"util.io".writeln("lowered ", from, " → ", to, " ", from.type, " ", to.type);
		assert(to.isSemCompleted() && to.type && (ast_ty.isSubtype(to.type, from.type) || ast_ty.isEmpty(from.type)), format("lowered `(%s): %s` → `(%s): %s`", from, from.type, to, to.type)); // (e.g., an operand of an empty type, which the lowering evaluates as well)
		return to;
	}

	bool visLoweredExpr(E)(E from) {
		if(auto to = lowerExpr(from)) {
			visExpr(to);
			return true;
		}
		return false;
	}

	// Check statement, return true iff it definitely returns
	StmtResult visStmt(ast_exp.Expression e) {
		auto block = cast(ast_scope.BlockScope) nscope; // (as the code generator, see `ast.scope_.BlockScope.outerFactsOnly`)
		if(block) block.enter(e);
		scope(exit) if(block) block.leave(e);
		return ast_exp.dispatchStm!((auto ref e)=>this.implStmt(e))(e);
	}

	ast_exp.Expression lowerStmt(E)(E from) {
		auto constResult = from.constLookup?ast_sem.ConstResult.yes:ast_sem.ConstResult.no;
		auto to = ast_low.getLowering(from, nscope);
		if(!to) {
			// assert(!!cast(ast_exp.AssignExp)from, format("TODO: lowering for %s (%s): << %s >>", E.stringof, typeid(from).name, from)); // TODO
			return null;
		}
		// imported!"util.io".writeln("lowered ", from, " → ", to);
		assert(to.type && from.type == to.type);
		return to;
	}

	bool visCompoundValue(ast_exp.CompoundExp e, string causeType, bool constLookup) { // (returns whether the value may be produced)
		assert(e.blscope_ is nscope);
		assert(e.s.length > 0);

		foreach(decl; e.blscope_.forgottenVarsOnEntry) {
			getVar(decl, false, "forgottenVarsOnEntry ("~causeType~")", e);
		}

		foreach(stmt; e.s[0..$-1]) {
			StmtResult r = visStmt(stmt);
			assert(!(r & StmtResult.MayReturn), "early return in compound expression ("~causeType~")");
		}
		assert(!cast(ast_exp.ReturnExp)e.s[$-1], "early return in compound expression ("~causeType~")"); // TODO: check is incomplete
		bool diverges = ast_sem.definitelyReturns(e.s[$-1]);
		if(!diverges){
			visExpr(e.s[$-1]);
			if(constLookup) {
				expectConst(e.s[$-1], causeType);
			} else {
				expectMoved(e.s[$-1], causeType);
			}
		}
		if(!diverges) foreach(decl; e.blscope_.forgottenVars) { // (they can be defined by the value, e.g., the witness of a union in `fail(f(x))`)
			getVar(decl, false, "forgottenVars ("~causeType~")", e);
		}
		return !diverges;
	}

	void checkEmpty() {
		foreach(name, val; vars) {
			assert(!val, format("ERROR: Variable %s defined on %s not consumed", name.str, val.loc));
		}
	}

	void forgetClassical(bool onlySplits = false) {
		Id[] names;
		foreach(name, val; vars) {
			if(!val || onlySplits && !val.splitFrom) continue;
			auto ty = typeForDecl(val);
			if(ty && !ast_ty.hasQuantumComponent(ty)) names ~= name;
		}
		foreach(name; names) vars[name] = null;
	}

	StmtResult implStmt(ast_exp.CompoundExp e) {
		if(!e.blscope_ || e.blscope_.parent !is nscope && !cast(ast_scope.TypeScope)e.blscope_) {
			// compound without its own scope, e.g. within a type used in a different scope
			return visCompoundStmt(e);
		}

		auto sc = new Checker(e.blscope_, this);
		foreach(decl; sc.nscope.splitVars) {
			assert(decl.scope_ is sc.nscope);
			auto outer = decl.splitFrom;
			assert(outer.scope_ is nscope);
			assert(outer.splitInto == [decl]);
			getVar(outer, false, "splitVars", e);
			sc.defineVar(decl, "splitVars", e);
		}
		if(auto fd = cast(ast_scope.FunctionScope) e.blscope_.parent ? e.blscope_.parent.getFunction() : null) {
			if(fd.body_ is e) foreach(p; fd.params) foreach(w; p.ownWitnesses) sc.defineVar(w, "witness of parameter", e); // (see `ast.semantic_.openParameters`)
		}

		StmtResult r = sc.visCompoundStmt(e);

		if(r & StmtResult.MayPass) {
			foreach(decl; sc.nscope.mergedVars) {
				assert(decl.scope_ is sc.nscope);
				auto outer = decl.mergedInto;
				assert(outer.scope_ is nscope);
				assert(outer.mergedFrom == [decl]);
				sc.getVar(decl, false, "mergedVars", e);
				defineVar(outer, "mergedVars", e);
			}
			sc.checkEmpty();
		}

		return r;
	}

	StmtResult visCompoundStmt(ast_exp.CompoundExp e) {
		if(e.blscope_ && e.blscope_ is nscope) e.blscope_.numCurrentFacts = e.blscope_.numEntryFacts;
		scope(exit) if(e.blscope_ && e.blscope_ is nscope) e.blscope_.numCurrentFacts = size_t.max;
		if(e.blscope_ && e.blscope_ is nscope) {
			foreach(decl; e.blscope_.forgottenVarsOnEntry) {
				getVar(decl, false, "forgottenVarsOnEntry", e);
			}
		}
		StmtResult r = StmtResult.MayPass;
		foreach(i, sube; e.s) {
			StmtResult sub = visStmt(sube);
			if(sub & StmtResult.MayReturn) r |= StmtResult.MayReturn;
			if(!(sub & StmtResult.MayPass)) return r & ~StmtResult.MayPass;
		}
		if(e.blscope_ && e.blscope_ is nscope) {
			foreach(decl; e.blscope_.forgottenVars) {
				getVar(decl, false, "forgottenVars", e);
			}
		}
		return r;
	}

	StmtResult implStmt(ast_exp.FunctionDef e) {
		checkFunction(e);
		getFunc(e, e.capturedDecls, false, e);
		defineVar(e, "function definition", e);
		return StmtResult.MayPass;
	}

	StmtResult implStmt(ast_exp.CommaExp e) {
		auto r = visStmt(e.e1);
		if(r & StmtResult.MayReturn) {
			assert(0, "return in lhs of CommaExp");
		}
		if(!(r & StmtResult.MayPass)) return r; // (the second statement does not run, e.g., `k:=3` in `x[i]:=(x[i] coerce ⊥), k:=3;`)
		return visStmt(e.e2);
	}

	StmtResult implStmt(ast_exp.ReturnExp e) {
		expectMoved(e.e, "return value");
		auto fd=nscope.getFunction();
		assert(!!fd && fd.ret);
		import std.algorithm: filter;
		static struct Kept { Id id; ast_decl.Declaration decl; }
		Kept[] kept; // (the variables that the type of the value mentions, which the conversion to the return type reads, also where the value consumes them, e.g., `n` for `return (x coerce 𝔹^n,n);`)
		if(e.e.type != fd.ret) foreach(id; ast_ty.freeIdentifiers(e.e.type)) {
			auto p = id.meaning ? vars.getPtr(id.meaning.getId) : null;
			if(p && *p && !kept.any!(k => k.decl is *p)) kept ~= Kept(id.meaning.getId, *p);
		}
		visExpr(e.e);
		kept = kept.filter!(k => !*vars.getPtr(k.id)).array;
		foreach(k; kept) *vars.getPtr(k.id) = k.decl;
		expectConvertible(e.e, fd.ret, ast_exp.TypeAnnotationType.annotation, nscope);
		foreach(k; kept) *vars.getPtr(k.id) = null;
		// TODO: check that quantum-controlled ReturnExp does not return a classical value
		foreach(decl; e.forgottenVars) {
			getVar(decl, false, "forgottenVars", e);
		}
		if(ast_ty.isEmpty(e.e.type)) return StmtResult.Diverges; // (the value diverges, so the function does not return)
		if(nscope.returnDropped) forgetClassical(true); // (the versions of the classical variables from outside that the `return` dropped, which a consumption in another branch split into this one later, see `Scope.returnDropped`)
		checkEmpty();
		return StmtResult.MayReturn;
	}

	StmtResult implStmt(ast_exp.AssertExp e) {
		expectConst(e.e, "assert condition");
		visExpr(e.e);
		if(ast_exp.isFalse(e.e)) return StmtResult.Diverges;
		return StmtResult.MayPass;
	}

	StmtResult implStmt(ast_exp.IteExp e) {
		visExpr(e.cond);
		if(ast_ty.isEmpty(e.cond.type)) return StmtResult.Diverges; // (the condition aborts, so neither branch runs)

		Checker ifTrue, ifFalse;
		visSplit(ifTrue, e.then.blscope_, ifFalse, e.othw.blscope_, e);
		visType(e.type);

		StmtResult retTrue = ifTrue.visCompoundStmt(e.then);
		StmtResult retFalse = ifFalse.visCompoundStmt(e.othw);

		if(!(retTrue & StmtResult.MayPass)) {
			assert(!ifTrue.nscope.mergedVars);
		}
		if(!(retFalse & StmtResult.MayPass)) {
			assert(!ifFalse.nscope.mergedVars);
		}
		if(!(retTrue & StmtResult.MayPass) && (retFalse & StmtResult.MayPass)) {
			visMerge(ifFalse, e);
		}
		if((retTrue & StmtResult.MayPass) && !(retFalse & StmtResult.MayPass)) {
			visMerge(ifTrue, e);
		}
		if((retTrue & StmtResult.MayPass) && (retFalse & StmtResult.MayPass)) {
			visMerge(ifTrue, ifFalse, e);
		}
		if(retTrue & StmtResult.MayPass) ifTrue.checkEmpty();
		if(retFalse & StmtResult.MayPass) ifFalse.checkEmpty();
		if(e.condForget && ((retTrue | retFalse) & StmtResult.MayPass)) visCondForget(e);
		return retTrue | retFalse;
	}

	void visCondForget(ast_exp.IteExp e) { // (evaluated after the branches, reusing the values of nondeterministic subexpressions of the condition)
		ast_exp.Expression[] reused;
		ast_sem.collectNondeterministicSubexpressions(e.cond, reused);
		reused ~= e.condKeptReads;
		foreach(x; e.condForget.subexpressions) if(auto id = cast(ast_exp.Identifier) x) if(id.meaning && e.condKept.any!(d => d[1] is id.meaning)) reused ~= id;
		foreach(nd; reused) entryValues[cast(void*)nd] = unit;
		scope(exit) foreach(nd; reused) entryValues.remove(cast(void*)nd);
		visExpr(e.condForget);
		expectConst(e.condForget, "condition");
	}

	bool isEntryValue(ast_exp.Expression e) {
		for(auto sc = this; sc; sc = sc.parent)
			if(cast(void*)e in sc.entryValues) return true;
		return false;
	}

	StmtResult implStmt(ast_exp.WithExp e) {
		Checker trans, bdy, itrans;

		if(e.trans.blscope_) {
			visSplit(trans, e.trans.blscope_, e);
		} else {
			trans = this;
		}
		auto retTrans = trans.visCompoundStmt(e.trans);
		assert(!(retTrans & StmtResult.MayReturn));
		if(!(retTrans & StmtResult.MayPass)) return retTrans;
		if(trans !is this) {
			visMerge(trans, e);
		}

		if(e.bdy.blscope_) {
			visSplit(bdy, e.bdy.blscope_, e);
		} else {
			bdy = this;
		}
		auto retBdy = bdy.visCompoundStmt(e.bdy);
		assert(!(retBdy & StmtResult.MayReturn));
		if(!(retBdy & StmtResult.MayPass)) return retBdy;
		if(bdy !is this) {
			visMerge(bdy, e);
		}

		if(e.isIndices) { // TODO
			auto oldDecl = e.aggregate(true);
			assert(!!oldDecl);
			getVar(oldDecl, false, "consumed aggregate for component replacement", e);
			auto newDecl = e.aggregate(false);
			while(newDecl.splitFrom) newDecl = newDecl.splitFrom; // TODO: avoid
			defineVar(newDecl, "new aggregate for component replacement", e);
		}

		assert(!!e.itrans);
		if(e.itrans.blscope_) {
			visSplit(itrans, e.itrans.blscope_, e);
		} else {
			itrans = this;
		}
		auto retItrans = itrans.visCompoundStmt(e.itrans);
		assert(!(retItrans & StmtResult.MayReturn));
		if(itrans !is this) {
			visMerge(itrans, e);
		}

		return retItrans;
	}

	void expectNoLoop(ast_exp.Expression e) {
		assert(!imported!"astopt".removeLoops, format("loop at %s:%s still in AST after loop lowering", e.loc.source ? e.loc.source.name : "?", e.loc.line));
	}

	StmtResult implStmt(ast_exp.WhileExp e) {
		expectNoLoop(e);
		expectConst(e.cond, "while condition");
		auto retBdy = visLoop(e.bdy, null, e.cond);
		if(ast_exp.isTrue(e.cond)) return StmtResult.Diverges;
		else retBdy |= StmtResult.MayPass;
		return retBdy;
	}

	StmtResult implStmt(ast_exp.DoWhileExp e) {
		expectNoLoop(e);
		expectConst(e.cond, "do-while condition");
		auto sc = e.bdy.blscope_;
		assert(sc.parent is nscope);

		MapX!(Id,ast_decl.Declaration) merged;
		auto sub = new Checker(sc, this);
		foreach(inner0; sc.splitVars) {
			auto id = inner0.getId;
			auto outer0 = inner0.splitFrom;
			assert(outer0.splitInto.length == 2);
			assert(outer0.splitInto[1] is inner0);
			assert(id !in merged, format("ERROR: Duplicate merged variable %s", id.str));
			merged[id] = outer0;
			getVar(outer0, false, "splitVars", e);
			sub.defineVar(inner0, "splitVars", e);
		}
		foreach(decl; sc.forgottenVarsOnEntry) {
			sub.getVar(decl, false, "forgottenVarsOnEntry", e);
		}
		StmtResult result = StmtResult.MayPass;
		foreach(stmt; e.bdy.s) {
			auto r = sub.visStmt(stmt);
			if(r & StmtResult.MayReturn) result |= StmtResult.MayReturn;
			if(!(r & StmtResult.MayPass)) return result & ~StmtResult.MayPass;
		}
		sub.visExpr(e.cond);

		Checker reset, exit;
		sub.visSplit(reset, e.reset.blscope_, exit, e.exitScope, e);
		auto r = reset.visCompoundStmt(e.reset);
		if(r & StmtResult.MayReturn) result |= StmtResult.MayReturn;
		if(r & StmtResult.MayPass) {
			sub.visMerge(reset, e);
			reset.checkEmpty();
			foreach(decl; sc.forgottenVars) {
				sub.getVar(decl, false, "forgottenVars", e);
			}
			foreach(inner1; sc.mergedVars) {
				auto id = inner1.getId;
				assert(id in merged, format("ERROR: Merged variable %s not split", id.str));
				auto outer1 = inner1.mergedInto;
				assert(outer1.mergedFrom.length == 2);
				assert(outer1.mergedFrom[1] is inner1);
				sub.getVar(inner1, false, "mergedVars", e); // (continues with the next iteration)
			}
			assert(merged.length == sc.mergedVars.length);
			sub.checkEmpty();
		}

		foreach(decl; e.exitScope.forgottenVarsOnEntry) {
			exit.getVar(decl, false, "forgottenVarsOnEntry", e);
		}
		foreach(decl; e.exitScope.forgottenVars) {
			exit.getVar(decl, false, "forgottenVars", e);
		}
		visMerge(exit, e);
		exit.checkEmpty();
		if(ast_exp.isTrue(e.cond)) return result & ~StmtResult.MayPass;
		return result;
	}

	StmtResult implStmt(ast_exp.RepeatExp e) {
		expectNoLoop(e);
		expectConst(e.num, "repeat count");
		visExpr(e.num);
		auto retBdy = visLoop(e.bdy, null);
		if(!ast_exp.isPositive(e.num)) retBdy |= StmtResult.MayPass;
		return retBdy;
	}

	StmtResult implStmt(ast_exp.ForExp e) {
		expectNoLoop(e);
		assert(!e.pattern, "for loop pattern still in AST");
		if(auto range=e.aggr.range) {
			expectConst(range.left, "for-left");
			visExpr(range.left);
			if(range.step) {
				expectConst(range.step, "for-step");
				visExpr(range.step);
			}
			expectConst(range.right, "for-right");
			visExpr(range.right);
		} else {
			assert(0, "invalid for loop aggregate");
		}
		auto retBdy = visLoop(e.bdy, e.loopVar);
		return retBdy | StmtResult.MayPass;
	}

	StmtResult visLoop(ast_exp.CompoundExp bdy, ast_exp.Declaration loopVar, ast_exp.Expression condition = null) { // (result: loop body definitely returns)
		auto sc = bdy.blscope_;
		assert(sc.parent is nscope);

		MapX!(Id,ast_decl.Declaration) merged;

		auto sub = new Checker(sc, this);
		if(loopVar) {
			sub.vars[loopVar.getId] = loopVar;
		}

		foreach(inner0; sc.splitVars) {
			auto id = inner0.getId;
			auto outer0 = inner0.splitFrom;
			assert(outer0.splitInto.length == 2);
			assert(outer0.splitInto[1] is inner0);
			auto outer1 = outer0.splitInto[0];
			assert(id !in merged, format("ERROR: Duplicate merged variable %s", id.str));
			merged[id] = outer0;
			getVar(outer0, false, "splitVars", bdy);
			sub.defineVar(inner0, "splitVars", bdy);
		}

		if(condition) {
			sub.visExpr(condition); // TODO: treat `while cond { ... }` like `if cond { do { ... } until cond; }` instead.
		}

		StmtResult r = sub.visCompoundStmt(bdy);
		bool returns = !(r & StmtResult.MayPass);

		if(returns) {
			foreach(inner0; sc.splitVars) {
				auto outer0 = inner0.splitFrom;
				assert(!!outer0 && outer0.splitInto.length==2);
				auto inner1 = outer0.splitInto[0];
				assert(!!inner1);
				auto outer1 = inner1.mergedInto;
				assert(!!outer1);
				defineVar(outer0, "mergedVars", bdy);
			}
			if(condition) visExitCondition(condition); // (the evaluation that exits the loop)
			return r;
		}

		foreach(inner1; sc.mergedVars) {
			auto id = inner1.getId;
			auto outer0 = merged[id];
			auto outer1 = inner1.mergedInto;
			assert(outer1.mergedFrom.length == 2);
			// assert(outer1.mergedFrom[0] is outer0);
			assert(outer1.mergedFrom[1] is inner1);
			sub.getVar(inner1, false, "mergedVars", bdy);
			defineVar(outer1, "mergedVars", bdy);
		}
		assert(merged.length == sc.mergedVars.length);

		if(condition) {
			visExitCondition(condition); // TODO: treat `while cond { ... }` like `if cond { do { ... } until cond; }` instead.
		}

		return r;
	}

	void visExitCondition(ast_exp.Expression condition) {
		visExpr(condition);
		foreach(x; condition.subexpressions) if(auto oe = cast(ast_exp.OpenExp) x) if(oe.declares) // (the witnesses of opened values are locals of the body)
			foreach(w; oe.witnesses) if(w.scope_ !is nscope) if(auto p = vars.getPtr(w.getId)) *p = null;
	}

	StmtResult implStmt(ast_exp.BinaryExp!(Tok!":=") e){
		auto lhs = e.e1;
		auto rhs = e.e2;
		if(auto idx = cast(ast_exp.IndexExp)rhs) {
			if(idx.byRef) {
				auto id = ast_sem.getIdFromIndex(idx);
				assert(id && id.meaning && id.meaning.scope_ is nscope);
			}
		}
		visExpr(rhs);
		foreach(w; e.witnesses) {
			defineVar(w, "witness of union", e);
		}
		if(e.isSwap) {
			assert(!!ast_low.getSwapLowering(e, nscope));
			foreach(r; e.replacements) {
				assert(r.previous && r.new_);
				getVar(r.previous, false, "consumed variable for swap", e);
				defineVar(r.new_, "new variable after swap", e);
			}
		}
		visLhs(lhs);
		if(ast_ty.isEmpty(e.type)) return StmtResult.Diverges;
		return StmtResult.MayPass;
	}

	void visLhs(ast_exp.Expression e) {
		// expectMoved(e, "definition LHS");
		visType(e.type);
		return ast_exp.dispatchExp!((auto ref e) => this.implLhs(e))(e);
	}

	void implLhs(ast_exp.LetExp e) {
		assert(e.isForward(false), format("LHS let expression %s is not from supported subset at %s", e, e.loc));
		auto prevStrictScope = strictScope;
		strictScope = false; // e.g. a && let x := 0 in x
		auto r = visStmt(e.s);
		assert(!(r & StmtResult.MayReturn), format("early-return from let statement not supported", e, e.loc));
		visExpr(e.e);
		strictScope = prevStrictScope;
	}

	void implLhs(ast_exp.Identifier e) {
		assert(!e.constLookup);
		auto var = e.meaning;
		assert(!!var, "LHS of assignment without declaration");
		assert(e.type == typeForDecl(var), format("LHS identifier type mismatch: [[ %s ]] on %s; type %s != decl type %s", e, e.loc, e.type, typeForDecl(var)));
		defineVar(var, "LHS", e);
	}

	void implLhs(ast_exp.TupleExp e) {
		foreach(ei; e.e) {
			visLhs(ei);
		}
	}

	void implLhs(ast_exp.CatExp e) {
		import ast.reverse: knownLength;
		auto l1 = knownLength(e.e1, false);
		auto l2 = knownLength(e.e2, false);
		if(cast(ast_ty.ArrayTy) e.type) {
			assert(l1 || l2);
		} else if(!ast_ty.isEmpty(e.type)) {
			assert(cast(ast_ty.TupleTy) e.type || cast(ast_ty.VectorTy) e.type);
			assert(l1 && l2);
		}
		expectMoved(ast_sem.unwrap(e.e1), "concat LHS");
		expectMoved(ast_sem.unwrap(e.e2), "concat RHS");
		visLhs(ast_sem.unwrap(e.e1));
		visLhs(ast_sem.unwrap(e.e2));
	}

	void implLhs(ast_exp.CallExp e) {
		assert(!e.isClassical_);
		assert(!e.newFunctionVar);
		visCall(e, true);
	}

	void implLhs(ast_exp.TypeAnnotationExp e) {
		visLhs(e.e);
		visExpr(e.t);
		visType(e.type);
		// (the assigned value is converted from the annotated type, a reversed call can also classicalize it)
		auto to = e.e.type;
		if(cast(ast_exp.CallExp) ast_sem.unwrap(e.e))
			if(auto qto = to.getQuantum()) to = qto;
		expectConvertible(e, e.type, to, e.annotationType);
	}

	void implLhs(ast_exp.IndexExp e) {
		ast_exp.IndexExp[] inner;
		for(auto sube = cast(ast_exp.IndexExp) e.e; sube; sube = cast(ast_exp.IndexExp) sube.e) inner ~= sube;
		foreach_reverse(sube; inner) visExpr(sube.a); // (evaluated before `e.a`)
		visExpr(e.a);
		auto expectedType = ast_sem.indexType(e.e.type, e.a);
		assert(e.type == expectedType, format("index type mismatch: %s has type %s, indexed with %s results in %s instead of %s at %s", e.e, e.e.type, e.a, expectedType, e.type, e.loc));
		while(true) {
			auto sube = cast(ast_exp.IndexExp) e.e;
			if(sube) {
				e = sube;
				continue;
			}
			break;
		}
		auto sube = cast(ast_exp.Identifier) e.e;
		assert(!!sube, format("TODO: LHS index expression [[ %s ]] on %s bottom not identifier", e, e.loc));
		auto decl = sube.meaning;
		assert(sube.type == typeForDecl(decl), format("LHS indexed identifier type mismatch: [[ %s ]] on %s; type %s != decl type %s", e, e.loc, sube.type, typeForDecl(decl)));
		if(decl.getId !in vars || vars[decl.getId] is null) {
			defineVar(decl, "LHS", e);
		} else {
			getVar(decl, true, "LHS", e);
		}
	}

	void implLhs(ast_exp.SliceExp e) { // (the write-back of a replaced slice, see `ast.semantic_.buildIndexReplacements`, also of a component, e.g., `x[i][l..r]`)
		ast_exp.IndexExp[] inner;
		for(auto sube = cast(ast_exp.IndexExp) e.e; sube; sube = cast(ast_exp.IndexExp) sube.e) inner ~= sube;
		foreach_reverse(sube; inner) visExpr(sube.a); // (evaluated before the bounds)
		visExpr(e.l);
		visExpr(e.r);
		auto expectedType = ast_sem.sliceType(e.e.type, e);
		assert(e.type == expectedType, format("slice type mismatch: %s has type %s, sliced with %s..%s results in %s instead of %s at %s", e.e, e.e.type, e.l, e.r, expectedType, e.type, e.loc));
		foreach(sube; inner) {
			auto expectedItemType = ast_sem.indexType(sube.e.type, sube.a);
			assert(sube.type == expectedItemType, format("index type mismatch: %s has type %s, indexed with %s results in %s instead of %s at %s", sube.e, sube.e.type, sube.a, expectedItemType, sube.type, sube.loc));
		}
		auto sube = inner.length ? cast(ast_exp.Identifier) inner[$-1].e : cast(ast_exp.Identifier) e.e;
		assert(!!sube, format("TODO: LHS slice expression [[ %s ]] on %s bottom not identifier", e, e.loc));
		auto decl = sube.meaning;
		assert(sube.type == typeForDecl(decl), format("LHS sliced identifier type mismatch: [[ %s ]] on %s; type %s != decl type %s", e, e.loc, sube.type, typeForDecl(decl)));
		if(decl.getId !in vars || vars[decl.getId] is null) {
			defineVar(decl, "LHS", e);
		} else {
			getVar(decl, true, "LHS", e);
		}
	}

	void implLhs(ast_exp.Expression e) {
		assert(0, format("TODO: Unsupported LHS type %s: %s", typeid(e).name, e));
	}

	static foreach(op;assignOps)
	StmtResult implStmt(ast_exp.BinaryExp!(Tok!(op.aop)) e) {
		static immutable string binop = op.binop;
		static if(binop != binopCat) {
			if(auto ns = lowerStmt(e)) return visStmt(ns);
		}

		visExpr(e.e2);
		static if(op.aop == binopAssign) foreach(w; e.witnesses) {
			defineVar(w, "witness of union", e);
		}

		auto lhs = cast(ast_exp.Identifier) e.e1;
		if(lhs) {
			auto decl = lhs.meaning;
			assert(!!decl, "assignment LHS Identifier without declaration");
			auto declType = ast_sem.typeForDecl(decl);
			assert(lhs.type == declType, format("LHS type %s != decl type %s", lhs.type, declType));
			getVar(decl, false, "LHS", e);
			strictScope = false;
			defineVar(decl, "assignment LHS", e);
			strictScope = true;
		} else {
			visExpr(e.e1);
			strictScope = false;
			visLhs(e.e1);
			strictScope = true;
		}
		foreach(r; e.replacements) {
			assert(r.previous && r.new_);
			getVar(r.previous, false, "consumed variable for assignment", e);
			defineVar(r.new_, "new variable after assignment", e);
		}
		return StmtResult.MayPass;
	}

	StmtResult implStmt(T)(T e) if(ast_exp.isOneOf!(T,ast_exp.exprStmKinds)) {
		expectConst(e, "expression statement");
		visExpr(e);
		if(ast_ty.isEmpty(e.type)) return StmtResult.Diverges;
		return StmtResult.MayPass;
	}

	void implExpr(ast_exp.Identifier e) {
		// assert(!!e.scope_, format("%s %s",e,e.loc)); // TODO

		switch(ast_sem.isBuiltIn(e)) {
			case ast_sem.BuiltIn.none:
				break;
			default:
				return;
		}

		if(auto init=e.getInitializer()) {
			visExprOnce(init);
			if(!e.constLookup&&!e.implicitDup&&e.meaning&&vars.get(e.meaning.getId,null) is e.meaning)
				getVar(e.meaning,false,"identifier",e); // (e.g., a type that is returned)
			return;
		}

		auto decl = e.meaning;
		if(!decl) return; // TODO
		if(inType) decl = currentSplit(decl);
		// assert(e.type is decl.vtype, format("Different types: %s != %s", e.type, decl.vtype));
		return getVar(decl, e.constLookup||e.implicitDup, "identifier", e);
	}

	ast_decl.Declaration currentSplit(ast_decl.Declaration decl) { // TODO: get rid of this (the types that mention a variable are not updated when it is split, e.g., the type of a variable declared before)
		for(bool found = true; found;){
			found = false;
			foreach(d; decl.splitInto) if(nscope.isNestedIn(d.scope_)) { decl = d; found = true; break; }
		}
		return decl;
	}

	void implExpr(ast_exp.LetExp e) {
		auto prevStrictScope = strictScope;
		strictScope = false; // e.g. a && let x := 0 in x
		scope(exit) strictScope = prevStrictScope;
		if(!e.s.blscope_ || e.s.blscope_.parent !is nscope && !cast(ast_scope.TypeScope)e.s.blscope_) {
			// scope-free `let` expression, e.g. within a type used in a different scope
			auto sub = new Checker(e.s.blscope_ ? e.s.blscope_ : nscope, this); // (nested statements are checked against the `let`'s own scope)
			sub.strictScope = false;
			sub.scopeFree = true;
			StmtResult r = StmtResult.MayPass;
			foreach(stmt; e.s.s) {
				StmtResult sr = sub.visStmt(stmt);
				assert(!(sr & StmtResult.MayReturn), format("early-return from let statement not supported", e, e.loc));
				if(!(sr & StmtResult.MayPass)) { r = sr; break; }
			}
			if(r & StmtResult.MayPass) sub.visExpr(e.e);
			return;
		}
		// scoped `let` expression: the scope either belongs to the surrounding
		// checker, or is a TypeScope (a self-contained scope carried by a type
		// produced by substitution; see ast.substitute.transitionToType)
		Checker sub;
		visSplit(sub, e.s.blscope_, e);
		foreach(decl; e.s.blscope_.forgottenVarsOnEntry) {
			sub.getVar(decl, false, "forgottenVarsOnEntry (let)", e);
		}
		StmtResult r = StmtResult.MayPass;
		foreach(stmt; e.s.s) {
			StmtResult sr = sub.visStmt(stmt);
			assert(!(sr & StmtResult.MayReturn), "early return in let expression");
			if(!(sr & StmtResult.MayPass)) { r = sr; break; }
		}
		if(r & StmtResult.MayPass) {
			sub.visExpr(e.e);
			if(e.constLookup) {
				sub.expectConst(e.e, "let");
			} else {
				sub.expectMoved(e.e, "let");
			}
			foreach(decl; e.s.blscope_.forgottenVars) {
				sub.getVar(decl, false, "forgottenVars (let)", e);
			}
			visMerge(sub, e);
			if(inType || cast(ast_scope.TypeScope)e.s.blscope_) sub.forgetClassical(); // (the trailing expression of a `let` expression within a type may be the result of an evaluation, which can drop uses of classical variables)
			sub.checkEmpty();
		}
	}

	void implExpr(ast_exp.LambdaExp e) {
		checkFunction(e.fd);
		getFunc(e.fd, e.fd.capturedDecls, false, e); // (consumed captures are consumed also if the closure is borrowed, e.g., `(λ()⇒move(x))()`)
	}

	void implExpr(ast_exp.VectorForExp e) {
		// like an application of the (const-capturing) element function to the aggregate
		auto fd = e.fd;
		assert(!!fd, format("vector comprehension not analyzed: << %s >> on %s", e, e.loc));
		auto ft = cast(ast_ty.ProductTy) ast_sem.typeForDecl(fd);
		assert(!!ft, format("vector comprehension element function has no type: << %s >> on %s", e, e.loc));
		assert(ft.captureAnnotation <= ast_ty.CaptureAnnotation.const_, format("vector comprehension element function has moved captures: << %s >> on %s", e, e.loc));
		checkFunction(fd);
		getFunc(fd, fd.capturedDecls, false, e); // (consumed classical captures, e.g., `[move(x)+i for i in [0..3)]`)
		if(auto range = e.fe.aggr.isRange) {
			expectConst(range.left, "vector comprehension range bound");
			visExpr(range.left);
			if(range.step) {
				expectConst(range.step, "vector comprehension range step");
				visExpr(range.step);
			}
			expectConst(range.right, "vector comprehension range bound");
			visExpr(range.right);
		} else {
			auto cnt = e.fe.aggr.isContainer();
			assert(!!cnt);
			assert(!cnt.e.constLookup || !ast_ty.hasQuantumComponent(cnt.e.type), "vector comprehension aggregate must be moved"); // (as for indexing, e.g., an argument that is substituted into the type of a parameter, `∏[τ→σ for τ in τs]`)
			visExpr(cnt.e);
		}
	}

	void implExpr(ast_exp.SliceExp e) {
		if(auto comp = e.componentCapture) if(holdsComponent(comp)) { // (read from the context, see `ast.semantic_.captureComponent`)
			getVar(comp, true, "component capture", e);
			assert(e.type == typeForDecl(comp), format("component capture type mismatch: %s has type %s, captured as %s at %s", e, e.type, typeForDecl(comp), e.loc));
			return;
		}
		bool isLifted = e.constLookup;
		expectConst(e.l, "slice-left-index");
		expectConst(e.r, "slice-right-index");
		assert(e.e.constLookup || !ast_ty.hasQuantumComponent(e.e.type), "TODO: non-lifted slicing"); // (a classical value can be consumed by each use, e.g., an argument that is substituted into a return type, see `Identifier.substituteImpl`)
		visExpr(e.e);
		visExpr(e.l);
		visExpr(e.r);
	}

	private static bool anyCase(ast_exp.Expression type, scope bool delegate(ast_exp.Expression) holds) { // (for one of the types that a conditional type stands for, as the facts of its use decide, e.g., `!ℕ^2` for `y[0]` with `y:if x then !ℕ else !ℕ^2` in the `else` branch of `if x`, see `ast.expression.conditionalType`)
		type = ast_exp.withTypeVariableValues(type);
		auto ite = ast_exp.conditionalType(type);
		if(!ite) return holds(type);
		return anyCase(ast_exp.branchType(ite, true), holds) || anyCase(ast_exp.branchType(ite, false), holds);
	}
	void implExpr(ast_exp.IndexExp e) {
		if(auto comp = e.componentCapture) if(holdsComponent(comp)) { // (as for a slice)
			getVar(comp, true, "component capture", e);
			auto expected = typeForDecl(comp);
			if(auto i = e.componentIndex) {
				expectConst(i, "index");
				visExpr(i);
				expected = ast_sem.indexType(expected, i);
			}
			assert(e.type == expected, format("component capture type mismatch: %s has type %s, captured as %s at %s", e, e.type, expected, e.loc));
			return;
		}
		bool isLifted = e.constLookup;
		expectConst(e.a, "index");
		assert(e.e.constLookup || !ast_ty.hasQuantumComponent(e.e.type), "TODO: non-lifted indexing"); // (as for slicing)
		visExpr(e.e);
		visExpr(e.a);
		auto expectedType = ast_ty.isEmpty(e.e.type) ? ast_ty.bottom : ast_sem.indexType(e.e.type, e.a); // (indexing an aggregate that diverges)
		if(e.isClassical_ && expectedType) expectedType = ast_ty.getClassicalTy(expectedType);
		assert(e.type == expectedType || anyCase(e.e.type, (ast_exp.Expression type) => e.type == ast_sem.indexType(type, e.a)), format("index type mismatch: %s has type %s, indexed with %s results in %s instead of %s at %s", e.e, e.e.type, e.a, expectedType, e.type, e.loc));
	}

	void getFunc(ast_decl.FunctionDef fd, ast_decl.Declaration[] capturedDecls, bool isBorrow, ast_exp.Expression causeExpr, ast_exp.Identifier[] recaptures = null) {
		assert(fd.sstate == ast_exp.SemState.completed);
		foreach(i, decl; capturedDecls) {
			if(auto comps = ast_sem.heldComponents(fd, fd.capturedDecls[i])) { // (the context holds them instead, see `ast.semantic_.captureComponent`)
				foreach(comp; comps) {
					if(holdsComponent(comp)) getVar(comp, true, "component capture", causeExpr);
					else visExpr(comp.access); // (computed by the function of the aggregate)
				}
				continue;
			}
			auto ty = typeForDecl(decl);
			bool keep = isBorrow || !fd.isConsumedCapture(fd.capturedDecls[i]);
			if(recaptures && !recaptures[i].constLookup) keep = recaptures[i].implicitDup; // (see `ast.scope_.CapturingScope.addCapture`)
			if(inType) decl = currentSplit(decl); // (e.g., a closure in the return type of a function, substituted at a call)
			getVar(decl, keep, "capture", causeExpr);
		}
	}

	void implExpr(ast_exp.ForgetExp e) {
		expectMoved(e.var, "forgotten variable");
		visExpr(e.var); // (before the value, as in the frontend and in hqir.d)
		if(e.val) {
			expectConst(e.val, "forget RHS");
			visExpr(e.val);
		}
	}

	void implExpr(ast_exp.LiteralExp e) {
	}

	void implExpr(ast_exp.TypeAnnotationExp e) {
		visExpr(e.e);
		visExpr(e.t);
		visType(e.type);
		expectConvertible(e.e, e.type, e.annotationType);
	}

	void implExpr(ast_exp.FieldExp e) {
		assert(e.f.name == "length", format("TODO: field %s", e.f.name));
		visExpr(e.e);
	}

	void implExpr(ast_exp.OpenExp e) {
		visExpr(e.e);
		if(e.declares) foreach(w; e.witnesses) {
			auto owner = this;
			while(owner.scopeFree && owner.parent && (w.scope_ !is owner.nscope || owner.parent.nscope is owner.nscope)) owner = owner.parent; // (e.g., a `let` that forgets variables after their last uses)
			auto strict = owner.strictScope;
			owner.strictScope = strict && w.scope_ is owner.nscope; // (not for the evaluation of the condition of a `while` loop when it exits the loop, which the scope of the body declares)
			owner.defineVar(w, "witness of opened value", e);
			owner.strictScope = strict;
		}
		visType(e.type);
	}

	static ast_exp.Expression splitType(ast_decl.Declaration split) { // (the versions at the exit of a `do`-`while` loop that its type mentions stand for the versions they split from: the analysis cuts their derivations after the loop, see `ast.declaration.Declaration.cutDerivation`)
		auto type = typeForDecl(split);
		if(!type) return type;
		MapSX!(Id, ast_exp.Expression) subst;
		MapSX!(Id, ast_decl.Declaration) meanings;
		SetX!Id ambiguous; // (different versions of the same name are not distinguished by substitution)
		foreach(id; ast_ty.freeIdentifiers(type)) {
			if(auto m = meanings.get(id.id, null)) { if(m !is id.meaning) ambiguous.insert(id.id); }
			else meanings[id.id] = id.meaning;
		}
		foreach(id; ast_ty.freeIdentifiers(type)) {
			auto d = id.meaning;
			if(!d || id.id in ambiguous || !d.loopExitSplit || !d.splitFrom || d.splitFrom.getId != id.id) continue;
			auto nid = new ast_exp.Identifier(id.id);
			nid.meaning = d.splitFrom;
			nid.scope_ = id.scope_;
			nid.loc = id.loc;
			nid.type = id.type;
			nid.constLookup = true;
			nid.setSemCompleted();
			subst[id.id] = nid;
		}
		return subst.length ? type.substitute(subst) : type;
	}

	void visSplit(ref Checker ifTrue, ast_scope.NestedScope scTrue, ref Checker ifFalse, ast_scope.NestedScope scFalse, ast_exp.Expression cause) {
		// TypeScopes are self-contained scopes carried by types (see
		// ast.substitute.transitionToType); they have no parent in this scope
		assert(scTrue.parent is nscope || cast(ast_scope.TypeScope)scTrue);
		assert(scFalse.parent is nscope || cast(ast_scope.TypeScope)scFalse);
		ifTrue = new Checker(scTrue, this);
		ifFalse = new Checker(scFalse, this);

		struct Triple {
			ast_decl.Declaration outer, dTrue, dFalse;
		}
		static bool continuesOther(ast_scope.NestedScope sc) { auto bs = cast(ast_scope.BlockScope) sc; return bs && bs.returningBeforeContinuation; } // (a branch that aborts, where the code after the conditional continues the other one, which may split variables that it only reads: it uses the outer versions, see `hqir.ScopeWriter.genSplit`)
		IdMap!Triple splitVars;
		foreach(decl; scTrue.splitVars) {
			assert(decl.scope_ is scTrue);
			auto outer = decl.splitFrom;
			assert(outer.scope_ is nscope);
			splitVars[outer.getId] = Triple(outer, decl, null);
		}
		Id[] onlyFalse;
		foreach(decl; scFalse.splitVars) {
			assert(decl.scope_ is scFalse);
			auto name = decl.splitFrom.getId;
			Triple* t = splitVars.getPtr(name);
			if(!t && continuesOther(scTrue)) {
				assert(decl.splitFrom.scope_ is nscope);
				splitVars[name] = Triple(decl.splitFrom, null, decl);
				onlyFalse ~= name;
				continue;
			}
			assert(t, format("ERROR: Split variable %s missing in if-true", name.str));
			assert(decl.splitFrom is t.outer, format("ERROR: Split variable %s splitFrom scope mismatch", name.str));
			t.dFalse = decl;
		}

		void split(Id name) {
			Triple* t = splitVars.getPtr(name);
			assert(t.dFalse || continuesOther(scFalse), format("ERROR: Split variable %s missing in if-false", name));
			auto vTrue = t.dTrue;
			auto vFalse = t.dFalse;
			auto vtype = ast_sem.typeForDecl(t.outer);
			assert(!vTrue || splitType(vTrue) == vtype, format("ERROR: Split variable %s changed type in if-true", name));
			assert(!vFalse || splitType(vFalse) == vtype, format("ERROR: Split variable %s changed type in if-false", name));
			getVar(t.outer, false, "splitVars", cause);
			void define(Checker c, ast_decl.Declaration d, string causeType) {
				if(d) return c.defineVar(d, causeType, cause);
				auto strict = c.strictScope;
				c.strictScope = false;
				c.defineVar(t.outer, causeType, cause);
				c.strictScope = strict;
			}
			define(ifTrue, vTrue, "splitVars-if-true");
			define(ifFalse, vFalse, "splitVars-if-false");
		}
		foreach(decl; scTrue.splitVars) split(decl.splitFrom.getId);
		foreach(name; onlyFalse) split(name);
	}

	void visMerge(Checker ifTrue, Checker ifFalse, ast_exp.Expression cause) {
		auto scTrue = ifTrue.nscope;
		auto scFalse = ifFalse.nscope;
		assert(scTrue.parent is nscope || cast(ast_scope.TypeScope)scTrue);
		assert(scFalse.parent is nscope || cast(ast_scope.TypeScope)scFalse);

		struct Triple {
			ast_decl.Declaration outer, dTrue, dFalse;
		}
		IdMap!Triple mergedVars;
		foreach(decl; scTrue.mergedVars) {
			mergedVars[decl.mergedInto.getId] = Triple(decl.mergedInto, decl, null);
		}
		foreach(decl; scFalse.mergedVars) {
			auto name = decl.mergedInto.getId;
			auto t = mergedVars.getPtr(name);
			assert(t, format("ERROR: Merged variable %s missing in if-true", name));
			assert(decl.mergedInto is t.outer, format("ERROR: Merged variable %s mergedInto mismatch", name));
			t.dFalse = decl;
		}

		if(auto bs = cast(ast_scope.BlockScope) scTrue) foreach(w; bs.mergeWitnesses) defineVar(w[0], "merge witness", cause); // (see `ast.scope_.Scope.mergeWitnesses`)
		foreach(decl; scTrue.mergedVars) {
			auto name = decl.mergedInto.getId;
			auto t = mergedVars.getPtr(name);
			assert(t.dFalse, format("ERROR: Merged variable %s missing in if-false", name));
			auto outer = t.outer;
			ifTrue.getVar(t.dTrue, false, "mergedVars-if-true", cause);
			ifFalse.getVar(t.dFalse, false, "mergedVars-if-false", cause);
			defineVar(outer, "mergedVars", cause);
		}

		foreach(decl; scTrue.mergedVars) {
			visType(typeForDecl(decl.mergedInto));
		}
	}

	void visSplit(ref Checker nested, ast_scope.NestedScope scNested, ast_exp.Expression cause) {
		assert(scNested is nscope || scNested.parent is nscope || cast(ast_scope.TypeScope)scNested);
		nested = new Checker(scNested, this);

		foreach(vNested; scNested.splitVars) {
			assert(vNested.scope_ is scNested);
			auto outer = vNested.splitFrom;
			auto name = outer.getId;
			assert(outer.scope_ is nscope);
			auto vtype = ast_sem.typeForDecl(outer);
			assert(typeForDecl(vNested) == vtype, format("ERROR: Split variable %s changed type in nested scope", name));
			getVar(outer, false, "splitVars", cause);
			nested.defineVar(vNested, "splitVars-nested", cause);
		}
	}

	void visMerge(Checker nested, ast_exp.Expression cause) {
		auto scNested = nested.nscope;
		if(auto bs = cast(ast_scope.BlockScope) scNested) foreach(w; bs.mergeWitnesses) defineVar(w[0], "merge witness", cause); // (see `ast.scope_.Scope.mergeWitnesses`)

		foreach(vNested; scNested.mergedVars) {
			auto outer = vNested.mergedInto;
			nested.getVar(vNested, false, "mergedVars-nested", cause);
			defineVar(outer, "mergedVars", cause);
		}

		// Make sure the merged types are evaluated in the outer scope.
		// (only after all merged variables are defined: dependent types
		// may reference sibling merged variables)
		foreach(decl; scNested.mergedVars) {
			visType(typeForDecl(decl.mergedInto));
		}
	}

	void implExpr(ast_exp.IteExp e) {
		expectConst(e.cond, "if-condition");
		assert(ast_ty.isNumericTy(e.cond.type) == ast_ty.NumericType.Bool || ast_ty.isEmpty(e.cond.type));
		visExpr(e.cond);

		bool scopedBranch(ast_exp.CompoundExp branch) {
			// the scope either belongs to the surrounding checker, or is a
			// TypeScope (a self-contained scope carried by a type produced by
			// substitution; see ast.substitute.transitionToType)
			return branch.blscope_ && (branch.blscope_.parent is nscope || cast(ast_scope.TypeScope)branch.blscope_);
		}
		if(!scopedBranch(e.then) || !scopedBranch(e.othw)) {
			// scope-free `if` expression, e.g. within a type used in a different scope
			visExpr(e.then.s[0]);
			visExpr(e.othw.s[0]);
			return;
		}

		Checker ifTrue, ifFalse;
		visSplit(ifTrue, e.then.blscope_, ifFalse, e.othw.blscope_, e);

		visType(e.type);
		bool passTrue = ifTrue.visCompoundValue(e.then, "if-true", e.constLookup);
		bool passFalse = ifFalse.visCompoundValue(e.othw, "if-false", e.constLookup);

		if(!passTrue) assert(!ifTrue.nscope.mergedVars);
		if(!passFalse) assert(!ifFalse.nscope.mergedVars);
		if(passTrue && passFalse) visMerge(ifTrue, ifFalse, e); // (as for `if` statements, e.g., the versions of a `once` function that the branches call, which is spent after them)
		else if(passTrue) visMerge(ifTrue, e);
		else if(passFalse) visMerge(ifFalse, e);
		if(passTrue) ifTrue.checkEmpty(); // (as for `if` statements, a branch that diverges need not consume its variables)
		if(passFalse) ifFalse.checkEmpty();
	}

	void implExpr(ast_exp.AssertExp e) {
		expectConst(e.e, "assert condition");
		visExpr(e.e);
	}

	void implExpr(ast_exp.TupleExp e) {
		foreach(ei; e.e) {
			visExpr(ei);
		}
	}

	void implExpr(ast_exp.VectorExp e) {
		foreach(ei; e.e) {
			visExpr(ei);
		}
	}

	void implExpr(ast_exp.CallExp e) {
		assert(!e.isClassical_ || ast_ty.isType(e), format("TODO: isClassical_ call on non-type << %s >> on %s", e, e.loc));
		visCall(e, false);
	}

	void implExpr(ast_exp.ClassicalTy e) {
		assert(ast_ty.isType(e));
		visExpr(e.inner);
	}

	void implExpr(ast_exp.TupleTy e) {
		assert(ast_ty.isTypeTy(e.type) || ast_ty.isQNumericTy(e.type));
		foreach(run; e.runs) {
			assert(ast_ty.isTypeTy(run.type.type) || ast_ty.isQNumericTy(run.type.type));
			visExpr(run.type);
		}
	}

	void implExpr(ast_exp.VectorTy e) {
		assert(ast_ty.isTypeTy(e.type) || ast_ty.isQNumericTy(e.type));
		assert(ast_ty.isTypeTy(e.next.type) || ast_ty.isQNumericTy(e.next.type));
		visExpr(e.next);
		assert(ast_ty.isSubtype(e.num.type, ast_ty.ℕt()));
		visExpr(e.num);
	}

	void implExpr(ast_exp.ArrayTy e) {
		assert(ast_ty.isTypeTy(e.type) || ast_ty.isQNumericTy(e.type));
		assert(ast_ty.isTypeTy(e.next.type) || ast_ty.isQNumericTy(e.next.type));
		visExpr(e.next);
	}

	void implExpr(ast_ty.VariadicTy e) {
		visExpr(e.next);
	}

	void implExpr(ast_exp.TypeTy e) {}
	void implExpr(ast_exp.QNumericTy e) {}
	void implExpr(ast_exp.BottomTy e) {}
	void implExpr(ast_exp.NumericTy e) {}
	void implExpr(ast_exp.StringTy e) {}

	void implExpr(ast_ty.ProductTy e) {
		visType(e.dom);
		auto sc = new Checker(nscope, this);
		sc.strictScope = false;
		foreach(i, p; e.params) {
			if(p.name) sc.defineVar(p, "product type parameter", p.name);
		}
		sc.strictScope = true;
		sc.visType(e.cod);
	}

	void implExpr(ast_ty.UnionTy e) {
		visType(e.dom);
		auto sc = new Checker(nscope, this);
		sc.strictScope = false;
		foreach(p; e.params) {
			if(p.name) sc.defineVar(p, "union type parameter", p.name);
		}
		sc.strictScope = true;
		sc.visType(e.cod);
	}

	void visCall(ast_exp.CallExp callExpr, bool isReversed) {
		ast_exp.Expression targetExpr = callExpr.e, argExpr = callExpr.arg;
		if(auto targetId = cast(ast_exp.Identifier) targetExpr) {
			switch(ast_sem.isBuiltIn(targetId)) {
				case ast_sem.BuiltIn.none:
					break;
				case ast_sem.BuiltIn.query:
					return;
				case ast_sem.BuiltIn.show:
					expectConst(argExpr, "__show argument");
					visExpr(argExpr);
					return;
				case ast_sem.BuiltIn.qabort,ast_sem.BuiltIn.dummy:
					assert(ast_ty.isQuantum(callExpr.type));
					return;
				default:
					assert(0, format("TODO: call to built-in %s: << %s >>", targetExpr.loc, targetExpr));
			}
		}

		auto callTy = cast(ast_ty.ProductTy) targetExpr.type;
		assert(!!callTy, format("ERROR: call target not a ProductTy on %s: << %s >>", targetExpr.loc, targetExpr));

		if(callTy.captureAnnotation == ast_ty.CaptureAnnotation.moved || callTy.captureAnnotation == ast_ty.CaptureAnnotation.once) {
			expectMoved(targetExpr, "quantum call target");
			assert(!isReversed||ast_ty.isClassical(callTy), format("ERROR: Reversed moved call on %s: << %s >>", targetExpr.loc, targetExpr));
		} else {
			expectConst(targetExpr, "call target");
		}
		if(callTy.captureAnnotation == ast_ty.CaptureAnnotation.once) {
			assert(!!callExpr.newFunctionVar == !!cast(ast_exp.Identifier)targetExpr);
		}


		if(!callExpr.argumentsFirst) visExpr(targetExpr);
		scope(success) if(callExpr.argumentsFirst) visExpr(targetExpr); // (see `ast.semantic_.readsOpenedWitnesses`)
		if(callExpr.newFunctionVar) {
			assert(callTy.captureAnnotation == ast_ty.CaptureAnnotation.once, format("ERROR: call target not a `once` function on %s: << %s >>", targetExpr.loc, targetExpr));
			auto newTy = ast_sem.typeForDecl(callExpr.newFunctionVar), expectedTy = callTy.setCaptureAnnotation(ast_ty.CaptureAnnotation.spent);
			assert(newTy == expectedTy, format("ERROR: unexpected type change between `once` to `spent` function: << %s >> << %s >>", newTy, expectedTy));
			auto owner = this;
			while(!owner.vars.getPtr(callExpr.newFunctionVar.getId) && owner.scopeFree) owner = owner.parent;
			owner.defineVar(callExpr.newFunctionVar, "`spent` function definition", callExpr);
		}

		if(!isReversed && ast_ty.isEmpty(argExpr.type)) {
			// the argument diverges, so the function is not called
			auto args = [argExpr];
			if(auto argTuple = cast(ast_exp.TupleExp) argExpr) args = argTuple.e;
			foreach(arg; args) if(arg.constLookup) visExpr(arg); // (may borrow variables consumed by other arguments)
			foreach(arg; args) if(!arg.constLookup) visExpr(arg);
			return;
		}

		bool isTuple;
		ast_exp.Expression[] paramTypes;
		ast_exp.Expression[] argVals;
		if(auto argTuple = cast(ast_exp.TupleExp) argExpr) {
			isTuple = true;
			argVals = argTuple.e;
			if(auto tdom = cast(ast_ty.TupleTy) callTy.dom) {
				paramTypes = tdom.types;
			} else if(auto vdom = cast(ast_ty.VectorTy) callTy.dom) {
				paramTypes = vdom.next.repeat(argVals.length).array;
			} else if(auto adom = cast(ast_ty.ArrayTy) callTy.dom) {
				paramTypes = adom.next.repeat(argVals.length).array;
			} else {
				isTuple = false;
			}
		}
		if(!isTuple) {
			argVals = [argExpr];
			paramTypes = [callTy.dom];
		}

		size_t n = paramTypes.length;
		assert(argVals.length == n);

		bool[] isConstForReverse = callTy.isConstForReverse().array;
		if(isTuple && !callTy.isTuple) {
			assert(isConstForReverse.length == 1);
			isConstForReverse = isConstForReverse[0].repeat(n).array;
		} else if(!isTuple && callTy.isTuple) {
			isConstForReverse = [isConstForReverse.length?isConstForReverse.all!(c => c):callTy.isSquare];
			// assert(isConstForReverse[0] || !isReversed, "TODO: reverse with all-const arguments");
		}
		assert(isConstForReverse.length == n);

		if(!isReversed) {
			auto argVisited=new bool[n];
			size_t[] convertedLast;
			void visArg(size_t i) {
				argVisited[i]=true;
				auto arg = argVals[i];
				auto pTy = paramTypes[i];
				if(!isConstForReverse[i]) {
					expectMoved(arg, "argument");
				} else if(ast_ty.hasQuantumComponent(pTy)) {
					expectConst(arg, "argument");
				}
				visExpr(arg);
				bool readsLater = false;
				if(callExpr.argumentsFirst) foreach(j; 0..n) if(!argVisited[j] && ast_sem.readsOpenedWitnesses(pTy, argVals[j])) readsLater = true;
				if(readsLater) convertedLast ~= i; // (after the arguments that declare the witnesses which the type of the parameter mentions, as in the code generator)
				else expectConvertible(arg, pTy, ast_exp.TypeAnnotationType.annotation);
			}
			SetX!(ast_decl.Declaration) moved;
			foreach(i; 0..n)
				foreach(id; ast_ty.evaluatedIdentifiers(argVals[i]))
					if(id.meaning&&!id.constLookup&&!id.implicitDup)
						moved.insert(id.meaning);
			// arguments that only borrow may refer to variables consumed by other
			// arguments; check those first, while the variables are still available
			// TODO: can we simplify this? (e.g., make explicit temporaries or evaluate `const` before `moved` in general)
			foreach(i; 0..n) {
				bool aliases=false,consumes=false;
				foreach(id; ast_ty.evaluatedIdentifiers(argVals[i]))
					if(id.meaning){
						if((id.constLookup||id.implicitDup)&&id.meaning in moved)
							aliases=true;
						else if(!id.constLookup&&!id.implicitDup)
							consumes=true;
					}
				if(aliases&&!consumes) visArg(i);
			}
			foreach(i; 0..n) if(!argVisited[i]) visArg(i);
			foreach(i; convertedLast) expectConvertible(argVals[i], paramTypes[i], ast_exp.TypeAnnotationType.annotation);
			return;
		}

		foreach(i, arg; argVals) {
			auto pTy = paramTypes[i];
			if(!isConstForReverse[i]) {
				expectMoved(arg, "reversed argument");
				assert(!ast_ty.hasClassicalComponent(pTy), "reversed non-const classical parameter");
			} else if(ast_ty.hasQuantumComponent(pTy)) {
				expectConst(arg, "non-reversed argument");
			}
			if(isConstForReverse[i]) {
				visExpr(arg);
			}
		}
		foreach(i, arg; argVals) {
			if(!isConstForReverse[i]) {
				visLhs(arg);
			}
		}
	}

	void implExpr(ast_exp.BinaryExp!(Tok!binopCat) e) {
		if(e.constLookup) {
			expectConst(e.e1, "concat LHS");
			expectConst(e.e2, "concat RHS");
		} else {
			expectMoved(e.e1, "concat LHS");
			expectMoved(e.e2, "concat RHS");
		}
		// if(visLoweredExpr(e)) return;
		visExpr(e.e1);
		visExpr(e.e2);
	}

	static foreach(op;binops ~ cmpops ~ boolops)
	void implExpr(ast_exp.BinaryExp!(Tok!op) e) {
		expectConst(e.e1, "BinaryExp!\""~op~"\" LHS");
		expectConst(e.e2, "BinaryExp!\""~op~"\" RHS");
		import std.algorithm : canFind;
		if(visLoweredExpr(e)) return;
		visExpr(e.e1);
		if(boolops.canFind(op)){
			if(ast_sem.definitelyReturns(e.e2))
				return;
		}
		visExpr(e.e2);
	}

	static foreach(op;unops)
	void implExpr(ast_exp.UnaryExp!(Tok!op) e) {
		expectConst(e.e, "UnaryExp!\""~op~"\" argument");
		if(visLoweredExpr(e)) return;
		visExpr(e.e);
	}

	bool holdsComponent(ast_decl.ComponentCaptureDecl comp) { // (as in hqir.d)
		for(auto cur = this; cur; cur = cur.parent)
			if(auto p = cur.vars.getPtr(comp.getId)) return *p is comp;
		return false;
	}

	void defineVar(ast_decl.Declaration d, string causeType, ast_exp.Expression causeExpr) {
		auto id = d.getId;
		assert(!strictScope || d.scope_ is nscope, format("ERROR: Variable %s defined in wrong scope: %s on %s << %s >>", id.str, causeType, causeExpr.loc, causeExpr));
		auto p = vars.getPtr(id);
		if(p && *p) {
			// Allow classical redefinition in assignment LHS
			assert(!strictScope && !ast_ty.hasQuantumComponent(typeForDecl(d)), format("ERROR: Variable %s already defined: %s on %s << %s >>", id.str, causeType, causeExpr.loc, causeExpr));
		}
		vars[id] = d;
	}

	void getVar(ast_decl.Declaration decl, bool isBorrow, string causeType, ast_exp.Expression causeExpr) {
		if(cast(ast_decl.DatDecl) decl) {
			// assert(isBorrow, "moved DatDecl");
			return;
		}

		auto id = decl.getId;
		auto fd = cast(ast_decl.FunctionDef) decl;
		auto vd = cast(ast_decl.VarDecl) decl;
		assert(fd || vd, format("TODO: Unsupported declaration type %s: %s on %s << %s >>", typeid(decl).name, causeType, causeExpr.loc, causeExpr));
		assert(!vd || isBorrow || !vd.isPinned, format("ERROR: Consuming pinned variable %s: %s on %s << %s >>", id, causeType, causeExpr.loc, causeExpr));
		assert(isBorrow || !decl.splitInto.any!(d=>nscope.isNestedIn(d.scope_)), format("ERROR: variable access %s does not refer to maximally split version: %s on %s << %s >>", id, causeType, causeExpr.loc, causeExpr)); // (a `const` use may refer to the version before a split into this scope, as in the code generator, e.g., in a copy of a type, `dup(N)` in `ceil(log₂(dup(N))) coerce !ℕ` for `n[N]` after `def n[N:!ℕ]⇒ceil(log₂(N)) coerce !ℕ;`)

		if(fd && (!fd.scope_.getFunction() || nscope.isNestedIn(fd.fscope_))) {
			auto capturedDecls = fd.capturedDecls;
			ast_exp.Identifier[] recaptures;
			if(auto lookup = cast(ast_exp.Identifier)causeExpr) {
				if(lookup.recaptures) {
					assert(lookup.recaptures.length == capturedDecls.length, format("ERROR: number of captures does not match for function %s, looked up at %s, captures %s, recaptured as %s", fd.getName, lookup.loc, capturedDecls, lookup.recaptures));
					capturedDecls = lookup.recaptures.map!(id => id.meaning).array;
					recaptures = lookup.recaptures;
				}
			}
			getFunc(fd, capturedDecls, isBorrow, causeExpr, recaptures);
			return;
		}

		ast_decl.Declaration v;

		if(!isBorrow) {
			auto cur = this;
			auto p = vars.getPtr(id);
			while(!p && cur.scopeFree) {
				// scope-free checkers (e.g. for `let` expressions in types) share variables with their parents
				cur = cur.parent;
				assert(cur, format("ERROR: Variable %s undefined: %s on %s << %s >>", id.str, causeType, causeExpr.loc, causeExpr));
				p = cur.vars.getPtr(id);
			}
			assert(p, format("ERROR: Variable %s %s: %s on %s << %s >>", id.str, parent && id in parent.vars ? "not split from parent scope" : "undefined", causeType, causeExpr.loc, causeExpr));
			v = *p;
			*p = null;
		} else {
			auto cur = this;
			auto p = vars.getPtr(id);
			while(!p) {
				cur = cur.parent;
				assert(cur, format("ERROR: Variable %s undefined: %s on %s << %s >>", id.str, causeType, causeExpr.loc, causeExpr));
				p = cur.vars.getPtr(id);
			}
			v = *p;
		}
		assert(v, format("ERROR: Variable %s use-after-consume: %s on %s << %s >>", id.str, causeType, causeExpr.loc, causeExpr));
		// assert(v is decl, format("Declaration mismatch: expected to consume << %s >> on %s, got << %s >> on %s", decl, decl.loc, v, v.loc));
	}

	void expectConst(ast_exp.Expression e, string why) {
		if(e.constLookup) return;
		if(!ast_ty.hasQuantumComponent(e.type)) return;
		assert(0, format("ERROR: Expected const %s on %s: << %s >>", why, e.loc, e));
	}

	void expectMoved(ast_exp.Expression e, string why) {
		if(!e.constLookup) return;
		if(!ast_ty.hasQuantumComponent(e.type)) return;
		assert(0, format("ERROR: Expected moved %s on %s: << %s >>", why, e.loc, e));
	}

	void expectConvertible(ast_exp.Expression e, ast_exp.Expression ty, ast_ty.TypeAnnotationType annotationType, ast_scope.Scope facts = null) {
		expectConvertible(e, e.type, ty, annotationType, facts);
	}

	void expectConvertible(ast_exp.Expression e, ast_exp.Expression from, ast_exp.Expression to, ast_ty.TypeAnnotationType annotationType, ast_scope.Scope facts = null) { // (`facts`: the scope whose facts the conversion may need, e.g., the branch of `if n=0` for a value of type `𝔹^1` that a function with the result type `𝔹^(n+1)` returns)
		import ast.conversion;
		auto stated = from is e.type ? ast_ty.statedType(e) : null; // (the type that the program states for `e`, as the analysis)
		auto conv = typeExplicitConversion!true(from, to, annotationType, stated);
		if(!conv && facts) conv = typeExplicitConversion!true(from, ast_sem.rescope(to, facts), annotationType, stated);
		// check witness generation
		assert(conv, format("ERROR: Expected %s of type %s to be convertible to type %s", e, from, to));
		visConv(conv);
	}

	void visConv(ast_conv.Conversion conv) {
		visType(conv.from);
		visType(conv.to);
		if(auto c = cast(ast_conv.TransitiveConversion)conv) {
			visConv(c.a);
			visConv(c.b);
		} else if(auto c = cast(ast_conv.UnionPackConversion)conv) {
			auto prevInType = inType;
			inType = true; // (the witness comes from a type, which can mention a variable that a branch splits later, see `currentSplit`)
			visExpr(c.witness);
			inType = prevInType;
			visConv(c.payload);
		} else if(auto c = cast(ast_conv.UnionUnpackConversion)conv) {
			auto sc = new Checker(nscope, this);
			sc.strictScope = false;
			foreach(p; c.relabeled.params) {
				if(p.name) sc.defineVar(p, "union type parameter", p.name);
			}
			sc.strictScope = true;
			sc.visConv(c.payload);
		} else if(auto c = cast(ast_conv.ConditionalConversion)conv) {
			auto prevInType = inType;
			inType = true; // (as for the witness of a union)
			visExpr(c.cond);
			inType = prevInType;
			foreach(sub; c.cases) if(sub) visConv(sub);
		} else if(auto c = cast(ast_conv.TupleConversion)conv) {
			foreach(sub; c.elements) {
				visConv(sub);
			}
		} else if(auto c = cast(ast_conv.VectorConversion)conv) {
			visConv(c.next);
		} else if(auto c = cast(ast_conv.ArrayConversion)conv) {
			visConv(c.next);
		} else if(auto c = cast(ast_conv.FunctionConversion)conv) {
			visConv(c.dom);
			auto to = cast(ast_ty.ProductTy) c.to;
			auto sc = new Checker(nscope, this);
			sc.strictScope = false;
			foreach(p; to.params) {
				if(p.name && p.isConst) sc.defineVar(p, "product type parameter", p.name);
			}
			sc.strictScope = true;
			sc.visConv(c.cod);
		}
	}

	Checker parent;
	ast_scope.NestedScope nscope;
	IdMap!(ast_decl.Declaration) vars;
	bool strictScope = true;
	bool scopeFree = false;
	bool inType = false;
	MapX!(void*,Unit) checked;
	MapX!(void*,Unit) entryValues; // (see visCondForget)
}

void checkFunction(ast_decl.FunctionDef fd) {
	assert(fd.sstate == ast_exp.SemState.completed);
	auto outerFactsOnly = ast_scope.BlockScope.outerFactsOnly;
	ast_scope.BlockScope.outerFactsOnly = true;
	scope(exit) ast_scope.BlockScope.outerFactsOnly = outerFactsOnly;
	auto sc = new Checker(fd.fscope_, null);

	foreach(decl; ast_sem.contextDecls(fd)) { // (with the component captures that the context holds instead of their aggregates, see `ast.semantic_.captureComponent`)
		if(cast(ast_decl.ComponentCaptureDecl) decl || !fd.isConsumedCapture(decl)) sc.strictScope = false;
		sc.defineVar(sc.nscope.getSplit(decl), "capture", decl.name);
		sc.strictScope = true;
	}
	foreach(decl; fd.params) {
		sc.visExpr(decl.dtype);
		sc.visExpr(decl.vtype);
		sc.defineVar(decl, "param", decl.name);
	}
	if(fd.rret) sc.visType(fd.rret);
	sc.visType(fd.ret); // (it can mention a variable that a branch splits after the definition, e.g., in the type of a moved capture, see `currentSplit`)
	if(fd.body_) {
		StmtResult r = sc.visStmt(fd.body_);
		assert(!(r & StmtResult.MayPass), format("ERROR: Function doesn't definitely return: << %s >>", fd));
	}
}
