// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

// Lowering of loops to recursive functions (`--remove-loops`):
//  - `sliceLoop`: lowers a loop with loop-carried lifted state into a main loop and loops that recompute the lifted state
//    (each lowered into a recursive function)
//  - `splitLoop`: splits a loop into several loops, such that loop-carried lifted state can be lowered
//    into `qfree` recursive functions (with logs communicating values between the loops; used where `sliceLoop` is not)
//  - `lowerLoop`: lowers a single loop into a recursive function
//  - early-return elimination: prepares functions whose loops contain `return` statements for `lowerLoop`
module ast.looplowering;
import astopt;

import std.array,std.algorithm,std.range,std.exception;
import std.format, std.conv, util.tuple:Q=Tuple,q=tuple;
import ast.lexer,ast.scope_,ast.expression,ast.type,ast.conversion;
import ast.declaration,ast.error,util;
import ast.semantic_;
import ast.substitute:updateLambdaDefinition,updateLambdaDefinitions;

// Conservative check that evaluating `e` cannot fail (e.g., an `assert` or out-of-bounds access) or diverge.
// Only such code may be removed, or executed where the original program would not execute it.
bool cannotFail(Expression e){ return cannotFailImpl(e,false); }
private bool cannotFailImpl(Expression e,bool forgetsHold){ // (`forgetsHold`: the forgets with values hold, see `inverseCannotFail`)
	bool ok=true;
	// calls in definition targets are reversed: e.g., `dup(a):=z` checks that `z` equals `a`, which may fail
	SetX!CallExp targetCalls;
	visitStm(e,(Expression x){
		if(auto de=cast(DefineExp)x) visitStm(de.e1,(Expression y){ if(auto ce=cast(CallExp)y) targetCalls.insert(ce); });
	});
	visitStm(e,(Expression x){
		if(!ok) return;
		if(auto ce=cast(CallExp)x){
			if(ce.isSquare) return;
			Expression f=ce.e;
			while(auto sq=cast(CallExp)f){
				if(!sq.isSquare) break;
				f=sq.e;
			}
			auto id=cast(Identifier)f;
			auto fd=id?cast(FunctionDef)id.meaning:null;
			if(!fd){ ok=false; return; }
			if(ce in targetCalls){ // only reversed unitary primitives cannot fail
				auto prim=isPrimitive(fd);
				if(!prim||!util.among(prim,"H","X","Y","Z","rX","rY","rZ")) ok=false;
				return;
			}
			if(auto prim=isPrimitive(fd)){
				if(!util.among(prim,"dup","M","H","X","Y","Z","P","rX","rY","rZ")) ok=false;
			}else{
				// (the prelude's `dup` and `measure` are curried: the called function is the one returned by the outer
				// definition, which the parser marks `artificial` without a value)
				import ast.modules:isInPrelude;
				if(!(isInPrelude(fd)&&fd.attributes.getPtr(Id.s!"artificial")&&util.among(fd.getName,"dup","measure","rotZ"))) ok=false;
			}
		}else if(cast(IndexExp)x||cast(SliceExp)x||cast(DivExp)x||cast(IDivExp)x||cast(ModExp)x||cast(PowExp)x
			||cast(AssertExp)x||isLoopStatement(x)||cast(ReturnExp)x){
			ok=false;
		}else if(auto tae=cast(TypeAnnotationExp)x){
			if(tae.annotationType==TypeAnnotationType.coercion) ok=false;
		}else if(auto fe=cast(ForgetExp)x){
			// an explicit value may be correct only on some basis states (e.g., where a guarding condition holds)
			if(fe.val&&!forgetsHold) ok=false;
		}else static if(language==silq) if(auto we=cast(WithExp)x){
			if(!inverseCannotFail(we)) ok=false;
		}
	});
	return ok;
}
static if(language==silq)
bool inverseCannotFail(WithExp we){ // (the inverse of the transformation checks with its forgets that what the transformation computed is unchanged, which it is if the body changes no variable that the transformation mentions, unlike, e.g., `0:𝔹⊕=1`, which is `with { t:=0:𝔹; } do { t⊕=1; }`; also for a copy without the inverse)
	SetX!Id changed;
	void add(Expression s){
		foreach(n;loopChangedNames(s)) changed.insert(n);
		visitStm(s,(Expression x){ if(auto nwe=cast(WithExp)x) if(nwe.itrans) add(nwe.itrans); }); // (e.g., the inverse that writes a component back)
	}
	add(we.bdy);
	bool mentioned=false;
	foreach(s;only(we.trans,we.itrans)) visitStm(s,(Expression x){
		if(auto id=cast(Identifier)x) if((id.meaning&&id.meaning.name?id.meaning.name.id:id.id) in changed) mentioned=true;
	});
	return !mentioned&&(!we.itrans||cannotFailImpl(we.itrans,true));
}
void visitStm(Expression e,scope void delegate(Expression) dg){
	if(!e) return;
	dg(e);
	if(auto fd=cast(FunctionDef)e){
		foreach(decl;fd.capturedDecls) foreach(id;fd.captures[decl]) visitStm(id,dg);
		return;
	}
	if(auto fe=cast(ForExp)e){
		if(auto r=fe.aggr.isRange){
			visitStm(r.left,dg);
			visitStm(r.step,dg);
			visitStm(r.right,dg);
		}else if(auto c=fe.aggr.isContainer) visitStm(c.e,dg);
		visitStm(fe.bdy,dg);
		return;
	}
	foreach(c;e.components) visitStm(c,dg);
}
void visitStmSkip(Expression e,scope bool delegate(Expression) dg){
	if(!e) return;
	if(!dg(e)) return;
	if(auto fd=cast(FunctionDef)e){
		foreach(decl;fd.capturedDecls) foreach(id;fd.captures[decl]) visitStmSkip(id,dg);
		return;
	}
	if(auto fe=cast(ForExp)e){
		if(auto r=fe.aggr.isRange){
			visitStmSkip(r.left,dg);
			visitStmSkip(r.step,dg);
			visitStmSkip(r.right,dg);
		}else if(auto c=fe.aggr.isContainer) visitStmSkip(c.e,dg);
		visitStmSkip(fe.bdy,dg);
		return;
	}
	foreach(c;e.components) visitStmSkip(c,dg);
}
private void walkCond(Expression e,bool cond,scope void delegate(Expression,bool) dg){
	if(!e) return;
	dg(e,cond);
	if(auto fd=cast(FunctionDef)e){
		foreach(decl;fd.capturedDecls) foreach(id;fd.captures[decl]) walkCond(id,cond,dg);
		return;
	}
	if(auto le=cast(LambdaExp)e){
		foreach(decl;le.fd.capturedDecls) foreach(id;le.fd.captures[decl]) walkCond(id,cond,dg);
		return;
	}
	if(auto ite=cast(IteExp)e){
		walkCond(ite.cond,cond,dg);
		walkCond(ite.then,true,dg);
		walkCond(ite.othw,true,dg);
		return;
	}
	if(auto fe=cast(ForExp)e){
		if(auto r=fe.aggr.isRange){
			walkCond(r.left,cond,dg);
			walkCond(r.step,cond,dg);
			walkCond(r.right,cond,dg);
		}else if(auto c=fe.aggr.isContainer) walkCond(c.e,cond,dg);
		walkCond(fe.bdy,true,dg);
		return;
	}
	if(isLoopStatement(e)){ // (`for` loops are handled above)
		foreach(c;e.components) walkCond(c,true,dg);
		return;
	}
	if(auto le=cast(ALogicExp)e){
		walkCond(le.e1,cond,dg);
		walkCond(le.e2,true,dg);
		return;
	}
	foreach(c;e.components) walkCond(c,cond,dg);
}
static if(language==silq) private void coerceKnownLengths(Expression x,Expression c){ // (`c`: the copy of `x` in a part of a loop: if `x` is a call with vectors whose lengths are those of the parameters only by the facts there, e.g., `len2(y)` in the branch of `if y.length=2` with `def len2(const x:𝔹^2)`, the copy coerces them, as the part may not have the facts, e.g., where it reads the value of the condition from a log; also where the inferred arguments need the facts, e.g., `y coerce 𝔹^((n₍₁₎ sub 1)+1)` for `tl(y)` in the branch of `if y.length>0` with `def tl[m:!ℕ](y:𝔹^(m+1))`, where the opening of `y` names its length `n₍₁₎`)
	auto ce=cast(CallExp)x,cc=cast(CallExp)c;
	if(!ce||!cc||ce.isSquare||cc.isSquare||!ce.arg||!ce.e.type) return;
	auto ft=cast(ProductTy)ce.e.type;
	if(!ft||ft.isSquare) return;
	auto tpl=cast(TupleExp)ce.arg,ctpl=cast(TupleExp)cc.arg;
	auto separate=ft.isTuple&&tpl&&ctpl&&tpl.length==ft.nargs&&ctpl.length==tpl.length;
	if(ft.isTuple&&!separate) return;
	auto args=separate?tpl.e:[ce.arg],copies=separate?ctpl.e.dup:[cc.arg];
	auto sq=cast(CallExp)ce.e,csq=cast(CallExp)cc.e;
	if(sq&&!sq.isSquare) sq=null;
	if(csq&&!csq.isSquare) csq=null; // (otherwise, the copy keeps the square-bracket arguments)
	auto generic=sq&&sq.e.type?cast(ProductTy)sq.e.type:null;
	auto gft=generic?cast(ProductTy)generic.cod:null; // (with the parameters of the square brackets)
	auto gtpl=generic&&generic.isTuple?cast(TupleExp)sq.arg:null,cgtpl=generic&&generic.isTuple&&csq?cast(TupleExp)csq.arg:null;
	static bool needsFact(Expression e){ return e.subexpressions.any!(x=>cast(SubExp)x&&x.type==ℕt(true)); } // (e.g., `n₍₁₎-1` for `m`, a natural number by `y.length>0`)
	if(!gft||!ce.inferredArguments||gft.nargs!=ft.nargs||generic.isTuple&&(!gtpl||csq&&!cgtpl)) gft=null;
	auto byFacts=gft&&needsFact(sq.arg);
	VectorTy paramTy(ProductTy type,size_t i){
		if(!type) return null;
		Expression r=type.dom;
		if(separate) r=type.argTy(i);
		return cast(VectorTy)r;
	}
	Expression lengthOf(Declaration witness,size_t i){ // (of the copy of the argument whose length is `witness`, for the type of the `i`-th one)
		foreach(j,a;args){
			auto vt=a.type?cast(VectorTy)a.type:null;
			auto id=vt?cast(Identifier)vt.num:null;
			if(!id||id.meaning !is witness) continue;
			auto oe=cast(OpenExp)copies[j];
			if(!oe||!oe.openedArray||oe.openedUnion||oe.witnessNames.length!=1){
				oe=new OpenExp(copies[j]);
				oe.loc=copies[j].loc;
				oe.declares=oe.openedArray=true;
				oe.witnessNames=[freshName()];
				copies[j]=oe;
			}
			auto tae=cast(TypeAnnotationExp)oe.e;
			if(!tae){ // (so that it opens an array in all iterations, e.g., also for the type `!𝔹 × !ℕ` before the loop)
				tae=new TypeAnnotationExp(oe.e,arrayTy(vt.next).copy(),TypeAnnotationType.annotation);
				tae.loc=oe.loc;
				oe.e=tae;
			}
			Expression r=null;
			if(j<=i) r=new Identifier(oe.witnessNames[0]); // (evaluated before)
			else if(auto variable=cast(Identifier)tae.e){
				r=new FieldExp(new Identifier(variable.id),new Identifier(Id.s!"length"));
				oe.relates=true;
			}
			if(!r) continue;
			r.loc=oe.loc;
			return r;
		}
		return null;
	}
	auto types=new Expression[](args.length); // (that the copies are coerced to)
	foreach(i,a;args){
		auto at=a.type?cast(VectorTy)a.type:null,vt=paramTy(ft,i),gvt=paramTy(gft,i);
		if(!at||!vt||!gft&&at.num.asIntegerConstant()||at.next.freeIdentifiers.any!(id=>true)) continue;
		if(!gvt&&!vt.num.asIntegerConstant()) continue; // (the square-bracket arguments of the program mention the length maybe, e.g., `split[2,y.length-2](y)`, or they are the types of the arguments, e.g., for `measure(y)`)
		if(sameByArithmetic(knownForm(at.num,null),knownForm(vt.num,null))&&!(byFacts&&gvt&&!cast(Identifier)gvt.num&&gvt.num.freeIdentifiers.any!(id=>generic.names.canFind(id.id)))) continue;
		auto available=true;
		Expression.CopyArgs cargs;
		cargs.mapExp=(Expression e,ref Expression.CopyArgs cargs){
			auto id=cast(Identifier)e;
			if(!id) return null;
			auto k=gvt?generic.names.countUntil(id.id):-1;
			if(k>=0&&csq) return (cgtpl?cgtpl.e[k]:csq.arg).copy();
			if(k>=0) return (gtpl?gtpl.e[k]:sq.arg).copy(cargs);
			auto r=id.meaning?lengthOf(id.meaning,i):null;
			if(!r) available=false;
			return r;
		};
		auto type=vectorTy(at.next,gvt?gvt.num:vt.num).copy(cargs);
		if(available) types[i]=type;
	}
	if(!types.any!(x=>!!x)) return;
	foreach(i,type;types) if(type){
		auto r=new TypeAnnotationExp(copies[i],type,TypeAnnotationType.coercion);
		r.loc=copies[i].loc;
		copies[i]=r;
	}
	if(separate) ctpl.e=copies;
	else cc.arg=copies[0];
}
static if(language==silq) bool readsArrayLength(Expression x){ // (`x` is the length of a value that has no length in its type, which has the type of a union in the copies of a loop maybe, whose uses open it separately, e.g., `y.length` in `dup[𝔹^(y.length sub 1)](y[1..y.length])`)
	auto fe=cast(FieldExp)x;
	return fe&&!fe.f.meaning&&fe.f.name=="length"&&fe.e.type&&(cast(ArrayTy)fe.e.type||cast(UnionTy)fe.e.type);
}
static if(language==silq) private bool isWitness(Declaration d){ return isUnionWitness(d)||cast(Parameter)d&&d.getName.canFind("₍"); } // (also the parameter of the function of an enclosing loop that stands for one)
static if(language==silq) private bool mentionsUnions(Expression arguments){ return arguments.freeIdentifiers.any!(id=>id.meaning&&isWitness(id.meaning))||arguments.subexpressions.any!(x=>cast(UnionTy)x||readsArrayLength(x)); } // (inferred square-bracket arguments that the copies of a loop infer again, see `cp` in `sliceLoop`: witnesses of unions, and unions, which the first iterations may not give the arguments either, e.g., `dup[⋃[t:!ℕ^2]. 𝔹^t[0]](q)` where the merge of the first iteration gives `q` the type `𝔹[]` and later iterations start with a union that a nested `do`-`while` loop packs, see `statementSemanticImpl(DoWhileExp)`)
private void walkShallow(Expression e,scope void delegate(Expression) dg){
	if(!e) return;
	dg(e);
	if(cast(FunctionDef)e||cast(LambdaExp)e) return;
	if(auto tae=cast(TypeAnnotationExp)e){
		walkShallow(tae.e,dg);
		return;
	}
	if(auto ce=cast(CallExp)e) if(ce.isSquare){
		walkShallow(ce.e,dg);
		return;
	}
	if(auto fe=cast(ForExp)e){
		if(auto r=fe.aggr.isRange){
			walkShallow(r.left,dg);
			walkShallow(r.step,dg);
			walkShallow(r.right,dg);
		}else if(auto c=fe.aggr.isContainer) walkShallow(c.e,dg);
		walkShallow(fe.bdy,dg);
		return;
	}
	foreach(c;e.components) walkShallow(c,dg);
}
private Id varName(Identifier id){
	return id.meaning&&id.meaning.name?id.meaning.name.id:id.id;
}
private Expression componentRoot(Expression e){ // (the aggregate of a component, e.g., `x` for `x[i][j]` and `x[l..r]`)
	for(;;){
		if(auto ie=cast(IndexExp)e) e=ie.e;
		else if(auto sl=cast(SliceExp)e) e=sl.e;
		else return e;
	}
}
private bool sameDeps(ref Dependency a,ref Dependency b){
	if(a.dependencies.length!=b.dependencies.length) return false;
	foreach(x;a.dependencies) if(x !in b.dependencies) return false;
	return true;
}

// Whether a lifted copy of the loop-carried variable `decl` with dependencies `dep` could not be forgotten after the loop,
// as its (transitive) dependencies are changed by the loop
private bool dependsTransitivelyOnLoopState(ref FixedPointIterState state,Scope sc,ref SetX!Declaration loopState,Declaration decl,Dependency dep){
	SetX!Declaration visited;
	Declaration[] todo;
	foreach(d;dep.dependencies) todo~=d;
	while(todo.length){
		auto d=todo[$-1];
		todo=todo[0..$-1];
		if(d in visited) continue;
		visited.insert(d);
		if(d !is decl&&d in loopState) return true;
		auto dd=state.prevStateSnapshot.dependencyOf(d);
		if(dd.isTop){
			static if(language==silq){ // (it is still available if the code after the loop uses it, which then has to consume it, e.g., `t` for `w` in `t:=dup(a); w:=0:𝔹; for i in 0..k{ a:=H(a); w⊕=t; } if w{ b:=X(b); } return (a,b,t);`)
				import ast.semantic_:mentionedAfter;
				if(d.name&&mentionedAfter(d,sc,false)) continue;
			}
			// a dependency that was recomputable at the loop entry but is not after an iteration (as the loop consumes
			// one of its dependencies) could no longer be forgotten after the loop
			if(!state.origStateSnapshot.dependencyOf(d).isTop) return true;
			// a variable that could still be forgotten at its last use (before it became non-recomputable) may be
			// forgotten there, before the loop: it is not available after the loop unless it is consumed later
			if(auto lu=sc.lastUses.get(d,false)){
				for(;;){ // (the last use itself, not a split into a nested scope)
					while(lu.forwardTo) lu=lu.forwardTo;
					if(lu.kind!=imported!"ast.lastuse".LastUse.Kind.lazySplit) break;
					lu=lu.getSplitFrom();
				}
				if(lu.isConsumption()||!lu.dep.isTop) return true;
			}
			continue; // (not recomputable anyway, but available: the traversal ends here)
		}
		foreach(e;dd.dependencies) todo~=e;
	}
	return false;
}

private bool isLoopExit(Expression typeSource){ // (the assignment of the values that the function of a lowered loop returns for the variables that it passes as `const`, see `AssignExp.loopExit`)
	static if(language==silq) if(auto ae=cast(AssignExp)typeSource) return ae.loopExit;
	return false;
}
// (for diagnostics, and for redefinitions, the variables after a lowered loop are linked to those of the analysis of the loop itself, also through the loops that its lowering produces, e.g., the recomputations of loop slicing)
private void linkLoweredVariables(Scope sc,ref SymbolTable before){
	static if(language==silq) auto now=sc.lastUses.tick();
	foreach(id,d;sc.rnsymtab)
		if(auto vd=cast(VarDecl)d) if(auto od=cast(VarDecl)before.get(id,null))
			if(od !is vd&&(!vd.typeSource||isLoopExit(vd.typeSource))&&!od.isSemError()){
				vd.loweredFrom=od;
				static if(language==silq) vd.loweredAt=now;
			}
	foreach(id,d;before)
		if(auto dd=cast(DeadDecl)d) if(id !in sc.rnsymtab) sc.symtabInsert(dd); // (explains uses of a variable that the loop does not produce)
}
// whether a `return` or a statement that does not complete (e.g., `assert(false)`) can end an iteration of the loop with
// the body `bdy` for all basis states, i.e., it is not in a quantum conditional of the body that does not definitely return
// (the code after one is reachable for the other basis states)
private bool stopsEarly(CompoundExp bdy){
	bool r=false;
	visitStmSkip(bdy,(Expression y){
		if(r) return false;
		if(auto ite=cast(IteExp)y) if(ite.cond.type&&!ite.cond.type.isClassical()&&!definitelyReturns(ite)) return false;
		if(cast(ReturnExp)y||definitelyReturns(y)) r=true;
		return !r;
	});
	return r;
}
private bool whileStopsEarly(Expression e){ // (a `while` loop in `e`)
	bool r=false;
	visitStm(e,(Expression x){
		if(auto we=cast(WhileExp)x) if(!r&&stopsEarly(we.bdy)) r=true;
	});
	return r;
}
static if(language==silq)
private void restoreShadowedMeanings(T)(Expression e,T loop,ref FixedPointIterState state,Scope sc,SetX!Declaration paramSources=SetX!Declaration.init){ // (the copies of the analyzed code and types of `loop` that `e` analyzes, see `Identifier.copiedMeaning`, keep the meanings of their identifiers that are variables from before the loop, which the function of the lowered loop does not take as parameters, whose names denote other variables at the loop or which the code of the loop declares, e.g., of the type parameter `n` in the type argument `dup[𝔹^n](x)` that the analysis inferred for `dup(x)` with `x:𝔹^n` after `n:=1;`; outside of the function of a lowered loop, where `e` analyzes the copies in place of the loop, also those that the function in which the loop is captures, e.g., `n` in `f[n:!ℕ](x:𝔹^n)`, which are not mentions of the code, see `Scope.checkCaptureRedefinition`; the others are looked up by their names, as in the code of the loop)
	SetX!Id loopNames; // (an over-approximation of the names that the code of the loop declares)
	static if(is(T==ForExp)) loopNames.insert(loop.var.id);
	void declared(Expression z){ // (the variables that the left-hand side `z` of a definition declares, not the ones that it only reads, e.g., `f` in `f(x):=y`, whose meaning, a variable that the function of the loop captures, is looked up)
		if(auto id=cast(Identifier)z){ loopNames.insert(id.id); loopNames.insert(varName(id)); }
		else if(auto tae=cast(TypeAnnotationExp)z) declared(tae.e);
		else if(auto ce=cast(CallExp)z) declared(ce.arg);
		else if(auto tpl=cast(TupleExp)z) foreach(c;tpl.e) declared(c);
		else if(auto vec=cast(VectorExp)z) foreach(c;vec.e) declared(c);
		else if(auto cat=cast(CatExp)z){ declared(cat.e1); declared(cat.e2); }
		else visitStm(z,(Expression w){ if(auto id=cast(Identifier)w){ loopNames.insert(id.id); loopNames.insert(varName(id)); } });
	}
	void collect(Expression x){
		visitStm(x,(Expression y){
			if(auto de=cast(DefineExp)y) declared(de.e1);
			if(auto fe=cast(ForExp)y) loopNames.insert(fe.var.id);
		});
	}
	collect(loop.bdy);
	static if(is(T==WhileExp)||is(T==DoWhileExp)) collect(loop.cond);
	static if(is(T==DoWhileExp)) collect(loop.reset);
	Declaration atLoop(Id id,bool rnsym){ // (the variable of the name or the renamed identifier `id` before the loop)
		auto r=state.origStateSnapshot.entry(id,rnsym);
		if(!r) if(auto psc=sc.parentScope()) r=psc.lookup(mk!Identifier(loop.loc,id),rnsym,true,Lookup.probing,null);
		return r&&!cast(DeadDecl)r?r:null;
	}
	auto efd=sc.getFunction();
	bool inLoopAround(Declaration d){ // (whether the function in which the loop is is in the body of a loop within the scope of `d`)
		for(auto s=efd?efd.scope_:null;s&&s !is d.scope_;s=s.parentScope())
			if(auto bs=cast(BlockScope)s) if(bs.isLoopBody) return true;
		return false;
	}
	bool keepsImpl(Declaration d,bool inLoopFunction){
		if(!d.name||d.isToplevelDeclaration()) return false;
		if(inLoopFunction&&d.canonicalSource in paramSources) return false; // (a variable of the loop, which the function takes as a parameter of its name)
		if(atLoop(d.getId,true) !is d) return false; // (not a variable before the loop, e.g., one of its body, which the analysis of the copy declares again, or a version of a variable of the loop of another analysis, e.g., of an enclosing loop)
		for(auto pf=efd;pf;pf=pf.scope_?pf.scope_.getFunction():null) if(pf.lowersLoop&&d.canonicalSource in pf.loweredSources) return false; // (a variable that the function of an enclosing lowered loop takes as a parameter: its name denotes the version of that function, as in the code of the function, e.g., `d` after the `for` loop in `def f(const d:!ℕ){ do{ if d<1 { for i in 0..2 { if d<2 { return d; } } return d+2; } }while false; return 3; }`)
		if(efd&&d.scope_&&d.scope_.getFunction() !is efd&&(insideLoopBody(d.scope_)||inLoopAround(d))) return false; // (a variable of a loop around the function in which the loop is, or from outside of it, e.g., `i` of `for i in 1..5 { … λ(){ … repeat 2 { … x[i] … } … } … }`: the transformations of that loop analyze copies of the function, where the name denotes the variable of the copy)
		if(!inLoopFunction&&efd&&d.scope_&&d.scope_.getFunction() !is efd) return true;
		if(d.name.id in loopNames) return true;
		auto cur=atLoop(d.name.id,false);
		return !cur||cur.canonicalSource !is d.canonicalSource;
	}
	IdMapSX!(Declaration,bool)[2] known;
	bool keeps(Declaration d,bool inLoopFunction){
		if(auto k=known[inLoopFunction].getPtr(d)) return *k;
		return known[inLoopFunction][d]=keepsImpl(d,inLoopFunction);
	}
	void visit(Expression x,bool inLoopFunction){
		if(!x) return;
		if(auto id=cast(Identifier)x){
			auto d=id.copiedMeaning;
			if(!id.meaning&&d&&d.name&&(id.id==d.name.id||id.id==d.getId)&&keeps(d,inLoopFunction)){ // (not an identifier that the lowering renamed, which denotes the variable of its new name, e.g., `x` in `x:=x;` with a classical capture `x`, which `copyChangedCaptures` renames to the copy of `x` before the rest of a block that aborts)
				id.meaning=d;
				id.keepsMeaning=true;
			}
			return;
		}
		if(auto fd=cast(FunctionDef)x){
			inLoopFunction|=fd.lowersLoop;
			foreach(p;fd.params) visit(p.dtype,inLoopFunction);
			visit(fd.rret,inLoopFunction);
			visit(fd.body_,inLoopFunction);
			return;
		}
		if(auto le=cast(LambdaExp)x){ // (its components are only its captures: a copy of an analyzed lambda, e.g., in the value of a definition that the code after a `do`-`while` loop computes again, has the type arguments that the analysis inferred, e.g., `dup[𝔹^n](x)`, see `liftedExitDefinitions`; also the definition that the analysis copies again, e.g., for a lambda nested in another one)
			visit(le.fd,inLoopFunction);
			if(le.orig !is le.fd) visit(le.orig,inLoopFunction);
			return;
		}
		if(auto fe=cast(ForExp)x){
			if(auto r=fe.aggr.isRange){
				visit(r.left,inLoopFunction);
				visit(r.step,inLoopFunction);
				visit(r.right,inLoopFunction);
			}else if(auto c=fe.aggr.isContainer) visit(c.e,inLoopFunction);
			visit(fe.bdy,inLoopFunction);
			return;
		}
		if(cast(UnionTy)x||cast(ProductTy)x){ // (types without components, see `UnionTy.componentsImpl`: their free variables, e.g., `n` in the type argument `𝟙 →qfree 𝔹^n` of `dup(g)` for `g:=λ()qfree⇒dup(x)` with `x:𝔹^n` before `n:=2;`)
			x.freeIdentifiersImpl((Identifier id){ visit(id,inLoopFunction); return 0; });
			return;
		}
		foreach(c;x.components) visit(c,inLoopFunction);
	}
	visit(e,false);
}

private Expression defaultValue(Expression ty,Location loc){ // (a value of type `ty` for code that does not run, see `splitLoop` and `lowerLoopImpl`)
	if(!ty) return null;
	if(isQuantum(ty)&&!ty.isClassical()) return mk!CallExp(loc,mk!Identifier(loc,Id.s!"__dummy"),ty,false,false);
	if(auto vt=cast(VectorTy)ty){
		auto e=defaultValue(vt.next,loc);
		if(!e) return null;
		auto args=new TupleExp([vt.num.copy(),e]);
		args.loc=loc;
		auto r=mk!CallExp(loc,mk!Identifier(loc,Id.s!"vector"),args,false,false);
		return r;
	}
	if(auto tpl=ty.isTupleTy()){
		Expression[] es;
		foreach(j;0..tpl.length){
			auto e=defaultValue(tpl[j],loc);
			if(!e) return null;
			es~=e;
		}
		auto r=mk!TupleExp(loc,es);
		return r;
	}
	if(cast(ArrayTy)ty){
		auto r=new VectorExp([]);
		r.loc=loc;
		return mk!TypeAnnotationExp(loc,r,ty,TypeAnnotationType.annotation);
	}
	if(ty.isClassical()&&(isNumericTy(ty)!=NumericType.none||isFixedIntTy(ty))) return mk!TypeAnnotationExp(loc,LiteralExp.makeInteger(0),ty,TypeAnnotationType.annotation);
	return null;
}
Expression splitLoop(T)(T loop,ref FixedPointIterState state,Scope sc,ref StmFlags flags){
	static if(is(T==ForExp)){
		auto range=loop.aggr.isRange;
		if(!range||!loop.loopVar) return null;
	}
	if(loop.noSplit||whileStopsEarly(loop)) return null; // (the copies of a `while` loop evaluate its condition: they would run its iterations after the return, e.g., forever for `while true { …; return x; }` under quantum control from outside of the loop, or after a failing `assert`, e.g., for `while j<3 { if j>=1 { assert(false); } else { j+=1; } b:=X(b); }`)
	static if(language==silq) if(containsDoWhile(loop.bdy)) return null;
	static if(language==silq) auto wholeLogs=containsUnionConversion(loop.bdy);
	else enum wholeLogs=false;
	static if(language==silq) auto indexedInTypes=indexedInTypesOf(loop.bdy);
	bool isIndexedInTypes(Id u){ // (logged whole as well, see `indexedInTypesOf`)
		static if(language==silq) return u in indexedInTypes;
		else return false;
	}
	enum NONE=-3,LSH=-2,SHARED=-1;
	auto carried=state.prevStateSnapshot.loopParams(loop.bdy.blscope_,null,false,null);
	if(!carried[0].length) return null;
	SetX!Declaration loopState;
	foreach(q;carried[0]~carried[1]) loopState.insert(q[1]);
	// Versions of quantum variables: within a block, a variable that is defined several times at the top level
	// of the block gets fresh names for its intermediate values; its last definition in the loop body restores the name
	// (definitions in nested blocks are handled recursively: a conditional all of whose branches define the variable is a
	// definition, and other nested definitions update the current name in place). The partitioning below is by name: this allows values of
	// different classes to pass through the same variable within an iteration (e.g., with swaps). (No renaming is needed
	// to keep intermediate values alive: a quantum variable cannot be redefined before it is consumed.)
	IdMapSX!(Expression,Id) versionOf;
	Id vname(Identifier id){
		if(auto v=versionOf.getPtr(id)) return *v;
		return varName(id);
	}
	{
		// (loop-carried and loop-local variables)
		Id[] candidates;
		SetX!Id seen;
		void candidate(Id n){
			if(n in seen) return;
			seen.insert(n);
			candidates~=n;
		}
		foreach(p;carried[0]~carried[1]){
			auto ty=typeForDecl(p[1]);
			if(ty&&!ty.isClassical()) candidate(p[1].name.id);
		}
		visitStm(loop.bdy,(Expression y){
			if(auto de=cast(DefineExp)y) visitStm(de.e1,(Expression z){
				if(auto id=cast(Identifier)z) if(!id.constLookup&&id.type&&!id.type.isClassical()) candidate(varName(id));
			});
		});
		foreach(x;candidates){
			IdMapX!(Expression,Id) vers;
			bool isX(Expression e){
				auto id=cast(Identifier)e;
				return id&&varName(id)==x;
			}
			static if(language==silq){ // (not a variable of the condition of a quantum conditional whose branches redefine it: the analysis lets them redefine the variables of the condition, whose versions of other names would only consume them, e.g., `c` for `if ¬c { c:=X(c); } else { c:=X(c); }`, or for `c:=(λ()⇒X(c))();` in `if b&&c { … }`)
				bool conditionRedefined=false;
				visitStm(loop.bdy,(Expression y){
					auto ite=cast(IteExp)y;
					if(!ite||!ite.cond.type||ite.cond.type.isClassical()) return;
					bool reads=false;
					visitStm(ite.cond,(Expression z){ if(isX(z)) reads=true; });
					if(!reads) return;
					foreach(b;[ite.then,ite.othw]) visitStm(b,(Expression z){
						if(auto de=cast(DefineExp)z) visitStm(de.e1,(Expression w){ if(isX(w)) conditionRedefined=true; });
					});
				});
				if(conditionRedefined) continue;
			}
			Identifier simpleDef(Expression s){ // `x` defined by a component of the left-hand side of a definition
				auto de=cast(DefineExp)s;
				if(!de||de.isSwap) return null;
				Identifier r=null;
				size_t count=0;
				visitStm(de.e1,(Expression y){ if(isX(y)) count++; });
				if(count!=1) return null;
				if(isX(de.e1)) r=cast(Identifier)de.e1;
				else if(auto tpl=cast(TupleExp)de.e1) foreach(c;tpl.e) if(isX(c)) r=cast(Identifier)c;
				return r&&!r.constLookup?r:null;
			}
			Expression[] flatten(CompoundExp b){ // (as in `addStm`)
				Expression[] r;
				void add(Expression s){
					if(auto ce=cast(CompoundExp)s) if(!ce.blscope_){
						foreach(t;ce.s) add(t);
						return;
					}
					r~=s;
				}
				foreach(s;b.s) add(s);
				return r;
			}
			// a definition of `x`, or a conditional all of whose branches define it (the branches then end with the same
			// new version)
			bool isDef(Expression s){
				if(simpleDef(s)) return true;
				auto ite=cast(IteExp)s;
				return ite&&ite.othw&&flatten(ite.then).any!(t=>isDef(t))&&flatten(ite.othw).any!(t=>isDef(t));
			}
			// `entry`/`exit`: names of `x` at the start and end of the block
			void renameBlock(CompoundExp b,Id entry,Id exit){
				void renameAll(Expression e,Id name){
					visitStmSkip(e,(Expression y){
						if(auto ce=cast(CompoundExp)y){
							renameBlock(ce,name,name);
							return false;
						}
						if(isX(y)&&name!=x) vers[y]=name;
						return true;
					});
				}
				auto flat=flatten(b);
				auto numDefs=flat.count!(s=>isDef(s));
				assert(numDefs||entry==exit);
				Id name=entry;
				size_t j=0;
				foreach(s;flat){
					if(!isDef(s)){
						renameAll(s,name);
						continue;
					}
					auto next=++j==numDefs?exit:freshName();
					if(auto lhs=simpleDef(s)){
						renameAll((cast(DefineExp)s).e2,name);
						if(next!=x) vers[lhs]=next;
					}else{
						auto ite=cast(IteExp)s;
						renameAll(ite.cond,name);
						renameBlock(ite.then,name,next);
						renameBlock(ite.othw,name,next);
					}
					name=next;
				}
				assert(name==exit);
			}
			renameBlock(loop.bdy,x,x);
			foreach(k,v;vers) versionOf[k]=v;
		}
	}
	bool versionCopyFailed=false;
	// copy of `e` with the versions of variables applied
	Expression vcopy(Expression e){
		auto c=e.copy();
		if(!versionOf.length) return c;
		Expression[] on,cn;
		walkShallow(e,(Expression x){ on~=x; });
		walkShallow(c,(Expression x){ cn~=x; });
		if(on.length!=cn.length){
			if(on.any!(x=>x in versionOf)) versionCopyFailed=true; // (checked before the split is used)
			return c;
		}
		foreach(k,x;on) if(auto v=versionOf.getPtr(x)) (cast(Identifier)cn[k]).id=*v;
		return c;
	}
	Dependency[] classDeps;
	int[] classOf;
	typeof(carried[0]) lifted;
	foreach(p;carried[0]){
		auto dep=state.prevStateSnapshot.dependencyOf(p[1]);
		// the lifted copies of `p` are forgotten after the loop, which requires its dependencies, and eventually theirs:
		// the transitive dependencies must not be modified by the loop (e.g., consumed by an early return within it)
		if(dep.isTop||dependsTransitivelyOnLoopState(state,sc,loopState,p[1],dep)){ // (then `p` is not lifted)
			carried[1]~=p;
			continue;
		}
		lifted~=p;
		int c=-1;
		foreach(j,ref d;classDeps) if(sameDeps(d,dep)){ c=cast(int)j; break; }
		if(c==-1){
			c=cast(int)classDeps.length;
			classDeps~=dep;
		}
		classOf~=c;
	}
	carried[0]=lifted;
	if(!carried[0].length) return null;
	auto late=new bool[](classDeps.length);
	auto rank=new int[](classDeps.length);
	int P;
	void setupRanks(){
		auto order=iota(cast(int)classDeps.length).array;
		order.sort!((a,b)=>late[a]<late[b]||late[a]==late[b]&&classDeps[a].dependencies.length<classDeps[b].dependencies.length,SwapStrategy.stable);
		P=cast(int)late.count!(x=>!x);
		foreach(r,c;order) rank[c]=cast(int)(late[c]?r+1:r);
	}
	setupRanks();
	MapX!(Id,int) color;
	SetX!Id isCarried;
	MapX!(Id,Expression) carriedType;
	SetX!Id classical;
	foreach(p;carried[0]~carried[1]){
		auto ty=typeForDecl(p[1]);
		isCarried.insert(p[1].name.id);
		carriedType[p[1].name.id]=ty;
		if(ty.isClassical()) classical.insert(p[1].name.id);
	}
	struct StmInfo{
		SetX!Id defs,uses,nonConst,consumed,strong,fresh; // (`fresh`: defined by `:=`)
		SetX!Id capturedAway; // (classical variables that a closure of the statement consumes by capturing them, see `Scope.addCapture`)
		MapX!(Id,Expression) types;
		bool nonQfree=false,isForget=false,effects=false;
	}
	IdMapSX!(Expression,Id) extracted;
	SetX!Expression reanalyze,isExtractAtom;
	bool hasQuantumReturn=false;
	StmInfo analyzeStm(Expression s,out bool bad){
		StmInfo info;
		info.isForget=!!cast(ForgetExp)s;
		SetX!Identifier targets;
		void strongDef(Id n){
			info.defs.insert(n);
			info.strong.insert(n);
		}
		void addDefs(Expression lhs,bool fresh){
			visitStm(lhs,(Expression x){
				if(cast(IndexExp)x||cast(SliceExp)x){
					if(auto id=cast(Identifier)componentRoot(x)) strongDef(vname(id));
				}else if(auto id=cast(Identifier)x) if(!id.constLookup){
					strongDef(vname(id));
					if(fresh) info.fresh.insert(vname(id));
					targets.insert(id);
					if(id.type) info.types[vname(id)]=id.type;
				}
			});
		}
		visitStmSkip(s,(Expression x){
			if(auto f=extracted.getPtr(x)){
				info.uses.insert(*f);
				if(x.type) info.types[*f]=x.type;
				return false;
			}
			if(auto ret=cast(ReturnExp)x){
				// Loops with classically controlled early returns are not split: a separate loop computing lifted state
				// would also run the iterations after the return, which may fail or diverge where the original program does
				// not. (Such loops are rewritten without early returns first, see `erpExplicitExits`.) The code after
				// quantum-controlled returns is reachable in the original program anyway.
				auto ri=erpReturns.getPtr(erpKey(ret));
				if(!ri||!ri.quantum){
					bad=true;
					return false;
				}
				info.effects=true; // (stays in the main loop)
				hasQuantumReturn=true;
			}
			if(auto fd=cast(FunctionDef)x) if(fd.name) strongDef(fd.name.id);
			static if(language==silq){
				auto cfd=cast(FunctionDef)x;
				if(auto le=cast(LambdaExp)x) cfd=le.fd;
				if(cfd) foreach(cap;cfd.capturedDecls) if(cfd.isConsumedCapture(cap)&&cap.name) if(auto ty=typeForDecl(cap)) if(ty.isClassical()) info.capturedAway.insert(cap.name.id);
			}
			if(cast(AssertExp)x) info.effects=true;
			static if(language==silq){ // (the witnesses that the statement declares where it opens a value, e.g., `n₍₁₎` for `a:=a~[2]` with `a:!ℕ[]`, which the analyzed code mentions instead of `a.length`)
				VarDecl[] witnesses;
				if(auto de=cast(DefineExp)x) witnesses=de.witnesses;
				else if(auto ae=cast(AssignExp)x) witnesses=ae.witnesses;
				else if(auto oe=cast(OpenExp)x) if(oe.declares) witnesses=oe.witnesses;
				foreach(w;witnesses) if(w&&w.name) strongDef(w.name.id);
			}
			if(auto de=cast(DefineExp)x) addDefs(de.e1,true);
			else if(auto we=cast(WithExp)x){
				visitStm(we.trans,(Expression y){
					if(auto id=cast(Identifier)y)
						if(id.type&&!id.type.isClassical())
							strongDef(vname(id));
				});
				if(we.itrans) visitStm(we.itrans,(Expression y){ if(auto de=cast(DefineExp)y) addDefs(de.e1,false); }); // (the inverse writes back what the transformation borrows, also classical variables, e.g., `k` for `with { c:=k; } do { c:=X(c); }`)
				if(we.isIndices) foreach(st;we.trans.s) if(auto de=cast(DefineExp)st){ // (the write-back of an index assignment also updates a classical aggregate, e.g., `arr` for `arr[0]=5`)
					if(auto id=cast(Identifier)componentRoot(de.e2)) if(id.type&&id.type.isClassical()) strongDef(vname(id));
				}
			}else if(auto ae=cast(AAssignExp)x){
				Expression lhs=componentRoot(ae.e1);
				if(auto id=cast(Identifier)lhs) strongDef(vname(id));
				else{
					addDefs(ae.e1,false);
					static if(language==silq) foreach(r;ae.replacements) if(r.previous&&r.previous.name) if(auto t=typeForDecl(r.previous)) if(!t.isClassical()){ // (the assignment consumes the previous versions of the quantum variables of the tuple, which it forgets, as for an assignment of a single variable, whose identifier the visit counts as a use below: the part of the split with the assignment keeps the definitions of those versions, e.g., `twice:=false:𝔹;` before `(n,twice)=clickedTwice(n,k,…);`, see `sliceLoop` for the slices)
						visitStm(ae.e1,(Expression y){
							auto id=cast(Identifier)y;
							if(!id||id.constLookup||varName(id)!=r.previous.name.id) return;
							auto n=vname(id);
							info.uses.insert(n);
							info.nonConst.insert(n);
							info.consumed.insert(n);
						});
					}
					static if(language==silq) foreach(r;ae.replacements) if(r.new_&&r.new_.name) // (as for an assignment to a single variable, the previous version is needed also if it is classical, e.g., of `x` for `x=0; (x,y)=(dup(a),dup(b));`)
						visitStm(ae.e1,(Expression y){
							auto id=cast(Identifier)y;
							if(!id||id.constLookup||varName(id)!=r.new_.name.id) return;
							info.uses.insert(vname(id));
							info.nonConst.insert(vname(id));
						});
				}
			}else if(auto ce=cast(CallExp)x){
				if(auto ft=cast(FunTy)ce.e.type)
					if(!ft.isSquare&&ft.annotation<Annotation.qfree) info.nonQfree=true;
			}else if(auto id=cast(Identifier)x){
				if(id in targets||cast(DatDecl)id.meaning) return true;
				auto n=vname(id);
				info.uses.insert(n);
				if(id.type) info.types[n]=id.type;
				if(!id.constLookup&&!id.implicitDup){
					info.nonConst.insert(n);
					if(id.type&&!id.type.isClassical()){
						info.consumed.insert(n);
						info.defs.insert(n);
					}
				}
			}
			return true;
		});
		foreach(n;info.uses) info.fresh.remove(n); // (a definition that reads the previous value consumes it, e.g., `x:=H(x)`)
		return info;
	}
	Expression[] stms;
	StmInfo[] infos;
	bool bad=false;
	bool unreachable=false; // (see `blockStms`)
	void addStm(Expression s){
		if(unreachable) return;
		if(auto ce=cast(CompoundExp)s) if(!ce.blscope_){
			foreach(x;ce.s) addStm(x);
			return;
		}
		bool b=false;
		auto info=analyzeStm(s,b);
		bad|=b;
		stms~=s;
		infos~=info;
		if(definitelyReturns(s)) unreachable=true;
	}
	foreach(s;loop.bdy.s) addStm(s);
	if(bad) return null;
	MapX!(Id,size_t) occurrences(Expression[] ss){
		MapX!(Id,size_t) r;
		foreach(s;ss) walkCond(s,false,(Expression x,bool c){
			if(auto id=cast(Identifier)x) r[vname(id)]=r.get(vname(id),0)+1;
		});
		return r;
	}
	auto totalOcc=occurrences(stms);
	IdMapX!(Expression,Expression) replacedBy;
	IdMapX!(Expression,StmInfo) synthInfo;
	bool dceRemoved=false; // (whether the loop has dead code)
	void dce(ref Expression[] stms,ref StmInfo[] infos,scope bool delegate(Id) liveAtEnd){
		struct Ver{ Id var; int stm; }
		Ver[] vers;
		MapX!(Id,int) cur;
		int[][] usedBy;
		MapX!(Id,int)[] useVer, defVer;
		int getCur(Id n){
			if(n !in cur){
				cur[n]=cast(int)vers.length;
				vers~=Ver(n,-1);
				usedBy~=null;
			}
			return cur[n];
		}
		foreach(i,ref info;infos){
			MapX!(Id,int) uv,dv;
			foreach(u;info.uses){
				auto v=getCur(u);
				uv[u]=v;
				usedBy[v]~=cast(int)i;
			}
			foreach(d;info.defs){
				cur[d]=cast(int)vers.length;
				dv[d]=cast(int)vers.length;
				vers~=Ver(d,cast(int)i);
				usedBy~=null;
			}
			useVer~=uv;
			defVer~=dv;
		}
		auto liveOut=new bool[](vers.length);
		foreach(n,v;cur) if(liveAtEnd(n)) liveOut[v]=true;
		auto dead=new bool[](infos.length);
		foreach(i,ref info;infos) dead[i]=!info.isForget&&!info.nonQfree&&!info.effects&&info.defs.length&&cannotFail(stms[i]);
		bool defDead(int v){ return vers[v].stm>=0&&dead[vers[v].stm]; }
		for(bool changed=true;changed;){
			changed=false;
			foreach(i,ref info;infos){
				if(!dead[i]) continue;
				bool ok=true;
				foreach(d,v;defVer[i]){
					if(liveOut[v]){ ok=false; break; }
					foreach(j;usedBy[v]){
						if(infos[j].isForget){
							foreach(u,w;useVer[j]) if(!defDead(w)) ok=false;
							if(!cannotFail(stms[j])) ok=false; // (a forget that may fail stays, with the definition, e.g., `forget(c=0:𝔹)` after `c:=1:𝔹`)
						}else if(!dead[j]) ok=false;
					}
				}
				if(!ok){
					dead[i]=false;
					changed=true;
				}
			}
		}
		if(dead.any){
			dceRemoved=true;
			Expression[] nstms;
			StmInfo[] ninfos;
			foreach(i,s;stms){
				if(infos[i].isForget){
					if(useVer[i].byValue.any!(w=>defDead(w))) continue;
				}else if(dead[i]){
					foreach(u;infos[i].consumed){
						auto w=useVer[i][u];
						if(defDead(w)||vers[w].stm<0&&!liveAtEnd(u)) continue;
						auto fid=mk!Identifier(s.loc,u);
						auto fe=mk!ForgetExp(s.loc,fid,null);
						StmInfo fi;
						fi.isForget=true;
						fi.defs.insert(u);
						fi.uses.insert(u);
						fi.nonConst.insert(u);
						fi.consumed.insert(u);
						if(auto t=infos[i].types.get(u,null)) fi.types[u]=t;
						nstms~=fe;
						ninfos~=fi;
						replacedBy[fe]=s;
						synthInfo[fe]=fi;
					}
					continue;
				}
				nstms~=s;
				ninfos~=infos[i];
			}
			stms=nstms;
			infos=ninfos;
		}
	}
	dce(stms,infos,(Id n)=>!!(n in isCarried));
	Expression[] blockStms(Expression[] ss,bool isLoopBody){
		Expression[] list;
		StmInfo[] linfos;
		bool unreachable=false; // (after a statement that does not complete, e.g., `assert(false)`: the rest of the block never runs, and the code generator drops it, see `compoundExpSemantic`; the split loops do not contain it, as one of them would run it without the statement, e.g., a classical update after the assertion in a quantum conditional, which the analysis of the original loop accepts there, see `Scope.inUnreachableCode`)
		void add(Expression s){
			if(unreachable) return;
			if(auto ce=cast(CompoundExp)s) if(!ce.blscope_){
				foreach(x;ce.s) add(x);
				return;
			}
			bool b=false;
			linfos~=analyzeStm(s,b);
			bad|=b;
			list~=s;
			if(definitelyReturns(s)) unreachable=true;
		}
		foreach(s;ss) add(s);
		auto occ=occurrences(list);
		SetX!Id early;
		if(isLoopBody){
			SetX!Id defined;
			foreach(ref inf;linfos){
				foreach(u;inf.uses) if(u !in defined) early.insert(u);
				foreach(d;inf.defs) defined.insert(d);
			}
		}
		dce(list,linfos,(Id n)=>n in isCarried||n in early||totalOcc.get(n,0)>occ.get(n,0));
		return list;
	}
	// A path of the loop body that ends in a diverging statement (e.g., a quantum-controlled `return` or a failing `assert`)
	// does not reach the next iteration of the original loop, but it does in the split loops without that statement.
	struct Div{
		bool on; // (the path diverges before the end of the iteration)
		SetX!Id redefs; // (variables defined on the path before it diverges)
	}
	Div including(Div dv,Expression s){ // (`s` runs before the path continues as described by `dv`)
		bool b=false;
		auto defs=analyzeStm(s,b).strong;
		if(definitelyReturns(s)) return Div(true,defs);
		if(!dv.on) return dv;
		auto redefs=dv.redefs.dup;
		foreach(d;defs) redefs.insert(d);
		return Div(true,redefs);
	}
	Div[] divsOf(Expression[] list,Div after){ // (after each statement of a block)
		auto r=new Div[](list.length);
		foreach_reverse(j,s;list){
			r[j]=after;
			after=including(after,s);
		}
		return r;
	}
	struct Atom{
		Expression e;
		size_t stm;
		size_t[] ites;
		bool[] inElse;
		Expression[] parts;
		Div div;
	}
	struct Ite{
		Expression e;
		size_t stm;
		StmInfo info;
		size_t[] ctx;
		size_t first;
		bool isLoop;
		Expression[] heads;
		bool isWith;
		size_t pseudo;
	}
	Atom[] atoms;
	Ite[] ites;
	bool splitTuple(DefineExp de){
		auto lhs=cast(TupleExp)de.e1, rhs=cast(TupleExp)de.e2;
		if(de.isSwap||!lhs||!rhs||lhs.e.length!=rhs.e.length||lhs.e.length<2) return false;
		Id[] roots;
		foreach(l;lhs.e){
			Expression r=l;
			while(cast(IndexExp)r) r=(cast(IndexExp)r).e;
			auto id=cast(Identifier)r;
			if(!id) return false;
			auto n=vname(id);
			if(roots.canFind(n)) return false;
			roots~=n;
		}
		foreach(k;0..lhs.e.length){
			bool ok=true;
			void check(Expression e){
				visitStm(e,(Expression x){
					if(auto id=cast(Identifier)x){
						auto n=vname(id);
						foreach(j,r;roots) if(j!=k&&r==n) ok=false;
					}
				});
			}
			check(lhs.e[k]);
			check(rhs.e[k]);
			if(!ok) return false;
		}
		return true;
	}
	void extractFrom(Expression root,size_t i,size_t[] ctx,bool[] inElse,Div dv){
		bool rb=false;
		auto rootInfo=analyzeStm(root,rb);
		// within a single simple statement, subexpressions are evaluated before any variable is updated
		bool simple=true;
		walkShallow(root,(Expression x){
			if(cast(CompoundExp)x||cast(IteExp)x||isLoopStatement(x)||cast(WithExp)x) simple=false;
		});
		SetX!Declaration inner; // (declared within the statement, which the call cannot run before, e.g., the component `x[j]` that the transformation of `with { x[j]:=x[j]; } do { t:=measure(x[j]); }` moves out, for `x[j]:=measure(x[j])`)
		if(!simple) visitStm(root,(Expression x){ if(auto de=cast(DefineExp)x) visitStm(de.e1,(Expression y){ if(auto id=cast(Identifier)y) if(id.meaning) inner.insert(id.meaning); }); });
		SetX!Expression covered;
		walkShallow(root,(Expression x){
			if(x in covered) return;
			auto ce=cast(CallExp)x;
			if(!ce||!ce.type||!ce.type.isClassical()) return;
			auto ft=cast(FunTy)ce.e.type;
			if(!ft||ft.isSquare||ft.annotation>=Annotation.qfree) return;
			bool ok=true;
			walkShallow(ce,(Expression y){
				covered.insert(y);
				if(auto id=cast(Identifier)y) if(id.type&&!id.type.isClassical()&&!cast(FunctionDef)id.meaning){
					if(!simple&&(id.constLookup||id.implicitDup)&&vname(id) in rootInfo.defs) ok=false;
					if(id.meaning&&id.meaning in inner) ok=false;
				}
				if(cast(LambdaExp)y||cast(FunctionDef)y) ok=false;
			});
			if(!ok) return;
			auto fresh=freshName();
			auto fid=mk!Identifier(ce.loc,fresh);
			fid.constLookup=false;
			auto w=mk!DefineExp(ce.loc,fid,ce);
			bool b2=false;
			auto wi=analyzeStm(w,b2);
			wi.types[fresh]=ce.type;
			synthInfo[w]=wi;
			extracted[ce]=fresh;
			reanalyze.insert(root);
			isExtractAtom.insert(w);
			atoms~=Atom(w,i,ctx,inElse,[ce],dv);
		});
	}
	SetX!size_t isPseudo;
	bool atomCannotFail(size_t a){ // (the pseudo atom of a `with` statement also stands for the inverse of its transformation, see `inverseCannotFail`)
		if(!cannotFail(atoms[a].e)) return false;
		static if(language==silq) if(a in isPseudo) foreach(ref it;ites) if(it.isWith&&it.pseudo==a) if(auto we=cast(WithExp)it.e) if(!inverseCannotFail(we)) return false;
		return true;
	}
	MapSX!(size_t,Id) condVars;
	SetX!Id isCondVar;
	Id condVar(size_t k){
		if(auto r=condVars.getPtr(k)) return *r;
		auto n=freshName();
		condVars[k]=n;
		isCondVar.insert(n);
		return n;
	}
	void flatten(Expression e,size_t i,size_t[] ctx,bool[] inElse,Div dv){ // (`dv`: the path after `e`)
		if(auto fe=cast(ForgetExp)e) if(!fe.val&&fe.var.type&&fe.var.type.isClassical()) return; // (the split loops forget classical variables where needed)
		if(auto ite=cast(IteExp)e){
			bool b=false;
			auto info=analyzeStm(ite.cond,b);
			bad|=b;
			if(info.nonQfree&&ite.cond.type&&ite.cond.type.isClassical()){
				extractFrom(ite.cond,i,ctx,inElse,including(dv,e));
				info=analyzeStm(ite.cond,b);
			}
			if(!info.strong.length){
				foreach(u;info.consumed){
					info.defs.remove(u);
					info.nonConst.remove(u);
				}
				info.consumed=typeof(info.consumed).init;
			}
			if(!info.defs.length){
				auto k=ites.length;
				ites~=Ite(ite,i,info,ctx,atoms.length,false,[ite.cond]);
				auto before=atoms.length;
				void branch(CompoundExp b,bool isElse){
					auto list=blockStms(b.s,false);
					foreach(j,dj;divsOf(list,dv)) flatten(list[j],i,ctx~k,inElse~isElse,dj);
				}
				branch(ite.then,false);
				if(ite.othw) branch(ite.othw,true);
				if(atoms.length!=before) return;
				ites=ites[0..k];
			}
		}
		if(auto we=cast(WithExp)e) if(!we.isIndices){
			auto k=ites.length;
			auto p=atoms.length;
			atoms~=Atom(we.trans,i,ctx,inElse,[we.trans],including(dv,e));
			auto it=Ite(we,i,StmInfo.init,ctx,p,false,[]);
			it.isWith=true;
			it.pseudo=p;
			ites~=it;
			auto list=blockStms(we.bdy.s,false);
			foreach(j,dj;divsOf(list,including(dv,e))) flatten(list[j],i,ctx~k,inElse~false,dj);
			if(atoms.length!=p+1){
				isPseudo.insert(p);
				return;
			}
			ites=ites[0..k];
			atoms=atoms[0..p];
		}
		Expression[] heads;
		CompoundExp lbdy;
		if(auto fe=cast(ForExp)e){
			if(auto r=fe.aggr.isRange) if(fe.loopVar){
				heads=[r.left]~(r.step?[r.step]:[])~[r.right];
				lbdy=fe.bdy;
			}
		}else if(auto re=cast(RepeatExp)e){
			heads=[re.num];
			lbdy=re.bdy;
		}else if(auto we=cast(WhileExp)e){
			heads=[we.cond];
			lbdy=we.bdy;
		}
		if(lbdy){
			StmInfo info;
			if(!cast(WhileExp)e) foreach(h;heads){
				bool b=false;
				auto hi=analyzeStm(h,b);
				if(hi.nonQfree&&h.type&&h.type.isClassical()) extractFrom(h,i,ctx,inElse,including(dv,e));
			}
			foreach(h;heads){
				bool b=false;
				auto hi=analyzeStm(h,b);
				bad|=b;
				foreach(u;hi.uses) info.uses.insert(u);
				foreach(u;hi.defs) info.defs.insert(u);
				foreach(u;hi.nonConst) info.nonConst.insert(u);
				foreach(u,t;hi.types) info.types[u]=t;
				info.nonQfree|=hi.nonQfree;
				info.effects|=hi.effects;
			}
			if(!info.defs.length){
				auto k=ites.length;
				ites~=Ite(e,i,info,ctx,atoms.length,true,heads);
				auto before=atoms.length;
				auto list=blockStms(lbdy.s,true);
				foreach(j,dj;divsOf(list,dv)) flatten(list[j],i,ctx~k,inElse~false,dj); // (a nested loop continues with its next iteration, and then as the path after it, e.g., for `s+=1` in `repeat 2 { s+=1; } assert(false);`)
				if(atoms.length!=before) return;
				ites=ites[0..k];
			}
		}
		if(auto ce=cast(CompoundExp)e) if(!ce.blscope_){
			foreach(j,dj;divsOf(ce.s,dv)) flatten(ce.s[j],i,ctx,inElse,dj);
			return;
		}
		if(auto de=cast(DefineExp)e) if(splitTuple(de)){
			auto lhs=cast(TupleExp)de.e1, rhs=cast(TupleExp)de.e2;
			foreach(k;0..lhs.e.length){
				auto w=mk!DefineExp(de.loc,lhs.e[k],rhs.e[k]);
				atoms~=Atom(w,i,ctx,inElse,[lhs.e[k],rhs.e[k]],including(dv,e));
			}
			return;
		}
		{
			bool b=false;
			auto inf=analyzeStm(e,b);
			bool qdef=false;
			foreach(d;inf.defs){
				if(d in isCarried&&d !in classical) qdef=true;
				if(auto t=inf.types.get(d,null)) if(!t.isClassical()) qdef=true;
			}
			if(inf.nonQfree&&qdef){
				extractFrom(e,i,ctx,inElse,including(dv,e));
			}
		}
		atoms~=Atom(e,i,ctx,inElse,[e],including(dv,e));
	}
	foreach(i,dv;divsOf(stms,Div.init)) flatten(stms[i],i,[],[],dv);
	if(bad) return null;
	StmInfo[] ainfos;
	foreach(ref a;atoms){
		bool b=false;
		auto info=a.e is stms[a.stm]&&a.e !in reanalyze?infos[a.stm]:a.e in synthInfo?synthInfo[a.e]:analyzeStm(a.e,b);
		if(b) return null;
		foreach(k;a.ites){
			auto ci=&ites[k].info;
			foreach(u;ci.uses) info.uses.insert(u);
			foreach(u;ci.nonConst) info.nonConst.insert(u);
			foreach(u,t;ci.types) if(u !in info.types) info.types[u]=t; // (not where the statement itself reads or defines the variable, e.g., not `𝔹[]` for `z:𝔹^(n₍₁₎+s)` in `if z.length>2 { z:=join(z,y); a+=len(z); }`)
			if(ci.nonQfree) info.uses.insert(condVar(k));
			info.effects|=ci.effects;
		}
		ainfos~=info;
	}
	MapX!(Id,Expression)[] prevTypes; // (the types of the versions that fresh definitions replace, see the forgets of classical variables below)
	foreach(a,ref info;ainfos){
		bool exclusive(size_t b){ // (in another branch of an enclosing `if`)
			foreach(j;0..min(atoms[a].ites.length,atoms[b].ites.length)){
				if(atoms[a].ites[j]!=atoms[b].ites[j]) return false;
				if(atoms[a].inElse[j]!=atoms[b].inElse[j]) return true;
			}
			return false;
		}
		MapX!(Id,Expression) pt;
		foreach(d;info.fresh){
			Expression t=null;
			foreach_reverse(b;0..a) if(d in ainfos[b].defs&&!exclusive(b)) if((t=ainfos[b].types.get(d,null))!is null) break;
			if(!t) t=carriedType.get(d,null);
			if(t) pt[d]=t;
		}
		prevTypes~=pt;
	}
	// (the split loops forget a classical variable right before its fresh definition, see below: not if a statement before
	// changes a variable that its type mentions, e.g., `m` in `forget(x); m+=1; x:=vector(1,0:!𝔹);` with `x:!𝔹^m`)
	foreach(a,ref info;ainfos) foreach(d;info.fresh){
		Expression[] types;
		if(auto t=prevTypes[a].get(d,null)) types~=t;
		if(d in isCarried) if(auto t=state.origStateSnapshot.typeOfName(d)) types~=t;
		SetX!Id mentioned;
		foreach(t;types) if(t.isClassical()) foreach(id;t.freeIdentifiers) mentioned.insert(varName(id));
		if(!mentioned.length) continue;
		foreach_reverse(b;0..a){
			if(d in ainfos[b].uses||d in ainfos[b].defs) break;
			foreach(m;ainfos[b].defs) if(m in mentioned) return null;
		}
	}
	bool quantumIte(size_t j){
		if(ites[j].isLoop||ites[j].isWith) return false;
		auto c=ites[j].heads[0];
		return !(c.type&&c.type.isClassical());
	}
	void refreshCtl(){
		foreach(k,ref it;ites){
			size_t f=size_t.max;
			size_t[] ctx;
			foreach(ai,ref at;atoms){
				auto x=at.ites.countUntil(k);
				if(x<0) continue;
				if(f==size_t.max){
					f=ai;
					ctx=at.ites[0..x];
				}else ctx=ctx[0..commonPrefix(ctx,at.ites[0..x]).length]; // (the controls moved into loops differ between atoms)
			}
			if(f==size_t.max) continue;
			if(!it.isWith) it.first=f;
			it.ctx=ctx;
		}
	}
	// whether an atom within the quantum conditional `k` changes a variable that its condition reads (e.g., lifted state
	// that the branch updates): then `k` cannot be split into several conditionals, as they would evaluate the condition again
	bool conditionChanged(size_t k){
		foreach(ai,ref at;atoms) if(at.ites.canFind(k)) foreach(u;ites[k].info.uses) if(u in ainfos[ai].defs) return true;
		return false;
	}
	MapSX!(size_t,size_t) hoistedFrom; // (the outermost quantum conditional that `hoistLocal` moved an atom out of)
	bool hoistLocal(size_t q,Id t){
		if(t in isCarried) return false;
		size_t occ=0;
		walkCond(ites[q].e,false,(Expression x,bool c){
			if(auto id=cast(Identifier)x) if(vname(id)==t) occ++;
		});
		if(occ!=totalOcc.get(t,0)) return false;
		size_t[] defs;
		foreach(ai,ref at;atoms) if(at.ites.canFind(q)&&t in ainfos[ai].defs) defs~=ai;
		if(!defs.length) return false;
		foreach(ai;defs){
			auto inf=&ainfos[ai];
			if(inf.nonQfree||inf.effects||ai in isPseudo) return false;
			if(!cannotFail(atoms[ai].e)) return false; // (executed also where the original skips the branch)
			foreach(d;inf.defs) if(d!=t) return false;
			foreach(u;inf.uses){
				if(u==t||u in isCarried) continue;
				foreach(bj,ref b;atoms) if(b.ites.canFind(q)&&u in ainfos[bj].defs) return false;
			}
			auto c=atoms[ai].ites;
			if(c[c.countUntil(q)..$].any!(k=>ites[k].isLoop)) return false; // (a definition within a loop of the conditional moves only with the loop)
			// (moving the definition out of the middle of a conditional would split it into several conditionals)
			foreach(k;c[c.countUntil(q)..$]){
				if(!quantumIte(k)) continue;
				bool before=false,after=false;
				foreach(bj,ref b;atoms){
					if(defs.canFind(bj)||!b.ites.canFind(k)) continue;
					if(bj<ai) before=true;
					else after=true;
				}
				if(before&&after) return false;
			}
		}
		foreach(ai;defs){
			auto c=atoms[ai].ites;
			auto x=c.countUntil(q);
			size_t[] nc;
			bool[] ne;
			foreach(y,k;c){
				if(y>=x&&quantumIte(k)) continue;
				nc~=k;
				ne~=atoms[ai].inElse[y];
			}
			atoms[ai].ites=nc;
			atoms[ai].inElse=ne;
			hoistedFrom[ai]=q;
		}
		return true;
	}
	foreach(q,ref qt;ites){
		if(!quantumIte(q)) continue;
		SetX!Id need;
		foreach(ai,ref at;atoms){
			auto x=at.ites.countUntil(q);
			if(x<0||!at.ites[x+1..$].any!(k=>ites[k].isLoop)) continue;
			foreach(u;ainfos[ai].uses) need.insert(u);
		}
		foreach(k,ref it;ites) if(it.isLoop&&it.ctx.canFind(q)) foreach(u;it.info.uses) need.insert(u);
		foreach(t;need) hoistLocal(q,t);
	}
	refreshCtl();
	// Moving quantum controls into a loop splits the quantum conditionals into several, before, within and after the loop:
	// before the loop, they cannot consume variables from outside of them without defining them again, e.g., `b` in
	// `if a { b:=X(b); for j in 0..2 { b:=X(b); } b:=X(b); }`, whose intermediate version the loop updates.
	bool splitsAt(size_t[] c,size_t qi,size_t li){
		foreach(q;c[qi..li]){
			if(!quantumIte(q)) continue;
			SetX!Id pending;
			foreach(bj,ref b;atoms){
				if(bj>=ites[c[li]].first) break;
				if(!b.ites.canFind(q)||b.ites.any!(k=>ites[k].isLoop&&ites[k].ctx.canFind(q)&&k!=c[li]&&!ites[c[li]].ctx.canFind(k))) continue; // (other loops restore the variables in each iteration)
				foreach(u;ainfos[bj].consumed){
					bool outer=u in isCarried;
					foreach(e;0..bj) if(!atoms[e].ites.canFind(q)&&u in ainfos[e].defs) outer=true;
					if(outer) pending.insert(u);
				}
				foreach(d;ainfos[bj].strong) pending.remove(d);
			}
			if(pending.length) return false;
		}
		return true;
	}
	foreach(ai,ref a;atoms){
		for(;;){
			auto c=a.ites;
			size_t qi=size_t.max,li=size_t.max;
			foreach(x,k;c) if(quantumIte(k)){
				foreach(y;x+1..c.length) if(ites[c[y]].isLoop) li=y;
				if(li!=size_t.max){
					qi=x;
					break;
				}
			}
			if(qi==size_t.max) break;
			while(li>qi&&(!ites[c[li]].isLoop||!splitsAt(c,qi,li))) li--; // (or into an enclosing loop, e.g., the loop around the definitions)
			if(li==qi) break;
			size_t[] cls,qs;
			bool[] clsE,qsE;
			foreach(x;qi..li+1){
				if(quantumIte(c[x])){
					qs~=c[x];
					qsE~=a.inElse[x];
				}else{
					cls~=c[x];
					clsE~=a.inElse[x];
				}
			}
			// (the moved classical controls are reachable in the original even where the quantum branch has amplitude zero)
			bool ok=!cls.any!(m=>ites[m].isWith)&&!qs.any!(k=>conditionChanged(k));
			foreach(m;cls) foreach(u;ites[m].info.uses){
				if(u in isCarried) continue;
				foreach(bj,ref b;atoms){
					if(bj>=ites[m].first) break;
					if(u in ainfos[bj].defs&&qs.any!(q=>b.ites.canFind(q))) ok=false;
				}
			}
			if(!ok) break;
			a.ites=c[0..qi]~cls~qs~c[li+1..$];
			a.inElse=a.inElse[0..qi]~clsE~qsE~a.inElse[li+1..$];
		}
	}
	refreshCtl();
	MapX!(Id,Declaration) invariants; // (quantum variables the loop reads but does not change)
	{
		SetX!Id defined;
		foreach(ref info;ainfos) foreach(d;info.defs) defined.insert(d);
		visitStm(loop.bdy,(Expression x){
			auto id=cast(Identifier)x;
			if(!id||!id.meaning||!id.type||id.type.isClassical()||cast(FunctionDef)id.meaning||cast(DatDecl)id.meaning) return;
			auto n=vname(id);
			if(n !in isCarried&&n !in defined) invariants[n]=id.meaning;
		});
	}
	bool rankDependsOn(int r,Declaration d){
		foreach(j;0..classDeps.length)
			if(rank[j]==r) foreach(x;classDeps[j].dependencies) if(x.canonicalSource is d.canonicalSource) return true;
		return false;
	}
	int colorOf(Id n){ return color.get(n,NONE); }
	bool isClassicalName(Id n,ref StmInfo info){
		if(n in classical||n in isCondVar) return true;
		if(auto t=info.types.get(n,null)) return t.isClassical();
		return false;
	}
	int reads2(ref StmInfo info,out bool lateRead){
		int c=info.nonQfree?P:NONE;
		bool qdefs=!info.nonQfree&&info.defs.length;
		foreach(d;info.defs) if(isClassicalName(d,info)) qdefs=false;
		void add(Id u){
			auto x=colorOf(u);
			if(info.nonQfree&&x>P) return; // computed within F
			if(x==LSH||x==P&&qdefs&&isClassicalName(u,info)){
				lateRead=true;
				return;
			}
			c=max(c,x);
		}
		foreach(u;info.uses) add(u);
		foreach(d;info.defs) add(d);
		if(0<=c&&c<P) foreach(u;info.uses) if(auto d=invariants.get(u,null)) if(!rankDependsOn(c,d)) c=P; // (the lifted state would depend on `d`)
		return c;
	}
	int reads(ref StmInfo info){
		bool lr;
		return reads2(info,lr);
	}
	bool native(int c,int Y){
		return c==NONE||c==Y||c==LSH&&Y>=P||Y==P&&c>P;
	}
	int[] atomColor;
	int[] lateReq;
	bool colorAtoms(bool lower,bool weakRaise){
		color=typeof(color).init;
		foreach(i,p;carried[0]) color[p[1].name.id]=rank[classOf[i]];
		foreach(p;carried[1]) color[p[1].name.id]=lower&&p[1].name.id in classical?0:P;
		foreach(n;isCondVar) color[n]=P;
		foreach(ref info;ainfos) foreach(d;info.defs) if(d !in color) color[d]=NONE;
		bool fixed(Id d){ return d in isCarried&&!(lower&&d in classical); }
		for(bool changed=true;changed;){
			changed=false;
			foreach(ref info;ainfos){
				bool lr;
				auto c=reads2(info,lr);
				if(c==NONE&&lr) c=LSH;
				foreach(d;info.defs){
					if(fixed(d)||colorOf(d)>=c) continue;
					if(!weakRaise&&d in info.consumed&&d !in info.strong) continue;
					color[d]=c;
					changed=true;
				}
			}
		}
		atomColor=[];
		foreach(ref info;ainfos){
			if(info.defs.length==0){
				atomColor~=P;
				continue;
			}
			int dc=NONE;
			bool skipped=false;
			foreach(d;info.defs){
				if(d in info.consumed&&d !in info.strong&&(d in isCarried||!weakRaise)){
					skipped=true;
					continue;
				}
				auto x=colorOf(d);
				if(dc!=NONE&&x!=dc) return false;
				dc=x;
			}
			if(dc==NONE&&skipped) dc=reads(info);
			if(dc==NONE){
				atomColor~=SHARED;
				continue;
			}
			bool lr;
			auto r=reads2(info,lr);
			if(dc==LSH){
				if(r>=0) return false;
				atomColor~=LSH;
				continue;
			}
			if(dc>=0&&dc<P&&(lr||r>P)){
				foreach(i,p;carried[0]) if(rank[classOf[i]]==dc) lateReq~=classOf[i];
				return false;
			}
			if(r>dc&&dc!=P) return false;
			atomColor~=dc;
		}
		return true;
	}
	// (the results of a main loop that is not `qfree` cannot be forgotten: it cannot log quantum values)
	bool mainNonQfree=ainfos.any!(i=>i.nonQfree)||ites.any!(it=>it.info.nonQfree);
	static if(is(T==WhileExp)) visitStm(loop.cond,(Expression x){
		if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) if(!ft.isSquare&&ft.annotation<Annotation.qfree) mainNonQfree=true;
	});
	bool logsOK(){
		if(!mainNonQfree) return true;
		foreach(a,c;atomColor) if(c>P) foreach(u;ainfos[a].uses) if(colorOf(u)==P&&!isClassicalName(u,ainfos[a])) return false;
		return true;
	}
	bool lateAll=false;
	bool guardOK(){
		static if(is(T==WhileExp)){
			if(!loop.cond.type||!loop.cond.type.isClassical()) return false;
			bool ok=true;
			visitStm(loop.cond,(Expression x){
				if(auto ce=cast(CallExp)x){
					if(auto ft=cast(FunTy)ce.e.type)
						if(!ft.isSquare&&ft.annotation<Annotation.qfree&&P>0) ok=false;
				}else if(auto id=cast(Identifier)x){
					if(cast(DatDecl)id.meaning) return;
					auto c=colorOf(vname(id));
					if(c==P&&P>0) lateAll=true;
					if(c!=NONE&&c!=0) ok=false;
				}
			});
			if(!ok&&P>0){
				bool nq=false;
				visitStm(loop.cond,(Expression x){
					if(auto ce=cast(CallExp)x)
						if(auto ft=cast(FunTy)ce.e.type)
							if(!ft.isSquare&&ft.annotation<Annotation.qfree) nq=true;
				});
				if(nq) lateAll=true;
			}
			return ok;
		}else return true;
	}
	for(;;){
		lateReq=[];
		lateAll=false;
		if(colorAtoms(false,true)&&guardOK()&&logsOK()||colorAtoms(true,true)&&guardOK()&&logsOK()||colorAtoms(false,false)&&guardOK()&&logsOK()||colorAtoms(true,false)&&guardOK()&&logsOK()) break;
		bool progress=false;
		if(lateAll) foreach(ref x;late) if(!x){ x=true; progress=true; }
		foreach(c;lateReq) if(!late[c]){ late[c]=true; progress=true; }
		if(!progress) return null;
		setupRanks();
	}
	// On a diverging path, the original loop body may consume a variable that the loops without the diverging statement
	// still need, as the path continues there: they do not forget it, and other consumptions of it prevent the split.
	bool keepAlive(size_t a,Id u){
		if(!atoms[a].div.on||u in atoms[a].div.redefs) return false;
		if(u in isCarried) return true;
		foreach(b;a+1..atoms.length) if(u in ainfos[b].uses) return true;
		return false;
	}
	bool dropOnDiv(size_t a){
		auto fe=cast(ForgetExp)atoms[a].e;
		if(!ainfos[a].isForget||fe&&fe.val) return false;
		foreach(u;ainfos[a].consumed) if(keepAlive(a,u)) return true;
		return false;
	}
	// Likewise, the original loop body may update a loop-carried classical variable, or a classical variable from outside a
	// quantum conditional, only on a path that diverges: the loops without the diverging statement do not update it, as the
	// path continues there (e.g., the update could change its type after the loop, or it could be under quantum control).
	SetX!Id classicalUpdates(size_t a){
		SetX!Id r;
		foreach(d;ainfos[a].strong) if(isClassicalName(d,ainfos[a])) r.insert(d);
		return r;
	}
	bool classicalUpdateOnDiv(size_t a){
		if(!atoms[a].div.on||atoms[a].parts.any!(p=>isEmpty(p))) return false; // (an atom that diverges itself does not update anything, e.g., `b:=(X(b),)[1]`, whose target has type `⊥`: it stays in its loop, which diverges with it)
		auto c=atoms[a].ites;
		ptrdiff_t q=-1;
		foreach(x,k;c) if(quantumIte(k)) q=x;
		foreach(d;classicalUpdates(a)){
			if(d in isCarried) return true;
			if(q<0){
				if(!iota(a+1).any!(b=>d in ainfos[b].fresh)) return true; // (from outside of the loop, which does not change it otherwise, e.g., under quantum control from outside of the loop)
				continue;
			}
			bool local=false; // (defined in the branch of the conditional, also by this atom, e.g., `x:=dup(i)` before an `assert(false)`)
			foreach(b;0..a+1){
				auto x=atoms[b].ites.countUntil(c[q]);
				if(x>=0&&atoms[b].inElse[x]==atoms[a].inElse[q]&&d in ainfos[b].fresh) local=true;
			}
			if(!local) return true;
		}
		return false;
	}
	bool dropped(size_t a,int X){ return X!=P&&(dropOnDiv(a)||classicalUpdateOnDiv(a)); }
	bool sharedWhile(size_t k){ // (a `while` loop that only computes values that no loop needs: it runs in the main loop, as it may not terminate, e.g., `k:=0; while k<5 { k+=0; }`)
		return ites[k].isLoop&&cast(WhileExp)ites[k].e&&iota(atoms.length).all!(a=>!atoms[a].ites.canFind(k)||atomColor[a]==SHARED);
	}
	bool inSharedWhile(size_t a){ return atoms[a].ites.any!(k=>sharedWhile(k)); }
	// (a loop whose lifted state is computed by a single loop is still rewritten without its dead code: otherwise, the
	// results of the recursive function it is lowered to would depend on the quantum variables the dead code reads)
	auto counted=iota(atoms.length).filter!(a=>atomColor[a]>=0&&!dropped(a,atomColor[a])).map!(a=>atomColor[a]).array;
	if((counted~(counted.any!(c=>c>P)?[P]:[])).sort.uniq.walkLength<2&&!dceRemoved) return null;
	foreach(a,c;atomColor) if(c==P) foreach(u;ainfos[a].consumed) if(u in isCarried&&colorOf(u)>P) return null; // (the main loop runs on copies of late lifted state)
	if(hasQuantumReturn||stopsEarly(loop.bdy)){
		// The split-off loops also run for basis states that have returned already, and the iterations after a statement
		// that does not complete (e.g., a failing `assert`, which only the main loop runs): their computations must not
		// fail on such data (e.g., a division by zero that the return guards against, or an index that the `assert` checks).
		foreach(a,c;atomColor) if(c!=P&&!atomCannotFail(a)) return null;
		foreach(ref it;ites) if(!it.heads.all!cannotFail) return null;
		foreach(a,c;atomColor) if(c!=P&&c!=SHARED&&atoms[a].ites.any!(k=>ites[k].isLoop&&cast(WhileExp)ites[k].e)) return null; // (nor diverge, e.g., in `if k>5 { j:=0; while true { j+=1; } }` after the return)
	}
	{
		bool changed=false;
		foreach(q,ref qt;ites){
			if(!quantumIte(q)) continue;
			SetX!Id need;
			foreach(ai,ref at;atoms){
				if(!at.ites.canFind(q)||atomColor[ai]<0) continue;
				foreach(u;ainfos[ai].uses){
					auto cu=colorOf(u);
					if(cu>=0&&cu!=atomColor[ai]) need.insert(u);
				}
			}
			foreach(t;need) changed|=hoistLocal(q,t);
		}
		if(changed) refreshCtl();
	}
	bool inX(size_t a,int X){ return atomColor[a]==X||X==P&&atomColor[a]>P||atomColor[a]==LSH&&X>=P; }
	bool keepAtom(size_t a,int X){ return inX(a,X)||atomColor[a]==SHARED; }
	// (the main loop keeps the classical updates on diverging paths, which are only valid there if it diverges as well: not if
	// a statement that diverges itself is in a loop that runs before it, e.g., `b:=(X(b),)[1]` after `k+=1` under quantum control)
	foreach(a;0..atoms.length) if(atoms[a].parts.any!(p=>isEmpty(p))&&atomColor[a]>=0&&!inX(a,P))
		if(iota(atoms.length).any!(b=>inX(b,P)&&classicalUpdateOnDiv(b))) return null;
	foreach(k,ref it;ites) if(it.isWith){
		auto owner=atomColor[it.pseudo];
		auto ti=&ainfos[it.pseudo];
		foreach(a,ref at;atoms){
			if(!at.ites.canFind(k)||atomColor[a]==owner||owner==SHARED) continue;
			foreach(u;ainfos[a].uses) if(u in ti.defs&&u !in ti.strong) return null;
		}
		static if(language==silq) if(auto we=cast(WithExp)it.e){ // (a `const` local of the transformation that the code after the statement reads where the types of values of the body mention it, e.g., `m` of `with { const m:=t[0]; } do { q:=vector(m,dup(x)); }` in `s+=q.length`, which the analyzed code reads as `s+=m`: the loop of `s` would not have it)
			SetX!Id constLocals;
			void collect(Expression st){
				if(auto ce=cast(CompoundExp)st){ // (e.g., a lowered definition of a `const` local, see `ast.semantic_.defineSemantic`)
					if(!ce.blscope_) foreach(x;ce.s) collect(x);
					return;
				}
				if(auto de=cast(DefineExp)st) if(de.constLocal) visitStm(de.e1,(Expression y){ if(auto id=cast(Identifier)y) constLocals.insert(vname(id)); });
			}
			foreach(st;we.trans.s) collect(st);
			if(constLocals.length){
				foreach(a,ref at;atoms){
					if(a==it.pseudo||at.ites.canFind(k)) continue;
					foreach(u;ainfos[a].uses) if(u in constLocals) return null;
				}
				foreach(j,ref jt;ites){
					if(j==k||jt.ctx.canFind(k)) continue;
					foreach(u;jt.info.uses) if(u in constLocals) return null;
				}
			}
		}
	}
	// (the main loop gets the values of the other loops, which drop such an update: on the diverging path, it cannot use the
	// updated variable, e.g., `print(s)` after `s+=1` before an `assert(false)`)
	foreach(a;0..atoms.length){
		if(atomColor[a]==SHARED||inX(a,P)||!classicalUpdateOnDiv(a)) continue;
		auto updates=classicalUpdates(a);
		bool usesUpdate(ref StmInfo info){
			foreach(d;updates) if(d in info.uses) return true;
			return false;
		}
		auto ctx=atoms[a].ites;
		foreach(b;a+1..atoms.length){
			auto bctx=atoms[b].ites;
			if(!keepAtom(b,P)||bctx.length<ctx.length||bctx[0..ctx.length]!=ctx||atoms[b].inElse[0..ctx.length]!=atoms[a].inElse) continue;
			if(usesUpdate(ainfos[b])) return null;
			foreach(k;bctx[ctx.length..$]) if(usesUpdate(ites[k].info)) return null;
		}
	}
	bool iteHas(size_t k,int X){
		foreach(a,ref at;atoms) if(at.ites.canFind(k)&&inX(a,X)) return true;
		return false;
	}
	struct Log{
		Id var;
		size_t stm;
		int src,dst;
		Id name,tmp,ctr;
		Expression type;
		IndexExp access;
		size_t node;
		Expression bound;
		size_t wAt,rAt,level;
		size_t[] rnodes;
		bool primary=true;
		size_t ite=size_t.max;
		bool consume;
		size_t rLevel=size_t.max;
		Id slot;
		size_t count=size_t.max;
		Id cntVar;
		bool viaDummy;
		bool alias_;
	}
	Log[] logs;
	void addLog(Log l){
		if(l.rLevel==size_t.max) l.rLevel=l.level;
		if(!l.access&&l.slot==Id.init&&!l.consume&&l.rLevel==0&&l.count==size_t.max&&l.ite==size_t.max&&l.var!=Id.init&&l.type&&l.type.isClassical()){
			foreach_reverse(ref o;logs){
				if(o.alias_||o.var!=l.var||o.src!=l.src||o.dst!=l.dst||o.access||o.slot!=Id.init||o.rLevel!=0||o.count!=size_t.max||o.ite!=size_t.max||o.rAt>l.rAt) continue;
				bool redefined=false;
				foreach(a;o.rAt..l.rAt) if(l.var in ainfos[a].defs) redefined=true;
				if(redefined) break;
				l.tmp=o.tmp;
				l.alias_=true;
				l.primary=false;
				logs~=l;
				return;
			}
		}
		foreach(ref o;logs) if(o.primary&&o.var==l.var&&o.stm==l.stm&&o.wAt==l.wAt&&o.level==l.level&&!!o.access==!!l.access&&(!l.access||o.node==l.node)&&o.ite==l.ite&&o.count==l.count){
			l.name=o.name;
			l.primary=false;
			break;
		}
		if(l.rLevel==size_t.max) l.rLevel=l.level;
		if(l.rLevel) l.ctr=freshName();
		logs~=l;
	}
	bool available(Expression e){
		bool ok=true;
		visitStm(e,(Expression x){
			if(auto ce=cast(CallExp)x){
				if(auto ft=cast(FunTy)ce.e.type)
					if(!ft.isSquare&&ft.annotation<Annotation.qfree) ok=false;
			}else if(auto id=cast(Identifier)x){
				if(cast(DatDecl)id.meaning) return;
				if(colorOf(vname(id))!=NONE) ok=false;
				if(!id.constLookup&&!id.implicitDup&&id.type&&!id.type.isClassical()) ok=false;
			}
		});
		return ok;
	}
	bool isClassicalIte(size_t j){
		if(ites[j].isLoop||ites[j].isWith) return true;
		auto c=ites[j].heads[0];
		return c.type&&c.type.isClassical();
	}
	bool headsOK(size_t j,int Y,bool upTo){
		bool ok=true;
		foreach(h;ites[j].heads) visitStm(h,(Expression x){
			if(auto ce=cast(CallExp)x){
				if(auto ft=cast(FunTy)ce.e.type)
					if(!ft.isSquare&&ft.annotation<Annotation.qfree&&Y!=P) ok=false;
			}else if(auto id=cast(Identifier)x){
				if(cast(DatDecl)id.meaning) return;
				auto c=colorOf(vname(id));
				if(!native(c,Y)&&(!upTo||c>Y)) ok=false;
			}
		});
		return ok;
	}
	bool condOK(size_t j,int Y){
		if(!isClassicalIte(j)) return false;
		return headsOK(j,Y,false);
	}
	bool evalBy(size_t j,int Y){
		return headsOK(j,Y,false);
	}
	bool usable(size_t j,int Y){
		if(condOK(j,Y)) return true;
		if(!isClassicalIte(j)||!iteHas(j,Y)) return false;
		if(cast(WhileExp)ites[j].e) return logs.any!(l=>l.dst==Y&&l.count==j); // (replayed with the logged iteration counts)
		foreach(h;ites[j].heads) if(ites[j].info.nonQfree) return false;
		return headsOK(j,Y,true);
	}
	int bitSource(size_t j,int Y){
		if(ites[j].isLoop||ites[j].isWith||!isClassicalIte(j)) return NONE;
		int Z=NONE;
		bool ok=true;
		visitStm(ites[j].heads[0],(Expression x){
			if(auto id=cast(Identifier)x){
				if(cast(DatDecl)id.meaning) return;
				auto c=colorOf(vname(id));
				if(c==NONE) return;
				if(Z!=NONE&&c!=Z) ok=false;
				Z=c;
			}
		});
		if(ites[j].info.nonQfree){
			if(Z!=NONE&&Z!=P) ok=false;
			Z=P;
		}
		if(!ok||Z==NONE||Z>=Y||!condOK(j,Z)) return NONE;
		return Z;
	}
	SetX!Id definedBefore;
	foreach(i,s;stms){
		scope(exit) foreach(ai,ref a;atoms) if(a.stm==i) foreach(d;ainfos[ai].defs) definedBefore.insert(d);
		Expression[] nodes;
		bool[] conds;
		walkCond(s,false,(Expression x,bool c){ nodes~=x; conds~=c; });
		IdMapSX!(Expression,size_t) pos;
		foreach(n,x;nodes) pos[x]=n;
		auto owner=new int[](nodes.length), condOf=new int[](nodes.length);
		owner[]=-1;
		condOf[]=-1;
		size_t endOf(size_t j){
			size_t cnt=0;
			walkCond(ites[j].e,false,(Expression x,bool c){ cnt++; });
			return pos[ites[j].e]+cnt;
		}
		// positions of the definitions, in half-steps: an atom that `hoistLocal` moved out of quantum conditionals runs before
		// the outermost one, or after it (then it counts as the end of that conditional)
		MapX!(Id,size_t[]) defPos;
		bool definedIn(Id v,size_t start,size_t end){ return defPos.get(v,[]).any!(d=>2*start<d&&d<2*end); }
		foreach(ai,ref a;atoms) if(a.stm==i){
			if(a.e !in isExtractAtom) foreach(part;a.parts)
				walkCond(part,false,(Expression x,bool c){
					if(auto p=pos.getPtr(x)) owner[*p]=cast(int)ai;
				});
			Expression key=a.parts[0];
			if(key !in pos) key=replacedBy[key];
			auto at=2*pos[key]+1;
			if(auto q=hoistedFrom.getPtr(ai)){
				auto after=atoms[0..ai].any!(b=>b.ites.canFind(*q));
				at=after?2*endOf(*q)-1:2*pos[ites[*q].e];
			}
			foreach(d;ainfos[ai].defs) defPos[d]=defPos.get(d,[])~at;
		}
		foreach(ai,ref a;atoms) if(a.stm==i&&a.e in isExtractAtom) // (the arguments of an extracted call)
			walkCond(a.parts[0],false,(Expression x,bool c){
				if(x !is a.parts[0]) if(auto p=pos.getPtr(x)) owner[*p]=cast(int)ai;
			});
		foreach(k,ref it;ites) if(it.stm==i)
			foreach(h;it.heads)
				walkCond(h,false,(Expression x,bool c){
					if(auto p=pos.getPtr(x)) condOf[*p]=cast(int)k;
				});
		size_t[2][] needBits;
		bool place(size_t n,int Y,Id[] vars,bool classical,out size_t level,out size_t wAt,out size_t rAt,out size_t rLevel,out bool slot){ // (`vars`: the variables that the logged value reads)
			bool inside(size_t start,size_t end){ return vars.any!(v=>definedIn(v,start,end)); }
			size_t[] chain;
			size_t at;
			if(owner[n]>=0){
				chain=atoms[owner[n]].ites;
				at=owner[n];
			}else{
				chain=ites[condOf[n]].ctx;
				at=ites[condOf[n]].first;
			}
			level=rLevel=chain.length;
			wAt=rAt=at;
			slot=false;
			size_t regionStart(size_t dd){
				size_t b=at;
				bool same(size_t x){
					auto c=atoms[x].ites;
					return atoms[x].stm==i&&c.length>dd&&c[0..dd+1]==chain[0..dd+1];
				}
				while(b>0&&same(b-1)) b--;
				return b;
			}
			size_t[2][] bits;
			foreach(dd,j;chain){
				bool q=!isClassicalIte(j);
				if(!q&&usable(j,Y)) continue;
				if(!q&&bitSource(j,Y)!=NONE){
					bits~=[j,cast(size_t)Y];
					continue;
				}
				bool loopBelow=chain[dd..$].any!(k=>ites[k].isLoop);
				bool ins=inside(pos[ites[j].e],loopBelow?endOf(j):n);
				if(ins&&(!q||loopBelow)) return false;
				rLevel=dd;
				rAt=regionStart(dd);
				if(!ins){
					level=dd;
					wAt=rAt;
					break;
				}
				if(classical) return false; // (a slot cannot pass a classical value out of a quantum conditional)
				slot=true;
				foreach(d2;dd..chain.length){
					auto k=chain[d2];
					if(evalBy(k,Y)||isClassicalIte(k)&&bitSource(k,Y)!=NONE) continue;
					if(inside(pos[ites[k].e],n)) return false;
					level=d2;
					wAt=regionStart(d2);
					break;
				}
				foreach(d2;dd..level) if(isClassicalIte(chain[d2])&&!condOK(chain[d2],Y)) bits~=[chain[d2],cast(size_t)Y];
				break;
			}
			foreach(ai,_;hoistedFrom) if(ai<at&&atoms[ai].stm==i&&vars.any!(v=>v in ainfos[ai].defs)&&atoms[ai].ites.any!(k=>chain[level..$].canFind(k))) return false; // (a definition that `hoistLocal` moved out of a quantum conditional remains within its classical conditionals, also those that the log is not within, e.g., of `x3` in `if a { if x1<1 { x3:=i+1; if x3>=10 { assert(false); } } }`)
			needBits~=bits;
			return true;
		}
		int[] xs=atoms.enumerate.filter!(a=>a.value.stm==i).map!(a=>atomColor[a.index]).filter!(c=>c>=0).array;
		if(xs.any!(c=>c>P)||atoms.enumerate.any!(a=>a.value.stm==i&&atomColor[a.index]==LSH)) xs~=P;
		foreach(c;P+1..cast(int)classDeps.length+1) if(atoms.enumerate.any!(a=>a.value.stm==i&&atomColor[a.index]==LSH)) xs~=c;
		xs=xs.sort.uniq.array;
		foreach(X;xs){
			SetX!Expression condCovered;
			foreach(k,ref it;ites){
				auto we=cast(WhileExp)it.e;
				if(it.stm!=i||!we||!iteHas(k,X)) continue;
				int Y=NONE;
				bool ok=true;
				Id[] vars;
				visitStm(we.cond,(Expression x){
					if(auto id=cast(Identifier)x){
						if(cast(DatDecl)id.meaning) return;
						auto c=colorOf(vname(id));
						if(native(c,X)) return;
						if(Y!=NONE&&c!=Y) ok=false;
						Y=c;
						vars~=vname(id);
					}
				});
				if(it.info.nonQfree&&X!=P){
					if(Y!=NONE&&Y!=P) ok=false;
					Y=P;
				}
				if(Y==NONE) continue;
				if(!ok||Y>X||!condOK(k,Y)) return null;
				auto n=pos[we.cond];
				size_t level,wAt,rAt,rLevel;
				bool slot;
				if(!place(n,Y,vars,true,level,wAt,rAt,rLevel,slot)) return null;
				if(slot||level!=it.ctx.length||rLevel!=level) return null;
				auto l=Log(Id.init,i,Y,X,freshName(),freshName(),Id.init,ℕt(true),null,n,null,wAt,rAt,level);
				l.count=k;
				l.cntVar=freshName();
				addLog(l);
				visitStm(we.cond,(Expression x){ condCovered.insert(x); });
			}
			foreach(k,ref it;ites){
				if(it.stm!=i||it.isLoop||it.isWith||!iteHas(k,X)||!isClassicalIte(k)) continue;
				int Y=NONE;
				bool ok=true;
				Id[] vars;
				visitStm(it.heads[0],(Expression x){
					if(auto id=cast(Identifier)x){
						if(cast(DatDecl)id.meaning) return;
						auto c=colorOf(vname(id));
						if(native(c,X)) return;
						if(Y!=NONE&&c!=Y) ok=false;
						Y=c;
						vars~=vname(id);
					}
				});
				if(it.info.nonQfree&&X!=P){
					if(Y!=NONE&&Y!=P) ok=false;
					Y=P;
				}
				if(!ok||Y==NONE||Y>=X||!condOK(k,Y)) continue;
				static if(language==silq) if(cast(IteExp)it.e&&!it.info.nonQfree&&evaluatesAgain(it.heads[0])){ // (its variables are logged instead, if a branch reads one of them or a value whose type mentions one)
					bool classicalVars=true,read=false;
					visitStm(it.heads[0],(Expression x){
						if(auto id=cast(Identifier)x) if(vars.canFind(vname(id))&&(!id.type||!id.type.isClassical())) classicalVars=false;
					});
					if(classicalVars) foreach(ai,ref a;atoms) if(!read&&a.stm==i&&inX(ai,X)&&a.ites.canFind(k)) visitStm(a.e,(Expression x){
						auto id=cast(Identifier)x;
						if(!id||cast(DatDecl)id.meaning) return;
						if(vars.canFind(vname(id))||id.type&&id.type.freeIdentifiers.any!(y=>vars.canFind(vname(y)))) read=true;
					});
					if(read) continue;
				}
				auto n=pos[it.heads[0]];
				size_t level,wAt,rAt,rLevel;
				bool slot;
				if(!place(n,Y,vars,true,level,wAt,rAt,rLevel,slot)) continue;
				auto l=Log(Id.init,i,Y,X,freshName(),freshName(),Id.init,it.heads[0].type,null,n,null,wAt,rAt,level);
				l.ite=k;
				l.rLevel=rLevel;
				if(slot) l.slot=freshName();
				addLog(l);
				visitStm(it.heads[0],(Expression x){ condCovered.insert(x); });
			}
			bool inScope(size_t n){
				if(owner[n]>=0) return inX(owner[n],X);
				if(condOf[n]>=0) return iteHas(condOf[n],X);
				return false;
			}
			SetX!Id uses,nonConst,consumed;
			MapX!(Id,Expression) types;
			foreach(ai,ref a;atoms) if(a.stm==i&&inX(ai,X)){
				foreach(u;ainfos[ai].uses) uses.insert(u);
				foreach(u;ainfos[ai].nonConst) nonConst.insert(u);
				foreach(u;ainfos[ai].consumed) consumed.insert(u);
				foreach(u,t;ainfos[ai].types) types[u]=t;
			}
			foreach(u;uses){
				auto Y=colorOf(u);
				if(Y<0||native(Y,X)||u in isCondVar) continue;
				if(Y>X) return null;
				bool consume=!!(u in consumed);
				// A late atom also runs in the main loop (on copies of the lifted state), which consumes the quantum value
				// there; the late loop could only receive a copy of it, which cannot be uncomputed after the main loop.
				if(consume&&X>P&&Y==P) return null;
				foreach(n,x;nodes) if(condOf[n]>=0&&cast(WhileExp)ites[condOf[n]].e&&inScope(n)&&x !in condCovered)
					if(auto id=cast(Identifier)x) if(vname(id)==u) return null;
				struct Group{
					size_t wAt,rAt,level,rLevel;
					bool slot;
					size_t[] reads;
					bool viaDummy;
				}
				Group[] groups;
				bool anchor(size_t n){
					size_t level,wAt,rAt,rLevel;
					bool slot;
					auto uty=u in isCarried?carriedType.get(u,null):types.get(u,null);
					if(!place(n,Y,[u],!uty||uty.isClassical(),level,wAt,rAt,rLevel,slot)) return false;
					if(consume&&(slot||owner[n]<0||level!=atoms[owner[n]].ites.length||wAt!=owner[n])) return false;
					bool viaDummy=false;
					if(slot&&u !in isCarried){
						auto chain=owner[n]>=0?atoms[owner[n]].ites:ites[condOf[n]].ctx;
						auto qk=chain[rLevel];
						auto rd=owner[n]>=0?owner[n]:ites[condOf[n]].first;
						bool avail=!!(u in definedBefore);
						foreach(bj,ref b;atoms) if(bj<rd&&b.stm==i&&u in ainfos[bj].defs&&!b.ites.canFind(qk)) avail=true;
						if(!avail){
							auto ty=types.get(u,null);
							if(!ty||!isQuantum(ty)) return false;
							viaDummy=true;
						}
					}
					foreach(ref g;groups) if(g.wAt==wAt&&g.level==level&&g.rLevel==rLevel){
						g.reads~=n;
						g.viaDummy|=viaDummy;
						return true;
					}
					if(!slot&&!consume&&u in classical||!slot&&!consume&&types.get(u,null)&&types[u].isClassical()){
						auto at=owner[n]>=0?owner[n]:ites[condOf[n]].first;
						foreach(ref g;groups){
							if(g.slot||g.viaDummy) continue;
							auto c0=atoms[g.rAt].ites;
							if(g.rLevel>c0.length) continue;
							bool same=g.rAt<=at;
							foreach(b;g.rAt..at+1) if(same){
								auto cb=atoms[b].ites;
								if(atoms[b].stm!=i||cb.length<g.rLevel||cb[0..g.rLevel]!=c0[0..g.rLevel]||atoms[b].inElse[0..g.rLevel]!=atoms[g.rAt].inElse[0..g.rLevel]) same=false;
							}
							if(!same) continue;
							auto first=g.reads[0];
							if(definedIn(u,first,n)) continue;
							auto cn=owner[n]>=0?atoms[owner[n]].ites:ites[condOf[n]].ctx;
							bool redefined=false; // (by a later iteration of a loop that the shared read is outside of)
							foreach(k;cn[min(g.rLevel,cn.length)..$]) if(ites[k].isLoop){
								auto start=pos[ites[k].e],end=endOf(k);
								if(definedIn(u,start,end)) redefined=true;
							}
							if(redefined) continue;
							g.reads~=n;
							return true;
						}
					}
					groups~=Group(wAt,rAt,level,rLevel,slot,[n],viaDummy);
					return true;
				}
				SetX!Expression covered;
				foreach(n,x;nodes){
					if(x in covered||x in condCovered||!inScope(n)) continue;
					if(auto f=extracted.getPtr(x)){
						if(*f==u&&!anchor(n)) return null;
						continue;
					}
					if(auto id=cast(Identifier)x){
						if(vname(id)==u&&!anchor(n)) return null;
						continue;
					}
					auto ie=cast(IndexExp)x;
					if(!ie) continue;
					Expression r=ie;
					while(auto je=cast(IndexExp)r){
						covered.insert(je);
						r=je.e;
					}
					auto rid=cast(Identifier)r;
					if(!rid||vname(rid)!=u) continue;
					covered.insert(rid);
					if(!anchor(n)) return null;
				}
				foreach(ref g;groups){
					Log[] elems;
					size_t[] rnodes;
					bool whole=false;
					foreach(n;g.reads){
						if(nodes[n] in extracted){
							rnodes~=n;
							whole=true;
							continue;
						}
						if(auto id=cast(Identifier)nodes[n]){
							rnodes~=n;
							whole=true;
							continue;
						}
						IndexExp[] chain;
						Expression r=nodes[n];
						while(auto je=cast(IndexExp)r){
							chain~=je;
							r=je.e;
						}
						rnodes~=pos[r];
						if(consume||wholeLogs||isIndexedInTypes(u)){
							whole=true;
							continue;
						}
						IndexExp acc=null;
						foreach_reverse(c;chain){
							if(!available(c.a)||!c.type) break;
							acc=c;
						}
						if(!acc){
							whole=true;
							continue;
						}
						Expression bound=null;
						if(conds[n]&&g.slot||g.viaDummy){
							whole=true;
							continue;
						}
						if(conds[n]){
							if(acc!is chain[$-1]||!acc.a.type||!isSubtype(acc.a.type,ℤt(true))){
								whole=true;
								continue;
							}
							if(auto ft=isFixedIntTy(acc.e.type)) bound=ft.bits;
							else if(cast(ArrayTy)acc.e.type||cast(VectorTy)acc.e.type) bound=acc.e;
							else{
								whole=true;
								continue;
							}
						}
						auto el=Log(u,i,Y,X,freshName(),freshName(),Id.init,acc.type,acc,pos[acc],bound,g.wAt,g.rAt,g.level);
						el.rLevel=g.rLevel;
						if(g.slot) el.slot=freshName();
						elems~=el;
					}
					if(whole||consume){
						auto ty=u in isCarried?carriedType.get(u,null):types.get(u,null);
						if(!ty) return null;
						auto l=Log(u,i,Y,X,freshName(),freshName(),Id.init,ty,null,0,null,g.wAt,g.rAt,g.level,rnodes);
						l.consume=consume;
						l.rLevel=g.rLevel;
						if(g.slot) l.slot=freshName();
						l.viaDummy=g.viaDummy;
						addLog(l);
					}else foreach(l;elems) addLog(l);
				}
			}
		}
		for(size_t b=0;b<needBits.length;b++){
			auto j=needBits[b][0];
			int Y=cast(int)needBits[b][1];
			if(logs.any!(l=>l.stm==i&&l.ite==j&&l.dst==Y)) continue;
			auto Z=bitSource(j,Y);
			if(Z==NONE) return null;
			Id[] vars;
			visitStm(ites[j].heads[0],(Expression x){
				if(auto id=cast(Identifier)x) if(colorOf(vname(id))!=NONE) vars~=vname(id);
			});
			auto n=pos[ites[j].heads[0]];
			size_t level,wAt,rAt,rLevel;
			bool slot;
			if(!place(n,Z,vars,true,level,wAt,rAt,rLevel,slot)) return null;
			auto l=Log(Id.init,i,Z,Y,freshName(),freshName(),Id.init,ites[j].heads[0].type,null,n,null,wAt,rAt,level);
			l.ite=j;
			l.rLevel=rLevel;
			if(slot) l.slot=freshName();
			addLog(l);
		}
	}
	SetX!Id changedInLoop;
	foreach(ref inf;ainfos) foreach(d;inf.defs) changedInLoop.insert(d);
	static if(is(T==ForExp)) changedInLoop.insert(loop.loopVar.name.id);
	foreach(ref l;logs){ // (the logs are defined before the loop)
		if(!l.primary||!l.type) continue;
		bool ok=true;
		l.type.freeVarsImpl((Identifier id){
			if(varName(id) in changedInLoop) ok=false;
			return 0;
		});
		if(!ok) return null;
	}
	auto loc=loop.loc;
	Identifier mkId(Id n){
		auto r=mk!Identifier(loc,n);
		return r;
	}
	Expression annot(Expression e,Expression t){
		auto r=mk!TypeAnnotationExp(loc,e,t,TypeAnnotationType.annotation);
		return r;
	}
	Expression define(Expression l,Expression r){
		auto d=mk!DefineExp(loc,l,r);
		return d;
	}
	Expression dummyOf(Expression ty){
		auto r=mk!CallExp(loc,mkId(Id.s!"__dummy"),ty,false,false);
		return r;
	}
	Expression defaultOf(Expression ty){ return defaultValue(ty,loc); } // (a value of type `ty` for a path that the original loop does not continue on)
	Expression dupOf(Expression e){
		auto r=mk!CallExp(loc,mkId(Id.s!"dup"),e,false,false);
		return r;
	}
	Expression[] stmts;
	static if(is(T==ForExp)){
		auto lo=freshName(),hi=freshName(),st=range.step?freshName():Id.init;
		// (the bounds are not evaluated again, see `lowerLoopImpl`)
		stmts~=define(mkId(lo),annot(range.left,range.left.type));
		if(range.step) stmts~=define(mkId(st),annot(range.step,range.step.type));
		stmts~=define(mkId(hi),annot(range.right,range.right.type));
	}else static if(is(T==RepeatExp)){
		auto num=freshName();
		if(!isEmpty(loop)) stmts~=define(mkId(num),annot(loop.num,loop.num.type)); // (not evaluated again, see `lowerLoopImpl`)
	}else{
		auto num=freshName();
		stmts~=define(mkId(num),annot(LiteralExp.makeInteger(0),ℕt(true)));
	}
	MapSX!(Id,Id) fNames;
	foreach(i,p;carried[0]) if(rank[classOf[i]]>P) fNames[p[1].name.id]=freshName();
	bool checkedForget(size_t a){ // (a forget that the program states and that may fail, e.g., `forget(c=0:𝔹)` after `c:=1:𝔹`, as in `dce`)
		auto fe=cast(ForgetExp)atoms[a].e;
		return fe&&fe.written&&!cannotFail(fe);
	}
	bool skip(int X){ return !iota(atoms.length).any!(a=>atomColor[a]==X&&!dropped(a,X))&&!(X==P&&atomColor.any!(c=>c>P))&&!logs.any!(l=>l.src==X&&l.primary)&&!(X==P&&iota(atoms.length).any!(a=>inSharedWhile(a)||atomColor[a]==SHARED&&checkedForget(a))); }
	auto counting=cast(int)max(0,iota(cast(int)classDeps.length+1).countUntil!(X=>!skip(X))); // (for a `while` loop: the first loop, which evaluates the condition and counts the iterations, e.g., the main loop for `while k<2 { if n>0 { …; assert(false); } }`)
	foreach(X;0..cast(int)classDeps.length+1){
		if(skip(X)&&!(is(T==WhileExp)&&X==counting)) continue;
		if(X==P) foreach(v,fv;fNames) stmts~=define(mkId(fv),dupOf(mkId(v)));
		bool readsLogs=logs.any!(l=>l.dst==X&&!l.rLevel);
		Id counter;
		if(readsLogs){
			counter=freshName();
			stmts~=define(mkId(counter),annot(LiteralExp.makeInteger(0),ℕt(true)));
		}
		foreach(l;logs) if(l.dst==X&&l.rLevel) stmts~=define(mkId(l.ctr),annot(LiteralExp.makeInteger(0),ℕt(true)));
		foreach(l;logs) if(l.src==X&&l.primary){
			auto empty=new VectorExp([]);
			empty.loc=loc;
			auto ety=l.access?arrayTy(l.type):l.type;
			stmts~=define(mkId(l.name),annot(empty,arrayTy(ety)));
		}
		Expression logEntry(Log l,scope Expression delegate(Expression) cpCond){ // (`cpCond`: copies a condition as the loop evaluates it, e.g., with the value of an extracted call)
			if(l.ite!=size_t.max) return dupOf(cpCond(ites[l.ite].heads[0]));
			if(!l.access) return dupOf(mkId(l.var));
			auto one=new VectorExp([dupOf(vcopy(l.access))]);
			one.loc=loc;
			return one;
		}
		Expression appendOf(Log l,Expression e){
			auto v=new VectorExp([e]);
			v.loc=loc;
			auto app=mk!CatAssignExp(loc,mkId(l.name),v);
			return app;
		}
		Expression[] appendLog(Log l,scope Expression delegate(Expression) cpCond){
			Expression append(Expression e){ return appendOf(l,e); }
			if(l.slot!=Id.init) return [define(mkId(l.slot),logEntry(l,cpCond))];
			if(!l.access||!l.bound) return [append(logEntry(l,cpCond))];
			auto one=logEntry(l,cpCond);
			Expression bound=vcopy(l.bound);
			if(l.bound is l.access.e){
				auto len=mk!Identifier(loc,Id.s!"length");
				bound=new FieldExp(bound,len);
				bound.loc=loc;
			}
			Expression cond=mk!LtExp(loc,vcopy(l.access.a),bound);
			if(!isSubtype(l.access.a.type,ℕt(true))){
				auto zero=LiteralExp.makeInteger(0);
				zero.loc=loc;
				auto nonneg=mk!GeExp(loc,vcopy(l.access.a),zero);
				cond=new AndThenExp(nonneg,cond);
				cond.loc=loc;
			}
			auto none=new VectorExp([]);
			none.loc=loc;
			auto then=new CompoundExp([append(one)]);
			then.loc=loc;
			auto othw=new CompoundExp([append(annot(none,arrayTy(l.type)))]);
			othw.loc=loc;
			auto ite=mk!IteExp(loc,cond,then,othw);
			return [ite];
		}
		Expression[] readLog(Log l){
			auto idx=mk!IndexExp(loc,mkId(l.name),mkId(l.rLevel?l.ctr:counter));
			Expression[] r=[define(mkId(l.tmp),dupOf(idx))];
			if(l.rLevel){
				auto inc=mk!AddAssignExp(loc,mkId(l.ctr),LiteralExp.makeInteger(1));
				r~=inc;
			}
			return r;
		}
		auto anyway=new bool[](atoms.length); // (the shared atoms that this loop runs whether or not it uses what they define)
		foreach(a;0..atoms.length) if(atomColor[a]==SHARED){
			auto inf=&ainfos[a];
			anyway[a]=!inf.isForget&&(inf.effects||inf.nonQfree||!atomCannotFail(a))||X==P&&(checkedForget(a)||inSharedWhile(a)); // (the main loop runs a forget that the program states, with the atoms that compute what it forgets)
		}
		bool hasIn(size_t k){ // (also a nested loop all of whose atoms are shared, if this loop runs one of them anyway, e.g., `repeat 1 { c:=1:𝔹; forget(c=0:𝔹); }`: their conditions only read shared values)
			foreach(a,ref at;atoms) if((inX(a,X)||anyway[a])&&at.ites.canFind(k)) return true;
			foreach(l;logs){
				if(l.src==X&&l.primary&&atoms[l.wAt].ites[0..l.level].canFind(k)) return true;
				if(l.dst==X&&atoms[l.rAt].ites[0..l.rLevel].canFind(k)) return true;
			}
			return false;
		}
		// A shared atom is only replicated into the loops that use what it defines: otherwise, a loop computing lifted state
		// could read quantum variables that the lifted state does not depend on, as the results of the recursive function the
		// loop is lowered to depend on all of its arguments.
		auto neededShared=new bool[](atoms.length);
		static bool intersect(ref SetX!Id x,ref SetX!Id y){
			foreach(n;x) if(n in y) return true;
			return false;
		}
		SetX!Id evaluated; // (read by the conditions of the loops and conditionals in this loop and by the logs it writes)
		foreach(k,ref it;ites) if(hasIn(k)) foreach(u;it.info.uses) evaluated.insert(u);
		foreach(l;logs) if(l.src==X&&l.primary){
			if(l.ite!=size_t.max) foreach(u;ites[l.ite].info.uses) evaluated.insert(u);
			foreach(e;only(l.access,l.bound)) visitStm(e,(Expression x){ if(auto id=cast(Identifier)x) evaluated.insert(vname(id)); });
		}
		foreach(a;0..atoms.length){
			if(atomColor[a]!=SHARED) continue;
			auto inf=&ainfos[a];
			if(anyway[a]) neededShared[a]=true; // (not removed)
			foreach(l;logs) if(l.src==X&&l.var in inf.defs) neededShared[a]=true;
			if(!inf.isForget&&intersect(inf.defs,evaluated)) neededShared[a]=true;
		}
		static if(language==silq) foreach(k,ref it;ites) if(it.isWith&&atomColor[it.pseudo]==SHARED) if(auto we=cast(WithExp)it.e) if(!inverseCannotFail(we)) // (its body changes what the inverse of the transformation checks, e.g., `0:𝔹⊕=1`: it runs with the transformation, see `atomCannotFail`)
			foreach(b;0..atoms.length) if(atomColor[b]==SHARED&&atoms[b].ites.canFind(k)) neededShared[b]=true;
		for(bool changed=true;changed;){
			changed=false;
			foreach(a;0..atoms.length){
				if(atomColor[a]!=SHARED||neededShared[a]) continue;
				if(ainfos[a].isForget){ // (a shared forget is dropped with the shared atoms computing what it forgets)
					bool computed=false,needed=false;
					foreach(b;0..atoms.length){
						if(b==a||atomColor[b]!=SHARED||ainfos[b].isForget) continue;
						if(!intersect(ainfos[a].defs,ainfos[b].defs)) continue; // (`defs`: the forgotten variables)
						computed=true;
						needed|=neededShared[b];
					}
					if(!computed||needed){
						neededShared[a]=true;
						changed=true;
					}
					continue;
				}
				foreach(b;0..atoms.length){
					if(b==a||!keepAtom(b,X)) continue;
					if(atomColor[b]==SHARED&&(!neededShared[b]||ainfos[b].isForget&&!checkedForget(b))) continue; // (see above)
					if(!intersect(ainfos[a].defs,ainfos[b].uses)) continue;
					neededShared[a]=true;
					changed=true;
					break;
				}
			}
		}
		bool keepIn(size_t a,int X){
			if(!keepAtom(a,X)) return false;
			if(atomColor[a]!=SHARED) return true;
			if(!neededShared[a]) return false;
			foreach_reverse(k;atoms[a].ites) if(ites[k].isLoop) return hasIn(k);
			return true;
		}
		foreach(a;0..atoms.length){ // (a needed shared atom in a nested loop that does not run here is dropped)
			if(atomColor[a]!=SHARED||!neededShared[a]||ainfos[a].isForget||keepIn(a,X)) continue;
			auto defs=&ainfos[a].defs;
			foreach(b;0..atoms.length) if(b!=a&&keepIn(b,X)&&intersect(*defs,ainfos[b].uses)) return null;
			foreach(k,ref it;ites) if(hasIn(k)&&intersect(*defs,it.info.uses)) return null;
			foreach(l;logs) if(l.src==X&&l.var in *defs) return null;
		}
		Expression[] bdy;
		SetX!Id bodyLocals; // (defined by earlier statements)
		SetX!Id capturedAway; // (consumed by the closures of earlier atoms, since their last definitions, see `StmInfo.capturedAway`)
		foreach(i,s;stms){
			Expression[] nodes;
			walkCond(s,false,(Expression x,bool c){ nodes~=x; });
			IdMapSX!(Expression,Id) elemOf,renameOf;
			foreach(l;logs) if(l.stm==i&&l.dst==X){
				if(l.access) elemOf[nodes[l.node]]=l.tmp;
				else foreach(n;l.rnodes) renameOf[nodes[n]]=l.tmp;
			}
			foreach(n;nodes) if(auto v=versionOf.getPtr(n)) if(n !in renameOf) renameOf[n]=*v;
			bool ok=true;
			void renameItrans(Expression c,MapSX!(Id,Id) names){
				if(!names.length) return;
				walkShallow(c,(Expression x){
					if(auto we=cast(WithExp)x) if(we.itrans)
						walkShallow(we.itrans,(Expression y){
							if(auto le=cast(LambdaExp)y) updateLambdaDefinition(le); // (as in the copy itself)
							if(auto id=cast(Identifier)y) if(auto t=names.getPtr(id.id)) id.id=*t;
						});
				});
			}
			void renameSkipped(Expression c,MapSX!(Id,Id) names){
				if(!names.length) return;
				void ren(Expression y){
					visitStm(y,(Expression z){
						if(auto id=cast(Identifier)z) if(auto t=names.getPtr(id.id)) id.id=*t;
					});
				}
				walkShallow(c,(Expression x){
					if(auto tae=cast(TypeAnnotationExp)x) ren(tae.t);
					else if(auto ce=cast(CallExp)x) if(ce.isSquare) ren(ce.arg);
				});
			}
			Expression cp0(Expression o){
				Expression.CopyArgs cargs;
				Expression[2][] calls; // (and their copies)
				cargs.postCopy=(Expression x,Expression y){ if(cast(CallExp)x) calls~=[x,y]; };
				auto c=o.copy(cargs);
				scope(success) static if(language==silq) foreach(p;calls) if(p[0] !in extracted) coerceKnownLengths(p[0],p[1]);
				Expression[] on,cn;
				walkShallow(o,(Expression x){ on~=x; });
				walkShallow(c,(Expression x){ cn~=x; });
				if(on.length!=cn.length){
					MapSX!(Id,Id) names;
					foreach(x;on){
						if(x in elemOf||x in extracted||x in versionOf) ok=false;
						if(auto t=renameOf.getPtr(x)) if(auto id=cast(Identifier)x) names[vname(id)]=*t;
						FunctionDef fd=cast(FunctionDef)x;
						if(auto le=cast(LambdaExp)x) fd=le.fd;
						if(fd) foreach(decl;fd.capturedDecls) foreach(id;fd.captures[decl]) if(auto t=renameOf.getPtr(id)) names[varName(id)]=*t; // (the name in the copy, also of a capture with versions)
					}
					if(names.length){
						import ast.substitute:statementFreeVarsImpl;
						statementFreeVarsImpl(c,(Identifier y){
							if(auto t=names.getPtr(y.id)) y.id=*t;
							return 0;
						});
						updateLambdaDefinitions(c);
					}
					return c;
				}
				MapSX!(Id,Id) itransNames;
				foreach(k,x;on){
					FunctionDef ofd,cfd;
					if(auto le=cast(LambdaExp)x){
						ofd=le.fd;
						cfd=(cast(LambdaExp)cn[k]).fd;
					}else if(auto fd=cast(FunctionDef)x){
						ofd=fd;
						cfd=cast(FunctionDef)cn[k];
					}
					if(ofd) foreach(decl;ofd.capturedDecls) foreach(id;ofd.captures[decl]){
						if(auto t=renameOf.getPtr(id)){
							import ast.substitute:functionDefFreeVarsImpl;
							auto name=varName(id),tmp=*t; // (the name in the copy, also of a capture with versions, e.g., `w` in `w:=X(w); w:=X(w); w:=(λ()⇒X(w))();`)
							functionDefFreeVarsImpl(cfd,(Identifier y){
								if(y.id==name) y.id=tmp;
								return 0;
							});
						}
					}
					if(ofd){
						if(auto le=cast(LambdaExp)cn[k]) updateLambdaDefinition(le);
						else updateLambdaDefinitions(cfd);
					}
					if(auto t=elemOf.getPtr(x)){
						auto ie=cast(IndexExp)cn[k];
						ie.e=mkId(*t);
						ie.a=LiteralExp.makeInteger(0);
						ie.a.loc=loc;
					}
					if(auto f=extracted.getPtr(x)) if(o !in isExtractAtom){
						auto ce=cast(CallExp)cn[k];
						auto name=renameOf.get(x,*f);
						ce.e=mkId(Id.s!"dup");
						ce.arg=mkId(name);
						ce.isSquare=false;
						continue;
					}
					if(auto t=renameOf.getPtr(x)){
						itransNames[vname(cast(Identifier)x)]=*t;
						(cast(Identifier)cn[k]).id=*t;
					}
				}
				visitStm(o,(Expression x){
					if(auto t=renameOf.getPtr(x)) if(auto id=cast(Identifier)x) itransNames[vname(id)]=*t;
				});
				renameItrans(c,itransNames);
				renameSkipped(c,itransNames);
				return c;
			}
			Expression cp(Expression o){
				auto c=cp0(o);
				if(X==P&&fNames.length){
					import ast.substitute:statementFreeVarsImpl;
					statementFreeVarsImpl(c,(Identifier y){
						if(auto t=fNames.getPtr(y.id)) y.id=*t;
						return 0;
					});
					walkShallow(c,(Expression x){
						if(auto id=cast(Identifier)x) if(auto t=fNames.getPtr(id.id)) id.id=*t;
					});
					updateLambdaDefinitions(c);
					renameItrans(c,fNames);
				}
				return c;
			}
			struct Frame{
				size_t ite;
				bool inElse;
				Expression copy;
				CompoundExp block;
				SetX!Id locals;
				Expression[] thenPre,elsePre,after,post;
				MapX!(Id,Expression) branchDefs; // (the variables that the branch defines and that are not defined before, with their types)
				bool divCont; // (whether the other branch of a classical conditional diverges in the original loop, see `continuing`)
				SetX!Id thenDefs; // (of the `then` branch, for the `else` branch)
				SetX!Id thenLocals; // (defined at the top level of the `then` branch, for the `else` branch)
				Id[] pending; // (for an `else` branch that diverges in the original loop: defined at its end, see `continuing`)
				MapX!(Id,Expression) pendingTypes;
			}
			Frame[] open;
			Expression[] top;
			SetX!Id topLocals,outOfScope;
			SetX!Id consumedInStm; // (by the atoms of this statement so far, see below)
			void emit(Expression e){
				if(!open.length) top~=e;
				else open[$-1].block.s~=e;
			}
			MapSX!(size_t,SetX!Id) closedLocals;
			SetX!size_t closedLoops;
			struct Closed{
				IteExp copy;
				bool inElse;
				size_t ite;
			}
			MapSX!(Id,Closed) closedIn,extended;
			bool divergesOtherwise(size_t k,bool inElse){ // (then this loop does not contain the diverging statements, which have no results: they are part of the main loop, see `colorAtoms`)
				if(X==P||ites[k].isLoop||ites[k].isWith||quantumIte(k)) return false;
				auto ite=cast(IteExp)ites[k].e;
				auto other=inElse?ite.then:ite.othw;
				return other&&definitelyReturns(other);
			}
			bool usedLater(Id u,size_t from){ // (by the atoms of this loop from `from` on, before they define `u` again)
				foreach(b;from..atoms.length){
					if(b in isPseudo||!keepIn(b,X)||dropped(b,X)) continue;
					if(u in ainfos[b].uses) return true;
					if(u in ainfos[b].defs) return false;
				}
				return false;
			}
			// The variables that a branch defines are available after the conditional in the original loop if the other
			// branch diverges. This loop continues there (see `Div`): there, it defines those that it uses later with dummy
			// values.
			Id[] continuing(ref Frame f,size_t from,ref SetX!Id otherDefs){
				Id[] r;
				foreach(u,ty;f.branchDefs) if(u !in otherDefs&&usedLater(u,from)) r~=u;
				r.sort!((a,b)=>a.str<b.str);
				return r;
			}
			void defineContinuing(Id[] names,ref MapX!(Id,Expression) types,CompoundExp other,ref Frame f,bool contElse){
				foreach(u;names){
					auto ty=types.get(u,null);
					auto v=defaultOf(ty);
					if(v) ty.freeVarsImpl((Identifier id){
						if(varName(id) in changedInLoop) v=null; // (the type depends on the path)
						return 0;
					});
					if(!v){
						ok=false;
						continue;
					}
					other.s~=define(mkId(u),v);
					if(open.length) open[$-1].locals.insert(u); // (`f` is closed: the enclosing block)
					else topLocals.insert(u);
					outOfScope.remove(u);
					f.locals.remove(u);
					if(!ty.isClassical()) extended[u]=Closed(cast(IteExp)f.copy,contElse,f.ite);
				}
			}
			void popFrame(size_t from){
				auto f=open[$-1];
				open=open[0..$-1];
				f.block.s~=f.post;
				if(auto cite=cast(IteExp)f.copy){
					if(f.pending.length){ // (the `then` branch continues)
						SetX!Id defined;
						foreach(u,ty;f.branchDefs) defined.insert(u);
						defineContinuing(f.pending.filter!(u=>u !in defined).array,f.pendingTypes,f.block,f,false);
					}
					if(f.divCont){
						SetX!Id none;
						auto names=continuing(f,from,f.inElse?f.thenDefs:none);
						if(names.length){
							if(!cite.othw){
								cite.othw=new CompoundExp([]);
								cite.othw.loc=loc;
							}
							defineContinuing(names,f.branchDefs,f.inElse?cite.then:cite.othw,f,f.inElse);
						}
					}
				}
				SetX!Id merged; // (defined at the top level of both branches: available after the conditional, e.g., a version of a quantum variable, see `renameBlock`)
				if(f.inElse) foreach(n;f.locals) if(n in f.thenLocals) merged.insert(n);
				if(ites[f.ite].isLoop) closedLoops.insert(f.ite);
				else{
					auto cl=closedLocals.get(f.ite,SetX!Id.init);
					foreach(n;f.locals) if(n !in merged) cl.insert(n);
					closedLocals[f.ite]=cl;
					if(quantumIte(f.ite)) foreach(n;f.locals) if(n !in merged) closedIn[n]=Closed(cast(IteExp)f.copy,f.inElse,f.ite);
				}
				foreach(n;merged){
					if(open.length) open[$-1].locals.insert(n);
					else topLocals.insert(n);
				}
				if(auto cite=cast(IteExp)f.copy){
					if(f.thenPre.length) cite.then.s=f.thenPre~cite.then.s;
					if(f.elsePre.length){
						if(!cite.othw){
							cite.othw=new CompoundExp([]);
							cite.othw.loc=loc;
						}
						cite.othw.s=f.elsePre~cite.othw.s;
					}
					static if(language==silq) if(quantumIte(f.ite)){ // (a branch of a quantum conditional that aborts, whose assertion another loop runs, still aborts where this loop keeps the conditional: the code after the conditional continues the other branch, as in the original loop, e.g., a classical update in the other branch, which the analysis accepts there; not a branch that returns, which this loop continues, see `keepDivergence`)
						auto ite=cast(IteExp)ites[f.ite].e;
						void keep(CompoundExp orig,ref CompoundExp emitted){
							if(!orig||emitted&&definitelyReturns(emitted)) return;
							auto fail=orig.s.find!(x=>cast(AssertExp)x&&definitelyReturns(x));
							if(fail.empty) return;
							if(!emitted){
								emitted=new CompoundExp([]);
								emitted.loc=orig.loc;
							}
							emitted.s~=cp(fail.front); // (the assertion, which fails where it does in the original loop)
						}
						keep(ite.then,cite.then);
						keep(ite.othw,cite.othw);
					}
				}
				foreach(e;f.after) emit(e);
			}
			void alignTo(size_t[] chain,bool[] inElse,size_t at){
				size_t d=0;
				while(d<open.length&&d<chain.length&&open[d].ite==chain[d]&&open[d].inElse==inElse[d]) d++;
				bool toElse=d<open.length&&d<chain.length&&open[d].ite==chain[d]&&!open[d].inElse&&inElse[d];
				auto full=atoms[at].ites;
				while(open.length>(toElse?d+1:d)){
					auto dd=open.length-1;
					if(dd<full.length&&full[dd]==open[dd].ite&&atoms[at].inElse[dd]==open[dd].inElse){
						if(ites[open[dd].ite].isLoop) ok=false;
						foreach(n;open[dd].locals) outOfScope.insert(n);
					}
					popFrame(at);
				}
				if(toElse){
					auto cite=cast(IteExp)open[d].copy;
					SetX!Id thenDefs;
					foreach(u,ty;open[d].branchDefs) thenDefs.insert(u);
					if(open[d].divCont){
						SetX!Id none;
						open[d].pending=continuing(open[d],at,none);
						open[d].pendingTypes=open[d].branchDefs;
					}
					open[d].thenDefs=thenDefs;
					open[d].thenLocals=open[d].locals;
					open[d].branchDefs=typeof(open[d].branchDefs).init;
					open[d].divCont=divergesOtherwise(open[d].ite,true);
					open[d].inElse=true;
					open[d].locals=typeof(open[d].locals).init;
					if(!cite.othw){
						cite.othw=new CompoundExp([]);
						cite.othw.loc=loc;
					}
					open[d].block=cite.othw;
					d++;
				}
				for(;d<chain.length;d++){
					if(chain[d] in closedLoops) ok=false;
					if(auto cl=closedLocals.getPtr(chain[d])) foreach(n;*cl) outOfScope.insert(n);
					if(ites[chain[d]].isWith){
						auto we=cast(WithExp)ites[chain[d]].e;
						auto lb=new CompoundExp([]);
						lb.loc=we.bdy.loc;
						Expression wcopy=lb;
						if(keepIn(ites[chain[d]].pseudo,X)){ // (the transformation runs in this loop)
							auto nw=mk!WithExp(we.loc,cast(CompoundExp)cp(we.trans),lb);
							wcopy=nw;
						}
						emit(wcopy);
						open~=Frame(chain[d],false,wcopy,lb);
						continue;
					}
					if(ites[chain[d]].isLoop){
						auto lb=new CompoundExp([]);
						lb.loc=ites[chain[d]].e.loc;
						Expression lcopy;
						if(auto fe=cast(ForExp)ites[chain[d]].e){
							auto r=fe.aggr.isRange;
							auto nr=ForRange(r.leftExclusive,cp(r.left),r.step?cp(r.step):null,r.rightExclusive,cp(r.right));
							auto var=new Identifier(fe.loopVar.name.id);
							var.loc=fe.var.loc;
							lcopy=new ForExp(var,null,ForAggregate(nr),lb);
						}else if(auto we=cast(WhileExp)ites[chain[d]].e){
							Id rep;
							foreach(l;logs) if(l.stm==i&&l.dst==X&&l.count==chain[d]) rep=l.tmp;
							if(rep!=Id.init) lcopy=new RepeatExp(mkId(rep),lb);
							else lcopy=new WhileExp(cp(we.cond),lb);
						}
						else lcopy=new RepeatExp(cp((cast(RepeatExp)ites[chain[d]].e).num),lb);
						lcopy.loc=ites[chain[d]].e.loc;
						Expression[] post,after;
						foreach(l;logs) if(l.stm==i&&l.src==X&&l.primary&&l.count==chain[d]){
							emit(define(mkId(l.cntVar),annot(LiteralExp.makeInteger(0),ℕt(true))));
							auto inc=mk!AddAssignExp(loc,mkId(l.cntVar),LiteralExp.makeInteger(1));
							post~=inc;
							after~=appendOf(l,mkId(l.cntVar));
						}
						emit(lcopy);
						open~=Frame(chain[d],false,lcopy,lb);
						open[$-1].post=post;
						open[$-1].after=after;
						continue;
					}
					auto ite=cast(IteExp)ites[chain[d]].e;
					auto then=new CompoundExp([]);
					then.loc=ite.then.loc;
					CompoundExp othw=null;
					if(inElse[d]){
						othw=new CompoundExp([]);
						othw.loc=ite.othw.loc;
					}
					Expression cond=null;
					foreach(l;logs) if(l.stm==i&&l.dst==X&&l.ite==chain[d]) cond=mkId(l.tmp);
					auto cite=mk!IteExp(ite.loc,cond?cond:cp(ite.cond),then,othw);
					static if(language==silq){ // (which the copied code mentions, see `ast.scope_.Scope.mergeWitnesses`)
						cite.mergeWitnessNames=ite.mergeWitnessNames;
						cite.mergeWitnessVars=ite.mergeWitnessVars;
					}
					emit(cite);
					open~=Frame(chain[d],inElse[d],cite,inElse[d]?othw:then);
					open[$-1].divCont=divergesOtherwise(chain[d],inElse[d]);
				}
			}
			SetX!size_t coerced;
			void coerceLogged(size_t a,size_t level){ // (a logged value whose type where the statement uses it mentions values that it reads from other logs, e.g., the witness `n₍₄₎` of `y:𝔹^n₍₄₎` after `y:=y~vector(1,1:𝔹);`, which the log does not keep, see `carriedType`: coerced after the reads, which precede all uses of the region that reads them, e.g., the uses within a quantum conditional, see `place`)
				foreach(li,l;logs) if(l.stm==i&&l.dst==X&&l.rAt==a&&l.rLevel<=level&&li !in coerced&&!l.alias_&&!l.access&&l.ite==size_t.max&&l.var!=Id.init&&l.type){
					Expression ty=null;
					size_t first=a;
					foreach(b;a..atoms.length){ // (the first atom of the region that uses the logged value)
						if(atoms[b].stm!=i||atoms[b].ites.length<l.rLevel||atoms[b].ites[0..l.rLevel]!=atoms[a].ites[0..l.rLevel]||atoms[b].inElse[0..l.rLevel]!=atoms[a].inElse[0..l.rLevel]) break;
						if(l.var in ainfos[b].uses){
							ty=ainfos[b].types.get(l.var,null);
							first=b;
							break;
						}
					}
					if(!ty||ty==l.type) continue;
					MapSX!(Id,Id) names;
					foreach(m;logs) if(m.stm==i&&m.dst==X&&m.rAt==a&&m.rLevel<=level&&!m.access&&m.ite==size_t.max&&m.var!=Id.init&&m.var!=l.var) names[m.var]=m.tmp; // (also an alias, which reads an earlier entry of the log at the top level, see `addLog`)
					visitStm(atoms[first].e,(Expression x){ // (the values that the region has read before for this use, e.g., the length of `y` for the second call in `if d { a+=f(y); a+=f(y); }`)
						auto id=cast(Identifier)x;
						auto t=id?renameOf.getPtr(id):null;
						if(!t||varName(id) in names||varName(id)==l.var) return;
						if(logs.any!(m=>m.stm==i&&m.dst==X&&m.rAt<a&&m.rLevel<=level&&!m.access&&m.ite==size_t.max&&m.tmp==*t)) names[varName(id)]=*t;
					});
					bool typeVarsKnown=true,mentions=false;
					bool byName(Id v){ // (the use reads it by its own name in this loop as well, e.g., the variable of a `for` loop)
						bool available=v in isCarried||v in bodyLocals||v in topLocals||open.any!(f=>v in f.locals);
						static if(is(T==ForExp)) if(loop.loopVar&&loop.loopVar.name&&loop.loopVar.name.id==v) available=true;
						bool used=false;
						if(available) visitStm(atoms[first].e,(Expression x){
							if(auto id=cast(Identifier)x) if(varName(id)==v&&id !in renameOf) used=true;
						});
						return used;
					}
					ty.freeVarsImpl((Identifier id){
						if(varName(id) in names) mentions=true;
						else if(byName(varName(id))) return 0;
						else if(varName(id) in changedInLoop||id.meaning&&id.meaning.scope_&&loop.bdy.blscope_&&id.meaning.scope_.isNestedIn(loop.bdy.blscope_)) typeVarsKnown=false;
						return 0;
					});
					Expression via=null; // (see `coercionVia`)
					static if(language==silq) if(!typeExplicitConversion(l.type,ty,TypeAnnotationType.coercion)){
						via=coercionVia(ty);
						if(via&&!typeExplicitConversion(l.type,via,TypeAnnotationType.conversion)) via=null;
					}
					if(!typeVarsKnown||!mentions&&isSubtype(l.type,ty)||!via&&!typeExplicitConversion(l.type,ty,TypeAnnotationType.coercion)) continue; // (also a type without such values that the log does not keep, e.g., `𝔹^0` for `z:=vector(0,0:𝔹); t:=copy(z); forget(t=copy(z));` where the loop appends `z` before)
					coerced.insert(li);
					auto tmp=mkId(l.tmp);
					tmp.moved=true;
					Expression use=tmp;
					if(via) use=mk!TypeAnnotationExp(loc,use,via.copy(),TypeAnnotationType.conversion);
					emit(define(mkId(l.tmp),mk!TypeAnnotationExp(loc,use,renameVariables(ty.copy(),names),TypeAnnotationType.coercion)));
				}
			}
			foreach(a;0..atoms.length){
				if(atoms[a].stm!=i) continue;
				size_t[2][] evs;
				foreach(li,l;logs) if(l.stm==i){
					if(l.dst==X&&l.rAt==a&&!l.alias_) evs~=[l.rLevel,2*li];
					if(l.src==X&&l.primary&&l.wAt==a&&l.count==size_t.max) evs~=[l.level,2*li+1];
				}
				evs.sort!((x,y)=>x[0]<y[0],SwapStrategy.stable);
				foreach(ek,ev;evs){
					auto l=logs[ev[1]/2];
					if(ev[1]%2==0){
						alignTo(atoms[a].ites[0..l.rLevel],atoms[a].inElse[0..l.rLevel],a);
						foreach(e;readLog(l)) emit(e);
						if(!evs[ek+1..$].any!(ev2=>ev2[1]%2==0&&ev2[0]==ev[0])) coerceLogged(a,ev[0]); // (after the last read of the level)
					}else{
						alignTo(atoms[a].ites[0..l.level],atoms[a].inElse[0..l.level],a);
						foreach(e;appendLog(l,&cp)) emit(e);
						if(l.slot!=Id.init){
							foreach(d;l.rLevel..l.level){
								auto sdef=define(mkId(l.slot),l.viaDummy?dummyOf(l.type):logEntry(l,&cp));
								if(open[d].inElse) open[d].thenPre~=sdef;
								else open[d].elsePre~=sdef;
							}
							open[l.rLevel].after~=appendOf(l,mkId(l.slot));
						}
					}
				}
				foreach(l;logs) if(l.stm==i&&l.src==X&&l.consume&&l.wAt==a&&!keepAlive(a,l.var)){
					alignTo(atoms[a].ites[0..l.level],atoms[a].inElse[0..l.level],a);
					auto fid=mkId(l.var);
					auto fe=mk!ForgetExp(loc,fid,null);
					emit(fe);
				}
				static if(language==silq) if(a in isPseudo&&ainfos[a].nonQfree&&keepIn(a,X)&&!dropped(a,X)) foreach(k,ref it;ites) if(it.isWith&&it.pseudo==a){ // (a transformation that is not `qfree` runs in its loop also where no statement of its body does, then with an empty body: the analysis of the original loop cannot uncompute what its inverse gives back, e.g., `w` after `with { w:=H(w); } do { b:=X(b); }`, which it cannot forget then, while the loop of `b` does not need the transformation)
					alignTo(atoms[a].ites~k,atoms[a].inElse~false,a);
					break;
				}
				if(a in isPseudo||!keepIn(a,X)||dropped(a,X)) continue;
				if(X!=P) foreach(u;ainfos[a].consumed)
					if(u !in ainfos[a].strong&&keepAlive(a,u)&&!logs.any!(l=>l.dst==X&&l.consume&&l.var==u&&l.wAt==a)) return null;
				alignTo(atoms[a].ites,atoms[a].inElse,a);
				foreach(u;ainfos[a].uses) if(u in outOfScope){
					auto ty=ainfos[a].types.get(u,null);
					auto ci=closedIn.getPtr(u);
					if(!ci||!ty||!isQuantum(ty)) return null;
					auto cite=ci.copy;
					if(!ci.inElse&&!cite.othw){
						cite.othw=new CompoundExp([]);
						cite.othw.loc=loc;
					}
					(ci.inElse?cite.then:cite.othw).s~=define(mkId(u),dummyOf(ty));
					outOfScope.remove(u);
					extended[u]=*ci;
					if(auto cl=closedLocals.getPtr(ci.ite)) cl.remove(u);
					closedIn.remove(u);
				}
				foreach(u;ainfos[a].consumed) if(auto ci=extended.getPtr(u)){
					auto ty=ainfos[a].types.get(u,null);
					foreach(ref f;open) if(f.ite==ci.ite&&f.inElse==ci.inElse){
						auto fe=mk!ForgetExp(loc,mkId(u),dummyOf(ty));
						if(f.inElse) f.thenPre~=fe;
						else f.elsePre~=fe;
					}
					extended.remove(u);
				}
				foreach(d;ainfos[a].fresh){ // (classical variables that the loop body forgets explicitly)
					if(d in capturedAway) continue; // (consumed by a closure, e.g., `n` for `g:=λ(){ n+=1; return n; }; n:=g();`)
					auto ty=prevTypes[a].get(d,ainfos[a].types.get(d,null)); // (e.g., not `x:𝔹[]` in `y:=measure(x); x:=vector(0,…);`, whose type 𝔹^0 is classical)
					if(!ty||!ty.isClassical()||d !in isCarried&&d !in bodyLocals&&d !in topLocals&&!open.any!(f=>d in f.locals)) continue;
					auto fe=mk!ForgetExp(loc,mkId(d),null);
					emit(fe);
				}
				foreach(dname;ainfos[a].defs){
					outOfScope.remove(dname);
					bool known=dname in isCarried||dname in bodyLocals||dname in topLocals;
					foreach(ref f;open){
						if(!known&&cast(IteExp)f.copy){
							auto ty=ainfos[a].types.get(dname,null);
							if(ty||dname !in f.branchDefs) f.branchDefs[dname]=ty;
						}
						if(dname in f.locals) known=true;
					}
					if(dname in isCarried||dname in topLocals||dname in bodyLocals&&(dname !in ainfos[a].fresh||dname in consumedInStm)||open.any!(f=>dname in f.locals)) continue; // (an update of a variable from an earlier statement is not local to the conditional, e.g., of the version of `b` that `b:=X(b);` defines before `if a { for j in 0..1 { b:=X(b); } b:=X(b); } else { b:=X(b); }`, whose copy within the loop updates it, also a definition after the statement consumed the variable, e.g., the second one in `if a { b:=X(b); b:=X(b); }`, as the first one defines an intermediate version, see `renameBlock`)
					if(open.length) open[$-1].locals.insert(dname);
					else topLocals.insert(dname);
				}
				foreach(u;ainfos[a].consumed) consumedInStm.insert(u);
				foreach(d;ainfos[a].defs) capturedAway.remove(d);
				foreach(u;ainfos[a].capturedAway) capturedAway.insert(u);
				emit(cp(atoms[a].e));
			}
			auto next=atoms.length-atoms.find!(t=>t.stm>i).length; // (the first atom of the next statement)
			while(open.length) popFrame(next);
			if(!ok||versionCopyFailed) return null;
			bdy~=top;
			foreach(d;topLocals) bodyLocals.insert(d);
		}
		if(readsLogs&&!(bdy.length&&endsWithReturn(bdy[$-1]))){ // (otherwise, the increment would follow a `return`, e.g., in `repeat 2 { …; return x; }`)
			auto inc=mk!AddAssignExp(loc,mkId(counter),LiteralExp.makeInteger(1));
			bdy~=inc;
		}
		static if(is(T==WhileExp)) if(X==counting){
			auto inc=mk!AddAssignExp(loc,mkId(num),LiteralExp.makeInteger(1));
			bdy~=inc;
		}
		auto nbdy=mk!CompoundExp(loop.bdy.loc,bdy);
		static if(is(T==ForExp)){
			auto nrange=ForRange(range.leftExclusive,mkId(lo),range.step?mkId(st):null,range.rightExclusive,mkId(hi));
			auto nl=new ForExp(mkId(loop.loopVar.name.id),null,ForAggregate(nrange),nbdy);
		}else static if(is(T==WhileExp)){
			Expression nl;
			if(X==counting){
				auto nw=new WhileExp(loop.cond.copy(),nbdy);
				nw.noSplit=true;
				nl=nw;
			}else{
				auto nr=new RepeatExp(mkId(num),nbdy);
				nr.noSplit=true;
				nl=nr;
			}
		}else auto nl=new RepeatExp(isEmpty(loop)?loop.num.copy():mkId(num),nbdy); // (a positive constant: the loop with the `return` does not exit normally either)
		nl.loc=loc;
		static if(!is(T==WhileExp)) nl.noSplit=true;
		stmts~=nl;
	}
	foreach(v,fv;fNames){
		auto fe=mk!ForgetExp(loc,mkId(fv),dupOf(mkId(v)));
		stmts~=fe;
	}
	// the code after a loop with quantum-controlled returns follows the main loop, which is lowered with it as its continuation
	auto cont=hasQuantumReturn&&!isEmpty(loop)?sc.loopContinuation.take(loop,true):null; // (not after a loop that does not exit normally, see `lowerLoop`)
	stmts~=cont;
	auto split=mk!CompoundExp(loc,stmts);
	static if(language==silq) restoreShadowedMeanings(split,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-loop-splitting→");
		stderr.writeln(split);
	}
	auto r=statementSemantic(split,sc,flags);
	if(cont.length) sc.loopContinuation.used=true; // (after analyzing `split`, which may offer continuations itself)
	return r;
}

// statements of a loop body, for `sliceLoop`
private final class SliceNode{
	enum Kind{ atom, ite, loop, with_, block }
	Kind kind;
	Expression e;
	SliceNode[] a,b; // (branches of a conditional, bodies of loops, `with` statements and blocks)
	size_t id;
	bool quantum; // (conditional with a quantum condition)
	bool inR; // (in a quantum region, i.e., under quantum control: the main loop cannot write logs there)
	SliceNode region; // (the outermost quantum conditional containing the statement)
	// the atom, the condition, the loop header or the `with` transformation reads `uses` and `cuses`, defines `defs` and
	// `cdefs` (`strong` and `cstrong`: without reading them), and consumes `consumed` (`pconsumed`: partially)
	SetX!Id uses,defs,strong,consumed,pconsumed; // (quantum values and functions: they are recomputed)
	static if(language==silq) SetX!Id replacedOnly; // (those among `uses` whose values an assignment only forgets, e.g., `t` for `t=dup(b);`)
	SetX!Id cuses,cdefs,cstrong,cfresh; // (other classical values: they are logged; `cfresh`: defined by `:=`)
	SetX!Id released; // (variables among `cuses` that the atom consumes: the loop defines them again after it, e.g., `k` for `xs~=[k];` before `k:=0;`)
	SetX!Id restored; // (quantum values that a `with` transformation only reads, but that its inverse defines again, as the body consumes them, e.g., `t` for `with { h:=X(t); } do { if h { u:=X(t); } }`, whose last use of `t` is in the body)
	SetX!Id writtenBack; // (classical values that the inverse of a `with` transformation writes back, e.g., `k` for `with { c:=k; } do { c:=X(c); }`, which are among `cdefs`)
	bool nonQfree;
	Id[] witnesses; // (that the atom declares where it opens a value, e.g., `n₍₁₎` for `t:=dup(q)` with `q:𝔹[]`)
	// classical results of calls that are not `qfree`: the main loop evaluates them before the atom and logs them
	Expression[] extracted;
	SetX!Id xconsumed; // (consumed by the extracted calls)
	// components of a definition of a tuple of variables, which are recomputed separately, or the statements of a `with` transformation
	SliceNode[] comps;
	Expression[] lhs,rhs;
	Id measured,result; // (`result:=measure(measured)`)
	MapX!(Id,Expression) ctypes; // (types of the values of `cuses`)
	MapX!(Id,Identifier) creads; // (that read the values of `cuses`, see `knownRead` in `sliceLoop`)
	MapX!(Id,Declaration) cdecls; // (the versions that `cfresh` defines)
	Expression resultType;
	this(Kind kind,Expression e,size_t id,bool inR,SliceNode region){
		this.kind=kind; this.e=e; this.id=id; this.inR=inR; this.region=region;
	}
}

// Lowering of a loop with lifted state (loop-carried quantum variables that can be forgotten at the loop header, see
// `dependsTransitivelyOnLoopState`) by recomputation. The lifted state cannot simply be threaded through the recursive
// function of `lowerLoop`: its results depend on all of its arguments, and cannot be forgotten at all if the loop body
// is not `qfree`. Instead:
//  - a main loop runs the loop body on copies of the lifted variables and logs the classical values that the lifted
//    state depends on (at the statements that read them, or before quantum conditionals that read them); it omits the
//    statements that only compute values that neither the other loop state, nor the logs, nor any effects depend on
//  - for each class of lifted variables (with the same dependencies), a `qfree` loop recomputes them from their values
//    at the loop entry, the logs and the quantum variables that the loop does not change, using the statements of the
//    loop body that the class depends on (other lifted variables they read are recomputed from copies)
//  - the copies are forgotten using the recomputed values.
// A lifted variable can be forgotten given its dependencies, so the statements that compute it are `qfree` (apart from
// the classical values they read), and its value only depends on quantum values that are either lifted themselves or
// not changed by the loop. (The recomputing loops are not split again: their results only depend on what they read.)
// For a `do`-`while` loop, the recomputations are `do`-`while` loops whose resets run as often as those of the main loop,
// and the lifted definitions of the body that are available after the loop are recomputed as well.
Expression sliceLoop(T)(T loop,ref FixedPointIterState state,Scope sc,ref StmFlags flags,out bool lowersPrecisely){ // (`lowersPrecisely`: the lowering of the whole loop is as precise)
	alias K=SliceNode.Kind;
	static if(language==silq) enum isDoWhile=is(T==DoWhileExp);
	else enum isDoWhile=false;
	static if(is(T==ForExp)){
		auto range=loop.aggr.isRange;
		if(!range||!loop.loopVar) return null;
	}
	static if(language==silq) state.liftedUnsliced=SetX!Id.init;
	if(loop.noSplit||containsReturn(loop.bdy)) return null;
	static if(isDoWhile){
		if(!loop.exitScope||isTrue(loop.cond)||containsReturn(loop.reset)) return null;
		bool definedInLoop(Declaration d){ // (a definition of the body, not a variable from before the loop)
			return d.derivedSequence.all!(x=>!x.scope_||x.scope_.isNestedIn(loop.bdy.blscope_));
		}
	}
	auto carried=state.prevStateSnapshot.loopParams(loop.bdy.blscope_,null,false,null);
	if(!carried[0].length&&!isDoWhile) return null;
	SetX!Declaration loopState;
	foreach(p;carried[0]~carried[1]) loopState.insert(p[1]);
	SetX!Id carriedNames,liftedNames;
	MapSX!(Id,Q!(Id,Declaration,Expression,bool)) liftedParams;
	Dependency[] classDeps;
	Id[][] classVars;
	bool allLifted=true;
	foreach(p;carried[0]~carried[1]) carriedNames.insert(p[1].name.id);
	foreach(p;carried[1]) if(!typeForDecl(p[1]).isClassical()) allLifted=false;
	foreach(p;carried[0]){
		auto dep=state.prevStateSnapshot.dependencyOf(p[1]);
		if(dep.isTop||dependsTransitivelyOnLoopState(state,sc,loopState,p[1],dep)){
			allLifted=false;
			continue;
		}
		auto n=p[1].name.id;
		liftedNames.insert(n);
		liftedParams[n]=p;
		size_t c=classDeps.length;
		foreach(j,ref d;classDeps) if(sameDeps(d,dep)){ c=j; break; }
		if(c==classDeps.length){
			classDeps~=dep;
			classVars~=null;
		}
		classVars[c]~=n;
	}
	static if(isDoWhile){
		// lifted definitions of the body that are available after the loop: the main loop computes copies of them, as the
		// results of its recursive function are not lifted, and the recomputations define them (also the versions at the exit
		// of carried variables that are not lifted at the loop header, e.g., `x` in `x:=H(0:𝔹); do{ x:=measure(x):𝔹; }while c;`:
		// the main loop runs on them, and the recomputations do not read them, see `sliceClass`)
		Id[][] classExits=new Id[][](classDeps.length);
		SetX!Id exitLifted;
		MapSX!(Id,Expression) exitTypes;
		SetX!Id replayed; // (carried variables whose definitions at the exit the lowering computes again after the loop, see `liftedExitDefinitions`)
		Q!(Id,Expression,DefineExp)[] replays; // (also of the other definitions, see `redefinedExits`)
		{
			SetX!Id changed;
			foreach(d;chain(loop.exitScope.mergedVars,loop.bdy.blscope_.mergedVars)) if(d.mergedInto.name) changed.insert(d.mergedInto.name.id);
			replays=liftedExitDefinitions(loop,sc,carriedNames,changed,&carriedNames,true);
			foreach(r;replays) replayed.insert(r[0]);
		}
		SetX!Id redefinedExits; // (definitions whose types cannot be coerced, see `coercible`, but which the lowering of the loop could compute again after the loop, e.g., `g` for `g:=λ()qfree⇒dup(x)` with `x:𝔹^n₍₂₃₎`: they are not lifted, the main loop computes copies of them, which are forgotten after it, and they are defined again after the coercions of the recomputed values that they read)
		SetX!Declaration definedBy; // (the versions of the variables that the loop defines or changes, also after it)
		foreach(d;loop.exitScope.mergedVars){
			definedBy.insert(d);
			if(d.mergedInto) definedBy.insert(d.mergedInto);
		}
		bool coercible(Expression type){ // (the recomputations define values whose types mention the logged values of the variables that the loop defines, and they are coerced back to their types after the loop, e.g., not for `x` after `do{ k+=1; n:=k+m; x:=5:uint[n]; }while k<2 { … }`)
			if(!type) return true;
			type=unfoldTypeVariables(type); // (the type variables of the body stand for their values, which the recomputations define again, e.g., `𝔹^n` for `x:a` after `a:=𝔹^n`)
			MapSX!(Id,Expression) subst;
			foreach(id;type.freeIdentifiers){
				if(!id.meaning||id.meaning !in definedBy&&!definedInLoop(id.meaning)||id.id in subst) continue;
				auto fresh=mk!Identifier(id.loc,freshName());
				fresh.type=id.type;
				fresh.setSemCompleted();
				subst[id.id]=fresh;
			}
			return !subst.length||typeExplicitConversion(type.substitute(subst),type,TypeAnnotationType.coercion)||!!coercionVia(type);
		}
		foreach(d;loop.exitScope.mergedVars){
			auto decl=d.mergedInto;
			if(!decl||!decl.name||decl.name.id in liftedNames||decl.name.id in exitLifted||!definedInLoop(d)) continue;
			if(decl.name.id in carriedNames&&decl.name.id in replayed) continue;
			auto type=typeForDecl(decl);
			if(!type||type.isClassical()||!sc.canSplit(decl)||!sc.dependencyTracked(decl)) continue;
			auto dep=sc.getDependency(decl);
			if(dep.isTop) continue;
			if(!coercible(type)&&decl.name.id in replayed&&decl.name.id !in carriedNames){ // (see `redefinedExits`)
				redefinedExits.insert(decl.name.id);
				continue;
			}
			exitLifted.insert(decl.name.id);
			exitTypes[decl.name.id]=type;
			size_t c=classDeps.length;
			foreach(j,ref cd;classDeps) if(sameDeps(cd,dep)){ c=j; break; }
			if(c==classDeps.length){
				classDeps~=dep;
				classVars~=null;
				classExits~=null;
			}
			classExits[c]~=decl.name.id;
		}
		if(!liftedNames.length&&!exitLifted.length) return null;
		if(!liftedNames.length){ // (the lowering of the loop computes them again after the loop, see `liftedExitDefinitions`, with the dependencies that they have in the body, e.g., `t` and `u` for `do{ t:=dup(b); a⊕=1; u:=a==t; k+=1; }while k<2; b⊕=u;`, or `x` for `x:=vector(n,0:𝔹); def g()qfree⇒dup(x);` after `n:=k+m;`)
			bool allReplayed=true;
			foreach(v;exitLifted) if(v !in replayed) allReplayed=false;
			if(allReplayed) return null;
		}
		foreach(v;liftedNames) state.liftedUnsliced.insert(v); // (in case the loop is not sliced, see `FixedPointIterState.liftedUnsliced`)
		foreach(v;exitLifted) state.liftedUnsliced.insert(v);
		foreach(v;exitLifted) if(!coercible(exitTypes[v])) return null;
		foreach(v;liftedNames) foreach(d;loop.exitScope.mergedVars) if(d.mergedInto&&d.mergedInto.name&&d.mergedInto.name.id==v) if(!coercible(typeForDecl(d.mergedInto))) return null;
	}else{
		if(!liftedNames.length) return null;
		static if(language==silq) foreach(v;liftedNames) state.liftedUnsliced.insert(v); // (as above)
	}
	void joinClasses(size_t c,size_t d)in{
		assert(c<d);
	}do{
		classDeps[c].joinWith(classDeps[d]);
		classVars[c]~=classVars[d];
		classDeps=classDeps[0..d]~classDeps[d+1..$];
		classVars=classVars[0..d]~classVars[d+1..$];
		static if(isDoWhile){
			classExits[c]~=classExits[d];
			classExits=classExits[0..d]~classExits[d+1..$];
		}
	}
	static if(language==silq&&isDoWhile){ // (variables that a decay packs into one union share its witness: one recomputation defines them, e.g., `q` and `z` in `(q,z):=(q,z):⋃[t:!ℕ^4]. (𝔹^t[1])^2;` for `t[1]=1;`, as the recomputation of one of them would decay a copy of the others with it, whose witness the lowering of its loop does not declare at the exit; not in other loops, which have no exits: the recomputation of each class decays such copies and forgets them, e.g., a copy of `z` in the recomputation of `q` for `repeat 2 { t[2]+=1; …; if t[0]>2 { t[1]=3; forget(z); z:=…; } … }`)
		size_t classOf(Id v){
			foreach(c,vs;classVars) if(vs.canFind(v)) return c;
			foreach(c,vs;classExits) if(vs.canFind(v)) return c;
			return size_t.max;
		}
		foreach(x;loop.bdy.subexpressions) if(auto de=cast(DefineExp)x) if(de.decay) if(auto tpl=cast(TupleExp)de.e1){
			size_t[] cs;
			foreach(e;tpl.e) if(auto id=cast(Identifier)e){
				auto c=classOf(id.id);
				if(c!=size_t.max&&!cs.canFind(c)) cs~=c;
			}
			if(cs.length<2) continue;
			cs.sort();
			foreach_reverse(c;cs[1..$]) joinClasses(cs[0],c);
		}
	}
	// (classes whose dependencies only differ in variables that stay recomputable whatever the function does, i.e., `const`
	// parameters and variables that it computes from them, have the same recomputation: distinguishing them has no effect)
	MapX!(Declaration,bool) permanents;
	bool permanent(Declaration d){
		if(d in permanents) return permanents[d];
		permanents[d]=false;
		bool r=false;
		if(auto p=cast(Parameter)d) r=p.isConst;
		if(!r){
			auto dep=state.prevStateSnapshot.dependencyOf(d);
			r=!dep.isTop;
			foreach(x;dep.dependencies) r&=permanent(x);
		}
		permanents[d]=r;
		return r;
	}
	bool sameClass(ref Dependency a,ref Dependency b){
		foreach(x;a.dependencies) if(x !in b.dependencies&&!permanent(x)) return false;
		foreach(x;b.dependencies) if(x !in a.dependencies&&!permanent(x)) return false;
		return true;
	}
	for(size_t i=0;i<classDeps.length;i++)
		for(size_t j=i+1;j<classDeps.length;)
			if(sameClass(classDeps[i],classDeps[j])) joinClasses(i,j);
			else j++;
	static Id[] sorted(ref SetX!Id s){
		Id[] r;
		foreach(x;s) r~=x;
		r.sort!((a,b)=>a.str<b.str);
		return r;
	}
	// statements
	static bool nonQfreeCall(Expression x){
		if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) return !ft.isSquare&&ft.annotation<Annotation.qfree;
		return false;
	}
	bool isVar(Identifier id){
		if(!id.meaning||cast(DatDecl)id.meaning) return false;
		if(auto fd=cast(FunctionDef)id.meaning) return !fd.isToplevelDeclaration();
		if(!cast(VarDecl)id.meaning) return false;
		static bool inLet(Declaration d,Scope bdy){
			for(auto s=cast(BlockScope)d.scope_;s&&s !is bdy;s=cast(BlockScope)s.parent)
				if(s.isLetBody) return true;
			return false;
		}
		if(inLet(id.meaning,loop.bdy.blscope_)&&id.meaning.derivedSequence.all!(d=>inLet(d,loop.bdy.blscope_))) return false; // (local to a `let` expression of the statement, not a version of a variable of the loop body or from before the loop that its block splits, e.g., `p` in `p:=let{ x:=p; x:=let{} in x; } in x;`)
		return true;
	}
	SetX!Id bodyNames; // (of the variables that the body declares, see `hidden`)
	foreach(x;loop.bdy.subexpressions) if(auto de=cast(DefineExp)x) foreach(y;de.e1.subexpressions) if(auto id=cast(Identifier)y)
		if(auto m=id.meaning) if(m.name&&m.scope_&&m.scope_.isNestedIn(loop.bdy.blscope_)) bodyNames.insert(m.name.id);
	bool hidden(Declaration m){ // (a variable from before the loop that a variable of its name hides there, which the loop does not change, e.g., the generic parameter `n` in the type of `x` for `def f[n:!ℕ](x:𝔹^n){ n:=2; do{ n=(n+1)%3; y:=dup(x); … }while …; }`, or in the body, e.g., `n` in the type argument `𝔹^n` of `dup(x)` after `n:=m;` there)
		if(!m||!m.name||!m.scope_||!sc.isNestedIn(m.scope_)) return false; // (not a variable of the loop)
		auto d=state.origStateSnapshot.entry(m.name.id,false); // (as in `restoreShadowedMeanings`)
		if(!d) if(auto psc=sc.parentScope()) d=psc.lookup(mk!Identifier(loop.loc,m.name.id),false,true,Lookup.probing,null);
		if(!d||cast(DeadDecl)d) return false;
		if(m.mergedFrom.any!(f=>f.canonicalSource is d.canonicalSource)) return false; // (the version of the variable that the loop merges from it, e.g., `z` in `w:=dup(z)` for `z:=vector(t[0],0:𝔹); do{ t[0]=1; w:=dup(z); … }while …;`, whose type the analysis of the loop decays to `⋃[t:!ℕ^2]. 𝔹^t[0]` at the start of the body, though the loop does not change it)
		return d.canonicalSource !is m.canonicalSource||m.name.id in bodyNames&&m.name.id !in carriedNames;
	}
	bool hiddenAtLoop(Identifier id){ return hidden(id.meaning); }
	SetX!Id liftedVars; // (the main loop runs on copies of them: all of their versions are recomputed, also those of classical types, e.g., of `x` in `x:=vector(0,…); x:=x~vector(1,…);`)
	foreach(v;liftedNames) liftedVars.insert(v);
	static if(isDoWhile) foreach(v;exitLifted) liftedVars.insert(v);
	SetX!Declaration promoted; // (classical versions of variables that conditionals of the body merge into quantum ones, e.g., of `y` in `if c { measure(y); y:=[0,0]:!𝔹^2; }` with `y:𝔹^2` before: the slices compute them again, as the merge needs them)
	void promote(Declaration d){
		if(d in promoted) return;
		auto type=typeForDecl(d);
		if(!type||!type.isClassical()||cast(FunctionDef)d) return;
		promoted.insert(d);
		promoted.insert(d.canonicalSource);
		if(d.splitFrom) promote(d.splitFrom);
		foreach(m;d.mergedFrom) promote(m);
	}
	foreach(x;loop.bdy.subexpressions) if(auto ite=cast(IteExp)x) foreach(b;[ite.then,ite.othw]) if(b&&b.blscope_) foreach(m;b.blscope_.mergedVars)
		if(auto type=m.mergedInto?typeForDecl(m.mergedInto):null) if(!type.isClassical()) promote(m);
	foreach(x;loop.bdy.subexpressions) if(auto id=cast(Identifier)x) for(auto d=id.meaning;d;d=d.promotedFrom?d.promotedFrom:d.splitFrom) if(d.promotedFrom) promote(d.promotedFrom); // (also those that a replacement of a component makes quantum, e.g., of `w` in `w:=[1,0]:!𝔹^2; w[q]:=X(w[q]);`)
	bool isPromoted(Declaration d){ return d&&(d in promoted||d.canonicalSource in promoted); }
	bool recomputedAs(Identifier id,Expression type){ // (quantum values, functions and types are recomputed, other classical values are logged)
		if(cast(FunctionDef)id.meaning||!type) return true;
		return !type.isClassical()||!!cast(FunTy)type||isTypeTy(type)||isQNumeric(type)||varName(id) in liftedVars||isPromoted(id.meaning);
	}
	bool recomputed(Identifier id){ return recomputedAs(id,id.type); }
	static if(language==silq){
		MapX!(Id,ClassicalPart) parts; // (the classical parts of variables that the recomputations do not have, which they read from logs, as they read classical variables)
		Id partOf(Expression e){ // (the name of such a part, or none)
			auto part=classicalPart(e);
			if(!part.base||!isVar(part.base)||hiddenAtLoop(part.base)) return Id.init;
			auto base=varName(part.base);
			if(base !in carriedNames||base in liftedVars) return Id.init;
			auto name=part.name;
			if(name !in parts) parts[name]=part;
			return name;
		}
		Id ownerOf(Id u){ return u in parts?varName(parts[u].base):u; } // (the variable with the part `u`)
	}else static Id ownerOf(Id u){ return u; }
	MapX!(Id,Declaration) invariantDecl; // (quantum variables that the loop reads)
	bool consumes(Identifier id){ return isVar(id)&&id.type&&(!id.type.isClassical()||varName(id) in liftedVars||isPromoted(id.meaning))&&!id.constLookup&&!id.implicitDup; } // (also a classical version of a lifted variable, which the slice computes again, e.g., `y:𝔹^0` in `y:=vector(0,0:𝔹); if c { m:=measure(y); y:=vector(2,1:𝔹); }`)
	static if(language==silq) bool readsOthers(Expression e){ // (a quantum value that the recomputations do not have, or that the code after the loop may consume, e.g., `size(y)` or `y[0].length` for a quantum variable `y`)
		bool r=false;
		visitStm(e,(Expression x){
			auto id=cast(Identifier)x;
			if(r||!id||!isVar(id)||!id.meaning||cast(FunctionDef)id.meaning||!id.type||id.type.isClassical()||cast(FunTy)id.type) return;
			auto name=varName(id);
			if(name in liftedVars||isPromoted(id.meaning)) return;
			auto vd=cast(VarDecl)id.meaning.canonicalSource;
			auto inBody=vd&&vd.scope_&&loop.bdy.blscope_&&vd.scope_.isNestedIn(loop.bdy.blscope_);
			static if(isDoWhile) if(vd&&vd.scope_&&loop.exitScope&&vd.scope_.isNestedIn(loop.exitScope)) inBody=true;
			r=name in carriedNames||vd&&!vd.isConst&&!inBody;
		});
		return r;
	}
	static if(language==silq) bool readsClassicalPart(Expression e){ // (e.g., `y[0].length`, or `t[0]` for `t:!ℕ×𝔹`)
		if(!e.type||!e.type.isClassical()||isTypeTy(e.type)||cast(FunTy)e.type) return false;
		auto fe=cast(FieldExp)e;
		return (fe&&!fe.f.meaning&&fe.f.name=="length"||cast(IndexExp)e||cast(SliceExp)e)&&readsOthers(e);
	}
	// classical values that can be extracted from the statement `s`: the results of calls that are not `qfree` and those that
	// the statement computes from quantum values that the recomputations do not have
	Expression[] extractable(Expression s){
		SetX!Expression lhsNodes;
		visitStm(s,(Expression x){
			Expression l=null;
			if(auto de=cast(DefineExp)x) l=de.e1;
			else if(auto ae=cast(AAssignExp)x) l=ae.e1;
			if(l) visitStm(l,(Expression y){ lhsNodes.insert(y); });
		});
		Expression[] calls;
		bool collect(Expression x){
			if(cast(LambdaExp)x||cast(FunctionDef)x||x in lhsNodes) return false;
			static if(language==silq) if(partOf(x)) return false; // (the recomputations read it as a classical variable)
			static if(language==silq) enum readsQuantum=(Expression e)=>readsOthers(e);
			else enum readsQuantum=(Expression e)=>false;
			if(auto ce=cast(CallExp)x) if(ce.type&&ce.type.isClassical()&&!cast(FunTy)ce.type&&(nonQfreeCall(ce)||readsQuantum(ce))){
				calls~=ce;
				return false;
			}
			static if(language==silq) if(readsClassicalPart(x)){
				calls~=x;
				return false;
			}
			if(auto tae=cast(TypeAnnotationExp)x){ // (not from the type)
				visitStmSkip(tae.e,&collect);
				return false;
			}
			if(auto ite=cast(IteExp)x){ // (its branches do not run on every path: their calls cannot run before the statement, e.g., `measure(x)` in `x:=(if c then measure(x) else measure(x));`)
				visitStmSkip(ite.cond,&collect);
				return false;
			}
			return true;
		}
		visitStmSkip(s,&collect);
		if(!calls.length) return null;
		// (they are evaluated before the statement: they must not consume variables that it reads otherwise; the copies of
		// the statement have to correspond to it)
		SetX!Expression inCalls;
		SetX!Id consumed;
		foreach(ce;calls) visitStm(ce,(Expression y){
			inCalls.insert(y);
			if(auto id=cast(Identifier)y) if(isVar(id)&&id.type&&!id.constLookup&&!id.implicitDup) consumed.insert(varName(id)); // (also a classical value that the call moves, e.g., `j` in `j+g(move(j))`, which the statement reads before the call)
			if(auto le=cast(LambdaExp)y) if(le.fd&&le.fd.fscope_) foreach(c;le.fd.capturedDecls) if(c.name&&c in le.fd.captures&&le.fd.isConsumedCapture(c)) consumed.insert(c.name.id); // (what a lambda consumes by capturing it, e.g., `j` in `j+(λ(){ a:=h(j); return move(j); })()`)
		});
		bool ok=true;
		SetX!Expression redefined; // (the variables that the statement defines again, which do not read their previous versions, e.g., `x` in `x:=measure(x)`)
		void defines(Expression e){
			if(auto id=cast(Identifier)e) redefined.insert(id);
			else if(auto tae=cast(TypeAnnotationExp)e) defines(tae.e);
			else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) defines(c);
		}
		visitStm(s,(Expression x){ if(auto de=cast(DefineExp)x) defines(de.e1); });
		visitStm(s,(Expression x){
			if(x in inCalls||x in redefined) return;
			if(auto id=cast(Identifier)x) if(isVar(id)&&varName(id) in consumed) ok=false;
		});
		size_t copied=0; // (the values that `cpX` can replace)
		Expression.CopyArgs args;
		args.postCopy=(Expression x,Expression c){ if(calls.canFind!((ce,y)=>ce is y)(x)) copied++; };
		s.copy(args);
		if(copied!=calls.length) ok=false;
		return ok?calls:null;
	}
	Expression knownVersion(Declaration d,Expression type,Location loc){ // (see `knownRead`)
		auto v=knownValueOf(d);
		if(!v||!v.isSemCompleted()||v.isSemError()||!v.type||hasBinders(v)||!v.isDeterministic()) return null;
		if(auto c=v.asIntegerConstant()){
			auto r=LiteralExp.makeInteger(c.get());
			r.loc=loc;
			return r;
		}
		if(v.subexpressions.any!(x=>cast(CallExp)x||cast(FieldExp)x||cast(IndexExp)x||cast(SliceExp)x)||!isSubtype(v.type,type)) return null;
		return v;
	}
	void analyze(SliceNode n,Expression s,Expression[] ext=null){
		SetX!Expression extSet;
		foreach(ce;ext) extSet.insert(ce);
		SetX!Identifier targets,partial,assigned,indexed;
		static if(language==silq) SetX!Identifier replacesQuantum; // (assigned variables whose previous versions are quantum: the assignment consumes them, as a definition from their values would, e.g., `sound:=0:int[32];` before `sound=n+1;`)
		IdMapX!(Identifier,Declaration) assignedVersions; // (the versions that assignments define, also those that `isPromoted`)
		IdMapX!(Identifier,Expression) assignedTypes; // (of the versions that assignments define, e.g., `!𝔹` for `t` in `t:=y[i]; t=true;` for `y[i]=true`, see `lowerIndexReplacement`)
		void lhs(Expression e,bool strong,bool fresh,AssignExp ae=null){
			if(auto id=cast(Identifier)e){
				if(id.constLookup) return;
				if(!strong) partial.insert(id);
				else if(fresh) targets.insert(id);
				else{
					assigned.insert(id);
					if(ae) foreach(r;ae.replacements) if(r.new_&&r.new_.name&&r.new_.name.id==varName(id)) {
						assignedVersions[id]=r.new_;
						if(auto t=typeForDecl(r.new_)) assignedTypes[id]=t;
					}
					static if(language==silq) if(ae) foreach(r;ae.replacements) if(r.previous&&r.previous.name&&r.previous.name.id==varName(id)) if(auto t=typeForDecl(r.previous)) if(!t.isClassical()) replacesQuantum.insert(id);
				}
			}else if(cast(IndexExp)e||cast(SliceExp)e){
				if(e.constLookup) return; // (read, as for a variable: e.g., a `const` argument of a reversed call, `t[0]` in `vector(t[0],dup(x)):=w`, the inverse of the transformation `w:=vector(t[0],dup(x))` of a `with` statement)
				auto r=componentRoot(e);
				if(auto id=cast(Identifier)r) partial.insert(id);
				else lhs(r,false,false);
			}else if(auto tae=cast(TypeAnnotationExp)e) lhs(tae.e,strong,fresh,ae);
			else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) lhs(c,strong,fresh,ae);
			else if(auto vec=cast(VectorExp)e) foreach(c;vec.e) lhs(c,strong,fresh,ae);
			else if(auto cat=cast(CatExp)e){ lhs(cat.e1,strong,fresh,ae); lhs(cat.e2,strong,fresh,ae); }
			else if(auto ce=cast(CallExp)e) lhs(ce.arg,strong,fresh,ae); // (reversed call)
		}
		visitStm(s,(Expression x){
			if(auto de=cast(DefineExp)x) lhs(de.e1,true,true);
			else if(auto ae=cast(AAssignExp)x) lhs(ae.e1,!!cast(AssignExp)x,false,cast(AssignExp)x);
			else if(cast(IndexExp)x||cast(SliceExp)x){
				if(auto id=cast(Identifier)componentRoot(x)) indexed.insert(id);
			}
		});
		bool definesRecomputed(Identifier id){ return recomputedAs(id,assignedTypes.get(id,id.type))||isPromoted(assignedVersions.get(id,null)); } // (also a classical version that a conditional merges into a quantum one, e.g., of `s` in `s:=0:𝔹; if c { s=1; }`: the meaning of `id` is the previous version)
		bool newlyLogged(Identifier id){ return id in assigned&&recomputed(id)&&!definesRecomputed(id); } // (a classical version of a variable whose previous version is recomputed: defined within the statement, as by a definition)
		SetX!Id fresh;
		foreach(id;targets) if(isVar(id)&&!recomputed(id)) fresh.insert(varName(id));
		SetX!Declaration within; // (versions that the statement defines)
		foreach(id;targets) if(id.meaning) within.insert(id.meaning);
		Scope[] inner;
		visitStm(s,(Expression x){
			if(auto ce=cast(CompoundExp)x) if(ce.blscope_) inner~=ce.blscope_;
			if(auto ae=cast(AAssignExp)x) foreach(r;ae.replacements) if(r.new_) within.insert(r.new_);
		});
		bool definedWithin(Identifier id){ // (derived only from versions that the statement defines, through splits and merges, e.g., a local of the transformation of a `with` in its body, not from a previous version)
			if(!id.meaning) return true;
			SetX!Declaration visited;
			bool rec(Declaration d){
				if(d in within||d in visited) return true;
				visited.insert(d);
				if(d.splitFrom) return rec(d.splitFrom);
				if(d.mergedFrom.length) return d.mergedFrom.all!(m=>rec(m));
				return d.scope_&&inner.any!(isc=>d.scope_.isNestedIn(isc));
			}
			return rec(id.meaning);
		}
		foreach(id;assigned) if(isVar(id)&&newlyLogged(id)) fresh.insert(varName(id));
		static if(language==silq) SetX!Id read; // (names among `n.uses` whose values the statement reads)
		static if(language==silq) SetX!Identifier inferred; // (the witnesses in inferred arguments, which the copies infer again, see `mentionsUnions`)
		static if(language==silq) MapX!(Id,Expression) partReads;
		static if(language==silq) void witnessesIn(Expression e){ // (that an expression which the recomputations do not run declares: they read their values from the logs)
			foreach(x;e.subexpressions) if(auto oe=cast(OpenExp)x) if(oe.declares) foreach(w;oe.witnesses) if(w&&w.name){
				auto name=w.name.id;
				n.cdefs.insert(name);
				n.cstrong.insert(name);
				n.cfresh.insert(name);
				n.cdecls[name]=w;
			}
		}
		visitStmSkip(s,(Expression x){
			if(x in extSet){
				n.extracted~=x;
				visitStm(x,(Expression y){
					if(auto id=cast(Identifier)y) if(consumes(id)) n.xconsumed.insert(varName(id));
				});
				static if(language==silq) witnessesIn(x);
				return false;
			}
			if(nonQfreeCall(x)) n.nonQfree=true;
			if(auto fd=cast(FunctionDef)x) if(fd.name){
				n.defs.insert(fd.name.id);
				n.strong.insert(fd.name.id);
			}
			static if(language==silq){
				VarDecl[] witnesses;
				if(auto de=cast(DefineExp)x) witnesses=de.witnesses;
				else if(auto ae=cast(AssignExp)x) witnesses=ae.witnesses;
				else if(auto oe=cast(OpenExp)x) if(oe.declares) witnesses=oe.witnesses;
				foreach(w;witnesses) if(w&&w.name){ n.witnesses~=w.name.id; n.cdecls[w.name.id]=w; }
				if(auto ce=cast(CallExp)x) if(ce.inferredArguments) if(auto sq=cast(CallExp)ce.e) if(sq.isSquare&&mentionsUnions(sq.arg))
					foreach(y;sq.arg.subexpressions) if(auto w=cast(Identifier)y) if(w.meaning&&isWitness(w.meaning)) inferred.insert(w);
			}
			static if(language==silq) if(auto part=partOf(x)){
				if(!definedWithin(classicalPart(x).base)) partReads[part]=x;
				witnessesIn(x);
				return false;
			}
			auto id=cast(Identifier)x;
			if(!id||!isVar(id)||hiddenAtLoop(id)) return true; // (a hidden variable, which only types mention, is not a variable of the loop of its name)
			static if(language==silq) if(id in inferred) return true;
			auto name=varName(id);
			bool def=id in targets||id in assigned;
			if(def?definesRecomputed(id):recomputed(id)){
				if(def){
					static if(language==silq) if(id in replacesQuantum){ // (the slices that keep the assignment keep the previous version)
						n.uses.insert(name);
						n.consumed.insert(name);
					}
					n.defs.insert(name);
					n.strong.insert(name);
					return true;
				}
				if(definedWithin(id)){ // (a version that the statement itself defines, e.g., of `t` for `if b { t:=dup(x); y⊕=t; }`)
					if(id in partial) n.defs.insert(name);
					return true;
				}
				n.uses.insert(name);
				static if(language==silq) read.insert(name);
				if(id.type&&!id.type.isClassical()&&!cast(FunctionDef)id.meaning) if(name !in invariantDecl) invariantDecl[name]=id.meaning;
				if(id in partial) n.defs.insert(name);
				else if(consumes(id)){
					if(id in indexed){ // (the rest of it is still defined)
						n.defs.insert(name);
						n.pconsumed.insert(name);
					}else n.consumed.insert(name);
				}
			}else{
				if(def){
					n.cdefs.insert(name);
					n.cstrong.insert(name);
					if(id in targets||newlyLogged(id)) n.cfresh.insert(name);
					if(id in targets) n.cdecls[name]=id.meaning;
					return true;
				}
				if(id in partial) n.cdefs.insert(name);
				if(name in fresh&&definedWithin(id)) return true; // (defined within the statement, not the previous version, e.g., `w` in `(t,w):=(t,w):⋃[j:!ℕ]. 𝔹^(m+j)×!𝔹^(m+j)`)
				n.cuses.insert(name);
				if(!id.constLookup&&!id.implicitDup) n.released.insert(name);
				if(name !in n.ctypes){
					n.ctypes[name]=id.type;
					n.creads[name]=id;
				}
			}
			return true;
		});
		static if(language==silq) foreach(u,x;partReads) if(ownerOf(u) !in n.uses){
			n.cuses.insert(u);
			n.ctypes[u]=x.type;
			n.creads[u]=classicalPart(x).base;
		}
		static if(language==silq) if(cast(AssignExp)s) foreach(u;n.uses) if(u in n.strong&&u !in read) n.replacedOnly.insert(u);
		visitStm(s,(Expression x){ // (the components of an annotation are the analyzed type, but copies refer to the type variables that it mentions)
			if(auto tae=cast(TypeAnnotationExp)x) if(tae.t&&tae.t !is tae.type&&!annotatesLength(tae)) visitStm(tae.t,(Expression y){
				if(auto id=cast(Identifier)y) if(isVar(id)&&!hiddenAtLoop(id)&&id.type&&(isTypeTy(id.type)||isQNumeric(id.type))) n.uses.insert(varName(id));
			});
		});
		visitStm(s,(Expression x){ // (the inverses of nested `with` statements write back what their transformations borrow, e.g., `k` for `with { c:=k; } do { c:=X(c); }` within the body of a replacement of components)
			auto we=cast(WithExp)x;
			if(!we||!we.itrans) return;
			void written(Expression e,bool whole){ // (as `lhs`: `whole` for a variable, not for the aggregate of a component)
				if(auto id=cast(Identifier)e){
					if(whole&&id.constLookup||!isVar(id)) return;
					auto name=varName(id);
					if(recomputed(id)){
						n.defs.insert(name);
						if(whole) n.strong.insert(name);
					}else n.cdefs.insert(name);
				}else if(cast(IndexExp)e||cast(SliceExp)e){
					written(componentRoot(e),false);
				}else if(auto tae=cast(TypeAnnotationExp)e) written(tae.e,whole);
				else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) written(c,whole);
				else if(auto vec=cast(VectorExp)e) foreach(c;vec.e) written(c,whole);
				else if(auto cat=cast(CatExp)e){ written(cat.e1,whole); written(cat.e2,whole); }
			}
			visitStm(we.itrans,(Expression y){ if(auto de=cast(DefineExp)y) written(de.e1,true); });
		});
		static if(language==silq) foreach(w;n.witnesses){ // (classical values that the statement defines, which the code after it mentions, e.g., `n₍₁₎+2` for `z.length` after `z:=grow(z,2);` with `z:𝔹[]`)
			n.cuses.remove(w);
			n.cdefs.insert(w);
			n.cstrong.insert(w);
			n.cfresh.insert(w);
		}
	}
	// analysis of an atom (with components for definitions of tuples of variables)
	void analyzeAtom(SliceNode n,Expression s){
		if(auto de=cast(DefineExp)s) if(auto m=cast(Identifier)de.e1) if(auto ce=cast(CallExp)de.e2) if(!ce.isSquare){
			Expression f=ce.e;
			while(cast(CallExp)f&&(cast(CallExp)f).isSquare) f=(cast(CallExp)f).e;
			auto fid=cast(Identifier)f;
			auto fd=fid?cast(FunctionDef)fid.meaning:null;
			import ast.modules:isInPrelude;
			if(fd&&isInPrelude(fd)&&fd.getName=="measure"&&isVar(m)&&m.type&&m.type.isClassical())
				if(auto u=cast(Identifier)ce.arg) if(consumes(u)){
					n.measured=varName(u);
					n.result=varName(m);
					n.resultType=m.type;
				}
		}
		auto ext=n.inR?null:extractable(s);
		auto de=cast(DefineExp)s;
		auto l=de?cast(TupleExp)de.e1:null,r=de?cast(TupleExp)de.e2:null;
		if(!de||de.isSwap||!l||!r||l.e.length!=r.e.length||l.e.length<2||!l.e.all!(x=>cast(Identifier)x&&!x.constLookup)){
			analyze(n,s,ext);
			return;
		}
		foreach(j;0..l.e.length){
			auto c=new SliceNode(K.atom,r.e[j],0,n.inR,n.region);
			analyze(c,r.e[j],ext);
			auto id=cast(Identifier)l.e[j];
			if(isVar(id)){
				auto name=varName(id);
				if(recomputed(id)){
					c.defs.insert(name);
					c.strong.insert(name);
				}else{
					c.cdefs.insert(name);
					c.cstrong.insert(name);
					c.cfresh.insert(name);
				}
			}
			n.comps~=c;
			n.lhs~=l.e[j];
			n.rhs~=r.e[j];
			foreach(x;only(&n.uses,&n.defs,&n.strong,&n.consumed,&n.pconsumed,&n.cuses,&n.cdefs,&n.cstrong,&n.cfresh,&n.xconsumed).zip(only(&c.uses,&c.defs,&c.strong,&c.consumed,&c.pconsumed,&c.cuses,&c.cdefs,&c.cstrong,&c.cfresh,&c.xconsumed)))
				foreach(v;*x[1]) x[0].insert(v);
			foreach(u,t;c.ctypes) if(u !in n.ctypes){
				n.ctypes[u]=t;
				n.creads[u]=c.creads[u];
			}
			foreach(u,d;c.cdecls) n.cdecls[u]=d;
			n.nonQfree|=c.nonQfree;
			n.extracted~=c.extracted;
			n.witnesses~=c.witnesses;
		}
	}
	// analysis of a sequence of statements (`strong`: defined by it, for a `with` transformation)
	void analyzeSeq(SliceNode n,Expression[] stms,bool isAtom){
		SetX!Id defined,cdefined,touched,firstStrong;
		foreach(t;stms){
			auto x=new SliceNode(K.atom,t,0,n.inR,n.region);
			analyze(x,t);
			bool before(Id u){ return u !in defined&&u !in cdefined; } // (the version before the sequence, e.g., not the component for `x[0]⊕=y;` after `x[0]=1;`, whose version before it is classical)
			foreach(u;x.uses) if(before(u)) n.uses.insert(u);
			foreach(u;x.consumed) if(before(u)) n.consumed.insert(u);
			foreach(u;x.pconsumed) if(before(u)) n.pconsumed.insert(u);
			foreach(u;x.cuses) if(u !in cdefined){
				static if(language==silq) if(ownerOf(u)!=u&&!before(ownerOf(u))){ // (of a version that the sequence defines)
					n.uses.insert(ownerOf(u));
					continue;
				}
				n.cuses.insert(u);
				if(u !in n.ctypes){
					n.ctypes[u]=x.ctypes[u];
					n.creads[u]=x.creads[u];
				}
			}
			foreach(d;x.strong) if(d !in touched) firstStrong.insert(d);
			foreach(u;x.consumed) defined.remove(u);
			foreach(d;x.defs) if(d !in x.consumed||d in x.strong) defined.insert(d);
			foreach(u;x.uses) touched.insert(u);
			foreach(d;x.defs) touched.insert(d);
			foreach(d;x.cdefs){
				cdefined.insert(d);
				n.cdefs.insert(d);
			}
			foreach(d;x.cstrong) n.cstrong.insert(d);
			foreach(d;x.cfresh) n.cfresh.insert(d);
			foreach(d;x.cdefs) if(auto m=x.cdecls.get(d,null)) n.cdecls[d]=m; else n.cdecls.remove(d);
			n.nonQfree|=x.nonQfree;
		}
		foreach(d;defined){
			n.defs.insert(d);
			if(!isAtom||d in firstStrong) n.strong.insert(d);
		}
		foreach(d;n.pconsumed) n.defs.insert(d);
	}
	SliceNode[] nodes;
	SetX!Id loopVarNames; // (variables of nested `for` loops)
	bool unsupported=false;
	SliceNode[] build(Expression[] stms,bool inR,SliceNode region){
		SliceNode[] r;
		SliceNode mk(K kind,Expression e){
			auto n=new SliceNode(kind,e,nodes.length,inR,region);
			nodes~=n;
			r~=n;
			return n;
		}
		void add(Expression s){
			static if(language==silq) if(auto dw=cast(DoWhileExp)s){ // (`a`: the body, `b`: the reset)
				auto n=mk(K.loop,s);
				analyze(n,dw.cond);
				n.a=build(dw.bdy.s,inR,region);
				if(dw.reset) n.b=build(dw.reset.s,inR,region);
				return;
			}
			if(auto ce=cast(CompoundExp)s){
				if(!ce.blscope_){
					foreach(t;ce.s) add(t);
					return;
				}
				auto n=mk(K.block,s);
				n.a=build(ce.s,inR,region);
			}else if(auto ite=cast(IteExp)s){
				auto n=mk(K.ite,s);
				n.quantum=!(ite.cond.type&&ite.cond.type.isClassical());
				analyze(n,ite.cond);
				auto nregion=region?region:n.quantum?n:null;
				n.a=build(ite.then.s,inR||n.quantum,nregion);
				if(ite.othw) n.b=build(ite.othw.s,inR||n.quantum,nregion);
				static if(language==silq) foreach(b;[ite.then,ite.othw]) if(auto bs=b?cast(BlockScope)b.blscope_:null) foreach(w;bs.mergeWitnesses) if(w[0].name){ // (its merge declares them for the code after it)
					auto name=w[0].name.id;
					n.cdefs.insert(name);
					n.cstrong.insert(name);
					n.cfresh.insert(name);
					n.cdecls[name]=w[0];
				}
			}else if(auto fe=cast(ForExp)s){
				auto rng=fe.aggr.isRange;
				if(!rng||!fe.loopVar){
					unsupported=true;
					return;
				}
				auto n=mk(K.loop,s);
				analyze(n,rng.left);
				if(rng.step) analyze(n,rng.step);
				analyze(n,rng.right);
				loopVarNames.insert(fe.loopVar.name.id);
				n.a=build(fe.bdy.s,inR,region);
			}else if(auto re=cast(RepeatExp)s){
				auto n=mk(K.loop,s);
				analyze(n,re.num);
				n.a=build(re.bdy.s,inR,region);
			}else if(auto we=cast(WhileExp)s){
				auto n=mk(K.loop,s);
				analyze(n,we.cond);
				n.a=build(we.bdy.s,inR,region);
			}else if(auto we=cast(WithExp)s){
				if(we.isIndices){ // (replacement of components: an atom)
					auto n=mk(K.atom,s);
					analyzeSeq(n,we.trans.s~we.bdy.s~(we.itrans?we.itrans.s:[]),true);
					return;
				}
				auto n=mk(K.with_,s);
				foreach(t;we.trans.s){
					auto c=new SliceNode(K.atom,t,0,inR,region);
					analyzeSeq(c,[t],false);
					n.comps~=c;
				}
				analyzeSeq(n,we.trans.s,false);
				if(we.itrans){ // (it can also define variables of its own, e.g., temporaries, or the length in `x:=x:⋃[n:!ℕ]. 𝔹^(2·n);`)
					auto x=new SliceNode(K.atom,we.itrans,0,inR,region);
					analyzeSeq(x,we.itrans.s,false);
					foreach(d;x.cdefs) if(d !in n.cfresh&&(d in n.cuses||d in n.cdefs)){
						n.cdefs.insert(d);
						n.writtenBack.insert(d);
					}
					foreach(d;x.strong) if(d in n.uses&&d !in n.defs&&d !in n.consumed&&d !in n.pconsumed) n.restored.insert(d);
				}
				n.a=build(we.bdy.s,inR,region);
			}else{
				auto n=mk(K.atom,s);
				analyzeAtom(n,s);
			}
		}
		foreach(s;stms) add(s);
		return r;
	}
	auto body_=build(loop.bdy.s,false,null);
	static if(isDoWhile) auto reset_=build(loop.reset.s,false,null); // (runs after the condition, before each further iteration)
	else SliceNode[] reset_=null;
	if(unsupported) return null;
	SetX!Id bodyDefs; // (names that the loop body changes)
	foreach(n;nodes){
		foreach(d;n.defs) bodyDefs.insert(d);
		foreach(d;n.consumed) bodyDefs.insert(d);
		foreach(d;n.cdefs) bodyDefs.insert(d);
	}
	foreach(v;loopVarNames) bodyDefs.insert(v);
	static if(is(T==ForExp)){
		auto mainVar=loop.loopVar.name.id;
		if(mainVar in bodyDefs) return null;
	}
	static if(is(T==WhileExp)||isDoWhile){
		auto cnode=new SliceNode(K.atom,loop.cond,0,false,null);
		analyze(cnode,loop.cond);
		if(cnode.consumed.length||cnode.pconsumed.length) return null; // (the recomputation does not evaluate the condition)
	}
	bool definesCarried(SliceNode n,Id d){ // (a carried classical variable that an assignment defines without reading it, e.g., `k` for `(x,k):=p;`: the recomputation defines another variable instead, as it reads the values of `k` from the logs)
		auto de=cast(DefineExp)n.e;
		if(!de||de.isSwap||n.comps.length||d !in carriedNames||d !in n.cfresh||d in n.cuses) return false;
		auto tpl=cast(TupleExp)de.e1;
		return tpl&&tpl.e.any!((x){ auto id=cast(Identifier)x; return id&&varName(id)==d; });
	}
	// classical values that the recomputation can read directly (the others are logged or, in quantum regions, recomputed)
	bool available(Id u){
		u=ownerOf(u);
		static if(is(T==ForExp)) if(u==mainVar) return true;
		return u in loopVarNames||u !in bodyDefs;
	}
	// (the whole loop is lowered precisely if its body is `qfree` and only carries the lifted state of a single class
	// whose dependencies include all quantum variables that the loop reads, except those that stay recomputable anyway)
	{
		bool bodyQfree=!nodes.any!(n=>n.nonQfree||n.extracted.length);
		static if(is(T==WhileExp)||isDoWhile) bodyQfree&=!cnode.nonQfree;
		if(bodyQfree&&allLifted&&classDeps.length==1){
			bool precise=true;
			bool local(Declaration d){ // (of a nested block of the body, e.g., the temporary for the replaced component in `x[i]:=X(x[i])`)
				return d.derivedSequence.all!((x){
					if(!x.scope_) return false;
					static if(isDoWhile) if(x.scope_.isNestedIn(loop.reset.blscope_)) return true;
					return x.scope_.isNestedIn(loop.bdy.blscope_);
				});
			}
			foreach(u,d;invariantDecl){
				if(u in bodyDefs||local(d)||permanent(d)) continue;
				bool found=false;
				foreach(x;classDeps[0].dependencies) if(x.canonicalSource is d.canonicalSource) found=true;
				if(!found) precise=false;
			}
			if(precise){
				lowersPrecisely=true;
				return null;
			}
		}
	}
	SetX!Id[] regionLocal=new SetX!Id[](nodes.length); // (classical variables that a quantum region defines)
	foreach(n;nodes) if(n.region) foreach(d;n.cfresh) regionLocal[n.region.id].insert(d);
	int diverging(SliceNode n){ // (1 or 2: the branch of a classical conditional that diverges while the other one continues, which the recomputations run instead of the conditional, also in a quantum region, where the main loop runs the conditional; 1: the body of a loop that diverges, e.g., `for j in 0..3 { forget(b); assert(false); }`, as the code after the loop only runs if it has no iterations, which the recomputations skip)
		if(n.kind==K.loop){
			if(auto fe=cast(ForExp)n.e) return definitelyReturns(fe.bdy);
			if(auto re=cast(RepeatExp)n.e) return definitelyReturns(re.bdy);
			if(auto we=cast(WhileExp)n.e) return definitelyReturns(we.bdy);
			return 0;
		}
		if(n.kind!=K.ite||n.quantum) return 0;
		auto ite=cast(IteExp)n.e;
		auto t=definitelyReturns(ite.then),e=ite.othw&&definitelyReturns(ite.othw);
		return t==e?0:t?1:2;
	}
	// consumption within statements (for statements that are not part of a recomputation)
	SetX!Id[] subConsumed=new SetX!Id[](nodes.length);
	SetX!Id consumedIn(SliceNode n){
		auto r=n.kind==K.with_?SetX!Id.init:n.consumed.dup; // (the inverse of a transformation restores what it consumes)
		foreach(u;n.xconsumed) r.insert(u);
		auto dv=diverging(n);
		static if(language==silq) if(n.kind==K.ite&&n.quantum){ // (also a branch of a quantum conditional that diverges: the code after the conditional continues the other one, as in the analysis, e.g., `b` in `if c { } else { forget(b); assert(false); }` with `c:𝔹`, which a slice that omits the conditional does not forget)
			auto ite=cast(IteExp)n.e;
			auto t=definitelyReturns(ite.then),e=ite.othw&&definitelyReturns(ite.othw);
			dv=t==e?0:t?1:2;
		}
		foreach(i,c;n.a~n.b){
			auto cr=consumedIn(c);
			if(dv==(i<n.a.length?1:2)) continue; // (the path does not continue, e.g., `b` in `if i>=10 { b:=X(b); assert(false); }`)
			foreach(u;cr) r.insert(u);
		}
		foreach(u;n.restored) r.remove(u);
		subConsumed[n.id]=r.dup;
		return r;
	}
	foreach(n;body_~reset_) consumedIn(n);
	// backward slicing for each class
	struct Live{ SetX!Id q,c; } // (names whose values are needed: `c` for classical values in quantum regions)
	static Live dupL(Live l){ return Live(l.q.dup,l.c.dup); }
	static Live joinL(Live x,Live y){
		auto r=dupL(x);
		foreach(v;y.q) r.q.insert(v);
		foreach(v;y.c) r.c.insert(v);
		return r;
	}
	static bool eqL(ref Live x,ref Live y){ return x.q==y.q&&x.c==y.c; }
	struct Slice{
		size_t cls;
		bool[] kept;
		SetX!Id[] entryLogs; // (classical values that quantum regions and `with` transformations read)
		SetX!Id[] disp,dispAfter; // (values to forget before or after the statement: what the original computation consumes)
		bool[][] compKept; // (recomputed components of atoms)
		bool[] measDisp; // (the value consumed by a measurement is forgotten using its logged result)
		SetX!Id carried; // (the class and the other lifted variables it reads)
		SetX!Id locals; // (carried variables whose values the recomputation only needs within iterations)
		Q!(Id,Expression)[][] reads; // (logged classical values that the recomputation reads before the statements)
		MapX!(Id,Expression)[] knownReads,knownMerged; // (the values of those that it computes instead, see `knownRead`)
		Q!(Id,Expression)[][] mergedReads,mergedVarTypes; // (logged classical values that the recomputation reads after the conditionals that change them, and the recomputed variables that these merge, with their merged types, which mention those values, see `planMergedReads`)
		bool[] evaluated; // (conditions that the recomputation evaluates again, see `evaluatesAgain`)
		SliceNode[] trans; // (the parts of the transformations of `with` statements that the statements of their bodies which it runs need: the node itself for the whole transformation, or `null`)
		SetX!Id[] liveBefore; // (the recomputed values that it needs before the conditionals)
		SetX!Id[] availAfter; // (the values that the recomputation has after the conditionals, see `planMergedReads`)
		static if(language==silq) SetX!Id[] redefined; // (variables that assignments change whose previous values the recomputation has forgotten before, where it omits an earlier assignment, e.g., `x` at `x=1` for `x=0; x=1;`)
	}
	Slice S;
	bool fwdFailed=false;
	SetX!Id droppedDefs; // (values that statements which are not part of the recomputation change)
	bool anyKept(SliceNode[] ns){ return ns.any!(c=>S.kept[c.id]); }
	static bool omittable(Expression s){ // (whether a recomputation can omit the statement of a transformation: it has no loops and defines no functions)
		return !s.subexpressions.any!((x){
			static if(language==silq) if(cast(DoWhileExp)x) return true;
			return cast(ForExp)x||cast(WhileExp)x||cast(RepeatExp)x||cast(FunctionDef)x;
		});
	}
	Live backNode(SliceNode n,Live live){
		Live back(SliceNode[] ns,Live l){
			foreach_reverse(c;ns) l=backNode(c,l);
			return l;
		}
		final switch(n.kind){
			case K.atom:{
				if(n.comps.length){
					auto ck=new bool[](n.comps.length);
					foreach(j,c;n.comps){
						foreach(d;c.defs) if(d in live.q) ck[j]=true;
						if(n.inR) foreach(d;c.cdefs) if(d in live.c) ck[j]=true;
					}
					if(!ck.any) return live;
					S.kept[n.id]=true;
					S.compKept[n.id]=ck;
					auto r=dupL(live);
					foreach(c;n.comps){
						foreach(d;c.strong) r.q.remove(d);
						foreach(d;c.cstrong) r.c.remove(d);
					}
					foreach(j,c;n.comps) if(ck[j]){
						foreach(u;c.uses) r.q.insert(u);
						if(n.inR) foreach(u;c.cuses) if(!available(u)) r.c.insert(u);
					}
					return r;
				}
				bool k=false;
				foreach(d;n.defs) if(d in live.q) k=true;
				if(n.inR) foreach(d;n.cdefs) if(d in live.c) k=true;
				if(!k) return live;
				S.kept[n.id]=true;
				auto r=dupL(live);
				foreach(d;n.strong) r.q.remove(d);
				foreach(d;n.cstrong) r.c.remove(d);
				foreach(u;n.uses){
					static if(language==silq) if(u in n.replacedOnly) continue; // (an earlier assignment only has to forget the value before it, see `fwdNode`)
					r.q.insert(u);
				}
				if(n.inR) foreach(u;n.cuses) if(!available(u)) r.c.insert(u);
				return r;
			}
			case K.ite:{
				auto dv=diverging(n);
				auto lt=back(n.a,dv==1?Live.init:dupL(live)),le=back(n.b,dv==2?Live.init:dupL(live));
				if(!anyKept(n.a)&&!anyKept(n.b)) return live;
				S.kept[n.id]=true;
				auto r=joinL(lt,le);
				if(n.quantum||n.inR&&!dv){ // (otherwise, the condition is logged or not evaluated)
					foreach(u;n.uses) r.q.insert(u);
					foreach(u;n.cuses) if(!available(u)) r.c.insert(u);
				}
				if(n.quantum&&!n.inR){
					S.entryLogs[n.id]=r.c;
					r.c=SetX!Id.init;
				}
				S.liveBefore[n.id]=r.q.dup;
				return r;
			}
			case K.loop:{
				if(diverging(n)) return live;
				static if(language==silq) if(cast(DoWhileExp)n.e){ // (`a`: the body, after which the loop exits, `b`: the reset)
					auto lx=dupL(live); // (needed after the body)
					if(n.inR){ // (otherwise, the number of iterations is logged)
						foreach(u;n.uses) lx.q.insert(u);
						foreach(u;n.cuses) if(!available(u)) lx.c.insert(u);
					}
					Live ls; // (needed at the start of the body)
					for(;;){
						auto ls2=joinL(ls,back(n.a,joinL(lx,back(n.b,dupL(ls)))));
						if(eqL(ls2,ls)) break;
						ls=ls2;
					}
					if(!anyKept(n.a)&&!anyKept(n.b)) return live;
					S.kept[n.id]=true;
					return ls;
				}
				auto lc=dupL(live); // (needed at the end of the body)
				if(n.inR&&cast(WhileExp)n.e){ // (the condition is evaluated after each iteration)
					foreach(u;n.uses) lc.q.insert(u);
					foreach(u;n.cuses) if(!available(u)) lc.c.insert(u);
				}
				auto le=dupL(lc);
				Live ls;
				for(;;){
					ls=back(n.a,dupL(le));
					auto le2=joinL(lc,ls);
					if(eqL(le2,le)) break;
					le=le2;
				}
				if(!anyKept(n.a)) return live;
				S.kept[n.id]=true;
				auto r=le;
				if(n.inR){ // (otherwise, the header is logged)
					foreach(u;n.uses) r.q.insert(u);
					foreach(u;n.cuses) if(!available(u)) r.c.insert(u);
				}
				return r;
			}
			case K.with_:{
				// (the inverse transformation consumes what the transformation defines, to restore what it consumes; the kept statements of the body may not need all statements of the transformation, e.g., `u:=dup(b);` in `with { t:=dup(a); } do { if t { x:=X(x); } u:=dup(b); }`)
				auto keep=new bool[](n.comps.length);
				bool wholly=n.restored.length!=0; // (the inverse defines a variable again that the body consumes)
				bool changed;
				Live r;
				do{
					changed=false;
					auto lb=dupL(live);
					foreach(j,c;n.comps){ // (the inverse of the first statement runs last)
						bool restores=wholly||keep[j];
						foreach(names;only(&c.consumed,&c.pconsumed)) foreach(u;*names) if(u in lb.q) restores=true;
						if(restores) foreach(d;c.strong) lb.q.insert(d);
					}
					r=back(n.a,lb);
					if(!anyKept(n.a)) return live;
					SetX!Id touched,read; // (what the statements that it runs mention, and the classical values that those of the transformation read)
					void touch(SliceNode m){ foreach(names;only(&m.uses,&m.defs,&m.strong,&m.consumed,&m.pconsumed)) foreach(u;*names) touched.insert(u); }
					void touchKept(SliceNode m){
						if(!S.kept[m.id]) return;
						if(m.kind==K.with_){
							if(S.trans[m.id]) touch(S.trans[m.id]);
						}else if(m.comps.length){
							foreach(j,c;m.comps) if(S.compKept[m.id][j]) touch(c);
						}else touch(m);
						foreach(c;m.a~m.b) touchKept(c);
					}
					foreach(c;n.a) touchKept(c);
					foreach_reverse(j,c;n.comps){
						bool needed=wholly||keep[j]||!omittable(c.e);
						foreach(names;only(&c.defs,&c.strong,&c.consumed,&c.pconsumed)) foreach(d;*names) if(d in touched) needed=true;
						foreach(d;c.cdefs) if(d in r.c||d in read) needed=true;
						if(!needed){
							foreach(d;c.strong) if(d !in live.q) r.q.remove(d);
							continue;
						}
						if(!keep[j]) keep[j]=changed=true;
						touch(c);
						foreach(d;c.strong) r.q.remove(d);
						foreach(d;c.cdefs) r.c.remove(d);
						foreach(u;c.uses) r.q.insert(u);
						foreach(u;c.cuses){
							read.insert(u);
							if(n.inR&&!available(u)) r.c.insert(u);
						}
					}
				}while(changed); // (the inverses of the statements that it runs need what they define at the end of the body)
				S.kept[n.id]=true;
				SliceNode t=null;
				if(keep.all||wholly) t=n;
				else if(keep.any){
					t=new SliceNode(K.with_,n.e,n.id,n.inR,n.region);
					foreach(j,c;n.comps) if(keep[j]) t.comps~=c;
					analyzeSeq(t,t.comps.map!(c=>c.e).array,false);
					foreach(d;n.writtenBack) if(d in t.cuses||d in t.cdefs){
						t.cdefs.insert(d);
						t.writtenBack.insert(d);
					}
				}
				S.trans[n.id]=t;
				if(t&&!n.inR){
					SetX!Id cl;
					foreach(u;t.cuses) if(!available(u)) cl.insert(u);
					S.entryLogs[n.id]=cl;
				}
				return r;
			}
			case K.block:{
				auto r=back(n.a,dupL(live));
				if(!anyKept(n.a)) return live;
				S.kept[n.id]=true;
				return r;
			}
		}
	}
	// forward pass: values that the recomputation computes but the original computation consumes in statements that are
	// not part of the recomputation are forgotten there
	SetX!Id fwdNode(SliceNode n,SetX!Id avail){
		SetX!Id fwd(SliceNode[] ns,SetX!Id l){
			foreach(c;ns) l=fwdNode(c,l);
			return l;
		}
		S.disp[n.id]=SetX!Id.init;
		S.dispAfter[n.id]=SetX!Id.init;
		void dispose(ref SetX!Id names,bool after=false){
			SetX!Id d;
			foreach(u;names) if(u in avail) d.insert(u);
			foreach(u;d){
				(after?S.dispAfter:S.disp)[n.id].insert(u);
				avail.remove(u);
			}
		}
		if(!S.kept[n.id]){
			dispose(subConsumed[n.id]);
			// (the recomputed value is the measured one unless other statements change it)
			S.measDisp[n.id]=n.measured!=Id.init&&n.measured in S.disp[n.id]&&n.measured !in droppedDefs;
			return avail;
		}
		final switch(n.kind){
			case K.atom:
				if(n.comps.length){
					// (what the components that are not recomputed consume is forgotten after the atom, unless another
					// component redefines it)
					auto ck=S.compKept[n.id];
					SetX!Id before,after,redefined,read;
					foreach(j,c;n.comps) if(ck[j]){
						foreach(d;c.strong) redefined.insert(d);
						foreach(u;c.uses) read.insert(u);
						foreach(u;c.xconsumed) before.insert(u);
					}
					foreach(j,c;n.comps) if(!ck[j]) foreach(cs;only(&c.consumed,&c.xconsumed)) foreach(u;*cs){
						if(u !in redefined) after.insert(u);
						else if(u in read&&u in avail) fwdFailed=true;
						else before.insert(u);
					}
					dispose(before);
					foreach(j,c;n.comps) if(ck[j]) foreach(u;c.consumed) avail.remove(u);
					foreach(j,c;n.comps) if(ck[j]) foreach(d;c.defs) if(d !in c.consumed||d in c.strong) avail.insert(d);
					dispose(after,true);
					return avail;
				}
				dispose(n.xconsumed);
				static if(language==silq){ if(auto ae=cast(AssignExp)n.e){
					foreach(d;n.strong) if(d !in avail) S.redefined[n.id].insert(d);
					auto tpl=cast(TupleExp)ae.e1;
					if(S.redefined[n.id].length&&!cast(Identifier)ae.e1&&!(tpl&&tpl.e.all!(x=>!!cast(Identifier)x))) fwdFailed=true;
				}else{ // (together with components, e.g., `t` for `t=0; (x[1],t)=(dup(b),dup(a));`, see `withSeparateAssignments`)
					SetX!Id defined,assigned;
					visitStm(n.e,(Expression x){
						auto de=cast(DefineExp)x;
						if(auto ae=de?null:cast(AssignExp)x) visitStm(ae.e1,(Expression y){ if(auto id=cast(Identifier)y) if(!id.constLookup) assigned.insert(varName(id)); });
						else if(de) visitStm(de.e1,(Expression y){ if(auto id=cast(Identifier)y) if(!id.constLookup) defined.insert(varName(id)); });
					});
					foreach(d;assigned) if(d in n.strong&&d !in defined&&d !in avail) fwdFailed=true;
				} }
				foreach(u;n.consumed) avail.remove(u);
				foreach(d;n.defs) if(d !in n.consumed||d in n.strong) avail.insert(d);
				return avail;
			case K.ite:{
				auto dv=diverging(n);
				if(n.quantum||n.inR&&!dv) foreach(u;n.consumed) avail.remove(u);
				else dispose(n.consumed);
				auto at=fwd(n.a,avail.dup),ae=fwd(n.b,avail.dup);
				SetX!Id r;
				if(dv) r=dv==1?ae:at;
				else foreach(u;at) if(u in ae) r.insert(u);
				S.availAfter[n.id]=r.dup;
				return r;
			}
			case K.loop:{
				if(n.inR) foreach(u;n.consumed) avail.remove(u);
				else dispose(n.consumed);
				auto entry=avail.dup;
				static if(language==silq) if(cast(DoWhileExp)n.e){
					for(;;){
						auto exit=fwd(n.a,entry.dup);
						auto end=fwd(n.b,exit.dup);
						SetX!Id lost;
						foreach(u;entry) if(u !in end) lost.insert(u);
						if(!lost.length) return exit;
						foreach(u;lost){
							S.disp[n.id].insert(u);
							entry.remove(u);
						}
					}
				}
				for(;;){
					auto end=fwd(n.a,entry.dup);
					SetX!Id lost;
					foreach(u;entry) if(u !in end) lost.insert(u);
					if(!lost.length) break;
					foreach(u;lost){
						S.disp[n.id].insert(u);
						entry.remove(u);
					}
				}
				return entry;
			}
			case K.with_:{
				auto t=S.trans[n.id];
				if(!t) return fwd(n.a,avail);
				SetX!Id updated; // (the inverse restores them as well, e.g., `x` for `with { x⊕=y; } do { … }`)
				foreach(d;t.strong) if(d in avail) updated.insert(d);
				foreach(u;t.consumed) avail.remove(u);
				foreach(d;t.strong) avail.insert(d);
				avail=fwd(n.a,avail);
				foreach(d;t.strong) if(d !in updated) avail.remove(d);
				foreach(u;t.consumed) avail.insert(u);
				foreach(u;t.restored) avail.insert(u);
				return avail;
			}
			case K.block:{
				auto inner=fwd(n.a,avail.dup);
				SetX!Id r;
				foreach(u;inner) if(u in avail) r.insert(u);
				return r;
			}
		}
	}
	Live back(SliceNode[] ns,Live live){
		foreach_reverse(n;ns) live=backNode(n,live);
		return live;
	}
	SetX!Id fwd(SliceNode[] ns,SetX!Id avail){
		foreach(n;ns) avail=fwdNode(n,avail);
		return avail;
	}
	Live backIteration(size_t cls,Live le){ // (needed at the start of an iteration, from what is needed at its end)
		static if(isDoWhile){
			auto lx=back(reset_,le);
			foreach(v;classVars[cls]~classExits[cls]) lx.q.insert(v); // (the loop exits after the body)
			return back(body_,lx);
		}else return back(body_,le);
	}
	Slice[] slices;
	bool sliceClass(size_t cls){
		fwdFailed=false;
		S=Slice(cls,new bool[](nodes.length),new SetX!Id[](nodes.length),new SetX!Id[](nodes.length),new SetX!Id[](nodes.length),new bool[][](nodes.length),new bool[](nodes.length));
		S.availAfter=new SetX!Id[](nodes.length);
		static if(language==silq) S.redefined=new SetX!Id[](nodes.length);
		S.evaluated=new bool[](nodes.length);
		S.trans=new SliceNode[](nodes.length);
		S.liveBefore=new SetX!Id[](nodes.length);
		Live le;
		foreach(v;classVars[cls]) le.q.insert(v);
		for(;;){
			auto ls=backIteration(cls,dupL(le));
			auto le2=dupL(le);
			foreach(v;ls.q) if(v in carriedNames) le2.q.insert(v);
			if(eqL(le2,le)) break;
			le=le2;
		}
		S.kept[]=false;
		S.entryLogs=new SetX!Id[](nodes.length);
		S.compKept=new bool[][](nodes.length);
		auto ls=backIteration(cls,dupL(le));
		foreach(v;le.q) if(v !in liftedNames) return false; // (the class depends on a carried variable that is not lifted)
		foreach(v;ls.q) if(v in bodyDefs&&v !in liftedNames) return false;
		if(ls.c.length) return false;
		S.carried=le.q.dup;
		foreach(n;nodes){
			if(!S.kept[n.id]) continue;
			final switch(n.kind){
				case K.atom:
					foreach(c;n.comps.length?n.comps.zip(S.compKept[n.id]).filter!(x=>x[1]).map!(x=>x[0]).array:[n]){
						if(c.nonQfree) return false;
						if(n.inR){
							foreach(d;c.cdefs) if(d !in regionLocal[n.region.id]) return false;
						}else foreach(d;c.cdefs) if((d !in c.cuses||available(d))&&(d in carriedNames||d !in c.cfresh)&&!definesCarried(n,d)) return false; // (values read from the logs can be changed)
					}
					break;
				case K.ite:
					if((n.quantum||n.inR)&&n.nonQfree) return false;
					if(n.quantum&&!n.inR) foreach(u;S.entryLogs[n.id]) if(u in regionLocal[n.id]) return false;
					break;
				case K.loop:
					if(n.inR&&n.nonQfree) return false;
					if(n.consumed.length||n.pconsumed.length) return false;
					break;
				case K.with_:{
					auto t=S.trans[n.id];
					if(!t) break;
					if(t.nonQfree) return false;
					foreach(d;t.cdefs) if(d !in t.cfresh&&(n.inR||d !in t.cuses||available(d))) return false;
					break;
				}
				case K.block:
					break;
			}
		}
		bool ownExit(Id d){
			static if(isDoWhile) return classExits[cls].canFind(d); // (the recomputation defines its version at the exit)
			else return false;
		}
		foreach(n;nodes) if(S.kept[n.id]) foreach(d;n.strong) if(d in carriedNames&&d !in S.carried&&!ownExit(d)) S.locals.insert(d);
		droppedDefs=SetX!Id.init;
		foreach(n;nodes){
			if(n.kind!=K.atom&&n.kind!=K.with_) continue;
			if(!S.kept[n.id]) foreach(d;n.defs) droppedDefs.insert(d);
			else if(n.kind==K.atom) foreach(j,c;n.comps) if(!S.compKept[n.id][j]) foreach(d;c.defs) droppedDefs.insert(d);
		}
		static if(isDoWhile){
			auto exit=fwd(body_,S.carried.dup);
			foreach(v;S.carried) if(v !in exit) return false; // (the recomputation exits after the body as well)
			foreach(v;classExits[cls]) if(v !in exit) return false;
			auto end=fwd(reset_,exit);
		}else auto end=fwd(body_,S.carried.dup);
		if(fwdFailed) return false;
		foreach(v;S.carried) if(v !in end) return false;
		slices~=S;
		return true;
	}
	foreach(cls;0..classDeps.length){
		if(sliceClass(cls)) continue;
		static if(isDoWhile){
			if(classExits[cls].any!(v=>v in carriedNames)){ // (the recomputation needs the value of a carried variable at the entry: the main loop computes its version at the exit)
				foreach(v;classExits[cls]) if(v in carriedNames) exitLifted.remove(v);
				classExits[cls]=classExits[cls].filter!(v=>v !in carriedNames).array;
				if(!classVars[cls].length&&!classExits[cls].length||sliceClass(cls)) continue;
			}
			if(classExits[cls].length){ // (the main loop computes these definitions instead)
				foreach(v;classExits[cls]) exitLifted.remove(v);
				classExits[cls]=null;
				if(!classVars[cls].length||sliceClass(cls)) continue;
			}
		}
		return null;
	}
	if(!slices.length) return null;
	// logs
	enum LogKey{ value, call, cond, left, step, right, num, count, measurement, merged } // (`merged`: the version of a value after a conditional that changes it, see `planMergedReads`)
	struct Log{
		size_t node;
		LogKey key;
		Id var,name;
		Expression type,stored;
		size_t idx; // (of an extracted call)
	}
	Log[] logs;
	size_t logOf(size_t node,LogKey key,Id var,Expression type,size_t idx=0){
		foreach(i,ref l;logs) if(l.node==node&&l.key==key&&l.var==var&&l.idx==idx) return i;
		logs~=Log(node,key,var,freshName(),type,null,idx);
		return logs.length-1;
	}
	// (the recomputed parts of an atom)
	SliceNode[] keptParts(SliceNode n,ref Slice sl){
		if(!n.comps.length) return [n];
		SliceNode[] r;
		foreach(j,c;n.comps) if(sl.compKept[n.id][j]) r~=c;
		return r;
	}
	// (classical conditions and loop headers that only read values that the loop does not change are not logged: the
	// recomputations evaluate them as well)
	bool direct(Expression e){
		auto t=new SliceNode(K.atom,e,0,false,null);
		analyze(t,e);
		if(t.uses.length||t.defs.length||t.consumed.length||t.pconsumed.length||t.cdefs.length||t.nonQfree) return false;
		foreach(u;t.cuses) if(!available(u)) return false;
		return true;
	}
	SetX!Id[] writesOf=new SetX!Id[](nodes.length); // (classical values that the statements change)
	SetX!Id changedParts(SliceNode n){ // (the parts of variables that the statement, or the transformation, changes)
		SetX!Id r;
		static if(language==silq) foreach(u,_;parts) foreach(s;only(&n.defs,&n.consumed,&n.pconsumed,&n.cdefs)) if(ownerOf(u) in *s) r.insert(u);
		return r;
	}
	SetX!Id writes(SliceNode n){
		auto r=n.cdefs.dup;
		foreach(u;changedParts(n)) r.insert(u);
		auto dv=n.kind==K.ite?diverging(n):0; // (not in the branch of a conditional that diverges, which the recomputations do not run, see `diverging`: the code after the conditional reads the versions from before it, e.g., of `t` after `if d { t[1]=4; assert(false); } else { … }`)
		foreach(i,c;n.a~n.b){
			auto w=writes(c);
			if(dv&&(dv==1)==(i<n.a.length)) continue;
			foreach(u;w) r.insert(u);
		}
		writesOf[n.id]=r.dup;
		return r;
	}
	foreach(n;body_~reset_) writes(n);
	// (logged values that the type `t` mentions)
	bool local(Scope s){ // (within the body of the loop or the reset)
		if(!s) return false;
		static if(isDoWhile) if(loop.reset&&loop.reset.blscope_&&s.isNestedIn(loop.reset.blscope_)) return true;
		return loop.bdy.blscope_&&s.isNestedIn(loop.bdy.blscope_);
	}
	bool readable(Identifier id,ref MapSX!(Id,Declaration) have){ // (the recomputation has the version `id` of a variable: one of `have`, the versions that it read or computed before, e.g., also the witnesses that it declares, or the one from before the loop, if the loop does not change the variable; or a copy of it, e.g., the `const` parameter of the function of an enclosing loop that stands for it; not another version of its name, e.g., for `m` in the value `m+1` of `n` after `n:=m+1; m=5;`)
		if(!isVar(id)) return false;
		auto v=varName(id);
		Declaration d=null;
		if(auto p=have.getPtr(v)) d=*p;
		else if(available(v)){
			static if(language==silq) if(isUnionWitness(id.meaning)) return false;
			bool loopVar=v in loopVarNames?true:false;
			static if(is(T==ForExp)) if(v==mainVar) loopVar=true;
			if(loopVar) return local(id.meaning.scope_);
			d=state.origStateSnapshot.entry(v,false); // (as for `hidden`)
			if(!d) if(auto psc=sc.parentScope()) d=psc.lookup(mk!Identifier(loop.loc,v),false,true,Lookup.probing,null);
		}
		if(!d||cast(DeadDecl)d) return false;
		for(auto i=0;i<100;i++){
			if(d.canonicalSource is id.meaning.canonicalSource) return true;
			static if(language==silq) auto source=cast(Identifier)knownSourceOf(d);
			else Identifier source=null;
			if(!source||!source.meaning||source.meaning is d) return false;
			d=source.meaning;
		}
		return false;
	}
	Expression knownRead(Declaration d,Expression type,Location loc,ref MapSX!(Id,Declaration) have){ // (the value of the version `d` of a classical variable that the analysis knows, which the recomputations can compute instead of reading it from a log, so that their analysis knows it as well, e.g., `1` for `l` in `l:=z.length-1; (a:𝔹^1)~(b:𝔹^l):=z;` with `z:𝔹^2`, in terms of variables that the recomputation has, see `readable`: if the known value mentions others, by the definition of `d`, e.g., `n` for `k` in `n:=m+1; m=5; for i in 0..s { k:=n; … }`)
		MapX!(Declaration,Expression) memo;
		Expression rec(Declaration d,Expression type,Location loc){
			if(d in memo) return memo[d];
			memo[d]=null;
			auto value=knownVersion(d,type,loc);
			if(value&&!value.freeIdentifiers.all!(id=>readable(id,have))){
				value=null;
				static if(language==silq) if(auto source=knownSourceOf(d)) if(!source.subexpressions.any!(x=>cast(CallExp)x||cast(FieldExp)x||cast(IndexExp)x||cast(SliceExp)x)&&isSubtype(source.type,type)){
					MapSX!(Id,Expression) subst;
					bool ok=true;
					foreach(id;source.freeIdentifiers){
						if(!ok||id.id in subst||readable(id,have)) continue;
						auto v=id.meaning&&id.meaning !is d&&id.type&&!changesAcrossLoop(id.scope_,id.meaning)?rec(id.meaning,id.type,id.loc):null;
						if(v) subst[id.id]=v;
						else ok=false;
					}
					if(ok) value=subst.length?source.substitute(subst):source;
				}
			}
			memo[d]=value;
			return value;
		}
		return rec(d,type,loc);
	}
	Q!(Id,Expression,Identifier)[] typeVars(Expression t){ // (with their types and uses, see `knownRead`)
		Q!(Id,Expression,Identifier)[] r;
		static if(language==silq){
			SetX!Identifier inParts;
			foreach(x;t.subexpressions) if(auto part=partOf(x)){
				foreach(y;x.subexpressions) if(auto id=cast(Identifier)y) inParts.insert(id);
				if(!available(part)&&!r.canFind!(y=>y[0]==part)) r~=q(part,x.type,classicalPart(x).base);
			}
		}
		t.freeVarsImpl((Identifier id){
			static if(language==silq) if(id in inParts) return 0;
			auto v=varName(id);
			if(isVar(id)&&!available(v)&&id.type&&!r.canFind!(x=>x[0]==v)) r~=q(v,id.type,id);
			return 0;
		});
		return r;
	}
	// (classical values that the recomputation of `n` reads from before `n` and cannot read directly, with their types)
	MapX!(Id,Q!(Expression,Identifier)) readBefore(SliceNode n){ // (also with the identifiers that read them, see `knownRead`)
		MapX!(Id,Q!(Expression,Identifier)) r;
		if(!S.kept[n.id]) return r;
		void add(SliceNode c,Id u){ if(!available(u)&&u !in r) r[u]=q(c.ctypes[u],c.creads[u]); }
		void seq(SliceNode[] ns,SetX!Id killed){
			killed=killed.dup;
			foreach(c;ns){
				foreach(u,t;readBefore(c)) if(u !in killed&&u !in r) r[u]=t;
				foreach(u;writesOf[c.id]) killed.insert(u);
			}
		}
		final switch(n.kind){
			case K.atom:
				foreach(c;n.inR?[n]:keptParts(n,S)) foreach(u;c.cuses) add(c,u);
				break;
			case K.ite:
				if(n.quantum||n.inR) foreach(u;n.cuses) add(n,u);
				seq(n.a,SetX!Id.init);
				seq(n.b,SetX!Id.init);
				break;
			case K.loop:{
				if(n.inR) foreach(u;n.cuses) add(n,u);
				SetX!Id changed;
				if(!n.inR) foreach(c;n.a~n.b) foreach(u;writesOf[c.id]) changed.insert(u); // (read in each iteration)
				seq(n.a~n.b,changed);
				break;
			}
			case K.with_:
				if(auto t=S.trans[n.id]) foreach(u;t.cuses) add(t,u);
				auto defined=n.cdefs.dup;
				foreach(u;changedParts(n)) defined.insert(u);
				seq(n.a,defined);
				break;
			case K.block:
				seq(n.a,SetX!Id.init);
				break;
		}
		return r;
	}
	foreach(ref sl;slices){
		S=sl;
		auto otherTypes=new Expression[][](nodes.length); // (of the logs other than values)
		void other(size_t node,LogKey key,Id var,Expression type,size_t idx=0){
			logOf(node,key,var,type,idx);
			otherTypes[node]~=type;
		}
		SetX!size_t undecided; // (conditions that may be evaluated again, see `plan`)
		foreach(n;nodes){
			if(sl.measDisp[n.id]) other(n.id,LogKey.measurement,n.result,n.resultType);
			if(!sl.kept[n.id]||n.inR) continue;
			final switch(n.kind){
				case K.atom:
					foreach(c;keptParts(n,sl)) foreach(ce;c.extracted) other(n.id,LogKey.call,Id.init,ce.type,n.extracted.countUntil!((x,y)=>x is y)(ce));
					break;
				case K.ite:
					if(!n.quantum&&!diverging(n)&&!direct((cast(IteExp)n.e).cond)){
						static if(language==silq) if(evaluatesAgain((cast(IteExp)n.e).cond)){ undecided.insert(n.id); break; }
						other(n.id,LogKey.cond,Id.init,Bool(true));
					}
					break;
				case K.loop:
					if(auto fe=cast(ForExp)n.e){
						auto rng=fe.aggr.isRange;
						if(!direct(rng.left)) other(n.id,LogKey.left,Id.init,rng.left.type);
						if(rng.step&&!direct(rng.step)) other(n.id,LogKey.step,Id.init,rng.step.type);
						if(!direct(rng.right)) other(n.id,LogKey.right,Id.init,rng.right.type);
					}else if(auto re=cast(RepeatExp)n.e){
						if(!direct(re.num)) other(n.id,LogKey.num,Id.init,re.num.type);
					}else other(n.id,LogKey.count,Id.init,ℕt(true));
					break;
				case K.with_,K.block:
					break;
			}
		}
		// (each version of a value is read once, before the outermost statement that reads it: types mentioning it agree)
		sl.reads=new Q!(Id,Expression)[][](nodes.length);
		sl.knownReads=new MapX!(Id,Expression)[](nodes.length);
		sl.mergedReads=new Q!(Id,Expression)[][](nodes.length);
		sl.knownMerged=new MapX!(Id,Expression)[](nodes.length);
		sl.mergedVarTypes=new Q!(Id,Expression)[][](nodes.length);
		static if(language==silq) void planMergedReads(SliceNode n,ref MapSX!(Id,Declaration) have){ // (the versions of logged values that a classical conditional changes and merges, where the merged types of the recomputed variables that its branches define mention them: they are read after it, as the merge mentions them, and the variables are coerced to these types, which then agree with those of the later reads of the same versions, e.g., `t` for `q` after `if d { q:=vector(t[0],dup(x)); } else { t[1]=5; q:=vector(t[0],dup(x)); }` and before `z:=vector(t[0],0:𝔹);` and the decay `(q,z):=(q,z):⋃[t:!ℕ^2]. (𝔹^t[0])^2` for `t[0]+=1`, where the branches read different versions of `t`)
			auto ite=cast(IteExp)n.e;
			if(!ite) return;
			SetX!Id defined;
			void collect(SliceNode m){
				if(!sl.kept[m.id]) return;
				foreach(c;m.kind==K.atom?keptParts(m,sl):[m]) foreach(d;c.defs) defined.insert(d);
				foreach(c;m.a~m.b) collect(c);
			}
			foreach(c;n.a~n.b) collect(c);
			MapX!(Id,Expression) valueTypes,varTypes;
			MapX!(Id,Declaration) versions;
			foreach(b;[ite.then,ite.othw]) if(b&&b.blscope_) foreach(m;b.blscope_.mergedVars){
				if(!m.name||!m.mergedInto) continue;
				auto v=m.name.id,type=typeForDecl(m.mergedInto);
				if(!type) continue;
				if(type.isClassical()){
					if(v in writesOf[n.id]&&!available(v)){ valueTypes[v]=type; versions[v]=m.mergedInto; }
				}else if(v in defined&&v in sl.availAfter[n.id]) varTypes[v]=type; // (not where the recomputation forgets it in a branch, as a statement that it omits consumes it there, e.g., `forget(z);` before `z:=vector(n,0:𝔹);` after `n=3;`)
			}
			SetX!Id reads;
			auto vars=varTypes.keys.array;
			vars.sort!((a,b)=>a.str<b.str);
			foreach(v;vars){
				auto type=varTypes[v];
				if(type.subexpressions.any!(x=>!!cast(UnionTy)x)) continue;
				SetX!Id mentioned;
				bool ok=true;
				foreach(id;type.freeIdentifiers){
					auto u=varName(id);
					if(u in valueTypes) mentioned.insert(u);
					else if(u !in have&&(!available(u)||id.meaning&&isUnionWitness(id.meaning)&&local(id.meaning.scope_))) ok=false; // (also not a witness that the loop declares, see `mentionsLocalWitness`)
				}
				if(!ok||!mentioned.length) continue;
				foreach(u;mentioned) reads.insert(u);
				sl.mergedVarTypes[n.id]~=q(v,type);
			}
			foreach(u;sorted(reads)){
				if(auto value=knownRead(versions[u],valueTypes[u],n.e.loc,have)) sl.knownMerged[n.id][u]=value;
				else logOf(n.id,LogKey.merged,u,valueTypes[u]);
				have[u]=versions[u];
				sl.mergedReads[n.id]~=q(u,valueTypes[u]);
			}
		}
		void plan(SliceNode[] ns,MapSX!(Id,Declaration) have){ // (`have`: the versions of the values that the recomputation has)
			have=have.dup;
			foreach(n;ns){
				Q!(Id,Expression)[] rd;
				MapX!(Id,Declaration) versions;
				void visit(Id u,Expression t,Identifier read){
					if(!t||u in have||u in versions) return;
					versions[u]=read.meaning;
					foreach(v;typeVars(t)) visit(v[0],v[1],v[2]);
					rd~=q(u,t);
					if(ownerOf(u)==u&&!changesAcrossLoop(read.scope_,read.meaning)) if(auto value=knownRead(read.meaning,read.type,read.loc,have)) sl.knownReads[n.id][u]=value;
				}
				if(sl.kept[n.id]&&!n.inR){
					auto rb=readBefore(n);
					Id[] us;
					foreach(u,_;rb) us~=u;
					us.sort!((a,b)=>a.str<b.str);
					foreach(u;us) visit(u,rb[u][0],rb[u][1]);
				}
				foreach(t;otherTypes[n.id]) foreach(v;typeVars(t)) if(!n.witnesses.canFind(v[0])) visit(v[0],v[1],v[2]); // (not those that the statement itself declares, e.g., for `m:=measure(x);` with `x:𝔹[]`)
				sl.reads[n.id]=rd;
				foreach(x;rd){
					have[x[0]]=versions[x[0]];
					if(x[0] !in sl.knownReads[n.id]) logOf(n.id,LogKey.value,x[0],x[1]);
				}
				if(n.id in undecided){ // (if the recomputation has the values that it reads anyway)
					undecided.remove(n.id);
					bool has=true;
					foreach(u;n.cuses) if(!available(u)&&u !in have) has=false;
					foreach(u;n.uses) if(u !in sl.liveBefore[n.id]) has=false;
					sl.evaluated[n.id]=has;
					if(!sl.evaluated[n.id]) logOf(n.id,LogKey.cond,Id.init,Bool(true));
				}
				if(sl.kept[n.id]&&!n.inR) final switch(n.kind){
					case K.atom: break;
					case K.ite:
						if(!n.quantum){
							plan(n.a,have);
							plan(n.b,have);
						}
						break;
					case K.loop:{
						auto h=have.dup;
						foreach(c;n.a~n.b) foreach(u;writesOf[c.id]) h.remove(u);
						plan(n.a~n.b,h);
						break;
					}
					case K.with_:{
						auto h=have.dup,t=sl.trans[n.id];
						foreach(u;n.cdefs){
							if(t&&u in t.cfresh&&u !in t.writtenBack) h[u]=t.cdecls.get(u,null); // (the recomputation copies the transformation, which defines it: the body reads that version, not one from a log, e.g., `c` in `with { c:=dup(t[0]); w:=vector(c,dup(x)); } do { q:=dup(w); }`, whose type mentions it)
							else h.remove(u);
						}
						foreach(u;changedParts(n)) h.remove(u);
						plan(n.a,h);
						break;
					}
					case K.block:
						plan(n.a,have);
						break;
				}
				foreach(u;writesOf[n.id]) have.remove(u);
				static if(language==silq){
					void declare(SliceNode n){ // (the witnesses that the recomputation declares again)
						if(!sl.kept[n.id]) return;
						if(n.kind==K.atom) foreach(c;keptParts(n,sl)) foreach(w;c.witnesses) have[w]=c.cdecls[w];
						else if(n.kind==K.loop&&cast(DoWhileExp)n.e) foreach(c;n.a) declare(c); // (also for the code after the loop)
					}
					declare(n);
				}
				static if(language==silq) if(n.kind==K.ite&&sl.kept[n.id]&&!n.quantum&&!n.inR) planMergedReads(n,have); // (also where a branch diverges: the version after the conditional is the one of the other branch, which the recomputations run, see `diverging`)
			}
		}
		plan(body_~reset_,MapSX!(Id,Declaration).init);
		foreach(n;nodes) if(n.id in undecided) logOf(n.id,LogKey.cond,Id.init,Bool(true));
	}
	// (the logs are defined before the loop: types mentioning values that the loop changes are weakened, and so are other
	// types mentioning variables where possible, as enclosing loops may change them)
	bool mentions(Expression t,bool onlyChanged){
		bool r=false;
		t.freeVarsImpl((Identifier id){
			auto v=varName(id);
			if(!onlyChanged&&isVar(id)||v in bodyDefs&&!hiddenAtLoop(id)) r=true;
			static if(is(T==ForExp)) if(v==mainVar) r=true;
			return 0;
		});
		return r;
	}
	Expression weakened(Expression t){
		if(!mentions(t,false)) return t;
		if(auto ft=isFixedIntTy(t)) return ft.isSigned?ℤt(true):ℕt(true);
		Expression elem(Expression e){
			auto w=weakened(e);
			return w?arrayTy(w):null;
		}
		if(auto vt=cast(VectorTy)t) return elem(vt.next);
		if(auto at=cast(ArrayTy)t) return elem(at.next);
		if(auto tt=cast(TupleTy)t) return mapComponents!weakened(tt);
		return null;
	}
	foreach(ref l;logs){
		if(!l.type||!l.type.isClassical()) return null;
		l.stored=weakened(l.type);
		if(!l.stored){
			if(mentions(l.type,true)) return null;
			l.stored=l.type;
		}
	}
	size_t[][] logsAt=new size_t[][](nodes.length);
	foreach(i,ref l;logs) logsAt[l.node]~=i;
	auto hasLogs=new bool[](nodes.length); // (in the subtree)
	bool computeHasLogs(SliceNode n){
		bool r=logsAt[n.id].length!=0;
		foreach(c;n.a~n.b) r|=computeHasLogs(c);
		return hasLogs[n.id]=r;
	}
	foreach(n;body_~reset_) computeHasLogs(n);
	// statements that the main loop keeps: they may fail, have effects or change values that the loop state that is not
	// lifted or the logs depend on (the lifted variables that no kept statement accesses are not copied)
	auto mayFail=new bool[](nodes.length); // (the atom, the condition, the loop header or the transformation)
	foreach(n;nodes){
		final switch(n.kind){
			case K.atom: mayFail[n.id]=!cannotFail(n.e); break;
			case K.ite: mayFail[n.id]=!cannotFail((cast(IteExp)n.e).cond); break;
			case K.loop:
				if(auto fe=cast(ForExp)n.e){
					auto rng=fe.aggr.isRange;
					mayFail[n.id]=!cannotFail(rng.left)||rng.step&&!cannotFail(rng.step)||!cannotFail(rng.right);
				}else if(auto re=cast(RepeatExp)n.e) mayFail[n.id]=!cannotFail(re.num);
				else mayFail[n.id]=true; // (it may diverge)
				break;
			case K.with_:{
				auto we=cast(WithExp)n.e;
				mayFail[n.id]=!cannotFail(we.trans)||we.itrans&&!cannotFail(we.itrans)||!inverseCannotFail(we); // (also without the inverse)
				break;
			}
			case K.block: break;
		}
	}
	auto mKept=new bool[](nodes.length);
	SetX!Id mLive;
	{
		foreach(v;carriedNames) if(v !in liftedNames) mLive.insert(v);
		foreach(ref l;logs) if(l.var!=Id.init) mLive.insert(ownerOf(l.var));
		static if(is(T==WhileExp)||isDoWhile) foreach(s;only(&cnode.uses,&cnode.cuses)) foreach(u;*s) mLive.insert(ownerOf(u));
		static if(isDoWhile) foreach(d;loop.exitScope.mergedVars) if(d.mergedInto&&d.mergedInto.name) mLive.insert(d.mergedInto.name.id); // (available after the loop)
		bool changed=true;
		void add(Id u){
			u=ownerOf(u);
			if(u in mLive) return;
			mLive.insert(u);
			changed=true;
		}
		bool mark(SliceNode n){
			bool k=false;
			foreach(c;n.a~n.b) k|=mark(c)||hasLogs[c.id];
			bool writes=false,writesLive=false;
			foreach(s;only(&n.defs,&n.consumed,&n.pconsumed,&n.cdefs,&n.xconsumed)) foreach(u;*s){
				writes=true;
				if(u in mLive) writesLive=true;
			}
			foreach(li;logsAt[n.id]) if(logs[li].key!=LogKey.value) k=true;
			final switch(n.kind){
				case K.atom: k|=n.nonQfree||n.extracted.length||!writes||writesLive||n.witnesses.any!(w=>w in mLive); break; // (also where it declares a witness that the main loop mentions, e.g., in the forget of the witness of a definition of the body of a `do`-`while` loop after the loop)
				case K.ite,K.loop: k|=n.nonQfree||writesLive; break;
				case K.with_: // (a transformation without a body is undone, but the inverse writes back what the transformation borrows, which the body may change)
					foreach(ws;only(&n.consumed,&n.pconsumed,&n.writtenBack)) foreach(u;*ws) if(u in mLive) k=true;
					break;
				case K.block: break;
			}
			k|=mayFail[n.id];
			if(k&&!mKept[n.id]){
				mKept[n.id]=true;
				changed=true;
				foreach(s;only(&n.uses,&n.defs,&n.consumed,&n.pconsumed,&n.cuses,&n.cdefs,&n.xconsumed)) foreach(u;*s) add(u);
				foreach(ce;n.extracted) visitStm(ce,(Expression y){ if(auto id=cast(Identifier)y) if(isVar(id)) add(varName(id)); });
			}
			return mKept[n.id];
		}
		while(changed){
			changed=false;
			foreach(n;body_~reset_) mark(n);
		}
	}
	static if(isDoWhile){ // (a closure that captures quantum values is lifted only if the lowering of its recomputation computes it again after its loop from the recomputed values, see `liftedExitDefinitions`, which it captures in its quantum register, as the copy of the main loop does that is forgotten with it: as a result of the function of the recomputation, which is `qfree` and called with classical arguments, it would be classical, and HQIR has the values that a classical closure captures in its classical part, e.g., for `g:=λ()qfree⇒dup(x); x[1]:=X(x[1]);`; the recomputation reads the classical values that it does not recompute from its logs)
		SetX!Id loopChanged,recomputedAgain;
		foreach(d;chain(loop.exitScope.mergedVars,loop.bdy.blscope_.mergedVars)) if(d.mergedInto.name) loopChanged.insert(d.mergedInto.name.id);
		foreach(r;liftedExitDefinitions(loop,sc,carriedNames,loopChanged,&carriedNames,true,&liftedVars)) recomputedAgain.insert(r[0]);
		foreach(v;exitLifted) if(auto t=exitTypes[v]) if(cast(FunTy)unfoldTypeVariables(t)&&!t.isClassical()&&v !in recomputedAgain) return null;
	}
	// emission
	auto loc=loop.loc;
	E setLoc(E:Expression)(E e){ e.loc=loc; return e; }
	Identifier mkId(Id n){ return setLoc(new Identifier(n)); }
	Expression annot(Expression e,Expression t){ return setLoc(new TypeAnnotationExp(e,t,TypeAnnotationType.annotation)); }
	Expression define(Expression l,Expression r){ return setLoc(new DefineExp(l,r)); }
	Expression defineUnion(Id v,Expression r){ return define(setLoc(new TupleExp([cast(Expression)mkId(v)])),setLoc(new TupleExp([r]))); } // (a definition of a tuple, which does not open a union, as for the other variables whose types mention variables that the loop changes below: the variable keeps the type of the loop state, rather than that of a vector whose length mentions a witness, whose join with the type of a member is an array)
	Expression dupOf(Expression e){ return setLoc(new CallExp(mkId(Id.s!"dup"),e,false,false)); }
	Expression forgetOf(Id n,Expression v=null){ return setLoc(new ForgetExp(mkId(n),v)); }
	Expression zero(){ return annot(setLoc(LiteralExp.makeInteger(0)),ℕt(true)); }
	Expression inc(Id n){ return setLoc(new AddAssignExp(mkId(n),setLoc(LiteralExp.makeInteger(1)))); }
	Expression appendLog(size_t li,Expression e){
		if(logs[li].stored!is logs[li].type) e=setLoc(new TypeAnnotationExp(e,logs[li].stored,TypeAnnotationType.conversion));
		return setLoc(new CatAssignExp(mkId(logs[li].name),setLoc(new VectorExp([e]))));
	}
	CompoundExp block(Expression[] s){ return setLoc(new CompoundExp(s)); }
	Expression rename(Expression c,MapSX!(Id,Id) names){ return renameVariables(c,names,(Identifier id)=>hidden(id.meaning?id.meaning:id.copiedMeaning)); } // (not the copies of hidden variables, which the code of the loop mentions by the names of the variables of the loop, see `restoreShadowedMeanings`)
	static if(language==silq) MapSX!(Id,Id) copyNames; // (the names for the copy, see `cp`)
	static if(language==silq) Expression partCopy(Expression e,ref Expression.CopyArgs args){
		if(auto part=partOf(e)) if(auto name=copyNames.getPtr(part)) return mkId(*name);
		if(auto tae=cast(TypeAnnotationExp)e) if(annotatesLength(tae)){
			auto r=new TypeAnnotationExp(tae.e.copy(args),tae.type.copy(args),tae.annotationType);
			r.loc=tae.loc;
			r.brackets=tae.brackets;
			r.fromElaboration=tae.fromElaboration;
			if(args.postCopy) args.postCopy(tae,r);
			return r;
		}
		return forgetWrapperCopy(e,args);
	}
	Expression cp(Expression o,MapSX!(Id,Id) names){
		Expression.CopyArgs args;
		static if(language==silq) copyNames=names;
		static if(language==silq) args.mapExp=&partCopy; // (e.g., `y.length` in the condition `k=y.length`, whose facts the analysis of the copy finds)
		static if(language==silq) args.postCopy=(Expression x,Expression c)=>coerceKnownLengths(x,c);
		static if(language==silq) args.reinferArguments=(Expression arguments)=>mentionsUnions(arguments); // (the analysis of the copy infers them again for the types of its own iterations: the first ones may not open the unions whose witnesses they mention, e.g., `measure[𝔹^w₍₁₀₎[0]](q)` after `q:=q` where only later iterations give `q` a union type)
		return rename(o.copy(args),names);
	}
	// copy of `o` with the extracted `calls` (and other values) replaced by the values of `temps`
	Expression cpX(Expression o,Expression[] calls,Id[] temps,MapSX!(Id,Id) names){
		Expression.CopyArgs args;
		static if(language==silq) copyNames=names;
		static if(language==silq) args.mapExp=(Expression e,ref Expression.CopyArgs args){
			foreach(j,x;calls) if(e is x&&!cast(CallExp)x) return dupOf(mkId(temps[j]));
			return partCopy(e,args);
		};
		static if(language==silq) args.reinferArguments=(Expression arguments)=>mentionsUnions(arguments); // (see `cp`)
		args.postCopy=(Expression x,Expression c){
			foreach(j,ce;calls) if(x is ce&&cast(CallExp)ce){
				auto cc=cast(CallExp)c;
				cc.e=mkId(Id.s!"dup");
				cc.arg=mkId(temps[j]);
				cc.isSquare=false;
				static if(language==silq) cc.isClassical_=false;
				return;
			}
			static if(language==silq) coerceKnownLengths(x,c);
		};
		return rename(o.copy(args),names);
	}
	Expression[] stmts;
	static if(is(T==ForExp)){
		auto lo=freshName(),hi=freshName(),st=range.step?freshName():Id.init;
		// (the bounds are not evaluated again, see `lowerLoopImpl`)
		stmts~=define(mkId(lo),annot(range.left,range.left.type));
		if(range.step) stmts~=define(mkId(st),annot(range.step,range.step.type));
		stmts~=define(mkId(hi),annot(range.right,range.right.type));
		Expression mkLoop(CompoundExp b){
			auto r=setLoc(new ForExp(mkId(mainVar),null,ForAggregate(ForRange(range.leftExclusive,mkId(lo),range.step?mkId(st):null,range.rightExclusive,mkId(hi))),b));
			r.noSplit=true;
			return r;
		}
	}else{
		auto num=freshName();
		static if(is(T==RepeatExp)) stmts~=define(mkId(num),annot(loop.num,loop.num.type)); // (not evaluated again, see `lowerLoopImpl`)
		else stmts~=define(mkId(num),zero());
		Expression mkLoop(CompoundExp b){
			auto r=setLoc(new RepeatExp(mkId(num),b));
			r.noSplit=true;
			return r;
		}
		static if(isDoWhile){
			Expression[] mkDoWhileLoop(CompoundExp b,CompoundExp rst,Id[] outputs,Id[] witnesses){ // (the reset runs `num` times; `witnesses`: those that the body declares where they are available after the loop)
				MapSX!(Id,Id) exitNames; // (the other definitions of the body that are available after the loop get fresh names)
				foreach(d;loop.exitScope.mergedVars) if(d.mergedInto&&d.mergedInto.name&&definedInLoop(d)){
					auto v=d.mergedInto.name.id;
					if(v in carriedNames||outputs.canFind(v)||v in exitNames) continue;
					static if(language==silq) if(isUnionWitness(d.mergedInto)){ // (the recomputation declares its own, e.g., for `w` in `do{ w:=x:𝔹[]; … }while …;`: the main loop declares the one after the loop)
						exitNames[v]=freshWitnessName(v);
						continue;
					}
					exitNames[v]=freshName();
				}
				static if(language==silq) foreach(w;witnesses) if(w !in carriedNames&&!outputs.canFind(w)&&w !in exitNames) exitNames[w]=freshWitnessName(w); // (also those that the original loop declares only within a nested block, e.g., `n₍₄₎` for `do{ if true { v:=x coerce 𝔹[]; } else { v:=x coerce 𝔹[]; } x:=v coerce 𝔹×𝔹; }while …;`, as the recomputations run that branch instead of the conditional, see `diverging`: each of them declares it after its loop)
				static if(language==silq) foreach(n;nodes) foreach(w;n.witnesses) if(w !in carriedNames&&!outputs.canFind(w)&&w !in exitNames) exitNames[w]=freshWitnessName(w); // (as above)
				foreach(v;sorted(bodyDefs)) if(v !in carriedNames&&!outputs.canFind(v)&&v !in exitNames&&v !in loopVarNames) exitNames[v]=freshName(); // (also those that are not available after the loop, e.g., `x` for `x:=vector(m+j,1:𝔹); t:=dup(x); w:=measure(x);`: the main loop defines it as well, and the definition in the body of the recomputation, which is nested, cannot redefine it)
				auto c=freshName();
				rst.s=inc(c)~rst.s;
				auto r=setLoc(new DoWhileExp(b,setLoc(new BinaryExp!(Tok!"<")(mkId(c),mkId(num))),rst));
				r.noSplit=true;
				return [define(mkId(c),zero()),rename(r,exitNames)];
			}
		}
	}
	// the main loop
	foreach(v;sorted(liftedNames)){ // (the main loop changes variables that their types mention, the recomputations consume them)
		auto p=liftedParams[v];
		auto type=state.origStateSnapshot.typeOf(p[0]),ptype=typeForDecl(p[1]);
		if(!type||!ptype||type==ptype) continue;
		if(!mentions(type,true)&&!(p[2]&&ptype.subexpressions.any!(x=>!!cast(UnionTy)x)&&!mentions(ptype,true)&&isSubtype(type,ptype))) continue; // (or the body gives it a union type, e.g., by redefining it with a component of a copy of an array)
		auto use=mkId(v);
		use.moved=true;
		stmts~=defineUnion(v,annot(use,p[2].copy()));
	}
	static if(language==silq) SetX!Id stateTyped; // (the names of the variables that the definitions below give the types of the loop state)
	static if(language==silq) foreach(decl;state.origStateSnapshot.declarations().sort!((a,b)=>a.getId.str<b.getId.str)){ // (the other variables whose types mention variables that the loop changes get the types of the loop state, by a definition of a tuple, which does not open a union, as for the variables that a lowered loop does not mention, see `lowerLoopImpl`: the main loop may not mention them, e.g., `z` for `z:=vector(t[0],0:𝔹)` where the loop only reads it in a nested loop that the main loop drops, so that `t[1]=5` would not decay its type)
		if(!decl.name) continue;
		auto v=decl.name.id; // (by its name, as the lifted variables, not by its internal name, which differs in a function of a lowered loop, e.g., `q'` for `q`)
		if(v in liftedNames||v in stateTyped) continue;
		auto type=typeForDecl(decl);
		if(!type) continue;
		auto htype=state.prevStateSnapshot.typeOf(decl.getId);
		if(!htype||htype==type||mentions(htype,true)||!isSubtype(type,htype)) continue;
		auto union_=htype.subexpressions.any!(x=>!!cast(UnionTy)x);
		if(v in carriedNames?!union_:!mentions(type,true)&&!union_) continue; // (also a carried variable whose type mentions variables that the loop changes, e.g., `q:𝔹^t[0]` for `t[2]+=1`, which the merges of the loop that keeps it may not join with the variables that another loop updates, e.g., `y:uint[t[1]]`, as the original loop does)
		auto use=mkId(v);
		use.moved=true;
		stmts~=define(setLoc(new TupleExp([cast(Expression)mkId(v)])),setLoc(new TupleExp([annot(use,htype.copy())])));
		stateTyped.insert(v);
	}
	MapSX!(Id,Id) copyOf;
	auto liftedOrder=sorted(liftedNames).filter!(v=>v in mLive).array;
	foreach(v;liftedOrder){
		copyOf[v]=freshName();
		auto p=liftedParams[v];
		static if(language==silq) if(p[2]&&!mentions(p[2],true)&&(p[2].subexpressions.any!(x=>!!cast(UnionTy)x)||!p[2].isClassical()&&state.origStateSnapshot.declarations().any!(d=>d.name&&d.name.id==v&&typeForDecl(d)&&typeForDecl(d).isClassical()&&!(typeForDecl(p[1])&&typeForDecl(d).getClassical()==typeForDecl(p[1]).getClassical())))){ stmts~=defineUnion(copyOf[v],annot(dupOf(mkId(v)),p[2].copy())); continue; } // (not where it is only quantum, as the loop makes the copy quantum where it needs it, and not all of it before the loop; the copy has the type of the loop state as well, also where `dup` makes it classical, e.g., `dup(y)` for `y:𝔹^0` with `y:=grow(y,2);` in the loop)
		stmts~=define(mkId(copyOf[v]),dupOf(mkId(v)));
	}
	static if(isDoWhile) foreach(v;sorted(exitLifted)){
		copyOf[v]=freshName(); // (defined by the main loop)
		if(v in carriedNames) stmts~=define(mkId(copyOf[v]),mkId(v)); // (the main loop runs on the carried variable itself)
	}
	static if(isDoWhile) foreach(v;sorted(redefinedExits)) copyOf[v]=freshName(); // (defined by the main loop, see `redefinedExits`)
	foreach(ref l;logs) stmts~=define(mkId(l.name),annot(setLoc(new VectorExp([])),arrayTy(l.stored)));
	auto mRebuild=new bool[](nodes.length);
	bool computeRebuild(SliceNode n){
		bool r=logsAt[n.id].length!=0;
		foreach(c;n.a~n.b){
			r|=computeRebuild(c);
			r|=!mKept[c.id];
		}
		return mRebuild[n.id]=r;
	}
	foreach(n;body_~reset_) computeRebuild(n);
	size_t logAt(SliceNode n,LogKey key,Id var=Id.init){
		foreach(li;logsAt[n.id]) if(logs[li].key==key&&logs[li].var==var) return li;
		return size_t.max;
	}
	static if(language==silq) Expression[] mainResetStateTypes(SliceNode n,DoWhileExp dw){ // (the copies that a nested `do`-`while` loop of the main loop defines end its iterations with the types of its state where these are unions, as the lifted variables do in the recomputations, see `resetStateTypes`: the main loop runs a copy of the analyzed body, whose type arguments the analysis inferred for the types of the state, e.g., `dup[⋃[t:!ℕ^2]. 𝔹^t[0]](z)`, while the next iteration would weaken the type of a copy that the reset defines, see `weakenedExitType`)
		Expression[] r;
		if(!dw.bdy.blscope_) return r;
		SetX!Id defined;
		void collect(SliceNode m){
			if(!mKept[m.id]) return;
			foreach(d;m.defs) defined.insert(d);
			foreach(c;m.a~m.b) collect(c);
		}
		foreach(c;n.a~n.b) collect(c);
		foreach(v;liftedOrder){
			if(v !in defined) continue;
			Expression type=null;
			foreach(d;dw.bdy.blscope_.splitVars) if(d.name&&d.name.id==v&&d.splitFrom) type=typeForDecl(d.splitFrom);
			if(!type||!type.subexpressions.any!(x=>!!cast(UnionTy)x)||mentions(type,true)) continue;
			auto use=mkId(copyOf[v]);
			use.moved=true;
			r~=defineUnion(copyOf[v],annot(use,type.copy()));
		}
		return r;
	}
	static if(language==silq) void keepDivergence(IteExp ite,CompoundExp then,CompoundExp othw){ // (a branch of a quantum conditional that diverges, whose diverging statements another slice runs, still diverges where the slice keeps the conditional: the code after the conditional continues the other branch, see `consumedIn`)
		void keep(CompoundExp orig,CompoundExp emitted){
			if(orig&&emitted&&definitelyReturns(orig)&&!definitelyReturns(emitted)) emitted.s~=setLoc(new AssertExp(setLoc(LiteralExp.makeBoolean(false)))); // (unreachable)
		}
		keep(ite.then,then);
		keep(ite.othw,othw);
	}
	Expression[] releases(SliceNode n){ // (for a statement that the main loop omits: it forgets the variables that the statement consumes, which it defines again)
		SetX!Id released;
		void collect(SliceNode m){
			foreach(u;m.released) if(u in mLive) released.insert(u);
			foreach(c;m.a~m.b) collect(c);
		}
		collect(n);
		return sorted(released).map!(v=>forgetOf(v)).array;
	}
	Expression[] emitM(SliceNode[] ns){
		Expression[] r;
		foreach(n;ns){
			foreach(li;logsAt[n.id]) if(logs[li].key==LogKey.value){
				Expression value=mkId(logs[li].var);
				static if(language==silq) if(logs[li].var in parts) value=parts[logs[li].var].read(loc);
				r~=appendLog(li,dupOf(value));
			}
			scope(success) foreach(li;logsAt[n.id]) if(logs[li].key==LogKey.merged) r~=appendLog(li,dupOf(mkId(logs[li].var))); // (after the conditional, see `planMergedReads`)
			if(!mKept[n.id]){
				r~=releases(n);
				continue;
			}
			if(n.kind==K.atom){
				Expression[] calls;
				Id[] temps;
				foreach(li;logsAt[n.id]) if(logs[li].key==LogKey.call){
					auto ce=n.extracted[logs[li].idx],t=freshName();
					r~=define(mkId(t),cp(ce,copyOf));
					r~=appendLog(li,dupOf(mkId(t)));
					calls~=ce;
					temps~=t;
				}
				r~=cpX(n.e,calls,temps,copyOf);
				auto ml=logAt(n,LogKey.measurement,n.result);
				if(ml!=size_t.max) r~=appendLog(ml,dupOf(mkId(n.result)));
				continue;
			}
			if(!mRebuild[n.id]){
				r~=cp(n.e,copyOf);
				continue;
			}
			final switch(n.kind){
				case K.atom: assert(0);
				case K.ite:{
					auto ite=cast(IteExp)n.e;
					auto then=block(emitM(n.a));
					CompoundExp othw=ite.othw?block(emitM(n.b)):null;
					static if(language==silq) if(n.quantum) keepDivergence(ite,then,othw);
					auto cl=logAt(n,LogKey.cond);
					if(cl!=size_t.max){
						if(!othw) othw=block([]);
						then.s=appendLog(cl,setLoc(LiteralExp.makeBoolean(true)))~then.s;
						othw.s=appendLog(cl,setLoc(LiteralExp.makeBoolean(false)))~othw.s;
					}
					auto nite=setLoc(new IteExp(cp(ite.cond,copyOf),then,othw));
					static if(language==silq){ // (which the copied code mentions, see `ast.scope_.Scope.mergeWitnesses`)
						nite.mergeWitnessNames=ite.mergeWitnessNames;
						nite.mergeWitnessVars=ite.mergeWitnessVars.map!(v=>copyOf.get(v,v)).array;
						nite.erpId=ite.erpId; // (for its join point in the function of the loop, see `returnShape` in `lowerLoopImpl`)
					}
					r~=nite;
					break;
				}
				case K.loop:{
					auto bdy=block(emitM(n.a));
					Expression logged(LogKey key,Expression e,Expression type){
						auto li=logAt(n,key);
						if(li==size_t.max) return e;
						auto t=freshName();
						r~=define(mkId(t),annot(e,type));
						r~=appendLog(li,dupOf(mkId(t)));
						return mkId(t);
					}
					bool empty=!bdy.s.length&&!n.nonQfree&&!mayFail[n.id]; // (only the header is logged)
					static if(language==silq) if(auto dw=cast(DoWhileExp)n.e){
						auto rst=block(emitM(n.b)~mainResetStateTypes(n,dw));
						auto cl=logAt(n,LogKey.count);
						Id cnt;
						if(cl!=size_t.max){ // (the number of resets)
							cnt=freshName();
							r~=define(mkId(cnt),zero());
							rst.s=inc(cnt)~rst.s;
						}
						auto nl=setLoc(new DoWhileExp(bdy,cp(dw.cond,copyOf),rst));
						nl.noSplit=dw.noSplit;
						r~=nl;
						if(cl!=size_t.max) r~=appendLog(cl,dupOf(mkId(cnt)));
						break;
					}
					if(auto fe=cast(ForExp)n.e){
						auto rng=fe.aggr.isRange;
						auto left=logged(LogKey.left,cp(rng.left,copyOf),rng.left.type);
						auto step=rng.step?logged(LogKey.step,cp(rng.step,copyOf),rng.step.type):null;
						auto right=logged(LogKey.right,cp(rng.right,copyOf),rng.right.type);
						if(empty) break;
						auto nl=setLoc(new ForExp(mkId(fe.loopVar.name.id),null,ForAggregate(ForRange(rng.leftExclusive,left,step,rng.rightExclusive,right)),bdy));
						nl.noSplit=fe.noSplit;
						r~=nl;
					}else if(auto re=cast(RepeatExp)n.e){
						auto num=logged(LogKey.num,cp(re.num,copyOf),re.num.type);
						if(empty) break;
						auto nl=setLoc(new RepeatExp(num,bdy));
						nl.noSplit=re.noSplit;
						r~=nl;
					}else{
						auto we=cast(WhileExp)n.e;
						auto cl=logAt(n,LogKey.count);
						Id cnt;
						if(cl!=size_t.max){
							cnt=freshName();
							r~=define(mkId(cnt),zero());
							bdy.s~=inc(cnt);
						}
						auto nl=setLoc(new WhileExp(cp(we.cond,copyOf),bdy));
						nl.noSplit=we.noSplit;
						r~=nl;
						if(cl!=size_t.max) r~=appendLog(cl,dupOf(mkId(cnt)));
					}
					break;
				}
				case K.with_:{
					auto we=cast(WithExp)n.e;
					r~=setLoc(new WithExp(cast(CompoundExp)cp(we.trans,copyOf),block(emitM(n.a))));
					break;
				}
				case K.block:
					r~=block(emitM(n.a));
					break;
			}
		}
		return r;
	}
	static if(isDoWhile) Expression[] mainStateTypes(){ // (the copies that the reset of the main loop defines end its iterations with the types of the loop state where these are unions, as the lifted variables do in the recomputations, see `stateTypes`: the main loop runs a copy of the analyzed body, whose type arguments the analysis inferred for the types of the state, e.g., `dup[⋃[t:!ℕ^2]. 𝔹^t[0]](z)`, while the next iteration would weaken the type of a copy that the reset defines, see `weakenedExitType`)
		Expression[] r;
		SetX!Id defined;
		void collect(SliceNode m){
			if(!mKept[m.id]) return;
			foreach(d;m.defs) defined.insert(d);
			foreach(c;m.a~m.b) collect(c);
		}
		foreach(c;reset_) collect(c);
		static if(language==silq) foreach(v;liftedOrder){
			if(v !in defined) continue;
			auto p=liftedParams[v];
			if(!p[2]||!p[2].subexpressions.any!(x=>!!cast(UnionTy)x)||mentions(p[2],true)) continue;
			auto use=mkId(copyOf[v]);
			use.moved=true;
			r~=defineUnion(copyOf[v],annot(use,p[2].copy()));
		}
		return r;
	}
	{
		auto mbdy=block(emitM(body_));
		mbdy.loc=loop.bdy.loc;
		static if(is(T==WhileExp)){
			mbdy.s~=inc(num);
			auto ml=setLoc(new WhileExp(cp(loop.cond,copyOf),mbdy));
			ml.noSplit=true;
			stmts~=ml;
		}else static if(isDoWhile){
			auto mrst=block(inc(num)~emitM(reset_)~mainStateTypes());
			mrst.loc=loop.reset.loc;
			auto ml=setLoc(new DoWhileExp(mbdy,cp(loop.cond,copyOf),mrst));
			ml.noSplit=true;
			stmts~=ml;
			foreach(v;sorted(redefinedExits)) stmts~=forgetOf(copyOf[v]); // (it reads the copies, see `redefinedExits`)
		}else if(mbdy.s.length) stmts~=mkLoop(mbdy);
	}
	SetX!Id declaredWitnesses; // (by the statements that the recomputation has copied so far, as the statements of the loop do, where they are visible, see `SliceNode.witnesses`)
	bool mentionsLocalWitness(Expression t,MapSX!(Id,Id) names){ // (`names`: the logged values that the recomputation has read; the witnesses that the loop declares are not available to the recomputations, see `ast.semantic_.openUnions`: the logged value keeps its weakened type; unless the recomputation declares them again, e.g., `j₍₈₎` in `w:!𝔹^(m+j₍₈₎+k+1)` after an inner `do`-`while` loop that it recomputes, whose decay declares `j₍₈₎`)
		static if(language==silq){
			bool local(Scope s){
				if(!s) return false;
				static if(isDoWhile) if(loop.reset&&loop.reset.blscope_&&s.isNestedIn(loop.reset.blscope_)) return true;
				return loop.bdy.blscope_&&s.isNestedIn(loop.bdy.blscope_);
			}
			return t.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning)&&local(id.meaning.scope_)&&id.id !in declaredWitnesses&&id.id !in names);
		}else return false;
	}
	// the recomputations
	MapSX!(Id,Id)[] renames;
	foreach(ref sl;slices){
		MapSX!(Id,Id) names;
		foreach(w;sorted(sl.carried)) if(!classVars[sl.cls].canFind(w)){
			names[w]=freshName();
			stmts~=define(mkId(names[w]),dupOf(mkId(w)));
		}
		foreach(v;sorted(sl.locals)) names[v]=freshName();
		renames~=names;
	}
	foreach(si,ref sl;slices){
		S=sl;
		declaredWitnesses=SetX!Id.init;
		MapX!(size_t,Id) counter;
		Id[] counters;
		Expression[] readLog(size_t li,out Id t,MapSX!(Id,Id) names){
			auto c=counter.get(li,Id.init);
			if(c==Id.init){
				counter[li]=c=freshName();
				counters~=c;
			}
			t=freshName();
			Expression v=dupOf(setLoc(new IndexExp(mkId(logs[li].name),mkId(c))));
			if(logs[li].stored!is logs[li].type&&!mentionsLocalWitness(logs[li].type,names)) v=setLoc(new TypeAnnotationExp(v,cp(logs[li].type,names),TypeAnnotationType.coercion));
			return [define(mkId(t),v),inc(c)];
		}
		static if(language==silq) Expression coercedTo(Expression e,Expression type,Expression annotation){ // (`annotation`: the copy of `type`, see `coercionVia`)
			if(auto via=coercionVia(type)) e=setLoc(new TypeAnnotationExp(e,via.copy(),TypeAnnotationType.conversion));
			return setLoc(new TypeAnnotationExp(e,annotation,TypeAnnotationType.coercion));
		}
		static if(language==silq) Expression[] coerceRecomputed(SliceNode n,Expression[] parts,MapSX!(Id,Id) names,SetX!Id loopDefined){ // (the recomputed quantum values that the statement reads, whose types mention values that it reads from the logs, where their recomputations read other copies of those values, e.g., `q` in `(v,q):=(v,q):⋃[n:!ℕ]. !𝔹^n × 𝔹^n` after a `do`-`while` loop whose body defines `q:=vector(n,dup(x))` after `n:=3`, while the statement reads `v` with a type that mentions the copy of `n` that it reads: they are coerced to their types with the values that the statement reads, so that the types agree)
			Expression[] r;
			auto decay=cast(DefineExp)n.e,decayTpl=decay?cast(TupleExp)decay.e1:null;
			bool joint=decay&&decay.decay&&decayTpl&&decayTpl.e.length>1&&loopDefined.length; // (a decay of several variables, which gives them one witness, after a loop in the block that defined one of them last: its recomputation read the values that their types mention from the logs within the loop, e.g., `z` in `(z,q):=(z,q):⋃[t:!ℕ^2]. (𝔹^t[0])^2` for `t[0]+=1` after a nested loop that defines `z:=vector(t[0],0:𝔹)` and after `q:=vector(t[0],dup(x))`: it is coerced to its type with the copies here, so that the types agree)
			bool coercibleCopy(Expression type){ // (a value of the type with other values of the variables that it mentions, e.g., not a closure)
				MapSX!(Id,Expression) subst;
				foreach(id;type.freeIdentifiers){
					if(id.id in subst) continue;
					auto fresh=mk!Identifier(id.loc,freshName());
					fresh.type=id.type;
					fresh.setSemCompleted();
					subst[id.id]=fresh;
				}
				return !subst.length||typeExplicitConversion(type.substitute(subst),type,TypeAnnotationType.coercion)||!!coercionVia(type);
			}
			if(!S.reads[n.id].length&&!joint) return r;
			SetX!Id again,done;
			foreach(x;S.reads[n.id]) foreach(u;only(x[0],ownerOf(x[0]))) again.insert(u);
			SetX!Expression targets; // (the variables that the statement defines)
			foreach(e;parts) walkShallow(e,(Expression x){
				Expression l=null;
				if(auto de=cast(DefineExp)x) l=de.e1;
				else if(auto ae=cast(AAssignExp)x) l=ae.e1;
				if(l) walkShallow(l,(Expression y){ targets.insert(y); });
			});
			foreach(e;parts) walkShallow(e,(Expression x){
				auto id=cast(Identifier)x;
				if(!id||id in targets||!isVar(id)||!id.type||id.type.isClassical()||!recomputed(id)) return;
				auto v=varName(id);
				if(v in done||v in again) return;
				bool read=false,packed=false;
				id.type.freeVarsImpl((Identifier y){ auto u=varName(y); if(u in again) read=true; else if(joint&&v in loopDefined&&u in names) packed=true; return 0; });
				if(!read&&!(packed&&coercibleCopy(id.type))) return;
				done.insert(v);
				auto use=mkId(names.get(v,v));
				use.moved=true;
				r~=define(mkId(names.get(v,v)),coercedTo(use,id.type,cp(id.type,names)));
			});
			return r;
		}
		void dropName(ref MapSX!(Id,Id) names,Id u){ // (of a value from a log; the quantum versions of a variable keep the name that the recomputation has for them, e.g., of `y` in `(y,z):=(z,y); (y,z):=(z,y);` for `y:𝔹^0`, whose version after the second assignment is classical)
			if(auto t=renames[si].getPtr(u)) names[u]=*t;
			else names.remove(u);
		}
		MapSX!(Id,Id) without(MapSX!(Id,Id) names,SetX!Id vars){
			names=names.dup;
			foreach(u;vars) dropName(names,u);
			return names;
		}
		static if(language==silq) static CompoundExp loopBody(Expression e){
			if(auto dw=cast(DoWhileExp)e) return dw.bdy;
			if(auto fe=cast(ForExp)e) return fe.bdy;
			if(auto re=cast(RepeatExp)e) return re.bdy;
			if(auto we=cast(WhileExp)e) return we.bdy;
			return null;
		}
		static if(language==silq) static int lastAt(Expression[] ss,Id v,bool quantum=false){ // (1: forgotten by the last statement of `ss` that forgets or defines `v`, also within nested statements, or if it is `quantum`, consumed by a definition, e.g., `y:=v;`, 2: defined, 0: neither)
			static bool consumes(Expression e,Id v){
				e=unwrap(e);
				if(auto id=cast(Identifier)e) return id.id==v;
				if(auto tpl=cast(TupleExp)e) return tpl.e.any!(x=>consumes(x,v));
				if(auto vec=cast(VectorExp)e) return vec.e.any!(x=>consumes(x,v));
				if(auto tae=cast(TypeAnnotationExp)e) return consumes(tae.e,v);
				return false;
			}
			bool target(Expression e){
				if(auto tpl=cast(TupleExp)e) return tpl.e.any!target;
				auto id=cast(Identifier)e;
				return id&&id.id==v;
			}
			foreach_reverse(i,s;ss){
				if(auto ce=cast(CompoundExp)s){ if(auto k=lastAt(ce.s,v,quantum)) return k; }
				else if(auto fe=cast(ForgetExp)s){ if(target(fe.var)) return 1; }
				else if(auto de=cast(DefineExp)s){
					if(target(de.e1)) return 2;
					if(quantum&&consumes(de.e2,v)) return 1; // (e.g., `x` in `y:=x;` for `(y,x):=(x,y);`, where the next loop does not read `x` before it defines it again)
				}
				else if(auto ite=cast(IteExp)s){
					auto a=lastAt(ite.then.s,v,quantum),b=ite.othw?lastAt(ite.othw.s,v,quantum):0;
					if(a==1||b==1) return 1; // (the merge forgets it)
					if(a==2&&b==2) return 2;
					if(a||b) return lastAt(ss[0..i],v,quantum)==1?1:2; // (defined in one branch only: kept by the merge where it is defined before)
				}else if(auto dw=cast(DoWhileExp)s){
					if(auto k=lastAt(dw.bdy.s,v,quantum)) return k; // (the loop ends after the body)
					if(dw.reset) if(auto k=lastAt(dw.reset.s,v,quantum)) return k;
				}else if(auto l=loopBody(s)){ if(auto k=lastAt(l.s,v,quantum)) return k; }
				else if(auto we=cast(WithExp)s){
					if(we.bdy) if(auto k=lastAt(we.bdy.s,v,quantum)) return k;
					if(auto k=lastAt(we.trans.s,v,quantum)) return k;
				}
			}
			return 0;
		}
		static if(language==silq) Expression[] resetStateTypes(SliceNode n,DoWhileExp dw,Expression[] reset){ // (the lifted variables that a nested `do`-`while` loop recomputes end its iterations with the types of its state where these are unions, as in the main loop, see `stateTypes`: the recomputation reads the values that the loop changes from the logs, e.g., `t` for `q:=vector(t[0],dup(x))` in the reset after `t=[3,1]` in the body, and the next iteration would weaken the type of `q`, which mentions the logged value, see `weakenedExitType`; not those that the recomputed `reset` forgets at its end, e.g., for the body `forget(q); q:=vector(t[0],dup(x));`)
			Expression[] r;
			if(!dw.bdy.blscope_) return r;
			SetX!Id defined;
			void collect(SliceNode m){
				if(!S.kept[m.id]) return;
				foreach(d;m.defs) defined.insert(d);
				foreach(c;m.a~m.b) collect(c);
			}
			foreach(c;n.a~n.b) collect(c);
			foreach(v;classVars[S.cls]){
				if(v !in defined||lastAt(reset,v)==1) continue;
				Expression type=null;
				foreach(d;dw.bdy.blscope_.splitVars) if(d.name&&d.name.id==v&&d.splitFrom) type=typeForDecl(d.splitFrom);
				if(!type||!type.subexpressions.any!(x=>!!cast(UnionTy)x)||mentions(type,true)) continue;
				auto use=mkId(v);
				use.moved=true;
				r~=defineUnion(v,annot(use,type.copy()));
			}
			return r;
		}
		static if(language==silq) Expression[] entryStateTypes(SliceNode n,CompoundExp bdy,Expression[] before){ // (the lifted variables that a nested loop recomputes start it with the types of its state where these are unions, as the iterations end with them, see `stateTypes`: the recomputation does not run the code of the main loop that gives them such a type before the nested loop, e.g., a loop that changes `t` after `q:=vector(t[0],dup(x));`; also those that it weakens, also where the recomputation omits it)
			Expression[] r;
			if(!bdy||!bdy.blscope_) return r;
			SetX!Id defined;
			void collect(SliceNode m){
				if(!S.kept[m.id]) return;
				foreach(d;m.defs) defined.insert(d);
				foreach(c;m.a~m.b) collect(c);
			}
			foreach(c;n.a~n.b) collect(c);
			foreach(v;classVars[S.cls]){
				if(lastAt(before,v,!(liftedParams[v][2]&&liftedParams[v][2].isClassical()))==1) continue; // (forgotten before the loop, e.g., by the `forget(q)` that the recomputation of a nested `do`-`while` loop moves before the loop for its first iteration)
				Expression type=null;
				if(v in defined){ foreach(d;bdy.blscope_.splitVars) if(d.name&&d.name.id==v&&d.splitFrom) type=typeForDecl(d.splitFrom); }
				else foreach(c;bdy.blscope_.entryConversions) if(c[0].getId==v) type=c[2]; // (one that the nested loop does not recompute but weakens at its start, see `BlockScope.entryConversions`: otherwise its join with a later definition, e.g., in a branch, would be an array)
				if(!type||!type.subexpressions.any!(x=>!!cast(UnionTy)x)||mentions(type,true)) continue;
				auto use=mkId(v);
				use.moved=true;
				r~=defineUnion(v,annot(use,type.copy()));
			}
			return r;
		}
		static if(language==silq) static Expression[] outerLoops(Expression e){ // (the loops of a statement, but not those within them or within functions)
			if(loopBody(e)) return [e];
			if(auto ce=cast(CompoundExp)e) return ce.s.map!outerLoops.joiner.array;
			if(auto we=cast(WithExp)e) return outerLoops(we.trans)~outerLoops(we.bdy)~(we.itrans?outerLoops(we.itrans):[]);
			if(auto ite=cast(IteExp)e) return outerLoops(ite.then)~(ite.othw?outerLoops(ite.othw):[]);
			return [];
		}
		static if(language==silq) Expression[] omittedLoopStateTypes(SliceNode n,Expression[] before){ // (of the loops that an omitted node contains, e.g., in the branches of a conditional whose condition is measured, or in the transformation of a `with` statement, `with { for j in 0..1 { t[0]+=1; } } do { … }`, which is part of the node)
			if(n.kind==K.loop) return entryStateTypes(n,loopBody(n.e),before);
			Expression[] r;
			auto we=n.kind==K.with_?cast(WithExp)n.e:null;
			void inner(Expression e){ if(e) foreach(l;outerLoops(e)) r~=entryStateTypes(n,loopBody(l),before~r); }
			if(we) inner(we.trans);
			foreach(c;n.a~n.b) r~=omittedLoopStateTypes(c,before~r);
			if(we) inner(we.itrans);
			return r;
		}
		static if(language==silq) Expression[] mergedTypes(SliceNode n,IteExp ite,MapSX!(Id,Id) names,SetX!Id before,bool logged){ // (the recomputed variables that the branches of a recomputed conditional define get the types that the merge of the analysis gives them where these differ from those of the branches: the branches read values from the logs that the analysis knew, e.g., `y` in `if d { n1:=y.length; y:=y coerce 𝔹^n1; }` with `y:𝔹^s` before the conditional, which the merge gives the type `𝔹^s`, as `n1` is `s`, while the merge of the recomputation, where `n1` is a logged value, gives it a type with a new witness; `logged`: it reads the condition from a log, so that its merge does not know the facts of the branches, e.g., for `if y.length=2&&i%2=0 { y:=flip2(y); }` with `def flip2(x:𝔹^2):𝔹^2`; `before`: the witnesses of the body that the recomputation declares before the conditional, see `declaredWitnesses`)
			Expression[] r;
			SetX!Id defined;
			bool reads=logged;
			void collect(SliceNode m){
				if(!S.kept[m.id]) return;
				if(S.reads[m.id].length) reads=true;
				foreach(d;m.defs) defined.insert(d);
				foreach(c;m.a~m.b) collect(c);
			}
			foreach(c;n.a~n.b) collect(c);
			if(!reads) return r;
			bool fromBefore(Expression type){ // (not a witness of the body, e.g., of a merge, unless the recomputation declares it before the conditional, e.g., `n₍₂₎` in `𝔹^(n₍₂₎+1)` after `y:=same(y);` with `y:𝔹[]`, which opens the array)
				return type.freeIdentifiers.all!(id=>id.meaning&&(!(id.meaning.scope_&&loop.bdy.blscope_&&id.meaning.scope_.isNestedIn(loop.bdy.blscope_))||isUnionWitness(id.meaning)&&id.id in before));
			}
			bool changed(Identifier id){ return mentions(id,true)&&!(id.meaning&&isUnionWitness(id.meaning)&&id.id in before); }
			foreach(v;sorted(defined)){ // (also the copies of the variables of other classes that the recomputation needs, e.g., of `y` for `z:=dup(y);`)
				if(v !in S.availAfter[n.id]) continue; // (not where the recomputation forgets it in a branch, see `planMergedReads`)
				Expression type=null;
				bool differs=false;
				foreach(b;[ite.then,ite.othw]) if(b&&b.blscope_) foreach(m;b.blscope_.mergedVars){
					if(!m.name||m.name.id!=v||!m.mergedInto) continue;
					auto mtype=typeForDecl(m.mergedInto),btype=typeForDecl(m);
					if(!mtype||!btype) continue;
					type=mtype;
					if(btype!=mtype) differs=true;
				}
				if(!type||!differs||type.isClassical()||type.freeIdentifiers.any!changed||!fromBefore(type)||type.subexpressions.any!(x=>!!cast(UnionTy)x)) continue;
				auto use=mkId(names.get(v,v));
				use.moved=true;
				r~=define(mkId(names.get(v,v)),coercedTo(use,type,cp(type,names)));
			}
			return r;
		}
		static if(language==silq) Expression[] readMerged(SliceNode n,ref MapSX!(Id,Id) names){ // (the versions of the values that a conditional changes, after it, and the recomputed variables that it merges, with their merged types, see `planMergedReads`)
			Expression[] r;
			foreach(x;S.mergedReads[n.id]){
				Id t;
				if(auto v=S.knownMerged[n.id].get(x[0],null)){
					t=freshName();
					r~=define(mkId(t),annot(cp(v,names),cp(x[1],names)));
				}else r~=readLog(logAt(n,LogKey.merged,x[0]),t,names);
				names[x[0]]=t;
			}
			foreach(x;S.mergedVarTypes[n.id]){
				auto use=mkId(names.get(x[0],x[0]));
				use.moved=true;
				auto tnames=names.dup; // (also by the names of the identifiers of the type, e.g., `t'` for `t` in the function of a lowered loop, which renames it, see `varName`)
				foreach(id;x[1].freeIdentifiers) if(auto t=names.getPtr(varName(id))) tnames[id.id]=*t;
				r~=define(mkId(names.get(x[0],x[0])),coercedTo(use,x[1],cp(x[1],tnames)));
			}
			return r;
		}
		Expression[] emitS(SliceNode[] ns,MapSX!(Id,Id) names,MapSX!(Id,Id)* namesAfter=null,SetX!Id loopDefined=SetX!Id.init){ // (`namesAfter`: the names at the end, e.g., for the reset of a `do`-`while` loop; `loopDefined`: the variables that a loop before the block defined last, see `coerceRecomputed`)
			Expression[] r;
			names=names.dup;
			loopDefined=loopDefined.dup; // (and the loops of the block)
			foreach(n;ns){
				static if(language==silq) scope(success){
					void defined(SliceNode m,bool inLoop){
						foreach(v;m.defs){ if(inLoop) loopDefined.insert(v); else loopDefined.remove(v); }
						foreach(c;m.a~m.b) defined(c,inLoop);
					}
					if(S.kept[n.id]) defined(n,n.kind==K.loop); // (not where the recomputation omits the statement)
				}
				foreach(x;S.reads[n.id]){
					Id t;
					if(auto v=S.knownReads[n.id].get(x[0],null)){
						t=freshName();
						r~=define(mkId(t),annot(cp(v,names),cp(x[1],names)));
					}else r~=readLog(logAt(n,LogKey.value,x[0]),t,names);
					names[x[0]]=t;
				}
				static if(language==silq) scope(success) r~=readMerged(n,names); // (after the names of the values that it changes are dropped)
				scope(success) foreach(u;writesOf[n.id]) dropName(names,u);
				foreach(u;sorted(S.disp[n.id])){
					if(S.measDisp[n.id]&&u==n.measured){
						Id t;
						r~=readLog(logAt(n,LogKey.measurement,n.result),t,names);
						r~=forgetOf(names.get(u,u),mkId(t));
					}else r~=forgetOf(names.get(u,u));
				}
				scope(success) foreach(u;sorted(S.dispAfter[n.id])) r~=forgetOf(names.get(u,u));
				static if(language==silq) if(!S.kept[n.id]) r~=omittedLoopStateTypes(n,r); // (a nested loop that the recomputation omits weakens the types of the lifted variables as well, see `entryStateTypes`, also within an omitted conditional)
				if(!S.kept[n.id]) continue;
				final switch(n.kind){
					case K.atom:{
						auto nnames=names;
						if(!n.inR) foreach(d;n.cdefs) if(definesCarried(n,d)) nnames[d]=freshName();
						Expression[] calls;
						Id[] temps;
						auto parts=keptParts(n,S);
						if(!n.inR){
							foreach(c;parts) foreach(ce;c.extracted){
								Id t;
								r~=readLog(logOf(n.id,LogKey.call,Id.init,ce.type,n.extracted.countUntil!((x,y)=>x is y)(ce)),t,names);
								calls~=ce;
								temps~=t;
							}
						}
						if(parts.length==n.comps.length||!n.comps.length){
							static if(language==silq) r~=coerceRecomputed(n,[n.e],nnames,loopDefined);
							auto copy=cpX(n.e,calls,temps,nnames);
							static if(language==silq) if(S.redefined[n.id].length){ // (these are defined, the others are assigned)
								auto from=cast(AssignExp)n.e,ae=cast(AssignExp)copy;
								if(auto tpl=cast(TupleExp)ae.e1){
									auto values=tpl.e.map!(x=>freshName()).array;
									r~=define(setLoc(new TupleExp(values.map!(t=>cast(Expression)mkId(t)).array)),ae.e2);
									foreach(j,x;(cast(TupleExp)from.e1).e){
										if(varName(cast(Identifier)x) in S.redefined[n.id]) r~=define(tpl.e[j],mkId(values[j]));
										else r~=setLoc(new AssignExp(tpl.e[j],mkId(values[j])));
									}
									foreach(w;n.witnesses) declaredWitnesses.insert(w);
									break;
								}
								copy=define(ae.e1,ae.e2);
								copy.loc=n.e.loc;
							}
							static if(language==silq) if(auto de=cast(DefineExp)copy) if(de.decay) if(auto t=nnames.getPtr(de.decayOf)) de.decayOf=*t; // (a decay for an update of a variable whose value the recomputation reads from the log: for the copy of that value, which the decay eliminates from the types, see `ExitDefinitions`)
							r~=copy;
							foreach(w;n.witnesses) declaredWitnesses.insert(w);
							break;
						}
						Expression[] ls,rs,used;
						foreach(j,c;n.comps) if(S.compKept[n.id][j]){
							ls~=n.lhs[j].copy();
							rs~=cpX(n.rhs[j],calls,temps,MapSX!(Id,Id).init);
							used~=n.rhs[j];
						}
						static if(language==silq) r~=coerceRecomputed(n,used,nnames,loopDefined);
						auto def=ls.length==1?define(ls[0],rs[0]):define(setLoc(new TupleExp(ls)),setLoc(new TupleExp(rs)));
						def.loc=n.e.loc;
						r~=rename(def,nnames);
						break;
					}
					case K.ite:{
						auto ite=cast(IteExp)n.e;
						if(auto dv=diverging(n)){
							static if(language==silq) if(auto bs=cast(BlockScope)(dv==1?ite.othw:ite.then).blscope_) foreach(mw;bs.mergeWitnesses) if(auto id=cast(Identifier)mw[1]) if(id.meaning&&id.meaning.name&&isUnionWitness(id.meaning)) names[id.meaning.name.id]=mw[0].getId; // (the witnesses of the branch get the names of those that the merge declares for them, which the code after the conditional mentions, e.g., `n₍₆₎` for `n₍₄₎` in `do{ if true { v:=bits(m+j) as 𝔹[]; } else { … } y:=dup(v); … }`, where `y:=dup[𝔹^n₍₆₎](v)`)
							r~=emitS(dv==1?n.b:n.a,names,null,loopDefined);
							break;
						}
						auto outer=declaredWitnesses.dup;
						scope(exit) declaredWitnesses=outer; // (the branches declare their own)
						Expression cond;
						auto inner=names;
						auto logged=!n.quantum&&!n.inR&&!S.evaluated[n.id]&&logAt(n,LogKey.cond)!=size_t.max;
						if(logged){
							Id t;
							r~=readLog(logAt(n,LogKey.cond),t,names);
							cond=mkId(t);
						}else cond=cp(ite.cond,inner);
						auto then=block(emitS(n.a,inner,null,loopDefined));
						CompoundExp othw=ite.othw?block(emitS(n.b,inner,null,loopDefined)):null;
						static if(language==silq) if(n.quantum) keepDivergence(ite,then,othw);
						auto nite=setLoc(new IteExp(cond,then,othw));
						static if(language==silq){ // (which the copied code mentions, see `ast.scope_.Scope.mergeWitnesses`)
							nite.mergeWitnessNames=ite.mergeWitnessNames;
							nite.mergeWitnessVars=ite.mergeWitnessVars.map!(v=>inner.get(v,v)).array;
							nite.erpId=ite.erpId; // (as above)
						}
						r~=nite;
						static if(language==silq) r~=mergedTypes(n,ite,names,outer,logged);
						break;
					}
					case K.loop:{
						Expression read(LogKey key,Expression e){
							if(n.inR||logAt(n,key)==size_t.max) return cp(e,names);
							Id t;
							r~=readLog(logAt(n,key),t,names);
							return mkId(t);
						}
						SetX!Id changed;
						if(!n.inR) foreach(c;n.a~n.b) foreach(u;writesOf[c.id]) changed.insert(u);
						auto bnames=without(names,changed);
						auto outer=declaredWitnesses.dup;
						scope(exit) if(!cast(DoWhileExp)n.e) declaredWitnesses=outer; // (the body of a `do`-`while` loop declares them for the code after it)
						static if(language==silq) r~=entryStateTypes(n,loopBody(n.e),r);
						static if(language==silq) if(auto dw=cast(DoWhileExp)n.e){
							MapSX!(Id,Id) after;
							if(n.inR){
								auto nb=emitS(n.a,names,&after,loopDefined);
								auto nr=emitS(n.b,after,null,loopDefined);
								r~=setLoc(new DoWhileExp(block(nb),cp(dw.cond,after),block(nr)));
							}else{
								Id t;
								r~=readLog(logAt(n,LogKey.count),t,names);
								auto c=freshName();
								r~=define(mkId(c),zero());
								auto nb=emitS(n.a,bnames,&after,loopDefined);
								auto nr=emitS(n.b,after,null,loopDefined);
								r~=setLoc(new DoWhileExp(block(nb),setLoc(new BinaryExp!(Tok!"<")(mkId(c),mkId(t))),block(inc(c)~nr~resetStateTypes(n,dw,nr))));
							}
							break;
						}
						if(auto fe=cast(ForExp)n.e){
							auto rng=fe.aggr.isRange;
							auto left=read(LogKey.left,rng.left);
							auto step=rng.step?read(LogKey.step,rng.step):null;
							auto right=read(LogKey.right,rng.right);
							auto nl=setLoc(new ForExp(mkId(fe.loopVar.name.id),null,ForAggregate(ForRange(rng.leftExclusive,left,step,rng.rightExclusive,right)),block(emitS(n.a,bnames,null,loopDefined))));
							r~=nl;
						}else if(auto re=cast(RepeatExp)n.e){
							auto num=read(LogKey.num,re.num);
							auto nl=setLoc(new RepeatExp(num,block(emitS(n.a,bnames,null,loopDefined))));
							r~=nl;
						}else{
							auto we=cast(WhileExp)n.e;
							if(n.inR){
								auto nl=setLoc(new WhileExp(cp(we.cond,names),block(emitS(n.a,names,null,loopDefined))));
								r~=nl;
							}else{
								Id t;
								r~=readLog(logAt(n,LogKey.count),t,names);
								auto nl=setLoc(new RepeatExp(mkId(t),block(emitS(n.a,bnames,null,loopDefined))));
								r~=nl;
							}
						}
						break;
					}
					case K.with_:{
						auto we=cast(WithExp)n.e;
						auto outer=declaredWitnesses.dup;
						scope(exit) declaredWitnesses=outer;
						auto t=S.trans[n.id];
						if(!t) r~=block(emitS(n.a,names,null,loopDefined));
						else{
							auto trans=we.trans;
							if(t !is n) trans=block(t.comps.map!(c=>c.e).array);
							r~=setLoc(new WithExp(cast(CompoundExp)cp(trans,names),block(emitS(n.a,without(without(names,n.cdefs),changedParts(n)),null,loopDefined))));
						}
						break;
					}
					case K.block:{
						auto outer=declaredWitnesses.dup;
						scope(exit) declaredWitnesses=outer;
						r~=block(emitS(n.a,names,null,loopDefined));
						break;
					}
				}
			}
			if(namesAfter) *namesAfter=names;
			return r;
		}
		bool changesType(Id w,SliceNode[] ns){ // (a statement that the recomputation runs gives `w` a type that mentions a value that the loop changes, see `stateTypes`)
			foreach(n;ns){
				if(!sl.kept[n.id]) continue;
				if(n.e) foreach(x;n.e.subexpressions) if(auto id=cast(Identifier)x) if(id.type&&varName(id)==w&&mentions(id.type,true)) return true;
				if(changesType(w,n.a)||changesType(w,n.b)||changesType(w,n.comps)) return true;
			}
			return false;
		}
		Expression[] stateTypes(){ // (the lifted variables end the iteration with the types of the loop state where these are unions: the updates that decay them can be in the main loop only, e.g., `t[0]+=1` in a nested loop after `z:=vector(t[0],0:𝔹)`, after which `z` would have the type of the vector of the logged `t` instead of `⋃[t:!ℕ^2]. 𝔹^t[0]`, see `ast.semantic_.decayTypeMentions`)
			Expression[] r;
			static if(language==silq) foreach(v;classVars[sl.cls]){
				auto p=liftedParams[v];
				if(!p[2]||!p[2].subexpressions.any!(x=>!!cast(UnionTy)x)||mentions(p[2],true)) continue;
				auto use=mkId(v);
				use.moved=true;
				r~=defineUnion(v,annot(use,p[2].copy()));
			}
			static if(language==silq) foreach(w;sorted(sl.carried)){ // (also other types that mention values that the loop does not change, where the recomputed statements give the variable a type that mentions values that the loop changes: the recomputation reads these from the logs, without the known values with which the analysis of the loop gave the loop state its type, which the copies of the analyzed statements keep, e.g., `𝔹^s` for `y` after `n:=y.length; y:=y coerce 𝔹^n;` in the type argument of `dup` in `z:=dup(y)`; also for the copies of the lifted variables of other classes that the recomputation reads)
				auto p=liftedParams[w];
				if(!p[2]||p[2].subexpressions.any!(x=>!!cast(UnionTy)x)||!p[2].freeIdentifiers.any!(id=>true)||mentions(p[2],true)) continue;
				if(!changesType(w,body_)&&!changesType(w,reset_)) continue;
				auto n=renames[si].get(w,w);
				auto use=mkId(n);
				use.moved=true;
				r~=define(mkId(n),coercedTo(use,p[2],p[2].copy()));
			}
			return r;
		}
		static if(isDoWhile){
			MapSX!(Id,Id) after;
			auto sbdy=emitS(body_,renames[si],&after);
			auto bodyWitnesses=sorted(declaredWitnesses); // (not those of the reset, which do not run after the last iteration)
			auto srst=emitS(reset_,after);
			if(sbdy.length||srst.length){
				srst~=stateTypes();
				foreach(c;counters) stmts~=define(mkId(c),zero());
				auto b=block(sbdy),rs=block(srst);
				b.loc=loop.bdy.loc;
				stmts~=mkDoWhileLoop(b,rs,classExits[sl.cls],bodyWitnesses);
			}
		}else{
			auto sbdy=emitS(body_,renames[si]);
			if(sbdy.length){
				sbdy~=stateTypes();
				foreach(c;counters) stmts~=define(mkId(c),zero());
				auto b=block(sbdy);
				b.loc=loop.bdy.loc;
				stmts~=mkLoop(b);
			}
		}
	}
	void forgetCopy(Id copy,Id v,Expression type){ // (`type`: of both, e.g., of the loop state)
		static if(language==silq) if(type&&type.subexpressions.any!(x=>!!cast(UnionTy)x)&&!mentions(type,true)){ // (the copy, which has the union type of the loop state where it is defined above, and the recomputed variable may end up with instances of that type with different witnesses, e.g., `uint[t''₍₁₂₄₎[1]]` for the copy, from the merges of the main loop: both are compared with that union type)
			auto use=mkId(copy);
			use.moved=true;
			stmts~=defineUnion(copy,annot(use,type.copy()));
			stmts~=forgetOf(copy,annot(dupOf(mkId(v)),type.copy()));
			return;
		}
		stmts~=forgetOf(copy,dupOf(mkId(v)));
	}
	// (the copies of other lifted variables that the recomputations read end up with their recomputed values)
	foreach(si,ref sl;slices) foreach(w;sorted(sl.carried)) if(auto c=renames[si].getPtr(w)) forgetCopy(*c,w,liftedParams[w][2]);
	foreach(v;liftedOrder) forgetCopy(copyOf[v],v,liftedParams[v][2]);
	static if(language==silq) static bool parametrized(Expression type){ // (it has values that the recomputation may express in terms of logged values, which have no known values, e.g., `3` in `𝔹^3` for `vector(a,0:𝔹)` after `a:=3`, see `knownBranchType`; not the members of unions, see `stateTypes`)
		return type.freeIdentifiers.any!(id=>true)||!type.subexpressions.any!(x=>!!cast(UnionTy)x)&&type.subexpressions.any!(x=>!!cast(LiteralExp)x);
	}
	Expression coerced(Id v,Expression type){ // (the recomputed `v` with its type after the loop, as the version after the loop that the analysis of the loop defines, also for its location, e.g., in the notes of the diagnostics)
		auto lhs=mkId(v);
		static if(language==silq) if(auto d=sc.rnsymtab.get(v,null)) lhs.loc=d.loc;
		Expression value=mkId(v);
		static if(language==silq) if(auto via=coercionVia(type)) value=setLoc(new TypeAnnotationExp(value,via.copy(),TypeAnnotationType.conversion));
		return define(lhs,setLoc(new TypeAnnotationExp(value,cp(type,MapSX!(Id,Id).init),TypeAnnotationType.coercion)));
	}
	static if(isDoWhile) foreach(v;sorted(liftedNames)){ // (the recomputation may express the type in terms of logged values)
		Expression type=null;
		foreach(d;loop.exitScope.mergedVars) if(d.mergedInto&&d.mergedInto.name&&d.mergedInto.name.id==v) type=typeForDecl(d.mergedInto);
		if(type&&parametrized(type))
			stmts~=coerced(v,type);
	}
	static if(language==silq&&!isDoWhile) foreach(v;liftedOrder){ // (also for the other loops, e.g., `𝔹[]` for the recomputed `x` of `for i in 0..k { if c { a:=n·2; measure(x); x:=vector(a,0:𝔹); } else { measure(x); x:=vector(n·2,1:𝔹); } }`, whose type after the loop is `𝔹^(2·n)`; not where the type cannot be coerced from such values, see `coercible`)
		auto d=sc.rnsymtab.get(v,null);
		auto type=d&&!cast(DeadDecl)d?typeForDecl(d):null;
		if(!type||!parametrized(type)||type.subexpressions.any!(x=>!!cast(UnionTy)x)) continue; // (unions: see `stateTypes`)
		MapSX!(Id,Expression) subst;
		foreach(id;type.freeIdentifiers){
			if(!id.meaning||id.id in subst) continue;
			auto fresh=mk!Identifier(id.loc,freshName());
			fresh.type=id.type;
			fresh.setSemCompleted();
			subst[id.id]=fresh;
		}
		if(subst.length&&!typeExplicitConversion(type.substitute(subst),type,TypeAnnotationType.coercion)&&!coercionVia(type)) continue;
		stmts~=coerced(v,type);
	}
	static if(isDoWhile) foreach(v;sorted(exitLifted)){
		auto type=exitTypes[v];
		bool first=!!coercionVia(type); // (the copy has that type)
		if(first) stmts~=coerced(v,type);
		static if(language==silq) if(first&&type.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))) stmts~=coerced(copyOf[v],type); // (it can have another witness)
		forgetCopy(copyOf[v],v,type);
		if(!first&&parametrized(type)) // (the recomputation may express the type in terms of logged values)
			stmts~=coerced(v,type);
	}
	static if(isDoWhile&&language==silq){ // (the other definitions of the body whose types mention the recomputed variables, e.g., `z` for `z:=vector(x.length,0:!𝔹)` with a recomputed `x`: the main loop gives their types witnesses of its own, which the recomputed values do not relate to)
		Q!(Id,Expression)[] others;
		foreach(d;loop.exitScope.mergedVars){
			auto decl=d.mergedInto;
			if(!decl||!decl.name) continue;
			auto v=decl.name.id;
			if(v in liftedNames||v in exitLifted||v in redefinedExits||others.canFind!(o=>o[0]==v)) continue;
			auto type=typeForDecl(decl);
			if(!type||!coercible(type)||!type.freeIdentifiers.any!(id=>id.meaning&&id.meaning.name&&(id.meaning.name.id in liftedNames||id.meaning.name.id in exitLifted))) continue;
			others~=q(v,type);
		}
		others.sort!((a,b)=>a[0].str<b[0].str);
		foreach(o;others) stmts~=coerced(o[0],o[1]);
	}
	static if(isDoWhile) foreach(r;replays) if(r[0] in redefinedExits){ // (see `redefinedExits`)
		Expression value=r[1];
		if(auto fd=cast(FunctionDef)value){
			import ast.reverse:functionValue;
			value=functionValue(fd,true);
		}
		Expression.CopyArgs rargs;
		static if(language==silq) rargs.analyzedLambdas=true; // (as for the definitions that the lowering of a loop computes again after it, see `lowerLoopImpl`)
		stmts~=define(mkId(r[0]),value.copy(rargs));
	}
	auto lowered=mk!CompoundExp(loc,stmts);
	static if(language==silq) restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-loop-slicing→");
		stderr.writeln(lowered);
	}
	return statementSemantic(lowered,sc,flags);
}

static if(language==silq)
private FunctionDef analyzedClosure(Expression e){ // (the analyzed function of a closure whose body the copy of a loop copies: a lambda, see `LambdaExp.copyImpl` with `analyzedLambdas`, a nested `def`, or the function of the elements of a vector comprehension, see `VectorForExp.copyImpl`)
	FunctionDef fd=null;
	if(auto le=cast(LambdaExp)e){ if(le.isSemCompleted()) fd=le.fd; }
	else if(auto d=cast(FunctionDef)e) fd=d;
	else if(auto vfe=cast(VectorForExp)e){ if(vfe.fd&&vfe.analyzedElement()) fd=vfe.fd; }
	if(!fd||!fd.body_||!fd.isSemCompleted()) return null;
	return fd;
}
static if(language==silq)
private void visitWithClosures(Expression e,scope void delegate(Expression) dg,bool analyzed=true){ // (`visitStm`, also within the bodies of closures, see `analyzedClosure`; with `analyzed`, only analyzed ones, otherwise also those of a copy that is not analyzed yet)
	visitStm(e,(Expression x){
		dg(x);
		if(auto vfe=cast(VectorForExp)x){
			if(analyzedClosure(vfe)) visitWithClosures(vfe.analyzedElement(),dg,analyzed);
		}else if(auto fd=analyzed?analyzedClosure(x):cast(LambdaExp)x?(cast(LambdaExp)x).fd:cast(FunctionDef)x){
			if(fd.body_) visitWithClosures(fd.body_,dg,analyzed);
		}
	});
}
static if(language==silq)
private bool replacedAggregate(Identifier id,Scope sc){ // (an aggregate of the function that contains the loop whose components are being replaced, but not one that it captures, e.g., `x` for `λ(){ for i in 1..4 { t⊕=x[i]; } }` in `with u:=H(x[0]){ … }`, which the function of the loop captures as well, see `ast.semantic_.captureComponentAggregate`)
	return id.meaning&&id.meaning.name&&id.meaning.scope_&&id.meaning.scope_.getFunction() is sc.getFunction()&&sc.versionComponentReplacements(id.meaning).length;
}
static if(language==silq)
bool checkBorrowedComponents(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags){ // (the function of the loop of `--remove-loops`, which the code generator compiles, cannot take an aggregate whose components the code around the loop replaces, but the components that the loop accesses, see `borrowAccessedComponents`: where they cannot be borrowed, the loop is not supported, also without `--remove-loops`, e.g., for `x[i]` in `with { t:=x[2]; } do { for i in 0..4 { if i≠2 { x[i]:=X(x[i]); } } }`)
	bool unsupported=false;
	borrowAccessedComponents(loop,state,sc,flags,&unsupported);
	if(!unsupported) return true;
	Declaration aggregate=null;
	visitStm(loop,(Expression x){
		if(!aggregate) if(auto id=cast(Identifier)x) if(replacedAggregate(id,sc))
			aggregate=id.meaning;
	});
	assert(!!aggregate);
	sc.error(format("cannot access aggregate `%s` in this loop while its components are being replaced",aggregate.getName),loop.loc);
	auto crepls=sc.versionComponentReplacements(aggregate);
	if(crepls.length&&crepls[0][1].location) sc.note("replaced component is here",crepls[0][1].location.loc);
	sc.note("loop not yet supported by loop lowering pass",loop.loc);
	return false;
}
static if(language==silq)
// (the function of a loop in the body of a `with` statement cannot take an aggregate whose components it replaces, e.g., `x`
// in `with{ t:=x[1]; }do{ repeat 2 { t⊕=x[2]; } }`: the loop is lowered within a `with` statement that borrows the components
// that it accesses instead, here `with{ c:=x[2]; }do{ repeat 2 { t⊕=c; } }`, also slices, e.g., `c:=x[2..4]`)
private Expression borrowAccessedComponents(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags,bool* unsupported=null){ // (`unsupported`: only whether the loop accesses such an aggregate where the components cannot be borrowed, see `checkBorrowedComponents`)
	if(!sc.mayHaveComponentReplacements()) return null;
	SetX!Id aggregates;
	visitStm(loop,(Expression x){
		if(auto id=cast(Identifier)x) if(replacedAggregate(id,sc))
			aggregates.insert(id.meaning.name.id);
	});
	if(!aggregates.length) return null;
	Expression fail(){
		if(unsupported) *unsupported=true;
		return null;
	}
	if(loopContainsReturn(loop)) return fail();
	bool isAggregate(Expression e){
		auto id=cast(Identifier)e;
		return id&&id.meaning&&id.meaning.name&&id.meaning.name.id in aggregates;
	}
	SetX!Id changed; // (the indices of the borrowed components do not change within the loop)
	visitStm(loop,(Expression x){
		if(auto id=cast(Identifier)x) if(!id.constLookup&&!id.implicitDup) changed.insert(varName(id));
		if(auto fe=cast(ForExp)x) if(fe.var) changed.insert(fe.var.id);
	});
	FunctionDef[] closures; // (in the loop, whose accesses are borrowed as well, see `walk`: their own variables change with each call, e.g., `j` in `λ(j:!ℕ)qfree⇒dup(x[j])` or `[dup(x[j]) for j in 1..3]`)
	visitWithClosures(loop,(Expression x){ if(auto fd=analyzedClosure(x)) closures~=fd; });
	bool closureVariable(Declaration d){
		auto f=d&&d.scope_?d.scope_.getFunction():null;
		return f&&closures.any!(c=>c is f);
	}
	bool fixedIndex(Expression index){ return index.type&&index.type.isClassical()&&index.isDeterministic()&&!index.freeIdentifiers.any!(id=>varName(id) in changed||closureVariable(id.meaning)); }
	bool fixedBound(Expression b){ // (also a bound through slices, e.g., `1+0` for `x[1..4][0..2]`, see `componentThroughSlices`)
		if(!b.type) if(auto ae=cast(AddExp)b) return fixedBound(ae.e1)&&fixedBound(ae.e2);
		return fixedIndex(b);
	}
	Expression[][] accesses; // (the components accessed, as the index expressions from the aggregate outward, the last one possibly a slice; through slices as the components that they access, e.g., `x[1+0]` for `x[1..3][0]`, see `componentThroughSlices`)
	Expression[][] accessNodes; // (the nodes of the loop that the elements of `accesses` stand for, e.g., `x[1..3][0]` for `x[1+0]`)
	Expression[][] accessElems; // (the components that those nodes access: the elements of `accesses`, except for a component through slices within a borrowed slice, e.g., `x[0+i]` within `x[0..2]` for `x[0..2][i]:=X(x[0..2][i])`, see `IndexExp.throughSlices`)
	Expression[] checks; // (the bounds that the accesses through slices check and their borrowed components do not, e.g., `i<3-1` for `x[1..3][i]`, unless guaranteed)
	WithExp[] isIndicesWiths;
	Q!(Declaration,ForExp)[] forLoops; // (around the expression that `walk` visits, within the loop or the loop itself, with their variables; also vector comprehensions, whose variables are the parameters of their functions)
	bool bad=false,lambdas=false;
	int closureDepth=0;
	Expression closureLoop=null; // (the loop within a closure that `walk` visits, see there)
	SetX!Expression loweredInClosures; // (the lowered loops within closures, which the copy replaces by copies of the loops that they lower, see `walk`)
	SetX!Id assigned; // (the variables that the loop assigns or consumes, also in closures: unlike `changed`, not the variables of its `for` loops and comprehensions, whose ranges bound their values in each iteration, see `valueBounds`, and which are forgotten at the ends of their bodies; an assignment makes another version, which the uses after it refer to, see `Declaration.canonicalSource`)
	{
		void visitOriginal(Expression e,scope void delegate(Expression) dg){ // (as `visitWithClosures`, but the loops that the analysis of a closure lowers as the loops that they lower, as `walk` does)
			visitStmSkip(e,(Expression x){
				if(auto ce=cast(CompoundExp)x) if(ce.lowersLoop&&ce.loweredFrom){
					visitOriginal(ce.loweredFrom,dg);
					return false;
				}
				dg(x);
				if(auto vfe=cast(VectorForExp)x){
					if(analyzedClosure(vfe)) visitOriginal(vfe.analyzedElement(),dg);
				}else if(auto fd=analyzedClosure(x)) visitOriginal(fd.body_,dg);
				return true;
			});
		}
		Declaration[] loopVars;
		visitOriginal(loop,(Expression x){
			if(auto fe=cast(ForExp)x) if(fe.loopVar) loopVars~=fe.loopVar;
			if(auto vfe=cast(VectorForExp)x) if(vfe.fd&&vfe.fd.params.length) loopVars~=vfe.fd.params[0];
		});
		visitOriginal(loop,(Expression x){
			if(auto id=cast(Identifier)x) if(!id.constLookup&&!id.implicitDup&&!(id.meaning&&loopVars.any!(d=>d.canonicalSource is id.meaning.canonicalSource))) assigned.insert(varName(id));
		});
	}
	auto ctx=expSemContext(sc,ConstResult.yes,InType.no);
	Expression next(Expression b){ // (`b+1`, analyzed)
		Expression.CopyArgs pargs={ preserveSemantic: true };
		auto one=LiteralExp.makeInteger(1);
		one.loc=b.loc;
		auto handler=sc.handler;
		handler.suppress++;
		scope(exit) handler.suppress--;
		auto e=expressionSemantic(mk!AddExp(b.loc,b.copy(pargs),one),ctx);
		return e.isSemError()?null:e;
	}
	Expression[2] none=[null,null];
	Identifier loopVariable(size_t k){ // (a use of the variable of `forLoops[k]`, for its facts, see `forRangeFacts`)
		auto d=forLoops[k][0];
		auto ty=d?typeForDecl(d):null;
		if(!ty) return null;
		auto v=new Identifier(d.getId);
		v.loc=forLoops[k][1].loc;
		v.meaning=d;
		v.type=ty;
		v.scope_=sc;
		v.constLookup=true;
		v.setSemCompleted();
		return v;
	}
	void delegate(Expression,Expression,Expression,size_t,size_t,Expression,out Expression[],out Expression[]) spanOfDg; // (see `spanOf`, which `valueBounds` uses in turn)
	Expression[2] valueBounds(size_t k){ // (`[lo..hi)`, which contains the values of the variable of the loop `forLoops[k]` in all of its iterations, for a range of integers: its values, if its bounds do not change within the loop, see `spanOf`)
		auto r=forLoops[k][1].aggr.isRange;
		if(!r||!r.left.type||!r.right.type||!isSubtype(r.left.type,ℤt(true))||!isSubtype(r.right.type,ℤt(true))) return none;
		auto shape=forRangeShape(r);
		if(!shape.sign) return none;
		Expression lo,hi;
		if(shape.sign>0){ // (from the left bound to the right one)
			lo=r.leftExclusive?next(r.left):r.left;
			hi=r.rightExclusive?r.right:next(r.right);
		}else{
			lo=r.rightExclusive?next(r.right):r.right;
			hi=r.leftExclusive?r.left:next(r.left);
		}
		if(!lo||!hi) return none;
		if(fixedIndex(lo)&&fixedIndex(hi)) return [lo,hi];
		Expression[] lows,highs;
		spanOfDg(loopVariable(k),lo,hi,k,k+1,null,lows,highs);
		if(!lows.length||!highs.length) return none;
		return [lows[0],highs[0]];
	}
	void spanOf(Expression e,Expression lo,Expression hi,size_t limit,size_t around,Expression length,out Expression[] lows,out Expression[] highs){ // (bounds `l` in `lows` and `h` in `highs` such that `l≤e<h` in all iterations, the tightest ones first, if `lo≤e<hi` and `lo` and `hi` only change with the variables of the loops `forLoops[0..limit]` around `e`, which the loop does not assign otherwise: bounds that do not change within the loop and that the facts of the ranges of the loops `forLoops[0..around]` around `e` imply, among `lo` and `hi` with those variables at the bounds of their values, also at their last values, if they are constant, and the other way around, as for a value that decreases with them, those bounds, `0`, and `length`, e.g., `[1..10)` for `j` in `for i in 1..10 { for j in i..10 { … } }` (`lo=i`, `hi=10`), or `[2..10)` for `i+1` in `for i in 1..9 { … }` (`lo=hi=i+1`), see `ast.semantic_.forRangeFacts`)
		if(!e) return;
		size_t[] vars; // (the loops whose variables `lo` and `hi` mention)
		foreach(b;only(lo,hi)){
			if(!b.type||!b.type.isClassical()||!b.isDeterministic()) return;
			foreach(id;b.freeIdentifiers){
				if(varName(id) !in changed&&!closureVariable(id.meaning)) continue;
				ptrdiff_t m=-1;
				if(id.meaning) foreach_reverse(j,lv;forLoops[0..limit]) if(lv[0]&&id.meaning.canonicalSource is lv[0].canonicalSource){ m=j; break; }
				if(m<0||varName(id) in assigned) return;
				if(!vars.canFind(m)) vars~=m;
			}
		}
		Expression[2][] varBounds;
		foreach(m;vars){
			auto vb=valueBounds(m);
			if(!vb[0]) return;
			varBounds~=vb;
		}
		Expression literal(ℤ v){
			if(v<0) return null;
			auto r=expressionSemantic(LiteralExp.makeInteger(v),ctx);
			return r.isSemCompleted()?r:null;
		}
		Expression candidate(Expression c){ // (as a bound, if it does not change within the loop and is an integer, also one whose type does not show that it is a natural number, e.g., `i-1` within the body of `for i in 1..n { … }`, see `loopRange`)
			if(!c||!c.type||!fixedIndex(c)) return null;
			if(auto v=c.eval().asIntegerConstant()) return literal(v.get());
			return isSubtype(c.type,ℤt(true))?c:null;
		}
		Expression at(Expression b,size_t i){ // (`b` with the variables at the lower bounds of their values, at the upper ones, or at their last values, if those are constant: then only a constant)
			Expression[] values;
			foreach(vb;varBounds){
				if(i<2) values~=vb[i];
				else if(auto v=vb[1].eval().asIntegerConstant()) values~=expressionSemantic(LiteralExp.makeInteger(v.get()-1),ctx);
				else return null;
			}
			Expression.CopyArgs cargs={ preserveSemantic: true };
			cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
				auto id=cast(Identifier)x;
				if(id&&id.meaning) foreach(j,m;vars) if(id.meaning.canonicalSource is forLoops[m][0].canonicalSource) return values[j].copy(args);
				return null;
			};
			auto c=b.copy(cargs);
			if(i<2) return candidate(c);
			if(auto v=c.eval().asIntegerConstant()) return literal(v.get());
			return null;
		}
		Expression[] los=[at(lo,0),at(lo,2),at(lo,1)],his=[at(hi,1)];
		foreach(i;only(2,0)) if(auto h=at(hi,i)){ // (at the last values for a value that increases with the variables, or at the lower bounds for one that decreases: the bound, as for the bound of a range, e.g., `5` for `j` in `for i in 0..4 { for j in 0..i+2 { … } }`, or its next value, as for a value, e.g., `9` for `2*i` in `for i in 0..5 { … }`, or `10` for `9-i`)
			his~=h;
			if(auto n=next(h)) his~=candidate(n);
		}
		foreach(vb;varBounds){
			los~=vb[0];
			his~=vb[1];
		}
		los~=literal(ℤ(0));
		if(length) his~=candidate(length);
		Scope s=sc; // (the facts of the ranges of the loops, in their bodies)
		while(s&&cast(RawProductScope)s) s=s.parentScope();
		auto bs=cast(BlockScope)s;
		if(!bs) return;
		Fact[] facts;
		foreach(m;0..around) if(auto rm=forLoops[m][1].aggr.isRange) if(auto v=loopVariable(m)) foreach(f;forRangeFacts(rm,v)) if(!factMentions(f,assigned)) facts~=f;
		auto prev=bs.facts;
		bs.facts=prev~facts;
		scope(exit) bs.facts=prev;
		auto handler=sc.handler;
		handler.suppress++;
		scope(exit) handler.suppress--;
		foreach(c;los) if(c&&guaranteedOrderedValues(c,e,false,loop.loc,sc,InType.no)){
			if(lows.length&&guaranteedOrderedValues(lows[0],c,false,loop.loc,sc,InType.no)) lows=c~lows; // (the greatest one that is known to be first)
			else lows~=c;
		}
		foreach(c;his) if(c&&guaranteedOrderedValues(e,c,true,loop.loc,sc,InType.no)){
			if(highs.length&&guaranteedOrderedValues(c,highs[0],false,loop.loc,sc,InType.no)) highs=c~highs; // (the least one)
			else highs~=c;
		}
	}
	spanOfDg=&spanOf;
	Expression runs=null; // (where the loop runs an iteration, if it is a `for` loop over a range whose bounds do not change within it, e.g., `k+1<8` for `for i in k+1..8 { … }`, or a `repeat` loop, analyzed: the borrows happen only then if a slice is only within the aggregate then, see `loopRange`)
	Fact[] runsFacts;
	bool conditional=false; // (some borrow needs `runs`, see `loopRange`)
	{
		auto handler=sc.handler;
		handler.suppress++;
		scope(exit) handler.suppress--;
		Expression cond=null;
		static if(is(T==ForExp)) if(forLoops.length==0&&loop.aggr.isRange){
			forLoops~=q(cast(Declaration)loop.loopVar,loop);
			auto vb=valueBounds(0);
			forLoops=forLoops[0..$-1];
			Expression.CopyArgs pargs={ preserveSemantic: true };
			if(vb[0]&&fixedIndex(vb[0])&&fixedIndex(vb[1])) cond=mk!LtExp(loop.loc,vb[0].copy(pargs),vb[1].copy(pargs));
		}
		static if(is(T==RepeatExp)) if(loop.num.type&&fixedIndex(loop.num)){
			Expression.CopyArgs pargs={ preserveSemantic: true };
			auto zero=LiteralExp.makeInteger(0);
			zero.loc=loop.loc;
			cond=mk!LtExp(loop.loc,zero,loop.num.copy(pargs));
		}
		if(cond){
			auto r=expressionSemantic(cond,ctx);
			if(r.isSemCompleted()&&r.type==Bool(true)){
				runs=r;
				runsFacts=conditionFacts(r,true);
			}
		}
	}
	bool withRunsFacts(scope bool delegate() dg){ // (`dg` with the facts of `runs`, see `conditional`)
		if(!runsFacts.length) return false;
		Scope s=sc;
		while(s&&cast(RawProductScope)s) s=s.parentScope();
		auto bs=cast(BlockScope)s;
		if(!bs) return false;
		auto prev=bs.facts;
		bs.facts=prev~runsFacts;
		scope(exit) bs.facts=prev;
		return dg();
	}
	SliceExp loopRange(Expression node,Expression agg,Expression length){ // (for an index that changes within the loop only with the variables of `for` loops around it over ranges, see `spanOf`: a slice that contains its values and is within the aggregate before the loop, also where the loop does not run, the tightest one, e.g., `x[0..2]` for `x[i]` in `for i in 0..2 { … }`, or `x[1..3]` for `x[i+1]`, which the facts of the loop variables set apart from the borrowed components, see `ast.semantic_.forRangeFacts`; e.g., `x[0..n]` for `x[j]` in `for i in 0..n { for j in i+1..n { … } }`, as `x[1..n]` is not a slice for `n=0`)
		auto ie=cast(IndexExp)node;
		if(!ie||!length) return null;
		Expression[] lows,highs;
		auto id=cast(Identifier)unwrap(ie.a);
		ptrdiff_t k=-1;
		if(id&&id.meaning) foreach_reverse(j,lv;forLoops) if(lv[0]&&id.meaning.canonicalSource is lv[0].canonicalSource){ k=j; break; }
		if(k>=0){
			auto vb=valueBounds(k);
			if(!vb[0]) return null;
			lows=[vb[0]];
			highs=[vb[1]];
			if(!guaranteedOrderedValues(vb[0],vb[1],false,loop.loc,sc,InType.no)||!guaranteedOrderedValues(vb[1],length,false,loop.loc,sc,InType.no)) // (as below, also with the other bounds of its values)
				spanOf(loopVariable(k),vb[0],vb[1],k,k+1,length,lows,highs);
		}else spanOf(ie.a,ie.a,ie.a,forLoops.length,forLoops.length,length,lows,highs);
		SliceExp first=null;
		bool natural(Expression l){ // (also where its type does not show it, see `candidate` in `spanOf`)
			if(auto v=l.asIntegerConstant()) return v.get()>=0;
			auto zero=LiteralExp.makeInteger(0);
			zero.loc=ie.loc;
			return guaranteedOrderedValues(zero,l,false,loop.loc,sc,InType.no);
		}
		bool valid(Expression l,Expression h){ return natural(l)&&guaranteedOrderedValues(l,h,false,loop.loc,sc,InType.no)&&guaranteedOrderedValues(h,length,false,loop.loc,sc,InType.no); }
		bool apart(SliceExp sl){ // (from the components that the code around the loop replaces)
			auto aid=cast(Identifier)agg;
			return aid&&aid.meaning&&sc.versionComponentReplacements(aid.meaning).all!(vc=>vc[1].location&&!vc[1].blocksAggregate&&guaranteedDisjointAccesses(vc[1].location,sl,loop.loc,sc,InType.no));
		}
		foreach(l;lows) foreach(h;highs) if(valid(l,h)){ // (the slice is valid before the loop, also where the loop does not run)
			auto sl=mk!SliceExp(ie.loc,agg,l,h);
			if(!first) first=sl;
			if(apart(sl)) return sl; // (one that the components that the code around the loop replaces are known to be apart from, if any, e.g., `x[0..n]` while it replaces `x[n]`, see below)
		}
		if(!first||!apart(first)){ // (otherwise, one that is valid where the loop runs, borrowed only then, see `conditional`, e.g., `x[k+1..8]` for `x[i]` in `for i in k+1..8 { … }` while it replaces `x[0]`)
			SliceExp r=null;
			withRunsFacts((){
				foreach(l;lows) foreach(h;highs) if(valid(l,h)){
					auto sl=mk!SliceExp(ie.loc,agg,l,h);
					if(apart(sl)){ r=sl; return true; }
				}
				return false;
			});
			if(r){
				conditional=true;
				return r;
			}
		}
		return first;
	}
	void walk(Expression e){
		if(!e||bad) return;
		if(closureDepth&&e !is closureLoop){ // (a loop within a closure that accesses the aggregate: with `--remove-loops`, the analysis of the closure lowers it already, also within the body of the loop, see `insideLoopBody`, so its accesses are borrowed as those of the loop that the lowering lowers, which the copy copies instead, see `loweredInClosures`; only a `for` or a `repeat` loop without a `return`, which `lowerLoop` marks so: the lowering of a `while` or a `do`-`while` loop can take the code after it, which its copy would not have, see `lowerLoopImpl`)
			Expression stm=null;
			if(isLoopStatement(e)) stm=e;
			else if(auto ce=cast(CompoundExp)e) if(ce.lowersLoop) stm=ce.loweredFrom?ce.loweredFrom:e;
			if(stm){
				bool mentions=false;
				visitWithClosures(e,(Expression y){ if(isAggregate(y)) mentions=true; });
				if(mentions){
					if(!(cast(ForExp)stm||cast(RepeatExp)stm)||containsReturn(stm)){
						bad=true;
						return;
					}
					if(stm !is e) loweredInClosures.insert(e);
					auto prev=closureLoop;
					closureLoop=stm;
					walk(stm);
					closureLoop=prev;
					return;
				}
			}
		}
		if(cast(IndexExp)e||cast(SliceExp)e){ // (an index, or a slice, borrowed as an index, e.g., `x[1..3]`, or the component that it slices if its bounds change, e.g., `x[1]` for `x[1][0..i]`; through slices as the component that it accesses, e.g., `x[1+0]` for `x[1..3][0]`)
			Expression[] chain; // (the indices and slices from the aggregate outward)
			Expression base=e;
			for(;;){
				if(auto j=cast(IndexExp)unwrap(base)){ chain=j~chain; base=j.e; }
				else if(auto j=cast(SliceExp)unwrap(base)){ chain=j~chain; base=j.e; }
				else break;
			}
			if(isAggregate(unwrap(base))){
				size_t f=0; // (the nodes that do not change within the loop, e.g., `x[1]` for `x[1][i]` where `i` changes)
				for(;f<chain.length;f++){
					if(auto ie=cast(IndexExp)chain[f]){ if(!fixedIndex(ie.a)) break; }
					else if(auto sl=cast(SliceExp)chain[f]){ if(!fixedIndex(sl.l)||!fixedIndex(sl.r)) break; }
				}
				Expression length(Expression agg){ // (of the value of `agg`, if its type shows it)
					auto ty=agg.type?unfoldTypeVariable(agg.type):null;
					if(auto vt=cast(VectorTy)ty) return vt.num;
					if(auto tt=cast(TupleTy)ty) return LiteralExp.makeInteger(tt.length);
					return null;
				}
				foreach(t;0..f) if(t+1<f) if(auto sl=cast(SliceExp)chain[t]) if(!length(sl.e)||!length(sl)){ f=t+1; break; } // (the borrowed component is the slice itself instead)
				auto orig=throughSlicesOf(unwrap(e)); // (the access through slices that the component stands for, e.g., one that a replacement moves out or writes back, see `IndexExp.throughSlices`)
				SliceExp range=null; // (if a node changes within the loop: the slice of that access within which it is, if its bounds do not change, borrowed instead, e.g., `x[0..2]` for `x[0+i]`)
				if(orig&&f<chain.length) foreach(r;sliceRanges(orig)) if(auto rs=cast(SliceExp)r) if(numIndexes(rs)==f+1&&fixedBound(rs.l)&&fixedBound(rs.r)) range=rs; // (the innermost one)
				if(!f&&!range) range=loopRange(chain[0],unwrap(base),length(unwrap(base)));
				if(!f&&!range){
					bad=true;
					return;
				}
				Expression[] path,nodes,elems,nchecks;
				Expression cur=unwrap(base),offset=null; // (`offset`: the lower bound of the slices through which the next node accesses its components)
				Expression.CopyArgs pargs={ preserveSemantic: true };
				Expression add(Expression b){ return offset?mk!AddExp(b.loc,offset.copy(pargs),b.copy(pargs)):b; }
				void check(Expression b,Expression bound,bool strict){ // (`0≤b` and `b<bound`, or `b≤bound`)
					if(!isSubtype(b.type,ℕt(true))) nchecks~=mk!LeExp(b.loc,LiteralExp.makeInteger(0),b.copy());
					if(!guaranteedOrderedValues(b,bound,strict,loop.loc,sc,InType.no)) nchecks~=strict?mk!LtExp(b.loc,b.copy(),bound.copy()):mk!LeExp(b.loc,b.copy(),bound.copy());
				}
				foreach(t,n;chain[0..f]){
					if(auto sl=cast(SliceExp)n){
						if(offset||t+1<f){ // (the canonical slice does not check its upper bound against the length of the aggregate that it slices)
							check(sl.l,sl.r,false);
							check(sl.r,length(sl.e),false);
						}
						auto nl=add(sl.l),nr=add(sl.r);
						if(t+1<f){ // (the next node accesses its components)
							offset=nl;
							continue;
						}
						path~=offset||cur !is unwrap(sl.e)?mk!SliceExp(sl.loc,cur,nl,nr):sl;
						nodes~=n;
						elems~=path[$-1];
					}else{
						auto ie=cast(IndexExp)n;
						if(offset) check(ie.a,length(ie.e),true);
						auto na=add(ie.a);
						cur=offset||cur !is unwrap(ie.e)?mk!IndexExp(ie.loc,cur,na):ie;
						offset=null;
						path~=cur;
						nodes~=n;
						elems~=cur;
					}
				}
				if(range){
					path~=mk!SliceExp(range.loc,cur,range.l,range.r);
					nodes~=chain[f];
					elems~=chain[f];
				}
				if(orig){ // (the access checks the bounds of its slices in the loop: also before it, those that do not change within the loop, as the borrowed component does not check them, e.g., `k<2` for `x[0..2][k]`)
					bool deterministic=true;
					for(auto o=unwrap(orig);;){
						if(auto ie=cast(IndexExp)o){ deterministic&=ie.a.isDeterministic(); o=unwrap(ie.e); }
						else if(auto sl=cast(SliceExp)o){ deterministic&=sl.l.isDeterministic()&&sl.r.isDeterministic(); o=unwrap(sl.e); }
						else break;
					}
					Expression[] ochecks;
					if(deterministic&&throughSliceChecks(orig,ochecks,sc)) foreach(c;ochecks) if(!c.freeIdentifiers.any!(id=>varName(id) in changed)) nchecks~=c;
				}
				accesses~=path;
				accessNodes~=nodes;
				accessElems~=elems;
				checks~=nchecks;
				foreach(n;chain){
					if(auto ie=cast(IndexExp)n) walk(ie.a);
					else if(auto sl=cast(SliceExp)n){ walk(sl.l); walk(sl.r); }
				}
				return;
			}
		}
		if(isAggregate(e)){ // (accessed as a whole)
			bad=true;
			return;
		}
		if(auto we=cast(WithExp)e) if(we.isIndices&&we.itrans){ // (copied with the inverse, see `WithExp.copyImpl`)
			walk(we.trans);
			walk(we.bdy);
			walk(we.itrans);
			isIndicesWiths~=we;
			return;
		}
		if(auto vfe=cast(VectorForExp)e) if(vfe.fd&&analyzedClosure(vfe)){ // (the accesses of the element, which the copy of the comprehension copies, see `VectorForExp.copyImpl`, also within the range of its variable, e.g., `x[1..3]` for `x[j]` in `[dup(x[j]) for j in 1..3]`)
			if(auto r=vfe.fe.aggr.isRange){
				walk(r.left);
				walk(r.step);
				walk(r.right);
			}else if(auto c=vfe.fe.aggr.isContainer) walk(c.e);
			forLoops~=q(cast(Declaration)vfe.fd.params[0],vfe.fe);
			closureDepth++;
			walk(vfe.analyzedElement());
			closureDepth--;
			forLoops=forLoops[0..$-1];
			return;
		}
		if(auto fd=analyzedClosure(e)) if(!cast(VectorForExp)e){ // (the accesses of a closure, which the copy of the loop copies from the analyzed definition, see `analyzedLambdas` below: also borrowed, e.g., `x[i]` in `λ()qfree⇒dup(x[i])`)
			if(cast(LambdaExp)e) lambdas=true;
			closureDepth++;
			walk(fd.body_);
			closureDepth--;
			return;
		}
		if(auto fd=cast(FunctionDef)e){
			foreach(decl;fd.capturedDecls) foreach(id;fd.captures[decl]) walk(id);
			return;
		}
		if(auto fe=cast(ForExp)e){
			if(auto r=fe.aggr.isRange){
				walk(r.left);
				walk(r.step);
				walk(r.right);
			}else if(auto c=fe.aggr.isContainer) walk(c.e);
			forLoops~=q(cast(Declaration)fe.loopVar,fe);
			walk(fe.bdy);
			forLoops=forLoops[0..$-1];
			return;
		}
		foreach(c;e.components) walk(c);
	}
	walk(loop);
	if(bad) return fail();
	if(!accesses.length) return null;
	// the borrowed components: the accesses that overlap are borrowed together, as their common prefix (e.g., `x[1]` for
	// `x[1][0]` and `x[1]`), or as a slice that contains the others (e.g., `x[0..2]` for `x[0..2]` and `x[1]`)
	static struct Component{ Id aggregate; Expression[] path; Id name; }
	Component[] components;
	auto componentIndex=new size_t[](accesses.length);
	Id aggregateOf(Expression[] path){
		auto ie=cast(IndexExp)path[0];
		return varName(cast(Identifier)unwrap(ie?ie.e:(cast(SliceExp)path[0]).e));
	}
	bool within(Expression e,Expression s){ // (an index or a slice within the slice `s` of the same aggregate)
		auto sl=cast(SliceExp)s;
		if(!sl) return false;
		auto ie=cast(IndexExp)e,se=cast(SliceExp)e;
		auto agg=ie?ie.e:se?se.e:null;
		if(!agg||!guaranteedSameLocations(agg,sl.e,loop.loc,sc,InType.no)) return false;
		if(ie) return guaranteedInsideSlice(ie.a,sl,loop.loc,sc,InType.no);
		return guaranteedOrderedValues(sl.l,se.l,false,loop.loc,sc,InType.no)&&guaranteedOrderedValues(se.r,sl.r,false,loop.loc,sc,InType.no);
	}
	Expression[2] slicesUnion(Expression a,Expression b){ // (the bounds of the union of slices of the same aggregate whose bounds are ordered, e.g., `[1..10)` for `x[1..9]` and `x[2..10]`)
		auto sa=cast(SliceExp)a,sb=cast(SliceExp)b;
		if(!sa||!sb||!guaranteedSameLocations(sa.e,sb.e,loop.loc,sc,InType.no)) return none;
		auto lo=guaranteedOrderedValues(sa.l,sb.l,false,loop.loc,sc,InType.no)?sa.l:guaranteedOrderedValues(sb.l,sa.l,false,loop.loc,sc,InType.no)?sb.l:null;
		auto hi=guaranteedOrderedValues(sb.r,sa.r,false,loop.loc,sc,InType.no)?sa.r:guaranteedOrderedValues(sa.r,sb.r,false,loop.loc,sc,InType.no)?sb.r:null;
		if(!lo||!hi) return none;
		return [lo,hi];
	}
	int compare(Expression[] p,Expression[] q){ // (1: overlapping, 0: disjoint, 2: `q` within the slice that `p` ends with, 3: `p` within the slice that `q` ends with, 4: both end with slices whose union is a slice, -1: unknown)
		auto d=min(p.length,q.length);
		if(guaranteedSameLocations(p[d-1],q[d-1],loop.loc,sc,InType.no)) return 1;
		if(guaranteedDifferentLocations(p[d-1],q[d-1],loop.loc,sc,InType.no)) return 0;
		if(p.length==d&&within(q[d-1],p[d-1])) return 2;
		if(q.length==d&&within(p[d-1],q[d-1])) return 3;
		if(p.length==d&&q.length==d&&slicesUnion(p[d-1],q[d-1])[0]) return 4; // (e.g., `x[1..9]` and `x[2..10]` for `x[i]` and `x[i+1]`, see `loopRange`)
		return -1;
	}
	void merge(ref Expression[] p,Expression[] q,int r){
		if(r==1) p=p[0..min($,q.length)];
		else if(r==3) p=q;
		else if(r==4){
			auto u=slicesUnion(p[$-1],q[$-1]);
			auto sl=cast(SliceExp)p[$-1];
			p=p[0..$-1]~cast(Expression)mk!SliceExp(sl.loc,sl.e,u[0],u[1]);
		}
	}
	foreach(i,path;accesses){
		componentIndex[i]=components.length;
		foreach(j,ref c;components){
			if(c.aggregate!=aggregateOf(path)) continue;
			auto r=compare(c.path,path);
			if(r<0) return fail();
			if(r==0) continue;
			merge(c.path,path,r);
			componentIndex[i]=j;
			break;
		}
		if(componentIndex[i]==components.length) components~=Component(aggregateOf(path),path,freshName());
	}
	for(bool merged=true;merged;){ // (components whose prefixes became overlapping)
		merged=false;
		Lmerge: foreach(i;0..components.length) foreach(j;i+1..components.length){
			if(components[i].aggregate!=components[j].aggregate) continue;
			auto r=compare(components[i].path,components[j].path);
			if(r<0) return fail();
			if(r==0) continue;
			merge(components[i].path,components[j].path,r);
			foreach(ref k;componentIndex) if(k==j) k=i; else if(k>j) k--;
			components=components[0..j]~components[j+1..$];
			merged=true;
			break Lmerge;
		}
	}
	{ // (the components that the code around the loop replaces are not borrowed, e.g., `x[2]` within `x[0..4]` for `x[i]` in `for i in 0..4 { if i≠2 { x[i]:=X(x[i]); } }` while it replaces `x[2]`: the body excludes it, but not the slice of the values of the loop variable, see `loopRange`; under the facts of the checks before the borrows, e.g., `k<2` for `x[0+k]` for `x[0..2][k][j]`)
		Scope s=sc;
		while(s&&cast(RawProductScope)s) s=s.parentScope();
		auto bs=cast(BlockScope)s;
		Fact[] prev,checkFacts;
		if(bs&&checks.length){
			auto handler=sc.handler;
			handler.suppress++;
			scope(exit) handler.suppress--;
			foreach(c;checks){
				auto ac=expressionSemantic(c.copy(),expSemContext(sc,ConstResult.yes,InType.no));
				if(!ac.isSemError()) checkFacts~=conditionFacts(ac,true);
			}
		}
		if(bs&&conditional) checkFacts~=runsFacts; // (the borrows only happen where the loop runs, see `conditional`)
		if(checkFacts.length){
			prev=bs.facts;
			bs.facts=prev~checkFacts;
		}
		scope(exit) if(checkFacts.length) bs.facts=prev;
		foreach(c;components){
			auto first=c.path[0];
			auto agg=cast(Identifier)unwrap(cast(IndexExp)first?(cast(IndexExp)first).e:(cast(SliceExp)first).e);
			if(!agg||!agg.meaning) return fail();
			foreach(vc;sc.versionComponentReplacements(agg.meaning)){
				auto w=vc[1].location;
				if(!w||vc[1].blocksAggregate||!guaranteedDisjointAccesses(w,c.path[$-1],loop.loc,sc,InType.no)) return fail();
			}
		}
	}
	IdMapSX!(Expression,size_t) componentOf; // (the nodes of the accesses that the borrowed components replace)
	IdMapSX!(Expression,Expression) offsetOf; // (of the nodes within a borrowed slice that is not the same: its lower bound)
	IdMapX!(Expression,Expression) elementOf; // (of those nodes: the components that they access, see `accesses`)
	foreach(i,path;accesses){
		auto c=components[componentIndex[i]];
		auto elem=accessElems[i][c.path.length-1],node=accessNodes[i][c.path.length-1];
		componentOf[node]=componentIndex[i];
		if(auto sl=cast(SliceExp)c.path[$-1]) if(!guaranteedSameLocations(elem,sl,loop.loc,sc,InType.no)){
			offsetOf[node]=sl.l;
			elementOf[node]=elem;
		}
	}
	// (the writes of the components that the loop accesses, see `lowerIndexReplacement`, are writes of the borrowed values instead)
	SetX!Expression flattened;
	foreach(we;isIndicesWiths){
		bool[2] accessed=false,part=false;
		foreach(k,s;chain(we.trans.s,we.itrans.s).enumerate){
			auto de=cast(DefineExp)s;
			auto ie=de?unwrap(k<we.trans.s.length?de.e2:de.e1):null; // (an index or a slice)
			auto borrowed=(cast(IndexExp)ie||cast(SliceExp)ie)&&ie in componentOf;
			accessed[borrowed]=true;
			if(borrowed) part[!!(ie in offsetOf)]=true;
		}
		if(accessed[1]&&accessed[0]||part[1]&&part[0]) return fail();
		if(accessed[1]&&!part[1]) flattened.insert(we); // (the replacement of a part of a borrowed slice remains a replacement, of the part of the borrowed value, e.g., `c[1-1]:=X(c[1-1])` for `x[1]:=X(x[1])` and `c:=x[1..3]`)
	}
	auto loc=loop.loc;
	T at(T)(T e){ e.loc=loc; return e; }
	Expression.CopyArgs cargs;
	cargs.analyzedLambdas=lambdas; // (the accesses of their analyzed definitions are replaced, see `walk`)
	cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
		if(auto ce=cast(CompoundExp)e) if(ce in loweredInClosures) return ce.loweredFrom.copy(args); // (lowered again in the copy, see `walk`)
		if(cast(IndexExp)e||cast(SliceExp)e) if(auto i=componentOf.getPtr(e)){
			Expression id=mk!Identifier(e.loc,components[*i].name);
			if(auto l=offsetOf.getPtr(e)){ // (relative to the lower bound of the borrowed slice)
				Expression.CopyArgs dargs;
				Expression rel(Expression b){ return mk!NSubExp(b.loc,b.copy(dargs),(*l).copy(dargs)); }
				Expression r;
				auto elem=elementOf[e];
				if(auto ie=cast(IndexExp)elem) r=mk!IndexExp(e.loc,id,rel(ie.a));
				else{
					auto sl=cast(SliceExp)elem;
					r=mk!SliceExp(e.loc,id,rel(sl.l),rel(sl.r));
				}
				if(e.byRef) setDefLhsByRef(r); // (moved out or written back by a replacement, see `buildIndexReplacements`)
				r.implicitDup=e.implicitDup;
				return r;
			}
			id.implicitDup=e.implicitDup; // (e.g., `dup(x[i])` of `s&&=x[i]`, see `opAssignExpSemantic`, a copy of the borrowed component)
			return id;
		}
		if(auto we=cast(WithExp)e) if(we in flattened){
			auto r=mk!CompoundExp(we.loc,chain(we.trans.s,we.bdy.s,we.itrans.s).map!(s=>s.copy(args)).array);
			return cast(Expression)r;
		}
		return null;
	};
	auto nloop=loop.copy(cargs);
	bool remains=false;
	visitWithClosures(nloop,(Expression x){ if(auto id=cast(Identifier)x) if(id.id in aggregates) remains=true; },false);
	if(remains) return fail();
	if(unsupported) return null;
	Expression[] borrows;
	foreach(c;components){
		Expression component=at(new Identifier(c.aggregate));
		foreach(x;c.path){
			Expression.CopyArgs dargs;
			if(auto ie=cast(IndexExp)x) component=at(new IndexExp(component,ie.a.copy(dargs)));
			else if(auto sl=cast(SliceExp)x) component=at(new SliceExp(component,sl.l.copy(dargs),sl.r.copy(dargs))); // (borrowed by the `with` statement as an index)
			else assert(0);
		}
		borrows~=at(new DefineExp(at(new Identifier(c.name)),component));
	}
	auto with_=at(new WithExp(at(new CompoundExp(borrows)),at(new CompoundExp([cast(Expression)nloop]))));
	auto lowered=at(new CompoundExp(checks.map!(c=>cast(Expression)at(new AssertExp(c))).array~cast(Expression)with_)); // (the checks of the accesses through slices, which the borrows do as well, before the loop)
	if(conditional){ // (only where the loop runs: otherwise, the borrowed slices may not be within the aggregates, and the loop does nothing)
		Expression.CopyArgs dargs;
		lowered=at(new CompoundExp([cast(Expression)at(new IteExp(runs.copy(dargs),lowered,null))]));
	}
	static if(language==silq) restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-component-borrowing→");
		stderr.writeln(lowered);
	}
	auto result=statementSemantic(lowered,sc,flags);
	if(result.isSemError()) sc.note("loop not yet supported by loop lowering pass",result.loc);
	return result;
}
static if(language==silq)
// (a loop that takes components of lifted variables only for the transformations of `with` statements, whose inverses give
// them back, e.g., `x[1]` for `x:=[dup(z),dup(w)]; for i in 0..3 { with{ t:=x[1]; }do{ if t { y:=H(y); } } }`, is lowered with
// copies of these components, here `with{ t:=dup(x[1]); }do{ … }`: as the loop does not change such a variable, the code after
// it can still forget it)
private Expression copyBorrowedComponents(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags){
	import ast.reverse:borrowsComponents,flatten;
	if(loopContainsReturn(loop)) return null;
	IdMapSX!(WithExp,WithExp) borrows;
	visitStm(loop.bdy,(Expression x){ if(auto we=cast(WithExp)x) if(auto inner=borrowsComponents(we)) borrows[we]=inner; });
	if(!borrows.length) return null;
	auto carried=state.prevStateSnapshot.loopParams(loop.bdy.blscope_,null,false,null);
	SetX!Declaration loopState;
	foreach(p;carried[0]~carried[1]) loopState.insert(p[1]);
	SetX!Id lifted; // (as for `sliceLoop`)
	foreach(p;carried[0]){
		auto dep=state.prevStateSnapshot.dependencyOf(p[1]);
		if(!dep.isTop&&!dependsTransitivelyOnLoopState(state,sc,loopState,p[1],dep)) lifted.insert(p[1].name.id);
	}
	static Identifier aggregate(Expression e){
		e=unwrap(e);
		if(auto idx=cast(IndexExp)e) return aggregate(idx.e);
		if(auto sl=cast(SliceExp)e) return aggregate(sl.e);
		return cast(Identifier)e;
	}
	static Expression read(Expression e){ // (of the component `e`, not analyzed)
		e=unwrap(e);
		Expression r=null;
		if(auto idx=cast(IndexExp)e) r=new IndexExp(read(idx.e),idx.a.copy());
		else if(auto sl=cast(SliceExp)e) r=new SliceExp(read(sl.e),sl.l.copy(),sl.r.copy());
		else r=new Identifier(varName(cast(Identifier)e));
		r.loc=e.loc;
		return r;
	}
	bool copied(WithExp we){
		return we in borrows&&we.trans.s.all!((s){
			auto de=cast(DefineExp)s;
			auto component=de&&cast(Identifier)de.e1?aggregate(de.e2):null;
			return component&&(varName(component) in lifted||de.e2.type&&de.e2.type.isClassical());
		});
	}
	bool found=false;
	foreach(we,_;borrows) found|=copied(we);
	if(!found) return null;
	auto loc=loop.loc;
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
		auto we=cast(WithExp)e;
		if(!we||!copied(we)) return null;
		auto inner=borrows[we];
		Expression[] r;
		foreach(s;flatten(we.bdy.s)){
			if(s !is inner){ r~=s.copy(args); continue; }
			Expression.CopyArgs targs;
			targs.mapExp=(Expression x,ref Expression.CopyArgs _){
				auto id=cast(Identifier)x;
				if(!id) return null;
				foreach(d;we.trans.s){
					auto de=cast(DefineExp)d;
					if(varName(id)!=varName(cast(Identifier)de.e1)) continue;
					Expression c=mk!CallExp(id.loc,getDup(id.loc,sc),read(de.e2),false,false);
					return c;
				}
				return null;
			};
			r~=mk!WithExp(inner.loc,cast(CompoundExp)inner.trans.copy(targs),cast(CompoundExp)inner.bdy.copy(args));
		}
		return cast(Expression)mk!CompoundExp(we.loc,r);
	};
	auto lowered=mk!CompoundExp(loc,[cast(Expression)loop.copy(cargs)]);
	restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-component-copies→");
		stderr.writeln(lowered);
	}
	sc.loopContinuation.passOn(loop,lowered.s[0]);
	return statementSemantic(lowered,sc,flags);
}
static if(language==silq)
private SetX!Id liftedByLoop(T)(T loop,FixedPointIterState state,Scope sc){ // (the variables that the loop changes whose values can be computed again, as for `sliceLoop`)
	SetX!Id r;
	auto carried=state.prevStateSnapshot.loopParams(loop.bdy.blscope_,null,false,null);
	SetX!Declaration loopState;
	foreach(p;carried[0]~carried[1]) loopState.insert(p[1]);
	foreach(p;carried[0]){
		auto dep=state.prevStateSnapshot.dependencyOf(p[1]);
		if(!dep.isTop&&!dependsTransitivelyOnLoopState(state,sc,loopState,p[1],dep)) r.insert(p[1].name.id);
	}
	return r;
}
// (a loop that reads classical parts of quantum variables that it does not change, e.g., `c+=a.length;`, is lowered with classical
// variables for these parts, here `n:=a.length;` before the loop and `c+=n;`: otherwise, the variables that the function of the loop
// computes would depend on the quantum ones, and the code after the loop could not forget them once the others are consumed)
static if(language==silq)
private Expression withPartsBefore(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags){
	if(loopContainsReturn(loop)) return null;
	bool within(Scope s){
		if(!s) return true;
		if(loop.bdy.blscope_&&s.isNestedIn(loop.bdy.blscope_)) return true;
		static if(is(T==DoWhileExp)){
			if(loop.exitScope&&s.isNestedIn(loop.exitScope)) return true;
			if(loop.reset&&loop.reset.blscope_&&s.isNestedIn(loop.reset.blscope_)) return true;
		}
		return false;
	}
	SetX!Id changed; // (that the loop changes)
	foreach(ps;state.prevStateSnapshot.loopParams(loop.bdy.blscope_,null,false,null)[0..2]) foreach(p;ps) changed.insert(p[1].name.id);
	ClassicalPart part(Expression e){ // (of a variable that the loop does not change)
		auto r=classicalPart(e);
		auto id=r.base;
		if(id&&(!id.meaning||!id.meaning.name||id.meaning.isToplevelDeclaration()||varName(id) in changed||within(id.meaning.canonicalSource.scope_))) r.base=null;
		return r;
	}
	ClassicalPart[] parts;
	Id[] names; // (of their variables)
	void collect(Expression e){
		visitStmSkip(e,(Expression x){
			auto p=part(x);
			if(!p.base) return true;
			if(!parts.any!(q=>q.name==p.name)) parts~=p;
			return false;
		});
	}
	collect(loop.bdy);
	static if(is(T==WhileExp)||is(T==DoWhileExp)) collect(loop.cond);
	static if(is(T==DoWhileExp)) collect(loop.reset);
	if(!parts.length||!liftedByLoop(loop,state,sc).length) return null;
	auto loc=loop.loc;
	Expression[] stms;
	foreach(p;parts){
		names~=freshName();
		stms~=mk!DefineExp(loc,mk!Identifier(loc,names[$-1]),p.read(loc));
	}
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
		auto p=part(e);
		return p.base?cast(Expression)mk!Identifier(e.loc,names[parts.countUntil!(q=>q.name==p.name)]):null;
	};
	auto lowered=mk!CompoundExp(loc,stms~cast(Expression)loop.copy(cargs));
	restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-classical-parts→");
		stderr.writeln(lowered);
	}
	sc.loopContinuation.passOn(loop,lowered.s[$-1]);
	return statementSemantic(lowered,sc,flags);
}
// (the transformations of `with` statements in a loop read classical values that the code computes from quantum variables from
// variables that are defined before the statements, e.g., `{ n:=size(xs[0]); with { m:=dup(n); } do { c+=m; } }` for
// `with { m:=size(xs[0]); } do { c+=m; }`: `sliceLoop` can then give these values to the code that computes `c` again)
static if(language==silq)
private Expression withTransformationValuesBefore(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags){
	if(loopContainsReturn(loop)) return null;
	static bool readsQuantum(Expression e){ // (a variable that code can consume)
		bool r=false;
		visitStm(e,(Expression x){
			auto id=cast(Identifier)x;
			if(!id||!id.meaning||cast(FunctionDef)id.meaning||!id.type||id.type.isClassical()||cast(FunTy)id.type) return;
			auto vd=cast(VarDecl)id.meaning.canonicalSource;
			if(vd&&!vd.isConst) r=true;
		});
		return r;
	}
	static bool isClassicalValue(Expression e){ return e.type&&e.type.isClassical()&&!cast(FunTy)e.type&&!isTypeTy(e.type)&&e.isQfree(); }
	static bool isValue(Expression e){ // (that `sliceLoop` cannot record on its own in a transformation)
		if(!isClassicalValue(e)) return false;
		bool r=false;
		visitStmSkip(e,(Expression x){
			if(r||classicalPart(x).base) return false;
			if((cast(CallExp)x||cast(FieldExp)x||cast(IndexExp)x||cast(SliceExp)x)&&!x.byRef&&isClassicalValue(x)&&readsQuantum(x)) r=true;
			return !r;
		});
		return r;
	}
	IdMapSX!(WithExp,Q!(Expression,Id)[]) values;
	visitStm(loop.bdy,(Expression s){
		auto we=cast(WithExp)s;
		if(!we||we.isIndices) return;
		SetX!Id defined; // (that the earlier statements of the transformation define, change or consume)
		foreach(t;we.trans.s){
			if(auto de=cast(DefineExp)t) visitStmSkip(de.e2,(Expression x){
				if(!isValue(x)) return !cast(LambdaExp)x&&!cast(FunctionDef)x&&!cast(IteExp)x&&!cast(LetExp)x&&!cast(ALogicExp)x; // (not a part that is not evaluated on every path, or that can mention local variables)
				bool available=true;
				visitStm(x,(Expression y){ if(auto id=cast(Identifier)y) if(varName(id) in defined||!id.constLookup&&!id.implicitDup) available=false; });
				if(available) values[we]=values.get(we,[])~q(x,freshName());
				return false;
			});
			auto de=cast(DefineExp)t;
			static bool isPattern(Expression e){
				if(auto tpl=cast(TupleExp)e) return tpl.e.all!isPattern;
				return !!cast(Identifier)e;
			}
			auto simple=de&&isPattern(de.e1);
			visitStm(t,(Expression y){ if(auto id=cast(Identifier)y) if(!simple||!id.constLookup&&!id.implicitDup) defined.insert(varName(id)); }); // (e.g., also `xs` for `xs[0]~=[0:𝔹];`)
		}
	});
	if(!values.length||!liftedByLoop(loop,state,sc).length) return null;
	auto loc=loop.loc;
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
		auto we=cast(WithExp)e;
		if(!we||we !in values) return null;
		auto own=values[we];
		Expression.CopyArgs targs;
		targs.mapExp=(Expression x,ref Expression.CopyArgs _){
			foreach(v;own) if(v[0] is x) return cast(Expression)mk!CallExp(x.loc,getDup(x.loc,sc),mk!Identifier(x.loc,v[1]),false,false);
			return null;
		};
		Expression[] r;
		foreach(v;own) r~=mk!DefineExp(v[0].loc,mk!Identifier(v[0].loc,v[1]),v[0].copy());
		r~=mk!WithExp(we.loc,cast(CompoundExp)we.trans.copy(targs),cast(CompoundExp)we.bdy.copy(args));
		return cast(Expression)mk!CompoundExp(we.loc,r);
	};
	auto lowered=mk!CompoundExp(loc,[cast(Expression)loop.copy(cargs)]);
	restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-transformation-values→");
		stderr.writeln(lowered);
	}
	sc.loopContinuation.passOn(loop,lowered.s[0]);
	return statementSemantic(lowered,sc,flags);
}
static if(language==silq){
private SetX!Id liftedExits(DoWhileExp loop,Scope sc){ // (the quantum definitions of the body that are available after the loop with their dependencies, so that they can be forgotten there)
	SetX!Id r;
	foreach(d;loop.exitScope.mergedVars){
		auto decl=d.mergedInto;
		if(!decl||!decl.name) continue;
		auto type=typeForDecl(decl);
		if(!type||type.isClassical()||!sc.canSplit(decl)||!sc.dependencyTracked(decl)||sc.getDependency(decl).isTop) continue;
		r.insert(decl.name.id);
	}
	return r;
}
private bool usesAfterLoop(Expression loop,Scope sc,ref SetX!Id names){ // (`names`: those that the code after the loop mentions, if it is known; the loop does not have to provide the other variables of its body)
	void mention(Expression s){ walkIdentifiers(s,(Identifier id){ names.insert(id.id); }); }
	if(sc.loopContinuation.offersEnding(loop)){ // (the rest of a block that returns)
		foreach(s;sc.loopContinuation.stms) mention(s);
		return true;
	}
	if(!sc.returnInBodyBlocks()) return false;
	for(Scope s=sc;s&&!cast(FunctionScope)s;s=s.parentScope()){
		if(auto bs=cast(BlockScope)s) if(bs.isLoopBody||bs.isLoopReset) return false;
		foreach(p;s.positions) foreach(x;p[0].s[p[1]+1..$]) mention(x);
	}
	return true;
}
// (a `do`-`while` loop whose body forgets the closures that the code after the loop does not use, after their last uses:
// neither the function of the lowered loop nor its slices can return closures that capture quantum values)
private Expression withForgottenClosures(DoWhileExp loop,FixedPointIterState state,Scope sc,ref StmFlags flags){
	if(!loop.exitScope) return null;
	bool mentions(Expression e,Id v){ bool r=false; if(e) walkIdentifiers(e,(Identifier id){ r|=id.id==v; }); return r; }
	bool existsBefore(Id v){ // (e.g., `g` for `g:=λ(const x:𝔹)lifted⇒dup(x); do{ g=λ(const x:𝔹)lifted⇒x⊕a; … }while …`)
		auto d=state.origStateSnapshot.entry(v,false);
		if(!d) if(auto psc=sc.parentScope()) d=psc.lookup(mk!Identifier(loop.loc,v),false,true,Lookup.probing,null);
		return d&&!cast(DeadDecl)d;
	}
	Id[] unused;
	foreach(d;loop.exitScope.mergedVars){
		auto decl=d.mergedInto;
		if(!decl||!decl.name||existsBefore(decl.name.id)) continue;
		auto type=typeForDecl(decl);
		if(!type||type.isClassical()||!sc.canSplit(decl)||!sc.dependencyTracked(decl)||sc.getDependency(decl).isTop) continue;
		if(cast(FunTy)unfoldTypeVariables(type)) unused~=decl.name.id;
	}
	if(!unused.length) return null;
	SetX!Id usedAfter;
	if(!usesAfterLoop(loop,sc,usedAfter)) return null;
	unused=unused.filter!(v=>v !in usedAfter).array;
	bool found=false;
	void forget(DoWhileExp loop,Id v){
		if(mentions(loop.cond,v)||mentions(loop.reset,v)) return;
		auto s=flattenStatementBlocks(loop.bdy.s);
		auto uses=iota(s.length).filter!(i=>mentions(s[i],v)).array;
		if(!uses.length||cast(ForgetExp)s[uses[$-1]]) return;
		if(uses.length==1) if(auto inner=cast(DoWhileExp)s[uses[0]]) return forget(inner,v); // (defined by its body)
		auto loc=s[uses[$-1]].loc;
		loop.bdy.s=s[0..uses[$-1]+1]~mk!ForgetExp(loc,mk!Identifier(loc,v),null)~s[uses[$-1]+1..$];
		found=true;
	}
	auto copy=loop.copy();
	foreach(v;unused) forget(copy,v);
	if(!found) return null;
	auto lowered=mk!CompoundExp(loop.loc,[cast(Expression)copy]);
	restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-forgotten-closures→");
		stderr.writeln(lowered);
	}
	sc.loopContinuation.passOn(loop,copy);
	return statementSemantic(lowered,sc,flags);
}
}
static if(language==silq){
bool assignsSeparately(AssignExp ae,scope bool delegate(Id) carriesQuantum=null){ // (an analyzed assignment to quantum and classical variables, which `separateAssignments` splits up; `carriesQuantum`: whether a variable is quantum at the start of the iterations of the loop around it)
	auto tpl=cast(TupleExp)unwrap(ae.e1);
	if(!tpl||ae.loopExit||!tpl.e.all!(x=>!!cast(Identifier)unwrap(x))) return false;
	SetX!int kinds; // (whether the versions of a variable before and after the assignment are classical)
	foreach(r;ae.replacements) if(r.new_){
		static bool isClassical(Declaration d){ auto type=d?typeForDecl(d):null; return !type||type.isClassical(); }
		kinds.insert(2*isClassical(r.previous)+isClassical(r.new_)+(carriesQuantum&&r.new_.name&&carriesQuantum(r.new_.name.id)?4:0));
	}
	return kinds.length>1||2 in kinds&&tpl.e.length>1; // (e.g., a quantum variable can also become classical, as `y` for `(y,k)=(0,k+1);`, or classical ones quantum)
}
private bool assignsSeveral(AssignExp ae){ // (an analyzed assignment to several quantum variables or to components of them)
	auto tpl=cast(TupleExp)unwrap(ae.e1);
	if(!tpl||ae.loopExit||!tpl.e.all!(x=>!!cast(Identifier)unwrap(x))) return false;
	return ae.replacements.count!((r){ auto type=r.new_?typeForDecl(r.new_):null; return type&&!type.isClassical(); })>1;
}
Expression[] separateAssignments(AssignExp ae,Expression[] targets,Expression value){ // (e.g., `(t,u):=(dup(x),k+1); y=t; k=u;` for `(y,k)=(dup(x),k+1);`, with copies of its parts)
	auto values=targets.map!(x=>freshName()).array;
	Identifier moved(Id n){ auto id=mk!Identifier(ae.loc,n); id.moved=true; return id; } // (the temporaries are not available after a `do`-`while` loop)
	if(auto id=cast(Identifier)unwrap(value)) if(auto from=cast(Identifier)unwrap(ae.e2)) if(from.type&&!from.implicitDup) id.moved=true;
	auto r=[cast(Expression)mk!DefineExp(ae.loc,mk!TupleExp(ae.loc,values.map!(delegate Expression(n)=>mk!Identifier(ae.loc,n)).array),value)];
	foreach(i,x;targets) r~=mk!AssignExp(ae.loc,x,moved(values[i]));
	return r;
}
// (the loop with separate assignments to its quantum and classical variables: the quantum ones do not depend on the classical ones;
// `all`: also to its quantum variables, for the loops that recompute some of them)
private Expression withSeparateAssignments(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags,bool all=false){
	SetX!Id carried; // (the variables that are quantum at the start of the iterations, e.g., `t` for `t:=dup(x); for i in 0..n { (t,k)=(0,k+1); … }`)
	static if(is(typeof(loop.bdy)==CompoundExp)) if(loop.bdy.blscope_) foreach(d;loop.bdy.blscope_.splitVars) if(d.name) if(auto type=typeForDecl(d)) if(!type.isClassical()) carried.insert(d.name.id);
	bool separates(AssignExp ae){ return assignsSeparately(ae,(Id n)=>!!(n in carried))||all&&assignsSeveral(ae); }
	bool found=false;
	visitStm(loop,(Expression x){ if(auto ae=cast(AssignExp)x) found|=separates(ae); });
	SetX!Expression definitions; // (of components of several variables that do not depend on each other, e.g., `(x[0],y[1]):=(H(x[0]),X(y[1]));`)
	void collect(WithExp we){
		SetX!Id aggregates;
		Expression s=we;
		for(;;){
			if(auto ce=cast(CompoundExp)s){
				if(ce.s.length!=1) return;
				s=ce.s[0];
			}else if(auto iwe=cast(WithExp)s){
				if(!iwe.isIndices) return;
				foreach(st;iwe.trans.s) if(auto de=cast(DefineExp)st) if(auto id=cast(Identifier)componentRoot(unwrap(de.e2))) aggregates.insert(varName(id));
				s=iwe.bdy;
			}else break;
		}
		auto de=cast(DefineExp)s;
		auto ls=de?cast(TupleExp)unwrap(de.e1):null,rs=de?cast(TupleExp)unwrap(de.e2):null;
		if(!ls||!rs||ls.e.length!=rs.e.length||ls.e.length<2||!ls.e.all!(l=>!!cast(Identifier)unwrap(l))) return;
		auto names=ls.e.map!(l=>varName(cast(Identifier)unwrap(l))).array;
		foreach(i,r;rs.e){
			bool independent=true;
			walkIdentifiers(r,(Identifier id){ if(varName(id) in aggregates||iota(names.length).any!(j=>j!=i&&names[j]==varName(id))) independent=false; });
			if(!independent) return;
		}
		if(all||rs.e.any!(r=>r.type&&r.type.isClassical())&&!rs.e.all!(r=>r.type&&r.type.isClassical())) definitions.insert(de);
	}
	visitStm(loop,(Expression x){ if(auto we=cast(WithExp)x) if(we.isIndices) collect(we); });
	if(!found&&!definitions.length) return null;
	Expression.CopyArgs cargs;
	SetX!Expression separated;
	cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
		if(e in definitions){
			auto de=cast(DefineExp)e;
			auto ls=cast(TupleExp)unwrap(de.e1),rs=cast(TupleExp)unwrap(de.e2);
			auto r=cast(Expression)mk!CompoundExp(de.loc,iota(ls.e.length).map!(i=>cast(Expression)mk!DefineExp(de.loc,ls.e[i].copy(args),rs.e[i].copy(args))).array);
			separated.insert(r);
			return r;
		}
		auto ae=cast(AssignExp)e;
		if(!ae||!separates(ae)) return null;
		auto targets=(cast(TupleExp)unwrap(ae.e1)).e.map!(x=>x.copy(args)).array;
		auto r=cast(Expression)mk!CompoundExp(ae.loc,separateAssignments(ae,targets,ae.e2.copy(args)));
		separated.insert(r);
		return r;
	};
	auto lowered=mk!CompoundExp(loop.loc,[cast(Expression)loop.copy(cargs)]);
	Expression[] unnested(Expression x){ // (the other variables that are assigned together with components follow the replacement of those, e.g., `k` for `(x[0],k)=(dup(y),k+1);`)
		if(x in separated) return (cast(CompoundExp)x).s;
		if(auto ce=cast(CompoundExp)x) if(ce.s.length==1){
			auto parts=unnested(ce.s[0]);
			return parts.length==1?[x]:parts;
		}
		auto we=cast(WithExp)x;
		if(!we||!we.isIndices||we.bdy.s.length!=1) return [x];
		auto parts=unnested(we.bdy.s[0]);
		if(parts.length<2) return [x];
		auto values=cast(DefineExp)parts[0];
		if(values&&!cast(TupleExp)unwrap(values.e1)) values=null; // (separate definitions)
		if(values&&!cast(Identifier)unwrap(values.e2)) return [x];
		SetX!Id components;
		foreach(st;we.trans.s) if(auto de=cast(DefineExp)st) if(auto id=cast(Identifier)unwrap(de.e1)) components.insert(id.id);
		Expression[] inside,after;
		foreach(y;parts[values?1:0..$]){
			auto ae=cast(AssignExp)y;
			auto de=cast(DefineExp)y;
			auto id=ae||de?cast(Identifier)unwrap(ae?ae.e1:de.e1):null;
			if(id&&id.id in components) inside~=y;
			else after~=y;
		}
		we.bdy.s=inside;
		return (values?[cast(Expression)values]:[])~cast(Expression)we~after;
	}
	CompoundExp[] blocks;
	visitStm(lowered,(Expression x){ if(auto ce=cast(CompoundExp)x) if(x !in separated) blocks~=ce; });
	foreach(b;blocks) b.s=b.s.map!unnested.join;
	restoreShadowedMeanings(lowered,loop,state,sc);
	auto before=sc.rnsymtab.dup;
	scope(success) linkLoweredVariables(sc,before);
	restoreBeforeLoop(loop,state,sc);
	static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
		import util.io:stderr;
		stderr.writeln(loop);
		stderr.writeln("-separate-assignments→");
		stderr.writeln(lowered);
	}
	sc.loopContinuation.passOn(loop,lowered.s[0]);
	return statementSemantic(lowered,sc,flags);
}
}
private bool isLetBody(Scope sc){ // (the statements of a `let` expression, whose value follows them)
	auto bs=cast(BlockScope)sc;
	return bs&&bs.isLetBody;
}
Expression lowerLoop(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags,scope Declaration[] constForgets)in{
	assert(loop.isSemCompleted());
}do{
	static if(language==silq){ // (the code after a loop that does not exit normally is dropped, see `restoreBeforeLoop`; not in the body of a `let` expression, whose value comes after it, see `lowerLoopImpl`)
		auto restriction=sc.loopContinuation.restriction,resetConst=sc.loopContinuation.resetConst;
		if(auto stms=isEmpty(loop)&&!isLetBody(sc)?sc.loopContinuation.take(loop):null)
			state.unreachable=new UnreachableCode(stms,constForgets.dup,restriction,resetConst,flags);
	}
	auto firstFresh=freshNameCount();
	static if(language==silq){
		import ast.semantic_:loweringDepth,refreshAcrossLoop;
		refreshAcrossLoop(loop,sc);
		loweringDepth++;
		scope(exit) loweringDepth--;
	}
	auto r=lowerLoopImpl(loop,state,sc,flags);
	if(!isEmpty(loop)) dropLoweringTemporaries(r,sc,flags,firstFresh,freshNameCount());
	static if(language==silq){
		if(auto ce=cast(CompoundExp)r){
			ce.lowersLoop=true;
			if(!loopContainsReturn(loop)&&!sc.loopContinuation.used) ce.loweredFrom=loop; // (e.g., reversed as the loop; not with the code after it, see `lowerLoopImpl`)
		}
		if(auto u=state.unreachable){
			assert(u.analyzed);
			if(auto fd=u.widenedReturnType?sc.getFunction():null){ // (see `restoreBeforeLoop`)
				if(auto nret=joinTypes(fd.ret,u.widenedReturnType)) if(nret!=fd.ret){
					fd.ret=nret;
					fd.ftype=null;
					setFtype(fd,true);
				}
			}
			sc.loopContinuation.used=true; // (after analyzing `r`)
			flags|=u.flags;
			if(u.error) r.setSemForceError(); // (as for the block)
		}
		if(r.isSemError()&&isEmpty(loop)) r.type=bottom; // (the lowered loop does not exit normally either, also if its analysis fails, e.g., for a variable that the code after the loop marks as erroneous)
	}
	return r;
}
// (the classical temporaries that the lowered code of a loop defines in the scope of the loop, e.g., the bounds of a `for`
// loop: the code after the loop does not mention them, and in a long scope with many loops, they would accumulate in its
// table, which the analysis of each loop visits)
private void dropLoweringTemporaries(Expression r,Scope sc,ref StmFlags flags,int firstFresh,int endFresh){
	auto ce=cast(CompoundExp)r;
	if(!ce||ce.isSemError()) return;
	foreach(k;firstFresh..endFresh){
		auto id=Id.intern(text("__tmp",k));
		auto d=sc.rnsymtab.get(id,null);
		if(!d||d.scope_ !is sc) continue;
		if(auto vd=cast(VarDecl)d){
			if(!vd.vtype||!vd.vtype.isClassical()||vd.isSemError()||typeConstBlocked(vd,sc)) continue;
			if(sc.lastUses.canForget(vd,true,false)) sc.lastUses.forget(vd,false); // (at its last use, as at the end of the scope, see `Scope.canForgetAppend`)
			else{ // (after the lowered loop, as `forgetTransLocals` does at the end of an inverse)
				auto v=mk!Identifier(ce.loc,id);
				auto fe=mk!ForgetExp(ce.loc,v,null);
				ce.s~=statementSemantic(fe,sc,flags);
				propErr(ce.s[$-1],ce);
			}
			d=sc.rnsymtab.get(id,null); // (the marker of the consumption)
		}
		if(cast(DeadDecl)d&&d.scope_ is sc) sc.symtabRemove(d);
	}
}
static if(language==silq)
final class UnreachableCode{
	Expression[] stms;
	Declaration[] constForgets;
	Annotation restriction;
	bool resetConst;
	StmFlags flags;
	bool analyzed=false,error=false;
	Expression widenedReturnType; // (that the code gave the function, after the analysis of the lowered loop, see `restoreBeforeLoop`)
	this(Expression[] stms,Declaration[] constForgets,Annotation restriction,bool resetConst,StmFlags flags){
		this.stms=stms;
		this.constForgets=constForgets;
		this.restriction=restriction;
		this.resetConst=resetConst;
		this.flags=flags;
	}
}
// (before the analysis of a lowered loop: the code after a loop that does not exit normally, which the lowering drops, is
// analyzed first, in the state after the loop, as without the lowering, e.g., for its errors and the return type)
private void restoreBeforeLoop(Expression loop,ref FixedPointIterState state,Scope sc){
	static if(language==silq) if(auto u=state.unreachable) if(!u.analyzed){
		u.analyzed=true;
		anchorLoopConstForgets(sc,loop,u.constForgets,state.loopScope,state.forgetScope);
		auto fd=sc.getFunction();
		auto ret=fd?fd.ret:null,ftype=fd?fd.ftype:null;
		u.error=unreachableSemantic(u.stms,loop,sc,u.flags,u.restriction,u.resetConst).isSemError();
		if(ret&&fd.ret!=ret){ // (the lowered loop has the return type of the analysis of the loop, e.g., for the type of a recursive call: the code after the loop widens it after that, see `lowerLoop`)
			u.widenedReturnType=fd.ret;
			fd.ret=ret;
			fd.ftype=ftype;
		}
	}
	static if(language==silq) if(isEmpty(loop)) if(auto bs=cast(BlockScope)sc) if(bs.isBranch&&!bs.loweredLoopEnd) bs.loweredLoopEnd=new AbortingBranchEnd(bs); // (the lowering passes the variables that the loop carries to a function that does not return and drops the code after it, see `abortingBranchEnd`)
	sc.restoreStateSnapshot(state.origStateSnapshot);
}
private bool callsNonQfree(T)(T loop){ // (whether the function of the lowering of `loop` is not `qfree`, see `lowerLoopImpl`)
	bool r=false;
	void check(Expression e){ visitStm(e,(Expression x){ if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) if(!ft.isSquare&&ft.annotation<Annotation.qfree) r=true; }); }
	check(loop.bdy);
	static if(is(T==WhileExp)) check(loop.cond);
	static if(language==silq) static if(is(T==DoWhileExp)){
		check(loop.cond);
		check(loop.reset);
	}
	return r;
}
private bool callsNonMfree(T)(T loop){ // (whether `loop` cannot be reversed, as it calls functions that are not `mfree`, e.g., `measure`)
	bool r=false;
	visitStm(loop,(Expression x){ if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) if(!ft.isSquare&&ft.annotation<Annotation.mfree) r=true; });
	return r;
}
private Expression lowerLoopImpl(T)(T loop,FixedPointIterState state,Scope sc,ref StmFlags flags,bool keepLifted=false){ // (`keepLifted`: with the code after the loop, see below)
	static if(language==silq) enum isDoWhile=is(T==DoWhileExp);
	else enum isDoWhile=false;
	static if(language==silq) bool singleIteration=definitelyReturns(loop.bdy); // (the body does not complete an iteration, also where it returns: the variables keep their known values, as for the analysis of the loop, e.g., `x` in `x:=vector(m,0:𝔹); while k<1 { …; m+=2; x:=vector(m,0:𝔹); …; return x; }`, which is forgotten before `m+=2`, but not as a parameter of a recursive function)
	else enum singleIteration=false;
	if(!keepLifted){
		static if(language==silq) if(auto r=borrowAccessedComponents(loop,state,sc,flags)) return r;
		if(!singleIteration){
			static if(language==silq) if(auto r=copyBorrowedComponents(loop,state,sc,flags)) return r;
			static if(language==silq) if(auto r=withPartsBefore(loop,state,sc,flags)) return r;
			static if(language==silq) if(auto r=withTransformationValuesBefore(loop,state,sc,flags)) return r;
			static if(isDoWhile) if(auto r=withForgottenClosures(loop,state,sc,flags)) return r;
			static if(language==silq) if(auto r=withSeparateAssignments(loop,state,sc,flags)) return r;
			bool lowersPrecisely;
			if(auto r=sliceLoop(loop,state,sc,flags,lowersPrecisely)) return r;
			static if(!isDoWhile) if(!lowersPrecisely) if(auto r=splitLoop(loop,state,sc,flags)) return r;
			static if(language==silq) if(!lowersPrecisely&&state.liftedUnsliced.length) if(auto r=withSeparateAssignments(loop,state,sc,flags,true)) return r; // (the slices of a variable can then omit the assignments to others)
		}
	}
	enum returnOnlyMoved=false; // (experimental)
	enum separateConstParams=true; // (necessary inside a `with` transformation)
	SetX!Declaration accessedDecls;
	if(separateConstParams){
		void collectAccesses(Expression e){
			if(!e) return;
			foreach(sub;e.subexpressions){
				if(auto id=cast(Identifier)sub)
					if(id.meaning) accessedDecls.insert(id.meaning.canonicalSource);
			}
		}
		collectAccesses(loop.bdy);
		static if(is(T==WhileExp)||isDoWhile) collectAccesses(loop.cond);
		static if(isDoWhile) collectAccesses(loop.reset);
	}
	SetX!Id namesInLoop; // names occurring in the loop (also those of the declarations they refer to, e.g., parameters of the function of an enclosing loop)
	void collectNames(Expression e){
		visitStm(e,(Expression x){ if(auto id=cast(Identifier)x){ namesInLoop.insert(id.id); namesInLoop.insert(varName(id)); } });
	}
	collectNames(loop.bdy);
	static if(is(T==WhileExp)||isDoWhile) collectNames(loop.cond);
	static if(isDoWhile) collectNames(loop.reset);
	// continuation-passing lowering for loops with early returns:
	// the statements after the loop (which end in a `return`) become the base case of the recursion
	Expression[] continuation=null;
	static if(language==silq) if(!isEmpty(loop)&&loopContainsReturn(loop)&&!singleIteration) continuation=sc.loopContinuation.take(loop,true); // (not after a loop that does not exit normally, e.g., `repeat 2 { return 1; }`, see `lowerLoop`, or one whose body does not complete an iteration, which is lowered as an `if` statement)
	static if(language==silq) if(keepLifted){
		continuation=sc.loopContinuation.takeEnding(loop); // (see below)
		assert(continuation.length);
	}
	// with a continuation, lifted loop-carried variables are threaded through the recursion as `const`
	// parameters, so that they are still lifted in the code after the loop and in join points in the body
	foreach(st;continuation){ // (the continuation becomes part of the recursive function)
		import ast.substitute:statementFreeVarsImpl;
		statementFreeVarsImpl(st,(Identifier y){ namesInLoop.insert(y.id); return 0; });
	}
	SetX!Id unchangedConst; // (variables that are only consumed by early returns, see `loopParams`)
	SetX!Id consumedAfter,otherwiseAfter,freed; // (variables that the continuation consumes, see `consumedNames`, and those that `loopParams` passes for that reason)
	foreach(st;continuation) consumedNames(st,consumedAfter,otherwiseAfter);
	SetX!Id consumedInLoop,otherwiseInLoop;
	consumedNames(loop.bdy,consumedInLoop,otherwiseInLoop);
	static if(isDoWhile) if(loop.reset) consumedNames(loop.reset,consumedInLoop,otherwiseInLoop);
	// (also the variables that the loop consumes on paths that do not continue it, where the types that mention them at its
	// start no longer do, e.g., `n` in `if c { forget(x); n=1; return n; }` with `x:𝔹^n`)
	auto otherwise=otherwiseAfter.dup;
	foreach(n;otherwiseInLoop) otherwise.insert(n);
	static if(isDoWhile) auto exitScope=loop.exitScope;
	else NestedScope exitScope=null;
	Declaration[] forgetBefore; // (see `loopParams`)
	// (without a continuation, the consumptions of a loop that no path continues, e.g., of `n` in `forget(x); n+=1;` in a
	// `do`-`while` loop whose reset returns: the function returns `n`)
	auto consumedOtherwise=continuation?&otherwise:loop.bdy.blscope_.diverges?&otherwiseInLoop:null;
	auto loopParams_=state.prevStateSnapshot.loopParams(loop.bdy.blscope_,state.dummyAnalysisRan&&!continuation?&state.mustBeConstFromDummies:null,separateConstParams,&accessedDecls,&namesInLoop,&unchangedConst,consumedOtherwise,&freed,&forgetBefore,exitScope);
	bool mentionsFreed(Expression t){ return t.freeIdentifiers.any!(id=>id.id in freed||id.meaning&&id.meaning.name&&id.meaning.name.id in freed); }
	bool freeable(Q!(Id,Declaration,Expression,bool) p,bool isConst){ // (see `entryCoercions`: `const` parameters that the function does not copy cannot be coerced)
		auto type=typeForDecl(p[1]);
		if(!type||!mentionsFreed(type)) return true;
		return (!isConst||p[3])&&!!weakenedExitType(type,freed);
	}
	if(freed.length&&(!loopParams_[0].all!(p=>freeable(p,true))||!loopParams_[1].all!(p=>freeable(p,false)))){
		freed=SetX!Id.init;
		forgetBefore=[];
		loopParams_=state.prevStateSnapshot.loopParams(loop.bdy.blscope_,state.dummyAnalysisRan&&!continuation?&state.mustBeConstFromDummies:null,separateConstParams,&accessedDecls,&namesInLoop,&unchangedConst,null,null,&forgetBefore,exitScope);
	}
	static if(language==silq){ // (the types of parameters cannot mention the length of another one, e.g., for `w:=vector(x.length,0:𝔹)` with an array `x`)
		import ast.semantic_:openBeforeDependents;
		bool readsLength(Expression type,Declaration d){
			return type&&type.subexpressions.any!((e){
				auto fe=cast(FieldExp)e;
				auto id=fe&&fe.f.name=="length"?cast(Identifier)fe.e:null;
				return id&&id.meaning&&id.meaning.canonicalSource is d.canonicalSource;
			});
		}
		foreach(p;chain(loopParams_[0],loopParams_[1])) if(cast(ArrayTy)typeForDecl(p[1])){
			auto dependents=chain(loopParams_[0],loopParams_[1]).filter!(o=>o[1] !is p[1]&&readsLength(typeForDecl(o[1]),p[1])).map!(o=>o[1]).array;
			if(dependents.length&&openBeforeDependents(p[1],dependents,sc)) break;
		}
	}
	auto constParams=loopParams_[0], movedParams=state.origStateSnapshot.orderedForConsumption(loopParams_[1]); // (consumed by the call in this order)
	if((continuation||isEmpty(loop))&&loop.bdy.blscope_){
		// (the variables that the body forgets when it starts and that the condition and the continuation do not mention are
		// not parameters, e.g., `x` in `repeat 1 { if c { return 0; } x:=…; return 1; }` after `measure(x)`: the function
		// cannot forget them when its body is not a branch, and the caller forgets them)
		SetX!Id dead,mentioned;
		foreach(d;loop.bdy.blscope_.forgottenVarsOnEntry) if(d.name) dead.insert(d.name.id);
		void mention(Expression e){ visitStm(e,(Expression x){ if(auto id=cast(Identifier)x) mentioned.insert(varName(id)); }); }
		foreach(st;continuation) mention(st);
		static if(is(T==WhileExp)||isDoWhile) mention(loop.cond);
		bool isDead(Q!(Id,Declaration,Expression,bool) p){ return p[1].name&&p[1].name.id in dead&&p[1].name.id !in mentioned; }
		if(dead.length){
			constParams=constParams.filter!(p=>!isDead(p)).array;
			movedParams=movedParams.filter!(p=>!isDead(p)).array;
		}
	}
	SetX!Id loopCaptures(){ // (the variables from before the loop that the function captures: they do not change in it, see `erpJoinPoint`)
		SetX!Id r;
		bool param(Q!(Id,Declaration,Expression,bool) p,Id n){ return p[1].name&&p[1].name.id==n; }
		void add(Id n){ if(state.prevStateSnapshot.typeOfName(n)&&!constParams.any!(p=>param(p,n))&&!movedParams.any!(p=>param(p,n))) r.insert(n); }
		foreach(n;namesInLoop) add(n);
		foreach(p;constParams~movedParams) if(auto t=p[1]?typeForDecl(p[1]):null) foreach(id;t.freeIdentifiers) add(varName(id)); // (e.g., witnesses that the types of the parameters mention)
		return r;
	}
	// (the plain forgets before returns of the classical variables that the function does not take as moved parameters, e.g.,
	// of `n` in `forget(x); forget(n);` with `x:𝔹^n` in the continuation, which it captures, are dropped: the caller forgets
	// them)
	SetX!Id dropped;
	void drop(Id n){
		if(n in otherwiseAfter||n in otherwiseInLoop||movedParams.any!(p=>p[1].name&&p[1].name.id==n)) return;
		auto type=state.prevStateSnapshot.typeOfName(n);
		if(type&&type.isClassical()) dropped.insert(n);
	}
	foreach(n;consumedAfter) drop(n);
	foreach(n;consumedInLoop) drop(n);
	if(dropped.length&&continuation){
		Expression.CopyArgs cargs;
		continuation=withoutForgets(continuation.map!(st=>st.copy(cargs)).array,dropped,true);
	}
	// (types of parameters cannot mention other parameters: the types that mention the parameters that `loopParams` adds
	// for consumptions are weakened, and the values are coerced back at the start of the function, for the `const`
	// parameters that it copies, the copies, see `constParamDef`)
	Expression[] entryCoercions;
	SetX!Id weakenedParams,convertedParams; // (`convertedParams`: the arguments are converted to the weakened types, see `weakeningAnnotation`)
	void weakenParam(ref Q!(Id,Declaration,Expression,bool) p){
		auto type=typeForDecl(p[1]);
		if(!type||!mentionsFreed(type)) return;
		auto w=weakenedExitType(type,freed);
		if(!w) return;
		weakenedParams.insert(p[0]);
		if(weakeningAnnotation(type,w)==TypeAnnotationType.conversion) convertedParams.insert(p[0]);
		Expression.CopyArgs cargs;
		auto use=mk!Identifier(p[1].loc,p[1].name.id);
		use.moved=true;
		auto coerced=mk!TypeAnnotationExp(p[1].loc,use,p[2].copy(cargs),TypeAnnotationType.coercion);
		auto def=new DefineExp(new Identifier(p[1].name.id),coerced);
		def.loc=def.e1.loc=p[1].loc;
		entryCoercions~=def;
		p[2]=w.copy(cargs);
	}
	if(freed.length){
		foreach(ref p;constParams) if(p[3]) weakenParam(p);
		foreach(ref p;movedParams) weakenParam(p);
	}
	// (the loop bounds are passed as `const` parameters as well)
	Q!(Id,Declaration,Expression,bool) boundParam(Identifier name,Expression type){
		auto decl=mk!VarDecl(name.loc,name.copy());
		decl.vtype=type;
		decl.sstate=SemState.completed;
		Expression.CopyArgs cargs;
		return q(name.id,cast(Declaration)decl,type.copy(cargs),false);
	}
	static if(is(T==ForExp)){
		Identifier rightName=null,stepName=null;
		if(auto range=loop.aggr.isRange){
			rightName=temporaryIdentifier(range.right.loc);
			constParams~=boundParam(rightName,range.right.type);
			if(range.step){
				stepName=temporaryIdentifier(range.step.loc);
				constParams~=boundParam(stepName,range.step.type);
			}
		}
	}else static if(is(T==RepeatExp)){
		auto numName=temporaryIdentifier(loop.num.loc);
		constParams~=boundParam(numName,loop.num.type);
	}
	static if(is(T==WhileExp)||isDoWhile){
		Q!(Id,Declaration,Expression,bool)[] loopParams=[];
	}else static if(is(T==ForExp)){
		auto loopVarId=loop.var.id;
		Expression loopVarType;
		Q!(Id,Declaration,Expression,bool)[] loopParams;
		if(auto range=loop.aggr.isRange){
			loopVarType=loop.aggr.elementType();
			assert(!!loopVarType);
			auto loopParamType=loopVarType;
			if(loopParamType is Bool(true)) loopParamType=ℕt(true);
			if(range.step){
				if(auto at=arithmeticType!false(loopParamType,range.step.type))
					loopParamType=at;
			}
			Declaration loopVarDecl=loop.loopVar;
			loopParams=[q(loopVarId,loopVarDecl,loopParamType,true)];
		}else{
			sc.error("aggregate type not yet supported by loop lowering pass",loop.aggr.loc);
			loop.setSemForceError();
			return loop;
		}
	}else static if(is(T==RepeatExp)){
		auto loopVarId=freshName();
		Expression loopVarType=ℕt(true);
		auto loopVarDeclName=mk!Identifier(loop.num.loc,loopVarId);
		auto loopVarDecl=mk!VarDecl(loop.num.loc,loopVarDeclName);
		loopVarDecl.vtype=loop.num.type;
		loopVarDecl.sstate=SemState.completed;
		auto loopParams=[q(loopVarId,cast(Declaration)loopVarDecl,loopVarType,true)];
	}else static assert(0);
	Expression.CopyArgs cargsDefault;
	//imported!"util.io".writeln(constParams,movedParams,nsbdy);
	Identifier[] ids(Q!(Id,Declaration,Expression,bool)[] prms,bool checkDefined){
		return prms.map!((p){
			auto id=mk!Identifier(p[1].loc,p[1].name.id);
			if(!checkDefined||!sc.canInsert(p[1].name.id)) return id;
			return null;
		}).filter!(id=>!!id).array;
	}
	auto fi=freshName();
	// (a value of an empty type is not computed, so a loop that uses a variable of an empty type is not reached: the function
	// only returns its parameters, and the variables of empty types, which only diverging paths change, are not parameters)
	bool unreached=!isDoWhile&&!isEmpty(loop)&&!loopContainsReturn(loop)&&chain(constParams,movedParams).any!(p=>isEmpty(p[2]));
	if(unreached){
		constParams=constParams.filter!(p=>!isEmpty(p[2])).array;
		movedParams=movedParams.filter!(p=>!isEmpty(p[2])).array;
	}
	auto allParams=loopParams~constParams~movedParams;
	auto loopConstParams=loopParams~constParams;
	auto constMovedParams=constParams~movedParams;
	static if(returnOnlyMoved){
		auto movedTpl=mk!TupleExp(loop.loc,cast(Expression[])ids(movedParams,true));
		auto returnTpl=movedTpl;
	}else{
		auto returnTpl=mk!TupleExp(loop.loc,cast(Expression[])ids(constMovedParams.filter!(p=>p[3]&&p[0] !in unchangedConst).array,true));
	}
	SetX!Id replayedParams; // (carried variables whose values at the exit are computed again after the loop instead of being returned)
	SetX!Id convertedCarried; // (names of carried variables that the body defines with a type that converts to the type of the parameter, see `strongerExits`)
	static if(isDoWhile){ // (the definitions of the body that are available after the loop are returned as well)
		SetX!Id boundWitnesses,carriedWitnesses; // (the values of the loop that the result packs into unions, whose witnesses the call declares under their names: witnesses of the body and variables that the loop carries, see `DefineExp.exitWitnesses`)
		MapX!(Id,Expression) exitTypeOf; // (the types in the body of the components of the result, see `DefineExp.exitTypes`)
		Q!(Identifier,Expression,Expression)[] exitLocals; // (name, type, type in the result of the function)
		SetX!Id paramNames,changed; // (`changed`: names of the values that the loop defines or changes)
		foreach(p;allParams) paramNames.insert(p[1].name.id);
		Q!(Id,Expression,DefineExp)[] replays; // (definitions of the body that are computed again after the loop, see `liftedExitDefinitions`)
		static if(language==silq) ExitSnapshot[] snapshots; // (copies of values that the body keeps for them, which the function returns)
		if(auto xsc=loop.exitScope){ // (no exit if the body returns)
			foreach(d;chain(xsc.mergedVars,loop.bdy.blscope_.mergedVars)) if(d.mergedInto.name) changed.insert(d.mergedInto.name.id);
			if(!continuation){
				SetX!Id movedNames;
				foreach(p;movedParams) movedNames.insert(p[1].name.id);
				replays=liftedExitDefinitions(loop,sc,paramNames,changed,&movedNames,false,null,&snapshots);
				foreach(r;replays) if(r[0] in movedNames) replayedParams.insert(r[0]);
				if(replayedParams.length) returnTpl.e=returnTpl.e.filter!(e=>!(cast(Identifier)e&&(cast(Identifier)e).id in replayedParams)).array;
			}
			static if(language==silq){
				SetX!Id usedAfter;
				auto unsliced=loop.noSplit?liftedExits(loop,sc):state.liftedUnsliced; // (the main loop of loop slicing also computes the lifted definitions that the recomputations do not define, e.g., `w` for `with { c:=dup(y); } do { w:=dup(c); … }`, whose value depends on a variable of the transformation)
				auto usesKnown=unsliced.length&&usesAfterLoop(loop,sc,usedAfter);
				if(usesKnown) foreach(r;replays) if(r[1]) walkIdentifiers(r[1],(Identifier id){ usedAfter.insert(varName(id)); }); // (computed again after the loop)
			}
			foreach(d;xsc.mergedVars){
				auto name=d.mergedInto.name;
				if(!name||name.id in paramNames||replays.canFind!(r=>r[0]==name.id)) continue;
				static if(language==silq) if(usesKnown&&name.id in unsliced&&name.id !in usedAfter) continue; // (the function forgets it, instead of returning it without its dependencies, see below)
				if(!d.derivedSequence.all!(x=>!x.scope_||x.scope_.isNestedIn(loop.bdy.blscope_))) continue; // (a variable from before the loop that the loop does not change, e.g., split into the body only to be forgotten by an early return)
				static if(language==silq) if(auto vd=cast(VarDecl)d.mergedInto) if(vd.isTemporary&&!isUnionWitness(vd)&&vd.vtype&&vd.vtype.isClassical()&&!xsc.mergedVars.any!((o){ auto t=typeForDecl(o.mergedInto); return t&&t.freeIdentifiers.any!(x=>x.meaning is vd); })&&!replays.any!(r=>r[1]&&r[1].freeIdentifiers.any!(x=>x.id==name.id))) continue; // (a classical temporary of a statement of the body, which the code after the loop does not mention, and which the copy of the body in the function declares under another name, e.g., the value of `(if c then j else j)` that `(if c then j else j)+=1` writes back)
				auto id=mk!Identifier(d.loc,name.id);
				auto type=typeForDecl(d.mergedInto);
				auto rtype=type?weakenedExitType(type,changed):null;
				exitLocals~=q(id,type,rtype?rtype:type);
			}
			static if(language==silq) foreach(x;snapshots) exitLocals~=q(mk!Identifier(loop.loc,x.name),x.type,x.type);
		}
		sort!((a,b)=>a[0].id.str<b[0].id.str)(exitLocals);
		Q!(Id,Expression,Expression)[] strongerExits; // (parameters that the body defines with a stronger type: name, type, type in the result of the function)
		static if(language==silq) Expression[] exitLengthDefs; // (definitions before the return at the exit of the lengths of vectors that are witnesses that merges of the body declare, which the function returns instead of the witnesses: the copy of the body in the function may not declare such a witness, where its analysis finds the lengths in the branches equal, e.g., `n₍₉₈₎` for `q:𝔹^n₍₉₈₎` after `if c { } else { q:=q:𝔹[]; }` in the recomputation of a sliced loop, where the decay in the second branch, for the update of a variable whose value the recomputation reads from the log, keeps the length of the first)
		if(auto xsc=loop.exitScope) foreach(d;xsc.mergedVars){
			auto name=d.mergedInto.name;
			if(!name||name.id in replayedParams) continue;
			auto p=chain(movedParams,constParams.filter!(p=>p[3])).find!(p=>p[1].name.id==name.id);
			if(p.empty) continue;
			auto type=typeForDecl(d.mergedInto),ptype=typeForDecl(p.front[1]);
			if(!type||!ptype||type==ptype) continue;
			static if(language==silq) if(type.subexpressions.any!(x=>!!cast(UnionTy)x)&&!type.freeIdentifiers.any!(id=>id.id in changed||id.meaning&&(id.meaning.name&&id.meaning.name.id in changed||id.meaning.scope_&&loop.bdy.blscope_&&id.meaning.scope_.isNestedIn(loop.bdy.blscope_)))) continue; // (the lengths of a value may not determine the witnesses of the union, e.g., of `⋃[n:!ℕ]. 𝔹^(n%3)`, which a coercion of the result would need)
			auto rtype=isSubtype(type,ptype)?ptype:joinTypes(type,ptype); // (the parameter type can be stronger, e.g., `do{ x+=1; }while c{ x=0:!𝔹; }`)
			if(rtype&&!typeExplicitConversion(rtype,type,TypeAnnotationType.coercion)) rtype=type; // (the result keeps a type that the parameter type cannot be coerced back to, e.g., `!𝔹` after `x:=measure(x)` for a parameter of type `𝔹`)
			if(!rtype) if(auto w=weakenedExitType(type,changed)) if(isSubtype(w,ptype)){ // (or the type of the next iteration, e.g., `!ℕ` for `!uint[n]`, see `weakenedExitType`)
				rtype=ptype;
				convertedCarried.insert(name.id);
			}
			if(rtype&&rtype!=type) strongerExits~=q(name.id,type,rtype);
		}
		static if(language==silq) if(!continuation&&!loopContainsReturn(loop)) if(auto xsc=loop.exitScope){ // (the values that the loop changes that the types in the result of the function mention, where a definition whose type is not coerced mentions them, see `coercibleExitType`, are witnesses of the body that are available after the loop, e.g., `n₍₂₆₎` for `g:𝟙 → !ℕ × 𝔹^n₍₂₆₎`, or classical variables that the loop carries, e.g., `n` for `g:𝟙 → 𝔹^n` after `n+=1` in the body: the result packs them into unions, whose witnesses the call declares under their names, see `defineLocals`)
			SetX!Id mentioned;
			void mention(Expression t){
				if(t) foreach(id;t.freeIdentifiers){
					auto n=id.meaning&&id.meaning.name?id.meaning.name.id:id.id;
					if(n in changed||movedParams.any!(p=>p[1].name.id==n)) mentioned.insert(n); // (also a variable that only the reset changes, which the result packs as well, see `FunctionDef.lowersLoop`)
				}
			}
			foreach(e;exitLocals) mention(e[2]);
			foreach(s;strongerExits) mention(s[2]);
			SetX!Id carried;
			bool bindable=mentioned.length!=0;
			foreach(w;mentioned){
				if(xsc.mergedVars.any!(d=>d.mergedInto&&d.mergedInto.name&&d.mergedInto.name.id==w&&isUnionWitness(d.mergedInto))&&exitLocals.any!(e=>e[0].id==w)) continue;
				if(movedParams.any!((p){ auto ty=typeForDecl(p[1]); return p[1].name.id==w&&ty&&ty.isClassical(); })&&w !in replayedParams&&w !in convertedCarried&&!strongerExits.any!(s=>s[0]==w)){
					carried.insert(w);
					continue;
				}
				bindable=false;
			}
			bool mentions(Expression t){ return t.freeIdentifiers.any!(id=>id.id in mentioned||id.meaning&&id.meaning.name&&id.meaning.name.id in mentioned); }
			if(bindable&&exitLocals.any!(e=>e[2] is e[1]&&e[1]&&(e[1].isClassical()||!coercibleExitType(e[1],changed))&&mentions(e[1]))){
				boundWitnesses=mentioned;
				carriedWitnesses=carried;
			}
		}
		foreach(ref r;returnTpl.e){ // (see `exitCoercions`)
			auto id=cast(Identifier)r;
			if(!id) continue;
			auto s=strongerExits.find!(s=>s[0]==id.id);
			if(s.empty) continue;
			r=new TypeAnnotationExp(id,s.front[2].copy(cargsDefault),weakeningAnnotation(s.front[1],s.front[2]));
			r.loc=id.loc;
		}
		static if(language==silq) Expression mergeWitnessLength(Id w){ // (the length of a vector at the exit that `w` is, if `w` is a witness that a merge of the body declares, see `exitLengthDefs`)
			auto xsc=loop.exitScope;
			if(!xsc) return null;
			bool isMergeWitness(Declaration d){
				if(!d.mergedInto||!d.mergedInto.name||d.mergedInto.name.id!=w||!isUnionWitness(d.mergedInto)) return false;
				foreach(x;chain(only(d),d.derivedSequence)) if(auto vd=cast(VarDecl)x) if(vd.mergeWitness) return true;
				return false;
			}
			if(!xsc.mergedVars.any!(d=>isMergeWitness(d))) return null;
			bool isW(Expression n){
				auto id=cast(Identifier)n;
				return id&&(id.meaning&&id.meaning.name?id.meaning.name.id:id.id)==w;
			}
			Id var=Id.init;
			foreach(x;strongerExits) if(auto vt=cast(VectorTy)x[1]) if(isW(vt.num)){ var=x[0]; break; }
			if(var==Id.init) foreach(x;exitLocals) if(x[0].id!=w) if(auto vt=cast(VectorTy)x[1]) if(isW(vt.num)){ var=x[0].id; break; }
			if(var==Id.init) return null;
			return mk!FieldExp(loop.loc,mk!Identifier(loop.loc,var),new Identifier(Id.s!"length"));
		}
		foreach(e;exitLocals){ // (types mentioning local values of the function are weakened, see `exitCoercions`)
			Expression r=e[0].copy(cargsDefault);
			static if(language==silq) if(!continuation) if(auto len=mergeWitnessLength(e[0].id)){ // (a witness that a merge of the body declares for the length of a vector at the exit is returned as that length, which the function computes before the return, see `exitLengthDefs`)
				auto t=mk!Identifier(e[0].loc,freshName());
				exitLengthDefs~=mk!DefineExp(e[0].loc,t,len);
				r=t.copy(cargsDefault);
			}
			if(e[2] !is e[1]) r=new TypeAnnotationExp(r,e[2].copy(cargsDefault),weakeningAnnotation(e[1],e[2]));
			r.loc=e[0].loc;
			returnTpl.e~=r;
		}
		size_t[] resultOrder; // (of the components of the result: a value comes before the variables that it depends on, which the `return` consumes, as the function may have to compute it again there, e.g., `z` before `q` for `do { q:=X(q); z:=1:𝔹; if q { z:=X(z); } t+=measure(z); … }while …;`)
		static if(language==silq) if(!continuation&&exitLocals.length){
			import ast.semantic_:loopChangedNames;
			MapSX!(Id,SetX!Id) reads; // (the variables that the statements of the body that define a variable mention, also in the conditions around them)
			static void addNames(Expression e,ref SetX!Id names){
				if(e) foreach(id;e.freeIdentifiers) if(id.meaning&&id.meaning.name) names.insert(id.meaning.name.id);
			}
			void collect(Expression s,SetX!Id around){
				if(!s) return;
				void parts(Expression[] conditions,Expression[] blocks...){
					auto names=around.dup;
					foreach(c;conditions) addNames(c,names);
					foreach(b;blocks) collect(b,names);
				}
				if(auto cmp=cast(CompoundExp)s) parts([],cmp.s);
				else if(auto ite=cast(IteExp)s) parts([ite.cond],ite.then,ite.othw);
				else if(auto we=cast(WithExp)s) parts([],we.trans,we.bdy,we.itrans);
				else if(auto fe=cast(ForExp)s) parts([],fe.bdy);
				else if(auto we=cast(WhileExp)s) parts([we.cond],we.bdy);
				else if(auto re=cast(RepeatExp)s) parts([],re.bdy);
				else if(auto dw=cast(DoWhileExp)s) parts([dw.cond],dw.bdy,dw.reset);
				else foreach(n;loopChangedNames(s)){ // (also by updates of components)
					auto names=reads.get(n,SetX!Id.init);
					foreach(x;around) names.insert(x);
					addNames(s,names);
					reads[n]=names;
				}
			}
			collect(loop.bdy,SetX!Id.init);
			auto names=returnTpl.e.map!((e){
				if(auto tae=cast(TypeAnnotationExp)e) e=tae.e;
				auto id=cast(Identifier)e;
				return id?id.id:Id.init;
			}).array;
			bool dependsOn(Id p,Id q){ // (also through other variables)
				if(p==Id.init||q==Id.init||p==q) return false;
				SetX!Id seen;
				Id[] todo=[p];
				while(todo.length){
					auto n=todo[$-1];
					todo=todo[0..$-1];
					if(n in seen) continue;
					seen.insert(n);
					if(auto r=reads.getPtr(n)) foreach(x;*r){
						if(x==q) return true;
						todo~=x;
					}
				}
				return false;
			}
			auto rest=iota(returnTpl.e.length).array;
			while(rest.length){
				auto i=rest.countUntil!(p=>!rest.any!(q=>dependsOn(names[q],names[p])&&!dependsOn(names[p],names[q])));
				if(i<0) i=0;
				resultOrder~=rest[i];
				rest=rest[0..i]~rest[i+1..$];
			}
			returnTpl.e=resultOrder.map!(i=>returnTpl.e[i]).array;
		}
	}
	static if(language==silq) if((is(T==WhileExp)||isDoWhile||callsNonMfree(loop))&&!continuation&&state.liftedUnsliced.length&&!isEmpty(loop)&&!singleIteration&&callsNonQfree(loop)){ // (the function would return lifted values without their dependencies, as loop slicing does not lower the loop and the function is not `qfree`, see `FixedPointIterState.liftedUnsliced`, nor computes them again after the loop, e.g., `a` and `g` after `do{ (a[1],g):=(0:𝔹,()⇒a[1]); s+=measure(g()) as !ℕ; }while s<2;`: the code after the loop becomes part of the function, as for a loop with early returns, so that it has them, e.g., to forget them implicitly; a `for` or a `repeat` loop only if it is not `mfree`, e.g., `x` after `for i in [0..n){ x[i]:=measure(x[i]); }`, as it is reversed as the loop otherwise, see `lowerLoop`)
		static Identifier returned(Expression e){
			if(auto tae=cast(TypeAnnotationExp)e) e=tae.e;
			return cast(Identifier)e;
		}
		bool lost=returnTpl.e.any!(e=>returned(e)&&returned(e).id in state.liftedUnsliced);
		static if(isDoWhile) lost|=exitLocals.any!(e=>e[0].id in state.liftedUnsliced);
		if(lost){
			if(sc.loopContinuation.offersEnding(loop)) return lowerLoopImpl(loop,state,sc,flags,true);
			restartForContinuation(loop,sc); // (where the rest of the block does not end in a `return`, e.g., in a branch of a conditional whose rest does not, see `continuationLoops`)
		}
	}
	auto cee=mk!Identifier(loop.loc,fi);
	Identifier[] constTmpNames;
	Identifier[] resultConstTmpNames; // (the `const` parameters that the loop returns, see `unchangedConst`)
	Parameter[] params;
	foreach(i,p;allParams){
		bool isConst=i<loopParams.length+constParams.length;
		bool mayChange=p[3];
		auto id=isConst&&mayChange?freshName:p[1].name.id;
		auto pname=mk!Identifier(p[1].loc,id);
		if(isConst&&mayChange) constTmpNames~=pname.copy(cargsDefault);
		if(isConst&&mayChange&&i>=loopParams.length&&p[0] !in unchangedConst) resultConstTmpNames~=pname.copy(cargsDefault);
		auto ptype=p[2];
		auto param=mk!Parameter(p[1].loc,isConst,pname,ptype);
		params~=param;
	}
	auto paramTmpTpl=new TupleExp(cast(Expression[])chain(constTmpNames[loopParams.length..$].map!(id=>id.copy(cargsDefault)),ids(movedParams,false)).array);
	DefineExp constParamDef=null;
	if(constTmpNames.length){
		static if(is(T==ForExp)) auto tmpNames=constTmpNames[loopParams.length..$];
		else auto tmpNames=constTmpNames;
		auto constTmpTpl=mk!TupleExp(loop.loc,cast(Expression[])tmpNames);
		static if(is(T==ForExp)) auto cParams=constParams;
		else auto cParams=loopConstParams;
		auto constTpl=mk!TupleExp(loop.loc,cast(Expression[])ids(cParams.filter!(p=>p[3]).array,false));
		constParamDef=new DefineExp(constTpl,constTmpTpl);
		constParamDef.loc=loop.loc;
	}
	bool isInfinite=isEmpty(loop);
	static if(language==silq) bool returnShape=!isDoWhile&&!continuation&&!isInfinite&&!loopContainsReturn(loop)&&containsContinuationLoop(loop.bdy); // (each iteration returns the result of the next one, also from the join points of the conditionals around such a loop, which can then take the rest of the iteration, see `restartForContinuation`)
	else enum returnShape=false;
	bool isCertainReturn=definitelyReturns(loop.bdy);
	static if(is(T==WhileExp)||isDoWhile){
		auto ncond=loop.cond.copy(cargsDefault);
	}else static if(is(T==ForExp)){
		//writeln("?? ",constParams);
		Expression ncond;
		Identifier leftName;
		Identifier startName; // (the first value of the parameter for the loop variable: `leftName`, or another variable where the step aligns it, which keeps `leftName` for the facts of the parameter, see `LoweredForRange`)
		Expression leftDef;
		Expression stepDef=null;
		Expression rightDef;
		Identifier modMatchName=null;
		Expression modMatchDef=null;
		Expression adjDef=null;
		Expression adjIte=null;
		Expression adjUpd=null;
		if(auto range=loop.aggr.isRange){
			leftName=temporaryIdentifier(range.left.loc);
			auto leftInit=range.left; // (the analysis evaluated the bounds before the loop: a copy would be evaluated again, e.g., consume a variable again)
			leftDef=new DefineExp(leftName,leftInit);
			leftDef.loc=range.left.loc;
			startName=leftName;
			auto rightInit=range.right;
			rightDef=new DefineExp(rightName,rightInit);
			rightDef.loc=range.right.loc;
			if(range.step){
				auto stepInit=range.step;
				stepDef=new DefineExp(stepName,stepInit);
				stepDef.loc=range.step.loc;
			}
			auto aligns=alignsFirstValue(range);
			if(range.step||aligns){
				auto stepLoc=range.step?range.step.loc:range.loc;
				Expression step(){
					if(stepName) return stepName.copy(cargsDefault);
					auto one=LiteralExp.makeInteger(1);
					one.loc=stepLoc;
					return one;
				}
				if(!aligns) modMatchName=leftName;
				else if(range.leftExclusive==range.rightExclusive){
					auto two=LiteralExp.makeInteger(2);
					two.loc=stepLoc;
					auto add=mk!AddExp(stepLoc,leftName.copy(cargsDefault),rightName.copy(cargsDefault));
					modMatchName=new Identifier(freshName());
					modMatchName.loc=stepLoc;
					auto modMatchInit=mk!IDivExp(stepLoc,add,two);
					modMatchDef=new DefineExp(modMatchName,modMatchInit);
					modMatchDef.loc=stepLoc;
				}else modMatchName=rightName;
				Expression adjName=null;
				if(modMatchName !is leftName){
					auto sub=new SubExp(modMatchName.copy(cargsDefault),leftName.copy(cargsDefault));
					sub.brackets++;
					sub.loc=stepLoc;
					adjName=new Identifier(freshName());
					adjName.loc=stepLoc;
					auto adjInit=new ModExp(sub,step());
					adjDef=new DefineExp(adjName,adjInit);
					adjDef.loc=stepLoc;
				}
				if(range.leftExclusive){
					if(adjName){
						auto zero=LiteralExp.makeInteger(0);
						zero.loc=stepLoc;
						auto adjCond=mk!EqExp(stepLoc,adjName.copy(cargsDefault),zero);
						auto setAdj=mk!AssignExp(stepLoc,adjName.copy(cargsDefault),step());
						auto setAdjBdy=new CompoundExp([setAdj]);
						setAdjBdy.loc=stepLoc;
						adjIte=new IteExp(adjCond,setAdjBdy,null);
						adjIte.loc=stepLoc;
					}else{
						adjUpd=new AddAssignExp(leftName.copy(cargsDefault),step());
						adjUpd.loc=stepLoc;
					}
				}
				if(adjName){
					startName=new Identifier(freshName());
					startName.loc=stepLoc;
					auto start=new AddExp(leftName.copy(cargsDefault),adjName.copy(cargsDefault));
					start.loc=stepLoc;
					adjUpd=new DefineExp(startName,start);
					adjUpd.loc=stepLoc;
				}
			}else if(range.leftExclusive){
				auto one=LiteralExp.makeInteger(1);
				one.loc=range.left.loc;
				adjUpd=new AddAssignExp(leftName.copy(cargsDefault),one);
				adjUpd.loc=range.left.loc;
			}
			auto loopVarName=constTmpNames[0].copy(cargsDefault);
			loopVarName.loc=loop.var.loc;
			Expression makeForCond(){
				auto makePositive(){
					auto ncond=range.rightExclusive?
						new LtExp(loopVarName,rightName.copy(cargsDefault))
						:   new LeExp(loopVarName,rightName.copy(cargsDefault));
					ncond.loc=range.loc;
					return ncond;
				}
				auto makeNegative(){
					auto ncond=range.rightExclusive?
						new GtExp(loopVarName,rightName.copy(cargsDefault))
						:   new GeExp(loopVarName,rightName.copy(cargsDefault));
					ncond.loc=range.loc;
					return ncond;
				}
				auto shape=forRangeShape(range); // (which the facts of the loop variable follow, see `ast.semantic_.forRangeFacts`)
				if(shape.staticCondition) return shape.sign>0?makePositive():makeNegative();
				auto zero=LiteralExp.makeInteger(0);
				zero.loc=range.loc;
				assert(!!stepName);
				auto stepPos=mk!GeExp(range.loc,stepName.copy(cargsDefault),zero);
				auto posBdy=new CompoundExp([makePositive()]);
				posBdy.loc=range.loc;
				auto negBdy=new CompoundExp([makeNegative()]);
				negBdy.loc=range.loc;
				auto ite=mk!IteExp(range.loc,stepPos,posBdy,negBdy);
				ite.brackets++;
				return ite;
			}
			ncond=makeForCond();
		}else{
			assert(0,"unknown aggregate type");
		}
	}else static if(is(T==RepeatExp)){
		auto numInit=loop.num; // (as for the bounds of a `for` loop)
		auto numDef=mk!DefineExp(loop.num.loc,numName,numInit);
		auto loopVarName=mk!Identifier(loop.num.loc,loopVarId);
		auto ncond=mk!LtExp(loop.loc,loopVarName,numName.copy(cargsDefault));
	}else static assert(0,"unsupported type of loop for lowering: ",T);
	auto paramTpl=mk!TupleExp(loop.loc,cast(Expression[])ids(allParams,false));
	foreach(i,p;allParams) if(p[0] in convertedParams||p[1].name.id in convertedCarried){ // (the call does not convert its arguments, see `weakenings`)
		auto conv=mk!TypeAnnotationExp(paramTpl.e[i].loc,paramTpl.e[i],p[2].copy(cargsDefault),TypeAnnotationType.conversion);
		paramTpl.e[i]=conv;
	}
	static if(is(T==ForExp)){{
		auto loopVar=constTmpNames[0].copy(cargsDefault);
		auto step=stepName?stepName.copy(cargsDefault):LiteralExp.makeInteger(1);
		step.loc=loopVar.loc;
		auto addExp=new AddExp(loopVar,step);
		paramTpl.e[0]=addExp;
	}}else static if(is(T==RepeatExp)){{
		auto loopVar=paramTpl.e[0];
		auto step=LiteralExp.makeInteger(1);
		step.loc=loopVar.loc;
		auto addExp=new AddExp(loopVar,step);
		paramTpl.e[0]=addExp;
	}}
	auto ce=mk!CallExp(loop.loc,cee,paramTpl,false,false);
	//auto thene=new ReturnExp(ce); // avoid non-toplevel return
	auto retName=mk!Identifier(loop.loc,freshName());
	auto bargs=cargsDefault;
	static if(language==silq) bargs.reinferArguments=(Expression arguments)=>mentionsUnions(arguments); // (the function analyzes its nested loops from the types of their first iterations, which may not open the unions whose witnesses the arguments mention, e.g., `measure[𝔹^w₍₁₁₎[0]](q)` after `q[0]:=H(q[0])` in a nested loop that `q[0]:=X(q[0])` before it opens)
	static if(language==silq) bargs.mapExp=(Expression e,ref Expression.CopyArgs args){ // (a lambda whose analyzed definition does not mention a variable that its source mentions is copied from the analyzed definition, as nested functions are: the analysis of the loop placed the forgets for that, e.g., in a branch for `x` with `x:!𝔹^m` before `g:=λ(y:!ℕ). x.length+y;`, whose analyzed definition reads `m` instead; the others are analyzed again from their sources, as their analyzed definitions have the types of the analysis of the loop, e.g., `dup[a](x)`, see `Expression.CopyArgs.analyzedLambdas`)
		if(auto r=forgetWrapperCopy(e,args)) return r;
		auto le=cast(LambdaExp)e;
		if(!le||!le.isSemCompleted()||!dropsMention(le)) return null;
		Expression r=new LambdaExp(le.fd.copy(args));
		r.loc=le.loc;
		r.brackets=le.brackets;
		r.erpId=le.erpId;
		if(args.postCopy) args.postCopy(le,r);
		return r;
	};
	static if(isDoWhile&&language==silq){
		auto snapshotCopies=new Expression[](snapshots.length),callCopies=new Expression[](snapshots.length);
		if(snapshots.length) bargs.postCopy=(Expression src,Expression cpy){
			foreach(k,x;snapshots){
				if(x.stm is src) snapshotCopies[k]=cpy;
				if(x.call is src) callCopies[k]=cpy;
			}
		};
	}
	SetX!Expression diverging; // (the copies of the statements whose analysis does not complete, see `reachableStatements`)
	static if(language==silq){
		auto snapshotCopy=bargs.postCopy;
		bargs.postCopy=(Expression src,Expression cpy){
			if(snapshotCopy) snapshotCopy(src,cpy);
			if(divergingStatement(src)) diverging.insert(cpy);
		};
	}
	auto nbdy=loop.bdy.copy(bargs);
	static if(language==silq){ // (see `copyChangedCaptures`)
		SetX!Id classicalCaptures;
		foreach(n;loopCaptures()) if(auto t=state.prevStateSnapshot.typeOfName(n)) if(t.isClassical()) classicalCaptures.insert(n);
		copyChangedCaptures(loop.bdy,nbdy,classicalCaptures);
	}
	if(dropped.length) nbdy.s=withoutForgets(nbdy.s,dropped,false);
	// (nested blocks used as statements share the enclosing scope, e.g., when the analysis wrapped a nested loop: flatten
	// them, so that nested loops are in the same block as the statements after them and can take continuations)
	nbdy.s=flattenStatementBlocks(nbdy.s);
	nbdy.s=reachableStatements(nbdy.s,diverging); // (the analysis of the loop checked the others; in the function, a `return` in a branch drops the classical variables from outside, which the code after it cannot use, see `Scope.hiddenAfterReturn`)
	static if(isDoWhile&&language==silq) foreach(k,x;snapshots){ // (see `ExitDefinitions.snapshot` and `ExitDefinitions.extracted`)
		Expression value;
		if(x.call){
			auto cc=cast(CallExp)callCopies[k];
			if(!cc) continue;
			value=x.call.copy(cargsDefault);
			ExitDefinitions.keepResult(cc,x.name);
		}else value=mk!CallExp(loop.loc,mk!Identifier(loop.loc,Id.s!"dup"),mk!Identifier(loop.loc,x.var),false,false);
		auto keep=mk!DefineExp(loop.loc,mk!Identifier(loop.loc,x.name),value);
		if(snapshotCopies[k]) insertStatement(nbdy,snapshotCopies[k],keep,x.after);
	}
	static if(is(T==ForExp)){
		auto lhs=cast(Expression[])ids(loopParams,false);
		if(loopParams[0][3]&&loopParams[0][2]!is loopVarType){
			auto tae=mk!TypeAnnotationExp(lhs[0].loc,lhs[0],loopVarType,TypeAnnotationType.coercion);
			lhs[0]=tae;
		}
		if(loopParams.length==1){
			auto loopParamDef=mk!DefineExp(loop.loc,lhs[0],constTmpNames[0]);
			static if(language==silq) loopParamDef.loopVariable=true;
			nbdy.s=loopParamDef~nbdy.s;
		}else if(loopParams.length>1){
			auto loopTpl=mk!TupleExp(loop.var.loc,lhs);
			auto loopTmpTpl=mk!TupleExp(loop.var.loc,cast(Expression[])constTmpNames[0..loopParams.length]);
			auto loopParamDef=mk!DefineExp(loop.loc,loopTpl,loopTmpTpl);
			nbdy.s=loopParamDef~nbdy.s;
		}
	}

	static if(isDoWhile){
		auto rargs=cargsDefault;
		static if(language==silq) rargs.reinferArguments=bargs.reinferArguments;
		static if(language==silq) rargs.mapExp=(Expression e,ref Expression.CopyArgs args)=>forgetWrapperCopy(e,args);
		static if(language==silq) rargs.postCopy=(Expression src,Expression cpy){ if(divergingStatement(src)) diverging.insert(cpy); };
		auto nrst=loop.reset.copy(rargs);
		if(dropped.length) nrst.s=withoutForgets(nrst.s,dropped,false);
		nrst.s=flattenStatementBlocks(nrst.s);
		nrst.s=reachableStatements(nrst.s,diverging);
	}else if(!isCertainReturn){
		if(continuation||returnShape){
			auto thene=mk!ReturnExp(ce.loc,ce);
			nbdy.s~=thene;
			static if(language==silq) if(auto ns=erpTransform(nbdy.s,loopCaptures())) nbdy.s=ns;
		}else{
			auto thene=mk!DefineExp(ce.loc,retName,ce);
			nbdy.s~=thene;
		}
	}
	Expression finish(Expression[] stmts){
		static if(is(T==ForExp)){
			stmts=[cast(Expression)leftDef]~(stepDef?[stepDef]:[])~[cast(Expression)rightDef]~(modMatchDef?[modMatchDef]:[])~(adjDef?[adjDef]:[])~(adjIte?[adjIte]:[])~(adjUpd?[adjUpd]:[])~stmts;
		}else static if(is(T==RepeatExp)){
			stmts=[cast(Expression)numDef]~stmts;
		}
		auto lowered=mk!CompoundExp(loop.loc,stmts);
		static if(language==silq){
			SetX!Declaration paramSources;
			foreach(p;allParams) if(p[1]) paramSources.insert(p[1].canonicalSource);
			restoreShadowedMeanings(lowered,loop,state,sc,paramSources);
		}
		auto before=sc.rnsymtab.dup;
		scope(success) linkLoweredVariables(sc,before);
		restoreBeforeLoop(loop,state,sc);
		//imported!"util.io".writeln("BEFORE SEMANTIC: ",lowered);
		auto result=statementSemantic(lowered,sc,flags);
		if(continuation) sc.loopContinuation.used=true; // (after analyzing `lowered`)
		if(result.isSemError()){
			sc.note("loop not yet supported by loop lowering pass",result.loc);
		}
		static if(__traits(hasMember,astopt,"dumpLoops")) if(astopt.dumpLoops){
			import util.io:stderr;
			stderr.writeln(loop);
			stderr.writeln("-loop-lowering→");
			stderr.writeln(result);
		}
		return result;
	}
	if(singleIteration){ // (an `if` statement for the first iteration)
		Expression[] stmts;
		if(!isInfinite){
			static if(is(T==ForExp)||is(T==RepeatExp)){ // (the initial value of the loop parameter)
				static if(is(T==ForExp)) Expression init=startName.copy(cargsDefault);
				else Expression init=LiteralExp.makeInteger(0);
				init.loc=loop.loc;
				init=new TypeAnnotationExp(init,loopParams[0][2].copy(cargsDefault),TypeAnnotationType.annotation);
				init.loc=loop.loc;
				static if(is(T==ForExp)) auto pos=constTmpNames[0].copy(cargsDefault);
				else auto pos=new Identifier(loopVarId);
				pos.loc=loop.loc;
				auto posDef=mk!DefineExp(loop.loc,pos,init);
				stmts~=posDef;
			}
			static if(!isDoWhile){
				auto ite=mk!IteExp(loop.loc,ncond,nbdy,null);
				stmts~=ite;
			}else assert(0);
		}else stmts~=nbdy; // (the first iteration is reached)
		return finish(stmts);
	}
	bool hasEarlyReturns=false;
	static if(isDoWhile) auto returnsValues=containsValueReturn(loop.bdy)||loop.reset&&containsValueReturn(loop.reset);
	else auto returnsValues=containsValueReturn(loop.bdy);
	Expression inj(Expression e,bool isRet){ // TODO: use sum type
		auto wrap=new VectorExp([e]);
		wrap.loc=e.loc;
		auto dummy=new VectorExp([]);
		dummy.loc=e.loc;
		auto res=new TupleExp(isRet?[wrap,dummy]:[dummy,wrap]);
		res.loc=e.loc;
		return res;
	}
	void match(ref Expression[] stmts,Expression e,Expression rlhs,CompoundExp ret,Expression olhs,CompoundExp other){
		auto lhs=new TupleExp([new Identifier(freshName),new Identifier(freshName)]);
		lhs.e.each!(id=>id.loc=e.loc);
		auto mdef=mk!DefineExp(e.loc,lhs,e);
		stmts~=mdef;
		auto zero=LiteralExp.makeInteger(0);
		zero.loc=e.loc;
		auto lenId=mk!Identifier(e.loc,"length");
		auto len=mk!FieldExp(e.loc,lhs.e[0].copy(),lenId);
		auto isret=mk!(BinaryExp!(Tok!"≠"))(e.loc,len,zero);
		auto rwrap=new VectorExp([rlhs]);
		rwrap.loc=rlhs.loc;
		auto remp=new VectorExp([]);
		remp.loc=rlhs.loc;
		auto runpl=new TupleExp([rwrap,remp]);
		runpl.loc=rlhs.loc;
		Expression runp=mk!DefineExp(rlhs.loc,runpl,lhs.copy());
		auto oemp=new VectorExp([]);
		oemp.loc=olhs.loc;
		auto owrap=new VectorExp([olhs]);
		owrap.loc=olhs.loc;
		auto ounpl=new TupleExp([oemp,owrap]);
		ounpl.loc=olhs.loc;
		Expression ounp=mk!DefineExp(olhs.loc,ounpl,lhs.copy());
		ret.s=[runp]~ret.s;
		other.s=[ounp]~other.s;
		auto ite=mk!IteExp(e.loc,isret,ret,other);
		stmts~=ite;
	}
	void adjustEarlyReturns(Expression e){
		if(auto ret=cast(ReturnExp)e){
			if(!returnsValues) return; // (the values of all returns diverge, e.g., `(0,)[1]`: the function of the loop does not return them, as the code after the call would not unwrap them, whose type would be empty, as the returned type of the function would be)
			hasEarlyReturns=true;
			ret.e=inj(ret.e,true);
		}else if(auto ce=cast(CompoundExp)e){
			foreach(s;ce.s)
				adjustEarlyReturns(s);
		}else if(auto ite=cast(IteExp)e){
			adjustEarlyReturns(ite.then);
			adjustEarlyReturns(ite.othw);
		}else if(auto fe=cast(ForExp)e)
			adjustEarlyReturns(fe.bdy);
		else if(auto we=cast(WhileExp)e)
			adjustEarlyReturns(we.bdy);
		else if(auto re=cast(RepeatExp)e)
			adjustEarlyReturns(re.bdy);
		else if(auto we=cast(WithExp)e)
			adjustEarlyReturns(we.bdy);
		else static if(language==silq) if(auto dw=cast(DoWhileExp)e){
			adjustEarlyReturns(dw.bdy);
			if(dw.reset) adjustEarlyReturns(dw.reset);
		}
	}
	Expression bdy;
	static if(isDoWhile){{
		// `B; if c{}else{ exit } R; return f(…);` (the code after the conditional continues the branch that does not exit and
		// is interleaved with the exit, see `NestedScope.continuedLog`; loops in the reset continue with the next iteration)
		if(!isCertainReturn){ // (otherwise, the condition and the reset are not reached)
			auto contr=mk!ReturnExp(ce.loc,ce); // (the reset continues with the next iteration)
			Expression[] next=definitelyReturns(loop.reset)?[]:[contr]; // (unless the reset does not exit)
			if(isInfinite){
				nbdy.s~=nrst.s~next;
			}else{
				T at(T)(T e){ e.loc=loop.loc; return e; }
				Expression[] exit;
				if(continuation) exit=continuation.map!(st=>st.copy(cargsDefault)).array;
				else{
					adjustEarlyReturns(nbdy);
					adjustEarlyReturns(nrst);
					Expression retexp=returnTpl;
					if(hasEarlyReturns) retexp=inj(retexp,false);
					exit=[at(new ReturnExp(retexp))];
					static if(language==silq) exit=exitLengthDefs~exit;
				}
				auto ite=at(new IteExp(ncond,at(new CompoundExp([])),at(new CompoundExp(exit))));
				nbdy.s~=[cast(Expression)ite]~nrst.s~next;
			}
			if(continuation||!loopContainsReturn(loop)&&containsContinuationLoop(loop.bdy)) if(auto ns=erpTransform(nbdy.s,loopCaptures())) nbdy.s=ns; // (see `returnShape`)
		}
		bdy=nbdy;
	}}else if(continuation){
		auto othw=mk!CompoundExp(loop.loc,continuation.map!(st=>st.copy(cargsDefault)).array);
		auto ite=mk!IteExp(loop.loc,ncond,nbdy,othw);
		bdy=ite;
	}else if(!isInfinite){
		if(!returnShape) adjustEarlyReturns(nbdy); // (with `returnShape`, the loop does not return, but `nbdy` returns the next iteration)
		//auto othwe=new ReturnExp(returnTpl) // avoid non-toplevel return
		Expression retexp=returnTpl;
		if(hasEarlyReturns) retexp=inj(retexp,false);
		Expression othwe=returnShape?mk!ReturnExp(loop.loc,retexp):mk!DefineExp(loop.loc,retName.copy(cargsDefault),retexp);
		auto othw=new CompoundExp([othwe]);
		othw.loc=othwe.loc;
		if(unreached){ // (the condition is evaluated, e.g., it may consume variables)
			auto cdef=new DefineExp(new Identifier(freshName()),ncond);
			cdef.loc=cdef.e1.loc=ncond.loc;
			othw.s=cast(Expression)cdef~othw.s;
			bdy=othw;
		}else{
			auto ite=mk!IteExp(loop.loc,ncond,nbdy,othw);
			bdy=ite;
		}
	}else bdy=nbdy;
	auto fdn=mk!Identifier(loop.loc,fi);
	Expression ret=null;
	if(!isDoWhile&&!continuation&&!returnShape&&(!isInfinite||!isCertainReturn)){
		ret=new ReturnExp(retName.copy(cargsDefault)); // avoid non-toplevel return
		ret.loc=loop.loc;
	}
	auto cmpbdy=cast(CompoundExp)bdy;
	auto fbdy=mk!CompoundExp(bdy.loc,(constParamDef?[cast(Expression)constParamDef]:[])~entryCoercions~(cmpbdy?cmpbdy.s:[bdy])~(ret?[ret]:[]));
	// (the return type and the annotation are given explicitly where possible, avoiding a second analysis of the function)
	Expression rret=null; // (inferred for a `do`-`while` loop, whose result includes definitions of the body)
	if(!isDoWhile&&!continuation&&!hasEarlyReturns&&!isInfinite){
		Expression[] rids;
		foreach(i,p;allParams){
			if(i<loopParams.length) continue;
			static if(returnOnlyMoved) bool returned=i>=loopConstParams.length;
			else bool returned=p[3]&&p[0] !in unchangedConst;
			if(!returned||sc.canInsert(p[1].name.id)) continue; // (see `returnTpl`)
			auto rid=mk!Identifier(loop.loc,params[i].name.id);
			rids~=rid;
		}
		auto rtpl=mk!TupleExp(loop.loc,rids);
		rret=new TypeofExp(rtpl);
		rret.loc=loop.loc;
	}else if(continuation||isInfinite&&loopContainsReturn(loop)){ // (the result of the call is that of the enclosing function, whose return type the returns of the loop convert their values to, e.g., `(r,q)` with `r:⊥` under quantum control)
		if(auto efd=sc.getFunction()) if(efd.rret&&efd.ret&&!efd.annotationSource) rret=efd.ret.copy(cargsDefault); // (not while the value of the annotation is not final, see `annotationSource`)
	}
	auto fd=new FunctionDef(fdn,params,true,rret,fbdy);
	foreach(p;constParams) if(p[3]) fd.loweredConstIds.insert(p[0]);
	foreach(p;allParams) fd.loweredOwnIds.insert(p[1].name.id);
	static if(language==silq) foreach(p;allParams) if(p[1]) fd.loweredSources.insert(p[1].canonicalSource);
	fd.attributes[Id.s!"silq-loop"] = LiteralExp.makeString(lowerf(T.stringof[0..$-"Exp".length]));
	fd.annotation=pure_;
	visitStm(loop.bdy,(Expression x){ if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) fd.weakenAnnotation(ft.annotation,ce); });
	static if(is(T==WhileExp)||isDoWhile) visitStm(loop.cond,(Expression x){ if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) fd.weakenAnnotation(ft.annotation,ce); });
	static if(isDoWhile) visitStm(loop.reset,(Expression x){ if(auto ce=cast(CallExp)x) if(auto ft=cast(FunTy)ce.e.type) fd.weakenAnnotation(ft.annotation,ce); });
	fd.inferAnnotation=true;
	static if(language==silq) fd.lowersLoop=true;
	static if(language==silq&&is(T==ForExp)) if(auto range=loop.aggr.isRange){
		fd.loweredFor=forRangeShape(range);
		fd.loweredFor.left=leftName.id;
		fd.loweredFor.right=rightName.id;
	}
	fd.loc=loop.loc;
	static if(is(T==ForExp)){
		auto paramTpl2=new TupleExp([cast(Expression)startName.copy(cargsDefault)]~cast(Expression[])ids(constMovedParams,false));
	}else static if(is(T==RepeatExp)){
		auto zero=LiteralExp.makeInteger(0);
		zero.loc=loop.loc;
		auto paramTpl2=new TupleExp([cast(Expression)zero]~cast(Expression[])ids(constMovedParams,false));
	}else{
		auto paramTpl2=new TupleExp(cast(Expression[])ids(allParams,false));
	}
	paramTpl2.loc=loop.loc;
	auto ce2=mk!CallExp(loop.loc,cee.copy(cargsDefault),paramTpl2,false,false);
	static if(returnOnlyMoved){
		auto defTpl=mk!TupleExp(movedTpl.loc,cast(Expression[])ids(movedParams,true));
	}else{
		auto defTpl=mk!TupleExp(loop.loc,cast(Expression[])chain(resultConstTmpNames.map!(id=>id.copy(cargsDefault)),ids(movedParams.filter!(p=>p[1].name.id !in replayedParams).array,true)).array);
	}
	Expression[] exitCoercions,exitCoercionTypes; // (of the weakened definitions of the body, and of the quantum ones, which the function may compute classically)
	static if(isDoWhile) foreach(e;exitLocals){
		if(e[2] is e[1]&&(!e[1]||e[1].isClassical()||!coercibleExitType(e[1],changed))){
			defTpl.e~=e[0].copy(cargsDefault);
			if(e[1]) exitTypeOf[e[0].id]=e[1];
			continue;
		}
		auto tmp=mk!Identifier(e[0].loc,freshName());
		defTpl.e~=tmp;
		if(e[2] is e[1]&&e[1]) exitTypeOf[tmp.id]=e[1];
		auto use=tmp.copy(cargsDefault);
		use.moved=true; // (the result of the function does not outlive the coercion)
		auto coerced=mk!TypeAnnotationExp(e[0].loc,use,e[1].copy(cargsDefault),TypeAnnotationType.coercion);
		auto co=mk!DefineExp(e[0].loc,e[0].copy(cargsDefault),coerced);
		exitCoercions~=co;
		exitCoercionTypes~=e[1];
	}
	static if(isDoWhile) if(resultOrder.length){
		assert(resultOrder.length==defTpl.e.length);
		defTpl.e=resultOrder.map!(i=>defTpl.e[i]).array;
	}
	static if(isDoWhile) foreach(ref d;defTpl.e){
		auto id=cast(Identifier)d;
		if(!id) continue;
		auto s=strongerExits.find!(s=>s[0]==id.id);
		if(s.empty) continue;
		auto tmp=mk!Identifier(id.loc,freshName());
		d=tmp;
		auto use=tmp.copy(cargsDefault);
		use.moved=true;
		auto coerced=mk!TypeAnnotationExp(id.loc,use,s.front[1].copy(cargsDefault),TypeAnnotationType.coercion);
		auto co=mk!DefineExp(id.loc,id.copy(cargsDefault),coerced);
		exitCoercions~=co;
		exitCoercionTypes~=s.front[1];
	}
	foreach(arg;paramTpl2.e[$-movedParams.length..$]){
		auto id=cast(Identifier)arg;
		if(!id) continue;
		id.moved=true; // (an implicit duplication of a classical value is not cancelled by the definition after the call if the type of another live variable mentions it)
		static if(language==silq) id.loopArgument=true;
		if(defTpl.e.any!(d=>(cast(Identifier)d)&&(cast(Identifier)d).id==id.id)) continue;
		// (a moved variable that is not available after the loop is consumed by it, e.g., by the final evaluation of the condition)
		static if(is(T==WhileExp)) id.loc=loop.cond.loc;
		else id.loc=loop.loc;
	}
	foreach(ref arg;paramTpl2.e){ // (an argument of an empty type, e.g., a variable of type `⊥` before the unreachable loop, has the type of the parameter, as after the analysis of the loop: otherwise, the call of the `qfree` function on it would be classical)
		auto id=cast(Identifier)arg;
		if(!id) continue;
		auto p=constMovedParams.find!(p=>p[1].name.id==id.id);
		if(p.empty) continue;
		auto ty=state.origStateSnapshot.typeOf(p.front[0]);
		if(!ty||!isEmpty(ty)||isEmpty(p.front[2])) continue;
		auto tae=mk!TypeAnnotationExp(id.loc,id,p.front[2].copy(cargsDefault),TypeAnnotationType.annotation);
		arg=tae;
	}
	Expression[] weakenings; // (of the lifted variables whose types mention variables that the call consumes while they are live, and of the arguments that are converted, see `convertedParams`)
	Expression weakening(Q!(Id,Declaration,Expression,bool) p,bool unopened=false){ // (`unopened`: a definition of a tuple, which keeps a union or an array as it is, as the analysis of the loop does after it, see `ast.semantic_.openUnions`)
		auto use=mk!Identifier(loop.loc,p[1].name.id);
		use.moved=true;
		auto weak=mk!TypeAnnotationExp(loop.loc,use,p[2].copy(cargsDefault),p[0] in convertedParams?TypeAnnotationType.conversion:TypeAnnotationType.annotation);
		auto lhs=new Identifier(p[1].name.id);
		lhs.loc=loop.loc;
		if(unopened) return mk!DefineExp(loop.loc,mk!TupleExp(loop.loc,[cast(Expression)lhs]),mk!TupleExp(loop.loc,[cast(Expression)weak]));
		auto def=new DefineExp(lhs,weak);
		def.loc=loop.loc;
		return def;
	}
	foreach(p;constParams){
		if(!p[3]) continue;
		auto type=state.origStateSnapshot.typeOf(p[0]),ptype=typeForDecl(p[1]);
		if(p[0] !in convertedParams){
			if(!type||!ptype||type==ptype&&p[0] !in weakenedParams) continue;
			if(!type.freeIdentifiers.any!(id=>id.meaning&&movedParams.any!(q=>q[0]==id.meaning.getId))) continue;
		}
		weakenings~=weakening(p);
	}
	foreach(p;movedParams) if(p[0] in convertedParams) weakenings~=weakening(p); // (the call does not convert its arguments)
	static if(language==silq) foreach(decl;state.origStateSnapshot.declarations().sort!((a,b)=>a.getId.str<b.getId.str)){ // (variables that the loop does not mention, whose types it weakens at its start, e.g., `x` in `x:=vector(n,…); do{ n+=1; }while …;`, whose type decays where the first iteration changes `n`, see `ast.semantic_.decayTypeMentions`: the call consumes `n`; they have the weakened types after the loop, e.g., `⋃[t:!ℕ^2]. 𝔹^t[0]` for `q:=vector(t[0],…); for j in 0..2 { t[1]=5; }`, which the decay at the call would open)
		auto vid=decl.getId;
		if(!decl.name||constParams.any!(q=>q[0]==vid)||movedParams.any!(q=>q[0]==vid)||forgetBefore.canFind(decl)) continue;
		auto type=typeForDecl(decl);
		if(!type||!type.freeIdentifiers.any!(id=>id.meaning&&movedParams.any!(q=>q[0]==id.meaning.getId))) continue;
		auto htype=state.prevStateSnapshot.typeOf(vid);
		if(!htype||htype==type||htype.freeIdentifiers.any!(id=>id.meaning&&movedParams.any!(q=>q[0]==id.meaning.getId))||!isSubtype(type,htype)) continue;
		weakenings~=weakening(q(vid,decl,htype,false),true);
	}
	static if(language==silq) if(continuation){ // (the variables that the loop or its continuation read and that the function captures, whose types mention variables that the call consumes, e.g., `x:!uint[t[2]]` for `do{ … }while c<2;` before `repeat 2 { t[2]+=2; } return (t,x as !ℕ);`: the call does not define those again, so that they are weakened before the function, as for an update, see `ast.semantic_.decayDependents`)
		import ast.reverse:definedNames;
		bool consumed(Declaration d){ return movedParams.any!(o=>o[0]==d.getId); }
		foreach(decl;state.origStateSnapshot.declarations().sort!((a,b)=>a.getId.str<b.getId.str)){
			auto vid=decl.getId;
			if(!decl.name||vid !in namesInLoop||constParams.any!(q=>q[0]==vid)||movedParams.any!(q=>q[0]==vid)||forgetBefore.canFind(decl)||!cast(VarDecl)decl) continue;
			if(weakenings.any!(w=>definedNames(w).canFind(vid))) continue;
			auto type=typeForDecl(decl);
			if(!type||!type.freeIdentifiers.any!(id=>id.meaning&&consumed(id.meaning))) continue;
			auto packed=eliminateVariables(type,&consumed,&consumed);
			if(!packed||packed.freeIdentifiers.any!(id=>id.meaning&&consumed(id.meaning))) continue;
			weakenings~=weakening(q(vid,decl,packed,false),true);
		}
	}
	Expression[] stmts=forgetBefore.map!((d){
		auto id=mk!Identifier(loop.loc,d.name.id);
		auto fe=mk!ForgetExp(loop.loc,id,null);
		return cast(Expression)fe;
	}).array~weakenings~[cast(Expression)fd];
	Expression forgetFunction(){ // (its type may mention variables that it captures, which may change after the loop)
		auto fid=mk!Identifier(loop.loc,fi);
		auto fe=mk!ForgetExp(loop.loc,fid,null);
		return fe;
	}
	Expression[] inDependencyOrder(Expression[] coercions,Expression[] types){ // (a coercion whose type mentions a variable that another one defines follows it, e.g., `x` after `m` in `m:=0; x:=vector(m,…);`)
		auto done=new bool[](coercions.length);
		Identifier target(size_t j){ return cast(Identifier)(cast(DefineExp)coercions[j]).e1; }
		bool waits(size_t i){
			return types[i].freeIdentifiers.any!(id=>iota(coercions.length).any!(j=>j!=i&&!done[j]&&target(j)&&(target(j).id==id.id||id.meaning&&id.meaning.name&&target(j).id==id.meaning.name.id)));
		}
		Expression[] r;
		for(bool progress=true;progress;){
			progress=false;
			foreach(i,c;coercions) if(!done[i]&&!waits(i)){ r~=c; done[i]=true; progress=true; }
		}
		foreach(i,c;coercions) if(!done[i]) r~=c;
		return r;
	}
	void defineLocals(ref Expression[] stmts,Expression locals){
		Expression[] constCoercions,constCoercionTypes;
		auto def=mk!DefineExp(loop.loc,defTpl,locals);
		static if(isDoWhile&&language==silq) if(boundWitnesses.length){
			foreach(w;boundWitnesses){
				def.exitWitnesses~=w;
				def.exitWitnessesCarried~=w in carriedWitnesses?true:false;
			}
			def.exitTypes=defTpl.e.map!((d){ auto id=cast(Identifier)d; return id?exitTypeOf.get(id.id,null):null; }).array;
		}
		stmts~=def;
		static if(!returnOnlyMoved){
			if(resultConstTmpNames.length){
				auto assgnTpl1=mk!TupleExp(loop.loc,cast(Expression[])ids(constParams.filter!(p=>p[3]&&p[0] !in unchangedConst).array,false));
				auto assgnTpl2=mk!TupleExp(loop.loc,cast(Expression[])resultConstTmpNames.map!(id=>id.copy(cargsDefault)).array);
				static if(language==silq) foreach(e;assgnTpl2.e) if(auto id=cast(Identifier)e) id.moved=true; // (the result of the function does not outlive the assignment, as for `exitCoercions`)
				auto assgn=mk!AssignExp(loop.loc,assgnTpl1,assgnTpl2);
				static if(language==silq) assgn.loopExit=true;
				stmts~=assgn;
				static if(isDoWhile) foreach(e;assgnTpl1.e){ // (see `strongerExits`)
					auto id=cast(Identifier)e;
					auto s=strongerExits.find!(s=>s[0]==id.id);
					if(s.empty) continue;
					auto use=mk!Identifier(loop.loc,id.id);
					use.moved=true;
					auto coerced=mk!TypeAnnotationExp(loop.loc,use,s.front[1].copy(cargsDefault),TypeAnnotationType.coercion);
					auto co=new DefineExp(new Identifier(id.id),coerced);
					co.loc=co.e1.loc=loop.loc;
					constCoercions~=co;
					constCoercionTypes~=s.front[1];
				}
			}
		}
		Expression[] early,earlyValues,late; // (the replays that the types of the coercions mention come before them, e.g., `a` in `x:=x coerce a;` after `a:=𝔹^n`, as do the replays that their values mention, e.g., `b` for `a:=b` after `b:=𝔹^n`)
		static if(isDoWhile){
			bool mentions(Expression t,Id name){ return t.freeIdentifiers.any!(id=>id.id==name||id.meaning&&id.meaning.name&&id.meaning.name.id==name); }
			auto isEarly=replays.map!(r=>(constCoercionTypes~exitCoercionTypes).any!(t=>mentions(t,r[0]))).array;
			for(bool grown=true;grown;){
				grown=false;
				foreach(i,r;replays) if(!isEarly[i]&&iota(replays.length).any!(j=>isEarly[j]&&mentions(replays[j][1],r[0]))) isEarly[i]=grown=true;
			}
			foreach(i,r;replays){
				Expression.CopyArgs rargs=cargsDefault;
				static if(language==silq) rargs.analyzedLambdas=true; // (the free variables of the analyzed definition are available after the loop, see `liftedExitDefinitions`, but those of the sources of its lambdas may not be, e.g., `x` for `g:=λ(y:!𝔹^(x.length)). y.length` before `forget(x)` with `x:!𝔹^n₍₂₎`)
				static if(language==silq) rargs.reinferArguments=(Expression arguments)=>arguments.freeIdentifiers.any!(id=>varName(id) in changed); // (where they mention values that the loop defines or changes: the variables that the definition reads can have other types after the loop than in its body, which mention other values, e.g., a vector that the loop returns, whose length mentions the witness of the union of the loop state, while the body has its definition, which the lowering does not compute again, e.g., in the body of a `with` statement)
				auto value=r[1].copy(rargs);
				static if(language==silq) if(r[0]==Id.init){ // (a decay, see `ExitDefinitions.reopened`)
					auto tae=cast(TypeAnnotationExp)(cast(OpenExp)value).e;
					auto rdef=new DefineExp(tae.e.copy(),value);
					rdef.loc=loop.loc;
					late~=rdef;
					continue;
				}
				static if(language==silq) foreach(x;value.subexpressions) if(auto oe=cast(OpenExp)x) if(oe.declares&&oe.witnessNames.length&&oe.witnessNames.all!(w=>exitLocals.any!(e=>e[0].id==w))) oe.declares=false; // (the call declares the witnesses of the values that the definition opens in the last iteration, with which the replay opens them, see `ast.semantic_.openWithKnownWitnesses`)
				static if(language==silq) if(auto de=r[2]) if(auto ws=de.witnesses.map!(w=>mergedWitness(loop.bdy,de,w)).array) if(ws.all!(w=>exitLocals.any!(e=>e[0].id==w.getId))){ // (as the value of a definition that opens it, e.g., `x:=bits(m+j) as 𝔹[]`, whose witness the other replays mention, e.g., `y:=dup[𝔹^n₍₃₃₎](x)`; for a definition in a branch whose other branch diverges, see `ExitDefinitions.continuing`, the witness that the merge declares for its witness, e.g., `n₍₆₎` for `n₍₄₎` in `if true { v:=bits(m+j) as 𝔹[]; } else { … }`)
					auto oe=mk!OpenExp(value.loc,value);
					oe.witnessNames=ws.map!(w=>w.getId).array;
					oe.openedArray=!!cast(ArrayTy)de.opened[de.witnesses.length-1];
					oe.declares=false;
					value=oe;
				}
				auto rdef=new DefineExp(new Identifier(r[0]),value);
				rdef.loc=rdef.e1.loc=loop.loc;
				if(isEarly[i]){
					early~=rdef;
					earlyValues~=r[1];
				}else late~=rdef;
			}
		}
		stmts~=inDependencyOrder(constCoercions~exitCoercions~early,constCoercionTypes~exitCoercionTypes~earlyValues);
		stmts~=late;
		stmts~=forgetFunction();
	}
	static if(language==silq) Expression[] consumedMentionWeakenings(bool decayed=false){ // (`decayed`: only those whose types after the decay are not subtypes of those of the parameters, as the types before it are by the known values of the variables, e.g., `!𝔹^(m+1)` with `m=n` of `⋃[m:!ℕ]. !𝔹^((m+1)+n)` for `n:=m; r:=vector(m+1,1); repeat 2 { r~=vector(n,0); m+=1; }`, but not `⋃[m:!ℕ]. !𝔹^(m+1)`; of the arguments whose types mention variables that the call consumes, e.g., `q:!𝔹^t[0]` for `while true { q=vector(t[0],x); t[1]=5; }`: the definition of the results of the call decays such types first, see `ast.semantic_.decayTypeMentions`, but the call of a loop that does not end, whose value the function returns, or whose result is matched against its early returns does not define them)
		Expression[] r;
		foreach(p;chain(constParams.filter!(p=>!p[3]),movedParams)){ // (the `const` arguments that the loop changes are weakened before the function, see `weakenings`)
			auto type=state.origStateSnapshot.typeOf(p[0]);
			bool consumed(Declaration d){ return movedParams.any!(o=>o[0]!=p[0]&&o[0]==d.getId); }
			if(!type||!type.freeIdentifiers.any!(id=>id.meaning&&consumed(id.meaning))) continue; // (then the type of the parameter, which cannot mention the other parameters, differs)
			if(decayed){
				auto decay=eliminateVariables(type,&consumed,&consumed),ptype=typeForDecl(p[1]);
				if(!decay||!ptype||p[0] in weakenedParams||isSubtype(decay,ptype)||!isSubtype(type,ptype)) continue;
			}
			r~=weakening(p);
		}
		return r;
	}
	static if(isDoWhile) bool replaysAfter=!!replays.length; // (definitions of the body that are available after the loop, which the call does not return, e.g., `y:=dup(x)` in `do{ y:=dup(x); }while c<3;`)
	else enum replaysAfter=false;
	static if(language==silq) bool definesConsumedMentions(){ // (whether the definition of the results of the call defines the variables that it consumes that the types of the `const` arguments that the loop does not change mention, so that it decays those types first, see `consumedMentionWeakenings`; not a variable whose result the call defines as a temporary, e.g., `t` in `do{ k+=1; t[0]=1; w:=dup(z); forget(w); }while k<2;` with `z:𝔹^t[0]`, whose stronger type after the loop the definition after the call coerces back, see `strongerExits`)
		bool defined(Id name){ return defTpl.e.any!((d){ auto id=cast(Identifier)d; return id&&id.id==name; }); }
		foreach(p;constParams.filter!(p=>!p[3])){
			auto type=state.origStateSnapshot.typeOf(p[0]);
			if(type) foreach(id;type.freeIdentifiers) if(id.meaning) foreach(o;movedParams) if(o[0]==id.meaning.getId&&!defined(o[0])) return false;
		}
		return true;
	}
	static if(language==silq) stmts~=consumedMentionWeakenings(!(continuation||hasEarlyReturns||isInfinite||!defTpl.e.length&&!replaysAfter||!definesConsumedMentions())); // (the call does not define the variables that it consumes, see `defineLocals`)
	if(continuation){
		auto fret=mk!ReturnExp(loop.loc,ce2);
		stmts~=fret;
	}else if(hasEarlyReturns){
		auto retId2=mk!Identifier(ce2.loc,freshName());
		auto fret=mk!ReturnExp(ce2.loc,retId2.copy());
		auto then=new CompoundExp([fret]);
		auto locals=mk!Identifier(ce2.loc,freshName());
		Expression[] defLocals;
		defineLocals(defLocals,locals.copy());
		auto othw=new CompoundExp(defLocals);
		match(stmts,ce2,retId2,then,locals,othw);
	}else if(isInfinite){
		if(loopContainsReturn(loop)){
			auto fret=mk!ReturnExp(loop.loc,ce2);
			stmts~=fret;
		}else{
			stmts~=ce2; // (the call does not return either, so it does not consume the other variables)
			static if(language==silq) if(auto bs=cast(BlockScope)sc) if(bs.isLetBody&&bs.letExp){ // (the code after the loop in the body of a `let` expression and its value do not run either, but the lowering cannot drop the value: the variables that the call consumes and that they mention are defined again, by values of their types after the loop, e.g., `a` in `let { a:=n; while true { a+=1; } } in a`)
				SetX!Id mentioned;
				void mention(Expression e){
					import ast.semantic_:walkIdentifiers;
					visitStm(e,(Expression x){
						if(auto id=cast(Identifier)x) mentioned.insert(varName(id));
						else if(cast(LambdaExp)x||cast(FunctionDef)x) walkIdentifiers(x,(Identifier id){ mentioned.insert(varName(id)); }); // (also what a closure captures, e.g., `a` for `b:=(λ()⇒a+1)();`)
					});
				}
				mention(bs.letExp.e);
				if(sc.loopContinuation.target is loop) foreach(st;sc.loopContinuation.stms) mention(st);
				foreach(p;bs.positions) foreach(st;p[0].s[min(p[1]+1,$)..$]) mention(st); // (also the code after the blocks around the loop in the body, e.g., `b:=a+1;` after the block of a sliced `while true { a+=1; y[0]:=X(y[0]); }`, whose loop counts the iterations)
				foreach(p;movedParams) if(p[1].name&&p[1].name.id in mentioned) if(auto value=defaultValue(p[2].copy(cargsDefault),loop.loc))
					stmts~=mk!DefineExp(loop.loc,mk!Identifier(p[1].loc,p[1].name.id),value);
			}
		}
	}else if(defTpl.e.length||replaysAfter){
		defineLocals(stmts,ce2);
	}else{
		stmts~=ce2;
		stmts~=forgetFunction();
	}
	return finish(stmts);
}

// Early-return elimination (ERP).
// A function with loops that contain `return` statements is first analyzed with its loops kept (stage 1),
// recording the variables in scope after each statement that contains such a loop and is followed by more code.
// Then the code following such statements is moved into local join-point functions, called at the end of each
// branch (with parameters derived from the recorded information), and the function is analyzed again, lowering
// its loops (stage 2). Every loop with an early return is then followed by code that ends in a `return`, which the
// loop lowering uses as the base case of the recursion (see `lowerLoop`).
struct ERPVar{
	Id name;
	Expression type;
	bool lifted,isConst;
	bool renamed; // (a witness that the analysis of the transformed code declares under another name, see `erpJoinPoint`)
}
MapSX!(size_t,ERPVar[]) erpJoins; // by location of the statement
// statements are identified across copies by `Expression.erpId` (0: not identified, e.g. generated code)
size_t erpKey(Expression e){ return e.erpId; }
size_t erpNextId=1;
// `a` and `b` are copies of each other: corresponding nodes get the same identifiers
void erpAssignIds(Expression a,Expression b){
	Expression[] xs,ys;
	visitStm(a,(Expression x){ xs~=x; });
	visitStm(b,(Expression y){ ys~=y; });
	assert(xs.length==ys.length);
	foreach(i;0..xs.length){
		auto id=erpNextId++;
		xs[i].erpId=id;
		ys[i].erpId=id;
	}
}
// (variables that a statement consumes, syntactically: forgets, assignments and moves; `other`: those that it consumes
// otherwise than by plain forgets, `forget(x)`, or defines)
void consumedNames(Expression e,ref SetX!Id consumed,ref SetX!Id other){
	void visit(Expression e,FunctionDef closure){ // (`closure`: the outermost closure whose body `e` is in, which consumes the variables from outside that it changes by capturing them, e.g., `s` for `(λ(){ return move(s); })()` or `g:=λ(){ s+=1; return s; };`)
		bool outside(Identifier id){
			if(!closure) return true;
			auto source=id.meaning?id.meaning.canonicalSource:null; // (the versions of a capture in the closure come from it)
			return source&&source.scope_&&closure.fscope_&&!source.scope_.isNestedIn(closure.fscope_);
		}
		void add(Expression x,bool plainForget){
			if(auto id=cast(Identifier)x){
				if(!outside(id)) return;
				consumed.insert(varName(id));
				if(!plainForget) other.insert(varName(id));
			}else if(auto tpl=cast(TupleExp)x) foreach(c;tpl.e) add(c,plainForget);
			else if(auto vec=cast(VectorExp)x) foreach(c;vec.e) add(c,plainForget);
			else if(auto tae=cast(TypeAnnotationExp)x) add(tae.e,plainForget);
			else if(auto idx=cast(IndexExp)x) add(idx.e,false);
			else if(auto sl=cast(SliceExp)x) add(sl.e,false);
		}
		visitStm(e,(Expression x){
			if(auto fe=cast(ForgetExp)x) add(fe.var,!fe.val);
			else if(auto ae=cast(AAssignExp)x) add(ae.e1,false);
			else if(auto de=cast(DefineExp)x){
				void target(Expression z){ // (the variables that the left-hand side defines, not those that its types read, e.g., `xs` in `(a coerce !ℕ^1) ~ (b coerce !ℕ^(xs.length sub 1)) := dup(xs)`)
					if(auto id=cast(Identifier)z){ if(!closure) other.insert(varName(id)); } // (a definition in a closure defines a variable of the closure)
					else if(auto tae=cast(TypeAnnotationExp)z) target(tae.e);
					else if(auto tpl=cast(TupleExp)z) foreach(c;tpl.e) target(c);
					else if(auto vec=cast(VectorExp)z) foreach(c;vec.e) target(c);
					else if(auto cat=cast(CatExp)z){ target(cat.e1); target(cat.e2); }
					else visitStm(z,(Expression y){ if(auto id=cast(Identifier)y) if(outside(id)) other.insert(varName(id)); });
				}
				target(de.e1);
			}
			else if(auto ce=cast(CallExp)x){
				if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") add(ce.arg,false);
			}else if(auto id=cast(Identifier)x){ if(id.moved) add(id,false); }
			else if(auto we=cast(WithExp)x){
				if(we.isIndices) foreach(st;we.trans.s) if(auto de=cast(DefineExp)st){ // (the inverse transformation writes the components back, e.g., `t[0] := __tmp` for `t[0]+=1`, which `trans` borrows as `__tmp := t[0]`)
					import ast.semantic_:unwrap,getIdFromComponent;
					if(auto id=getIdFromComponent(unwrap(de.e2))) add(id,false);
				}
			}else if(cast(LambdaExp)x||cast(FunctionDef)x){
				auto fd=cast(FunctionDef)x;
				if(auto le=cast(LambdaExp)x) fd=le.fd;
				if(!fd) return;
				import ast.semantic_:closureUpdates;
				foreach(id;closureUpdates(x)) add(id,false); // (as its code shows, e.g., for a copy that is not analyzed)
				if(fd.body_&&fd.fscope_) visit(fd.body_,closure?closure:fd);
			}
		});
	}
	visit(e,null);
}
// (`stms` without the plain forgets of the variables `names` that are followed by a `return` on all paths; `returning`:
// whether the code after `stms` returns)
Expression[] withoutForgets(Expression[] stms,ref SetX!Id names,bool returning){
	bool ret=returning||stms.length&&endsWithReturn(stms[$-1]);
	bool dropped(Expression e){ auto id=cast(Identifier)e; return ret&&id&&varName(id) in names; }
	Expression[] r;
	foreach(st;stms){
		if(auto fe=cast(ForgetExp)st){
			if(!fe.val){
				if(dropped(fe.var)) continue;
				if(auto tpl=cast(TupleExp)fe.var){
					tpl.e=tpl.e.filter!(c=>!dropped(c)).array;
					if(!tpl.e.length) continue;
				}
			}
		}else if(auto ce=cast(CompoundExp)st) ce.s=withoutForgets(ce.s,names,ret);
		else if(auto ite=cast(IteExp)st){
			ite.then.s=withoutForgets(ite.then.s,names,ret);
			if(ite.othw) ite.othw.s=withoutForgets(ite.othw.s,names,ret);
		}else if(auto fe=cast(ForExp)st) fe.bdy.s=withoutForgets(fe.bdy.s,names,ret);
		else if(auto we=cast(WhileExp)st) we.bdy.s=withoutForgets(we.bdy.s,names,ret);
		else if(auto re=cast(RepeatExp)st) re.bdy.s=withoutForgets(re.bdy.s,names,ret);
		else static if(language==silq) if(auto dw=cast(DoWhileExp)st){
			dw.bdy.s=withoutForgets(dw.bdy.s,names,ret);
			if(dw.reset) dw.reset.s=withoutForgets(dw.reset.s,names,ret);
		}
		r~=st;
	}
	return r;
}
bool containsReturn(Expression e){
	bool r=false;
	visitStm(e,(Expression x){ if(cast(ReturnExp)x) r=true; });
	return r;
}
bool containsValueReturn(Expression e){ // (a `return` whose value may not diverge, by the analysis, e.g., not `return (0,)[1];`, whose value has type `⊥`)
	bool r=false;
	visitStm(e,(Expression x){ if(auto re=cast(ReturnExp)x) if(!re.e||!re.e.type||!isEmpty(re.e.type)) r=true; });
	return r;
}
// The function of a loop captures the variables from before the loop that the types of its parameters mention and that the
// paths that continue the loop do not change, see `loopParams`. A path that aborts may still change one, e.g., `m` in
// `if m>5 { m+=2; assert(false); }` with `x:!𝔹^m` from before the loop, which the analysis of the loop accepts: in the
// function, it changes a copy from there on (`orig`: the analyzed body, `cpy`: its copy, `captures`: classical captures).
static if(language==silq)
private void copyChangedCaptures(CompoundExp orig,CompoundExp cpy,ref SetX!Id captures){
	static void targets(Expression lhs,scope void delegate(Identifier) dg){ // (the variables that a definition, an update or a forget changes)
		if(auto tpl=cast(TupleExp)lhs){
			foreach(c;tpl.e) targets(c,dg);
			return;
		}
		if(auto tae=cast(TypeAnnotationExp)lhs) return targets(tae.e,dg);
		if(auto id=cast(Identifier)componentRoot(lhs)) dg(id);
	}
	static void visitDeep(Expression e,Id v,scope void delegate(Expression) dg){ // (as `visitStm`, also in the nested functions that do not have a parameter called `v`: in their parameter types, return types and bodies, and in the inverse transformations of `with` statements that write back components, see `WithExp.isIndices`)
		visitStm(e,(Expression x){
			dg(x);
			if(auto we=cast(WithExp)x) if(we.isIndices&&we.itrans) visitDeep(we.itrans,v,dg);
			FunctionDef fd=cast(FunctionDef)x;
			if(auto le=cast(LambdaExp)x) fd=le.fd;
			if(!fd||fd.params.any!(p=>p.name&&p.name.id==v)) return;
			foreach(p;fd.params) if(p.dtype) visitDeep(p.dtype,v,dg);
			if(fd.rret) visitDeep(fd.rret,v,dg);
			if(fd.body_) visitDeep(fd.body_,v,dg);
		});
	}
	static bool changes(Expression e,Id v){
		bool r=false;
		void target(Identifier id){ if(id.id==v) r=true; }
		visitStm(e,(Expression x){
			if(auto de=cast(DefineExp)x) targets(de.e1,&target);
			else if(auto ae=cast(AAssignExp)x) targets(ae.e1,&target);
			else if(auto fe=cast(ForgetExp)x) targets(fe.var,&target);
			else if(auto id=cast(Identifier)x){ if(id.moved) target(id); }
			else if(auto we=cast(WithExp)x){ // (the inverse transformation writes back the components that `trans` borrows, e.g., `t[0] := __tmp` for `t[0]+=1`)
				import ast.semantic_:unwrap,getIdFromComponent;
				if(we.isIndices) foreach(st;we.trans.s) if(auto de=cast(DefineExp)st) if(auto id=getIdFromComponent(unwrap(de.e2))) target(id);
			}
		});
		if(!r) visitDeep(e,v,(Expression x){ // (also a nested function that consumes it, e.g., `λ()⇒move(m)`, also where its copy is made from the definition, which is not analyzed)
			if(auto ce=cast(CallExp)x) if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") visitStm(ce.arg,(Expression y){ if(auto id=cast(Identifier)y) target(id); });
			if(auto id=cast(Identifier)x) if(id.moved) target(id);
		});
		if(!r) visitStm(e,(Expression x){ // (or that updates it, e.g., `λ(){ m+=1; return m; }` or `λ(){ t[1]=1; return t; }`, see `consumedNames`)
			if(!cast(LambdaExp)x&&!cast(FunctionDef)x) return;
			SetX!Id consumed,other;
			consumedNames(x,consumed,other);
			if(v in consumed||v in other) r=true;
		});
		return r;
	}
	static CompoundExp[] blocks(Expression e){ // (in the same order for a statement and its copy)
		if(auto ce=cast(CompoundExp)e) return [ce];
		if(auto ite=cast(IteExp)e) return ite.othw?[ite.then,ite.othw]:[ite.then];
		if(auto fe=cast(ForExp)e) return [fe.bdy];
		if(auto we=cast(WhileExp)e) return [we.bdy];
		if(auto re=cast(RepeatExp)e) return [re.bdy];
		if(auto dw=cast(DoWhileExp)e) return dw.reset?[dw.bdy,dw.reset]:[dw.bdy];
		if(auto we=cast(WithExp)e) return [we.trans,we.bdy];
		return [];
	}
	Id[] vars;
	foreach(v;captures) if(changes(cpy,v)) vars~=v;
	if(!vars.length) return;
	vars.sort!((a,b)=>a.str<b.str);
	void process(CompoundExp o,CompoundExp c){
		if(o.s.length!=c.s.length) return;
		foreach(i;0..c.s.length){
			if(!vars.any!(v=>changes(c.s[i],v))) continue;
			auto rest=c.s[i..$];
			if(o.s.any!(s=>definitelyReturns(s))&&!rest.any!(s=>containsReturn(s))){ // (the rest of the block aborts, or the change is after a statement that aborts, which the analysis of the loop checked, e.g., `t[1]+=1` after `assert(false)`)
				Expression[] defs;
				foreach(v;vars){
					if(!rest.any!(s=>changes(s,v))) continue;
					auto nv=freshName();
					foreach(s;rest) visitDeep(s,v,(Expression x){ if(auto id=cast(Identifier)x) if(id.id==v) id.id=nv; }); // (also in nested functions, e.g., `g:=λ()⇒dup(m);` after `m+=2;`)
					auto loc=c.s[i].loc;
					defs~=mk!DefineExp(loc,mk!Identifier(loc,nv),mk!CallExp(loc,mk!Identifier(loc,Id.s!"dup"),mk!Identifier(loc,v),false,false));
				}
				LambdaExp[] lambdas;
				foreach(s;rest) visitDeep(s,Id.init,(Expression x){ if(auto le=cast(LambdaExp)x) lambdas~=le; });
				foreach_reverse(le;lambdas) le.orig=le.fd.copy(); // (its copies are made from `orig`, see `LambdaExp.copyImpl`; the nested ones first, as the copy of a definition copies its lambdas from theirs)
				c.s=c.s[0..i]~defs~rest;
				return;
			}
			auto ob=blocks(o.s[i]),cb=blocks(c.s[i]);
			if(ob.length==cb.length) foreach(k;0..cb.length) process(ob[k],cb[k]);
		}
	}
	process(orig,cpy);
}
static if(language==silq)
bool containsUnionConversion(Expression e){ // (e.g., a decay, see `ast.semantic_.decayTypeMentions`: its witness can be a variable whose components the code reads, e.g., `t` for `z:=vector(t[0],0:𝔹); z:=z:⋃[t:!ℕ^2]. 𝔹^t[0];`, which the copies of a split loop then read as a whole, see `splitLoop`: the stand-in of a logged component, e.g., `[t[0]]`, does not have the type of the variable)
	bool r=false;
	visitStm(e,(Expression x){ if(auto tae=cast(TypeAnnotationExp)x) if(cast(UnionTy)tae.type) r=true; });
	return r;
}
static if(language==silq)
SetX!Id indexedInTypesOf(Expression e){ // (the variables whose components the types of the values of `e` mention, e.g., `t` for `z:=vector(t[0],0:𝔹);`: the analysis of the copies of a split loop generalizes these types at merges, where the stand-in of a logged component, e.g., `[t[0]]`, does not have the type of the variable, so the witness of the union would not either, e.g., `⋃[w:!ℕ[]]. 𝔹^w[0]` for `z` in place of `⋃[w:!ℕ^2]. 𝔹^w[0]`, see `splitLoop` and `containsUnionConversion`)
	SetX!Id r;
	void visitType(Expression t){
		visitStm(t,(Expression x){
			if(auto ut=cast(UnionTy)x){ visitType(ut.dom); visitType(ut.cod); } // (types without components, see `UnionTy.componentsImpl`)
			else if(auto pt=cast(ProductTy)x){ visitType(pt.dom); visitType(pt.cod); }
			else if(auto ie=cast(IndexExp)x){
				Expression root=ie.e;
				while(auto je=cast(IndexExp)root) root=je.e;
				if(auto id=cast(Identifier)root) r.insert(varName(id));
			}
		});
	}
	visitStm(e,(Expression x){ if(x.type) visitType(x.type); });
	return r;
}
static if(language==silq)
bool containsDoWhile(Expression e){ // (not supported by `splitLoop`)
	bool r=false;
	visitStm(e,(Expression x){ if(cast(DoWhileExp)x) r=true; });
	return r;
}
bool hasReturningLoop(Expression e){ // (a loop that contains a `return`)
	bool r=false;
	visitStm(e,(Expression x){ if(isLoopStatement(x)&&containsReturn(x)) r=true; });
	return r;
}
bool hasAbortingLoop(Expression e){ // (a loop that contains a branch that aborts by `assert(false)`)
	bool r=false;
	visitStm(e,(Expression x){ if(isLoopStatement(x)&&containsAbort(x)) r=true; });
	return r;
}
bool startsPostponing(FunctionDef fd){ // (`fd` has no loops with returns, and `--remove-loops` cannot lower one in which a branch aborts, whose code can then run after the loop, see `erpPostponing`, e.g., `x:=X(x); assert(false);` after `t:=!x;` in `for i in 0..n{ if i=k{ x:=X(x); assert(false); } y⊕=t; }`)
	return astopt.removeLoops&&!inReversalSource(fd)&&fd.erpStage==0&&!fd.keepLoops&&!(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes)
		&&fd.origBody_&&fd.loc.rep.ptr&&fd.loc.rep.ptr !in erpPostponing&&hasAbortingLoop(fd.origBody_);
}
bool hasLoopWithReturn(Expression e,bool exiting=false,bool nestedNeeds=true){ // (`exiting`: one that may also exit normally, whose lowering absorbs the code after it, see `LoopContinuation`, not one after which that code is not reached, e.g., `while true { if k { return x; } }`; also a loop that needs the code after it, see `continuationLoops`, unless `!nestedNeeds` and it is within another loop, whose function provides that code, see `returnShape` in `lowerLoopImpl`)
	bool r=false;
	void visit(Expression root,bool inLoop){
		visitStmSkip(root,(Expression x){
			if(!isLoopStatement(x)) return true;
			if(containsReturn(x)&&!(exiting&&endsWithReturn(x))||(nestedNeeds||!inLoop)&&x.loc.rep.ptr&&x.loc.rep.ptr in continuationLoops) r=true;
			if(inLoop||nestedNeeds) return true;
			visit(x,true);
			return false;
		});
	}
	visit(e,false);
	return r;
}
// whether `e` contains a loop that needs the code after it (see `continuationLoops`)
bool containsContinuationLoop(Expression e){
	if(!continuationLoops.length) return false;
	bool r=false;
	visitStm(e,(Expression x){
		if(isLoopStatement(x)&&x.loc.rep.ptr&&x.loc.rep.ptr in continuationLoops) r=true;
	});
	return r;
}
// loops whose lowering needs the code after them, as for loops with early returns, where it is not the rest of their block,
// e.g., a loop in a branch of a conditional whose rest does not end in a `return`, see `lowerLoopImpl`: the early-return
// elimination moves the code after the conditional into a join point, which the branches call at their ends (by location)
SetX!(const(char)*) continuationLoops;
// thrown by the lowering of a loop that needs the code after it (see `continuationLoops`) to analyze its function again with
// the early-return elimination, see `ast.semantic_.functionDefSemantic`
final class ContinuationRestart: Exception{
	FunctionDef fd;
	this(FunctionDef fd){ this.fd=fd; super("continuation restart"); }
}
// (for a loop that needs the code after it, which the rest of its block does not end in a `return`: if the blocks around it
// up to the body of its function are branches of conditionals under classical control, whose code after them the
// early-return elimination can move into join points, see `erpTransform`, also within the join points that it made already
// (e.g., for an earlier such loop: their function is analyzed again) and within the function of an enclosing loop (whose
// iterations then end in `return`s, see `returnShape` in `lowerLoopImpl`: the function that it lowers is analyzed again),
// and the analysis of the function has not reported errors so far, which it would report again, the function is analyzed
// again with the early-return elimination, once for each such loop (`continuationLoops`); otherwise, the lowering returns
// the values after the loop as for other loops, after which they may not be forgotten, e.g., within a `with` body)
static if(language==silq)
void restartForContinuation(Expression loop,Scope sc){
	auto key=loop.loc.rep.ptr;
	if(!key||key in continuationLoops) return;
	FunctionDef fd=null;
	for(Scope s=sc;s;){
		if(cast(RawProductScope)s){
			s=s.parentScope();
			continue;
		}
		auto bs=cast(BlockScope)s;
		if(!bs||bs.quantumControlled) return;
		if(auto fsc=cast(FunctionScope)bs.parentScope()){ // (the body of a function)
			if(Id.s!"silq-join" in fsc.fd.attributes){
				s=fsc.fd.scope_; // (a join point, which is in the block of its conditional, see `erpTransformImpl`)
				continue;
			}
			fd=fsc.fd;
			if(Id.s!"silq-loop" in fd.attributes){ // (the function of an enclosing loop, whose iterations then return the next ones, wherever the loop is, see `returnShape` in `lowerLoopImpl`: the function that it lowers is analyzed again)
				do fd=fd.scope_?fd.scope_.getFunction():null;
				while(fd&&(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes));
			}
			break;
		}
		auto ite=bs.isBranch?cast(IteExp)bs.conditional:null;
		if(!ite||!ite.cond.type||!ite.cond.type.isClassical()) return;
		s=bs.parentScope();
	}
	if(!fd||fd.erpStage==1||fd.erpStage==2&&!fd.erpOrigBody_) return;
	if(fd.errorsBeforeBody<0||sc.handler.errorsHere!=fd.errorsBeforeBody) return;
	continuationLoops.insert(key);
	throw new ContinuationRestart(fd);
}
// (renames the variables `names` in the copy `c` of analyzed code, also in its nested functions, the inverses of its `with` statements, its types and the witnesses that it declares)
Expression renameVariables(Expression c,MapSX!(Id,Id) names,scope bool delegate(Identifier) kept=null){ // (`kept`: identifiers that are not renamed)
	if(!names.length) return c;
	import ast.substitute:statementFreeVarsImpl,functionDefFreeVarsImpl;
	bool renames(Identifier y){ return y.id in names&&!(kept&&kept(y)); }
	statementFreeVarsImpl(c,(Identifier y){
		if(renames(y)) y.id=names[y.id];
		return 0;
	});
	void renameNested(FunctionDef fd){ // (nested functions can refer to definitions of `c`, e.g., to a local function of a loop body)
		if(fd.name) if(auto t=names.getPtr(fd.name.id)) fd.name.id=*t;
		functionDefFreeVarsImpl(fd,(Identifier y){
			if(renames(y)) y.id=names[y.id];
			return 0;
		});
	}
	walkShallow(c,(Expression x){
		if(auto fd=cast(FunctionDef)x){
			renameNested(fd);
			updateLambdaDefinitions(fd);
		}
		if(auto le=cast(LambdaExp)x){
			renameNested(le.fd);
			updateLambdaDefinition(le);
		}
		if(auto id=cast(Identifier)x) if(renames(id)) id.id=names[id.id];
		if(auto le=cast(LetExp)x) if(le.isForward(true)){ // (its definition is not a component)
			auto id=cast(Identifier)le.e,did=cast(Identifier)(cast(DefineExp)le.s.s[0]).e1;
			if(auto t=names.getPtr(id.id)) id.id=did.id=*t;
		}
		static if(language==silq){ // (the witnesses that the copies declare, see `ast.semantic_.openUnions`)
			Id[] renamed(Id[] ids){ return ids.any!(w=>w in names)?ids.map!(w=>names.get(w,w)).array:ids; }
			if(auto de=cast(DefineExp)x) de.witnessNames=renamed(de.witnessNames);
			if(auto ae=cast(AssignExp)x) ae.witnessNames=renamed(ae.witnessNames);
			if(auto oe=cast(OpenExp)x) oe.witnessNames=renamed(oe.witnessNames);
			if(auto ite=cast(IteExp)x){ // (the witnesses that its merge declares and their merged variables, see `ast.scope_.Scope.mergeWitnesses`)
				ite.mergeWitnessNames=renamed(ite.mergeWitnessNames);
				ite.mergeWitnessVars=renamed(ite.mergeWitnessVars);
			}
		}
	});
	walkShallow(c,(Expression x){ // (the inverses of `with` statements)
		if(auto we=cast(WithExp)x) if(we.itrans)
			walkShallow(we.itrans,(Expression y){
				if(auto le=cast(LambdaExp)y) updateLambdaDefinition(le); // (as in the copy itself: later copies are made from the renamed definition)
				if(auto id=cast(Identifier)y) if(renames(id)) id.id=names[id.id];
			});
	});
	void ren(Expression y){
		visitStm(y,(Expression z){
			if(auto id=cast(Identifier)z) if(renames(id)) id.id=names[id.id];
			if(cast(UnionTy)z||cast(ProductTy)z) z.freeIdentifiersImpl((Identifier id){ // (types without components, see `UnionTy.componentsImpl`: their free variables, e.g., the witness `c₍₄₎` of an earlier decay in `⋃[j:!ℕ]. 𝔹^(c₍₄₎+j+1)`)
				if(renames(id)) id.id=names[id.id];
				return 0;
			});
		});
	}
	walkShallow(c,(Expression x){ // (types)
		if(auto tae=cast(TypeAnnotationExp)x) ren(tae.t);
		else if(auto ce=cast(CallExp)x){ if(ce.isSquare) ren(ce.arg); }
		else if(auto de=cast(DefineExp)x){ if(de.openedUnion) ren(de.openedUnion); }
		else if(auto ae=cast(AssignExp)x){ if(ae.openedUnion) ren(ae.openedUnion); }
		else if(auto oe=cast(OpenExp)x) if(oe.openedUnion) ren(oe.openedUnion);
	});
	return c;
}
// (the definitions of the body of a `do`-`while` loop that are available after it, see `liftedExitDefinitions`: for an inner loop
// of the body of an enclosing one, `parent`, the values that are available after it are available after the enclosing loop as
// the enclosing body has them after it, statement `index`)
// (inserts `stm` into the block within `root` that has the statement `target`, before or after it)
private bool insertStatement(Expression root,Expression target,Expression stm,bool after){
	bool done=false;
	void rec(Expression e){
		if(done||!e||cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(auto ce=cast(CompoundExp)e) foreach(k,x;ce.s) if(x is target){
			auto at=k+(after?1:0);
			ce.s=ce.s[0..at]~stm~ce.s[at..$];
			done=true;
			return;
		}
		foreach(c;e.components) rec(c);
	}
	rec(root);
	return done;
}
static if(language==silq)
struct ExitSnapshot{ // (a copy of the value of a classical variable that the lowering of a `do`-`while` loop keeps before or after a statement of the body, for a definition that it computes again after the loop, see `ExitDefinitions.snapshot`, or the result of a call of the statement that it evaluates before the statement, see `ExitDefinitions.extracted`)
	Expression stm;
	bool after;
	Id var,name;
	Expression type;
	CallExp call;
}
static if(language==silq)
private final class ExitDefinitions{
	DoWhileExp loop;
	ExitDefinitions parent;
	size_t index;
	size_t[] path; // (the indices of the statements of the enclosing bodies, which order the definitions that are computed again)
	Expression[] stms;
	MapSX!(Id,Declaration) exitDecls;
	SetX!Id[] laterAt; // (names that the rest of the body after each statement or the condition change)
	MapSX!(Id,Id)[] witnessAt; // (witnesses of the decays after each statement of variables that do not change in between, which have their values at the statement)
	SetX!Id* paramNames,changed,recomputed; // (of the outermost loop, see `liftedExitDefinitions`)
	bool keepsSnapshots; // (of the outermost loop, see `snapshot`)
	ExitSnapshot[] snapshots;
	static struct Key{ size_t k; Id v; }
	static struct Entry{ // (a definition of a body that is computed again for others, see `chainDefinition`: of `v` by `stms[k]`, also by a component of a definition of a tuple, see `definition`)
		ExitDefinitions ctx; size_t k; Id v;
		Key key(){ return Key(k,v); }
	}
	MapSX!(Key,bool) entryOk;
	MapX!(Key,MapSX!(Id,Id)) renamesAt;
	MapX!(Key,Q!(CallExp,Id)[]) callsAt; // (the calls whose results the definitions read from copies, see `extracted`)
	MapX!(Key,Entry[]) chainAt;
	MapX!(Key,Id) freshOf;
	static Expression definition(Expression st,Id v){ // (the value that `st` defines `v` as, if it is a definition of `v` or a definition of a tuple from a tuple that defines it by a component, e.g., `c` for `(k,c):=(k+1,c)`, whose components read the values before it, see `readsAvailable`)
		auto de=cast(DefineExp)st;
		if(!de) return null;
		if(auto id=cast(Identifier)de.e1) return id.meaning&&varName(id)==v?de.e2:null;
		auto ltpl=cast(TupleExp)de.e1,rtpl=cast(TupleExp)de.e2;
		if(!ltpl||!rtpl||ltpl.e.length!=rtpl.e.length||de.decay||de.witnesses.length) return null;
		Expression r=null;
		foreach(j,c;ltpl.e){
			auto id=cast(Identifier)c;
			if(!id||!id.meaning) return null;
			if(varName(id)==v){
				if(r) return null;
				r=rtpl.e[j];
			}
		}
		return r;
	}
	static Id[] definedVariables(DefineExp de){ // (by `de`, see `definition`)
		Id[] r;
		if(auto id=cast(Identifier)de.e1){ if(id.meaning) r~=varName(id); }
		else if(auto tpl=cast(TupleExp)de.e1) foreach(c;tpl.e) if(auto id=cast(Identifier)c) if(id.meaning) r~=varName(id);
		return r;
	}
	MapX!(size_t,ExitDefinitions) inners;
	this(DoWhileExp loop,ExitDefinitions parent,size_t index){
		this.loop=loop;
		this.parent=parent;
		this.index=index;
		if(parent) path=parent.path~index;
		foreach(d;loop.exitScope.mergedVars) if(d.mergedInto.name) exitDecls[d.mergedInto.name.id]=d.mergedInto;
		MapSX!(Id,Id) merged; // (the witnesses that the merges after the branches that continue declare for those of the branches, see `continuing`)
		stms=continuing(flattenStatementBlocks(loop.bdy.s.dup),merged);
		laterAt=new SetX!Id[](stms.length);
		witnessAt=new MapSX!(Id,Id)[](stms.length);
		SetX!Id later;
		MapSX!(Id,Id) witnessOf;
		writes(loop.cond,later);
		foreach_reverse(i,st;stms){
			laterAt[i]=later.dup;
			witnessAt[i]=witnessOf.dup;
			Id var;
			auto w=decayWitness(st,var);
			if(w!=Id.init){
				witnessOf[var]=merged.get(w,w);
				later.insert(var); // (the update that the decay is for changes the variable after it, also where the body does not contain the update, e.g., in a recomputation of loop slicing, which reads the values of the variable from the log, see `sliceLoop`: the earlier statements read the value that the witness has)
				continue;
			}
			SetX!Id changes;
			writes(st,changes);
			foreach(x;changes){
				later.insert(x);
				witnessOf.remove(x);
			}
		}
	}
	static Expression[] continuing(Expression[] stms,ref MapSX!(Id,Id) merged){ // (the statements of a branch whose other branch diverges run whenever the body continues after the `if`; `merged`: the witnesses of the merge for those of the branch, which have the same values, e.g., `j₍₈₎` for the witness `j₍₆₎` of the decay of `(x,g)` in `if true { j+=1; } else { j+=1; }`)
		Expression[] r;
		foreach(x;stms){
			if(auto ite=cast(IteExp)x) if(ite.othw){
				auto t=definitelyReturns(ite.then),o=definitelyReturns(ite.othw);
				if(t!=o){
					r~=ite.cond; // (for what it consumes)
					auto b=t?ite.othw:ite.then;
					if(auto bs=cast(BlockScope)b.blscope_) foreach(mw;bs.mergeWitnesses) if(auto id=cast(Identifier)mw[1]) if(id.meaning&&id.meaning.name&&isUnionWitness(id.meaning)&&mw[0].name) merged[id.meaning.name.id]=mw[0].getId;
					r~=continuing(b.s,merged);
					continue;
				}
			}
			r~=x;
		}
		return r;
	}
	static void writes(Expression e,ref SetX!Id changes){ // (names that `e` changes)
		void lhs(Expression l){
			if(auto ce=cast(CallExp)l){ // (a reversed call changes its arguments, except those that it only reads, e.g., `n` in `dup[qtype](uint[n]):=w`, the inverse of `with { const w:=uint[n]; } do { … }`)
				visitStm(ce.arg,(Expression y){ if(auto id=cast(Identifier)y) if(!id.constLookup&&!id.implicitDup) changes.insert(varName(id)); });
				return;
			}
			visitStm(l,(Expression y){ if(auto id=cast(Identifier)y) changes.insert(varName(id)); });
		}
		visitStm(e,(Expression x){
			if(auto de=cast(DefineExp)x) lhs(de.e1);
			else if(auto ae=cast(AAssignExp)x) lhs(ae.e1);
			else if(auto fe=cast(ForgetExp)x) lhs(fe.var);
			else if(auto we=cast(WithExp)x){ if(we.itrans) writes(we.itrans,changes); } // (e.g., a component replacement)
			else if(auto id=cast(Identifier)x) if(id.type&&!id.type.isClassical()&&!id.constLookup&&!id.implicitDup) changes.insert(varName(id));
		});
	}
	Expression reopened(size_t j,Q!(Id,Expression,DefineExp)[] replays,out Id[] lhs){ // (the decay `stms[j]` for a lowering that computes the values that it defines again after the loop by their earlier definitions, which do not read its witness: it opens them with the witness of the last iteration, which the call declares, so that they have the types of the versions after the loop, e.g., in a recomputation of loop slicing, which reads the logged values of the variables whose updates the decays are for, see `sliceLoop`; `lhs`: the variables that it opens, the others are in the result of the function)
		static if(language==silq){
			Id var;
			auto w=decayWitness(stms[j],var);
			if(w==Id.init||w !in exitDecls||w in laterAt[j]) return null;
			auto de=cast(DefineExp)stms[j];
			Id[] all;
			if(auto id=cast(Identifier)de.e1) all~=varName(id);
			else if(auto tpl=cast(TupleExp)de.e1){
				foreach(c;tpl.e){
					auto id=cast(Identifier)c;
					if(!id) return null;
					all~=varName(id);
				}
			}else return null;
			lhs=all.filter!(x=>replays.any!(r=>r[0]==x)).array;
			if(!lhs.length||lhs.any!(x=>x !in exitDecls||x in laterAt[j])) return null;
			if(replays.any!(r=>r[0]!=Id.init&&r[1].freeIdentifiers.any!(id=>id.id==w))) return null; // (e.g., `x:=vector(m+j₍₅₎,1:𝔹)` for `x:=vector(m+j,1:𝔹)` with the witness `j₍₅₎` of the decay for `j+=1`, see `witnessAt`)
			if(de.opened.length!=2) return null;
			Expression type=de.opened[0];
			auto ut=cast(UnionTy)type;
			if(all.length>1){ // (of the components that it opens)
				auto tt=ut?cast(TupleTy)ut.cod:null;
				if(!tt||tt.length!=all.length) return null;
				Expression[] types;
				foreach(i,x;all) if(lhs.canFind(x)) types~=tt[i];
				type=unionTy(ut.name,ut.dom,types.length==1?types[0]:tupleTy(types));
			}
			foreach(id;type.freeIdentifiers) if(id.id in laterAt[j]||!(ut&&id.id==ut.name)&&!id.meaning) return null;
			Expression[] uses;
			foreach(x;lhs){
				auto use=new Identifier(x);
				use.loc=de.loc;
				uses~=use;
			}
			auto tae=new TypeAnnotationExp(uses.length==1?uses[0]:new TupleExp(uses),type,TypeAnnotationType.annotation);
			tae.loc=de.loc;
			if(auto tpl=cast(TupleExp)tae.e) tpl.loc=de.loc;
			auto oe=mk!OpenExp(de.loc,tae);
			oe.witnessNames=[w];
			oe.openedArray=!!cast(ArrayTy)type;
			oe.declares=false;
			return oe;
		}else return null;
	}
	static Id decayWitness(Expression st,out Id var){ // (of a decay for an update of `var`, which changes the types of the values that it defines, but not the values: its witness has the value of `var` before the update, see `DefineExp.decayOf`)
		auto de=cast(DefineExp)st;
		if(!de||!de.decay||de.decayOf==Id.init||de.witnesses.length!=1||!de.witnesses[0].name) return Id.init;
		var=de.decayOf;
		return de.witnesses[0].name.id;
	}
	ExitDefinitions inner(size_t k){ // (of the inner loop `stms[k]`)
		if(k in inners) return inners[k];
		auto root=this;
		while(root.parent) root=root.parent;
		auto dw=cast(DoWhileExp)stms[k];
		auto r=dw&&dw.exitScope&&!root.recomputed?new ExitDefinitions(dw,this,k):null; // (not for the recomputations of loop slicing, which read logged values)
		inners[k]=r;
		return r;
	}
	Entry exitDefinition(Id v){ // (the definition of the body whose value `v` has after the loop, also within an inner loop of the body, if any)
		foreach_reverse(k,st;stms){
			if(v in laterAt[k]) return Entry.init;
			Id var;
			if(decayWitness(st,var)!=Id.init) continue;
			if(definition(st,v)) return Entry(this,k,v);
			if(auto fd=cast(FunctionDef)st) if(fd.name&&fd.name.id==v&&!fd.isSemError()) return Entry(this,k,v);
			if(auto ictx=inner(k)) if(v in ictx.exitDecls){
				auto e=ictx.exitDefinition(v);
				if(e.ctx) return e;
			}
			SetX!Id changes;
			writes(st,changes);
			if(v in changes) return Entry.init;
		}
		return Entry.init;
	}
	bool available(size_t i,Id v,Declaration meaning,Expression type,ref MapSX!(Id,Id) renames,ref Entry[] chain,bool after=false){ // (whether the value of `v` that `stms[i]` reads, or that it has after `stms[i]`, an inner loop, is available after the outermost loop: unchanged, as the witness of a later decay, see `witnessAt`, or computed again by an earlier definition, see `chainDefinition`; `renames`: the names in the copy after the loop, `chain`: the definitions that it needs)
		bool outside=meaning&&meaning.scope_&&!meaning.scope_.isNestedIn(loop.bdy.blscope_);
		if(v !in laterAt[i]){
			if(!parent){
				if(v in *paramNames||v in exitDecls||outside&&v !in *changed) return true; // (a variable from before the loop that the loop does not change, which the function captures, e.g., `m` for `b:=𝔹^m`)
			}else if(v in exitDecls||outside) return parent.available(index,v,meaning,type,renames,chain,true); // (the enclosing body has it after this loop)
		}else if(auto w=witnessAt[i].getPtr(v)) if(*w in exitDecls&&*w !in laterAt[i]){ // (e.g., `n₍₅₎` for `n` in `x:=vector(n,1:𝔹)` before `(g,y):=(g,y):⋃[n:!ℕ]. (𝟙 → 𝔹^n) × 𝔹^n; n+=1;`)
			if(!parent){
				renames[v]=*w;
				return true;
			}
			if(parent.available(index,*w,exitDecls[*w],typeForDecl(exitDecls[*w]),renames,chain,true)){
				renames[v]=renames.get(*w,*w);
				return true;
			}
		}
		auto e=chainDefinition(after?i+1:i,v);
		if(!e.ctx){
			auto name=snapshot(i,v,type,after);
			if(name==Id.init) return false;
			renames[v]=name;
			return true;
		}
		renames[v]=e.ctx.freshOf[e.key];
		if(!chain.canFind(e)) chain~=e;
		return true;
	}
	Id snapshot(size_t i,Id v,Expression type,bool after){ // (a copy of the classical value of `v` before or after `stms[i]`, which the function of the outermost loop returns, e.g., of `j` in `x:=vector(m+1,(j==0):𝔹)` before `j+=1`, where no type mentions `j`, so that no decay keeps its value)
		auto root=this;
		while(root.parent) root=root.parent;
		if(!root.keepsSnapshots||!type||!type.isClassical()||cast(FunTy)type||isTypeTy(type)||isQNumeric(type)||type.freeIdentifiers.any!(x=>true)) return Id.init;
		foreach(x;root.snapshots) if(x.stm is stms[i]&&x.after==after&&x.var==v) return x.name;
		auto r=ExitSnapshot(stms[i],after,v,freshName(),type);
		root.snapshots~=r;
		return r.name;
	}
	bool hiddenOuter(Declaration m){ // (a variable from before the loop that a variable of the body of its name hides, which the loop does not change: its value is available, e.g., the generic parameter `n` in the type argument `𝔹^n` of `dup(x)` for `g:=λ()qfree⇒dup(x)` before `n:=m;`, not the value of the `n` of the body)
		if(!m||!m.name||!m.scope_||m.scope_.isNestedIn(loop.bdy.blscope_)) return false;
		auto d=exitDecls.get(m.name.id,null);
		return d&&d.canonicalSource !is m.canonicalSource;
	}
	bool readsAvailable(size_t i,Id name,Expression value,ref MapSX!(Id,Id) renames,ref Entry[] chain,Q!(CallExp,Id)[] calls=null){ // (whether the values that `value` of `stms[i]` reads are available after the outermost loop, see `available`, besides those that `calls` read, see `extracted`)
		SetX!Expression inCalls;
		foreach(c;calls) visitStm(c[0],(Expression y){ inCalls.insert(y); });
		SetX!Id definedHere; // (the other variables that a definition of a tuple defines, whose values before it its components read, e.g., `k` for `c` in `(k,c):=(k+1,𝔹^k)`, see `definition`)
		if(auto de=cast(DefineExp)stms[i]) if(cast(TupleExp)de.e1) foreach(x;definedVariables(de)) if(x!=name) definedHere.insert(x);
		foreach(fv;value.freeIdentifiers){
			if(fv in inCalls) continue;
			if(fv.meaning&&fv.meaning.isToplevelDeclaration()) continue;
			if(hiddenOuter(fv.meaning)) continue; // (unchanged, see `hiddenOuter`)
			auto v=varName(fv);
			if(v in renames) continue;
			if(!parent&&recomputed&&fv.type&&fv.type.isClassical()&&!cast(FunTy)fv.type&&!isTypeTy(fv.type)&&!isQNumeric(fv.type)&&v !in *recomputed) continue; // (logged, see `recomputed`)
			if(v in definedHere){ // (the value before the definition, by an earlier definition or a copy, as for a variable that the rest of the body changes, see `available`)
				auto e=chainDefinition(i,v);
				if(!e.ctx){
					auto copy=snapshot(i,v,fv.type,false);
					if(copy==Id.init) return false;
					renames[v]=copy;
					continue;
				}
				renames[v]=e.ctx.freshOf[e.key];
				if(!chain.canFind(e)) chain~=e;
				continue;
			}
			if(v==name){ // (the definition consumes the previous version, which is available after the loop only by an earlier definition of the body that is computed again as well, see `chainDefinition`, e.g., `b:=𝔹^m` for `b:=b`)
				if(auto de=cast(DefineExp)stms[i]) if(de.decay) return false; // (not for a decay, whose value the function returns, e.g., `x:=x:⋃[j:!ℕ]. 𝔹^(m+j+1)` for `j+=1` after `x:=vector(m+j+1,…)`, see `reopened`)
				auto e=chainDefinition(i,v);
				if(!e.ctx) return false;
				renames[v]=e.ctx.freshOf[e.key];
				if(!chain.canFind(e)) chain~=e;
				continue;
			}
			if(!available(i,v,fv.meaning,fv.type,renames,chain)) return false;
		}
		return true;
	}
	Entry chainDefinition(size_t i,Id v){ // (the definition of the body of the value of `v` that `stms[i]` reads, also within an inner loop of the body, if it can be computed again after the loop, see `entry`, e.g., `x:=vector(n,1:𝔹)` for `g:=λ()qfree⇒dup(x)` after `x` is forgotten or measured)
		foreach_reverse(k;0..i){
			Id var;
			if(decayWitness(stms[k],var)!=Id.init) continue;
			if(definition(stms[k],v)) return entry(k,v);
			if(auto ictx=inner(k)) if(v in ictx.exitDecls){
				auto e=ictx.exitDefinition(v);
				if(e.ctx&&definition(e.ctx.stms[e.k],e.v)) return e.ctx.entry(e.k,e.v);
			}
			SetX!Id changes;
			writes(stms[k],changes);
			if(v in changes) return Entry.init;
		}
		return Entry.init;
	}
	Entry entry(size_t k,Id v){ // (`stms[k]` as a definition of `v` that is computed again for others: it performs only `qfree` calls, besides calls whose results the function keeps, see `extracted`, and reads values that are available, see `readsAvailable`)
		auto key=Key(k,v);
		if(auto ok=entryOk.getPtr(key)) return *ok?Entry(this,k,v):Entry.init;
		auto de=cast(DefineExp)stms[k];
		auto value=definition(de,v);
		MapSX!(Id,Id) renames;
		Entry[] chain;
		Q!(CallExp,Id)[] calls;
		bool ok=!de.decay&&!de.witnesses.length;
		if(ok&&!(hasOnlyQfreeCalls(value)&&readsAvailable(k,v,value,renames,chain))){
			renames.clear();
			chain=null;
			calls=extracted(k,value);
			ok=calls.length&&readsAvailable(k,v,value,renames,chain,calls);
		}
		entryOk[key]=ok;
		if(!ok) return Entry.init;
		renamesAt[key]=renames;
		chainAt[key]=chain;
		if(calls.length) callsAt[key]=calls;
		freshOf[key]=freshName();
		return Entry(this,k,v);
	}
	Q!(CallExp,Id)[] extracted(size_t i,Expression value){ // (the calls of `value` of `stms[i]` that are not `qfree` and have classical results of types without free variables, which the function of the outermost loop evaluates before the statement and keeps, if the rest of `value` performs only `qfree` calls and they do not consume what the rest reads, with the names of the copies, e.g., `measure(H(0:𝔹))` in `x:=vector(n,measure(H(0:𝔹)):𝔹)`; `null` if not possible)
		auto root=this;
		while(root.parent) root=root.parent;
		if(!root.keepsSnapshots) return null;
		CallExp[] calls;
		bool ok=true;
		void rec(Expression e){
			if(!ok||cast(FunctionDef)e||cast(LambdaExp)e) return;
			if(auto ce=cast(CallExp)e) if(auto ft=cast(ProductTy)ce.e.type) if(ft.annotation<Annotation.qfree){
				auto t=ce.type;
				if(!t||!t.isClassical()||cast(FunTy)t||isTypeTy(t)||isQNumeric(t)||t.freeIdentifiers.any!(x=>true)) ok=false;
				else calls~=ce;
				return;
			}
			if(auto vfe=cast(VectorForExp)e) if(vfe.fd) if(auto ft=cast(ProductTy)typeForDecl(vfe.fd)) if(ft.annotation<Annotation.qfree){ ok=false; return; }
			foreach(c;e.components) rec(c);
		}
		rec(value);
		if(!ok||!calls.length) return null;
		SetX!Expression inCalls,free;
		SetX!Id consumed;
		foreach(fv;value.freeIdentifiers) free.insert(fv);
		foreach(ce;calls) visitStm(ce,(Expression y){
			inCalls.insert(y);
			if(auto id=cast(Identifier)y){
				if(id.type&&!id.constLookup&&!id.implicitDup) consumed.insert(varName(id)); // (also a classical value that the call moves, e.g., `j` in `j+g(move(j))`, which the rest reads before the call)
				if(id.meaning&&!id.meaning.isToplevelDeclaration()&&id !in free) ok=false; // (bound within the statement, e.g., by a `let` expression)
			}
			if(auto le=cast(LambdaExp)y) if(le.fd&&le.fd.fscope_) foreach(c;le.fd.capturedDecls) if(c.name&&c in le.fd.captures&&le.fd.isConsumedCapture(c)) consumed.insert(c.name.id); // (what a lambda consumes by capturing it, as in `sliceLoop`)
		});
		visitStm(value,(Expression x){ if(auto id=cast(Identifier)x) if(x !in inCalls&&varName(id) in consumed) ok=false; });
		if(!ok) return null;
		Q!(CallExp,Id)[] r;
		foreach(ce;calls){
			auto name=freshName();
			root.snapshots~=ExitSnapshot(stms[i],false,Id.init,name,ce.type,ce);
			r~=q(ce,name);
		}
		return r;
	}
	static Expression copyOf(Expression e,MapSX!(Id,Id) renames,Q!(CallExp,Id)[] calls){ // (renamed, with copies of results of calls, see `extracted`)
		Expression.CopyArgs rargs;
		rargs.analyzedLambdas=true; // (see `lowerLoopImpl`)
		auto copies=new Expression[](calls.length);
		if(calls.length) rargs.postCopy=(Expression src,Expression cpy){ foreach(k,c;calls) if(c[0] is src) copies[k]=cpy; };
		auto r=e.copy(rargs);
		foreach(k,c;calls) if(auto cc=cast(CallExp)copies[k]) keepResult(cc,c[1]);
		return renameVariables(r,renames);
	}
	static void keepResult(CallExp cc,Id name){ // (the copy of a call reads the copy of its result instead, see `extracted`)
		cc.e=new Identifier(Id.s!"dup");
		cc.e.loc=cc.loc;
		cc.arg=new Identifier(name);
		cc.arg.loc=cc.loc;
		cc.isSquare=false;
		cc.isClassical_=false;
	}
	static Expression chainedValue(Expression value,MapSX!(Id,Id) renames,Entry[] chain,Q!(CallExp,Id)[] calls=null){ // (`let{ x₁:=…; … } in value`: the copies of the definitions that `value` needs, in the order in which the loops run them, and of `value`, renamed, see `available`)
		Entry[] all;
		void add(Entry e){
			if(all.canFind(e)) return;
			foreach(c;e.ctx.chainAt[e.key]) add(c);
			all~=e;
		}
		foreach(e;chain) add(e);
		all.sort!((a,b)=>cmp(a.ctx.path~a.k,b.ctx.path~b.k)<0);
		Expression[] defs;
		foreach(e;all){
			auto de=cast(DefineExp)e.ctx.stms[e.k];
			auto d=new DefineExp(new Identifier(e.ctx.freshOf[e.key]),copyOf(ExitDefinitions.definition(de,e.v),e.ctx.renamesAt[e.key],e.ctx.callsAt.get(e.key,null)));
			d.loc=d.e1.loc=de.loc;
			defs~=d;
		}
		auto rv=copyOf(value,renames,calls);
		if(!defs.length) return rv;
		auto le=new LetExp(new CompoundExp(defs),rv);
		le.loc=le.s.loc=value.loc;
		return le;
	}
}
// Lifted definitions of the body of a `do`-`while` loop that are available after it and that read only values that are available
// after it as well, which the rest of the body and the condition do not change, or that are witnesses of later decays or computed
// again by earlier definitions: they are computed again after the recursive function returns instead of being returned (the result
// of the function is not lifted), also those of the last iterations of inner `do`-`while` loops of the body
static if(language==silq)
Q!(Id,Expression,DefineExp)[] liftedExitDefinitions(DoWhileExp loop,Scope sc,ref SetX!Id paramNames,ref SetX!Id changed,SetX!Id* movedNames=null,bool namesOnly=false,SetX!Id* recomputed=null,ExitSnapshot[]* snapshots=null){ // (`namesOnly`: the values of function definitions are not converted; the definition, if it is not a function definition, e.g., for the witnesses of the values that it opens; `recomputed`: the definitions that the lowering of a recomputation of loop slicing computes again, which reads the other classical values from its logs, see `sliceLoop`; `snapshots`: the copies of values that the function of the loop keeps for the definitions, if it can, see `ExitDefinitions.snapshot`)
	alias Entry=ExitDefinitions.Entry;
	Q!(Id,Expression,DefineExp)[] r;
	auto top=new ExitDefinitions(loop,null,0);
	top.paramNames=&paramNames;
	top.changed=&changed;
	top.recomputed=recomputed;
	top.keepsSnapshots=!!snapshots;
	void consider(size_t i,Id name,Expression value,DefineExp def,Entry at){ // (`at`: the definition, `top.stms[i]` or within the inner loop `top.stms[i]`)
		auto decl=top.exitDecls.get(name,null);
		if(!decl||name in paramNames&&!(movedNames&&name in *movedNames)||name in top.laterAt[i]||r.canFind!(x=>x[0]==name)) return; // (a carried variable as well: its version at the exit is the definition)
		auto type=typeForDecl(decl);
		if(!type) return;
		bool typeValue=isTypeTy(type)||isQNumeric(type); // (a use needs the value, e.g., `x coerce a` with `a:=𝔹^n`)
		bool dependentFunction=cast(FunTy)type&&!weakenedExitType(type,changed)&&(type.isClassical()||sc.dependencyTracked(decl)&&!sc.getDependency(decl).isTop); // (its type cannot be expressed in the result of the function; a quantum one is forgotten in the function, e.g., `def g()⇒dup(x)` for `x:𝔹^n`)
		if(!typeValue&&!dependentFunction&&(type.isClassical()||!sc.dependencyTracked(decl)||sc.getDependency(decl).isTop)) return;
		if(cast(FunctionDef)value&&!dependentFunction&&type.isClassical()) return; // (one that captures quantum values is computed again, as a closure is, e.g., `def g()qfree⇒dup(x)` for `x:=vector(2,1:𝔹)`)
		bool ok=true;
		visitStm(loop.cond,(Expression x){ if(auto cid=cast(Identifier)x) if(varName(cid)==name) ok=false; });
		if(!ok) return;
		MapSX!(Id,Id) renames;
		Entry[] chain;
		Q!(CallExp,Id)[] calls;
		auto available=at.ctx.readsAvailable(at.k,name,value,renames,chain);
		if(!available&&typeValue){ // (by the values of the type variables of the loop body, whose versions that the value reads can be unavailable after the loop, e.g., `c` for `e:=c` after a `with` statement whose body defines `c` again)
			renames.clear();
			chain=null;
			value=unfoldTypeVariables(value,(Declaration d)=>d.scope_&&d.scope_.isNestedIn(loop.bdy.blscope_));
			available=at.ctx.readsAvailable(at.k,name,value,renames,chain);
		}
		if(!available||!hasOnlyQfreeCalls(value)){ // (it computes the same value again only if it performs only `qfree` calls, e.g., not `y:=vector(2,measure(H(0:𝔹)):𝔹)`, unless the function of the loop keeps the results of the others, see `ExitDefinitions.extracted`)
			if(cast(FunctionDef)value) return;
			renames.clear();
			chain=null;
			calls=at.ctx.extracted(at.k,value);
			if(!calls.length||!at.ctx.readsAvailable(at.k,name,value,renames,chain,calls)) return;
		}
		if(at.ctx !is top||renames.length||chain.length||calls.length){
			if(auto fd=cast(FunctionDef)value){
				import ast.reverse:functionValue;
				value=functionValue(fd,true); // (see below)
			}
			value=ExitDefinitions.chainedValue(value,renames,chain,calls);
		}
		if(auto fd=cast(FunctionDef)value) if(!namesOnly){
			import ast.reverse:functionValue;
			value=functionValue(fd,true); // (`let { def fresh(…)…; } in fresh`, whose lambdas are copied from their analyzed definitions, as are those of the other definitions, see `lowerLoopImpl`)
		}
		r=q(name,value,def)~r;
	}
	size_t[] positions; // (of the definitions of `r` in the body, as indices of the statements of the outermost body)
	bool[] nested; // (the definitions of `r` that are in an inner loop)
	foreach_reverse(i,st;top.stms){
		auto before=r.length;
		scope(exit) foreach(_;before..r.length){
			positions=i~positions;
			nested=!!top.inner(i)~nested;
		}
		if(auto de=cast(DefineExp)st){
			foreach(v;ExitDefinitions.definedVariables(de)) if(auto value=ExitDefinitions.definition(de,v)) consider(i,v,value,de,Entry(top,i,v)); // (also the components of a definition of a tuple, e.g., `c` in `(k,c):=(k+1,c)`)
		}else if(auto fd=cast(FunctionDef)st){
			if(!fd.name||fd.isSemError()) continue;
			consider(i,fd.name.id,fd,null,Entry(top,i,fd.name.id));
		}else if(auto we=cast(WithExp)st){ // (the type variables that its body defines, e.g., `c:=𝔹^m` for `x coerce c` after the loop; those that it defines from the variables of the transformation, which are not available after the loop, by their values, e.g., `t:=uint[n]` for `with { const w:=uint[n]; } do { t:=w; }` before `x:=6:t`, which is computed again as well, see `typeVariableValue`)
			static if(language==silq){
				import ast.reverse:definedNames;
				auto transNames=definedNames(we.trans);
				bool transLocal(Declaration d){ return d.name&&transNames.canFind(d.name.id)&&d.scope_&&d.scope_.isNestedIn(loop.bdy.blscope_); }
				auto bss=flattenStatementBlocks(we.bdy.s.dup);
				auto writtenAt=new SetX!Id[](bss.length+1); // (by each statement of the body, and by the transformation)
				foreach(j,bst;bss) ExitDefinitions.writes(bst,writtenAt[j]);
				ExitDefinitions.writes(we.trans,writtenAt[$-1]);
				SetX!Id later; // (the names that the rest of the body defines: their earlier definitions are not the ones at the exit)
				foreach_reverse(j,bst;bss){
					scope(exit) foreach(v;writtenAt[j]) later.insert(v);
					auto de=cast(DefineExp)bst;
					auto id=de?cast(Identifier)de.e1:null;
					if(!id||!id.meaning||!id.type||!isTypeTy(id.type)||varName(id) in later) continue;
					bool local(Declaration d){ return transLocal(d)||d.scope_&&d.scope_.isNestedIn(we.bdy.blscope_); } // (also the type variables of the body, by their values, e.g., `𝔹^m` for `c:=d` after `d:=𝔹^m`)
					bool loopLocal(Declaration d){ return local(d)||d.scope_&&d.scope_.isNestedIn(loop.bdy.blscope_); } // (also those of the loop body, e.g., `d` of an earlier `with` statement for `c:=dup(d)` after `d:=c`)
					bool changedWithin(Identifier x){ auto v=varName(x); return iota(writtenAt.length).any!(l=>l!=j&&v in writtenAt[l]); } // (the value reads the versions from before the `with` statement, see `readsAvailable`)
					foreach(wide;0..2){ // (`wide`: by the values of the type variables of the loop body as well, if the value cannot be computed again otherwise, e.g., where it mentions the version from before the `with` statement of a variable that the body of the statement changes)
						auto found=r.length;
						auto value=unfoldTypeVariables(de.e2,wide?&loopLocal:&local);
						MapSX!(Id,Expression) known; // (the classical values of the body by their known values, e.g., `m` for `n:=dup(m)`)
						foreach(x;value.freeIdentifiers) if(x.meaning&&!transLocal(x.meaning)&&local(x.meaning)&&x.type&&!isTypeTy(x.type)) if(auto kv=knownValueOf(x.meaning)) known[x.id]=kv;
						if(known.length) value=value.substitute(known).eval();
						if(value.freeIdentifiers.any!(x=>x.meaning&&transLocal(x.meaning))) continue;
						if(value.freeIdentifiers.any!(x=>x.meaning&&!x.meaning.isToplevelDeclaration()&&changedWithin(x))) continue;
						consider(i,varName(id),value,de,Entry(top,i,varName(id)));
						if(r.length>found) break;
					}
				}
			}
		}else if(auto ictx=top.inner(i)){ // (the definitions of its last iteration, in their order)
			Q!(Id,Entry)[] defs;
			foreach(name,_;ictx.exitDecls){
				if(name !in top.exitDecls) continue;
				auto e=ictx.exitDefinition(name);
				if(e.ctx) defs~=q(name,e);
			}
			defs.sort!((a,b)=>cmp(a[1].ctx.path~a[1].k,b[1].ctx.path~b[1].k)>0);
			foreach(d;defs){
				auto dst=d[1].ctx.stms[d[1].k];
				if(auto de=cast(DefineExp)dst){
					if(!de.witnesses.length) consider(i,d[0],ExitDefinitions.definition(de,d[0]),de,d[1]);
				}else consider(i,d[0],dst,null,d[1]);
			}
		}
	}
	static if(language==silq) if(!recomputed&&top.exitDecls.length){ // (the other quantum values with known dependencies, by the parts of the last iteration that compute them, e.g., `t` for `if a { t:=!b; } else { t:=dup(b); }` in the body or within a `with` statement of it)
		import ast.reverse:valueAfter,definedFunctions,flattened=flatten;
		auto body_=flattened(loop.bdy.s);
		SetX!Id changedByCondition;
		ExitDefinitions.writes(loop.cond,changedByCondition);
		Id copyOf(Expression st,Id v,Expression type){ // (see `ExitDefinitions.snapshot`, e.g., of `c` for `u` in `if c==0 { u:=!q; } else { u:=dup(q); } c+=1;`)
			if(!top.keepsSnapshots||cast(FunTy)type||isTypeTy(type)||isQNumeric(type)||type.freeIdentifiers.any!(x=>true)) return Id.init;
			foreach(x;top.snapshots) if(x.stm is st&&!x.after&&x.var==v) return x.name;
			auto x=ExitSnapshot(st,false,v,freshName(),type);
			top.snapshots~=x;
			return x.name;
		}
		bool available(Identifier x,Id name){
			if(x.meaning&&x.meaning.isToplevelDeclaration()) return true;
			auto v=varName(x);
			if(v==name||v in changedByCondition) return false;
			if(v in paramNames||v in top.exitDecls) return true;
			return v !in changed&&!(x.meaning&&!(x.meaning.scope_&&!x.meaning.scope_.isNestedIn(loop.bdy.blscope_)));
		}
		Id[] others;
		MapSX!(Id,Expression) values;
		MapX!(Id,size_t) definedAt; // (the last statement of the body that changes the variable)
		foreach(name,decl;top.exitDecls){
			if(name in paramNames||name in changedByCondition||r.canFind!(x=>x[0]==name)) continue;
			auto type=typeForDecl(decl);
			if(!type||type.isClassical()||isTypeTy(type)||isQNumeric(type)||!sc.dependencyTracked(decl)||sc.getDependency(decl).isTop) continue; // (also closures that capture quantum values)
			if(type.freeIdentifiers.any!(x=>!x.meaning||!x.meaning.isToplevelDeclaration())) continue;
			bool inCondition=false;
			visitStm(loop.cond,(Expression x){ if(auto cid=cast(Identifier)x) if(varName(cid)==name) inCondition=true; });
			if(inCondition) continue;
			auto value=valueAfter(name,type,body_,decl.loc,&copyOf);
			if(!value||!value.freeIdentifiers.all!(x=>available(x,name))) continue;
			others~=name;
			values[name]=value;
			foreach(i,st;top.stms){
				SetX!Id written;
				ExitDefinitions.writes(st,written);
				if(name in written||definedFunctions(st).canFind(name)) definedAt[name]=i;
			}
		}
		foreach(name;others){ // (in the order of the statements that define them, and for the same statement, after the definitions that they read)
			auto at=definedAt.get(name,top.stms.length);
			size_t k=0;
			foreach(i,p;positions) if(p<=at) k=i+1;
			r=r[0..k]~q(name,values[name],DefineExp.init)~r[k..$];
			positions=positions[0..k]~at~positions[k..$];
			nested=nested[0..k]~true~nested[k..$];
		}
		bool reads(size_t i,size_t j){ return r[i][1].freeIdentifiers.any!(x=>varName(x)==r[j][0]); }
		if(others.length) for(size_t i=0,n=0;i<r.length;i++,n=0) for(size_t j=i+1;j<r.length&&positions[j]==positions[i];j++) if(n<r.length&&reads(i,j)){ // (before the one that reads it)
			r=r[0..i]~r[j]~r[i..j]~r[j+1..$];
			nested=nested[0..i]~nested[j]~nested[i..j]~nested[j+1..$];
			n++;
			j=i;
		}
	}
	static if(language==silq) if(r.length) foreach_reverse(j,st;top.stms){ // (the decays of the values that are computed again, after their definitions, see `ExitDefinitions.reopened`)
		auto k=positions.countUntil!(p=>p>j);
		if(k<0) k=positions.length;
		Id[] lhs;
		if(auto oe=top.reopened(j,r[0..k],lhs)){
			if(iota(k).any!(l=>nested[l]&&lhs.canFind(r[l][0]))) continue; // (the copies of the definitions of inner loops have the types before the decays of the inner loops)
			r=r[0..k]~q(Id.init,cast(Expression)oe,cast(DefineExp)st)~r[k..$]; // (`Id.init`: it defines the variables of the left-hand side of the decay)
			positions=positions[0..k]~j~positions[k..$];
			nested=nested[0..k]~false~nested[k..$];
		}
	}
	if(snapshots){ // (those that the definitions read)
		SetX!Id used;
		foreach(x;r) foreach(id;x[1].freeIdentifiers) used.insert(id.id);
		*snapshots=top.snapshots.filter!(x=>x.name in used).array;
	}
	return r;
}
static if(language==silq)
private bool dropsMention(LambdaExp le){ // (the analyzed definition of `le` does not mention a name that its source mentions, e.g., `x` for `λ(y:!ℕ). x.length+y` with `x:!𝔹^m`, see `lowerLoopImpl`)
	import ast.substitute:functionDefFreeVarsImpl;
	SetX!Id mentioned;
	functionDefFreeVarsImpl(le.fd,(Identifier id){
		mentioned.insert(id.id);
		if(id.meaning&&id.meaning.name) mentioned.insert(id.meaning.name.id);
		return 0;
	});
	bool dropped=false;
	functionDefFreeVarsImpl(le.orig,(Identifier id){
		if(id.id in mentioned) return 0;
		dropped=true;
		return 1;
	});
	return dropped;
}
// the type in the result of a lowered `do`-`while` loop of a definition of the body of type `t` (`null` if not possible)
static if(language==silq)
Expression weakenedExitType(Expression t,ref SetX!Id changed){
	bool mentionsChanged(Expression t){
		foreach(id;t.freeIdentifiers)
			if(id.id in changed||id.meaning&&id.meaning.name&&id.meaning.name.id in changed) return true;
		return false;
	}
	t=unfoldTypeVariables(t,(Declaration d)=>d.name&&d.name.id in changed); // (through the type variables of the body, e.g., `x:a` after `a:=𝔹^n`)
	Expression rec(Expression t){
		if(!mentionsChanged(t)) return t;
		if(auto ft=isFixedIntTy(t)) return t.isClassical()?(ft.isSigned?ℤt(true):ℕt(true)):arrayTy(Bool(false)); // (a coercion between fixed-width integers has to go through a vector)
		if(auto vt=cast(VectorTy)t){ if(auto w=rec(vt.next)) return arrayTy(w); return null; }
		if(auto at=cast(ArrayTy)t){ if(auto w=rec(at.next)) return arrayTy(w); return null; }
		if(auto tt=cast(TupleTy)t) return mapComponents!rec(tt);
		return null;
	}
	return rec(t);
}
// as `weakenedExitType`, for a union without its witnesses, e.g., `𝔹[]` for `⋃[n:!ℕ]. 𝔹^(s+n)`
static if(language==silq)
Expression weakenedUnionType(Expression t,ref SetX!Id changed){
	auto names=changed.dup;
	for(auto ut=cast(UnionTy)t;ut;ut=cast(UnionTy)t){
		if(ut.name) names.insert(ut.name);
		t=ut.cod;
	}
	auto w=weakenedExitType(t,names);
	return w&&!w.freeVars.any!(id=>!!(id.id in names))?w:null;
}
// whether a value of the type `t` of a definition of the body of a lowered `do`-`while` loop in the result of the function, where the values that the loop changes are the witnesses of its union, can be coerced to `t` (not a function type that mentions them, e.g., `𝟙 → 𝔹^n₍₃₇₎` for `𝟙 → 𝔹^n₍₂₆₎`: the definition has the type of the result)
static if(language==silq)
bool coercibleExitType(Expression t,ref SetX!Id changed){
	foreach(x;t.subexpressions) if(auto pt=cast(ProductTy)x)
		foreach(id;pt.freeIdentifiers)
			if(id.id in changed||id.meaning&&id.meaning.name&&id.meaning.name.id in changed) return false;
	return true;
}
// whether a loop can evaluate the condition `cond` again instead of logging its value, if it has the values that the condition reads: the facts of the condition hold in the branches then, see `BlockScope.facts` (not calls of functions, which may take long)
static if(language==silq)
bool evaluatesAgain(Expression cond){
	return cond.type&&cond.type.isClassical()&&!cond.subexpressions.any!(x=>cast(CallExp)x||cast(LambdaExp)x||cast(FunctionDef)x||cast(ForgetExp)x);
}
// the type that a value of type `type`, but with other values for the variables that the type mentions, is converted to before it is coerced to `type`, as a coercion that changes the width of an integer has to go through a vector, e.g., `𝔹[]` for `uint[n]`; `null` if it can be coerced directly, or not this way either
static if(language==silq)
Expression coercionVia(Expression type){
	Expression bits(Expression type){
		if(isFixedIntTy(type)) return arrayTy(Bool(type.isClassical()));
		if(auto vt=cast(VectorTy)type){ auto next=bits(vt.next); return next?arrayTy(next):null; }
		if(auto at=cast(ArrayTy)type){ auto next=bits(at.next); return next?arrayTy(next):null; }
		if(auto tt=cast(TupleTy)type) return mapComponents!bits(tt);
		return type.freeIdentifiers.any!(id=>true)?null:type;
	}
	if(!type||!type.isSemEvaluated()||!type.subexpressions.any!(x=>cast(CallExp)x&&x.isSemEvaluated()&&isFixedIntTy(x))) return null;
	MapSX!(Id,Expression) subst;
	foreach(id;type.freeIdentifiers){
		if(!cast(VarDecl)id.meaning||id.id in subst) continue; // (not `uint` itself)
		auto fresh=new Identifier(freshName());
		fresh.loc=id.loc;
		fresh.type=id.type;
		fresh.setSemCompleted();
		subst[id.id]=fresh;
	}
	if(!subst.length) return null;
	auto other=type.substitute(subst);
	if(typeExplicitConversion(other,type,TypeAnnotationType.coercion)) return null;
	auto via=bits(type);
	return via&&typeExplicitConversion(other,via,TypeAnnotationType.conversion)&&typeExplicitConversion(via,type,TypeAnnotationType.coercion)?via:null;
}
// the annotation of a value of type `t` with its weakened type `w` (see `weakenedExitType`)
static if(language==silq)
TypeAnnotationType weakeningAnnotation(Expression t,Expression w){
	return t&&isSubtype(t,w)?TypeAnnotationType.annotation:TypeAnnotationType.conversion; // (a conversion for a fixed-width integer, e.g., to `!ℕ` for `!uint[n]`)
}
bool loopContainsReturn(T)(T loop){
	static if(language==silq) static if(is(T==DoWhileExp)) return containsReturn(loop.bdy)||loop.reset&&containsReturn(loop.reset);
	return containsReturn(loop.bdy);
}
// Code after a loop with an early return (ending in a `return`), offered to `lowerLoop` by `compoundExpSemantic`.
struct LoopContinuation{
	Expression[] stms;
	Expression target; // the loop statement the continuation is offered to
	bool returning; // the loop contains a `return` and the continuation ends in one
	bool used; // set by `lowerLoop` if it absorbed the continuation
	Expression absorbedBy; // set if the desugaring of `target` passed the continuation on
	Annotation restriction; // (of the block, see `unreachableSemantic`)
	bool resetConst;
	// offer `stms[i+1..$]` to the loop statement `stms[i]`, if applicable
	bool offer(Expression[] block,size_t i,Scope sc,Annotation restriction,bool resetConst){
		auto e=block[i];
		if(!isLoopStatement(e)||!removesLoop(e,sc)) return false;
		if(i+1>=block.length) return false;
		bool returns=containsReturn(e)&&block[i+1..$].any!endsWithReturn; // (the scan of the rest of the block only for a loop that returns)
		// (also to a loop that does not return: the code after an infinite loop is unreachable, which the lowering drops, and
		// the lowering of a loop whose function does not keep the dependencies of its lifted values takes the code after it,
		// also for a `for` loop that is not `mfree`, whose type is never empty, see `lowerLoopImpl`)
		stms=block[i+1..$];
		target=e;
		returning=returns;
		used=false;
		absorbedBy=passedOn=null;
		this.restriction=restriction;
		this.resetConst=resetConst;
		return true;
	}
	Expression passedOn; // (the loop that took the place of `target`)
	void passOn(Expression loop,Expression newLoop){ // (a pass of the lowering replaced `loop` by a block that ends with `newLoop`)
		if(target is loop) target=passedOn=newLoop;
	}
	// take the continuation offered to `loop` (if any; with `returning`, only one that ends in a `return`)
	Expression[] take(Expression loop,bool returning=false){
		if(!stms.length||target !is loop||returning&&!this.returning) return null;
		auto r=stms;
		stms=null;
		target=null;
		return r;
	}
	// whether a continuation that ends in a `return` is offered to `loop`, also where the loop does not contain one
	bool offersEnding(Expression loop){
		return stms.length&&target is loop&&stms.any!endsWithReturn;
	}
	Expression[] takeEnding(Expression loop){
		if(!offersEnding(loop)) return null;
		return take(loop);
	}
	// after analyzing the loop statement `original`: whether the continuation was absorbed
	bool finish(Expression original){
		bool r=used||absorbedBy&&(absorbedBy is original||absorbedBy is passedOn);
		this=LoopContinuation.init;
		return r;
	}
}
bool erpRecording(Scope sc,int stage=1){
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null)
		if(fd.erpStage==stage) return true;
	return false;
}
void erpRecordJoin(Expression stm,Scope sc){
	ERPVar[] vars;
	VarDecl[] decls; // (parallel to `vars`)
	SetX!Id seen;
	auto fun=sc.getFunction();
	for(Scope c=sc;c;c=c.parentScope()){
		foreach(_,d;c.rnsymtab){
			auto vd=cast(VarDecl)d;
			if(!vd||vd.isSemError()||cast(DeadDecl)d||!vd.name) continue;
			if(vd.name.id in seen) continue;
			seen.insert(vd.name.id);
			if(!vd.scope_||vd.scope_.getFunction() !is fun) continue;
			auto type=typeForDecl(vd);
			if(!type) continue;
			vars~=ERPVar(vd.name.id,type,!type.isClassical()&&sc.canForget(vd),vd.isPinned);
			static if(language==silq) vars[$-1].renamed=isUnionWitness(vd)&&!(fun&&fun.params.any!(p=>p.witnessNames.canFind(vd.name.id))); // (not those of the parameters, see `ast.semantic_.openParameters`)
			decls~=vd;
		}
		if(cast(FunctionScope)c) break;
	}
	// A lifted variable is passed to the join point as `const`, and forgotten after the call. This is only possible if its
	// dependencies are still available then: the quantum variables that are not lifted are consumed by the call.
	for(bool changed=true;changed;){
		changed=false;
		foreach(k,ref v;vars){
			if(!v.lifted) continue;
			if(!sc.dependencyTracked(decls[k])){ v.lifted=false; changed=true; continue; }
			auto dep=sc.getDependency(decls[k]);
			if(dep.isTop){ v.lifted=false; changed=true; continue; }
			foreach(d;dep.dependencies){
				if(!d.name) continue;
				foreach(w;vars){
					if(w.name!=d.name.id||w.lifted||w.isConst||w.type.isClassical()) continue;
					v.lifted=false;
					changed=true;
				}
				if(!v.lifted) break;
			}
		}
	}
	if(erpKey(stm)) erpJoins[erpKey(stm)]=vars;
}
// functions that entered stage 1 (see `erpFinish`)
FunctionDef[] erpStage1Functions;
// stage 1 starts before the body of `fd` is analyzed
void erpBeforeBody(FunctionDef fd){
	// functions generated by the loop lowering and join points are covered by the enclosing function
	if(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes) return;
	if((astopt.removeLoops||inReversalSource(fd))&&fd.erpStage==0&&!fd.keepLoops&&fd.body_&&!fd.body_.isSemStarted()&&(inReversalSource(fd)?hasReturningLoop(fd.body_):hasLoopWithReturn(fd.body_)||fd.loc.rep.ptr&&erpPostponing.get(fd.loc.rep.ptr,0)>0)){ // (also for a loop without returns whose lowering failed, see `startsPostponing`)
		fd.erpStage=1;
		fd.keepLoops=true;
		erpStage1Functions~=fd;
		if(fd.origBody_) erpAssignIds(fd.body_,fd.origBody_);
	}
}
// record join-point information after statement `stms[i]` (originally `original`) has been analyzed
void erpAfterStatement(Expression original,Expression[] stms,size_t i,Scope sc){
	// (also for the last statement of a block: the loop lowering may place it before other statements, e.g., the recursive
	// call at the end of the body of a loop function)
	bool join=(cast(IteExp)original||cast(CompoundExp)original)&&hasLoopWithReturn(original);
	if(!erpRecording(sc)){
		if(join&&erpRecording(sc,2)) erpRecordJoin(original,sc); // (again in stage 2, for the lowering of an enclosing loop, which moves the analyzed code after the statement into the join point: that code mentions the witnesses of this analysis, see `erpJoinPoint`)
		return;
	}
	if(join) erpRecordJoin(original,sc);
	if(erpKey(original)){
		SetX!Id copied;
		visitStm(stms[i],(Expression x){ if(auto id=cast(Identifier)x) if(id.implicitDup) copied.insert(varName(id)); });
		if(copied.length) erpCopied[erpKey(original)]=copied;
		else erpCopied.remove(erpKey(original));
	}
	if(erpKey(original)&&(containsReturn(original)||containsAbort(original))){
		erpTypesAfter[erpKey(original)]=erpTypes(sc);
		erpDependenciesAfter[erpKey(original)]=erpDependencies(sc);
		erpForgettableAfter[erpKey(original)]=erpForgettable(sc);
	}
	if(!containsReturn(original)&&erpKey(original)) erpDiverging[erpKey(original)]=stms[i].type&&isEmpty(stms[i].type); // (it aborts: the code after it in its block does not run, see `erpDropUnreachable`; as of the last analysis, e.g., not a recursive call whose return type is not inferred yet)
	if(isLoopStatement(original)&&(containsReturn(original)||containsAbort(original))){
		auto stm=stms[i];
		if(auto cmp=cast(CompoundExp)stm) if(cmp.s.length==1&&isLoopStatement(cmp.s[0])) stm=cmp.s[0]; // (see `anchorLoopConstForgets`)
		erpRecordJoin(original,sc); // (variables after the loop, see `erpExplicitExits`)
		if(erpKey(original)) erpDiverging[erpKey(original)]=stm.type==bottom; // (loop never exits normally)
		if(auto we=cast(WhileExp)stm){ // (see `erpLoopExplicit`)
			bool consumes=false;
			visitStm(we.cond,(Expression x){
				if(auto id=cast(Identifier)x)
					if(cast(VarDecl)id.meaning&&!id.constLookup&&!id.implicitDup) consumes=true;
			});
			if(consumes&&erpKey(original)) erpConsumingGuards.insert(erpKey(original));
		}
	}
}
MapSX!(size_t,int) erpNeverTaken; // conditionals in loops one of whose branches (1: `then`, 2: `othw`) never runs, by the known values of the condition in the last analysis, see `ast.semantic_.skipNeverTaken`
MapX!(size_t,bool) erpDiverging; // whether statements never complete normally: loops with returns that never exit, and statements that abort without returning
SetX!size_t erpConsumingGuards; // `while` conditions that consume variables
MapSX!(size_t,SetX!Id) erpCopied; // the variables that statements copy implicitly, as they are still available after them
// information about `return` statements, recorded in stage 1
struct ERPReturn{
	bool quantum; // under quantum control
	Q!(Id,Expression)[] consumed; // quantum variables consumed by the returned expression
	Id[] moved; // variables that the returned expression moves explicitly, e.g., `y` in `return (move(y),k);`
	Q!(Id,Expression)[] types; // (of the variables before the return, see `erpLoopExplicit`)
	SetX!Id unforgettable; // (quantum variables that the returned expression does not consume and that cannot be forgotten after it, see `erpBeforeClose`)
	SetX!Id captured; // (quantum variables among `consumed` that closures in the returned expression consume, e.g., `a` in `return (λ()⇒measure(a))();`, which the analysis does not `dup`: they get placeholders, see `erpLoopExplicit`)
	bool recorded=false; // (the information above, see `erpBeforeReturn`)
}
MapSX!(size_t,ERPReturn) erpReturns;
MapSX!(size_t,SetX!Id) erpForgettableAtReturn; // quantum variables that can be forgotten before the returned expression is evaluated
MapSX!(size_t,SetX!Id) erpConsumedBeforeReturn; // variables consumed before a `return`, unless the explicit exits keep them (see `erpLoopExplicit`)
// For a long-running host (the language server): drop the early-return elimination state of
// previous checks. `erpNextId` keeps counting, so ids stay unique among nodes that survive a check.
void clearLoopLoweringState(){
	static if(language==silq) imported!"ast.semantic_".clearRefreshState();
	erpJoins.clear();
	continuationLoops.clear();
	erpStage1Functions=null;
	erpDiverging.clear();
	erpNeverTaken.clear();
	erpConsumingGuards.clear();
	erpCopied.clear();
	erpReturns.clear();
	erpForgettableAtReturn.clear();
	erpConsumedBeforeReturn.clear();
	erpPostponing.clear();
	erpTypesBefore.clear();
	erpTypesAfter.clear();
	erpDependenciesBefore.clear();
	erpDependenciesAfter.clear();
	erpForgettableBefore.clear();
	erpForgettableAfter.clear();
}
private Q!(Id,Expression)[] erpTypes(Scope sc){ // (of the available variables)
	Q!(Id,Expression)[] types;
	SetX!Id decided; // (also those that the inner scopes have consumed)
	auto fun=sc.getFunction();
	for(Scope c=sc;c;c=c.parentScope()){
		foreach(_,d;c.rnsymtab){
			if(!d.name||d.name.id in decided) continue;
			decided.insert(d.name.id);
			auto vd=cast(VarDecl)d;
			if(!vd||vd.isSemError()||cast(DeadDecl)d) continue;
			if(!vd.scope_||vd.scope_.getFunction() !is fun) continue;
			if(auto type=typeForDecl(vd)) types~=q(vd.name.id,type);
		}
		if(cast(FunctionScope)c) break;
	}
	return types;
}
private Q!(Id,Id[])[] erpDependencies(Scope sc){ // (of the available quantum variables whose dependencies are known)
	Q!(Id,Id[])[] r;
	static if(language==silq){
		SetX!Id decided;
		auto fun=sc.getFunction();
		for(Scope c=sc;c;c=c.parentScope()){
			foreach(_,d;c.rnsymtab){
				if(!d.name||d.name.id in decided) continue;
				decided.insert(d.name.id);
				auto vd=cast(VarDecl)d;
				if(!vd||vd.isSemError()||cast(DeadDecl)d||!vd.scope_||vd.scope_.getFunction() !is fun||!sc.dependencyTracked(vd)) continue;
				auto dep=sc.getDependency(vd);
				if(dep.isTop) continue;
				Id[] names;
				foreach(x;dep.dependencies) if(x.name) names~=x.name.id;
				if(names.length) r~=q(vd.name.id,names);
			}
			if(cast(FunctionScope)c) break;
		}
	}
	return r;
}
MapSX!(size_t,Q!(Id,Expression)[]) erpTypesBefore,erpTypesAfter; // (of the variables before and after the statements that contain returns or `assert(false)`, and at the start of the blocks that contain them)
MapSX!(size_t,Q!(Id,Id[])[]) erpDependenciesBefore,erpDependenciesAfter; // (there)
MapSX!(size_t,SetX!Id) erpForgettableBefore,erpForgettableAfter; // (there: the quantum variables that can be forgotten, also at their last uses, e.g., `y` after `measure(y)`, which copies it unless it is forgotten)
private void erpStartsBlock(Expression s,Expression first,bool after=false){ // (`s` is the first statement of a block now, instead of `first`, whose recorded state it gets, see `erpCanPostpone`; `after`: also the one after it)
	auto to=erpKey(s),from=erpKey(first);
	if(auto p=erpTypesBefore.getPtr(from)){
		auto x=*p;
		erpTypesBefore[to]=x;
		if(after) erpTypesAfter[to]=x;
	}
	if(auto p=erpDependenciesBefore.getPtr(from)){
		auto x=*p;
		erpDependenciesBefore[to]=x;
		if(after) erpDependenciesAfter[to]=x;
	}
	if(auto p=erpForgettableBefore.getPtr(from)){
		auto x=*p;
		erpForgettableBefore[to]=x;
		if(after) erpForgettableAfter[to]=x.dup;
	}
}
private SetX!Id erpForgettable(Scope sc){
	SetX!Id r,decided;
	auto fun=sc.getFunction();
	for(Scope c=sc;c;c=c.parentScope()){
		foreach(_,d;c.rnsymtab){
			if(!d.name||d.name.id in decided) continue;
			decided.insert(d.name.id);
			auto vd=cast(VarDecl)d;
			if(!vd||vd.isSemError()||cast(DeadDecl)d||!vd.scope_||vd.scope_.getFunction() !is fun) continue;
			auto type=typeForDecl(vd);
			if(type&&!type.isClassical()&&(sc.canForget(vd)||sc.lastUses.canForget(vd,false,false))) r.insert(vd.name.id);
		}
		if(cast(FunctionScope)c) break;
	}
	return r;
}
bool containsAbort(Expression e){ // (`assert(false)` as a statement of a block)
	bool r=false;
	visitStm(e,(Expression x){ if(!r) if(auto ce=cast(CompoundExp)x) r=ce.s.any!(s=>cast(AssertExp)s&&endsWithReturn(s)); });
	return r;
}
void erpBeforeStatement(CompoundExp ce,size_t i,Scope sc){
	auto stm=ce.s[i];
	if(!erpRecording(sc)||!erpKey(stm)) return;
	if(!(!i&&(containsReturn(ce)||containsAbort(ce))||!cast(ReturnExp)stm&&(containsReturn(stm)||containsAbort(stm))||cast(AssertExp)stm&&endsWithReturn(stm))) return;
	erpTypesBefore[erpKey(stm)]=erpTypes(sc);
	erpDependenciesBefore[erpKey(stm)]=erpDependencies(sc);
	erpForgettableBefore[erpKey(stm)]=erpForgettable(sc);
}
void erpBeforeReturn(ReturnExp ret,Scope sc){
	if(!erpRecording(sc)||!erpKey(ret)) return;
	SetX!Id forgettable,seen;
	auto fun=sc.getFunction();
	for(Scope c=sc;c;c=c.parentScope()){
		foreach(_,d;c.rnsymtab){
			auto vd=cast(VarDecl)d;
			if(!vd||vd.isSemError()||cast(DeadDecl)d||!vd.name) continue;
			if(vd.name.id in seen) continue;
			seen.insert(vd.name.id);
			if(!vd.scope_||vd.scope_.getFunction() !is fun) continue;
			auto type=typeForDecl(vd);
			if(!type||type.isClassical()) continue;
			if(sc.canForget(vd)) forgettable.insert(vd.name.id);
		}
		if(cast(FunctionScope)c) break;
	}
	erpForgettableAtReturn[erpKey(ret)]=forgettable;
	SetX!Id consumed,decided;
	for(Scope c=sc;c;c=c.parentScope()){
		foreach(_,d;c.rnsymtab){
			if(!d.name||d.name.id in decided) continue;
			decided.insert(d.name.id);
			auto cd=cast(ConsumedDecl)d;
			bool captured=cd&&cd.use.meaning&&cd.use.meaning.scope_&&cd.use.meaning.scope_.getFunction() !is fun; // (by a nested function that consumes it, e.g., `λ(){ return move(x); }`)
			if(cd&&typeid(cd) is typeid(ConsumedDecl)&&!cd.use.moved&&!cd.use.byRef&&cd.use.type&&cd.use.type.isClassical()&&!captured)
				continue; // (the rewritten loop still uses it, so its analysis `dup`s it)
			if(cast(DeadDecl)d) consumed.insert(d.name.id);
		}
		if(cast(FunctionScope)c) break;
	}
	// (in any iteration of the analysis of the loops: the rewritten loops are analyzed with the same iterations, e.g., only
	// the first one forgets `y:𝔹^n` at `n+=1` if the body weakens the type of `y`)
	if(auto prev=erpConsumedBeforeReturn.getPtr(erpKey(ret))) foreach(n;*prev) consumed.insert(n);
	erpConsumedBeforeReturn[erpKey(ret)]=consumed;
	auto types=erpTypes(sc);
	if(erpKey(ret) !in erpReturns) erpReturns[erpKey(ret)]=ERPReturn.init;
	erpReturns[erpKey(ret)].types=types;
}
// (after the returned expression, which can cancel implicit `dup`s of variables from before the `return`, e.g., of `o` in `o:=dup(x); …
// a:=measure(o); return (measure(x),a);`: the rewritten loop consumes them on that path as well)
void erpBeforeClose(ReturnExp ret,Scope sc){
	if(!erpRecording(sc)||!erpKey(ret)) return;
	auto consumed=erpConsumedBeforeReturn.getPtr(erpKey(ret));
	if(!consumed) return;
	auto fun=sc.getFunction();
	SetX!Identifier returned;
	SetX!Id mentioned; // (the names of `returned`)
	if(ret.e) visitStm(ret.e,(Expression x){
		if(auto id=cast(Identifier)x){
			returned.insert(id);
			mentioned.insert(id.id);
		}
	});
	SetX!Id capturedClassical; // (classical variables that nested functions in the returned expression consume, also in branches that the analysis merged, e.g., `s` in `return if c then (λ()⇒move(s))() else 0;`: the rewrite cannot keep their values)
	if(ret.e) visitStm(ret.e,(Expression x){
		FunctionDef cfd=null;
		if(auto le=cast(LambdaExp)x) cfd=le.fd;
		else cfd=cast(FunctionDef)x;
		if(cfd) foreach(decl;cfd.capturedDecls){
			if(!decl.name||!cfd.isConsumedCapture(decl)) continue;
			auto type=typeForDecl(decl);
			if(type&&type.isClassical()) capturedClassical.insert(decl.name.id);
		}
	});
	SetX!Id decided,unforgettable;
	for(Scope c=sc;c;c=c.parentScope()){
		foreach(_,d;c.rnsymtab){
			if(!d.name||d.name.id in decided) continue;
			decided.insert(d.name.id);
			if(!cast(DeadDecl)d) if(auto vd=cast(VarDecl)d) if(!vd.isSemError()&&vd.scope_&&vd.scope_.getFunction() is fun){
				auto type=typeForDecl(vd);
				if(type&&!type.isClassical()&&!sc.canRecompute(vd)) unforgettable.insert(d.name.id); // (in the iterations of the analysis of the loops, as `consumed`)
			}
			if(!cast(DeadDecl)d||cast(DeadMerge)d&&d.name.id !in capturedClassical&&d.name.id in mentioned) continue; // (merged in the returned expression, e.g., `return if c then x else x;`, unless nested functions consume it there; not a variable that it does not mention, which the code before it consumes, but whose implicit `dup` there the branches of the returned expression cancel, e.g., `o` in `o:=dup(x); a:=measure(o); return if c then (measure(x),a) else (measure(x),a);`)
			auto cd=cast(ConsumedDecl)d;
			bool captured=cd&&cd.use.meaning&&cd.use.meaning.scope_&&cd.use.meaning.scope_.getFunction() !is fun;
			if(cd&&cd.use in returned&&!(captured&&cd.use.type&&cd.use.type.isClassical())) continue; // (consumed by the returned expression: the rewrite replaces them by placeholders or keeps their values, see `erpRecordReturn`, but not those of the classical variables that nested functions consume, e.g., `s` in `return (λ()⇒move(s))();`)
			if(cd&&typeid(cd) is typeid(ConsumedDecl)&&!cd.use.moved&&!cd.use.byRef&&cd.use.type&&cd.use.type.isClassical()&&!captured)
				continue; // (as in `erpBeforeReturn`)
			consumed.insert(d.name.id);
		}
		if(cast(FunctionScope)c) break;
	}
	if(auto p=erpReturns.getPtr(erpKey(ret))) foreach(n;unforgettable) p.unforgettable.insert(n);
}
void erpRecordReturn(ReturnExp ret,Scope sc){
	if(!erpRecording(sc)) return;
	ERPReturn r;
	r.quantum=sc.quantumControlled;
	if(ret.e) visitStm(ret.e,(Expression x){
		if(auto id=cast(Identifier)x){
			if(cast(VarDecl)id.meaning&&id.type&&!id.type.isClassical()&&!id.constLookup&&!id.implicitDup&&!r.consumed.any!(c=>c[0]==id.id)) // (once, e.g., for `if c then x else x`)
				r.consumed~=q(id.id,id.type);
			if(cast(VarDecl)id.meaning&&id.moved) r.moved~=id.id;
		}
		FunctionDef cfd=null;
		if(auto le=cast(LambdaExp)x) cfd=le.fd;
		else cfd=cast(FunctionDef)x;
		if(cfd) foreach(decl;cfd.capturedDecls){
			if(!decl.name||!cfd.isConsumedCapture(decl)) continue;
			auto type=typeForDecl(decl);
			if(!type||type.isClassical()) continue;
			r.captured.insert(decl.name.id);
			if(!r.consumed.any!(c=>c[0]==decl.name.id)) r.consumed~=q(decl.name.id,type);
		}
	});
	if(auto p=erpReturns.getPtr(erpKey(ret))){ // (see `erpBeforeReturn` and `erpBeforeClose`)
		r.types=p.types;
		r.unforgettable=p.unforgettable;
	}
	r.recorded=true;
	if(erpKey(ret)) erpReturns[erpKey(ret)]=r;
}
// Stage 2: rewrites `fd.origBody_` (to be analyzed again with loops lowered). Returns false if the function has errors.
bool erpRewrite(FunctionDef fd){
	fd.keepLoops=false;
	fd.erpStage=2;
	if(fd.isSemError()||!fd.origBody_) return false;
	static if(language==silq) fd.provedReturnType=fd.ret&&!isEmpty(fd.ret)&&(fd.ftypeFinal||!fd.tainted&&!usesOwnType(fd))?fd.ret:null;
	auto nb=fd.origBody_.copy();
	if(nb.s.length&&!endsWithReturn(nb)){
		// make the implicit `return` at the end explicit, so that loops can absorb it as part of their continuation
		bool onlyUnit=true;
		visitStm(nb,(Expression x){
			if(auto ret=cast(ReturnExp)x){
				auto tpl=cast(TupleExp)ret.e;
				if(ret.e&&!(tpl&&!tpl.e.length)) onlyUnit=false;
			}
		});
		if(onlyUnit){
			auto unitv=new TupleExp([]);
			unitv.loc=nb.loc;
			auto ret=mk!ReturnExp(nb.loc,unitv);
			nb.s~=ret;
		}
	}
	erpDropNeverTaken(nb);
	if(fd.loc.rep.ptr&&erpPostponing.get(fd.loc.rep.ptr,0)>0){
		erpRunOnce(nb);
		erpDropForgets(nb);
	}
	nb.s=erpExplicitExits(nb.s,fd);
	if(auto ns=erpTransform(nb.s)) nb.s=ns;
	fd.erpOrigBody_=fd.origBody_;
	fd.origBody_=nb;
	return true;
}
// Loops whose early returns are all under classical control are rewritten such that the loop itself does not return:
//   `for …{ S1; if c { return e; } S2 }` becomes
//   `done:=false; res:=⊥; for …{ if !done { S1; if c { res:=e; done=true; } if !done { S2 } } } if done { return res; } forget(res=⊥);`
// (`while` conditions are guarded as well). The resulting loop can be split like any other: the loops computing lifted state
// then stop exactly where the original loop returns.
Expression[] erpExplicitExits(Expression[] stms,FunctionDef fd){
	auto postponing=fd.loc.rep.ptr&&erpPostponing.get(fd.loc.rep.ptr,0)>0;
	bool exits(Expression e){ return containsReturn(e)||postponing&&containsAbort(e); } // (also blocks that abort run after the loops then, see `erpCanPostpone`)
	Expression[] r;
	stms=stms.dup;
	for(size_t i=0;i<stms.length;i++){
		auto s=stms[i];
		if(isLoopStatement(s)) erpDropUnreachable(s); // (the returns that do not run need no exits)
		if((cast(ForExp)s||cast(WhileExp)s||cast(RepeatExp)s)&&exits(s)){
			static if(language==silq){
				CompoundExp bdy=null;
				if(auto fe=cast(ForExp)s) bdy=fe.bdy;
				else if(auto we=cast(WhileExp)s) bdy=we.bdy;
				else if(auto re=cast(RepeatExp)s) bdy=re.bdy;
				if(bdy&&definitelyReturns(bdy)){ // (the body does not complete an iteration: the loop lowering replaces the loop by an `if` statement for the first iteration, where the returns stay returns, as in the analysis, see `singleIteration` in `lowerLoopImpl`; the rewritten loop would keep the values that the body consumes for the next iteration, e.g., `v1` in `v0:=dup(a); v1:=dup(v0); repeat 2 { t:=measure(v1); return a; }`, and then could not forget them after its result took what they depend on: the analysis of the body cancels the implicit `dup` at `measure(v1)` only once the return consumes `a`, after the records of the return that the checks of the rewriting use)
					if(hasLoopWithReturn(bdy)) bdy.s=erpExplicitExits(bdy.s,fd);
					r~=s;
					continue;
				}
			}
			auto rest=stms[i+1..$];
			if(auto ns=erpLoopExplicit(s,fd,rest)){
				stms=stms[0..i+1]~rest;
				r~=ns;
				continue;
			}
		}else if(auto ite=cast(IteExp)s){
			if(hasLoopWithReturn(ite)||postponing&&containsAbort(ite)){
				ite.then.s=erpExplicitExits(ite.then.s,fd);
				if(ite.othw) ite.othw.s=erpExplicitExits(ite.othw.s,fd);
			}
		}else if(auto ce=cast(CompoundExp)s){
			if(hasLoopWithReturn(ce)||postponing&&containsAbort(ce)) ce.s=erpExplicitExits(ce.s,fd);
		}
		r~=s;
	}
	return r;
}
static if(language==silq)
private void keepOuterMeanings(Expression type,FunctionDef fd){ // (the copy of a type of the analysis that the rewrite of a function puts into its code keeps the meanings of the variables from outside of the function, see `Identifier.copiedMeaning`, as the types of the analysis do, rather than other variables of the same names in the function, e.g., of the type parameter `n` in the type `𝔹^n` of the placeholder for `x` that an early return consumes in `f[n:!ℕ](x:𝔹^n)` after `n:=1;` in the loop, whose value would have the wrong length)
	bool outside(Declaration d){
		if(d.isToplevelDeclaration()||!d.scope_) return false;
		auto df=d.scope_.getFunction();
		for(auto f=fd.scope_?fd.scope_.getFunction():null;f;f=f.scope_?f.scope_.getFunction():null) if(df is f) return true;
		return false;
	}
	visitStm(type,(Expression x){
		auto id=cast(Identifier)x;
		if(!id||id.meaning||!id.copiedMeaning||!outside(id.copiedMeaning)) return;
		id.meaning=id.copiedMeaning;
		id.keepsMeaning=true;
	});
}
// Variables that depend on what a return consumes cannot be forgotten after such a loop, as the placeholders replace it, e.g.,
// `t` for `t:=!a; for i in 0..3{ c⊕=t; if i=k{ return (c,a); } } return (c,a);`. If the analysis of the rewritten function finds
// an error, e.g., for such a variable, the function is analyzed again (see `ast.semantic_.postponeReturns`), and the returns run after the loops,
// with the statements before them in their blocks:
//   `for …{ S1; if c { S; return e; } S2 }` becomes
//   `done:=false; for …{ if !done { S1; if c { done=true; } if !done { S2 } } } if done { S; return e; }`.
// The code after the loop also gets the classical values of the last iteration that `S` and `e` read.
MapSX!(const(char)*,int) erpPostponing; // (the functions whose returns run after their loops, by location: 1, or 2 if the analysis also found an error then, for `ERPPostponed.permissive`)
private struct ERPPostponed{
	ReturnExp[] returns; // (one for each group of statements that run after the loop, at the end of its block in the rest of the loop)
	CompoundExp[] positions; // (those blocks)
	Expression[][] blocks; // (their statements)
	Expression[][] kept; // (those that stay in the loop)
	Expression[][] stms; // (those that run after the loop, which return on every path)
	Q!(Id,Expression)[][] locals; // (the variables of the loop that they read, with their types: classical ones, and quantum ones that they consume)
	Q!(Id,Expression)[][] available; // (the variables that are available where the rest of the loop ends, with their types there)
	SetX!Id consumed; // (the variables that the rest of the loop consumes)
	Expression[] refreshes; // (the variables that are computed again after the loop, before the returns)
	bool permissive; // (with fewer checks of the guarded code before its analysis, see `erpLoopExplicitImpl`)
	Q!(CompoundExp,Expression[])[] distributed; // (the blocks that `erpCanPostpone` has changed, with their original statements)
	void cut(){
		foreach(k,p;positions) p.s=kept[k]~returns[k];
	}
	void restore(){
		foreach(k,p;positions) p.s=blocks[k];
	}
	void undo(){
		restore();
		foreach_reverse(x;distributed) x[0].s=x[1];
	}
	ptrdiff_t index(ReturnExp ret){ return returns.countUntil!(r=>erpKey(r)==erpKey(ret)); }
}
private void visitAll(Expression e,scope void delegate(Expression) dg){ // (also the bodies of closures, before the analysis)
	static if(language==silq) visitWithClosures(e,dg,false);
	else visitStm(e,dg);
}
private void addNames(Expression e,ref SetX!Id names){ visitAll(e,(Expression x){ if(auto id=cast(Identifier)x) names.insert(varName(id)); }); }
private SetX!Id erpReadFirst(Expression[] stms,ref SetX!Id defined){ // (the variables that some path in `stms` reads before it defines them, which are available before it, e.g., `x` for `x:=H(x);`; `defined`: those that every path has defined, before and after it)
	SetX!Id r;
	void read(Expression e,ref SetX!Id defined){
		SetX!Id names;
		addNames(e,names);
		foreach(n;names) if(n !in defined) r.insert(n);
	}
	void visit(Expression[] stms,ref SetX!Id defined){
		void nested(Expression[] stms,Identifier var=null,Expression pattern=null){
			auto d=defined.dup;
			if(var) d.insert(varName(var));
			if(pattern) addNames(pattern,d);
			visit(stms,d);
		}
		foreach(st;stms){
			if(auto de=cast(DefineExp)st){
				void define(Expression e){
					if(auto id=cast(Identifier)e) defined.insert(varName(id));
					else if(auto tae=cast(TypeAnnotationExp)e){ read(tae.t,defined); define(tae.e); }
					else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) define(c);
					else read(e,defined);
				}
				read(de.e2,defined);
				define(de.e1);
			}else if(auto ite=cast(IteExp)st){
				read(ite.cond,defined);
				auto d1=defined.dup,d2=defined.dup;
				visit(ite.then.s,d1);
				if(ite.othw) visit(ite.othw.s,d2);
				bool r1=endsWithReturn(ite.then),r2=ite.othw&&endsWithReturn(ite.othw);
				foreach(n;r1?d2:d1) if(r1||r2||n in d2) defined.insert(n);
			}else if(auto ce=cast(CompoundExp)st) visit(ce.s,defined);
			else if(auto we=cast(WithExp)st) nested(we.trans.s~we.bdy.s);
			else if(auto we=cast(WhileExp)st){
				read(we.cond,defined);
				nested(we.bdy.s);
			}else if(auto re=cast(RepeatExp)st){
				read(re.num,defined);
				nested(re.bdy.s);
			}else if(auto fe=cast(ForExp)st){
				foreach(x;fe.subexpressions) if(!(x is fe||x is fe.bdy||x is fe.var||x is fe.pattern)){ read(x,defined); break; }
				nested(fe.bdy.s,fe.var,fe.pattern);
			}else read(st,defined);
		}
	}
	visit(stms,defined);
	return r;
}
private bool erpCanPostpone(Expression loop,ERPVar[] after,bool permissive,out ERPPostponed r){ // (whether the returns of `loop` can run after it; the analysis of the rewritten code checks it; `permissive`: rather more of the code before them runs after the loop as well)
	r.permissive=permissive;
	SetX!Id functions,loopVariables; // (of the loop)
	visitStm(loop,(Expression x){
		if(auto d=cast(FunctionDef)x) if(d.name) functions.insert(d.name.id);
		if(auto fe=cast(ForExp)x){
			if(fe.var) loopVariables.insert(varName(fe.var));
			if(fe.pattern) addNames(fe.pattern,loopVariables);
		}
	});
	void variables(Expression e,ref SetX!Id r){ // (without the functions from outside of the loop that `e` calls)
		SetX!Identifier callees;
		visitAll(e,(Expression x){ if(auto ce=cast(CallExp)x) if(auto id=cast(Identifier)ce.e) if(varName(id) !in functions) callees.insert(id); });
		visitAll(e,(Expression x){ if(auto id=cast(Identifier)x) if(id !in callees) r.insert(varName(id)); });
	}
	bool isAfter(Id n){ return after.any!(v=>v.name==n); }
	static bool simple(Expression e){ // (it does not fail and has no effects, by the kinds of its expressions, which are not analyzed yet)
		bool r=true;
		visitStm(e,(Expression x){
			if(auto ce=cast(CallExp)x){
				auto id=cast(Identifier)ce.e;
				if(!id||!["dup","measure","H","X","Y","Z"].canFind(id.name)) r=false;
			}else if(auto fe=cast(ForgetExp)x){ if(fe.val) r=false; }
			else if(!(cast(Identifier)x||cast(LiteralExp)x||cast(TupleExp)x||cast(DefineExp)x||cast(AAssignExp)x||cast(CompoundExp)x||cast(IteExp)x)) r=false;
		});
		return r;
	}
	static bool enclosingBlocks(Expression e,CompoundExp ce,ref Q!(CompoundExp,size_t)[] path){ // (the blocks of `e` around `ce`, from the outermost one, with the positions of the statements that contain it)
		bool contains(CompoundExp b){
			if(b is ce) return true;
			foreach(i,s;b.s){
				path~=q(b,i);
				if(enclosingBlocks(s,ce,path)) return true;
				path=path[0..$-1];
			}
			return false;
		}
		if(auto b=cast(CompoundExp)e) return contains(b);
		if(auto ite=cast(IteExp)e) return contains(ite.then)||ite.othw&&contains(ite.othw);
		if(auto fe=cast(ForExp)e) return contains(fe.bdy);
		if(auto we=cast(WhileExp)e) return contains(we.bdy);
		if(auto re=cast(RepeatExp)e) return contains(re.bdy);
		return false;
	}
	static bool repeatable(Expression e){ // (whether `e` has the same value if it is computed again from the same values, by the kinds of its expressions)
		bool r=true;
		visitStm(e,(Expression x){
			if(auto ce=cast(CallExp)x){
				auto id=cast(Identifier)ce.e;
				if(!id||!util.among(id.name,"dup","X")) r=false;
			}else if(cast(AAssignExp)x||cast(AssignExp)x||cast(DefineExp)x) r=false;
			else if(!(cast(Identifier)x||cast(LiteralExp)x||cast(TupleExp)x||cast(VectorExp)x||cast(AUnaryExp)x||cast(ABinaryExp)x||cast(IteExp)x||cast(CompoundExp)x||cast(IndexExp)x||cast(SliceExp)x||cast(TypeAnnotationExp)x)) r=false;
		});
		return r;
	}
	static void changedBefore(Expression e,ref SetX!Id names){ // (the variables that `e` changes or defines on the paths to the code after it)
		if(auto ce=cast(CompoundExp)e){ if(!endsWithReturn(ce)) foreach(s;ce.s) changedBefore(s,names); }
		else if(auto ite=cast(IteExp)e){
			changedBefore(ite.then,names);
			if(ite.othw) changedBefore(ite.othw,names);
		}else if(auto fe=cast(ForExp)e){
			if(fe.var) names.insert(varName(fe.var));
			if(fe.pattern) addNames(fe.pattern,names);
			changedBefore(fe.bdy,names);
		}else if(auto we=cast(WhileExp)e) changedBefore(we.bdy,names);
		else if(auto re=cast(RepeatExp)e) changedBefore(re.bdy,names);
		else{
			Id name;
			if(!componentRefresh(e,name)) consumedNames(e,names,names); // (it computes the same value again)
		}
	}
	bool definitionsAgain(CompoundExp ce,size_t first,SetX!Id needed,scope bool delegate(Id) kept,ref Expression[] definitions){ // (the definitions of the variables `needed` of the loop, such that they get their values before the statement `first` of `ce` if they run there again, e.g., `w:=dup(y);` for `w`; `kept`: whether a variable is available after the loop with its value there)
		Q!(CompoundExp,size_t)[] path;
		if(!enclosingBlocks(loop,ce,path)) return false;
		path~=q(ce,first);
		needed=needed.dup;
		SetX!Id changed; // (after the current position)
		Expression.CopyArgs cargs;
		foreach_reverse(k,p;path){
			if(k+1<path.length){
				auto s=p[0].s[p[1]]; // (contains the position)
				if(!cast(IteExp)s&&!cast(CompoundExp)s){ // (a loop, with earlier iterations)
					SetX!Id names;
					changedBefore(s,names);
					if(needed.dup.any!(n=>n in names)) return false;
					foreach(n;names) changed.insert(n);
				}
			}
			foreach_reverse(s;p[0].s[0..p[1]]){
				if(!needed.length) return true;
				SetX!Id names;
				changedBefore(s,names);
				Id name;
				auto refresh=componentRefresh(s,name)&&name in needed?cast(ForgetExp)s:null; // (computes the variable again, so its definition can also run here)
				if(refresh||needed.dup.any!(n=>n in names)){
					auto de=cast(DefineExp)s;
					Expression variable=refresh?refresh.var:de?de.e1:null,value=refresh?refresh.val:de?de.e2:null;
					auto id=cast(Identifier)variable;
					if(!id||!repeatable(value)) return false;
					needed.remove(varName(id));
					SetX!Id reads;
					addNames(value,reads);
					foreach(n;reads){
						if(!kept(n)) needed.insert(n);
						else if(n in changed) return false;
					}
					auto definition=s.copy(cargs);
					if(refresh){
						value=value.copy(cargs);
						if(cast(Identifier)value||cast(IndexExp)value||cast(SliceExp)value){ // (it is only read)
							auto dup=new Identifier("dup");
							dup.loc=value.loc;
							auto loc=value.loc;
							value=new CallExp(dup,value,false,false);
							value.loc=loc;
						}
						definition=new DefineExp(id.copy(cargs),value);
						definition.loc=s.loc;
					}
					definitions=definition~definitions;
				}
				foreach(n;names) changed.insert(n);
			}
		}
		return !needed.length;
	}
	bool exit(CompoundExp ce,size_t first,size_t tail,bool again=false){ // (whether the statements of `ce` from `tail` on, which return on every path, can run after the loop, together with those from `first` on before them that need not stay in the loop; `again`: if necessary, together with definitions of variables of the loop from before them, see `definitionsAgain`)
		auto all=ce.s,end=tail;
		while(end<all.length&&!endsWithReturn(all[end])) end++;
		if(end==all.length) return false;
		auto last=all[tail..end+1];
		ReturnExp[] returns;
		foreach(s;last) visitStm(s,(Expression x){ if(auto ret=cast(ReturnExp)x) returns~=ret; });
		SetX!Id consumedBefore;
		foreach(ret;returns){
			auto info=erpReturns.getPtr(erpKey(ret));
			auto consumed=erpConsumedBeforeReturn.getPtr(erpKey(ret));
			if(!info||!info.recorded||info.quantum||!consumed) return false;
			foreach(n;*consumed) consumedBefore.insert(n);
		}
		auto single=cast(ReturnExp)last[0];
		Q!(Id,Expression)[] types;
		if(single){
			auto info=erpReturns[erpKey(single)];
			types=info.consumed~info.types;
		}else if(auto t=first&&first==tail?erpTypesAfter.getPtr(erpKey(all[first-1])):erpTypesBefore.getPtr(erpKey(last[0]))) types=*t;
		else return false;
		Expression typeOf(Id n){ // (before `last`)
			foreach(t;types) if(t[0]==n) return t[1];
			return null;
		}
		if(first==tail) if(auto dependencies=(first?erpDependenciesAfter:erpDependenciesBefore).getPtr(erpKey(all[first?first-1:0]))){ // (without plain `forget`s of variables of the loop that nothing else in it mentions: the loop forgets them, see `Place.none`)
			bool dropped(Expression s){
				auto fe=cast(ForgetExp)s;
				if(!fe||fe.val) return false;
				SetX!Id names;
				addNames(fe.var,names);
				foreach(n;names){
					if(isAfter(n)||!typeOf(n)||!(*dependencies).any!(d=>d[0]==n)) return false;
					foreach(t;last) if(t !is s){
						SetX!Id others;
						addNames(t,others);
						if(n in others) return false;
					}
				}
				return true;
			}
			last=last.filter!(s=>!dropped(s)).array;
		}
		SetX!Id plainlyForgotten; // (by `forget`s without a value in `last`, which need the dependencies: those of a variable that leaves the loop are unknown)
		foreach(s;last) visitStm(s,(Expression x){ if(auto fe=cast(ForgetExp)x) if(!fe.val) addNames(fe.var,plainlyForgotten); });
		bool definedAgain(Id n,ReturnExp ret){ // (`last` defines `n` before `ret`, after it consumed it, e.g., `y` in `measure(y); y:=0:𝔹;`)
			foreach(s;last){
				bool contains=false;
				visitStm(s,(Expression x){ if(x is ret) contains=true; });
				if(contains) return false;
				if(auto de=cast(DefineExp)s) if(auto id=cast(Identifier)de.e1) if(varName(id)==n) return true;
			}
			return false;
		}
		bool refreshedBefore(Id n,ReturnExp ret,Expression[] stms){ // (`stms` contain `ret` and compute `n` again before it, e.g., `forget(t=!w[0]); return w;`, which only forgets `t` there)
			foreach(s;stms){
				Id name;
				if(componentRefresh(s,name)&&name==n) return true;
				bool contains(Expression e){
					bool r=false;
					if(e) visitStm(e,(Expression x){ if(x is ret) r=true; });
					return r;
				}
				if(!contains(s)) continue;
				if(auto ce=cast(CompoundExp)s) return refreshedBefore(n,ret,ce.s);
				if(auto ite=cast(IteExp)s) return refreshedBefore(n,ret,(contains(ite.then)?ite.then:ite.othw).s);
				return false;
			}
			return false;
		}
		bool consumes(Id n){ // (`last`, on every path)
			return returns.all!(ret=>erpReturns[erpKey(ret)].consumed.any!(c=>c[0]==n)||n in erpConsumedBeforeReturn[erpKey(ret)]||definedAgain(n,ret)||refreshedBefore(n,ret,last));
		}
		enum Place{ loop, after, none }
		auto place=new Place[](tail); // (`none`: a plain `forget` of a variable of the loop, which the loop forgets elsewhere, e.g., `t` for `for i in 0..n{ t:=!a; for j in 0..m{ if j=k{ forget(t); return a; } c⊕=t; } }`)
		place[first..$]=Place.after;
		SetX!Id elsewhere,definedElsewhere; // (the names in the rest of the loop, and those that it defines)
		bool available(Id n,bool consuming){ // (after the loop; `consuming`: for `last`)
			if(isAfter(n)||n !in elsewhere) return true; // (or a variable of the statements, or one from outside of the function)
			if(n in functions) return false;
			auto type=typeOf(n);
			if(!type) return n !in definedElsewhere;
			if(type.freeIdentifiers.any!(id=>true)) return false;
			return type.isClassical()?!cast(FunTy)type&&!isTypeTy(type):consuming&&consumes(n)&&n !in plainlyForgotten&&isQuantum(type);
		}
		bool independent(Expression s,Expression t){ // (whether `s` can also run after `t`)
			SetX!Id a,b,changed,unused;
			variables(s,a);
			variables(t,b);
			foreach(e;only(s,t)) consumedNames(e,changed,unused);
			foreach(n;unused) changed.insert(n);
			foreach(n;a) if(n in b){
				auto type=typeOf(n);
				if(!type||!type.isClassical()||n in changed) return false;
			}
			return simple(s)||simple(t);
		}
		bool forgottenByLoop(Id n){ // (the loop can forget `n` before the statement `first`, or before a conditional around it, e.g., `t` for `t:=!a; b⊕=t; a:=X(a); if i=k{ measure(x); assert(false); }`)
			if(place.canFind(Place.loop)) return false;
			auto here=(first?erpForgettableAfter:erpForgettableBefore).getPtr(erpKey(all[first?first-1:0]));
			if(here&&n in *here) return true;
			Q!(CompoundExp,size_t)[] path;
			if(!enclosingBlocks(loop,ce,path)) return false;
			path~=q(ce,first);
			SetX!Id changed; // (between the current position and `first`, e.g., `y` before the inner loop for `y:=0:𝔹; for j in 0..n{ y:=H(y); if j=k{ measure(x); assert(false); } }`)
			foreach_reverse(k,p;path){
				if(k+1<path.length){
					auto s=p[0].s[p[1]]; // (contains the position)
					if(!cast(IteExp)s&&!cast(CompoundExp)s) changedBefore(s,changed); // (a loop, with earlier iterations)
					if(n in changed) return false;
					if(auto before=erpForgettableBefore.getPtr(erpKey(s))) if(n in *before) return true;
				}
				foreach(s;p[0].s[0..p[1]]) changedBefore(s,changed);
				if(n in changed) return false;
			}
			return false;
		}
		SetX!Id needed; // (the variables of the loop that the statements after it read)
		Expression[] definitions; // (that run again after the loop)
		for(bool changes=true;changes;){
			changes=false;
			ce.s=[];
			foreach(k,s;all[0..tail]) if(place[k]==Place.loop) ce.s~=s;
			elsewhere=loopVariables.dup;
			definedElsewhere=SetX!Id.init;
			addNames(loop,elsewhere);
			visitAll(loop,(Expression y){ if(auto de=cast(DefineExp)y) addNames(de.e1,definedElsewhere); });
			ce.s=all;
			needed=SetX!Id.init;
			SetX!Id defined; // (by the statements after the loop)
			void add(SetX!Id reads){ foreach(n;reads) if(!isAfter(n)&&n in elsewhere) needed.insert(n); }
			foreach(k;first..tail){
				if(place[k]==Place.loop) continue;
				auto defines=defined.dup;
				auto reads=erpReadFirst(all[k..k+1],defines);
				auto fe=cast(ForgetExp)all[k];
				auto to=Place.after;
				if(fe&&!fe.val){
					SetX!Id forgotten;
					addNames(fe.var,forgotten);
					if(!forgotten.dup.any!(n=>n in defined||available(n,false))){
						to=Place.none;
						foreach(l;first..k) if(place[l]==Place.loop){
							SetX!Id names;
							addNames(all[l],names);
							if(forgotten.dup.any!(n=>n in names)) to=Place.loop;
						}
					}
				}
				if(to==Place.after){
					if(!reads.dup.all!(n=>available(n,false))) to=Place.loop;
					else foreach(l;k+1..tail) if(place[l]==Place.loop&&!independent(all[k],all[l])) to=Place.loop;
				}
				if(place[k]!=to){
					place[k]=to;
					changes=true;
				}
				if(to!=Place.after) continue;
				add(reads);
				defined=defines;
			}
			auto definedBefore=defined.dup;
			auto reads=erpReadFirst(last,defined);
			if(!reads.dup.all!(n=>available(n,true))){
				if(!again||first!=tail) return false;
				SetX!Id missing;
				foreach(n;reads) if(!available(n,true)) missing.insert(n);
				definitions=[];
				if(!definitionsAgain(ce,first,missing,(Id n){ // (not a variable that is consumed there)
					auto type=typeOf(n);
					return type?isAfter(n)||type.isClassical()&&available(n,false):!isAfter(n)&&n !in definedElsewhere;
				},definitions)) return false;
				defined=definedBefore;
				reads=erpReadFirst(definitions~last,defined);
				if(!reads.dup.all!(n=>available(n,true))) return false;
			}
			add(reads);
			if(!returns.length) foreach(t;types) if(!t[1].isClassical()&&!isAfter(t[0])&&t[0] in elsewhere&&t[0] !in defined&&!forgottenByLoop(t[0])){ // (`last` aborts: the quantum variables of the loop that are left leave it as well, unless it can forget them, e.g., `y` in `y:=H(0:𝔹); if c { measure(x); assert(false); } measure(y);`)
				if(!isQuantum(t[1])||t[1].freeIdentifiers.any!(id=>true)) return false;
				needed.insert(t[0]);
			}
		}
		bool changesOuter(size_t k){ // (whether the statement `k` changes or consumes a quantum variable from before the loop, also one that is defined again after it, e.g., `x` for `r:=measure(x,w); x:=0:𝔹;`)
			SetX!Id changed,mentioned,defined;
			consumedNames(all[k],changed,changed);
			addNames(all[k],mentioned);
			foreach(s;all[k+1..end+1]) visitStm(s,(Expression x){ if(auto de=cast(DefineExp)x) addNames(de.e1,defined); });
			auto copied=erpCopied.getPtr(erpKey(all[k]));
			return after.any!(v=>!v.type.isClassical()&&(v.name in changed||v.name in mentioned&&(!typeOf(v.name)||v.name in defined||permissive&&(containsAbort(all[k])||copied&&v.name in *copied)))); // (a branch that aborts can also consume it; and a copy needs what the variable depends on where the other paths use it, e.g., `t` for `measure(y,t); assert(false);` if they return `(b,t)` with `t:=!b`)
		}
		bool refreshesFromLoop(size_t k){ // (whether the statement `k` computes a quantum variable of the loop again, which the other paths keep, e.g., `forget(t=!w[0]);` before `return w;` in `for i in 0..n{ t:=!w[0]; for j in 0..m{ w[1]:=X(w[1]); if j=k{ return w; } } w[1]⊕=t; }`)
			Id name;
			return componentRefresh(all[k],name)&&!isAfter(name)&&name in definedElsewhere;
		}
		foreach(k;first..tail) if(place[k]==Place.loop&&(changesOuter(k)||permissive&&refreshesFromLoop(k))){ // (rather all statements from `first` on run after the loop then, if possible, as the other paths keep that variable, e.g., `x` for `w:=dup(y); if i=k{ r:=measure(x,w); return (y,r); }`)
			if(exit(ce,first,first)||exit(ce,first,first,true)) return true;
			break;
		}
		Q!(Id,Expression)[] locals;
		foreach(n;needed) if(auto type=typeOf(n)) locals~=q(n,type);
		Expression[] kept,stms;
		foreach(s;last) visitStm(s,(Expression x){ // (the loop forgets a variable whose definition runs again after it, so it computes it again as well, unless it can still uncompute it)
			Id name;
			if(!componentRefresh(x,name)||!definitions.any!(d=>varName(cast(Identifier)(cast(DefineExp)d).e1)==name)) return;
			auto dependencies=(first?erpDependenciesAfter:erpDependenciesBefore).getPtr(erpKey(all[first?first-1:0]));
			if(dependencies&&(*dependencies).any!(d=>d[0]==name)||kept.any!(y=>componentRefresh(y,name) is componentRefresh(x,name))) return;
			Expression.CopyArgs cargs;
			kept~=x.copy(cargs);
		});
		foreach(k,s;all[0..tail]){
			if(place[k]==Place.loop) kept~=s;
			else if(place[k]==Place.after) stms~=s;
		}
		// (the statements that stay consume variables, and others that depend on those are forgotten before)
		SetX!Id changed,mentioned;
		Q!(Id,Expression)[] availableHere;
		foreach(k;first..tail) if(place[k]==Place.loop){
			consumedNames(all[k],changed,changed);
			addNames(all[k],mentioned);
		}
		foreach(n;mentioned) if(!typeOf(n)) changed.insert(n);
		auto key=erpKey(all[first?first-1:0]);
		auto start=(first?erpTypesAfter:erpTypesBefore).getPtr(key);
		auto dependencies=(first?erpDependenciesAfter:erpDependenciesBefore).getPtr(key);
		if(changed.length&&dependencies) for(bool more=true;more;){
			more=false;
			foreach(d;*dependencies) if(d[0] !in changed&&d[1].any!(n=>n in changed)){
				changed.insert(d[0]);
				more=true;
			}
		}
		foreach(v;start?*start:types){
			auto type=v[0] in changed?typeOf(v[0]):v[1];
			if(type) availableHere~=q(v[0],type);
		}
		if(!single){ // (stands for `last` in the rest of the loop)
			single=new ReturnExp(new TupleExp([]));
			single.loc=single.e.loc=last[0].loc;
			single.erpId=erpNextId++;
			ERPReturn info;
			info.types=types;
			info.recorded=true;
			erpReturns[erpKey(single)]=info;
			erpConsumedBeforeReturn[erpKey(single)]=consumedBefore;
		}
		r.returns~=single;
		r.positions~=ce;
		r.blocks~=all;
		r.kept~=kept;
		r.stms~=definitions~stms~last;
		r.locals~=locals;
		r.available~=availableHere;
		return true;
	}
	void delegate(Expression) findNested;
	bool abortsAfterChanges(CompoundExp ce,size_t first,size_t tail){ // (whether the statements between `first` and the `assert(false)` at `tail` change or consume a quantum variable from before the loop)
		auto types=erpTypesBefore.getPtr(erpKey(ce.s[tail]));
		if(!types) return false;
		SetX!Id changed;
		foreach(s;ce.s[first..tail]) consumedNames(s,changed,changed);
		return after.any!(v=>!v.type.isClassical()&&(v.name in changed||!(*types).any!(t=>t[0]==v.name)));
	}
	ptrdiff_t abortIn(CompoundExp ce){ return ce.s.countUntil!(s=>!!cast(AssertExp)s&&endsWithReturn(s)); }
	bool distribute(CompoundExp ce,size_t tail){ // (`S; if c { … return x; } … return y;` becomes `if c { S; … return x; } else { S; … return y; }`, so that the returns can run after the loop separately, e.g., if only one of them consumes a variable of the loop; if the condition does not depend on `S`)
		auto ite=cast(IteExp)ce.s[tail];
		if(!tail||!ite||!ite.then||!endsWithReturn(ite.then)&&!(ite.othw&&endsWithReturn(ite.othw))) return false;
		SetX!Id names,changed;
		addNames(ite.cond,names);
		foreach(s;ce.s[0..tail]) consumedNames(s,changed,changed);
		if(names.dup.any!(n=>n in changed)) return false;
		bool fails=false;
		visitStm(ite.cond,(Expression x){ if(cast(CallExp)x||cast(IndexExp)x||cast(SliceExp)x||cast(DivExp)x||cast(IDivExp)x||cast(ModExp)x||cast(PowExp)x||cast(TypeAnnotationExp)x||cast(LambdaExp)x||cast(LetExp)x) fails=true; }); // (or it has effects)
		if(fails) return false;
		if(!ite.othw){
			ite.othw=new CompoundExp([]);
			ite.othw.loc=ite.loc;
		}
		r.distributed~=q(ce,ce.s);
		r.distributed~=q(ite.then,ite.then.s);
		r.distributed~=q(ite.othw,ite.othw.s);
		auto before=ce.s[0..tail],rest=ce.s[tail+1..$];
		Expression.CopyArgs cargs;
		auto copy=before.map!(s=>s.copy(cargs)).array;
		auto first=endsWithReturn(ite.then);
		ite.then.s=copy~ite.then.s~(first?[]:rest);
		ite.othw.s=before~ite.othw.s~(first?rest:[]);
		ce.s=[cast(Expression)ite];
		return true;
	}
	bool find(CompoundExp ce){ // (the statements of `ce` that run after the loop: from a block that returns on every path, all from the first one that returns on some path on, if possible)
		if(!containsReturn(ce)){ // (a block that aborts can also consume variables that the other paths keep, e.g., `d` for `t:=!d; for i in 0..n{ if i=k{ return d; } if i>l{ print(measure(d)); assert(false); } c⊕=t; }`; otherwise, it stays in the loop)
			auto tail=abortIn(ce);
			if(tail>0&&abortsAfterChanges(ce,0,tail)&&exit(ce,0,tail)) return true;
			foreach(s;tail>=0?ce.s[0..tail]:ce.s) findNested(s);
			return true;
		}
		auto end=ce.s.length; // (of the statements that are left)
		if(endsWithReturn(ce)){
			auto tail=ce.s.countUntil!(s=>containsReturn(s));
			if(exit(ce,0,tail)||permissive&&exit(ce,0,0,true)) return true;
			if(distribute(ce,tail)) return find((cast(IteExp)ce.s[0]).then)&&find((cast(IteExp)ce.s[0]).othw);
			auto last=ce.s.countUntil!(s=>!!cast(ReturnExp)s);
			if(last>=0){
				auto first=last;
				while(first&&!containsReturn(ce.s[first-1])) first--;
				if(last==tail||!exit(ce,first,last)) return exit(ce,0,0,true);
				end=first;
			}else if((last=abortIn(ce))>tail){ // (the paths that do not return abort)
				auto first=last;
				while(first&&!containsReturn(ce.s[first-1])) first--;
				if(first<last&&abortsAfterChanges(ce,first,last)&&exit(ce,first,last)) end=first;
			}
		}
		foreach(s;ce.s[0..end]){
			if(!containsReturn(s)){ findNested(s); continue; }
			if(auto ite=cast(IteExp)s){ if(!find(ite.then)||ite.othw&&!find(ite.othw)) return false; }
			else if(auto nce=cast(CompoundExp)s){ if(!find(nce)) return false; }
			else if(auto fe=cast(ForExp)s){ if(!find(fe.bdy)) return false; }
			else if(auto we=cast(WhileExp)s){ if(!find(we.bdy)) return false; }
			else if(auto re=cast(RepeatExp)s){ if(!find(re.bdy)) return false; }
			else return false; // (e.g., a `return` in the body of a `with` statement)
		}
		return true;
	}
	findNested=(Expression s){ // (the blocks of `s` that abort)
		if(auto ite=cast(IteExp)s){ find(ite.then); if(ite.othw) find(ite.othw); }
		else if(auto nce=cast(CompoundExp)s) find(nce);
		else if(auto fe=cast(ForExp)s) find(fe.bdy);
		else if(auto we=cast(WhileExp)s) find(we.bdy);
		else if(auto re=cast(RepeatExp)s) find(re.bdy);
	};
	CompoundExp bdy=null;
	if(auto fe=cast(ForExp)loop) bdy=fe.bdy;
	else if(auto we=cast(WhileExp)loop) bdy=we.bdy;
	else if(auto re=cast(RepeatExp)loop) bdy=re.bdy;
	if(!bdy||!find(bdy)||!r.returns.length){
		r.undo();
		return false;
	}
	r.cut();
	SetX!Id other;
	consumedNames(loop,r.consumed,other);
	r.restore();
	return true;
}
private const(char)* componentRefresh(Expression e,ref Id name){ // (the definition of the variable that `e` computes again, `name`, or null, see `ast.semantic_.refreshAfterChange`)
	static if(language==silq) if(auto fe=cast(ForgetExp)e) if(fe.refresh){
		name=fe.refresh.name;
		return fe.refresh.definition;
	}
	return null;
}
Expression[] erpLoopExplicit(Expression loop,FunctionDef fd,ref Expression[] rest){ // (`rest`: the code after the loop in its block)
	auto R=fd.ret;
	if(!R) return null;
	if(auto attempt=fd.loc.rep.ptr?erpPostponing.get(fd.loc.rep.ptr,0):0) if(auto after=erpJoins.getPtr(erpKey(loop))){
		ERPPostponed postponed;
		if(erpCanPostpone(loop,*after,attempt>1,postponed)){
			postponed.cut();
			Id name;
			size_t numRefreshes=0;
			while(numRefreshes<rest.length&&componentRefresh(rest[numRefreshes],name)) numRefreshes++;
			bool refreshed(Expression e){ return postponed.refreshes.any!(x=>componentRefresh(x,name) is componentRefresh(e,name)); }
			void refresh(Expression e){ // (after the loop, before its returns: the variables that the loop computes again after it changes components depend on their versions in the loop)
				if(componentRefresh(e,name)&&(*after).any!(v=>v.name==name)&&!refreshed(e)) postponed.refreshes~=e;
			}
			visitStm(loop,(Expression x){ refresh(x); });
			postponed.cut();
			if(auto r=erpLoopExplicitImpl(loop,fd,R,&postponed)){
				rest=rest[0..numRefreshes].filter!(x=>!refreshed(x)).array~rest[numRefreshes..$];
				return r;
			}
			postponed.undo();
		}
	}
	return containsReturn(loop)?erpLoopExplicitImpl(loop,fd,R,null):null;
}
private Expression[] erpLoopExplicitImpl(Expression loop,FunctionDef fd,Expression R,ERPPostponed* postponed){ // (`postponed`: the returns run after the loop)
	enum Kind{ unit, quantum, classical }
	Kind kind;
	if(R==unit) kind=Kind.unit;
	else if(isQuantum(R)) kind=Kind.quantum;
	else if(R.isClassical()) kind=Kind.classical;
	else if(!postponed) return null; // TODO: mixed classical/quantum return types
	auto permissive=postponed&&postponed.permissive;
	bool availableAtExit(ReturnExp ret,Id n){ // (for returns that run after the loop: whether the variable is still available where the rest of the loop ends)
		auto k=postponed.index(ret);
		return postponed.available[k].any!(v=>v[0]==n)&&!postponed.locals[k].any!(l=>l[0]==n&&!l[1].isClassical());
	}
	SetX!Id consumedAtReturn(ReturnExp ret,out bool known){ // (the variables that the loop consumes before the return)
		auto r=erpConsumedBeforeReturn.getPtr(erpKey(ret));
		known=!!r;
		if(!r||!postponed) return r?*r:SetX!Id.init;
		SetX!Id rest;
		foreach(n;*r) if(n in postponed.consumed&&!(permissive&&availableAtExit(ret,n))) rest.insert(n); // (not where another iteration of the analysis consumes it, or a use that copies it, e.g., `measure(t)` for a temporary `t` that the rest of the loop reads)
		return rest;
	}
	// all returns must be under classical control, consuming only variables with placeholder values
	bool ok=true;
	visitStm(loop,(Expression x){
		if(auto ret=cast(ReturnExp)x){
			auto info=erpReturns.getPtr(erpKey(ret));
			if(!info||!info.recorded||info.quantum) ok=false;
			else if(!postponed) foreach(c;info.consumed){
				if(!isQuantum(c[1])) ok=false;
				static if(language==silq) if(erpMentionsBodyWitness(c[1],fd)) ok=false; // (the placeholder would need its type)
			}
		}
	});
	static if(language==silq) visitStm(loop,(Expression x){ // (returns within `do`-`while` loops are not made explicit, TODO)
		if(cast(DoWhileExp)x&&containsReturn(x)) ok=false;
	});
	auto after=erpJoins.getPtr(erpKey(loop));
	if(!ok||!after) return null;
	// (the rewritten loop continues after the returns, so the types of the variables after it join their types at the
	// returns, e.g., `k:!ℕ` after `k+=1;` in `k:=0; while k<n { k+=1; return 0; }`, after which `k:!𝔹`)
	visitStm(loop,(Expression x){
		if(auto ret=cast(ReturnExp)x) if(auto info=erpReturns.getPtr(erpKey(ret)))
			foreach(v;*after) foreach(t;postponed?postponed.available[postponed.index(ret)]:info.types~info.consumed)
				if(t[0]==v.name&&v.type&&!isSubtype(t[1],v.type)) ok=false;
	});
	if(!ok) return null;
	visitStm(loop,(Expression x){ // (variables consumed before a return would need placeholders, TODO)
		if(auto ret=cast(ReturnExp)x){
			bool known;
			auto consumed=consumedAtReturn(ret,known);
			if(!known||(*after).any!(v=>v.name in consumed)) ok=false;
		}
	});
	if(!ok) return null;
	// A `while` condition is evaluated as `¬done && cond`, so that it is not evaluated after the return. If the condition
	// consumes variables, it would then consume them only on some paths: use `cond && ¬done` if the condition cannot fail,
	// and do not rewrite the loop otherwise.
	visitStm(loop,(Expression x){
		if(auto we=cast(WhileExp)x)
			if(erpKey(we) in erpConsumingGuards&&!cannotFail(we.cond)) ok=false;
	});
	if(auto we=cast(WhileExp)loop) if(erpKey(we) in erpConsumingGuards&&!cannotFail(we.cond)) ok=false;
	// The rewritten loops also match the patterns of their variables in the iterations after the return: a loop whose
	// pattern may not match is not rewritten, e.g., `for 0 in 0..3 { return 1; }`.
	static bool mayNotMatch(Expression p){
		if(cast(Identifier)p||cast(WildcardExp)p) return false;
		if(auto tpl=cast(TupleExp)p) return tpl.e.any!mayNotMatch;
		return true;
	}
	visitStm(loop,(Expression x){
		if(auto fe=cast(ForExp)x) if(fe.pattern&&containsReturn(fe)&&mayNotMatch(fe.pattern)) ok=false;
	});
	if(!ok) return null;
	// Consumed variables that are lifted after the loop and can be forgotten at each return consuming them keep their values
	// (the analysis `dup`s them, as they are still used); the others get placeholders. Returns consuming loop-local quantum
	// variables are not supported (TODO).
	bool forgettableAtReturns(Id n){
		bool r=true;
		visitStm(loop,(Expression x){
			if(auto ret=cast(ReturnExp)x) if(erpReturns[erpKey(ret)].consumed.any!(c=>c[0]==n)){
				auto f=erpForgettableAtReturn.getPtr(erpKey(ret));
				if(!f||n !in *f) r=false;
			}
		});
		return r;
	}
	bool capturedAtReturns(Id n){ // (by a closure, see `ERPReturn.captured`)
		bool r=false;
		visitStm(loop,(Expression x){
			if(auto ret=cast(ReturnExp)x) if(n in erpReturns[erpKey(ret)].captured) r=true;
		});
		return r;
	}
	bool needsPlaceholder(Id n){
		foreach(v;*after) if(v.name==n) return !v.lifted||!forgettableAtReturns(n)||capturedAtReturns(n);
		ok=false;
		return false;
	}
	if(!postponed) visitStm(loop,(Expression x){
		if(auto ret=cast(ReturnExp)x) foreach(c;erpReturns[erpKey(ret)].consumed) needsPlaceholder(c[0]);
	});
	if(!ok) return null;
	// The code after a statement that contains a return is guarded, but the analysis joins the paths that return with the
	// others: the variables that the paths that return do not have (defined in the guarded code, or consumed before the
	// return) cannot be used after the guard (TODO: placeholders, as for the variables that the returns consume)
	SetX!Id names(Expression[] stms){
		SetX!Id r;
		void visit(Expression e){
			visitStm(e,(Expression x){
				if(auto id=cast(Identifier)x) r.insert(varName(id));
				FunctionDef nfd=null;
				if(auto le=cast(LambdaExp)x) nfd=le.fd;
				else nfd=cast(FunctionDef)x;
				if(nfd&&nfd.body_&&!nfd.captures.length) visit(nfd.body_); // (the nested functions of the code before the analysis, whose captures are not known yet, mention them in their bodies, e.g., `o` in `b:=(λ()⇒measure(o))();`)
			});
		}
		foreach(st;stms) visit(st);
		return r;
	}
	static bool returningBranch(Expression e){ // (a conditional with a branch that returns on every path, while the other one does not: the code after it continues the other branch, see `guard`)
		auto ite=cast(IteExp)e;
		if(!ite) return false;
		bool r1=endsWithReturn(ite.then),r2=ite.othw&&endsWithReturn(ite.othw);
		return r1!=r2;
	}
	SetX!Id afterNames;
	foreach(v;*after) afterNames.insert(v.name);
	// The paths that return skip the guarded code, which can consume the quantum variables of the loop, as in `if !done { measure(y); }` for
	// `for i in 0..n{ y:=H(0:𝔹); for j in 0..m{ if j=k{ measure(y); return x; } } measure(y); }`. If such a path does not have a variable that
	// the others have at the end of a statement, it gets a placeholder there (`y:=__dummy(𝔹)`), which `else { forget(y=__dummy(𝔹)); }` forgets.
	SetX!Id placeholders; // (those variables)
	Q!(Id,Expression)[] localsAfter(Expression st){ // (the quantum variables of the loop that are available after `st`, with their types)
		auto types=permissive?erpTypesAfter.getPtr(erpKey(st)):null;
		Q!(Id,Expression)[] r;
		if(types) foreach(t;*types) if(t[0] !in afterNames&&!t[1].isClassical()&&isQuantum(t[1])){
			static if(language==silq) if(erpMentionsBodyWitness(t[1],fd)) continue;
			r~=t;
		}
		return r;
	}
	void findPlaceholders(Expression[] stms,Q!(Id,Expression)[] target){ // (`target`: the quantum variables of the loop that are available after `stms`)
		foreach(i,s;stms){
			if(!containsReturn(s)) continue;
			if(auto ret=cast(ReturnExp)s){
				foreach(v;target) if(!availableAtExit(ret,v[0])) placeholders.insert(v[0]);
				return;
			}
			auto rest=stms[i+1..$];
			if(returningBranch(s)){ // (see `guard`)
				auto ite=cast(IteExp)s;
				auto first=endsWithReturn(ite.then);
				findPlaceholders(ite.then.s~(first?[]:rest),target);
				findPlaceholders((ite.othw?ite.othw.s:[])~(first?rest:[]),target);
				return;
			}
			auto available=endsWithReturn(s)?target:localsAfter(s);
			if(auto ite=cast(IteExp)s){
				findPlaceholders(ite.then.s,available);
				if(ite.othw) findPlaceholders(ite.othw.s,available);
			}else if(auto ce=cast(CompoundExp)s) findPlaceholders(ce.s,available);
			else if(auto fe=cast(ForExp)s) findPlaceholders(fe.bdy.s,available);
			else if(auto re=cast(RepeatExp)s) findPlaceholders(re.bdy.s,available);
			else if(auto we=cast(WhileExp)s) findPlaceholders(we.bdy.s,available);
			if(endsWithReturn(s)) return;
			foreach(v;target) if(!available.any!(w=>w[0]==v[0]&&w[1]==v[1])) placeholders.insert(v[0]);
			return findPlaceholders(rest,target);
		}
	}
	if(permissive) findPlaceholders([loop],[]);
	// (as are the variables in `later` that `stms` defines on paths that do not return without consuming them first, e.g.,
	// `n` in `if c { return 0; } else { forget(n); } n:=1;` if it is available after the loop, or `n` in `if c { n:=1; }
	// else { return 0; }` if the code after the statement uses it; a variable that the code reads before is available, e.g.,
	// `x` in `x:=H(x)`)
	void definedFirst(Expression[] stms,ref SetX!Id consumed,ref SetX!Id later,bool loops){
		void add(Expression e){
			if(auto id=cast(Identifier)e) consumed.insert(varName(id));
			else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) add(c);
		}
		void read(Expression e){ visitStm(e,(Expression x){ if(auto id=cast(Identifier)x) consumed.insert(varName(id)); }); }
		foreach(st;stms){
			if(auto de=cast(DefineExp)st){
				void define(Expression e){
					if(auto id=cast(Identifier)e){ if(varName(id) in later&&varName(id) !in consumed&&varName(id) !in placeholders) ok=false; }
					else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) define(c);
				}
				read(de.e2);
				define(de.e1);
				add(de.e1);
			}else if(auto fe=cast(ForgetExp)st) add(fe.var);
			else if(auto ae=cast(AAssignExp)st) add(ae.e1);
			else if(auto ite=cast(IteExp)st){
				read(ite.cond);
				auto c1=consumed.dup,c2=consumed.dup;
				bool r1=endsWithReturn(ite.then),r2=ite.othw&&endsWithReturn(ite.othw);
				if(!r1) definedFirst(ite.then.s,c1,later,loops);
				if(ite.othw&&!r2) definedFirst(ite.othw.s,c2,later,loops);
				if(!r1) foreach(n;c1) consumed.insert(n);
				if(!r2) foreach(n;c2) consumed.insert(n);
			}else if(auto ce=cast(CompoundExp)st) definedFirst(ce.s,consumed,later,loops);
			else if(cast(CallExp)st) read(st);
			else if(!loops) continue;
			else if(auto fe=cast(ForExp)st) definedFirst(fe.bdy.s,consumed,later,loops);
			else if(auto re=cast(RepeatExp)st) definedFirst(re.bdy.s,consumed,later,loops);
			else if(auto we=cast(WhileExp)st) definedFirst(we.bdy.s,consumed,later,loops);
		}
	}
	static CompoundExp partialBranch(Expression e){ // (the other branch if it returns on some paths)
		if(!returningBranch(e)) return null;
		auto ite=cast(IteExp)e;
		auto other=endsWithReturn(ite.then)?ite.othw:ite.then;
		return other&&containsReturn(other)?other:null;
	}
	// (`prefix`: the variables that the code before `stms` mentions; the variables after the loop that it does not mention
	// may be forgotten when the loop body starts, e.g., if it only defines them again; `reached`: the code that the paths
	// that return in `stms` reach after it in the rewritten loop, see `guard`)
	void checkGuards(Expression[] stms,Expression[] cont,SetX!Id prefix,Expression[] reached){
		foreach(i,st;stms){
			if(!containsReturn(st)) continue;
			auto rest=endsWithReturn(st)?[]:stms[i+1..$]; // (the rest is not reached)
			auto later=names(cont);
			SetX!Id available,defined;
			if(permissive) available=erpReadFirst(rest,defined);
			foreach(r;rest) visitStm(r,(Expression x){
				if(auto de=cast(DefineExp)x) visitStm(de.e1,(Expression y){ if(auto id=cast(Identifier)y) if(varName(id) in later&&varName(id) !in available&&varName(id) !in placeholders) ok=false; });
			});
			auto before=prefix.dup,upTo=prefix.dup;
			foreach(n;names(stms[0..i])) before.insert(n);
			foreach(n;names(stms[0..i+1])) upTo.insert(n);
			SetX!Id carried;
			foreach(n;afterNames) if(n in upTo) carried.insert(n);
			SetX!Id consumed;
			if(!permissive) definedFirst(rest,consumed,carried,true);
			auto usedLater=names(rest~cont);
			foreach(n;carried) usedLater.insert(n);
			SetX!Id consumedBefore;
			if(!permissive||!returningBranch(st)) definedFirst([st],consumedBefore,usedLater,false);
			auto partial=partialBranch(st); // (`rest` is checked as the rest of this branch, see below)
			Expression returning=st;
			if(partial){
				auto ite=cast(IteExp)st;
				returning=partial is ite.then?ite.othw:ite.then;
			}
			auto used=names(returningBranch(st)?cont:rest~cont),inStm=names([st]);
			visitStm(returning,(Expression x){
				bool known;
				if(auto ret=cast(ReturnExp)x) foreach(n;consumedAtReturn(ret,known)) if(n in inStm&&n in used&&n !in placeholders) ok=false;
			});
			// (as do the variables that a return in `st` makes unforgettable: the rewritten loop keeps them on the path that returns,
			// e.g., `o` in `o:=dup(x); if c { if d { return measure(x); } } b:=measure(o);`)
			auto kept=names(returningBranch(st)?reached:rest~reached);
			if(!postponed) visitStm(returning,(Expression x){
				if(auto ret=cast(ReturnExp)x) if(auto info=erpReturns.getPtr(erpKey(ret)))
					foreach(n;info.unforgettable) if(n in kept) ok=false;
			});
			// (as do the loops in `st` that consume a variable from before them before a return: the rewritten loops continue,
			// so the next iteration reads it again, e.g., `n` in `n:=1; repeat 1 { forget(n); return 0; }`)
			visitStm(st,(Expression x){
				if(!isLoopStatement(x)) return;
				auto inLoop=names([x]);
				SetX!Id defs;
				visitStm(x,(Expression y){
					if(auto de=cast(DefineExp)y) visitStm(de.e1,(Expression z){ if(auto id=cast(Identifier)z) defs.insert(varName(id)); });
				});
				visitStm(x,(Expression y){
					bool known;
					if(auto ret=cast(ReturnExp)y) foreach(n;consumedAtReturn(ret,known)) if(n in inLoop&&(n in before||n !in defs)&&n !in placeholders) ok=false;
				});
			});
			if(auto ite=cast(IteExp)st){
				foreach(n;names([ite.cond])) before.insert(n);
				auto r=returningBranch(st)?reached:rest~reached;
				if(partial){
					checkGuards((cast(CompoundExp)returning).s,rest~cont,before,r);
					checkGuards(partial.s~rest,cont,before,reached);
					break;
				}
				checkGuards(ite.then.s,rest~cont,before,r);
				if(ite.othw) checkGuards(ite.othw.s,rest~cont,before,r);
			}else if(auto ce=cast(CompoundExp)st) checkGuards(ce.s,rest~cont,before,rest~reached);
			else if(auto fe=cast(ForExp)st) checkGuards(fe.bdy.s,rest~cont,before,rest~reached);
			else if(auto re=cast(RepeatExp)st) checkGuards(re.bdy.s,rest~cont,before,rest~reached);
			else if(auto we=cast(WhileExp)st) checkGuards(we.bdy.s,rest~cont,before,rest~reached);
			checkGuards(rest,cont,upTo,reached);
			break;
		}
	}
	SetX!Id condNames;
	if(auto we=cast(WhileExp)loop) condNames=names([we.cond]);
	if(auto fe=cast(ForExp)loop) checkGuards(fe.bdy.s,[],condNames,[]);
	else if(auto re=cast(RepeatExp)loop) checkGuards(re.bdy.s,[],condNames,[]);
	else if(auto we=cast(WhileExp)loop) checkGuards(we.bdy.s,[],condNames,[]);
	if(!ok) return null;
	auto loc=loop.loc;
	Expression.CopyArgs cargs;
	Identifier mk(Id n){ auto r=new Identifier(n); r.loc=loc; return r; }
	T at(T)(T e){ e.loc=loc; return e; }
	Expression dummy(Expression ty){
		auto t=ty.copy(cargs);
		static if(language==silq) keepOuterMeanings(t,fd);
		return at(new CallExp(mk(Id.s!"__dummy"),t,false,false));
	}
	auto done=freshName(),res=freshName();
	Expression notDone(){ return at(new UNotExp(mk(done))); }
	Expression[] pre=[at(new DefineExp(mk(done),at(LiteralExp.makeBoolean(false))))];
	auto which=postponed&&postponed.returns.length>1?freshName():Id.init; // (the return that ended the loop, if there are several that run after it)
	Id[][] saved; // (the variables of the loop that they read: the copies of the classical ones, each in an array, which is empty before, and the quantum ones, with placeholders before)
	if(postponed){
		if(postponed.returns.length>1) pre~=at(new DefineExp(mk(which),at(LiteralExp.makeInteger(0))));
		foreach(k,ls;postponed.locals){
			saved~=ls.map!(l=>freshName()).array;
			foreach(j,l;ls){
				if(!l[1].isClassical()) pre~=at(new DefineExp(mk(saved[k][j]),dummy(l[1])));
				else pre~=at(new DefineExp(mk(saved[k][j]),at(new TypeAnnotationExp(at(new VectorExp([])),arrayTy(l[1]),TypeAnnotationType.annotation))));
			}
		}
	}else final switch(kind){
		case Kind.unit: break;
		case Kind.quantum: pre~=at(new DefineExp(mk(res),dummy(R))); break;
		case Kind.classical:
			pre~=at(new DefineExp(mk(res),at(new TypeAnnotationExp(at(new VectorExp([])),arrayTy(R),TypeAnnotationType.annotation))));
			break;
	}
	Q!(Id,Expression)[] consumedOuter;
	SetX!Id seen;
	if(!postponed) visitStm(loop,(Expression x){
		if(auto ret=cast(ReturnExp)x) foreach(c;erpReturns[erpKey(ret)].consumed)
			if(c[0] !in seen&&needsPlaceholder(c[0])){
				seen.insert(c[0]);
				consumedOuter~=c;
			}
	});
	Expression value(ReturnExp ret){ // (without the explicit moves of the variables that keep their values, which the analysis `dup`s, e.g., `y` in `return (move(y),k);`, see `needsPlaceholder`)
		auto info=erpReturns[erpKey(ret)];
		Expression.CopyArgs args;
		args.mapExp=(Expression x,ref Expression.CopyArgs args){
			auto ce=cast(CallExp)x;
			if(!ce||ce.isSquare) return null;
			auto f=cast(Identifier)ce.e;
			if(!f||f.id!=Id.s!"move") return null;
			bool keeps(Expression a){ auto id=cast(Identifier)a; return id&&info.moved.canFind(id.id)&&!info.consumed.any!(c=>c[0]==id.id&&needsPlaceholder(c[0])); }
			bool anyKeeps(Expression a){ // (also as a component of a tuple or a vector, which `move` moves separately, see `moveSemantic`)
				if(keeps(a)) return true;
				if(auto tpl=cast(TupleExp)a) return tpl.e.any!anyKeeps;
				if(auto vec=cast(VectorExp)a) return vec.e.any!anyKeeps;
				return false;
			}
			if(!anyKeeps(ce.arg)) return null;
			Expression moved(Expression a){
				if(keeps(a)) return a.copy(args);
				Expression r;
				if(auto tpl=cast(TupleExp)a) r=new TupleExp(tpl.e.map!moved.array);
				else if(auto vec=cast(VectorExp)a) r=new VectorExp(vec.e.map!moved.array);
				else r=new CallExp(f.copy(args),a.copy(args),false,ce.isClassical_);
				r.loc=a.loc;
				return r;
			}
			return moved(ce.arg);
		};
		return ret.e.copy(args);
	}
	Expression[] exitWith(ReturnExp ret,Q!(Id,Expression)[] target){ // (`target`: the quantum variables of the loop that the paths that do not return have after the statement)
		Expression[] r;
		if(postponed){
			auto k=postponed.index(ret);
			assert(k>=0);
			foreach(j,l;postponed.locals[k]){
				if(l[1].isClassical()) r~=at(new AssignExp(mk(saved[k][j]),at(new VectorExp([cast(Expression)mk(l[0])]))));
				else r~=[cast(Expression)at(new ForgetExp(mk(saved[k][j]),dummy(l[1]))),at(new DefineExp(mk(saved[k][j]),mk(l[0])))];
			}
			if(k) r~=at(new AssignExp(mk(which),at(LiteralExp.makeInteger(k))));
			r~=at(new AssignExp(mk(done),at(LiteralExp.makeBoolean(true))));
			foreach(v;target) if(v[0] in placeholders){
				if(availableAtExit(ret,v[0])) r~=at(new ForgetExp(mk(v[0]),null));
				r~=at(new DefineExp(mk(v[0]),dummy(v[1])));
			}
			return r;
		}
		final switch(kind){
			case Kind.unit:
				if(auto tpl=cast(TupleExp)ret.e) if(!tpl.e.length) break;
				r~=at(new DefineExp(mk(freshName()),value(ret))); // (not kept, but evaluated, as by the `return`, e.g., `g()` for a function `g` that aborts, or `(0 coerce ⊥)`)
				break;
			case Kind.quantum:
				r~=at(new ForgetExp(mk(res),dummy(R)));
				r~=at(new DefineExp(mk(res),value(ret)));
				break;
			case Kind.classical:
				r~=at(new AssignExp(mk(res),at(new VectorExp([value(ret)]))));
				break;
		}
		r~=at(new AssignExp(mk(done),at(LiteralExp.makeBoolean(true))));
		foreach(c;erpReturns[erpKey(ret)].consumed) if(needsPlaceholder(c[0])) r~=at(new DefineExp(mk(c[0]),dummy(c[1])));
		return r;
	}
	Expression[] replacePlaceholders(Q!(Id,Expression)[] from,Q!(Id,Expression)[] to){
		Expression[] r;
		foreach(v;from) if(v[0] in placeholders&&!to.any!(w=>w[0]==v[0]&&w[1]==v[1])) r~=at(new ForgetExp(mk(v[0]),dummy(v[1])));
		foreach(v;to) if(v[0] in placeholders&&!from.any!(w=>w[0]==v[0]&&w[1]==v[1])) r~=at(new DefineExp(mk(v[0]),dummy(v[1])));
		return r;
	}
	Expression[] guard()(Expression[] stms,Q!(Id,Expression)[] target){
		Expression[] r;
		foreach(i,s;stms){
			if(!containsReturn(s)){
				r~=s;
				continue;
			}
			if(returningBranch(s)){ // (as in normal mode, where the branch that returns diverges)
				auto ite=cast(IteExp)s,rest=stms[i+1..$];
				decideNeverTaken(ite); // (as written, before the other branch continues with `rest`)
				CompoundExp continued(CompoundExp b){
					auto nb=at(new CompoundExp(guard((b?b.s:[])~rest,target)));
					if(b) nb.loc=b.loc;
					return nb;
				}
				if(endsWithReturn(ite.then)){
					ite.then=guardBlock(ite.then,target);
					ite.othw=continued(ite.othw);
				}else{
					ite.then=continued(ite.then);
					ite.othw=guardBlock(ite.othw,target);
				}
				r~=ite;
				break;
			}
			bool returns=endsWithReturn(s);
			auto available=returns?target:localsAfter(s);
			r~=explicitStm(s,available);
			if(returns) break; // (the rest is not reached)
			auto next=i+1;
			if(postponed) for(;next<stms.length;next++){ // (variables that are computed again after a nested loop: also after its exits, as the loop computes them again as well, see `ERPPostponed.refreshes`)
				Id name;
				if(!componentRefresh(stms[next],name)) break;
				SetX!Id used;
				addNames(stms[next],used);
				if(used.dup.any!(n=>n in placeholders)) break;
				r~=stms[next];
			}
			auto rest=guard(stms[next..$],target),replaced=replacePlaceholders(available,target);
			if(rest.length||replaced.length) r~=guarded(at(new CompoundExp(rest)),replaced.length?at(new CompoundExp(replaced)):null);
			break;
		}
		return r;
	}
	IteExp guarded(CompoundExp b,CompoundExp othw=null){
		auto r=at(new IteExp(notDone(),b,othw));
		r.erpId=erpNextId++; // (for a join point within the function of the loop, which the stage 2 records, see `returnShape` in `lowerLoopImpl`)
		return r;
	}
	CompoundExp guardBlock()(CompoundExp b,Q!(Id,Expression)[] target){
		auto nb=at(new CompoundExp(guard(b.s,target)));
		nb.loc=b.loc;
		return nb;
	}
	Expression[] explicitStm()(Expression s,Q!(Id,Expression)[] target){
		if(auto ret=cast(ReturnExp)s) return exitWith(ret,target);
		if(auto ite=cast(IteExp)s){
			ite.then=guardBlock(ite.then,target);
			if(ite.othw) ite.othw=guardBlock(ite.othw,target);
			return [ite];
		}
		if(auto ce=cast(CompoundExp)s) return [guardBlock(ce,target)];
		// loops: skip iterations once done
		CompoundExp loopBody(CompoundExp b){
			auto nb=at(new CompoundExp([cast(Expression)guarded(guardBlock(b,target))]));
			nb.loc=b.loc;
			return nb;
		}
		if(auto fe=cast(ForExp)s){ fe.bdy=loopBody(fe.bdy); return [fe]; }
		if(auto re=cast(RepeatExp)s){ re.bdy=loopBody(re.bdy); return [re]; }
		if(auto we=cast(WhileExp)s){
			if(erpKey(we) in erpConsumingGuards) we.cond=at(new AndThenExp(we.cond,notDone()));
			else we.cond=at(new AndThenExp(notDone(),we.cond));
			we.bdy=guardBlock(we.bdy,target);
			return [we];
		}
		if(auto we=cast(WithExp)s) if(we.bdy.s.length) if(auto ret=cast(ReturnExp)we.bdy.s[$-1]){ // (the value of a `return` that ends the body is returned after the transformation is reversed, as by `statementSemanticImpl(WithExp)`, e.g., `with { k:=1; } do { return k; }`)
			auto t=freshName();
			we.bdy.s[$-1]=at(new DefineExp(mk(t),ret.e));
			ret.e=mk(t);
			return [cast(Expression)we]~exitWith(ret,target);
		}
		return [s];
	}
	auto nloop=explicitStm(loop,[]);
	Expression[] exitBlock;
	foreach(c;consumedOuter) exitBlock~=at(new ForgetExp(mk(c[0]),dummy(c[1])));
	Expression[] forgetSaved(size_t k){ // (the placeholders for the return with this index)
		Expression[] r;
		foreach(j,l;postponed.locals[k]) if(!l[1].isClassical()) r~=at(new ForgetExp(mk(saved[k][j]),dummy(l[1])));
		return r;
	}
	Expression[] exitAt(size_t k){ // (the statements after the loop for the returns from the one with this index)
		Expression[] r;
		foreach(m;0..postponed.returns.length) if(m!=k) r~=forgetSaved(m);
		foreach(j,l;postponed.locals[k]){
			if(l[1].isClassical()) r~=at(new DefineExp(mk(l[0]),at(new IndexExp(mk(saved[k][j]),LiteralExp.makeInteger(0)))));
			else r~=at(new DefineExp(mk(l[0]),mk(saved[k][j])));
		}
		r~=erpExplicitExits(postponed.stms[k],fd); // (they can contain loops that return)
		if(k+1==postponed.returns.length) return r;
		return [at(new IteExp(at(new EqExp(mk(which),at(LiteralExp.makeInteger(k)))),at(new CompoundExp(r)),at(new CompoundExp(exitAt(k+1)))))];
	}
	if(postponed) exitBlock=exitAt(0);
	else final switch(kind){
		case Kind.unit: exitBlock~=at(new ReturnExp(at(new TupleExp([])))); break;
		case Kind.quantum: exitBlock~=at(new ReturnExp(mk(res))); break;
		case Kind.classical: exitBlock~=at(new ReturnExp(at(new IndexExp(mk(res),LiteralExp.makeInteger(0))))); break;
	}
	Expression[] post=[at(new IteExp(mk(done),at(new CompoundExp(exitBlock)),null))];
	if(postponed) foreach(k;0..postponed.returns.length) post~=forgetSaved(k);
	else if(kind==Kind.quantum) post~=at(new ForgetExp(mk(res),dummy(R)));
	if(erpDiverging.get(erpKey(loop),false)) post~=at(new AssertExp(at(LiteralExp.makeBoolean(false)))); // (unreachable)
	if(postponed) foreach_reverse(x;postponed.refreshes) post=x.copy(cargs)~post;
	return pre~nloop~post;
}
// Replaces the returns in the statements that follow a statement that aborts without returning in the blocks of `loop` by
// aborts: they do not run, so they need no exits, as the analysis of the original does not reach them either, e.g.,
// `if k { return (x,)[1]; }` after `assert(false);`, which does not consume `x` (see `erpAfterStatement`); the other
// statements stay, as the code after the blocks reads their definitions, e.g., `z` of `z:=vector(1,0:𝔹);` after
// `assert(false);` in `if c { return 0; } else { assert(false); z:=vector(1,0:𝔹); } measure(z);`.
private void erpRunOnce(CompoundExp source){ // (conditionals in place of the loops whose bodies return on every path, as those run at most once, e.g., `if 0<n { … return x; }` for `repeat n { … return x; }`)
	static bool simple(Expression e){ return e.subexpressions.all!(x=>cast(Identifier)x||cast(LiteralExp)x||cast(ABinaryExp)x||cast(AUnaryExp)x); } // (it can be evaluated twice)
	Expression once(Expression s){
		T at(T)(T e){ e.loc=s.loc; return e; }
		Expression.CopyArgs cargs;
		CompoundExp bdy;
		Expression cond;
		Expression[] init;
		if(auto we=cast(WhileExp)s){ bdy=we.bdy; cond=we.cond; }
		else if(auto re=cast(RepeatExp)s){ bdy=re.bdy; cond=at(new LtExp(at(LiteralExp.makeInteger(0)),re.num)); }
		else if(auto fe=cast(ForExp)s){
			auto range=fe.aggr.isRange;
			if(!range||range.leftExclusive||range.step||!simple(range.left)||fe.pattern) return null;
			bdy=fe.bdy;
			cond=range.rightExclusive?cast(Expression)at(new LtExp(range.left,range.right)):at(new LeExp(range.left,range.right));
			if(fe.var&&fe.var.name!="_") init=[at(new DefineExp(fe.var,range.left.copy(cargs)))];
		}
		if(!bdy||!containsReturn(bdy)||!endsWithReturn(bdy)) return null;
		auto runs=endsWithReturn(s); // (at least once)
		if(init.length&&bdy.s.length){
			init[0].erpId=erpNextId++;
			erpStartsBlock(init[0],bdy.s[0],true);
		}
		bdy.s=init~bdy.s;
		Expression r=runs?cast(Expression)bdy:at(new IteExp(cond,bdy,null));
		r.erpId=s.erpId;
		return r;
	}
	visitStm(source,(Expression x){
		if(auto ce=cast(CompoundExp)x) foreach(i,ref s;ce.s) if(auto r=once(s)){
			s=r;
			if(endsWithReturn(r)){ // (the code after it does not run)
				ce.s=ce.s[0..i+1];
				break;
			}
		}
	});
}
private void erpDropForgets(CompoundExp source){ // (the plain `forget`s in blocks that return or abort on every path, of variables that the rest of the path does not mention, which are forgotten all the same: what they depend on can be available in the loop, but not after it, e.g., `t` for `forget(u);` in `t:=!a; u:=dup(t); for i in 0..n{ if i=k{ a:=X(a); forget(u); assert(false); } c⊕=t; }`)
	void drop(ref Expression[] stms,ref SetX!Id later){ // (`later`: the names in the statements after `stms`, and then also those in `stms`)
		auto end=stms.countUntil!(s=>endsWithReturn(s));
		if(end>=0) later=SetX!Id.init;
		auto first=stms.length?stms[0]:null;
		Expression[] rest=end>=0?stms[end+1..$]:null;
		foreach_reverse(s;end>=0?stms[0..end+1]:stms){
			SetX!Id names;
			addNames(s,names);
			auto fe=cast(ForgetExp)s;
			if(fe&&!fe.val&&!names.dup.any!(n=>n in later)) continue;
			void nested(CompoundExp ce){
				if(!ce) return;
				auto after=later.dup;
				drop(ce.s,after);
			}
			if(auto ite=cast(IteExp)s){
				nested(ite.then);
				nested(ite.othw);
			}else nested(cast(CompoundExp)s);
			foreach(n;names) later.insert(n);
			rest=s~rest;
		}
		if(rest.length&&rest[0] !is first) erpStartsBlock(rest[0],first);
		stms=rest;
	}
	visitStm(source,(Expression x){
		if(auto ce=cast(CompoundExp)x) if(ce !is source&&endsWithReturn(ce)){
			SetX!Id later;
			drop(ce.s,later);
		}
	});
}
private void erpDropNeverTaken(CompoundExp source){ // (in place of their statements, `assert(false)`, e.g., for `s:=0; for i in 0..n{ if s=1{ forget(t); return x; } }`: the function of the loop does not know the value of `s`)
	visitStm(source,(Expression x){
		auto ite=cast(IteExp)x;
		if(!ite||!erpKey(ite)) return;
		auto n=erpNeverTaken.get(erpKey(ite),0);
		auto branch=n==1?ite.then:n==2?ite.othw:null;
		if(!branch||!branch.s.length) return;
		auto r=new AssertExp(LiteralExp.makeBoolean(false));
		r.loc=r.e.loc=branch.s[0].loc;
		static if(language==silq) r.forReturn=containsReturn(branch);
		branch.s=[cast(Expression)r];
	});
}
void erpDropUnreachable(Expression loop){
	static Expression abort(Expression ret){
		auto r=new AssertExp(LiteralExp.makeBoolean(false));
		r.loc=r.e.loc=ret.loc;
		static if(language==silq) r.forReturn=true; // (the code after a conditional whose other branch aborts as well continues only that branch, as after the `return`, see `ast.semantic_.continueAbortingBranches`)
		return r;
	}
	static bool abortReturns(ref Expression stm){ // (also without the statements after a return in its block: the analysis checks them as after a return, where the variables are consumed, not as after `assert(false)`, e.g., `y:=dup(x);` after `return (x,y)[0];`)
		if(cast(ReturnExp)stm){ stm=abort(stm); return true; }
		bool changed=false;
		visitStm(stm,(Expression x){ if(auto ce=cast(CompoundExp)x) foreach(j,ref t;ce.s) if(cast(ReturnExp)t){ t=abort(t); ce.s=ce.s[0..j+1]; changed=true; break; } });
		return changed;
	}
	for(bool changed=true;changed;){ // (until no return changes: a statement whose returns all follow statements that abort without returning aborts without returning as well, e.g., the inner loop of `repeat 1 { repeat 2 { assert(false); if k { return x; } } if k { return (x,)[1]; } }`, which the analysis of the original types as `⊥`, and after which the returns of the enclosing block do not run either)
		changed=false;
		visitStm(loop,(Expression x){
			if(auto ce=cast(CompoundExp)x) foreach(i,s;ce.s) if(erpDiverging.get(erpKey(s),false)&&!containsReturn(s)){
				foreach(j,ref t;ce.s[i+1..$]){
					auto ret=!!cast(ReturnExp)t;
					if(abortReturns(t)) changed=true;
					if(ret){ ce.s=ce.s[0..i+j+2]; break; }
				}
				break;
			}
		});
	}
}
// Moves the code after statements that contain loops with early returns into join points.
// Returns `null` if some needed information is missing.
Expression[] erpTransform(Expression[] stms,SetX!Id loopCaptured=SetX!Id.init){ // (`loopCaptured`: the variables that the function of an enclosing loop captures)
	bool ok;
	auto r=erpTransformImpl(stms,[],ok,loopCaptured);
	return ok?(r?r:[]):null;
}
// `tail`: statements to execute at the end of `stms` (a call to an enclosing join point)
Expression[] erpTransformImpl(Expression[] stms,Expression[] tail,out bool ok,SetX!Id loopCaptured){
	Expression.CopyArgs cargs;
	Expression[] r;
	foreach(i,s;stms){
		// unwrap blocks that only anchor `const` forgets of an analyzed loop (see `anchorLoopConstForgets`)
		if(auto cmp=cast(CompoundExp)s)
			if(cmp.s.length==1&&isLoopStatement(cmp.s[0]))
				s=cmp.s[0];
		bool nested=(cast(IteExp)s||cast(CompoundExp)s)&&hasLoopWithReturn(s,true,false);
		if(!nested){
			r~=s;
			if(tail.length&&endsWithReturn(s)&&i+1<stms.length){
				// the rest is unreachable, and it may not be able to call the join point (e.g., after a `return`, all
				// variables are consumed): a loop with early returns there continues with a failing `assert` instead
				auto no=LiteralExp.makeBoolean(false);
				no.loc=s.loc;
				auto unreachable=mk!AssertExp(no.loc,no);
				tail=[unreachable];
			}
			continue;
		}
		auto rest=stms[i+1..$];
		Expression[] ntail=tail;
		Expression kdef=null;
		if(rest.length){
			auto vars=erpJoins.getPtr(erpKey(s));
			auto ite=cast(IteExp)s;
			if(ite&&endsWithReturn(ite.then)!=(ite.othw&&endsWithReturn(ite.othw))){ // (the rest only continues the branch that does not return, as the code after the conditional does in normal mode, see `continuedBranch`, e.g., after `if l { while true { if k { return x; } } }`, also for a conditional without the variables of a join point, e.g., the exit test `if c{}else{ exit }` of a `do`-`while` loop with a continuation, which the lowering synthesizes; a join point would lose the dependencies of the variables that it passes, e.g., of `v` on `x` for `v:=dup(x)`)
				decideNeverTaken(ite); // (as written, before the branch that does not return continues with `rest`)
				if(!ite.othw){
					ite.othw=new CompoundExp([]);
					ite.othw.loc=ite.loc;
				}
				(endsWithReturn(ite.then)?ite.othw:ite.then).s~=rest;
			}else{
				if(!vars) return null;
				bool rok;
				auto ntrest=erpTransformImpl(rest,tail,rok,loopCaptured);
				if(!rok) return null;
				kdef=erpJoinPoint(s,ntrest,*vars,ntail,loopCaptured);
				if(!kdef) return null;
			}
		}
		bool transformBlock(CompoundExp b){
			bool bok;
			auto nb=erpTransformImpl(b.s,ntail,bok,loopCaptured);
			if(!bok) return false;
			b.s=nb;
			return true;
		}
		if(auto ite=cast(IteExp)s){
			if(!transformBlock(ite.then)) return null;
			if(!ite.othw&&ntail.length){
				ite.othw=new CompoundExp([]);
				ite.othw.loc=ite.loc;
			}
			if(ite.othw&&!transformBlock(ite.othw)) return null;
		}else if(auto cmp=cast(CompoundExp)s){
			if(!transformBlock(cmp)) return null;
		}
		if(kdef) r~=kdef;
		r~=s;
		ok=true;
		return r; // `s` absorbed the rest and the tail
	}
	if(tail.length&&!(r.length&&endsWithReturn(r[$-1])))
		r~=tail.map!(t=>t.copy(cargs)).array;
	ok=true;
	return r;
}
// whether `t` mentions witnesses of opened values in the body of `fd`, which the analysis of the transformed body declares
// under other names (not those of the parameters, see `ast.semantic_.openParameters`)
static if(language==silq)
bool erpMentionsBodyWitness(Expression t,FunctionDef fd){
	return t.freeIdentifiers.any!((id){
		auto vd=cast(VarDecl)id.meaning;
		return vd&&vd.name&&isUnionWitness(vd)&&vd.scope_&&vd.scope_.getFunction() is fd&&!fd.params.any!(p=>p.witnessNames.canFind(vd.name.id));
	});
}
// builds `def k(params){ rest }` and the call `return k(args)` (in `tail`)
Expression erpJoinPoint(Expression s,Expression[] rest,ERPVar[] vars,out Expression[] tail,SetX!Id loopCaptured){ // (`loopCaptured`: variables that the join point captures as well, as for `const` variables, see `erpTransform`)
	import ast.substitute:statementFreeVarsImpl,defineLhsBoundVarsImpl;
	Expression.CopyArgs cargs;
	SetX!Id used; // (not those that `rest` defines before it reads them, e.g., `x` in `x:=vector(0,…); n:=x.length;`)
	{
		SetX!Id definedBefore;
		void visitRest(Expression[] stms){
			foreach(st;stms){
				if(auto ce=cast(CompoundExp)st) if(!ce.blscope_){ visitRest(ce.s); continue; }
				statementFreeVarsImpl(st,(Identifier y){ if(y.id !in definedBefore) used.insert(y.id); return 0; });
				if(auto de=cast(DefineExp)st) defineLhsBoundVarsImpl(de.e1,(Identifier y){ definedBefore.insert(y.id); return 0; });
			}
		}
		visitRest(rest);
	}
	// (the variables that `s` defines and that the types of the parameters mention are passed as well, e.g., `n` for `x:𝔹^n`)
	SetX!Id defined;
	visitStm(s,(Expression x){ if(auto de=cast(DefineExp)x) visitStm(de.e1,(Expression y){ if(auto id=cast(Identifier)y) defined.insert(varName(id)); }); });
	for(bool changed=true;changed;){
		changed=false;
		foreach(v;vars){
			if(v.name !in used||v.isConst||v.name in loopCaptured) continue;
			foreach(id;v.type.freeIdentifiers){
				auto n=id.meaning&&id.meaning.name?id.meaning.name.id:id.id;
				if(n in used||n !in defined||!vars.any!(w=>w.name==n&&!w.isConst&&w.name !in loopCaptured)) continue;
				used.insert(n);
				changed=true;
			}
		}
	}
	Parameter[] params;
	Expression[] args,definitions; // (of the lifted variables and of the values that are coerced back)
	SetX!Id localNames;
	foreach(v;vars) if(v.name !in loopCaptured) localNames.insert(v.name); // (the calls in the function of the loop have the variables that it captures)
	static if(language==silq){
		// (the witnesses of opened values are not passed: the analysis of the transformed code declares them under other
		// names, e.g., `n₍₁₎` for `x:𝔹^n₍₁₎` after `x:=e` with `e:𝔹[]`; the join point opens the values again, with the same
		// witnesses, see `ast.semantic_.openUnions`)
		bool renamed(Identifier id){
			auto n=id.meaning&&id.meaning.name?id.meaning.name.id:id.id;
			return n !in loopCaptured&&vars.any!(w=>w.name==n&&w.renamed); // (not those that the function of an enclosing loop captures, which keep their names)
		}
		SetX!Id opened;
	}
	foreach(v;vars){
		if(v.name !in used||v.isConst||v.name in loopCaptured) continue;
		static if(language==silq) if(v.renamed) continue;
		auto pname=mk!Identifier(s.loc,v.name);
		auto type=v.type.copy(cargs);
		auto argKind=TypeAnnotationType.annotation; // (`conversion` for a weakened type that is not a supertype, see `weakeningAnnotation`)
		// (types of parameters cannot mention other parameters, and the calls may have other versions of the variables that
		// the join point captures, e.g., the parameters of a nested join point: such a type is weakened, and the value is
		// coerced back)
		bool local(Identifier id){ return id.id in localNames||id.meaning&&id.meaning.name&&id.meaning.name.id in localNames; }
		Expression target=null; // (the type that the value is coerced back to)
		Id[] witnesses; // (that the definition of the value declares)
		static if(language==silq) if(v.type.freeIdentifiers.any!local){
			target=v.type;
			static if(language==silq){
				foreach(id;v.type.freeIdentifiers){
					auto n=id.meaning&&id.meaning.name?id.meaning.name.id:id.id;
					if(renamed(id)&&n !in opened&&!witnesses.canFind(n)) witnesses~=n;
				}
				foreach_reverse(n;witnesses) target=unionOf(n,vars.find!(w=>w.name==n).front.type,target);
			}
			Expression weakened=null;
			if(!target.freeIdentifiers.any!local) weakened=target; // (e.g., `𝔹[]` for `x:𝔹^n₍₁₎`)
			else if(auto w=weakenedUnionType(v.type,localNames)){
				weakened=w;
				if(cast(UnionTy)target&&!typeExplicitConversion(weakened,target,TypeAnnotationType.coercion)){ target=null; witnesses=[]; } // (the value keeps the weakened type if the coercion would not determine the witnesses, e.g., for `⋃[n:!ℕ]. 𝔹^(k·n)`)
			}
			if(weakened){
				type=weakened.copy(cargs);
				argKind=weakeningAnnotation(v.type,weakened);
				if(target is weakened) target=null;
			}else{ target=null; witnesses=[]; }
		}
		Expression definition(Expression value){
			if(target){
				value=new TypeAnnotationExp(value,target.copy(cargs),TypeAnnotationType.coercion);
				value.loc=s.loc;
			}
			auto def=new DefineExp(new Identifier(v.name),value);
			def.loc=def.e1.loc=s.loc;
			static if(language==silq){
				def.witnessNames=witnesses;
				foreach(n;witnesses) opened.insert(n);
			}
			return def;
		}
		if(v.lifted){
			auto tmp=mk!Identifier(s.loc,freshName());
			auto param=mk!Parameter(s.loc,true,tmp,type);
			params~=param;
			auto dupe=mk!CallExp(s.loc,new Identifier(Id.s!"dup"),tmp.copy(),false,false);
			definitions~=definition(dupe);
		}else{
			auto param=mk!Parameter(s.loc,false,pname,type);
			params~=param;
			if(target||witnesses.length){
				auto use=mk!Identifier(s.loc,v.name);
				use.moved=true;
				definitions~=definition(use);
			}
		}
		auto arg=mk!Identifier(s.loc,v.name);
		if(argKind==TypeAnnotationType.conversion){ // (the call does not convert its arguments)
			auto conv=mk!TypeAnnotationExp(s.loc,arg,type.copy(cargs),argKind);
			args~=conv;
		}else args~=arg;
	}
	static if(language==silq){ // (the witnesses that the join point captures are not its own to forget, e.g., `n₍₁₎` after `x:=x~x` with `x:𝔹[]` in the body of a loop, where `x` has another type after the statement)
		SetX!Id captured;
		foreach(v;vars) if(v.renamed&&v.name in used&&v.name !in opened) captured.insert(v.name);
		if(captured.length) rest=withoutForgets(rest,captured,true);
	}
	auto kname=mk!Identifier(s.loc,freshName());
	auto body_=mk!CompoundExp(rest[0].loc,definitions~rest);
	auto fd=new FunctionDef(kname,params,true,null,body_);
	fd.annotation=pure_;
	fd.inferAnnotation=true;
	fd.loc=s.loc;
	fd.attributes[Id.s!"silq-join"]=LiteralExp.makeString("join");
	auto call=mk!CallExp(s.loc,kname.copy(),new TupleExp(args),false,false);
	auto ret=mk!ReturnExp(s.loc,call);
	tail=[ret];
	return fd;
}
static if(language==silq)
Declaration mergedWitness(IteExp ite,Declaration w){ // (the witness that the merge of `ite` declares for the witness `w` of one of its branches, which has the value of `w` there, e.g., `n₍₆₎` for `n₍₄₎` in `if true { v:=x coerce 𝔹[]; } else { v:=x coerce 𝔹[]; }`, see `ast.scope_.Scope.mergeWitnesses`, or `null`)
	foreach(b;only(ite.then,ite.othw)) if(b) if(auto bs=cast(BlockScope)b.blscope_)
		foreach(mw;bs.mergeWitnesses) if(auto id=cast(Identifier)mw[1]) if(id.meaning is w) return mw[0];
	return null;
}
static if(language==silq)
Declaration mergedWitness(Expression root,Expression stm,Declaration w){ // (the witness that the merges of the conditionals in `root` around the statement `stm` declare for its witness `w`, or `w`)
	IteExp[] path;
	bool find(Expression e){
		if(e is stm) return true;
		if(auto ite=cast(IteExp)e){
			path~=ite;
			if(find(ite.then)||ite.othw&&find(ite.othw)) return true;
			path=path[0..$-1];
			return false;
		}
		if(auto ce=cast(CompoundExp)e) return ce.s.any!find;
		return false;
	}
	if(!find(root)) return w;
	foreach_reverse(ite;path){
		auto mw=mergedWitness(ite,w);
		if(!mw) break;
		w=mw;
	}
	return w;
}
// syntactic check whether a statement always ends in a `return` (or does not complete otherwise, e.g., `assert(false)`)
bool endsWithReturn(Expression e){
	if(cast(ReturnExp)e) return true;
	if(auto ae=cast(AssertExp)e) return literalIs!(v=>v==0)(ae.e);
	if(auto ce=cast(CompoundExp)e) return ce.s.any!endsWithReturn; // (the statements after the one that does not complete are not reached)
	if(auto ite=cast(IteExp)e) return ite.othw&&endsWithReturn(ite.then)&&endsWithReturn(ite.othw);
	// (loops that only exit by a `return`, as for `definitelyReturns`, e.g., `while true { … }`)
	if(auto we=cast(WhileExp)e) return literalIs!(v=>v!=0)(we.cond);
	if(auto re=cast(RepeatExp)e) return literalIs!(v=>v>0)(re.num)&&endsWithReturn(re.bdy);
	static if(language==silq) if(auto dw=cast(DoWhileExp)e) return endsWithReturn(dw.bdy)||literalIs!(v=>v!=0)(dw.cond);
	if(auto we=cast(WithExp)e) return endsWithReturn(we.trans)||endsWithReturn(we.bdy);
	return false;
}
// (also if `e` is not yet analyzed, e.g., `false`)
private bool literalIs(alias pred)(Expression e){
	if(!e.type){
		if(auto id=cast(Identifier)e){
			if(id.id==Id.s!"true") return pred(ℤ(1));
			if(id.id==Id.s!"false") return pred(ℤ(0));
		}
		if(!cast(LiteralExp)e) return false;
	}
	auto v=e.asIntegerConstant();
	return v&&pred(v.get());
}

// drops the statements after one that does not complete, also in the branches of conditionals (as `guard` does); `diverging`: the copies of statements whose analysis does not complete, e.g., a conditional whose branches abort by an expression of an empty type (the code after it would need the definitions after a failing `assert` in a branch, e.g., `n` in `if c { n:=(2 coerce ⊥); } else { assert(false); n:=3; } s+=n;`)
static if(language==silq)
private struct ClassicalPart{ // (see `classicalPart`)
	Identifier base;
	size_t[] indices;
	bool length;
	@property Id name(){ return Id.intern(varName(base).str~indices.map!(i=>text("[",i,"]")).join~(length?".length":"")); }
	Expression read(Location loc){ // (not analyzed)
		Expression r=mk!Identifier(loc,varName(base));
		foreach(i;indices) r=mk!IndexExp(loc,r,LiteralExp.makeInteger(i));
		if(length) r=mk!FieldExp(loc,r,mk!Identifier(loc,Id.s!"length"));
		return r;
	}
}
// a classical part of a quantum variable, which code can always read: the length of an array, e.g., `y.length`, also for a call with this
// value, e.g., `size(y)` with `def size[n:!ℕ](const x:𝔹^n)lifted⇒n;`, or a component, e.g., `t[0]` for `t:!ℕ×𝔹` (without a variable if `e` is not one)
static if(language==silq)
private ClassicalPart classicalPart(Expression e){
	static bool isQuantum(Identifier id){ return id&&id.type&&!id.type.isClassical()&&id.constLookup; }
	static ClassicalPart path(Expression e){
		ClassicalPart r;
		if(auto id=cast(Identifier)e){
			if(isQuantum(id)) r.base=id;
			return r;
		}
		auto idx=cast(IndexExp)e;
		if(!idx||idx.byRef||!idx.e.type) return r;
		auto i=idx.a.asIntegerConstant();
		auto tt=idx.e.type.isTupleTy();
		if(!i||!tt||i.get()<0||i.get()>=tt.length) return r;
		r=path(idx.e);
		r.indices~=i.get().to!size_t;
		return r;
	}
	if(!e.type||!e.type.isClassical()||!e.isSemCompleted()||cast(FunTy)e.type||isTypeTy(e.type)) return ClassicalPart.init;
	if(auto fe=cast(FieldExp)e){
		if(fe.f.meaning||fe.f.name!="length") return ClassicalPart.init;
		auto r=path(fe.e);
		r.length=true;
		return r;
	}
	if(cast(IndexExp)e) return path(e);
	auto ce=cast(CallExp)e;
	if(!ce||ce.type!=ℕt(true)) return ClassicalPart.init;
	Q!(Identifier,Expression)[] arrays; // (the arguments with their lengths)
	foreach(x;cast(TupleExp)ce.arg?(cast(TupleExp)ce.arg).e:[ce.arg]){
		auto oe=cast(OpenExp)x;
		auto argument=oe?oe.e:x;
		auto id=cast(Identifier)argument;
		if(!isQuantum(id)) continue;
		if(auto vt=cast(VectorTy)x.type) arrays~=q(id,vt.num);
	}
	if(!arrays.length) return ClassicalPart.init;
	auto value=withoutDeclarations(ce).eval();
	if(cast(CallExp)value) return ClassicalPart.init;
	foreach(a;arrays) if(value==a[1]) return ClassicalPart(a[0],[],true);
	return ClassicalPart.init;
}
static if(language==silq)
private bool annotatesLength(TypeAnnotationExp tae){ // (an annotation of the program that reads the length of a variable, e.g., `x coerce _^y.length`: the parts of a loop have the analyzed type instead, whose witnesses are recorded, as the variable is not available in all of them)
	return !tae.weakening&&tae.type&&tae.isSemCompleted()&&tae.t&&tae.t !is tae.type&&tae.t.subexpressions.any!((x){
		auto fe=cast(FieldExp)x;
		return fe&&!fe.f.meaning&&fe.f.name=="length"&&!!cast(Identifier)unwrap(fe.e);
	});
}
static if(language==silq)
private Expression forgetWrapperCopy(Expression e,ref Expression.CopyArgs args){ // (the copy of a `let` expression that the analysis wraps around an expression for the forgets after it, see `ast.lastuse.LastUses`, is the copy of that expression: the analysis of the copy places its own forgets, and the block of the `let` expression would scope the openings of the expression, which the analysis declared where the expression is, e.g., the witness `n₍₅₎` of `y` for the call in `a+=lq(y);`, which a `do`-`while` loop returns as a definition of its body)
	auto let=cast(LetExp)e;
	if(!let||!let.forgetWrapper) return null; // (not one that the program writes, e.g., `let{ t:=(λ()qfree⇒dup(x))(); forget(x); } in t`)
	auto fwd=let.isForward(true);
	return fwd?fwd.copy(args):null;
}
static if(language==silq)
private bool divergingStatement(Expression src){ // (a statement whose analysis does not complete, whose copy the code after it does not follow, see `reachableStatements`; not a `with` statement: `reachableStatements` keeps its parts, so the code after it, which the analysis of the loop checked, can follow it, e.g., the write-back of a borrowed component, `__tmp5:=__tmp1;`, after `with { s:=(__tmp1 coerce ⊥); } do { … }` for the replacement of `x[1..3]` that `borrowAccessedComponents` borrows as `__tmp5`, which the inverse of the borrowing `with` statement needs)
	return src.type&&isEmpty(src.type)&&!cast(WithExp)src;
}
Expression[] reachableStatements(Expression[] stms,SetX!Expression diverging=SetX!Expression.init){
	foreach(i,x;stms){
		if(auto ite=cast(IteExp)x){
			ite.then.s=reachableStatements(ite.then.s,diverging);
			if(ite.othw) ite.othw.s=reachableStatements(ite.othw.s,diverging);
		}
		if(endsWithReturn(x)||x in diverging) return stms[0..i+1];
	}
	return stms;
}
// splices nested blocks used as statements (which are analyzed in the enclosing scope) into the enclosing block
Expression[] flattenStatementBlocks(Expression[] stms){
	Expression[] r;
	foreach(x;stms){
		if(auto ce=cast(CompoundExp)x){
			r~=flattenStatementBlocks(ce.s);
			continue;
		}
		if(auto ite=cast(IteExp)x){ // (also in the branches of conditionals)
			ite.then.s=flattenStatementBlocks(ite.then.s);
			if(ite.othw) ite.othw.s=flattenStatementBlocks(ite.othw.s);
		}
		r~=x;
	}
	return r;
}
