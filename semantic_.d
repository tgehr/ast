// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.semantic_;
import astopt;

import std.array,std.algorithm,std.range,std.exception;
import std.meta: AliasSeq;
import std.format, std.conv, util.tuple:Q=Tuple,q=tuple;
import ast.lexer,ast.scope_,ast.expression,ast.type,ast.conversion;
import ast.declaration,ast.error,ast.reverse,util;
import ast.lowerings;
import ast.looplowering;
import ast.modules: importModule, getPreludeScope, isInPrelude;
import ast.callfailure;

private int freshNameCounter=0;
Id freshName(){ // TODO: improve mechanism for generating temporaries
	return Id.intern(text("__tmp",freshNameCounter++));
}
Identifier temporaryIdentifier(Id name,Location loc){
	auto id=mk!Identifier(loc,name);
	id.isTemporary=true;
	return id;
}
Identifier temporaryIdentifier(Location loc){ return temporaryIdentifier(freshName(),loc); }
// For a long-running host that checks one file after another in one process
// (the language server): resetting the counter between checks numbers each
// check's temporaries as a fresh compile would. They appear in diagnostics.
void resetFreshNameCount(int count){ freshNameCounter=count; }
int freshNameCount(){ return freshNameCounter; }

private Expression getPreludeTy(string name,Expression arg,bool isClassical,Location loc,Scope isc){ // (a type that a function of the prelude constructs, e.g., `uint[n]`) // TODO: do not require a scope
	assert(arg.isSemEvaluated());
	auto sym=getPreludeSymbol(name,loc,isc);
	if(!sym.isSemCompleted()) return null;
	sym.constLookup=true;
	auto ce=mk!CallExp(loc,sym,arg,true,isClassical);
	ce.type=isClassical?ctypeTy:qtypeTy;
	ce.constLookup=true;
	ce.setSemEvaluated();
	return ce;
}
Expression getFixedIntTy(Expression bits,bool isSigned,bool isClassical,Location loc,Scope isc){
	return getPreludeTy(isSigned?"int":"uint",bits,isClassical,loc,isc);
}
Expression getℤmodTy(Expression N,bool isStar,bool isClassical,Location loc,Scope isc){
	return getPreludeTy(isStar?"ℤstar":"ℤmod",N,isClassical,loc,isc);
}
Scope preludeTyScope(Expression type){ // (the scope of the use of the prelude function in such a type, to construct another one)
	auto id=cast(Identifier)(cast(CallExp)type).e;
	assert(!!id);
	return id.scope_;
}

Identifier getDup(Location loc,Scope isc){
	return getPreludeSymbol("dup",loc,isc);
}

Expression getTypedDup(Expression ty, Location loc, Scope isc){
	assert(ty);
	auto r=mk!CallExp(loc,getDup(loc, isc), ty, true, false);
	r.type = funTy([true], ty, ty, false, false, Annotation.qfree, true);
	r.sstate = SemState.completed;
	return r;
}

Expression dupExp(Expression e, Location loc, ExpSemContext context){
	static if(language==silq){
		if(e.isSemCompleted()) {
			auto r=mk!CallExp(loc,getTypedDup(e.type, loc, context.sc), e, false, false);
			r.type = e.type;
			r.constLookup = context.constResult!=ConstResult.no;
			r.setSemCompleted();
			return r;
		}
		auto r=mk!CallExp(loc,getDup(loc, context.sc),e,false,false);
		return r;
	}else return e;
}

void propErr(Expression e1,Expression e2){
	if(e1.isSemError()) e2.setSemForceError();
}

DataScope isInDataScope(Scope sc){
	auto asc=cast(AggregateScope)sc;
	if(asc) return cast(DataScope)asc.parent;
	return null;
}

AggregateTy isDataTyId(Expression e){
	if(auto ce=cast(CallExp)e)
		return isDataTyId(ce.e);
	if(auto id=cast(Identifier)e)
		if(auto decl=cast(DatDecl)id.meaning)
			return decl.dtype;
	if(auto fe=cast(FieldExp)e)
		if(auto decl=cast(DatDecl)fe.f.meaning)
			return decl.dtype;
	return null;
}

void declareParameters(P)(Expression parent,bool isSquare,P[] params,Scope sc)if(is(P==Parameter)||is(P==DatParameter)){
	SetX!P previous;
	foreach(ref p;params){
		if(!p.dtype){ // !ℝ is the default parameter type for () and * is the default parameter type for []
			if(isSquare){
				p.dtype=typeTy();
			}else{
				p.dtype=ℝ(true);
			}
		}
		static if(language==silq) removeDefaultValue(p,sc); // e.g., `n: !ℕ=3` (error recovery)
		p=cast(P)varDeclSemantic(p,sc);
		assert(!!p);
		propErr(p,parent);
		if(!p.isSemError()&&p.dtype){
			Parameter dep;
			Identifier depId;
			foreach(id;p.dtype.freeIdentifiers){
				auto pp=cast(P)id.meaning;
				if(!pp) continue;
				if(pp in previous){
					dep=pp;
					depId=id;
					break;
				}
				if(dep) break;
			}
			static if(language==silq) if(auto fd=cast(FunctionDef)parent) if(fd.separateInputs) dep=null;
			if(dep){
				sc.error(format("type of parameter `%s` depends on earlier parameter `%s`",p.getName,depId.name),depId.loc);
				sc.note(format("parameter `%s` declared here",dep.getName),dep.loc);
				p.setSemForceError();
				propErr(p,parent);
			}
		}
		if(p.scope_||!p.name) sc.addDefaultDependency(p); // (not for a redefinition)
		if(p.scope_) sc.lastUses.definition(p,null);
		previous.insert(p);
	}
}

VarDecl addVar(Id name,Expression ty,Location loc,Scope sc,Expression typeSource=null){ // (`typeSource`: for diagnostics, see `VarDecl.typeSource`)
	auto id=mk!Identifier(loc,name);
	auto var=mk!VarDecl(loc,id);
	var.vtype=ty;
	var.typeSource=typeSource;
	if(var.vtype){
		if(!sc) var.setSemCompleted();
		else var=varDeclSemantic(var,sc);
		assert(!!var);
	}else var.setSemError();
	return var;
}

void prepareFunctionDef(FunctionDef fd,Scope sc){
	auto fsc=fd.fscope_;
	if(!fsc) return;
	if(fd.body_&&!fd.body_.blscope_) fd.body_.blscope_=new BlockScope(fsc);
	if(auto dsc=isInDataScope(sc)){
		auto id=mk!Identifier(dsc.decl.loc,dsc.decl.name.name);
		id.meaning=dsc.decl;
		id=cast(Identifier)expressionSemantic(id, ExpSemContext.forType(sc));
		assert(!!id);
		Expression ctxty=id;
		if(dsc.decl.hasParams){
			auto args=dsc.decl.params.map!((p){
				auto id=new Identifier(p.name.name);
				id.meaning=p;
				auto r = expressionSemantic(id, ExpSemContext.forType(sc));
				assert(r.isSemCompleted());
				return r;
			}).array;
			assert(dsc.decl.isTuple||args.length==1);
			auto ce = new CallExp(ctxty, dsc.decl.isTuple ? new TupleExp(args) : args[0], true, false);
			ctxty = expressionSemantic(ce, ExpSemContext.forType(sc));
			assert(ctxty.isSemCompleted());
			assert(isType(ctxty));
		}
		ctxty=ctxty.eval();
		if(dsc.decl.name.name==fd.name.name){
			assert(!fd.body_||!!fd.body_.blscope_);
			fd.isConstructor=true;
			if(!fd.isSemError())
				dsc.decl.constructor=fd;
			if(fd.rret){
				sc.error("constructor cannot have return type annotation",fd.loc);
				fd.setSemError();
			}else{
				assert(dsc.decl.dtype);
				fd.ret=ctxty;
			}
			if(dsc.decl.context){
				fd.context=dsc.decl.context; // TODO: ok?
				static if(language==psi) fd.contextVal=fd.context;
			}
			if(!fd.body_) return;
			auto thisVar=addVar(Id.s!"this",ctxty,fd.loc,fd.body_.blscope_); // the `this` variable
			fd.thisVar=thisVar;
			if(!fd.body_.s.length||!cast(ReturnExp)fd.body_.s[$-1]){
				auto thisid=mk!Identifier(fd.loc,thisVar.getName);
				auto rete=mk!ReturnExp(thisid.loc,thisid); // (analyzed together with the constructor body)
				fd.body_.s~=rete;
			}
		}else{
			static if(language==psi) fd.contextVal=addVar(Id.s!"this",unit,fd.loc,fsc);
			assert(!fd.body_||!!fd.body_.blscope_);
			assert(fsc.allowMerge);
			fsc.allowMerge=false; // TODO: this is hacky
			if(fd.body_) fd.context=addVar(Id.s!"this",ctxty,fd.loc,fd.body_.blscope_);
			fsc.allowMerge=true;
		}
		assert(dsc.decl.dtype);
	}else if(auto nsc=cast(NestedScope)sc){
		if(!fd.context) fd.context=addVar(Id.s!"`outer",contextTy(true),fd.loc,null); // TODO: replace contextTy by suitable record type; make name `outer` available
		static if(language==psi) fd.contextVal=fd.context;
	}
	static if(language==silq) auto quantumEntry=fd.capturedDecls.any!((d){ auto type=fd.startType(d); return type&&type.hasQuantumComponent(); }); // (also a classical variable that the function makes quantum before it calls itself, see `captureChanged`)
	else enum quantumEntry=false;
	if(quantumEntry||fd.capturedDecls.any!(d=>d.isLinear||typeForDecl(d)&&typeForDecl(d).hasQuantumComponent())){
		assert(!!fd.context);
		fd.context.vtype=contextTy(false);
	}
	updateFunctionDependency(fd);
}

Expression presemantic(Declaration expr,Scope sc){
	bool success=true; // dummy
	if(!expr.scope_) makeDeclaration(expr,success,sc,false,false);
	if(auto dat=cast(DatDecl)expr){
		if(dat.dtype) return expr;
		auto dsc=new DataScope(sc,dat);
		assert(!dat.dscope_);
		dat.dscope_=dsc;
		dat.dtype=new AggregateTy(dat,!dat.isQuantum);
		if(dat.hasParams) declareParameters(dat,true,dat.params,dsc);
		if(!dat.body_.ascope_) dat.body_.ascope_=new AggregateScope(dat.dscope_);
		if(cast(NestedScope)sc) dat.context = addVar(Id.s!"`outer",contextTy(true),dat.loc,null);
		static if(language==silq){
			if(!sc.isInPrelude||!dat.isQuantum){
				sc.error("unsupported",dat.loc);
				dat.setSemError();
				return dat;
			}
		}
		foreach(ref exp;dat.body_.s) exp=makeDeclaration(exp,success,dat.body_.ascope_,false,false);
		foreach(ref exp;dat.body_.s) if(auto decl=cast(Declaration)exp) exp=presemantic(decl,dat.body_.ascope_);
	}
	if(auto fd=cast(FunctionDef)expr){
		if(fd.fscope_) return fd;
		auto fsc=new FunctionScope(sc,fd);
		fd.type=unit;
		fd.fscope_=fsc;
		if(!fd.context && cast(NestedScope)sc && !isInDataScope(sc))
			fd.context=addVar(Id.s!"`outer",contextTy(true),fd.loc,null);
		fd.declaringParameters=true;
		declareParameters(fd,fd.isSquare,fd.params,fsc); // parameter variables
		fd.declaringParameters=false;
		if(fd.rret){
			auto source=fd.rret.isSemCompleted()?null:fd.rret.copy();
			auto value=evaluateAnnotation(fd,fd.rret);
			if(fd.annotationDependsOnInference&&value&&source&&fd.body_){ // (evaluated again in each analysis, see `annotationSource`)
				fd.annotationSource=source;
				fd.annotationValue=value;
				evaluateAnnotationAgain(fd); // (if the value is outdated already)
				fd.inferringReturnType=true;
				for(auto efd=sc.getFunction();efd;efd=efd.scope_?efd.scope_.getFunction():null) efd.nestedAnnotations=true; // (the end of the analysis of a nested function does not compare the annotation with the return type, see `annotationMismatch`)
			}else fd.ret=value;
			if(fd.ret&&fd.ret.isSemCompleted()) foreach(id;fd.ret.freeIdentifiers){
				assert(!!id.meaning);
				typeConstBlockDecl(id.meaning,fd,sc);
			}
			setFtype(fd,true);
			if(!fd.body_){
				switch(fd.getName){
					case "invQImpl":
						// capture c:
						auto id=mk!Identifier(fd.loc,"c");
						expressionSemantic(id,expSemContext(fsc,ConstResult.yes,InType.no,InConst.yes));
						break;
					default: break;
				}
				return expr;
			}
		}
		if(!fd.body_){
			sc.error("function without body should have a return type annotation",fd.loc);
			fd.setSemError();
			return expr;
		}
		if(fd.isSemCompleted())
			return fd;
		prepareFunctionDef(fd,sc);
	}
	return expr;
}
Expression evaluateAnnotation(FunctionDef fd,Expression rret){ // (the value of the return type annotation, in the function scope before the analysis of the body)
	auto fsc=fd.fscope_;
	fd.evaluatingAnnotation=true;
	fd.annotationScope=fsc; // (reset if an analysis of the function is skipped meanwhile, see `reanalyzeDependents`)
	fd.rret=expressionSemantic(rret,ExpSemContext.forType(fsc));
	auto value=typeSemantic(fd.rret,fsc);
	fd.evaluatingAnnotation=false;
	propErr(fd.rret,fd);
	return value;
}
void evaluateAnnotationAgain(FunctionDef fd){ // (in a new function scope, see `annotationSource`)
	if(!fd.annotationSource||fd.isSemError()) return;
	for(int i=0;fd.annotationScope !is fd.fscope_&&i<=astopt.inferenceLimit;i++){
		auto value=evaluateAnnotation(fd,fd.annotationSource.copy());
		if(!value){
			fd.setSemError();
			return;
		}
		fd.annotationValue=value;
	}
}
void joinAnnotation(FunctionDef fd){ // (at the start of an analysis, see `annotationSource`)
	if(fd.ftypeFinal) return; // (compared at the end of the analysis, see `annotationMismatch`)
	auto nret=fd.ret?joinTypes(fd.ret,fd.annotationValue):fd.annotationValue;
	if(!nret) nret=fd.annotationValue; // (the incompatible returned values are reported)
	if(nret==fd.ret) return;
	if(fd.sealed) fd.unseal();
	fd.ret=nret;
	fd.ftype=null;
	setFtype(fd,true);
}
bool annotationMismatch(FunctionDef fd){ // (once the types that the value of the annotation depends on are final, see `annotationSource`)
	if(!fd.annotationSource||fd.isSemError()) return false;
	if(fd.ret==fd.annotationValue){
		fd.annotationSource=null;
		return false;
	}
	auto inferred=fd.ret;
	resetFunction(fd,fd); // (also evaluates the annotation again, in the new scope with the parameters, which it can mention, before the body opens them, see `evaluateAnnotationAgain`)
	fd.annotationSource=null;
	if(fd.isSemError()) return true; // (error recovery: the value of the annotation is not known after all, e.g., `typeof(f())` once `f` turns out to have a `return` with an error, see `returnTypeUnknown`)
	fd.ret=fd.annotationValue; // (analyzed again with the value of the annotation, which reports the returned values that are incompatible with it)
	fd.inferringReturnType=false;
	functionDefSemantic(fd,fd.scope_);
	if(!fd.isSemError()){ // (e.g., the value of the annotation is smaller with a smaller return type)
		fd.scope_.error("unable to determine return type for function",fd.loc);
		fd.scope_.note(format("the return type annotation evaluates to `%s` for the return type `%s`",fd.annotationValue,inferred),fd.rret.loc);
		fd.setSemForceError(); // (the analysis completed)
	}
	return true;
}

bool inWithTransformation(Scope sc){
	return !!withTransformationScope(sc);
}
BlockScope withTransformationScope(Scope sc){ // (of the innermost `with` statement whose transformation `sc` is in)
	for(Scope s=sc;s&&!cast(FunctionScope)s;s=s.parentScope())
		if(auto bs=cast(BlockScope)s) if(cast(WithExp)bs.restrictionCause_.cause) return bs;
	return null;
}
VarDecl declareVariable(Identifier id,Scope sc,bool forceInsert,ref bool success){
	VarDecl vd=null;
	if(id.meaning){
		if(auto vd2=cast(VarDecl)id.meaning)
			vd=vd2;
	}
	if(!vd){
		auto nid=mk!Identifier(id.loc,id.name);
		vd=new VarDecl(nid);
		vd.loc=id.loc;
		vd.setTemporary(id.isTemporary);
	}
	if(!vd.scope_){
		if(forceInsert||sc.canInsert(vd.name.id))
			success&=sc.insert(vd);
		else if(auto prev=sc.peekSymtab(vd.name.id,false)){
			if(!inWithTransformation(sc)){
				if(sc.lastUses.canRedefine(prev)) success&=sc.insert(vd); // (error recovery: an erroneous definition replaces a version that a definition without errors would replace, e.g., `x` in `x:=tqx(x as 𝔹^3)`, which the later uses would otherwise refer to, with its type; not in a `with` transformation, whose inverse restores it)
			}else static if(language==silq) if(auto tsc=withTransformationScope(sc)) if(!sc.getWithTransTrial()){ // (a variable from outside: the rest of the statement treats it as erroneous, see `expressionSemanticImpl(Identifier)`; not in the trial analysis of the transformation, see `prepareWithTransReplacements`)
				auto origin=prev;
				while(origin.splitFrom) origin=origin.splitFrom;
				if(origin.scope_&&!origin.scope_.isNestedIn(tsc)) tsc.parentScope().withErroneousRedefinitions~=q(vd.name.id,prev);
			}
		}
		id.meaning=vd;
		id.id=vd.getId;
		id.scope_=sc;
	}
	return vd;
}

Expression makeDeclaration(Expression expr,ref bool success,Scope sc,bool ignoreInvalidLhs,bool isForwardDeclaration){
	if(auto imp=cast(ImportExp)expr){
		imp.scope_ = sc;
		auto ctsc=cast(TopScope)sc;
		if(!ctsc){
			sc.error("nested imports not supported",imp.loc);
			imp.setSemError();
			return imp;
		}
		foreach(p;imp.e){
			Expression[] exprs;
			TopScope tsc;
			if(importModule(ImportExp.getPath(p),sc.handler,exprs,tsc,imp.loc)){
				imp.setSemError();
			}
			if(tsc) ctsc.import_(tsc);
		}
		imp.setSemCompleted();
		return imp;
	}
	if(auto decl=cast(Declaration)expr){
		if(!decl.scope_) success&=sc.insert(decl);
		return decl;
	}
	if(auto ce=cast(CommaExp)expr){
		ce.e1=makeDeclaration(ce.e1,success,sc,ignoreInvalidLhs,isForwardDeclaration);
		propErr(ce.e1,ce);
		ce.e2=makeDeclaration(ce.e2,success,sc,ignoreInvalidLhs,isForwardDeclaration);
		propErr(ce.e2,ce);
		return ce;
	}
	if(auto be=cast(DefineExp)expr){
		VarDecl makeVar(Identifier id,bool insert=true){ // (`insert`: also if `declareVariable` does not insert it)
			auto vd=declareVariable(id,sc,!be.isSemError(),success);
			vd.dtype=id.type;
			if(!isForwardDeclaration){
				if(!vd.dtype||!insert&&!vd.scope_) vd.setSemForceError(); // (also a declaration that an earlier analysis completed, see `declareVariable`, e.g., of `z` in the `with` transformation of `(let { y := X(x); with z := y do z := X(z); } in z) := 1`)
				else vd=varDeclSemantic(vd,sc);
			}
			vd.definition=be;
			return vd;
		}
		bool checked(Identifier id){ // (in the inverse of a `with` transformation, a definition of a variable that is still defined checks its value)
			static if(language==silq) if(sc.getWithTransInverse()){
				auto decl=sc.lookupHere(id,false,Lookup.probing,null);
				if(decl&&!cast(DeadDecl)decl&&decl.scope_&&!sc.lastUses.canRedefine(decl)){
					id.implicitDup=true;
					return true;
				}
			}
			return false;
		}
		bool declareLhsPattern(Expression e){
			e=unwrap(e);
			if(auto id=cast(Identifier)e){
				if(!id.implicitDup&&!checked(id))
					propErr(makeVar(id),be);
				return true;
			}
			if(cast(WildcardExp)e) return true;
			if(auto tpl=cast(TupleExp)e){
				bool ok=true;
				foreach(exp;tpl.e) ok&=declareLhsPattern(exp);
				return ok;
			}
			if(auto vec=cast(VectorExp)e){
				bool ok=true;
				foreach(exp;vec.e) ok&=declareLhsPattern(exp);
				return ok;
			}
			if(auto ce=cast(CatExp)e){
				if(!knownLength(ce.e1,true)&&!knownLength(ce.e2,true))
					return false;
				bool ok=true;
				ok&=declareLhsPattern(ce.e1);
				ok&=declareLhsPattern(ce.e2);
				return ok;
			}
			if(cast(IndexExp)e||cast(SliceExp)e) return true;
			return false;
		}
		if(auto id=cast(Identifier)unwrap(be.e1)){
			if(id.implicitDup||checked(id)) return be;
			auto vd=makeVar(id);
			propErr(vd,be);
			return be;
		}else if(auto ce=cast(CallExp)unwrap(be.e1)){
			auto f=ce.e,ft=cast(ProductTy)f.type;
			if(!ft&&f.isSemError()){
				void declareUndefined(Expression e){
					e=unwrap(e);
					if(auto id=cast(Identifier)e){
						if(!sc.lookup(id,false,true,Lookup.probing,null))
							makeVar(id).setSemForceError();
					}else if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) declareUndefined(x);
					else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) declareUndefined(x); // (e.g., `s` and `t` in `f([s,t]):=e`)
					else if(auto cat=cast(CatExp)e){ declareUndefined(cat.e1); declareUndefined(cat.e2); }
					else if(auto ce2=cast(CallExp)e) declareUndefined(ce2.arg); // (a reversed call in the argument, e.g., `u` in `tqx(X(u)):=e`)
				}
				declareUndefined(ce.arg);
				return be;
			}
			if(!ft||ft.isSquare!=ce.isSquare)
				goto LbadDefLhs;
			bool defaultIsConst=ft.isSquare;
			bool allConst=ft.nargs==0?defaultIsConst:iota(ft.nargs).all!(i=>ft.isConstForReverse[i]);
			if(allConst) return be;
			bool allMoved=iota(ft.nargs).all!(i=>!ft.isConstForReverse[i]);
			if(auto tpl=cast(TupleExp)ce.arg){
				if(allMoved) goto LbadDefLhs;
				assert(!tpl.length||ft.isTuple&&ft);
				if(tpl.length!=ft.nargs){
					assert(ce.isSemError());
					success=false;
					return null;
				}
				auto movedIndices=iota(tpl.length).filter!(i=>!ft.isConstForReverse[i]);
				bool usedByConstArgument(Identifier id){ // (error recovery: without the lowering, e.g., for a function with an error, the argument of a `const` parameter is only read, while the lowering may consume the previous version of the variable before the definition, e.g., `measure(x)` in `f(x,measure(x)):=y`)
					return be.isSemError()&&iota(tpl.length).any!(i=>ft.isConstForReverse[i]&&tpl.e[i].freeIdentifiers.any!(fid=>fid.name==id.name));
				}
				VarDecl[] vds;
				foreach(exp;movedIndices.map!(i=>tpl.e[i])){
					if(auto id=cast(Identifier)exp){
						if(!id.implicitDup)
							vds~=makeVar(id,!usedByConstArgument(id));
					}else goto LbadDefLhs;
				}
				foreach(vd;vds) if(vd) propErr(vd,be);
				return be;
			}
			if(!allMoved) goto LbadDefLhs;
			if(auto id=cast(Identifier)ce.arg){
				if(id.implicitDup) return be;
				auto vd=makeVar(id);
				propErr(vd,be);
				return be;
			}else goto LbadDefLhs;
		}else if(cast(IndexExp)unwrap(be.e1)||cast(SliceExp)unwrap(be.e1)){
			return be;
		}else if(!ignoreInvalidLhs&&declareLhsPattern(be.e1)){
			return be;
		}else if(auto tpl=cast(TupleExp)unwrap(be.e1)){
			VarDecl[] vds;
			foreach(exp;tpl.e){
				if(auto id=cast(Identifier)exp){
					if(!id.implicitDup&&!checked(id))
						vds~=makeVar(id);
				}else goto LbadDefLhs;
			}
			foreach(vd;vds) if(vd) propErr(vd,be);
			return be;
		}else if(auto ce=cast(CatExp)unwrap(be.e1)){
			auto id1=cast(Identifier)unwrap(ce.e1),id2=cast(Identifier)unwrap(ce.e2);
			foreach(id;only(id1,id2)) if(id&&!id.implicitDup) checked(id); // (also before the lowering that determines the lengths, see `ast.reverse.lowerDefine`)
			static if(language==silq) if(id1&&id2&&id1.id==id2.id&&id1.implicitDup!=id2.implicitDup&&sc.getWithTransInverse()) id1.implicitDup=id2.implicitDup=true; // (an entry does not define the variable whose value the other one checks, e.g., `a` in the inverse of `w:=a~a;` after a body that defines `a` again, where the analysis of the left-hand side reads `a` for the check before the second entry is declared)
			if(!knownLength(ce.e1,true)&&!knownLength(ce.e2,true))
				goto LbadDefLhs;
			if(auto id=cast(Identifier)unwrap(ce.e1)){
				if(!id.implicitDup)
					propErr(makeVar(id),be);
			}else if(!cast(IndexExp)unwrap(ce.e1)) goto LbadDefLhs;
			if(auto id=cast(Identifier)unwrap(ce.e2)){
				if(!id.implicitDup) propErr(makeVar(id),be);
			}else if(!cast(IndexExp)unwrap(ce.e2)) goto LbadDefLhs;
			return be;
		}else LbadDefLhs:if(!ignoreInvalidLhs){
			if(!be.isSemError()){
				sc.error("invalid definition left-hand side",be.e1.loc);
				be.e1.setSemForceError();
				be.setSemError();
			}
			success=false;
		}else if(be.isSemError()){ // (error recovery: the variables of a pattern that the lowering would define, e.g., `[x,y]:=e` or `(x,)~ys:=e`, are erroneous, so that their uses are not reported)
			void declareErroneous(Expression e,bool argument=false){ // (`argument`: of a reversed call, whose arguments that are defined are not its results, e.g., `N` in `f(x,N):=e` for `f(y:𝔹,const N:!ℕ)`)
				e=unwrap(e);
				if(auto id=cast(Identifier)e){
					if(argument) if(auto d=sc.lookup(id,false,true,Lookup.probing,null)) if(!cast(DeadDecl)d) return;
					if(!id.implicitDup&&!checked(id)&&sc.canInsert(id.id)) makeVar(id).setSemForceError(); // (also with a type, e.g., `x` for `[x,y]:=[H(0:𝔹),H(2)]`)
				}else if(auto tpl=cast(TupleExp)e){
					foreach(x;tpl.e) declareErroneous(x,argument);
				}else if(auto vec=cast(VectorExp)e){
					foreach(x;vec.e) declareErroneous(x,argument);
				}else if(auto ce=cast(CatExp)e){
					declareErroneous(ce.e1,argument);
					declareErroneous(ce.e2,argument);
				}else if(auto ce=cast(CallExp)e) declareErroneous(ce.arg,true); // (a reversed call, e.g., `expand(x):=e` for `expand[n:!ℕ](x:uint[n])` and an erroneous `e`, from which `n` is not inferred)
				else if(auto le=cast(LetExp)e) foreach(id;le.freeIdentifiers) declareErroneous(id,true); // (the variables that its reversal defines, e.g., `b` for `let{ a:=X(b); c:=X(a); } in c`)
				else if(auto fe=cast(ForgetExp)e) declareErroneous(fe.var,argument); // (the variables that its reversal defines, e.g., `x` for `forget(x=2):=forget(x=1)` with an erroneous `x`)
				else if(auto vfe=cast(VectorForExp)e){ if(auto c=vfe.fe.aggr.isContainer()) declareErroneous(c.e,argument); } // (the vector that its reversal defines, e.g., `xs` for `[H(x) for x in xs]:=e`)
				else if(auto ite=cast(IteExp)e) foreach(b;only(ite.then,ite.othw)) if(b&&b.s.length==1) declareErroneous(b.s[0],argument); // (e.g., `(if c then (a,b) else (b,a)):=e` for an erroneous `c`)
			}
			declareErroneous(be.e1);
		}
		success&=!expr.isSemError();
		return expr;
	}
	if(auto tae=cast(TypeAnnotationExp)expr){
		if(auto id=cast(Identifier)tae.e){
			auto vd=mk!VarDecl(tae.loc,id);
			vd.dtype=expressionSemantic(tae.t, ExpSemContext.forType(sc));
			vd.vtype=typeSemantic(vd.dtype, sc);
			vd.loc=id.loc;
			success&=sc.insert(vd);
			id.meaning=vd;
			id.id=vd.getId;
			id.scope_=sc;
			return vd;
		}
	}
	if(!expr.isSemError()&&expr.loc.line!=0)
		sc.error("not a declaration: "~expr.toString()~" ",expr.loc);
	expr.setSemError();
	success=false;
	return expr;
}

void checkNotLinear(Expression e,Scope sc){
	if(sc.allowsLinear()) return;
	if(auto decl=cast(Declaration)e){
		if(decl.isLinear()){
			sc.error(format("cannot make linear declaration `%s` at this location",e),e.loc);
			e.setSemError();
		}
	}
}


static if(language==silq){
private Expression namedFunction(Expression expr){ // (a module-level variable whose value is a function is that function, which can call itself, e.g., `def f(x:!ℕ)⇒x+1;` for `f:=λ(x:!ℕ)⇒x+1;`)
	auto de=cast(DefineExp)expr;
	auto name=de?cast(Identifier)de.e1:null;
	auto le=de?cast(LambdaExp)de.e2:null;
	if(!name||!le||de.isSemError()||le.isSemFinal()) return expr;
	auto fd=le.orig.copy();
	fd.name=name;
	fd.loc=de.loc;
	return fd;
}
private bool isConstantInitializer(Expression e,Scope sc){ // (of a module-level variable: also an aggregate with functions that do not use the variable, e.g., `(λ(x:!ℕ)⇒x+1,λ(x:!ℕ)⇒x·2)`)
	static VarDecl variable(Expression e){ // (another module-level variable)
		auto id=cast(Identifier)e;
		auto vd=id&&id.meaning?cast(VarDecl)id.meaning.canonicalSource:null;
		return vd&&vd.isToplevelDeclaration()?vd:null;
	}
	VarDecl[] visited; // (variables can depend on themselves, which is an error, see `completeToplevel`)
	bool hasFunctions(Expression e){
		if(auto vd=variable(e)){
			if(!vd.initializer||visited.canFind(vd)) return false;
			visited~=vd;
			return hasFunctions(vd.initializer);
		}
		return cast(LambdaExp)e||(cast(TupleExp)e||cast(VectorExp)e)&&e.components.any!hasFunctions;
	}
	if(!hasFunctions(e)) return e.isConstant();
	if(cast(TupleExp)e||cast(VectorExp)e) return e.components.all!(c=>isConstantInitializer(c,sc));
	auto defined=(Identifier id){ auto vd=variable(id); return !vd||!sc.getTopScope().analyzingDefinitions.any!(td=>td.vars.canFind(vd)); };
	return cast(Identifier)e?defined(cast(Identifier)e):(cast(LambdaExp)e).fd.freeIdentifiers.all!defined;
}
}
Expression[] semantic(Expression[] exprs,Scope sc){
	// (the analysis of a module can start within another analysis, e.g., of the declarations of a library that it asks for, see `ast.modules.LibraryScope`, but does not depend on its state, e.g., its errors are reported)
	auto handler=sc.handler,suppress=handler.suppress,prevDiscardedCall=discardedCall;
	handler.suppress=0;
	discardedCall=null;
	scope(exit){
		handler.suppress=suppress;
		discardedCall=prevDiscardedCall;
	}
	static if(language==silq) auto versionsStart=orderedFunctions.length; // (see `orderedVersion`)
	static if(language==silq) auto erpStart=erpStage1Functions.length; // (the functions that entered stage 1 of early-return elimination before belong to the analysis in progress, which completes them)
	bool success=true;
	static if(language==silq) if(cast(TopScope)sc) foreach(ref expr;exprs) expr=namedFunction(expr);
	foreach(ref expr;exprs) expr=makeDeclaration(expr,success,sc,false,true);
	auto declared=exprs.dup;
	foreach(ref expr;exprs){
		if(auto decl=cast(Declaration)expr) expr=presemantic(decl,sc);
		expr=toplevelSemantic(expr,sc);
		success&=expr.isSemCompleted();
	}
	ToplevelDefinition[] tds; // (the remaining declarations only wait for each other, so all of them are final before any of them is analyzed again)
	foreach(decl;declared) if(auto de=cast(DefineExp)decl) if(auto td=cast(ToplevelDefinition)de.toplevel) if(!td.typeFinal){
		td.typeFinal=true;
		tds~=td;
	}
	foreach(expr;exprs) if(expr.sstate==SemState.passive) if(auto fd=cast(FunctionDef)expr){
		fd.tainted=false;
		fd.ftypeFinal=true;
	}
	foreach(td;tds) completeToplevel(td);
	auto waiting=exprs;
	for(size_t i=0;;i++){ // TODO: ok?
		static if(language==silq) if(i==waiting.length){
			foreach(fd;orderedFunctions[versionsStart..$]) if(fd.sstate==SemState.passive){
				fd.tainted=false;
				fd.ftypeFinal=true;
				waiting~=fd;
			}
			versionsStart=orderedFunctions.length;
		}
		if(i==waiting.length) break;
		auto expr=waiting[i];
		if(expr.sstate==SemState.passive){
			if(auto fd=cast(FunctionDef)expr){
				if(annotationMismatch(fd)) continue;
				bool reanalyze=false;
				if(fd.nestedAnnotations&&!fd.isSemError()&&fd.scope_){ // (the annotations of the nested functions, evaluated again with the final types, see `annotationSource`)
					fd.nestedAnnotations=false;
					reanalyze=true;
				}
				if(fd.deferredSpecificityCheck && !fd.finalPassDone && !fd.isSemError() && fd.scope_){
					fd.finalPassDone=true;
					fd.deferredSpecificityCheck=false;
					reanalyze=true;
				}
				// early-return elimination, stage 2 (for functions that were still being inferred at the end of stage 1)
				static if(language==silq) if(fd.erpStage==1&&fd.scope_&&erpRewrite(fd)) reanalyze=true;
				if(reanalyze){
					expr=reanalyzePassiveFunction(fd);
					continue;
				}
				static if(language==psi) finalizeRetNames(fd);
			}
			expr.setSemCompleted();
		}
	}
	static if(language==silq){
		// early-return elimination, stage 2 for functions that remained in stage 1 (e.g., generic instances)
		for(;;){
			auto pending=erpStage1Functions[erpStart..$];
			erpStage1Functions=erpStage1Functions[0..erpStart];
			bool any=false;
			foreach(fd;pending){
				if(fd.erpStage!=1||fd.isSemError()||!fd.scope_) continue;
				if(!erpRewrite(fd)) continue;
				any=true;
				auto nfd=reanalyzePassiveFunction(fd);
				if(nfd.sstate==SemState.passive) nfd.setSemCompleted();
			}
			if(!any) break;
		}
	}
	foreach(i,decl;declared){
		if(auto de=cast(DefineExp)decl) if(auto td=cast(ToplevelDefinition)de.toplevel){
			if(td.result) exprs[i]=td.result;
		}
	}
	if(!sc.allowsLinear()){
		foreach(ref expr;exprs){
			checkNotLinear(expr,sc);
		}
	}
	return exprs;
}
FunctionDef reanalyzePassiveFunction(FunctionDef fd){
	fd.inferringReturnType=true;
	fd.ftypeFinal=true;
	fd.tainted=false;
	fd.sstate=SemState.initial;
	if(fd.origBody_) fd.body_=fd.origBody_.copy();
	auto newfscope_=new FunctionScope(fd.scope_,fd);
	fd.fscope_=newfscope_;
	foreach(p;fd.params){
		p.splitInto=[];
		p.scope_=null;
		newfscope_.insert(p);
	}
	evaluateAnnotationAgain(fd);
	if(fd.body_&&!fd.body_.blscope_) fd.body_.blscope_=new BlockScope(newfscope_);
	return functionDefSemantic(fd,fd.scope_);
}

Expression toplevelSemanticImpl(FunctionDef fd,Scope sc){
	return functionDefSemantic(fd,sc);
}
Expression toplevelSemanticImpl(DatDecl dd,Scope sc){
	return datDeclSemantic(dd,sc);
}
Expression analyzeToplevel(ToplevelDefinition td,DefineExp expr,Scope sc){
	StmFlags flags; // TODO: check?
	auto top=sc.getTopScope();
	assert(!!top);
	top.analyzingDefinitions~=td;
	td.sstate=SemState.started;
	td.projections.clear(); // (of an earlier analysis)
	scope(exit){
		assert(top.analyzingDefinition is td);
		top.analyzingDefinitions=top.analyzingDefinitions[0..$-1];
		if(td.sstate==SemState.started) td.sstate=SemState.passive;
	}
	td.result=defineOrAssignSemantic(expr,sc,flags);
	foreach(vd;td.vars) propErr(td.result,vd); // (also for variables nested in patterns)
	return td.result;
}
void finalizeToplevel(ToplevelDefinition td){
	if(td.typeFinal) return;
	td.typeFinal=true;
	completeToplevel(td);
}
Expression toplevelBottomPart(Expression e){ // (a part of the initializer of a top-level definition that depends on itself, see `completeToplevel`; not an aggregate whose index has an error, which keeps its part from being known, e.g., `us` in `us[tqx(0)]`, see `toplevelProjection`)
	if(auto idx=cast(IndexExp)e) if(idx.a.isSemError()) return null;
	if(e.type==bottom&&!e.isSemError()) return e;
	foreach(c;e.components) if(auto r=toplevelBottomPart(c)) return r;
	return null;
}
Expression innermostBottomPart(Expression e){ // (the innermost part of type `⊥`, see `toplevelBottomPart`)
	if(auto idx=cast(IndexExp)e) if(idx.a.isSemError()) return null;
	foreach(c;e.components) if(auto r=innermostBottomPart(c)) return r;
	return e.type==bottom&&!e.isSemError()?e:null;
}
void completeToplevel(ToplevelDefinition td){
	auto rhs=td.result;
	Expression lhs=null;
	if(auto de=cast(DefineExp)rhs){
		rhs=de.e2;
		lhs=de.e1;
	}
	if(rhs&&!td.isSemError()&&td.vars.length){
		auto e=toplevelBottomPart(rhs);
		if(!e&&lhs) e=innermostBottomPart(lhs); // (also a part of the pattern, the innermost one, e.g., `b coerce ⊥` in `(a:𝔹,)~(b coerce ⊥):=[1,2,3]`, which no value fits, as for `b:=(… coerce ⊥)`)
		if(e){
			auto sc=td.vars[0].scope_;
			sc.error("value of top-level definition depends on itself",e.loc);
			sc.note("top-level definition is here",td.definition.loc);
			td.setSemError();
			foreach(vd;td.vars) vd.setSemForceError();
		}
	}
	notifyDependents(td);
}
void notifyDependents(FixedPointDeclaration d){
	auto dependents=d.dependents;
	d.dependents=[];
	foreach(dep;dependents){
		if(auto ofd=cast(FunctionDef)dep){
			if(auto fd=cast(FunctionDef)d) notify(ofd,fd);
			else notify(ofd,null);
		}else if(auto td=cast(ToplevelDefinition)dep) notifyToplevel(td);
	}
}
FixedPointDeclaration[] holdDependents(FixedPointDeclaration d,FixedPointDeclaration[] dependents){ // (a dependent is not finalized before it is analyzed with the new type of `d`)
	FixedPointDeclaration[] held;
	foreach(dep;dependents){
		if(dep is d||dep.typeFinal||dep.isSemError()||held.canFind(dep)) continue;
		dep.numUpdatesPending+=1;
		held~=dep;
	}
	return held;
}
void releaseDependents(FixedPointDeclaration[] held,FixedPointDeclaration d){
	foreach(dep;held){
		if(auto ofd=cast(FunctionDef)dep){
			if(ofd.sstate==SemState.initial){ // (analyzed again afterwards)
				ofd.numUpdatesPending-=1;
				continue;
			}
			notify(ofd,cast(FunctionDef)d);
		}else if(auto td=cast(ToplevelDefinition)dep) notifyToplevel(td);
	}
}
FunctionDef enclosingFunction(FunctionDef fd){ // (whose analysis analyzed `fd`, also for a lambda in a type, which has no scope after its analysis, see `FunctionDef.typeOwner`)
	return fd.scope_?fd.scope_.getFunction():fd.typeOwner;
}
void reanalyzeDependents(FixedPointDeclaration d,FixedPointDeclaration cause){
	bool skip(FixedPointDeclaration dep){ // (the cause is analyzed again afterwards, unless that already happened within the analysis of `d`)
		return dep is cause&&dep.sstate!=SemState.passive;
	}
	auto dependents=d.dependents;
	auto held=holdDependents(d,dependents);
	scope(exit) releaseDependents(held,d);
	FunctionDef[] reanalyzed; // (e.g., the enclosing function of several local functions, also from its earlier analyses)
	foreach(dep;dependents){
		if(skip(dep)||dep.isSemError()) continue;
		if(auto td=cast(ToplevelDefinition)dep){
			reanalyzeToplevel(td,cause);
			continue;
		}
		auto ufd=cast(FunctionDef)dep;
		while(ufd&&ufd.isSemCompleted())
			ufd=enclosingFunction(ufd);
		if(ufd&&ufd.evaluatingAnnotation){ // (it is evaluated again, see `evaluateAnnotationAgain`)
			ufd.annotationScope=null;
			continue;
		}
		if(!ufd||skip(ufd)||ufd.sstate==SemState.started||ufd.isSemError()) continue; // (e.g., the enclosing function of a local function has an error)
		if(!ufd.inferringReturnType&&!ufd.inferAnnotation&&!ufd.tainted) continue;
		if(reanalyzed.canFind(ufd)) continue;
		reanalyzed~=ufd;
		assert(!ufd.ftypeFinal);
		assert(!!ufd.scope_);
		resetFunction(ufd,null);
		auto nufd=functionDefSemantic(ufd,ufd.scope_);
		assert(nufd is ufd);
	}
}
void reanalyzeToplevel(ToplevelDefinition td,FixedPointDeclaration cause=null){
	if(!td.original||!td.vars.length||td.isSemError()||td.sstate==SemState.started) return;
	auto sc=td.vars[0].scope_;
	if(++td.numInferenceRepetitions>astopt.inferenceLimit){
		sc.error("unable to determine type of top-level definition",td.definition.loc);
		sc.note("you may need to annotate return types of functions it depends on, or increase the `--inference-limit=...`",td.definition.loc);
		td.setSemError();
		return;
	}
	auto typesBefore=td.vars.map!(vd=>vd.vtype).array;
	foreach(vd;td.vars){
		vd.replaceType=true;
		vd.initializer=null;
		vd.sstate=SemState.initial; // (e.g., the new analysis can fail)
	}
	Expression.CopyArgs args;
	args.preserveMeanings=true;
	auto e=td.original.copy(args);
	e.toplevel=td;
	td.numActiveUpdates++;
	analyzeToplevel(td,e,sc);
	if(!td.isSemError()&&!equal!((a,b)=>a is b||a&&b&&a==b)(typesBefore,td.vars.map!(vd=>vd.vtype)))
		reanalyzeDependents(td,cause);
	if(--td.numActiveUpdates==0&&td.numUpdatesPending==0) finalizeToplevel(td); // (only after the dependents are analyzed with the new types)
	else if(!td.numActiveUpdates) finalizeClosure(td);
}
void notifyToplevel(ToplevelDefinition td){
	if(td.numUpdatesPending==0) return;
	if(--td.numUpdatesPending==0&&!td.numActiveUpdates) finalizeToplevel(td); // (otherwise, at the end of the update)
	else if(!td.numActiveUpdates) finalizeClosure(td);
}
ToplevelDefinition toplevelDefinition(DefineExp expr){ // (also before its analysis, see `toplevelProjection`)
	auto td=cast(ToplevelDefinition)expr.toplevel;
	if(!td&&!expr.isSemCompleted()&&!expr.isSemError()){
		td=new ToplevelDefinition(expr);
		expr.toplevel=td;
		import ast.type:freeIdentifiers;
		foreach(id;expr.e1.freeIdentifiers)
			if(auto vd=cast(VarDecl)id.meaning)
				if(vd.definition is expr&&!td.vars.canFind(vd))
					td.vars~=vd;
		Expression.CopyArgs args;
		args.preserveMeanings=true;
		td.original=expr.copy(args);
	}
	return td;
}
Expression toplevelSemanticImpl(DefineExp expr,Scope sc){
	auto td=toplevelDefinition(expr);
	if(!td){
		StmFlags flags; // TODO: check?
		return defineOrAssignSemantic(expr,sc,flags);
	}
	if(td.result) return td.result;
	if(td.sstate==SemState.started) return expr;
	td.numActiveUpdates++;
	auto r=analyzeToplevel(td,expr,sc);
	if(td.dependents.length&&!td.isSemError())
		reanalyzeDependents(td,null);
	if(--td.numActiveUpdates==0&&td.numUpdatesPending==0) finalizeToplevel(td);
	else if(!td.numActiveUpdates) finalizeClosure(td);
	return r;
}
Expression toplevelSemanticImpl(CommaExp ce,Scope sc){
	StmFlags flags; // TODO: check?
	return expectDefineOrAssignSemantic(ce,sc,flags);
}
Expression toplevelSemanticImpl(ImportExp imp,Scope sc){
	assert(imp.isSemFinal());
	return imp;
}
Expression toplevelSemanticImplDefault(Expression expr,Scope sc){
	sc.error("not supported at toplevel",expr.loc);
	expr.setSemError();
	return expr;
}

Expression toplevelSemantic(Expression expr,Scope sc){
	if(expr.isSemError()) return expr;
	return expr.dispatchDecl!(toplevelSemanticImpl,toplevelSemanticImplDefault)(sc);
}

static if(language==silq)
enum BuiltIn{
	none,
	π,pi=π,
	show,
	query,
	qabort,
	dummy,
	move,
}

static if(language==psi)
enum BuiltIn{
	none,
	π,pi=π,
	readCSV,
	Marginal,
	sampleFrom,
	Expectation,
}

BuiltIn isBuiltIn(Identifier id){
	if(!id||id.meaning) return BuiltIn.none;
	switch(id.name){
		default: return BuiltIn.none;
		case "π","pi": return BuiltIn.π;
		static if(language==psi){
			case "readCSV":
				return BuiltIn.readCSV;
		}
		static if(language==silq){
			case "__show":
				return BuiltIn.show;
			case "__query":
				return BuiltIn.query;
			case "__qabort":
				return BuiltIn.qabort;
			case "__dummy":
				return BuiltIn.dummy;
			case "move":
				return BuiltIn.move;
		}else static if(language==psi){
			case "Marginal":
				return BuiltIn.Marginal;
			case "sampleFrom":
				return BuiltIn.sampleFrom;
			case "Expectation":
				return BuiltIn.Expectation;
		}else static assert(0);
	}
}

string isPreludeSymbol(Identifier id){
	if(!id||!id.meaning) return null;
	return isPreludeSymbol(id.meaning);
}
string isPreludeSymbol(Declaration decl){
	if(!isInPrelude(decl)) return null;
	if(!decl.name) return null;
	return decl.name.id.str;
}

string isPreludeCall(CallExp ce){
	if(!ce) return null;
	return isPreludeSymbol(cast(Identifier)ce.e);
}
BuiltIn isBuiltInCall(CallExp ce){
	if(!ce) return BuiltIn.none;
	return isBuiltIn(cast(Identifier)ce.e);
}
static if(language==silq)
bool isLhsMove(CallExp ce,Scope sc){ // (`move` on the left-hand side of a definition or an update: its adjoint, `move` itself, defines what it would move, e.g., `x[0]` for `move(x[0]):=1`; not a reversed call of a declaration named `move`)
	if(isBuiltInCall(ce)!=BuiltIn.move||ce.isSquare) return false;
	return !sc.lookup(cast(Identifier)ce.e,false,true,Lookup.probing,null);
}
static if(language==silq)
Expression unwrapLhsMoves(Expression lhs,Scope sc){ // (see `isLhsMove`; in the arguments of reversed calls, see `defineLhsSemanticImpl(CallExp)`)
	if(auto ce=cast(CallExp)lhs) return isLhsMove(ce,sc)?unwrapLhsMoves(ce.arg,sc):lhs;
	if(auto tpl=cast(TupleExp)lhs) foreach(ref e;tpl.e) e=unwrapLhsMoves(e,sc);
	else if(auto vec=cast(VectorExp)lhs) foreach(ref e;vec.e) e=unwrapLhsMoves(e,sc);
	else if(auto tae=cast(TypeAnnotationExp)lhs) tae.e=unwrapLhsMoves(tae.e,sc);
	return lhs;
}
bool isLhsBuiltInCall(CallExp ce){ // built-ins that can be called on the left-hand side of a definition
	static if(language==silq) return !!util.among(isBuiltInCall(ce),BuiltIn.qabort,BuiltIn.dummy);
	else return false;
}

string isPrimitive(Expression e){
	auto id = cast(Identifier)e;
	if(!id) return null;
	auto fd = cast(FunctionDef)id.meaning;
	if(!fd) return null;
	return isPrimitive(fd);
}

string isPrimitive(FunctionDef fd){
	string name = fd.stringAttribute(Id.s!"extern");
	if(!name.startsWith("primitive.")) return null;
	return name["primitive.".length..$];
}

string isPrimitiveCall(Expression e){
	auto ce=cast(CallExp)e;
	if(!ce) return null;
	if(ce.isSquare || ce.isClassical_) return null;
	return isPrimitive(ce.e);
}

Identifier getPreludeSymbol(string name,Location loc,Scope isc){
	auto res=mk!Identifier(loc,name);
	res.scope_=isc;
	res.meaning=getPreludeScope(isc.handler, loc).lookup(res,false,false,Lookup.constant,null);
	if(cast(DeadDecl)res.meaning) res.meaning=null;
	if(!res.meaning){
		isc.error(format("symbol `%s` not defined in prelude",name),loc);
		res.setSemError();
	}else{
		res.type=res.typeFromMeaning;
		res.constLookup=false;
		res.setSemCompleted();
	}
	return res;
}

static if(language==psi)
Expression getDistribution(Location loc,Scope sc){
	return getPreludeSymbol("Distribution",loc,sc);
}

static if(language==psi)
Expression distributionTy(Expression base,Scope sc){
	auto ce=mk!CallExp(base.loc,getDistribution(base.loc,sc),base,true,true);
	return typeSemantic(expressionSemantic(ce,ExpSemContext.forType(sc)),sc);
}

Expression builtIn(Identifier id,Scope sc){
	static if(language==silq) if(id.name==imported!"ast.parser".arithmeticName){ // (the arithmetic that was selected on the command line, see `astopt.arithmetic`: its value replaces the constant, so that later stages do not see it, e.g., the code generator; a conditional on it is decided by the parser, see `ast.parser.evalArithmeticCondition`)
		auto r=LiteralExp.makeInteger(cast(int)astopt.arithmetic);
		r.type=ℕt(true);
		r.loc=id.loc;
		return r;
	}
	Expression t=null;
	switch(id.name){
		static if(language==psi){
			case "readCSV": t=funTy(stringTy(true),arrayTy(ℝ(true)),false,false,true); break;
		}
		case "π","pi": t=ℝ(true); break;
		static if(language==psi){
			case "Marginal","sampleFrom":
				t=unit;
				break;
		}
		static if(language==silq){
			case "__query","__show":
				t=unit;
				break; // those are actually magic polymorphic functions
			case "__qabort": // __qabort(a:qtype): a
				t=unit;
				break;
			case "__dummy": // __dummy(a:qtype): a
				t=unit;
				break;
			case "move": // move(x:a): a, consuming `x` (it is never implicitly `dup`ed)
				t=unit;
				break;
		}
		static if(language==psi){
			case "Expectation": t=funTy(ℝ(false),ℝ(false),false,false,true); break; // TODO: should be lifted
		}
		default: return null;
	}
	id.type=t;
	id.setSemCompleted();
	return id;
}

private bool hasLength(Expression type){ // (of a value: also of a union, which a type does not open, see `openOperand`, e.g., `f(2).length` for `f(k:!ℕ):⋃[m:!ℕ]. !ℕ^(m+1)`)
	type=unfoldTypeVariable(type); // (the structure of the value of a type variable)
	while(auto ut=cast(UnionTy)type) type=unfoldTypeVariable(ut.cod);
	return cast(ArrayTy)type||cast(VectorTy)type||cast(TupleTy)type||cast(VariadicTy)type;
}
bool isBuiltIn(FieldExp fe)in{
	assert(fe.e.isSemCompleted());
}do{
	return !fe.f.meaning&&fe.f.name=="length"&&hasLength(fe.e.type);
}

Expression builtIn(FieldExp fe,Scope sc)in{
	assert(fe.e.isSemCompleted());
}do{
	if(!isBuiltIn(fe)) return null;
	fe.type=ℕt(true); // no superpositions over arrays with different lengths
	return fe;
}

bool isFieldDecl(Expression e){
	if(cast(VarDecl)e) return true;
	if(auto tae=cast(TypeAnnotationExp)e)
		if(auto id=cast(Identifier)tae.e)
			return true;
	return false;
}

Expression fieldDeclSemantic(Expression e,Scope sc)in{
	assert(isFieldDecl(e));
}do{
	e.setSemCompleted();
	return e;
}

Expression expectFieldDeclSemantic(Expression e,Scope sc){
	if(auto ce=cast(CommaExp)e){
		ce.e1=expectFieldDeclSemantic(ce.e1,sc);
		ce.e2=expectFieldDeclSemantic(ce.e2,sc);
		propErr(ce.e1,ce);
		propErr(ce.e2,ce);
		return ce;
	}
	if(isFieldDecl(e)) return fieldDeclSemantic(e,sc);
	sc.error("expected field declaration",e.loc);
	e.setSemError();
	return e;
}

Expression nestedDeclSemantic(Expression e,Scope sc){
	if(auto fd=cast(FunctionDef)e)
		return functionDefSemantic(fd,sc);
	if(auto dd=cast(DatDecl)e)
		return datDeclSemantic(dd,sc);
	if(isFieldDecl(e)) return fieldDeclSemantic(e,sc);
	if(auto ce=cast(CommaExp)e) return expectFieldDeclSemantic(ce,sc);
	sc.error("not a declaration",e.loc);
	e.setSemError();
	return e;
}

CompoundDecl compoundDeclSemantic(CompoundDecl cd,Scope sc){
	auto asc=cd.ascope_;
	if(!asc) asc=new AggregateScope(sc);
	++asc.getDatDecl().semanticDepth;
	scope(exit) if(--asc.getDatDecl().semanticDepth==0){
		static if(language==silq) if(asc.close()) cd.setSemError(); // TODO: fix
		// (in PSI, fields and methods remain accessible through the aggregate scope)
	}
	cd.ascope_=asc;
	bool success=true; // dummy
	foreach(ref e;cd.s) e=makeDeclaration(e,success,asc,false,false);
	foreach(ref e;cd.s) if(auto decl=cast(Declaration)e) e=presemantic(decl,asc);
	foreach(ref e;cd.s){
		e=nestedDeclSemantic(e,asc);
		propErr(e,cd);
	}
	if(!sc.allowsLinear()){
		foreach(ref e;cd.s){
			checkNotLinear(e,sc);
			propErr(e,cd);
		}
	}
	cd.type=unit;
	return cd;
}

enum StmFlags{
	none,
	classicalReturn=1,
	quantumReturn=2,
}

private CallExp discardedCall; // (for diagnostics) call statement that is being analyzed, its result is discarded
Expression statementSemanticImpl(CallExp ce,Scope sc,ref StmFlags flags,bool resetConst=true){
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	auto prevDiscardedCall=discardedCall;
	discardedCall=ce;
	scope(exit) discardedCall=prevDiscardedCall;
	auto r=callSemantic(ce,context.nestConst);
	static if(language==silq){ // TODO: get rid of this
		if(r !is ce&&r.isSemCompleted()&&isBuiltInCall(ce)==BuiltIn.query){
			ce.type=r.type;
			ce.setSemCompleted();
			return ce;
		}
		if(r !is ce&&!r.isSemError()&&isBuiltInCall(ce)==BuiltIn.move){ // (`move(x);` is like `x;`)
			sc.error("not supported at this location",ce.loc);
			ce.setSemForceError();
			return ce;
		}
	}
	if(r is ce.arg&&r.isSemCompleted()&&isEmpty(r.type)){ // (the argument diverges, so the function is not called)
		ce.type=r.type;
		ce.setSemCompleted();
		return ce;
	}
	return r;
}

Expression statementSemanticImpl(IndexExp idx,Scope sc,ref StmFlags flags,bool resetConst=true){
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	idx.e=expressionSemantic(idx.e,context.nestIndexed);
	if(auto ft=cast(FunTy)idx.e.type){
		auto ce=mk!CallExp(idx.loc,idx.e,idx.a,true,false);
		return callSemantic(ce,context.nestConst);
	}else return statementSemanticImplDefault(idx,sc,flags,resetConst);
}

Expression statementSemanticImpl(TypeAnnotationExp tae,Scope sc,ref StmFlags flags,bool resetConst=true){
	tae.e=statementSemantic(tae.e,sc,flags);
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	return expressionSemantic(tae,context.nestConst);
}

CompoundExp statementSemanticImpl(CompoundExp ce,Scope sc,ref StmFlags flags,bool resetConst=true){
	return compoundExpSemantic(ce, sc, flags, blscope: false, resetConst: resetConst);
}

static if(language==silq)
void collectNondeterministicSubexpressions(Expression e,ref Expression[] result){
	if(e.type&&e.type.isClassical()&&e.type!=unit&&!e.isDeterministic()){ // (statements are evaluated for their effects)
		result~=e; // non-determinism is upward-closed, so there is no need to descend further
		return;
	}
	if(cast(FunctionDef)e||cast(LambdaExp)e) return; // body is not evaluated here
	foreach(c;e.components) collectNondeterministicSubexpressions(c,result);
}
static if(language==silq)
bool hasLocalScope(Expression e){
	if(auto le=cast(LetExp)e) if(le.s.blscope_) return true;
	if(cast(LambdaExp)e||cast(VectorForExp)e) return true;
	if(cast(FunctionDef)e) return false;
	foreach(c;e.components) if(hasLocalScope(c)) return true;
	return false;
}
bool isTypeConstruction(Expression e){ // (a type that its components determine, e.g., `uint[n]` or `𝔹^n`, see `typeWitnesses`)
	if(!e.type||!isTypeTy(e.type)) return false;
	if(cast(VectorTy)e||cast(TupleTy)e||cast(ArrayTy)e||cast(ClassicalTy)e) return true;
	if(auto tae=cast(TypeAnnotationExp)e) return tae.annotationType==TypeAnnotationType.annotation; // (e.g., `uint[n]:qtype`)
	if(auto ce=cast(CallExp)e){
		auto ft=cast(FunTy)ce.e.type;
		return ft&&ft.annotation>=deterministic&&ce.e.isDeterministic();
	}
	return false;
}
Expression[] typeWitnesses(Expression e,ref Expression[] rest,ref Location[] locs){ // (the maximal parts of the type `e` that are not deterministic, whose values determine it, e.g., `measure(x) as !ℕ` for `uint[measure(x) as !ℕ]`; `rest`: the deterministic parts; `locs`: of the parts, without the brackets of arguments, e.g., of `n` in `uint[n]`)
	import std.string:strip;
	bool enclosed(string rep){ // (by the brackets at its ends, e.g., `[n]`, but not `(a)+(b)`)
		if(rep.length<2||rep.canFind('\n')) return false;
		auto open=rep[0],close=open=='['?']':open=='('?')':0;
		if(!close||rep[$-1]!=close) return false;
		int depth=0;
		foreach(i,c;rep){
			if(c==open) depth++;
			else if(c==close&&--depth==0) return i+1==rep.length;
		}
		return false;
	}
	Expression[] r;
	void rec(Expression e,bool bracketed){
		if(e.isDeterministic()){ rest~=e; return; }
		if(!isTypeConstruction(e)){
			r~=e;
			auto loc=e.loc;
			if(bracketed&&!cast(TupleExp)e&&enclosed(loc.rep)) loc.rep=loc.rep[1..$-1].strip;
			locs~=loc;
			return;
		}
		auto ce=cast(CallExp)e;
		foreach(c;e.components) rec(c,ce&&c is ce.arg);
	}
	rec(e,false);
	return r;
}
Expression openUnions(Expression lhs,Expression rhs,ref VarDecl[] witnesses,ref Expression[] opened,Id[] names,Expression type,Scope sc,bool[] carried=null){ // (a value of a union type defines the witnesses of its bound variables as `const` locals, and the left-hand side gets the type of the member, e.g., `x:𝔹^n₍₁₎` for `x:=e` with `e:⋃[n:!ℕ]. 𝔹^n`, also for `e:𝔹[]` (see `opensArray`); not for left-hand sides with a type annotation, which converts the value, components and reversed calls)
	static bool pattern(Expression e){
		if(auto id=cast(Identifier)e) return !id.implicitDup;
		if(cast(WildcardExp)e) return true;
		if(auto tpl=cast(TupleExp)e) return tpl.e.all!pattern;
		if(auto vec=cast(VectorExp)e) return vec.e.all!pattern;
		if(auto tae=cast(TypeAnnotationExp)e) return pattern(tae.e);
		if(auto cat=cast(CatExp)e) return pattern(cat.e1)&&pattern(cat.e2);
		return false;
	}
	if(!pattern(lhs)) return type;
	return declareWitnesses(type,rhs.loc,witnesses,opened,names,sc,opensArray(lhs,sc),carried);
}
Expression openPatternComponents(Expression lhs,Expression rhs,ExpSemContext context){ // (the components of a tuple of unions that the left-hand side destructures are opened, as a definition opens a value of a union type, see `openUnions`, e.g., `merge(…)` in `((s,c),(r,rc)):=((u,v),merge(…))` with `merge(…):⋃[n:!ℕ][n':!ℕ]. (!ℕ^2)^n × !ℂ^n'`)
	auto ltpl=cast(TupleExp)lhs,rtpl=cast(TupleExp)rhs;
	if(!ltpl||!rtpl||ltpl.e.length!=rtpl.e.length||!rtpl.isSemCompleted()) return rhs;
	bool changed=false;
	foreach(i,ref e;rtpl.e){
		auto l=ltpl.e[i];
		if(!cast(TupleExp)l&&!cast(VectorExp)l) continue;
		auto type=e.type;
		auto n=openPatternComponents(l,e,context);
		if(cast(UnionTy)n.type) n=openOperand(n,context);
		if(n is e&&n.type is type) continue;
		e=n;
		changed=true;
	}
	if(changed&&rtpl.e.all!(e=>!!e.type)) rtpl.type=tupleTy(rtpl.e.map!(e=>e.type).array);
	return rhs;
}
bool mayOverlap(Expression t1,Expression t2){ // (the types have common values, where vectors whose lengths mention witnesses or the lengths of arrays may have any length, as arrays, e.g., `𝔹^n₍₁₎` for `x:=e` with `e:𝔹[]` and `𝔹^3`, see `openUnions`, or `!𝔹^x.length` for `x:!𝔹[]`, see `viewsArrayLength`)
	static Expression unknownLengths(Expression t){
		if(auto vt=cast(VectorTy)t){
			auto next=unknownLengths(vt.next);
			if(vt.num.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))) return arrayTy(next);
			if(vt.num.subexpressions.any!((x){ auto fe=cast(FieldExp)x; return fe&&!fe.f.meaning&&fe.f.name=="length"&&fe.e.type&&(cast(ArrayTy)fe.e.type||cast(UnionTy)fe.e.type); })) return arrayTy(next);
			return next is vt.next?t:vectorTy(next,vt.num);
		}
		if(auto at=cast(ArrayTy)t){
			auto next=unknownLengths(at.next);
			return next is at.next?t:arrayTy(next);
		}
		if(auto it=isFixedIntTy(t)) if(it.bits.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))){ // (as well as registers)
			return unionOf(Id.s!"n",ℕt(true),getFixedIntTy(varTy(Id.s!"n",ℕt(true)),it.isSigned,it.isClassical,t.loc,preludeTyScope(t)));
		}
		if(auto tt=cast(TupleTy)t) return mapChanged!unknownLengths(tt);
		return t;
	}
	auto u1=unknownLengths(t1),u2=unknownLengths(t2);
	return joinTypes(u1,u2)&&meetTypes(u1,u2);
}
Expression openedAsArray(Expression rhs,bool openedArray,ExpSemContext context,bool unions=false){ // (`unions`: also where it has the type of a union of vectors, e.g., `⋃[n:!ℕ]. 𝔹^(n+1)`, whose witness would not be the length; the value of a copy of a definition or an assignment that opened an array, where it has the type of a vector, e.g., in the copies of the body of a loop that start from the types before the loop, see `ast.looplowering.sliceLoop`: it is opened as the array, with the witness that the copied code mentions, e.g., `n₍₂₅₎` in `y:=y~vector(1,0:𝔹); z:=measure[𝔹^n₍₂₅₎](dup(y));`)
	if(!openedArray||rhs.isSemError()) return rhs;
	auto type=rhs.type;
	UnionTy[] layers;
	if(unions) for(auto ut=cast(UnionTy)type;ut;ut=cast(UnionTy)type){
		layers~=ut;
		type=ut.cod;
	}
	auto vt=cast(VectorTy)type,at=cast(ArrayTy)type;
	if(!vt&&!(at&&layers.length)) return rhs;
	auto next=vt?vt.next:at.next;
	foreach_reverse(ut;layers) next=unionOf(ut.name,ut.dom,next);
	auto tae=mk!TypeAnnotationExp(rhs.loc,rhs,arrayTy(next),TypeAnnotationType.annotation);
	return expressionSemantic(tae,context);
}
Expression openedAsUnion(Expression rhs,Expression openedUnion,ExpSemContext context){ // (as `openedAsArray`, where the original opened a union and the value has another type here, or `null` if it is not possible: the type of a member, e.g., `dup(v):⋃[n:!ℕ]. !ℕ^(n₍₂₎+n)` for `dup(v)` of type `!ℕ^n₍₂₎` in the first iteration of the analysis of the copy of a loop, or a less precise type, e.g., `move(y) coerce ⋃[n:!ℕ]. 𝔹^(n+2)` for `𝔹[]`: the witnesses that the copy declares have the same values, as the statements after it mention them, e.g., `n₍₁₎+2` for `y.length`)
	auto sc=context.sc;
	if(openedUnion.freeIdentifiers.any!(id=>!sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null))) return null;
	Expression.CopyArgs cargs;
	auto type=typeSemantic(expressionSemantic(openedUnion.copy(cargs),expSemContext(sc,ConstResult.yes,InType.yes)),sc);
	if(!type) return null;
	if(rhs.type==type) return rhs;
	auto annotation=isSubtype(rhs.type,type)?TypeAnnotationType.annotation:TypeAnnotationType.coercion;
	if(annotation==TypeAnnotationType.coercion&&!typeExplicitConversion(rhs.type,type,annotation)) return null;
	auto tae=mk!TypeAnnotationExp(rhs.loc,rhs,type,annotation);
	return expressionSemantic(tae,context);
}
Expression openedAsOriginal(Expression rhs,bool openedArray,Expression openedUnion,ref Id[] names,ExpSemContext context){ // (the value of a copy of a definition, an assignment or an operand that opened an array or a union, see `openedAsArray` and `openedAsUnion`; `names`: of the witnesses of the original, which the copy does not declare if it opens another type, e.g., `⋃[n:!ℕ][m:!ℕ]. !ℕ^(n+m)` for `⋃[n:!ℕ]. !ℕ^(n+k)`, where `n` has other values)
	rhs=openedAsArray(rhs,openedArray,context,!openedUnion);
	if(rhs.isSemError()||!rhs.type) return rhs;
	auto r=!openedUnion?openedArray&&!cast(ArrayTy)rhs.type?null:rhs:openedAsUnion(rhs,openedUnion,context);
	if(!r) names=[];
	return r?r:rhs;
}
private FieldExp lengthOfVariable(Identifier x){ // (`x.length`, as analyzed where `x` is)
	Expression.CopyArgs cargs={preserveSemantic: true};
	auto base=cast(Identifier)x.copy(cargs);
	if(!base) return null;
	base.constLookup=true;
	base.implicitDup=false;
	auto len=new FieldExp(base,new Identifier(Id.s!"length"));
	len.loc=x.loc;
	len.type=ℕt(true);
	len.setSemCompleted();
	return len;
}
static if(language==silq)
private Expression coercedToLength(Expression a,Expression num,ExpSemContext context){ // (`a`, a variable that is an array or has a type of vectors of unknown lengths, as a vector of length `num`, if this is its length by the facts visible here, or else `null`)
	auto id=cast(Identifier)a;
	auto next=id&&id.meaning&&a.type?itemsOfUnknownNumber(a.type):null;
	auto len=next?lengthOfVariable(id):null;
	if(!len||!isEqual(len,num,null)) return null;
	Expression.CopyArgs cargs={preserveMeanings: true};
	auto type=vectorTy(next,num).copy(cargs);
	markTypeCopy(type);
	auto r=expressionSemantic(mk!TypeAnnotationExp(a.loc,a,type,TypeAnnotationType.coercion),context);
	return r.isSemError()?null:r;
}
static if(language==silq)
private Expression itemsOfUnknownNumber(Expression type){ // (the type of the items of an array, or of a union of vectors that have the same items, e.g., `𝔹` for `⋃[n:!ℕ]. 𝔹^(n+1)`)
	if(auto at=cast(ArrayTy)type) return at.next;
	SetX!Id bound;
	if(!cast(UnionTy)type) return null;
	for(auto ut=cast(UnionTy)type;ut;ut=cast(UnionTy)type){
		if(ut.name) bound.insert(ut.name);
		type=ut.cod;
	}
	auto vt=cast(VectorTy)type;
	return vt&&!vt.next.freeVars.any!(id=>!!(id.id in bound))?vt.next:null;
}
private void relateOpening(Expression e,Expression type,Scope sc,bool always=false){ // (the length of the variable `e`, an array or a value of a union type that is opened as a value of type `type`, is that of `type`, e.g., `x.length=n₍₁₎` for `n₍₁₎` in `𝔹^n₍₁₎`, which relates the witnesses to the facts about the length of the variable that are visible here, e.g., in the branch of `if x.length>0`, or, with `always`, also to later ones, e.g., after `while x.length≠n { … }`, see `openExitArrays`, also in a copy of the analyzed code, whose facts after the loop mention the version that it opens)
	auto bs=cast(BlockScope)sc;
	if(!bs) return;
	auto opened=cast(Identifier)e;
	auto held=opened&&opened.meaning&&opened.meaning.derivedSequence.any!(d=>cast(VarDecl)d&&(cast(VarDecl)d).lengthKnown); // (e.g., after `m:=x.length;`)
	foreach(f;openingFacts(e,type)){
		bool related(Expression a){ return a.asIntegerConstant()||a.freeIdentifiers.any!(id=>id.meaning&&sc.visibleFacts().any!(g=>mentionsVersion(g,id.meaning))); }
		if(always||held||related(f.sides[0])) bs.facts~=f;
	}
}
private Expression currentValue(VarDecl d,Location loc,Scope sc){ // (the known value of `d` at `sc`, or `d` itself, which the known values of its later versions can mention, e.g., `p=p₍₁₎+2` after `p+=2;` for the witness `p₍₁₎` of the types that mentioned `p`)
	if(!acrossLoop(sc,d.scope_)) if(auto v=knownValueOf(d)) return v; // (not the value of a variable from before a loop around the update, which the later iterations update, e.g., `0` for `q:𝔹^c` before `c+=1` in a loop after `c:=0`, see `knownForm`)
	static if(language==silq){
		auto r=factUse(d,loc,sc);
		return hasKnownValueType(r)?r:null;
	}else return null;
}
private void decayWitnessValue(DefineExp be){ // (the witness of a decay has the value before the update of the variable that the decay eliminates from the types, see `decayDependents`, also in a copy of the analyzed code, e.g., `3` for `n₍₃₎` after `n:=3; x:=vector(n,0:𝔹);` in the function of a lowered loop, whose argument for the next iteration has the type `𝔹^n₍₃₎`)
	if(!be.decay||be.witnesses.length!=1||be.carriedWitnesses.length&&be.carriedWitnesses[0]) return;
	auto tae=cast(TypeAnnotationExp)be.e2;
	if(!tae||!tae.e.type||!tae.type) return;
	foreach(id;tae.e.type.freeIdentifiers){
		auto vd=cast(VarDecl)id.meaning;
		if(!vd||!vd.name||vd.name.id!=be.decayOf||tae.type.freeIdentifiers.any!(x=>x.meaning is vd)) continue;
		be.witnesses[0].knownValue=currentValue(vd,be.loc,be.witnesses[0].scope_);
		return;
	}
}
Expression openExitArrays(T)(T loop,Expression result,ref LoopExitFacts exitFacts,Scope sc,ref StmFlags flags,bool resetConst,Expression cond=null){ // (the variables that are arrays after the loop and whose lengths the facts after it mention are opened by definitions `x:=x`, see `opensArray`, so that the facts relate the witnesses of their lengths to other values, e.g., `n₍₁₎=n` for `x:𝔹^n₍₁₎` after `while x.length≠n { x~=[H(0)]; }`, see `relateOpening`; not again for a copy of the analyzed code, which has those definitions, see `WhileExp.exitOpened`; `cond`: the condition that the analysis evaluated after the loop and drops, whose reads do not keep the arrays `const`, e.g., in PSI, where they end with the statement, see `expressionSemantic`)
	if(loop.exitOpened||!exitFacts.facts.length||result.isSemError()||definitelyReturns(result)) return result;
	Identifier[] condReads;
	if(cond) foreach(x;cond.subexpressions) if(auto id=cast(Identifier)x) if(id.constLookup) condReads~=id;
	Declaration[] opened;
	foreach(f;exitFacts.facts) foreach(side;f.sides) foreach(x;side.subexpressions){
		auto fe=cast(FieldExp)x;
		if(!fe||fe.f.meaning||fe.f.name!="length") continue;
		auto id=cast(Identifier)fe.e;
		if(!id||!id.meaning||id.meaning !in exitFacts.exitVersions||!id.meaning.name) continue;
		auto cur=sc.rnsymtab.get(id.meaning.getId,null);
		if(!cur||cast(DeadDecl)cur||cur.isSemError()||opened.canFind(cur)||!cast(VarDecl)cur||!cast(ArrayTy)typeForDecl(cur)) continue;
		if(!cur.scope_||cur.scope_.getFunction() !is sc.getFunction()||sc.isConstBesides(cur,(Identifier read)=>condReads.canFind!(r=>r is read))||!sc.canSplit(cur)) continue;
		static if(language!=silq) if(cur.scope_ !is sc) continue; // (in PSI, a definition does not split a variable of an enclosing scope, see `Scope.tryPrepareRedefine`)
		opened~=cur;
	}
	if(!opened.length) return result;
	loop.exitOpened=true;
	auto r=new CompoundExp([result]);
	r.loc=result.loc;
	foreach(d;opened){
		auto lhs=new Identifier(d.name.name),rhs=new Identifier(d.name.name); // (by the name in the program, which the lookup knows, not by the name of the version, e.g., `S'` for the version of `S` that a branch in the loop defines, which the scope renames as `S` is visible there)
		lhs.loc=rhs.loc=d.loc; // (where the diagnostics about the variable after the loop point to, e.g., that it is not consumed)
		auto de=mk!DefineExp(d.loc,lhs,rhs);
		de.exitOpening=true;
		r.s~=statementSemantic(de,sc,flags,resetConst);
	}
	foreach(x;r.s) propErr(x,r);
	r.type=unit;
	if(!r.isSemError()) r.setSemCompleted();
	return r;
}
bool opensArray(Expression lhs,Scope sc){ // (a local variable that a definition or an assignment of an array gives the type of a vector whose length is a witness, as for a value of `⋃[n:!ℕ]. τ^n`, see `declareWitnesses`)
	auto id=cast(Identifier)lhs;
	return id&&!id.implicitDup&&sc.getFunction();
}
Id witnessName(Id name){ // (unspeakable, see `isUnionWitness`)
	auto k=freshNameCount();
	freshName();
	return Id.intern(text(name?name.str:"x","₍",lowNum(k),"₎"));
}
static if(language==silq)
Id freshWitnessName(Id witness){ // (for a copy of the definition that declares `witness`, e.g., in the same scope)
	return witnessName(Id.intern(witness.str.findSplitBefore("₍")[0]));
}
static if(language==silq)
void bindExitWitnesses(DefineExp be,Expression type){ // (the call of the function of a lowered `do`-`while` loop: the order of the witnesses of the unions of the result is that of the values of the loop that the types of the components in the body mention at their places, see `DefineExp.exitWitnesses`; the components that are such values become temporaries, as their witnesses define them)
	Id[] binders;
	auto member=type;
	for(auto ut=cast(UnionTy)member;ut;ut=cast(UnionTy)member){
		if(!ut.name) return;
		binders~=ut.name;
		member=ut.cod;
	}
	auto tpl=cast(TupleExp)be.e1,tt=cast(TupleTy)member;
	auto types=tt?tt.types:[member];
	if(binders.length!=be.exitWitnesses.length||!tpl||types.length!=tpl.e.length||be.exitTypes.length!=tpl.e.length) return;
	MapX!(Id,Id) found;
	bool conflict=false;
	static Expression[] children(Expression e){ // (also of the types of functions and unions, which have no components)
		if(auto pt=cast(ProductTy)e) return [pt.dom,pt.cod];
		if(auto ut=cast(UnionTy)e) return [ut.dom,ut.cod];
		Expression[] r;
		foreach(c;e.components) r~=c;
		return r;
	}
	void match(Expression t,Expression s){ // (`t` in the result, with the bound variables, and `s` in the body)
		if(conflict||!t||!s) return;
		if(auto id=cast(Identifier)t) if(binders.canFind(id.id)){
			if(auto sid=cast(Identifier)s){
				auto name=sid.meaning&&sid.meaning.name?sid.meaning.name.id:sid.id;
				if(be.exitWitnesses.canFind(name)){
					auto p=found.get(id.id,Id.init);
					if(p!=Id.init) conflict|=p!=name;
					else found[id.id]=name;
				}
			}
			return;
		}
		if(typeid(t)!is typeid(s)) return;
		if(auto tt=cast(TupleTy)t){
			auto ts=cast(TupleTy)s;
			if(tt.length==ts.length) foreach(pair;componentPairs(tt,ts)) match(pair.a,pair.b);
			return;
		}
		auto tc=children(t),bc=children(s);
		if(tc.length==bc.length) foreach(i;0..tc.length) match(tc[i],bc[i]);
	}
	foreach(i,t;types) match(t,be.exitTypes[i]);
	if(conflict) return;
	auto names=binders.map!(b=>found.get(b,Id.init)).array;
	if(binders.length==1&&names[0]==Id.init) names[0]=be.exitWitnesses[0];
	if(names.any!(n=>n==Id.init)||be.exitWitnesses.any!(w=>names.count(w)!=1)) return;
	be.witnessNames=names;
	be.carriedWitnesses=names.map!(n=>be.exitWitnessesCarried[be.exitWitnesses.countUntil(n)]).array;
	foreach(ref e;tpl.e) if(auto id=cast(Identifier)e) if(names.canFind(id.id)){ // (a classical temporary, which is forgotten)
		auto t=mk!Identifier(id.loc,freshName());
		e=t;
	}
}
Identifier declareWitness(Id name,Expression dom,Location loc,Scope sc,bool carried=false){ // (a `const` local for the witness of an opened value; `carried`: a variable of the program, see `DefineExp.carriedWitnesses`)
	auto id=temporaryIdentifier(name,loc);
	id.isTemporary=!carried;
	auto vd=mk!VarDecl(loc,id);
	vd.setTemporary(!carried);
	vd.vtype=dom;
	vd.isConst_=!carried;
	vd=varDeclSemantic(vd,sc);
	if(vd.isSemError()) return null;
	static if(language==silq) if(!sc.dependencyTracked(vd)) sc.addDefaultDependency(vd); // (as for a definition, e.g., such that the state of a loop does not change by its first lookup in the body, see `Scope.getDependency`)
	return witnessUse(vd,sc);
}
Identifier witnessUse(VarDecl vd,Scope sc){
	auto use=mk!Identifier(vd.loc,vd.getId);
	use.meaning=vd;
	use.scope_=sc;
	use.type=vd.vtype;
	use.constLookup=true; // (as in a type, which reads the witness)
	use.setSemCompleted();
	return use;
}
Expression declareWitnesses(Expression type,Location loc,ref VarDecl[] witnesses,ref Expression[] opened,Id[] names,Scope sc,bool arrays=false,bool[] carried=null){ // (the member of the unions that `type` is, whose witnesses are declared; with `arrays`, an array is a vector whose length is the witness, as a value of `⋃[n:!ℕ]. τ^n`)
	Id name(Id bound){ return witnesses.length<names.length?names[witnesses.length]:witnessName(bound); } // (with the names of the definition that this one is a copy of)
	while(true){
		auto ut=cast(UnionTy)type;
		if(!ut) break;
		auto use=declareWitness(name(ut.name),ut.dom,loc,sc,witnesses.length<carried.length&&carried[witnesses.length]);
		if(!use) break;
		witnesses~=cast(VarDecl)use.meaning;
		opened~=ut;
		type=ut.name?ut.cod.substitute(ut.name,use).eval():ut.cod;
	}
	if(arrays&&!cast(UnionTy)type) if(auto at=cast(ArrayTy)type) if(auto use=declareWitness(name(Id.s!"n"),ℕt(true),loc,sc)){
		witnesses~=cast(VarDecl)use.meaning;
		opened~=at;
		type=vectorTy(at.next,use.eval());
	}
	if(witnesses.length) opened~=type;
	return type;
}
private void withdrawWitnesses(Expression e,Scope sc){ // (of the openings in `e`, which is not kept)
	foreach(x;e.subexpressions) if(auto oe=cast(OpenExp)x) if(oe.declares) foreach(w;oe.witnesses) if(w.scope_ is sc&&sc.rnsymtab.get(w.getId,null) is w) sc.symtabRemove(w);
}
private bool opensParameter(Expression e){ // (a use of a `const` parameter whose witnesses are known, see `openParameters`, which types can open as well)
	auto id=cast(Identifier)e;
	auto p=id&&id.meaning?cast(Parameter)id.meaning.canonicalSource:null;
	return p&&p.isConst&&p.witnesses.length&&p.opened.length;
}
private bool opensInType(Scope sc){ // (in the block of a `let` expression, whose result and types open values as its statements do, see `openOperand`)
	for(auto bs=cast(BlockScope)sc;bs;bs=cast(BlockScope)bs.parent) if(bs.isLetBody) return true;
	return false;
}
Expression openOperand(Expression e,ExpSemContext context,bool arrays=false){ // (an operand of a union type, or an array with `arrays`, is used as a value of its member, see `OpenExp`)
	if(context.inType&&!opensInType(context.sc)&&!opensParameter(e)||!e.isSemCompleted()||!e.type||!cast(UnionTy)e.type&&!(arrays&&cast(ArrayTy)e.type)) return e;
	auto oe=mk!OpenExp(e.loc,e);
	oe.declares=false; // (unless it is not a `const` parameter with witnesses)
	return expressionSemantic(oe,context);
}
static if(language==silq)
private Expression openCopied(Expression function_,Expression arg,ExpSemContext context){ // (`arg` of `dup(arg)`, opened if it is a `const` parameter whose witnesses are known, see `openParameters`: the copy has the same witnesses, e.g., the length `n` for `q:𝔹[]`)
	auto f=cast(Identifier)function_,id=cast(Identifier)arg;
	if(context.inType||!f||isPreludeSymbol(f)!="dup"||!id||!id.meaning) return arg;
	auto p=cast(Parameter)id.meaning.canonicalSource;
	if(!p||!p.isConst||!p.witnesses.length) return arg;
	return openOperand(arg,context.nestConst,true);
}
Expression expressionSemanticImpl(OpenExp oe,ExpSemContext context){
	auto sc=context.sc;
	oe.e=expressionSemantic(oe.e,context);
	propErr(oe.e,oe);
	if(oe.isSemError()) return oe;
	if(oe.scalar){
		if(context.inType&&!opensInType(sc)||!oe.e.type||!oe.e.type.isClassical()||!oe.witnessNames.length) return oe.e;
		if(!oe.declares){ // (a copy whose witness is known by name, as for the other values that are opened, see `openWithKnownWitnesses`)
			auto vd=cast(VarDecl)sc.lookup(new Identifier(oe.witnessNames[0]),false,true,Lookup.probing,null);
			if(vd&&vd.vtype&&vd.scope_&&vd.scope_.getFunction() is sc.getFunction()&&isSubtype(oe.e.type,vd.vtype)&&isSubtype(vd.vtype,oe.e.type)){
				oe.witnesses=[vd];
				oe.opened=[oe.e.type];
				oe.type=oe.e.type;
				return oe;
			}
			oe.declares=true;
		}
		auto use=declareWitness(oe.witnessNames[0],oe.e.type,oe.loc,sc);
		if(!use) return oe.e;
		oe.declares=true;
		oe.witnesses=[cast(VarDecl)use.meaning];
		oe.opened=[oe.e.type];
		oe.type=oe.e.type;
		return oe;
	}
	if(!context.inType||opensInType(sc)||opensParameter(oe.e)){ // (a copy of the opening of an array whose operand has the type of a vector here, see `openedAsArray`)
		static if(language!=silq) oe.e=openedAsArray(oe.e,oe.openedArray,context);
		else oe.e=openedAsOriginal(oe.e,oe.openedArray,oe.openedUnion,oe.witnessNames,context); // (e.g., for `y:=grow(y,i); a+=len(y);` in a loop with `y:⋃[i:!ℕ]. 𝔹^(s+i)`, whose copy starts with `y:𝔹^s`)
		propErr(oe.e,oe);
		if(oe.isSemError()) return oe;
	}
	auto ut=cast(UnionTy)oe.e.type, at=cast(ArrayTy)oe.e.type;
	if(context.inType&&!opensInType(sc)&&!opensParameter(oe.e)||!ut&&!at) return oe.e; // (e.g., a copy whose operand does not have the type anymore)
	if(oe.declares||!openWithKnownWitnesses(oe,sc)){
		if(context.inType&&!opensInType(sc)) return oe.e;
		oe.declares=true;
		oe.witnesses=[];
		oe.opened=[];
		if(ut){
			oe.type=declareWitnesses(ut,oe.loc,oe.witnesses,oe.opened,oe.witnessNames,sc);
			if(!oe.witnesses.length) return oe.e;
		}else{
			auto use=declareWitness(oe.witnessNames.length?oe.witnessNames[0]:witnessName(Id.s!"n"),ℕt(true),oe.loc,sc);
			if(!use) return oe.e;
			oe.witnesses=[cast(VarDecl)use.meaning];
			oe.type=vectorTy(at.next,use.eval());
			oe.opened=[at,oe.type];
		}
		static if(language==silq) relateOpening(oe.e,oe.type,sc,oe.relates); // (e.g., so that `n-1` is a natural number for `m` in `tl(x)` with `def tl[m:!ℕ](x:!ℕ^(m+1))` in the branch of `if x.length>0`, where the opening names the length `n`)
	}
	return oe;
}
static if(language==silq) void markAssumedAnnotations(Expression e,Scope sc){ // (`e` is `qfree` by the annotations of the functions that it calls: if the analysis infers some of them, which can still become weaker, the analyses of the functions around `sc` rely on them, see `FunctionDef.annotationAssumed`)
	bool assumed=false;
	foreach(x;e.subexpressions) if(auto ce=cast(CallExp)x) if(auto fd=calleeFunctionDef(ce.e)) if(fd.inferAnnotation&&!fd.ftypeFinal) assumed=true;
	if(!assumed) return;
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null) fd.annotationAssumed=true;
}
static if(language==silq) final class AnnotationRestart: Exception{ // (see `restartForAnnotation`)
	FunctionDef fd;
	this(FunctionDef fd){ this.fd=fd; super("annotation restart"); }
}
static if(language==silq) void restartForAnnotation(FunctionDef fd,Scope sc){ // (the analysis weakened the annotation of `fd`: if the current analysis of `fd` relied on the earlier one, see `FunctionDef.annotationAssumed`, e.g., where its body calls itself in the length of a vector, which is `qfree` until a later measurement weakens the annotation, it is analyzed again with the weaker one, after the functions that depend on it, see `functionDefSemantic`; not the functions that the lowering of loops and the early-return elimination define, whose analyses they drive, or after errors, which the analysis would report again)
	if(!fd.annotationAssumed||fd.sstate!=SemState.started||!fd.scope_) return;
	if(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes) return;
	if(fd.errorsBeforeBody<0||sc.handler.errorsHere!=fd.errorsBeforeBody) return;
	throw new AnnotationRestart(fd);
}
Expression witnessParts(Expression e,ExpSemContext context,Id name,Expression whole=null){ // (the parts of a classical argument for a dependent parameter that are not `qfree` or consume variables: each is opened into a witness, a `const` local with its value, which the type of the call mentions instead, so that the value has an identity, e.g., `!ℕ^(1+n₍₁₎)` for `vector(1+measure(H(0)),2)`; the operations around them are `qfree`, so they are kept; not the parts that only some paths evaluate, e.g., the second operand of `&&`; also the parts that read variables that the argument consumes, `whole`, e.g., `k` in `vector(k+(λ(){ return move(k); })(),0:𝔹)`, as the type cannot mention them after the call)
	if(!e.isSemCompleted()||!e.type||!e.type.isClassical()) return e;
	if(auto oe=cast(OpenExp)e) if(oe.scalar&&oe.witnesses.length) return e; // (a copy of an analyzed argument, whose witness the copy reuses, see `OpenExp.witnessNames`)
	auto sc=context.sc;
	bool consuming(Identifier id){ // (as for the check of the argument, see `checkArg`)
		return id.meaning&&!id.constLookup&&!id.implicitDup&&!(isUnionWitness(id.meaning)&&id.meaning.scope_&&id.meaning.scope_ !is sc&&id.meaning.scope_.isNestedIn(sc));
	}
	bool consumes=false;
	foreach(id;e.freeVars) if(consuming(id)) consumes=true;
	bool readsConsumed(){
		if(!whole) return false;
		foreach(id;e.freeVars) if(id.meaning) foreach(c;whole.freeVars) if(consuming(c)&&c.meaning.canonicalSource is id.meaning.canonicalSource) return true;
		return false;
	}
	if(e.getAnnotation()>=pure_&&!consumes&&!readsConsumed()){ // (`qfree` in Silq, `pure` in PSI)
		static if(language==silq) markAssumedAnnotations(e,sc);
		return e;
	}
	if(!whole) whole=e;
	if(!cast(ALogicExp)e){
		if(e.isSemEvaluated()) e.setSemForceCompleted(); // (its evaluation mentions the witnesses of its parts, see `OpenExp.evalImpl`)
		if(auto be=cast(ABinaryExp)e){
			be.e1=witnessParts(be.e1,context,name,whole);
			be.e2=witnessParts(be.e2,context,name,whole);
			return be;
		}
		if(auto ue=cast(AUnaryExp)e){
			ue.e=witnessParts(ue.e,context,name,whole);
			return ue;
		}
		if(auto tpl=cast(TupleExp)e){
			foreach(ref x;tpl.e) x=witnessParts(x,context,name,whole);
			return tpl;
		}
		if(auto tae=cast(TypeAnnotationExp)e){
			tae.e=witnessParts(tae.e,context,name,whole);
			return tae;
		}
	}
	auto oe=mk!OpenExp(e.loc,e);
	oe.scalar=true;
	auto id=cast(Identifier)e;
	oe.witnessNames=[witnessName(id?id.id:name)];
	return expressionSemantic(oe,context);
}
bool readsOpenedWitnesses(Expression e,Expression arg){ // (`e` mentions the witnesses that opened values in `arg` declare, see `CallExp.argumentsFirst`)
	VarDecl[] witnesses;
	foreach(x;arg.subexpressions) if(auto oe=cast(OpenExp)x) if(oe.declares) witnesses~=oe.witnesses;
	if(!witnesses.length) return false;
	foreach(id;e.freeIdentifiers) if(id.meaning&&witnesses.any!(w=>w is id.meaning)) return true;
	return false;
}
bool mentionsMergeWitnesses(Expression e){ // (see `CallExp.mergeWitnessArguments`)
	foreach(id;e.freeIdentifiers) if(auto vd=cast(VarDecl)id.meaning){
		auto source=cast(VarDecl)vd.canonicalSource;
		if(vd.mergeWitness||source&&source.mergeWitness) return true; // (also a version of the witness, e.g., after a conditional whose other branch returns)
	}
	return false;
}
bool evaluatedAfterArguments(Expression callee,Expression arg){ // (the function of a call can be evaluated after its arguments, see `CallExp.argumentsFirst`: its evaluation has no effects, and the arguments do not consume what it reads, e.g., `f`, or the lambda that the analysis makes for `reverse(f)` of a generic function, see `reverseCallRewriter`)
	if(cast(Identifier)callee) return true;
	if(cast(LambdaExp)callee) return !consumesRead(arg,callee);
	return false;
}
bool consumesRead(Expression e,Expression read){ // (`e` consumes a variable that `read` mentions)
	foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&!id.constLookup&&!id.implicitDup)
		foreach(r;read.freeIdentifiers) if(r.meaning&&r.meaning.canonicalSource is id.meaning.canonicalSource) return true;
	return false;
}
private bool openWithKnownWitnesses(OpenExp oe,Scope sc){ // (the witnesses of a `const` parameter, see `openParameters`, or of another use of the same variable, see `openArguments`, by name for a copy)
	auto ut=cast(UnionTy)oe.e.type;
	Identifier captured(VarDecl witness){ // (the witness of a parameter of an enclosing function, which a nested function captures)
		auto use=mk!Identifier(oe.loc,witness.name.id);
		auto r=cast(Identifier)expressionSemantic(use,expSemContext(sc,ConstResult.yes,InType.yes));
		return r&&!r.isSemError()&&r.meaning&&r.meaning.canonicalSource is witness.canonicalSource?r:null;
	}
	if(!ut){
		auto at=cast(ArrayTy)oe.e.type;
		if(!at) return false;
		VarDecl vd=null;
		if(oe.witnessNames.length==1){
			vd=cast(VarDecl)sc.lookup(new Identifier(oe.witnessNames[0]),false,true,Lookup.probing,null);
			oe.witnessNames=[];
			if(vd&&(!vd.scope_||vd.scope_.getFunction() !is sc.getFunction())) vd=null; // (e.g., the witness of the parameter of the enclosing function of the function of a loop of `--remove-loops`, whose copy of the loop has the parameter of its own, see below)
		}
		if(!vd) if(auto id=cast(Identifier)oe.e) if(auto p=id.meaning?cast(Parameter)id.meaning.canonicalSource:null) if(p.isConst&&p.witnesses.length==1&&p.opened.length&&cast(ArrayTy)p.opened[0]){ // (of a `const` quantum array parameter, see `openParameters`)
			vd=p.witnesses[0];
			if(vd.scope_&&vd.scope_.getFunction() !is sc.getFunction()){
				auto use=captured(vd);
				if(!use) return false;
				oe.witnesses=p.witnesses;
				oe.type=vectorTy(at.next,use.eval());
				oe.opened=[at,oe.type];
				return true;
			}
		}
		if(!vd||!vd.vtype||!vd.scope_||vd.scope_.getFunction() !is sc.getFunction()||!isSubtype(vd.vtype,ℕt(true))) return false;
		auto read=cast(Identifier)expressionSemantic(mk!Identifier(oe.loc,vd.name.id),expSemContext(sc,ConstResult.yes,InType.no)); // (a use of the witness, which keeps it until the last opening that reads it, also after the code that the analysis of a copy inserts, e.g., the lowering of a loop)
		if(!read||read.isSemError()||read.meaning !is vd) return false;
		oe.witnesses=[vd];
		oe.type=vectorTy(at.next,witnessUse(vd,sc).eval());
		oe.opened=[at,oe.type];
		return true;
	}
	bool open(VarDecl[] witnesses,Identifier[] uses=null){
		Expression[] opened;
		Expression type=ut;
		foreach(i,vd;witnesses){
			auto u=cast(UnionTy)type;
			if(!u||!vd||!vd.vtype||!vd.scope_||!uses&&vd.scope_.getFunction() !is sc.getFunction()||!isSubtype(u.dom,vd.vtype)||!isSubtype(vd.vtype,u.dom)) return false;
			opened~=u;
			type=u.name?u.cod.substitute(u.name,uses?uses[i]:witnessUse(vd,sc)).eval():u.cod;
		}
		if(!witnesses.length||cast(UnionTy)type) return false;
		oe.witnesses=witnesses;
		oe.opened=opened~type;
		oe.type=type;
		return true;
	}
	if(oe.witnessNames.length&&open(oe.witnessNames.map!(name=>cast(VarDecl)sc.lookup(new Identifier(name),false,true,Lookup.probing,null)).array)) return true;
	auto id=cast(Identifier)oe.e;
	auto p=id&&id.meaning?cast(Parameter)id.meaning.canonicalSource:null;
	oe.witnessNames=[];
	if(!p||!p.isConst||!p.witnesses.length||!p.scope_) return false;
	Identifier[] uses;
	foreach(w;p.witnesses){
		auto use=w.scope_&&w.scope_.getFunction() is sc.getFunction()?witnessUse(w,sc):captured(w);
		if(!use) return false;
		uses~=use;
	}
	return open(p.witnesses,uses);
}
bool writesVariable(Expression body_,Id name){ // (whether the statements assign, define, update, forget or move a variable of the name, also in nested scopes)
	bool named(Expression x){
		for(;;){
			if(auto tae=cast(TypeAnnotationExp)x) x=tae.e;
			else if(auto idx=cast(IndexExp)x) x=idx.e;
			else if(auto sl=cast(SliceExp)x) x=sl.e;
			else break;
		}
		if(auto id=cast(Identifier)x) return id.id==name;
		if(auto tpl=cast(TupleExp)x) return tpl.e.any!named;
		if(auto vec=cast(VectorExp)x) return vec.e.any!named;
		if(auto cat=cast(CatExp)x) return named(cat.e1)||named(cat.e2); // (e.g., `[s]~a`)
		if(auto ce=cast(CallExp)x) return named(ce.arg); // (a reversed call)
		return false;
	}
	bool readsComponent(Expression e){ // (a component of a variable of the name, e.g., `r[0]`)
		foreach(y;e.subexpressions){
			Expression agg=null;
			if(auto idx=cast(IndexExp)y) agg=idx.e;
			else if(auto sl=cast(SliceExp)y) agg=sl.e;
			if(agg&&named(agg)) return true;
		}
		return false;
	}
	foreach(x;body_.subexpressions){
		if(auto de=cast(DefineExp)x){ if(named(de.e1)) return true; }
		else if(auto we=cast(WithExp)x){ if(we.trans&&readsComponent(we.trans)) return true; } // (the transformation of a `with` statement moves the components that it consumes out and back, e.g., `r[0]` for `with{ a:=r[0]; }do{ … }`, see `expressionSemanticImpl(IndexExp)`)
		else if(auto ae=cast(AAssignExp)x){ if(named(ae.e1)) return true; }
		else if(auto fe=cast(ForgetExp)x){ if(named(fe.var)) return true; }
		else if(auto id=cast(Identifier)x){ if(id.moved&&id.id==name) return true; }
		else if(auto ce=cast(CallExp)x){ if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move"&&named(ce.arg)) return true; }
		auto fd=cast(FunctionDef)x;
		if(auto le=cast(LambdaExp)x) fd=le.fd;
		if(fd&&fd.body_&&!fd.params.any!(p=>p.name&&p.name.id==name)&&fd.freeIdentifiers.any!(id=>id.id==name)&&writesVariable(fd.body_,name)) return true; // (a local function that changes the variable that it captures)
	}
	return false;
}
bool viewsArrayLength(Parameter p){ // (a classical array parameter `x:τ[]` that is not opened, see `openParameters`, and therefore `const` in the body: `const`, or one that the type of the function mentions or that the body does not change; its uses have the type `τ^x.length`: its length is a witness that needs no name, see `arrayLengthView`)
	if(!p||!p.name||p.name.id==Id.s!"_"||!p.vtype||!cast(ArrayTy)p.vtype||!p.vtype.isClassical()||p.witnessNames.length||!p.scope_) return false;
	auto fd=p.scope_.getFunction();
	return fd&&fd.body_&&Id.s!"silq-loop" !in fd.attributes&&Id.s!"silq-join" !in fd.attributes; // (not the functions that the loop lowering generates, whose parameters keep their types, see `openParameters`)
}
Expression arrayLength(Identifier id,Scope sc,Location loc){ // (`x.length` for a use `id` of `x`, without the view of its type, as in a type, see `arrayLengthView`)
	auto raw=mk!Identifier(loc,id.id);
	raw.meaning=id.meaning;
	auto len=mk!FieldExp(loc,raw,new Identifier(Id.s!"length"));
	return expressionSemantic(len,expSemContext(sc,ConstResult.yes,InType.yes));
}
Expression arrayLengthView(Identifier id,Scope sc){ // (the type `τ^x.length` of a use of a parameter `x:τ[]` whose uses view its length, see `viewsArrayLength`)
	auto at=cast(ArrayTy)id.type;
	if(!at||!id.meaning||id.byRef||!viewsArrayLength(cast(Parameter)id.meaning.canonicalSource)) return null;
	auto len=arrayLength(id,sc,id.loc);
	if(len.isSemError()) return null;
	return vectorTy(at.next,len.eval());
}
bool isArrayLengthView(Expression e){ // (a use whose type views the length of the array that it reads, see `arrayLengthView`)
	auto id=cast(Identifier)e;
	return id&&id.meaning&&cast(VectorTy)id.type&&cast(ArrayTy)typeForDecl(id.meaning);
}
bool dependsOnValue(Expression cod,Id name,Expression type){ // (whether `cod` depends on the value of the parameter `name` for an argument of type `type`, rather than only on that type, e.g., not `!𝔹^x.length` for an argument of type `!𝔹^n`, see `lengthsOfArguments`)
	return !type||!cast(VectorTy)type||!lengthOnly(cod,name);
}
static if(language==silq)
private bool openWithPassedWitnesses(Parameter p,FunctionDef fd){ // (`p` is a `const` parameter of the function `fd` of a lowered loop: it has the witnesses of the parameter of the enclosing function that it stands for, which are parameters of `fd` as well, or which `fd` captures)
	if(!p.isConst||p.witnessNames.length||!fd.scope_) return false;
	auto d=fd.scope_.lookup(new Identifier(p.name.id),false,true,Lookup.probing,null);
	auto outer=d&&!cast(DeadDecl)d?cast(Parameter)d.canonicalSource:null;
	if(!outer||!outer.isConst||!outer.witnesses.length||!outer.opened.length||cast(ArrayTy)outer.opened[0]&&!cast(ArrayTy)p.vtype) return false;
	VarDecl[] witnesses;
	foreach(w;outer.witnesses){
		auto q=fd.params.find!(q=>q.name&&q.name.id==w.name.id&&q.isConst&&q.vtype);
		witnesses~=q.empty?w:q.front;
	}
	Expression type=p.vtype;
	Expression[] opened;
	foreach(w;witnesses){
		opened~=type;
		if(auto ut=cast(UnionTy)type){
			if(!isSubtype(ut.dom,w.vtype)||!isSubtype(w.vtype,ut.dom)) return false;
			type=ut.name?ut.cod.substitute(ut.name,witnessUse(w,fd.fscope_)).eval():ut.cod;
		}else if(auto at=cast(ArrayTy)type){
			if(!isSubtype(w.vtype,ℕt(true))) return false;
			type=vectorTy(at.next,witnessUse(w,fd.fscope_).eval());
		}else return false;
	}
	if(cast(UnionTy)type) return false;
	p.witnesses=witnesses;
	p.opened=opened~type;
	return true;
}
void openParameters(FunctionDef fd,FunctionScope fsc){ // (the parameters of union types are opened at the start of the body: a `moved` one by the definition `p:=p`, a `const` one by the witnesses that its uses read, see `OpenExp`; a `moved` array by the definition `p:=p` as well, see `opensArray`, if it is quantum or the body changes it: a classical one that the body does not change is `const` in the body, as if the type of the function mentioned it, see `viewsArrayLength`)
	if(!fd.body_) return;
	auto lowered=Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes; // (functions that the loop lowering generates, whose `moved` parameters keep their types, as in the loops)
	Expression[] definitions;
	foreach(p;fd.params){
		if(!p.name||p.name.id==Id.s!"_") continue;
		static if(language==silq) if(lowered&&openWithPassedWitnesses(p,fd)) continue;
		auto ut=lowered&&!p.isConst?null:cast(UnionTy)p.vtype;
		bool array=!lowered&&!ut&&!p.isConst&&!p.typeConstBlocker&&cast(ArrayTy)p.vtype&&(!p.vtype.isClassical()||writesVariable(fd.body_,p.name.id)); // (not one that the type of the function mentions, which is `const`)
		bool constArray=!ut&&p.isConst&&cast(ArrayTy)p.vtype&&!p.vtype.isClassical(); // (a `const` quantum array, whose uses read the witness of its length, as for a `const` parameter of a union type, see `openWithKnownWitnesses`, and which is that length, see `parameterLengthFacts`; a classical one views its length instead, see `viewsArrayLength`; also in the functions of the loops of `--remove-loops`, as in the loops)
		if(!ut&&!array&&!constArray){
			if(lowered) continue;
			static if(language==silq) if(!ut&&!p.isConst&&!p.typeConstBlocker&&cast(ArrayTy)p.vtype&&p.vtype.isClassical()) typeConstBlockDecl(p,fd,fd.scope_); // (its last use does not move it, as its uses view its length; in PSI, uses do not move variables, and a `return` in a loop forgets it, e.g., `haystack` in `for i in [0..3) { if haystack[i]==needle { return i; } }`)
			continue;
		}
		if(!p.witnessNames.length){
			if(array||constArray) p.witnessNames=[witnessName(Id.s!"n")];
			else for(Expression t=ut;cast(UnionTy)t;t=(cast(UnionTy)t).cod) p.witnessNames~=witnessName((cast(UnionTy)t).name);
		}
		p.witnesses=[];
		p.opened=[];
		if(p.isConst){
			if(!fd.body_.blscope_) fd.body_.blscope_=new BlockScope(fsc);
			declareWitnesses(constArray?p.vtype:ut,p.loc,p.witnesses,p.opened,p.witnessNames,fd.body_.blscope_,constArray);
		}else if(!fd.body_.subexpressions.any!(s=>cast(DefineExp)s&&(cast(DefineExp)s).witnessNames==p.witnessNames)){ // (not again in a copy of an analyzed function, whose body has it, also in a nested statement, e.g., a function within the body of a loop that `--remove-loops` copies: its copy would open the array again with the same witness)
			auto lhs=new Identifier(p.name.id), rhs=new Identifier(p.name.id); // (as written, e.g., not `b'` where a nested function renames `b`)
			lhs.loc=rhs.loc=p.loc;
			auto de=mk!DefineExp(p.loc,lhs,rhs);
			de.witnessNames=p.witnessNames;
			definitions~=de;
		}
	}
	if(definitions.length) fd.body_.s=definitions~fd.body_.s;
}
static if(language==silq)
private Fact[] parameterLengthFacts(FunctionDef fd){ // (the witness of the length of a `const` quantum array parameter is that length, see `openParameters`, e.g., for `count[n](q)` after `n:=q.length`, where `count[n:!ℕ](const x:𝔹^n)`)
	Fact[] r;
	auto bs=fd.body_.blscope_;
	foreach(p;fd.params){
		if(!p.isConst||!p.name||p.witnesses.length!=1||!p.opened.length||!cast(ArrayTy)p.opened[0]) continue;
		auto pid=mk!Identifier(p.loc,p.name.id);
		pid.meaning=p;
		auto len=arrayLength(pid,bs,p.loc);
		if(len.isSemError()) continue;
		auto a=factAtom(witnessUse(p.witnesses[0],bs)),b=factAtom(len);
		if(a&&b) r~=Fact([a,b],true);
	}
	return r;
}
private bool unionValue(Expression v,Scope sc){ // (whether the value of a forget is a variable of a union type or a copy of one, e.g., `dup(y)` in the forgets of the copies of the variables that the lowering of a sliced loop computes again, see `ast.looplowering.sliceLoop`: the forget compares the values as unions, without opening the variable that it forgets, see `openUpdatedVariable`)
	for(auto tae=cast(TypeAnnotationExp)v;tae;tae=cast(TypeAnnotationExp)v){
		if(cast(UnionTy)tae.t) return true; // (by an annotation, e.g., `dup(y):⋃[t:!ℕ^3]. uint[t[1]]` in the forgets of these copies)
		v=tae.e;
	}
	if(auto ce=cast(CallExp)v) if(!ce.isSquare) if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"dup"&&!f.meaning) v=ce.arg;
	auto id=cast(Identifier)v;
	if(!id||id.meaning) return false;
	auto decl=cast(VarDecl)sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null);
	return decl&&!!cast(UnionTy)typeForDecl(decl);
}
static if(language==silq)
bool readsOnlyLength(Expression e,Id name){ // (whether the expression `e`, which is not analyzed yet, reads the length of the variable `name`, but not the variable otherwise)
	size_t reads=0,lengths=0;
	foreach(x;e.subexpressions){
		if(auto id=cast(Identifier)x) if(id.id==name) reads++;
		if(auto fe=cast(FieldExp)x) if(fe.f.name=="length") if(auto id=cast(Identifier)fe.e) if(id.id==name) lengths++;
	}
	return lengths&&reads==lengths;
}
static if(language==silq)
private ProductTy knownFunctionType(Expression f,Scope sc){ // (of a function that is not analyzed yet, if its type is known already)
	auto ce=cast(CallExp)f;
	auto idx=cast(IndexExp)f; // (e.g., `split[1,n]`)
	if(ce||idx){
		auto ft=idx?knownFunctionType(idx.e,sc):ce.isSquare?knownFunctionType(ce.e,sc):null;
		return ft&&ft.isSquare?cast(ProductTy)ft.cod:null;
	}
	auto id=cast(Identifier)f;
	auto decl=id?id.meaning?id.meaning:sc.lookup(mk!Identifier(f.loc,id.id),false,true,Lookup.probing,null):null;
	if(auto fd=cast(FunctionDef)decl) return cast(ProductTy)fd.ftype;
	return decl?cast(ProductTy)typeForDecl(decl):null;
}
static if(language==silq)
private Id[] constVectorsOfReversedCalls(Expression lhs,Scope sc){ // (the variables that are `const` arguments of the reversed calls in `lhs`, which is not analyzed yet, for parameters that are vectors, e.g., `y` in `copy(y):=x;` with `copy[n:!ℕ](const x:𝔹^n)`)
	Id[] r;
	void scan(Expression e){
		while(auto tae=cast(TypeAnnotationExp)e) e=tae.e;
		if(auto tpl=cast(TupleExp)e){ foreach(x;tpl.e) scan(x); return; }
		if(auto cat=cast(CatExp)e){ scan(cat.e1); scan(cat.e2); return; }
		auto ce=cast(CallExp)e;
		if(!ce||ce.isSquare) return;
		auto ft=knownFunctionType(ce.e,sc);
		if(ft&&ft.isSquare) ft=cast(ProductTy)ft.cod; // (the analysis infers the arguments)
		if(!ft||ft.isSquare) return;
		auto tpl=cast(TupleExp)ce.arg;
		if(ft.isTuple&&!(tpl&&tpl.length==ft.nargs)) return;
		foreach(i;0..ft.isTuple?ft.nargs:1){
			auto a=ft.isTuple?tpl.e[i]:ce.arg;
			if(!ft.isConst[i]){ scan(a); continue; }
			if(auto oe=cast(OpenExp)a) if(!oe.isSemCompleted()&&!oe.scalar&&cast(Identifier)oe.e){ // (a copy of the analyzed call, e.g., in a reversed function: the statement before the definition opens the variable instead)
				a=oe.e;
				if(ft.isTuple) tpl.e[i]=a;
				else ce.arg=a;
			}
			auto id=cast(Identifier)a;
			Expression type=ft.dom;
			if(ft.isTuple) type=ft.argTy(i);
			if(id&&!id.meaning&&!r.canFind(id.id)&&cast(VectorTy)type) r~=id.id;
		}
	}
	scan(lhs);
	return r;
}
static if(language==silq)
Id[] consumedWithLength(Expression e,Scope sc,bool inSquare=false){ // (the variables that the statement `e`, which is not analyzed yet, consumes and whose lengths it reads, e.g., `z` in `(a,b):=split[1,z.length-1](z);`; `inSquare`: within the square-bracket arguments of a call)
	SetX!Id lengths,consumed;
	size_t square=0;
	ProductTy functionType(Expression f){ return knownFunctionType(f,sc); }
	void scan(Expression x,bool consumes){
		if(!x||cast(LambdaExp)x||cast(FunctionDef)x||cast(LetExp)x||cast(IteExp)x) return;
		if(auto id=cast(Identifier)x){ if(consumes&&!id.meaning) consumed.insert(id.id); return; }
		if(consumes&&!inSquare) if(auto id=getIdFromComponent(x)) if(!id.meaning) consumed.insert(id.id); // (all components of a quantum array together, e.g., `y` in `(a,b):=(y[0..1],y[1..y.length]);`)
		if(auto fe=cast(FieldExp)x) if(auto id=cast(Identifier)fe.e){
			if(fe.f.name=="length"&&!id.meaning&&(square||!inSquare)) lengths.insert(id.id);
			return;
		}
		if(auto tae=cast(TypeAnnotationExp)x){ scan(tae.e,consumes); scan(tae.t,false); return; }
		if(auto tpl=cast(TupleExp)x){ foreach(c;tpl.e) scan(c,consumes); return; }
		if(auto vec=cast(VectorExp)x){ foreach(c;vec.e) scan(c,consumes); return; }
		if(auto cat=cast(CatExp)x){ scan(cat.e1,consumes); scan(cat.e2,consumes); return; }
		if(auto ce=cast(CallExp)x){
			square+=!ce.isSquare;
			scan(ce.e,false);
			square-=!ce.isSquare;
			auto ft=ce.isSquare?null:functionType(ce.e);
			auto tpl=cast(TupleExp)ce.arg;
			if(ft&&ft.isTuple&&tpl&&tpl.length==ft.nargs) foreach(i,c;tpl.e) scan(c,!ft.isConst[i]);
			else scan(ce.arg,ft&&!ft.isConst.any);
			return;
		}
		foreach(c;x.components) scan(c,false);
	}
	void scanTypes(Expression lhs){ // (of the parts of a concatenation, e.g., `y.length` in `(a:𝔹^n)~(b:𝔹^(y.length sub n)):=y;`)
		if(auto cat=cast(CatExp)lhs){ scanTypes(cat.e1); scanTypes(cat.e2); }
		else if(auto tpl=cast(TupleExp)lhs) foreach(x;tpl.e) scanTypes(x);
		else if(auto tae=cast(TypeAnnotationExp)lhs){ scanTypes(tae.e); square++; scan(tae.t,false); square--; }
	}
	if(auto de=cast(DefineExp)e){
		scan(de.e2,true);
		scanTypes(de.e1);
	}else if(auto ae=cast(AAssignExp)e) scan(ae.e2,!!cast(AssignExp)ae);
	else if(auto ret=cast(ReturnExp)e) scan(ret.e,true);
	else if(cast(CallExp)e) scan(e,false);
	return lengths.array.filter!(name=>name in consumed).array.sort!((a,b)=>a.str<b.str).array;
}
CompoundExp openUpdatedVariable(Expression e,Scope sc,ref StmFlags flags,bool resetConst){ // (a variable of a union type whose component a statement updates is opened first, by `x=x` or `x:=x`, e.g., after a conditional whose branches give it different witnesses, see `openUnions`, as is one that an update changes itself, e.g., `x+=1`, or that a forget with a value consumes, e.g., `forget(q=v)` for `v:!𝔹[]`, whose value then converts to the type of the opened variable, unless the value is a variable of a union type, see `unionValue`, and the aggregates whose components a copy of an analyzed replacement of components borrows, e.g., `with { c:=y[0]; } do { c=d; }` for `y[0]=d`, see `lowerIndexReplacement`, as for the replacement; also a quantum array that a branch of a conditional under quantum control defines again, so that both branches have the witness of its length, e.g., for `if q { z:=flip(z); }` with `z:𝔹[]` and `def flip[n:!ℕ](x:𝔹^n):𝔹^n`)
	Expression[] lhss;
	void targets(Expression lhs){ // (also the components of tuples and concatenations, e.g., `x[0]` and `y` for `(x[0],y):=(y,x[0]);`, and the arguments of reversed calls)
		while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) targets(x); return; }
		if(auto vec=cast(VectorExp)lhs){ foreach(x;vec.e) targets(x); return; }
		if(auto cat=cast(CatExp)lhs){ targets(cat.e1); targets(cat.e2); return; }
		static if(language==silq) if(auto ce=cast(CallExp)lhs) if(!ce.isSquare){
			auto ft=knownFunctionType(ce.e,sc);
			auto tpl=ft&&ft.isTuple?cast(TupleExp)ce.arg:null;
			if(tpl&&tpl.length==ft.nargs){ foreach(i,x;tpl.e) if(!ft.isConst[i]) targets(x); }
			else if(ft&&!ft.isConst.any) targets(ce.arg);
			return;
		}
		lhss~=lhs;
	}
	static Expression opening; // (the statement whose variables are opened now: only once, as the definition of a variable may be erroneous)
	if(auto de=cast(DefineExp)e) targets(de.e1);
	else if(auto ae=cast(AAssignExp)e) targets(ae.e1);
	else if(auto fe=cast(ForgetExp)e){ if(fe.val&&!unionValue(fe.val,sc)) lhss~=fe.var; }
	else if(auto we=cast(WithExp)e) if(we.isIndices) foreach(s;we.trans.s) if(auto de=cast(DefineExp)s) lhss~=de.e2;
	Expression[] opens;
	SetX!Id opened;
	static if(language==silq) Id[] replacedArrays; // (the arrays whose components `e` replaces and whose lengths it reads, e.g., `y` in `y[y.length-1]:=X(y[y.length-1])`: it cannot read them while it replaces the components)
	foreach(lhs;lhss){
		while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
		if(!cast(IndexExp)lhs&&!cast(SliceExp)lhs&&!((isOpAssignExp(e)||cast(ForgetExp)e)&&cast(Identifier)lhs)) continue;
		static if(language==silq) auto component=!cast(Identifier)lhs;
		for(;;){
			if(auto idx=cast(IndexExp)lhs) lhs=idx.e;
			else if(auto sl=cast(SliceExp)lhs) lhs=sl.e;
			else break;
		}
		auto id=cast(Identifier)lhs;
		if(!id||id.meaning||id.id in opened) continue;
		auto probe=mk!Identifier(id.loc,id.id);
		auto decl=cast(VarDecl)sc.lookup(probe,false,true,Lookup.probing,null);
		if(!decl||decl.isConst||!decl.scope_||decl.scope_.getFunction() !is sc.getFunction()) continue;
		static if(language==silq) if(cast(ArrayTy)typeForDecl(decl)&&component&&e.subexpressions.any!((x){
			auto fe=cast(FieldExp)x;
			auto y=fe&&fe.f.name=="length"?cast(Identifier)fe.e:null;
			return y&&!y.meaning&&y.id==id.id;
		})){
			opened.insert(id.id);
			replacedArrays~=id.id;
		}
		if(e is opening||!cast(UnionTy)typeForDecl(decl)) continue; // (only once, also if it has an error)
		opened.insert(id.id);
		auto lhsId=new Identifier(id.id), rhsId=new Identifier(id.id);
		lhsId.loc=rhsId.loc=id.loc;
		if(sc.canForget(decl,true)) opens~=mk!AssignExp(id.loc,lhsId,rhsId);
		else{ // (the right-hand side consumes it, e.g., a qubit in a superposition)
			rhsId.moved=true;
			opens~=mk!DefineExp(id.loc,lhsId,rhsId);
		}
	}
	static if(language==silq) VarDecl declOf(Id name){ return cast(VarDecl)sc.lookup(mk!Identifier(e.loc,name),false,true,Lookup.probing,null); }
	static if(language==silq) void openArray(Id name,bool classical=false){
		auto decl=declOf(name);
		if(!decl||decl.isConst||decl.typeConstBlocker||!decl.scope_||decl.scope_.getFunction() !is sc.getFunction()) return;
		if(viewsArrayLength(cast(Parameter)decl.canonicalSource)) return; // (its uses have the type `τ^x.length` already)
		auto type=typeForDecl(decl);
		if(!type||type.isClassical()!=classical||!cast(ArrayTy)type&&!cast(UnionTy)type) return;
		auto lhsId=mk!Identifier(e.loc,name),rhsId=mk!Identifier(e.loc,name);
		rhsId.moved=true;
		auto de=mk!DefineExp(e.loc,lhsId,rhsId);
		de.exitOpening=classical; // (with the fact that the witness is the length, which relates it to the facts about the length, e.g., of `if y.length>1 { … }`, see `relateOpening`; for quantum arrays, the conditional opens them)
		opens~=de;
	}
	static if(language==silq) if(e !is opening){
		auto names=replacedArrays;
		if(auto de=cast(DefineExp)e) names~=constVectorsOfReversedCalls(de.e1,sc);
		foreach(name;names){ openArray(name); openArray(name,true); }
	}
	static if(language==silq) if(e !is opening&&(cast(DefineExp)e||cast(AAssignExp)e||cast(ReturnExp)e||cast(CallExp)e))
	{
		foreach(name;consumedWithLength(e,sc)) openArray(name);
		foreach(name;consumedWithLength(e,sc,true)) openArray(name,true); // (the type of the parameter mentions the length, which the witness replaces, e.g., in a loop, whose body does not open the classical arrays that it changes)
	}
	static if(language==silq) if(auto ite=cast(IteExp)e) if(!ite.cond.isSemFinal()&&!ite.opensArrays){
		ite.opensArrays=true; // (once, as the definition of a variable may be erroneous)
		bool quantum(Id name){
			auto decl=declOf(name),type=decl?typeForDecl(decl):null;
			return type&&!type.isClassical();
		}
		auto quantumCond=ite.cond.freeVars.any!(id=>quantum(id.id)&&!readsOnlyLength(ite.cond,id.id));
		foreach(name;loopChangedNames(ite.then,ite.othw).array.sort!((a,b)=>a.str<b.str)){
			if(quantumCond||ite.cond.freeVars.any!(id=>id.id==name)&&readsOnlyLength(ite.cond,name)) openArray(name); // (also where the condition reads the length, which its facts are about, e.g., for `if z.length>1 { (a,b):=split[1,z.length-1](z); z:=b~a; }`)
			if(quantumCond) openArray(name,true); // (the merge gives the variable a quantum type, which has to have a known length, e.g., `y` in `if q { y:=flip(y); }` with `y:!𝔹[]`)
		}
	}
	if(!opens.length) return null;
	auto r=new CompoundExp(opens.map!(open=>statementSemantic(open,sc,flags,resetConst)).array);
	r.loc=e.loc;
	opening=e;
	r.s~=statementSemantic(e,sc,flags,resetConst);
	foreach(x;r.s) propErr(x,r);
	r.type=r.s[$-1].type&&isEmpty(r.s[$-1].type)?r.s[$-1].type:unit; // (e.g., for a `return` statement)
	if(!r.isSemError()) r.setSemCompleted();
	return r;
}
static if(language==silq)
bool mentionedAfter(Declaration decl,Scope sc,bool redefined,Expression through=null){ // (`through`: a statement after which the scan goes on also if it does not continue, as the analysis checks the code after it; whether the code that can run after the start of the update under analysis mentions `decl`, other than as a variable that a definition defines, before a definition of its name: an over-approximation of its later uses, which the analysis has not seen yet, see `decayTypeMentions`; `redefined`: also by a definition of its name, which redefines it, as the decay does not consume it)
	auto ids=only(decl.name.id,decl.getId); // (the later statements are not analyzed yet, and the declaration may be renamed)
	bool named(Identifier y){ return ids.canFind(y.id)||y.meaning&&y.meaning.name&&ids.canFind(y.meaning.name.id); }
	void collect(Expression lhs,ref SetX!Identifier defined){
		while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
		if(auto lid=cast(Identifier)lhs) defined.insert(lid);
		else if(auto tpl=cast(TupleExp)lhs) foreach(y;tpl.e) collect(y,defined);
		else if(auto cat=cast(CatExp)lhs){ collect(cat.e1,defined); collect(cat.e2,defined); }
	}
	bool defines(Expression s){ // (whether the statement `s` defines a variable of the name)
		while(auto ce=cast(CompoundExp)s){
			if(ce.blscope_||!ce.s.length) break;
			s=ce.s[0];
		}
		auto de=cast(DefineExp)s;
		if(!de) return false;
		SetX!Identifier lhs;
		collect(de.e1,lhs);
		foreach(y;lhs) if(named(y)) return true;
		return false;
	}
	int scan(Expression e,scope bool delegate(Identifier) counts,bool after=false){ // (1: it mentions `decl`; -1: the code after it does not, as it defines a variable of its name, which that code mentions instead, or as it does not continue; 0: neither; `after`: `e` runs after the update)
		SetX!Identifier defined;
		foreach(x;e.subexpressions) if(auto de=cast(DefineExp)x) collect(de.e1,defined);
		SetX!Identifier shadowed; // (in a block of `e`, after the definition of a variable of the name at its top level, e.g., `x` in `measure(x)` for `repeat 2 { x:=vector(m+1,0:𝔹); s+=measure(x).length; }`)
		if(after) foreach(x;e.subexpressions) if(auto ce=cast(CompoundExp)x) foreach(i,s;ce.s){
			if(!defines(s)) continue;
			foreach(t;ce.s[i+1..$]) foreach(y;t.subexpressions) if(auto id=cast(Identifier)y) shadowed.insert(id);
			break;
		}
		foreach(x;e.subexpressions) if(auto y=cast(Identifier)x) if((redefined||y !in defined)&&y !in shadowed&&named(y)&&counts(y)) return 1;
		bool inClosure(Expression b){ // (the bodies of closures, which capture `decl`, e.g., `x` for `f:=λ(){ return x; };`)
			foreach(x;b.subexpressions){
				if(auto y=cast(Identifier)x) if(named(y)&&counts(y)) return true;
				auto fd=cast(FunctionDef)x;
				if(auto le=cast(LambdaExp)x) fd=le.fd;
				if(fd&&fd.body_&&x !is b&&inClosure(fd.body_)) return true;
			}
			return false;
		}
		foreach(x;e.subexpressions){
			auto fd=cast(FunctionDef)x;
			if(auto le=cast(LambdaExp)x) fd=le.fd;
			if(fd&&fd.body_&&inClosure(fd.body_)) return 1;
		}
		auto u=e;
		while(auto ce=cast(CompoundExp)u){ // (a statement with the forgets after it, see `ast.lastuse.canAddForget`)
			if(ce.blscope_||!ce.s.length) break;
			u=ce.s[0];
		}
		if((definitelyReturns(e)||isFalseAssert(u))&&e !is through||!redefined&&defines(u)) return -1;
		return 0;
	}
	bool nextIteration(Expression loop,bool fromReset){ // (whether the rest of the iteration of the loop and the next one mention `decl`, before they define its name again at the top level or do not continue, as the later iterations mention their own variables of that name, e.g., `y` for `y:=dup(x)` in the body)
		while(auto ce=cast(CompoundExp)loop){
			if(ce.blscope_||!ce.s.length) break;
			loop=ce.s[0];
		}
		Expression[] parts;
		if(auto we=cast(WhileExp)loop) parts=we.cond~we.bdy.s;
		else if(auto fe=cast(ForExp)loop) parts=fe.bdy.s;
		else if(auto re=cast(RepeatExp)loop) parts=re.bdy.s;
		else if(auto dw=cast(DoWhileExp)loop){
			Expression[] rs;
			if(dw.reset) rs=dw.reset.s;
			parts=fromReset?dw.bdy.s~dw.cond~rs:dw.cond~rs~dw.bdy.s;
		}else return scan(loop,y=>true)>0;
		foreach(x;parts) if(auto r=scan(x,y=>true,true)) return r>0;
		return false;
	}
	CompoundExp inner=null; // (the block of the statements that the scan has seen, which the statement under analysis in the current scope contains)
	Scope[] passed; // (the scopes between them, e.g., of the branch of a conditional expression)
	for(Scope s=sc;s;s=s.parentScope()){
		foreach_reverse(p;s.positions){
			bool within(CompoundExp b){ return b&&(b is inner||b.blscope_&&passed.canFind(b.blscope_)); }
			bool kind(bool delegate(BlockScope) dg){ return passed.any!((t){ auto bs=cast(BlockScope)t; return bs&&dg(bs); }); }
			if(inner&&kind(bs=>bs.isLoopBody||bs.isLoopEntry||bs.isLoopReset||bs.isDoWhileBody)){ // (the later iterations of a loop around it)
				if(nextIteration(p[0].s[p[1]],kind(bs=>bs.isLoopReset))) return true;
				if(definitelyReturns(p[0].s[p[1]])) return false;
			}else{
				auto all=!inner; // (the update itself)
				SetX!Identifier skipped; // (the other branch of a conditional around it)
				if(inner) foreach(x;p[0].s[p[1]].subexpressions){
					if(auto we=cast(WithExp)x) if(within(we.trans)||within(we.bdy)) all=true; // (the inverse of the transformation runs after the body)
					if(auto ite=cast(IteExp)x) if(ite.othw) foreach(b;only(q(ite.then,ite.othw),q(ite.othw,ite.then))) if(within(b[0])) foreach(y;b[1].subexpressions) if(auto id=cast(Identifier)y) skipped.insert(id);
				}
				if(auto r=scan(p[0].s[p[1]],y=>all||!y.isSemCompleted()&&!y.isSemError()&&y !in skipped)) return r>0; // (otherwise, the parts that the analysis has seen ran before the update)
			}
			foreach(x;p[0].s[p[1]+1..$]) if(auto r=scan(x,y=>true,true)) return r>0;
			inner=p[0];
			passed=[];
		}
		if(cast(FunctionScope)s) break;
		passed~=s;
	}
	return false;
}
static if(language==silq)
Expression[] forgetsBeforeLoopRedefinition(Expression e,Scope sc,ref StmFlags flags,bool resetConst){ // (before a definition in the body of a loop of a variable from outside the loop that the body does not use before it: in the analysis of the later iterations, the version at the start of the iteration is forgotten by a synthesized `forget` where it merges the version before the loop that the definition forgets after its last use with those of the earlier iterations, see `Scope.keptAtLoopEntry`, e.g., `x` for `repeat 2 { x:=vector(m+1,0:𝔹); s+=measure(x).length; }` after `do{ x:=vector(m,1:𝔹); w:=measure(x); j+=1; }while j<2;`: the analyzed `forget` statements)
	auto de=cast(DefineExp)e;
	if(!de) return [];
	Identifier[] targets;
	void collect(Expression lhs){
		while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
		if(auto id=cast(Identifier)lhs) targets~=id;
		else if(auto tpl=cast(TupleExp)lhs) foreach(y;tpl.e) collect(y);
	}
	collect(de.e1);
	Expression[] r;
	foreach(id;targets){
		auto probe=mk!Identifier(id.loc,id.id);
		auto decl=cast(VarDecl)sc.lookup(probe,false,true,Lookup.probing,null);
		if(!decl||!decl.vtype||decl.vtype.isClassical()||sc.lastUses.canRedefine(decl)||!sc.keptAtLoopEntry(decl)||!sc.dependencyTracked(decl)||!sc.canForget(decl,true)) continue;
		auto fe=mk!ForgetExp(id.loc,mk!Identifier(id.loc,id.id),null);
		r~=statementSemantic(fe,sc,flags,resetConst);
	}
	return r;
}
Identifier[] updatedVariables(Expression lhs){ // (of a definition or an assignment, e.g., also `t` for `t[0]=5`)
	while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
	for(;;){
		if(auto ie=cast(IndexExp)lhs) lhs=ie.e;
		else if(auto se=cast(SliceExp)lhs) lhs=se.e;
		else break;
	}
	if(auto id=cast(Identifier)lhs) return [id];
	Identifier[] r;
	if(auto tpl=cast(TupleExp)lhs) foreach(x;tpl.e) r~=updatedVariables(x);
	return r;
}
static if(language==silq)
Expression weakenUpdated(Expression lhs,Expression rhs,size_t typeConstBlocks,bool assigned,ExpSemContext context){ // (the value of a definition or of an assignment whose type mentions variables that the statement updates, whose names their new versions take, e.g., `v` for `v=v[0..v.length sub 1]`, gets the union over their old values, as the types of the other variables that mention them do, see `decayTypeMentions`; `typeConstBlocks`: before the analysis of the value, whose expressions only block the variables that its type mentions)
	auto sc=context.sc;
	if(rhs.isSemError()||!rhs.type) return rhs;
	bool closed=true;
	foreach(id;rhs.type.freeIdentifiers){ closed=false; break; }
	if(closed) return rhs;
	bool mentioned(Declaration decl){ return rhs.type.freeIdentifiers.any!(id=>id.meaning&&(id.meaning is decl||id.meaning.canonicalSource is decl.canonicalSource)); }
	Declaration[] updated;
	foreach(id;updatedVariables(lhs)){
		auto meaning=id.meaning;
		if(!meaning){
			auto probe=mk!Identifier(id.loc,id.id);
			meaning=sc.lookup(probe,false,true,Lookup.probing,null);
		}
		auto decl=cast(VarDecl)meaning;
		if(!decl||!decl.scope_||decl.isConst||!mentioned(decl)) continue;
		if(!assigned&&decl.scope_.getFunction() !is sc.getFunction()){ // (a definition in a closure of a variable of the name of a capture, see `decayDependents`)
			auto fd=sc.getFunction();
			if(!fd||!decl.name||decl.name.id !in fd.consumingCaptures) continue;
		}
		updated~=decl;
	}
	foreach(crepl;sc.localComponentReplacements()) // (the temporaries of the components that the statement replaces, e.g., of `t[0]` for `t[0]~=vector(t[0].length,1)`)
		if(crepl.name) if(auto decl=cast(VarDecl)sc.rnsymtab.get(crepl.name,null)) if(mentioned(decl)) updated~=decl;
	if(!updated.length) return rhs;
	bool isUpdated(Declaration d){ return updated.any!(u=>d is u||d.canonicalSource is u.canonicalSource); }
	auto vt=cast(VectorTy)rhs.type;
	auto weak=vt&&!vt.next.freeIdentifiers.any!(id=>id.meaning&&isUpdated(id.meaning))?arrayTy(vt.next):eliminateVariables(rhs.type,&isUpdated,&isUpdated); // (a single vector gets its own length as the witness)
	if(!weak||weak.freeIdentifiers.any!(id=>id.meaning&&isUpdated(id.meaning))){
		foreach(decl;updated) typeConstBlockDecl(decl,rhs,sc);
		return rhs;
	}
	sc.filterTypeConstBlocks(typeConstBlocks,(Declaration d)=>!isUpdated(d));
	auto r=mk!TypeAnnotationExp(rhs.loc,rhs,weak,TypeAnnotationType.annotation);
	r.weakening=true;
	return expressionSemantic(r,context);
}
Expression[] decayTypeMentions(Expression e,Scope sc,ref StmFlags flags,bool resetConst){ // (before a statement that updates or moves a classical variable that the types of live variables mention, e.g., `n=3` or `m:=move(n)` for `x:!ℕ^n`, those types decay into the unions over the variable that they are members of, which keep its old value as their witness, by the definition `(x,…):=(x,…):⋃[n:!ℕ]. …`, which opens them, see `openUnions`: the analyzed definitions)
	Identifier[] targets;
	if(auto de=cast(DefineExp)e) targets=updatedVariables(de.e1);
	else if(auto ae=cast(AAssignExp)e) targets=updatedVariables(ae.e1);
	else if(auto fe=cast(ForgetExp)e) targets=updatedVariables(fe.var);
	else if(auto we=cast(WithExp)e) if(we.isIndices) foreach(s;we.trans.s) if(auto de=cast(DefineExp)s) targets~=updatedVariables(de.e2); // (a copy of an analyzed replacement of components, e.g., of `t[1]=5`, whose aggregates it updates, e.g., in a loop body that `--remove-loops` lowers, see `lowerIndexReplacement`)
	auto assigned=!!cast(AAssignExp)e||!!cast(WithExp)e; // (an assignment consumes the variable also where it is a capture, see `Scope.addCapture`)
	Expression[] r;
	foreach(id;targets){
		if(id.meaning) continue;
		auto probe=mk!Identifier(id.loc,id.id);
		if(auto decl=cast(VarDecl)sc.lookup(probe,false,true,Lookup.probing,null))
			r~=decayDependents(decl,id.loc,sc,flags,resetConst,assigned);
	}
	foreach(id;movedVariables(e)~closureUpdates(e)){ // (the closures of the statement consume the variables from outside that they update by capturing them, see `Scope.addCapture`)
		auto probe=mk!Identifier(id.loc,id.id);
		if(auto decl=cast(VarDecl)sc.lookup(probe,false,true,Lookup.probing,null))
			r~=decayDependents(decl,id.loc,sc,flags,resetConst,true);
	}
	return r;
}
Expression[] decayDependents(VarDecl decl,Location loc,Scope sc,ref StmFlags flags,bool resetConst,bool assigned=false){ // (the decays for an update of `decl` at `loc`, see `decayTypeMentions`; `assigned`: by an assignment)
	static if(language==silq) auto isConst=sc.isConst(decl);
	else auto isConst=sc.isConst(decl)&&!sc.canRecompute(decl); // (the reads of a condition last until the end of its statement, but they do not keep the update in a branch from consuming the variable, see `isNonConstDecl`)
	if(decl.isConst||decl.typeConstBlocker||!isPackable(decl)||isUnionWitness(decl)||!decl.scope_||isConst||!typeConstBlocked(decl,sc)) return [];
	auto captured=decl.scope_.getFunction() !is sc.getFunction(); // (a variable of an enclosing function that the closure updates, which captures it by that: the closure's own variables decay here, those of the enclosing function before the statement that contains the closure, see `closureUpdates`)
	if(captured&&!assigned){ // (not a definition of a variable of its name that does not consume it, see `Scope.checkCaptureRedefinition`)
		static if(language==silq){
			auto fd=sc.getFunction();
			if(!fd||!decl.name||decl.name.id !in fd.consumingCaptures) return [];
		}else return [];
	}
	auto dependents=liveTypeDependents(decl,sc);
	if(!dependents.length) return [];
	Expression[] types;
	bool visible(Declaration d){ // (the current version, not one of an enclosing scope that this one consumed, e.g., in the body of a loop; by its name, which a lowered loop renames, see `Scope.rename`)
		auto probe=mk!Identifier(loc,d.name.id);
		return sc.lookup(probe,false,true,Lookup.probing,null) is d;
	}
	Declaration[] decaying; // (a quantum one only where the code after the update mentions it or where it cannot be forgotten at its last use: otherwise, it is forgotten early there, which is the same uncomputation, see `Scope.tryUncomputeTypeDependents`)
	foreach(d;dependents){
		auto vd=cast(VarDecl)d;
		auto fd=cast(FunctionDef)d; // (a local function, whose decay defines a variable of its name that holds its value, as `f:=f` would, e.g., `f` for `n=3` after `def f(x:𝔹^n)⇒0;`)
		auto type=vd||fd?typeForDecl(d):null;
		if(captured&&(vd||fd)&&d.scope_&&d.scope_.getFunction() !is sc.getFunction()) continue;
		static if(language==silq) if(type&&!type.isClassical()&&!mentionedAfter(d,sc,!sc.lastUses.canRedefine(d))&&!sc.allowMerge&&sc.lastUses.canForget(d,true,false)) continue; // (a definition of its name after the update redefines it, unless it can cancel the last use, see `Scope.tryPrepareRedefine`)
		if(!type||d is decl||d.isConst||vd&&vd.isTemporary||!d.scope_||d.scope_.getFunction() !is sc.getFunction()||!visible(d)||sc.isConst(d)||typeConstBlocked(d,sc)||unfoldTypeVariables(type) !is type) return []; // (not a temporary, e.g., the rest of the container of a `for` loop, whose elements keep their type)
		types~=type;
		decaying~=d;
	}
	if(!decaying.length) return [];
	bool sameValue(Declaration d){ return d is decl||d.canonicalSource is decl.canonicalSource; } // (the versions of the variable, e.g., the one before a block of the removal of loops that consumes it on a path that returns)
	auto packed=eliminateVariables(types.length==1?types[0]:tupleTy(types),&sameValue,&sameValue);
	if(!packed||packed.freeIdentifiers.any!(x=>x.meaning&&sameValue(x.meaning))) return [];
	Expression variables(){
		Expression[] ids;
		foreach(d;decaying){
			auto x=mk!Identifier(loc,d.name.id);
			ids~=x;
		}
		if(ids.length==1) return ids[0];
		auto tpl=mk!TupleExp(loc,ids);
		return tpl;
	}
	auto rhs=mk!TypeAnnotationExp(loc,variables(),packed,TypeAnnotationType.annotation);
	auto decay=mk!DefineExp(loc,variables(),rhs);
	decay.decay=true;
	decay.decayOf=decl.name.id;
	auto r=statementSemantic(decay,sc,flags,resetConst);
	if(decay.witnesses.length==1) decay.witnesses[0].knownValue=currentValue(decl,loc,sc); // (the old value, e.g., `32` for `x:!int[n]` after `n:=32`)
	return [r];
}
Identifier[] movedVariables(Expression e){ // (the variables that the statement `e` consumes by `move`, also in the branches of `if` expressions, but not those of its closures or of the statements nested in it, which are analyzed on their own)
	Identifier[] r;
	void scan(Expression x){
		if(!x||cast(FunctionDef)x||cast(LambdaExp)x) return;
		if(auto ite=cast(IteExp)x){
			if(x is e) return scan(ite.cond);
			foreach(b;only(ite.then,ite.othw)) if(b&&b.s.length==1) scan(b.s[0]);
			return scan(ite.cond);
		}
		if(cast(CompoundExp)x||cast(WhileExp)x||cast(ForExp)x||cast(RepeatExp)x||cast(DoWhileExp)x||cast(WithExp)x) return;
		if(auto ce=cast(CallExp)x) if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") if(auto id=cast(Identifier)ce.arg) r~=id;
		foreach(c;x.components) scan(c);
	}
	scan(e);
	return r;
}
Identifier[] closureUpdates(Expression e){ // (the variables from outside that the closures in the statement `e` update, as far as their code shows, which the closures consume by capturing them, see `Scope.addCapture` and `Scope.checkCaptureRedefinition`: assignments, definitions after uses, `move`; not those of the statements nested in `e`, which are analyzed on their own)
	Identifier[] updates(FunctionDef fd){
		Identifier[] u;
		if(!fd||!fd.body_) return u;
		SetX!Id bound,mentioned;
		foreach(p;fd.params) if(p.name) bound.insert(p.name.id);
		void target(Expression lhs,bool definition){
			while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
			bool component=false;
			for(;;){
				Expression next=null;
				if(auto ie=cast(IndexExp)lhs) next=ie.e;
				else if(auto se=cast(SliceExp)lhs) next=se.e;
				if(!next) break;
				foreach(y;lhs.subexpressions) if(auto yid=cast(Identifier)y) if(yid !is next&&yid.id !in bound) mentioned.insert(yid.id);
				lhs=next;
				component=true;
			}
			if(auto id=cast(Identifier)lhs){
				if(id.id !in bound&&(!definition||component||id.id in mentioned)) u~=id;
				if(definition&&!component) bound.insert(id.id);
			}else if(auto tpl=cast(TupleExp)lhs) foreach(x;tpl.e) target(x,definition);
		}
		void visit(Expression x){
			if(!x) return;
			auto nfd=cast(FunctionDef)x;
			if(auto le=cast(LambdaExp)x) nfd=le.fd;
			if(nfd){
				foreach(id;updates(nfd)) if(id.id !in bound) u~=id;
				if(!cast(LambdaExp)x&&nfd.name) bound.insert(nfd.name.id);
				return;
			}
			if(auto de=cast(DefineExp)x){ visit(de.e2); target(de.e1,true); return; }
			if(auto ae=cast(AAssignExp)x){ visit(ae.e2); target(ae.e1,false); return; }
			if(auto we=cast(WithExp)x) if(we.isIndices) foreach(st;we.trans.s) if(auto de=cast(DefineExp)st) if(auto id=getIdFromComponent(unwrap(de.e2))) if(id.id !in bound) u~=id; // (the analyzed definition of an update of a component, e.g., `with { __tmp := t[0]; } do { __tmp +← 1; }` for `t[0]+=1`, whose inverse transformation writes it back, e.g., in a copy of a closure that a lowered loop makes from the analyzed definition, see `ast.looplowering.copyChangedCaptures`)
			if(auto id=cast(Identifier)x){ if(id.id !in bound) mentioned.insert(id.id); return; }
			if(auto ce=cast(CallExp)x) if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") if(auto a=cast(Identifier)ce.arg) if(a.id !in bound) u~=a;
			foreach(c;x.components) visit(c);
		}
		visit(fd.body_);
		return u;
	}
	Identifier[] r;
	void scan(Expression x){
		auto fd=cast(FunctionDef)x;
		if(auto le=cast(LambdaExp)x) fd=le.fd;
		if(fd){ r~=updates(fd); return; }
		if(cast(CompoundExp)x||cast(IteExp)x||cast(WhileExp)x||cast(ForExp)x||cast(RepeatExp)x||cast(DoWhileExp)x||cast(WithExp)x) return; // (their statements are analyzed on their own)
		foreach(c;x.components) scan(c);
	}
	scan(e);
	return r;
}
bool mergeBranches(IteExp ite,Scope sc,bool quantumControl){ // (with the names of the witnesses of the merge of the analysis that this one is a copy of, see `Scope.mergeWitnesses`)
	foreach(b;only(ite.then,ite.othw)) if(b) if(auto bs=cast(BlockScope)b.blscope_){
		bs.mergeWitnessNames=ite.mergeWitnessNames;
		bs.mergeWitnessVars=ite.mergeWitnessVars;
	}
	auto r=sc.merge(quantumControl,ite.then.blscope_,ite.othw.blscope_);
	foreach(b;only(ite.then,ite.othw)) if(b) if(auto bs=cast(BlockScope)b.blscope_) if(bs.mergeWitnesses.length){
		ite.mergeWitnessNames=bs.mergeWitnesses.map!(w=>w[0].getId).array;
		ite.mergeWitnessVars=bs.mergeWitnessOf;
		break;
	}
	return r;
}
Expression lowerNondeterministicType(DefineExp be){ // (`w:=e; t:=uint[w];` for `t:=uint[e]` if `e` is not deterministic: the type variable stands for the type of its own evaluation of `e`, through which the analysis looks, while another evaluation of `uint[e]` can give another type, see `definitionValue`)
	auto lhs=be.e1;
	while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
	auto id=cast(Identifier)lhs;
	if(!id||!id.meaning||!be.e2.isSemCompleted()||be.e2.isDeterministic()||!isTypeConstruction(be.e2)) return null;
	Expression[] rest;
	Location[] locs;
	auto parts=typeWitnesses(be.e2,rest,locs);
	if(!parts.length||parts.any!(p=>!p.type||!p.type.isClassical())) return null;
	SetX!Declaration consumed; // (the parts are evaluated first: not if the rest reads a variable that they consume)
	foreach(p;parts) foreach(x;p.freeIdentifiers) if(x.meaning&&!x.constLookup&&!x.implicitDup) consumed.insert(x.meaning);
	foreach(e;rest) foreach(x;e.freeIdentifiers) if(x.meaning&&x.meaning in consumed) return null;
	IdMapSX!(Expression,Id) names;
	Expression[] r;
	foreach(i,p;parts){
		auto tmp=temporaryIdentifier(locs[i]);
		names[p]=tmp.id;
		auto init=reevaluationCopy(p);
		init.loc=locs[i];
		auto def=mk!DefineExp(locs[i],tmp,init);
		r~=def;
	}
	auto rhs=reevaluationCopy(be.e2,(Expression x){
		if(x !in names) return cast(Expression)null;
		auto nid=mk!Identifier(x.loc,names[x]);
		return cast(Expression)nid;
	});
	auto def=mk!DefineExp(be.loc,be.e1.copy(),rhs);
	r~=def;
	auto ce=mk!CompoundExp(be.loc,r);
	return ce;
}

Expression statementSemanticImpl(IteExp ite,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq) auto condConstContext=sc.saveConst();
	decideNeverTaken(ite);
	if(ite.filter){
		ite.cond=conditionSemantic!false(ite,ite.cond,sc,InType.no);
		static if(language==silq) if(ite.isSemError()||ite.cond.isSemError()){
			if(ite.cond.type&&!ite.cond.isSemError()&&isSubtype(ite.cond.type,Bool(false))) sc.note("the filter of a vector comprehension determines the length of the vector, which is classical",ite.cond.loc);
			sc.resetConst(condConstContext,ite.cond,true,false);
			auto r=statementSemantic(ite.then,sc,flags,resetConst); // (error recovery: as without the filter, which the elements may consume)
			r.setSemForceError();
			return r;
		}
	}else ite.cond=conditionSemantic!true(ite,ite.cond,sc,InType.no);
	static if(language==silq){
		auto quantumControl=ite.cond.type&&!ite.cond.type.isClassical();
		auto restriction_=quantumControl||flags&StmFlags.quantumReturn?Annotation.mfree:Annotation.none;
	}else{
		enum quantumControl=false;
		enum restriction_=Annotation.none;
	}
	static if(language==silq) SetX!Id outerNames;
	SetX!Id writtenNames,forgottenNames;
	CompoundExp skipped=null;
	if(!quantumControl) skipped=skipNeverTaken(ite,sc,writtenNames,forgottenNames);
	static if(language==silq) if(skipped) for(Scope osc=sc;osc&&!cast(TopScope)osc;osc=osc.parentScope())
		foreach(d;osc.rnsymtab.liveValues()) if(d.name) outerNames.insert(d.name.id);
	// initialize scopes, to allow captures to be inserted
	auto restrictionCause=RestrictionCause(quantumControl?ite:null);
	if(!ite.then.blscope_) ite.then.blscope_=new BlockScope(sc,restriction_,restrictionCause);
	if(!ite.othw){
		ite.othw=New!CompoundExp((Expression[]).init);
		ite.othw.loc=ite.loc;
	}
	if(!ite.othw.blscope_) ite.othw.blscope_=new BlockScope(sc,restriction_,restrictionCause);
	if(auto never=ite.neverTaken==1?ite.then:ite.neverTaken==2?ite.othw:null) if(never.s.length&&!isFalseAssert(never.s[0])){ // (the statements of the branch that a literal condition never takes do not run: it aborts before them, see `Scope.inUnreachableCode`; an empty one stays as it is, e.g., the `else` branch of `if true { … }`)
		auto no=LiteralExp.makeBoolean(false);
		no.loc=never.loc;
		auto abort=mk!AssertExp(never.loc,no);
		never.s=abort~never.s;
	}
	ite.then.blscope_.isBranch=ite.othw.blscope_.isBranch=true;
	ite.then.blscope_.conditional=ite.othw.blscope_.conditional=ite;
	foreach(i,b;[ite.then,ite.othw]) b.blscope_.facts=quantumControl?null:branchFacts(ite,!i,sc); // (see `BlockScope.facts`)
	if(!quantumControl) ite.conditionalVariables=conditionalVariables(ite.cond,sc);
	auto continued=insideDoWhileBody(sc)?null:continuedBranch(ite); // (also in a loop body, where `--remove-loops` puts the code after the conditional into the other branch, see `guard` in `erpLoopExplicit`, or lowers the loop to a function whose body continues it; not yet in the body of a `do`-`while` loop, where the versions that the code after the conditional continues reach the merge after the condition, which does not keep their dependencies, e.g., `t` for `do { t:=dup(x); if k==0 { return x; } c+=1; } while c<3;`, TODO)
	static if(language==silq) if(!continued&&!quantumControl&&!sc.quantumControlled&&insideLoopBody(sc)&&!insideDoWhileBody(sc)&&sc.returnInBodyBlocks()) foreach(i,b;[ite.then,ite.othw]){ // (as if the branch returned, e.g., for `if k { assert(false); } else { if l { return x; } }`: `--remove-loops` puts the code after the conditional into the other branch, see `returningBranch` in `erpLoopExplicit`)
		auto o=i?ite.then:ite.othw;
		if(containsReturn(o)&&!containsReturn(b)&&definitelyReturns(b)&&returnsOnEveryPath(b,true)&&!definitelyReturns(o)){ continued=o; break; }
	}
	auto bothReturn=only(ite.then,ite.othw).all!(b=>definitelyReturns(b)&&returnsOnEveryPath(b)); // (the code generator interleaves their statements as for branches that do not return, and merges their results; in a loop body, `--remove-loops` rewrites the returns, see `erpLoopExplicit`, and the branches do not return)
	ite.then.blscope_.returningConditional=ite.othw.blscope_.returningConditional=insideLoopBody(sc)&&!continued&&!bothReturn&&(containsReturn(ite.then)||containsReturn(ite.othw)); // (in a loop body, `--remove-loops` rewrites the returns, and guards the code after the conditional by another conditional, see `erpLoopExplicit`, unless it continues the other branch)
	ite.then.blscope_.loweredReturns=ite.othw.blscope_.loweredReturns=ite.then.blscope_.returningConditional&&!insideDoWhileBody(sc); // (`erpLoopExplicit` does not rewrite `do`-`while` loops whose body returns)
	foreach(branch;only(ite.then,ite.othw)) branch.blscope_.returnsOnSomePath=containsReturn(branch);
	if(continued) (continued is ite.then?ite.othw:ite.then).blscope_.returningBeforeContinuation=true;
	static if(language==silq){
		foreach(b;only(ite.then,ite.othw)) b.blscope_.abortsOnEveryPath=b.blscope_.abortsInLoop=b.blscope_.returnsBeforeContinuation=false; // (of an earlier analysis)
		if(continued&&!quantumControl&&!sc.quantumControlled) (continued is ite.then?ite.othw:ite.then).blscope_.returnsBeforeContinuation=true; // (not under quantum control, where the code generator merges the paths that return with the others)
		if(!continued&&!quantumControl&&!insideDoWhileBody(sc)&&sc.returnInBodyBlocks()) foreach(i,b;[ite.then,ite.othw]){ // (as below, before the analysis of the branches, for a branch that aborts by `assert(false)` on every path, see `BlockScope.abortsOnEveryPath`; also under quantum control, without returns, see `Scope.passesThrough`; also where the other branch returns or aborts on every path as well, so that no path reaches the code after the conditional: its consumptions do not change the dependencies in the other branch either)
			auto o=i?ite.then:ite.othw;
			if(containsReturn(b)||!returnsOnEveryPath(b,true)||containsReturn(o)&&(insideLoopBody(sc)||sc.quantumControlled)) continue;
			b.blscope_.abortsOnEveryPath=true;
			b.blscope_.abortsInLoop=insideLoopBody(sc);
			break;
		}
	}
	auto dep=ite.cond.getDependency(sc);
	static if(language==silq){
		auto condDependencies=quantumControl?conditionDependencies(ite.cond,sc):MapX!(Declaration,Dependency).init;
		Dependency guardDeps;
		bool trackGuard=quantumControl&&sc.dummyWitnessActive&&!cast(Identifier)unwrap(ite.cond);
		if(trackGuard) guardDeps=sc.expandDependency(dep);
	}
	StmFlags thenFlags,othwFlags;
	ite.then=controlledCompoundExpSemantic(ite.then,sc,thenFlags,ite.cond,dep,restriction_,restrictionCause);
	ite.othw=controlledCompoundExpSemantic(ite.othw,sc,othwFlags,ite.cond,dep,restriction_,restrictionCause);
	auto nestedFlags=thenFlags|othwFlags;
	auto continuingFlags=(definitelyReturns(ite.then)?StmFlags.none:thenFlags)|(definitelyReturns(ite.othw)?StmFlags.none:othwFlags); // (of the branches whose paths may reach the code after the conditional: the returns of a branch that returns or aborts on every path do not leave that code under quantum control, e.g., for `if k { if q { return a; } else { return b; } }`, nor those of a quantum-controlled conditional whose branches both do)
	if(nestedFlags!=StmFlags.none) flags|=quantumControl&&!(definitelyReturns(ite.then)&&definitelyReturns(ite.othw))?StmFlags.quantumReturn:StmFlags.classicalReturn;
	if(continuingFlags&StmFlags.quantumReturn) flags|=StmFlags.quantumReturn;
	static assert(StmFlags.max==StmFlags.quantumReturn);
	propErr(ite.cond,ite);
	propErr(ite.then,ite);
	propErr(ite.othw,ite);
	static if(language==silq) if(skipped&&!ite.isSemError()){
		auto other=skipped is ite.then?ite.othw:ite.then;
		if(!definitelyReturns(other)) forgetBranchLocals(other,outerNames,writtenNames,forgottenNames,skipped is ite.then?othwFlags:thenFlags);
	}
	static if(language==silq){
		auto bothDiverge=definitelyReturns(ite.then)&&definitelyReturns(ite.othw);
		AbortingBranchEnd[] abortEnds;
		if(!continued&&!quantumControl&&!sc.quantumControlled&&!insideDoWhileBody(sc)&&sc.returnInBodyBlocks()) foreach(i,b;[ite.then,ite.othw]){ // (a branch that aborts on every path, as one that returns, see `continuedBranch`: the code after the conditional continues the other one where a `return` could end the function; decided after the analysis of the branches, which decides whether they abort, e.g., a call of a function whose return type is `⊥`)
			auto o=i?ite.then:ite.othw;
			if(!definitelyReturns(b)||containsReturn(b)||definitelyReturns(o)||containsReturn(o)&&insideLoopBody(sc)) continue; // (also if the other one returns on some paths, which the code generator continues as well, see `continuesPartially`; not in a loop body, where `--remove-loops` guards the code after the conditional instead, see `returningConditional`)
			continued=o;
			b.blscope_.returningBeforeContinuation=true;
			break;
		}
	}
	foreach(branch;only(ite.then,ite.othw)){
		if(definitelyReturns(branch)){
			branch.blscope_.returns=returnsOnEveryPath(branch);
			static if(language==silq) if(bothDiverge) if(auto end=abortingBranchEnd(branch)) abortEnds~=end;
			branch.blscope_.closeUnreachable(sc,null,mentionsOf(branch),branch.blscope_.returningBeforeContinuation&&!containsReturn(branch));
		}
	}
	auto condAborts=ite.cond.type&&isEmpty(ite.cond.type);
	auto diverges=condAborts||definitelyReturns(ite.then)&&definitelyReturns(ite.othw);
	if(mergeBranches(ite,sc,quantumControl)){
		explainUnconsumed(ite,sc);
		ite.setSemError();
	}
	if(!quantumControl&&!diverges&&!ite.then.blscope_.returningConditional){ // (the code after the conditional continues the branch that does not diverge, unless `--remove-loops` guards it by another conditional, see `BlockScope.returningConditional`)
		auto thenDiverges=definitelyReturns(ite.then);
		if(thenDiverges!=definitelyReturns(ite.othw)) if(auto bs=cast(BlockScope)sc) bs.facts~=conditionFacts(ite.cond,!thenDiverges);
	}
	static if(language==silq) if(abortEnds.length) continueAbortingBranches(ite,sc,abortEnds);
	static if(language==silq){
		imported!"ast.lastuse".queueBranchOrder(sc,[ite.then.blscope_,ite.othw.blscope_]);
		if(continued&&imported!"ast.lastuse".LastUse.interleavable(continued.blscope_)) if(auto nsc=cast(NestedScope)sc) nsc.addContinuedBranch(continued.blscope_);
	}
	static if(language==silq) Identifier[] condForgetUses;
	static if(language==silq) SetX!Declaration condKept;
	static if(language==silq) auto derivesAgain=quantumControl&&!diverges&&!ite.isSemError()&&sc.componentConstBlockRedefined(condConstContext)&&sc.derivesConditionAgain(condConstContext,ite.cond,condKept,condDependencies);
	static if(language==silq) ite.condForget=null,ite.condKept=[],ite.condKeptReads=[]; // (of an earlier analysis)
	static if(language==silq) if(!derivesAgain&&condKept.length&&insideLoopBody(sc)){ // (the branches may change what the condition reads, so it is not evaluated again after them, but the analysis of the function of the loop of `--remove-loops`, which can know more about the indices, may evaluate it again: its classical variables stay available until then)
		SetX!Declaration seen;
		foreach(id;ite.cond.freeIdentifiers){
			auto meaning=id.meaning&&!id.meaning.isToplevelDeclaration()?sc.peekSymtab(id.meaning.getId,true):null;
			if(!meaning||meaning in seen||cast(DeadDecl)meaning||meaning.isSemError()||meaning.canonicalSource !is id.meaning.canonicalSource) continue;
			auto type=typeForDecl(meaning);
			if(!type||!type.isClassical()) continue;
			seen.insert(meaning);
			auto nid=mk!Identifier(id.loc,id.name);
			nid.meaning=meaning;
			nid.scope_=sc;
			nid.type=nid.typeFromMeaning;
			nid.constLookup=true;
			nid.setSemCompleted();
			condForgetUses~=nid;
		}
	}
	static if(language==silq) // TODO: can we avoid doing this?
	if(derivesAgain){
		Expression[] nondeterministic;
		collectNondeterministicSubexpressions(ite.cond,nondeterministic);
		IdMapSX!(Expression,bool) sharedNodes;
		foreach(e;nondeterministic) sharedNodes[e]=true;
		SetX!Declaration keptAs; // (those of `condKept` whose reads in `condForget` mention the new version, whose value the code generator replaces: the ones that a function in the condition captures)
		keepConditionReads(ite,sc,condKept,sharedNodes,keptAs);
		void reanalyzeCondForget(){
			Expression.CopyArgs cargs;
			cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
				if(e in sharedNodes) return e;
				if(auto id=cast(Identifier)e) if(id.meaning&&id.meaning in condKept&&id.meaning !in keptAs) return keptRead(id);
				return null;
			};
			auto condForget=ite.cond.copy(cargs);
			condForget=expressionSemantic(condForget,expSemContext(sc,ConstResult.yes,InType.no));
			sc.clearConsumed();
			if(condForget.isSemError()) sc.note("the condition is evaluated again after the branches to uncompute it",ite.cond.loc);
			propErr(condForget,ite);
			ite.condForget=condForget;
		}
		if(ite.isSemError()){} // (see `keepConditionReads`)
		else if(hasLocalScope(ite.cond)){ // (local declarations and scopes, e.g., of a `let` expression or a lambda, cannot be shared with the entry condition)
			reanalyzeCondForget();
		}else{
			bool reanalyze=false;
			Expression.CopyArgs cargs={preserveSemantic:true};
			cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
				// nondeterministic subexpressions are shared with the entry condition;
				// hqir.d reuses the values recorded at entry instead of re-evaluating them
				if(e in sharedNodes) return e;
				if(auto id=cast(Identifier)e){
					if(!id.meaning||id.meaning.isToplevelDeclaration()) return null;
					if(id.meaning in condKept) return keptRead(id);
					if(auto meaning=sc.peekSymtab(id.meaning.getId,true)){
						if(cast(DeadDecl)meaning){ // (e.g., consumed within the branches)
							reanalyze=true;
							return null;
						}
						if(typeForDecl(meaning)!=typeForDecl(id.meaning)) reanalyze=true;
						auto nid=mk!Identifier(id.loc,id.name);
						nid.meaning=meaning;
						nid.scope_=sc;
						nid.type=nid.typeFromMeaning;
						nid.constLookup=id.constLookup;
						nid.implicitDup=id.implicitDup;
						nid.setSemCompleted();
						condForgetUses~=nid;
						return nid;
					}
				}
				return null;
			};
			ite.condForget=ite.cond.copy(cargs);
			if(reanalyze){ // (e.g., the branches made a component of a borrowed aggregate quantum, so types within the copy would be stale)
				condForgetUses=[];
				reanalyzeCondForget();
			}
		}
	}
	static if(language==silq) if(trackGuard&&!guardDeps.isTop){
		foreach(decl;guardDeps.dependencies){
			if(sc.rnsymtab.get(decl.getId,null) !is decl){
				sc.noteReconstructed(guardDeps);
				break;
			}
		}
	}
	ite.type=diverges?bottom:unit;
	static if(language==silq) if(condForgetUses.length){ // (`condForget` is evaluated after the branches)
		ite.setSemCompleted();
		Expression r=ite;
		foreach(id;condForgetUses){
			sc.recordAccess(id,id.meaning);
			sc.lastUses.constUse(id,r,true,false);
		}
		return r;
	}
	return ite;
}

static if(language==silq)
bool evaluatesPartially(Expression e){ return cast(BinaryExp!(Tok!"&&"))e||cast(BinaryExp!(Tok!"||"))e||cast(IteExp)e||cast(LetExp)e||cast(LambdaExp)e||cast(VectorForExp)e; } // (it does not evaluate its components in any case, or in another scope)
static if(language==silq)
Identifier readComponent(Expression e,bool classical=false){ // (the variable of which `e` reads a quantum component, or a classical one, e.g., `x` for `x[0][1]`)
	if(!e.constLookup||!e.type||(classical?!e.type.isClassical():!e.type.isQuantum())||!cast(IndexExp)e&&!cast(SliceExp)e) return null;
	for(;;){
		if(auto idx=cast(IndexExp)e) e=idx.e;
		else if(auto sl=cast(SliceExp)e) e=sl.e;
		else return cast(Identifier)e;
	}
}
static if(language==silq)
bool readsComponentsPartially(Expression cond,ref SetX!Declaration decls){ // (whether the condition reads components of the variables `decls` that it does not read in any case, e.g., `x[0]` in `a&&x[0]`)
	bool visit(Expression e,bool partially){
		if(auto id=readComponent(e)) if(id.meaning&&id.meaning in decls) return partially;
		foreach(c;e.components) if(visit(c,partially||evaluatesPartially(e))) return true;
		return false;
	}
	return visit(cond,false);
}
static if(language==silq)
MapX!(Declaration,Dependency) conditionDependencies(Expression cond,Scope sc){ // (of the variables that the condition reads, if it does not evaluate all of its subexpressions in any case, see `Scope.derivesConditionAgain`)
	MapX!(Declaration,Dependency) r;
	bool partially=false;
	foreach(x;cond.subexpressions) if(evaluatesPartially(x)){ partially=true; break; }
	if(partially) foreach(x;cond.subexpressions) if(auto id=cast(Identifier)x)
		if(id.meaning&&!id.meaning.isToplevelDeclaration()&&id.meaning !in r&&sc.dependencyTracked(id.meaning)) r[id.meaning]=sc.getDependency(id.meaning).dup;
	return r;
}
static if(language==silq)
void keepConditionReads(IteExp ite,Scope sc,ref SetX!Declaration kept,ref IdMapSX!(Expression,bool) shared_,ref SetX!Declaration keptAs){ // (sets `ite.condKept` and `ite.condKeptReads` for the variables `kept`; only the values of the components that the condition reads in any case are kept until after the branches, not those of their variables; also those of the classical components of all variables that the branches change)
	SetX!Declaration whole,captured; // (read otherwise, or by a function in the condition)
	Expression[] reads;
	void visit(Expression e,bool unconditional){
		if(!e||e in shared_) return;
		if(auto id=readComponent(e,true)) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&sc.isRedefined(id.meaning)){ // (without a copy)
			reads~=e;
			return;
		}
		if(unconditional) if(auto id=readComponent(e)) if(id.meaning&&id.meaning in kept){
			reads~=e;
			return;
		}
		if(auto id=cast(Identifier)e) if(id.meaning&&id.meaning in kept) whole.insert(id.meaning);
		if(cast(LambdaExp)e||cast(VectorForExp)e){
			foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning in kept){
				whole.insert(id.meaning);
				captured.insert(id.meaning);
			}
			return;
		}
		foreach(c;e.components) visit(c,unconditional&&!evaluatesPartially(e));
	}
	visit(ite.cond,true);
	foreach(e;reads) shared_[e]=true;
	ite.condKeptReads=reads;
	foreach(d;kept) if(d in whole){
		auto as=d;
		if(d in captured){
			keptAs.insert(d);
			auto cur=sc.peekSymtab(d.getId,true);
			if(!cur||cast(DeadDecl)cur) continue; // (the analysis of the copy of the condition reports that it is not available)
			if(typeForDecl(cur)!=typeForDecl(d)){
				if(!d.isSemError()&&!cur.isSemError()) sc.error(format("the condition is evaluated again after the branches to uncompute it, but they change the type of `%s`, which a function in it captures, from `%s` to `%s`",d.getName,typeForDecl(d),typeForDecl(cur)),ite.cond.loc);
				ite.setSemForceError();
			}
			as=cur;
		}
		ite.condKept~=[d,as];
	}
}
static if(language==silq)
Identifier keptRead(Identifier id){ // (an analyzed copy)
	Expression.CopyArgs cargs={preserveSemantic:true};
	return id.copy(cargs);
}
static if(language==silq)
AbortingBranchEnd abortingBranchEnd(CompoundExp branch){ // (of a branch that diverges, unless it returns on every path, see `continueAbortingBranches`)
	auto bs=branch.blscope_;
	bool returns=returnsOnEveryPath(branch);
	if(!bs.loweredLoopEnd) return returns?null:new AbortingBranchEnd(bs);
	for(Expression s=branch;;){ // (`--remove-loops`: a loop that does not exit normally, which makes the branch diverge, does not return on every path, and the end is the state after it as without the lowering, see `restoreBeforeLoop`, as for normal mode)
		auto ce=cast(CompoundExp)s;
		if(!ce) break;
		if(ce.lowersLoop){ returns=false; break; }
		auto next=ce.s.find!(x=>definitelyReturns(x));
		if(next.empty) break;
		s=next.front;
	}
	return returns?null:bs.loweredLoopEnd;
}
static if(language==silq)
void continueAbortingBranches(IteExp ite,Scope sc,AbortingBranchEnd[] ends){ // (both branches diverge, so the code after the conditional is not reachable: it continues the branches that abort, as the code after a statement that aborts continues it, e.g., `b` in `if c { b:=fail(b); } else { b:=(X(b),)[1]; } return measure(b);`; the variables from outside that the branches consumed get the versions that a merge of those branches would give, where all of them define one and their types join, but they are not merged from them, as the code after the conditional is not generated; so do the variables that all of them define, e.g., `r` in `if c { r:=1; assert(false); } else { r:=2; assert(false); } return r;`)
	SetX!Id seen;
	IdMapX!(Declaration,Declaration) continuedAs; // (the versions of the branches)
	Dependency dependencyOf(Id id){ // (of the versions of the branches, with the versions that are continued, where it mentions only versions that are visible after the conditional)
		auto dep=Dependency(false);
		foreach(end;ends){
			auto edep=end.dependencies.get(id,Dependency(true));
			if(edep.isTop) return edep;
			foreach(x;edep.dependencies) dep.dependencies.insert(continuedAs.get(x,x));
		}
		if(dep.dependencies.any!(x=>sc.rnsymtab.get(x.getId,null) !is x)) return Dependency(true);
		return dep;
	}
	void continueVariable(Id id,DeadDecl dd){ // (`dd`: the version from outside that the branches consumed, if any)
		Declaration first=null;
		Expression type=null;
		bool erroneous=false;
		foreach(end;ends){
			auto d=end.table.get(id,null);
			auto t=d&&!cast(DeadDecl)d?typeForDecl(d):null;
			if(d&&!cast(DeadDecl)d) erroneous|=d.isSemError();
			if(t&&type) t=joinTypes(type,t);
			if(!t){ first=null; break; }
			if(!first) first=d;
			type=t;
		}
		if(first&&type.freeIdentifiers.any!(fid=>fid.meaning&&fid.meaning.scope_&&fid.meaning.scope_.getFunction() is sc.getFunction()&&sc.rnsymtab.get(fid.meaning.getId,null) !is fid.meaning)) first=null; // (it mentions a version that is not visible after the conditional, e.g., of a `const` local of a branch)
		if(!first) return; // (the code after the conditional does not run, so it does not need to forget it, see `Scope.inUnreachableCode`)
		auto dep=dependencyOf(id);
		if(!dep.isTop&&dep.dependencies.length) dep=Dependency(true); // (the continued version could be forgotten only where the versions that it depends on are available, not at its definition)
		if(!dd&&dep.isTop&&ends.all!(end=>id in end.droppable)) return; // (the branches can forget it, also at its last use, unless the code after the conditional uses it)
		auto var=sc.addVariable(first,sanitize(type,sc),true); // (see `BlockScope.facts`)
		if(!var) return;
		if(erroneous) var.setSemForceError();
		foreach(end;ends) continuedAs[end.table[id]]=var;
		if(dep.isTop) sc.addDefaultDependency(var);
		else sc.addDependency(var,dep);
		sc.lastUses.definition(var,null);
	}
	foreach(branch;only(ite.then,ite.othw)) foreach(split;branch.blscope_.splitVars){
		auto id=split.getId;
		if(id in seen) continue;
		seen.insert(id);
		auto cur=sc.rnsymtab.get(id,null),dd=cast(DeadDecl)cur;
		if(cur&&!dd) continue; // (not consumed by the split; one that the merge removed is continued as well, e.g., `x` after `x:=X(x); if k { t:=dup(x) coerce ⊥; } else { fail(); }`)
		continueVariable(id,dd);
	}
	foreach(end;ends) foreach(id;end.fresh){
		if(id in seen) continue;
		seen.insert(id);
		if(auto cur=sc.rnsymtab.get(id,null)) if(!cast(DeadDecl)cur) continue;
		continueVariable(id,null);
	}
}

static if(language==silq)
bool redefineReplacedAggregates(Expression[] reads,Expression parent,Scope sc){ // (the current versions of the aggregates whose components `reads` borrow are consumed by the write-back, whose writes update the types in place, see `defineLhsSemantic`)
	ArrayConsumer consumer;
	foreach(e;reads){
		auto de=cast(DefineExp)e;
		assert(!!de,text(e," ",typeid(e)));
		auto idx=unwrap(de.e2);
		assert((cast(IndexExp)idx||cast(SliceExp)idx)&&idx.byRef);
		Expression.CopyArgs cargs={preserveSemantic:true};
		auto nidx=idx.copy(cargs);
		if(auto id=getIdFromComponent(nidx)) useCurrentVersion(id,sc); // (e.g., the body may have split and merged it, or written another component of it)
		consumer.consumeArray(nidx,expSemContext(sc,ConstResult.no,InType.no));
	}
	consumer.redefineArrays(parent,sc); // TODO: fix
	return !consumer.failed;
}

static if(language==silq)
private void changeTargets(Expression e,scope void delegate(Id) dg){ // (the variables that an assignment or a definition with this left-hand side changes or defines)
	if(auto id=cast(Identifier)e) dg(id.id);
	else if(auto tae=cast(TypeAnnotationExp)e) changeTargets(tae.e,dg);
	else if(auto idx=cast(IndexExp)e) changeTargets(idx.e,dg);
	else if(auto sl=cast(SliceExp)e) changeTargets(sl.e,dg);
	else if(auto ce=cast(CatExp)e){ changeTargets(ce.e1,dg); changeTargets(ce.e2,dg); }
	else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) changeTargets(c,dg);
	else if(auto vec=cast(VectorExp)e) foreach(c;vec.e) changeTargets(c,dg);
}
static if(language==silq)
private SetX!Id changedVariables(Expression e,Scope sc,bool restored=false){ // (not those from outside without a classical part; `restored`: also by the transformations of nested `with` statements, whose inverses undo it)
	import ast.looplowering:visitStmSkip;
	bool quantum(Id n){
		auto decl=cast(VarDecl)sc.lookup(mk!Identifier(e.loc,n),false,true,Lookup.probing,null);
		auto type=decl?typeForDecl(decl):null;
		return type&&!hasClassicalComponent(type);
	}
	SetX!Id r;
	visitStmSkip(e,(Expression x){
		Expression lhs=null;
		if(auto de=cast(DefineExp)x) lhs=de.e1;
		else if(auto ae=cast(AssignExp)x) lhs=ae.e1;
		else if(isOpAssignExp(x)) lhs=(cast(ABinaryExp)x).e1;
		if(lhs) changeTargets(lhs,(Id n){ if(!quantum(n)) r.insert(n); });
		auto we=cast(WithExp)x;
		if(!we||restored) return true;
		foreach(n;changedBy(we,sc)) r.insert(n);
		return false;
	});
	return r;
}
static if(language==silq)
private void addConsumed(Expression s,ref SetX!Id names){ // (the variables that the statement moves or forgets, e.g., `m` for `a:=move(m);`)
	void add(Expression e){ walkIdentifiers(e,(Identifier id){ names.insert(id.id); }); }
	foreach(x;s.subexpressions){
		if(auto fe=cast(ForgetExp)x) add(fe.var);
		else if(auto ce=cast(CallExp)x){ if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") add(ce.arg); }
		else if(cast(LambdaExp)x||cast(FunctionDef)x){ // (a moved capture)
			bool moves=false;
			walkIdentifiers(x,(Identifier id){ if(id.id==Id.s!"move") moves=true; });
			if(moves) add(x);
		}
	}
}
static if(language==silq)
private SetX!Id changedBy(WithExp we,Scope sc,bool arguments=false){ // (`arguments`: also the arguments of the calls and operators whose results the inverse consumes, e.g., `x` for `with { t:=X(x[1]); } do { t:=X(t); }`) (the inverse writes changes in the body back, e.g., to `x` for `with { t:=x[1]; } do { t:=X(t); }`, or to `a` for `with { a+=b; } do { b+=1; }`)
	import ast.looplowering:visitStmSkip;
	auto r=changedVariables(we.bdy,sc);
	for(bool again=true;again;){
		again=false;
		foreach(s;we.trans.s){
			bool mentions=false;
			walkIdentifiers(s,(Identifier id){ if(id.id in r) mentions=true; });
			if(!mentions) continue;
			auto writes=changedVariables(s,sc,true);
			void operands(Expression e){ // (not the indices)
				if(auto idx=cast(IndexExp)e) return operands(idx.e);
				if(auto sl=cast(SliceExp)e) return operands(sl.e);
				if(cast(Identifier)e||cast(LambdaExp)e||cast(LetExp)e) walkIdentifiers(e,(Identifier id){ writes.insert(id.id); });
				else foreach(c;e.components) operands(c);
			}
			visitStmSkip(s,(Expression x){
				if(auto de=cast(DefineExp)x){
					if(arguments) operands(de.e2);
					else changeTargets(de.e2,(Id n){ writes.insert(n); });
				}
				return true;
			});
			foreach(n;writes) if(n !in r){ r.insert(n); again=true; }
		}
	}
	return r;
}
static if(language==silq)
private size_t copyChangedVariables(WithExp with_,Scope sc){ // (returns the number of copies at the start of the transformation) (the transformation and the body use copies of the classical variables from outside that the transformation changes, e.g., `with { n':=dup(n); while n'<3 { n'+=1; } } do { f(n'); }` for `with { while n<3 { n+=1; } } do { f(n); }`: the inverse need not undo the changes, and the variables keep their versions, e.g., for the merge after `if q { with { n+=1; } do { … } }`; not if the statement changes their values)
	import ast.looplowering:visitStmSkip;
	bool erroneous(){ // (an undefined variable, e.g., `tqx` for `x:=tqx(x);`: the erroneous version that the definition gives the variable from outside replaces the other one for the rest of the statement, see `declareVariable`)
		SetX!Id bound=changedVariables(with_.trans,sc,true);
		foreach(x;with_.trans.subexpressions){
			if(auto fd=cast(FunctionDef)x){ if(fd.name) bound.insert(fd.name.id); }
			else if(auto fe=cast(ForExp)x) bound.insert(fe.var.id);
		}
		bool r=false;
		visitStmSkip(with_.trans,(Expression x){
			if(cast(LambdaExp)x||cast(LetExp)x) return false;
			auto id=cast(Identifier)x;
			if(id&&!id.meaning&&id.id !in bound&&isBuiltIn(id)==BuiltIn.none&&!sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null)) r=true;
			return true;
		});
		return r;
	}
	auto loc=with_.trans.loc;
	Id[] outer; // (the classical variables from outside that the transformation changes)
	foreach(n;changedVariables(with_.trans,sc,true)){
		auto decl=sc.lookup(mk!Identifier(loc,n),false,true,Lookup.probing,null);
		if(!cast(VarDecl)decl||cast(DeadDecl)decl||decl.isConst||decl.isSemError()||!decl.scope_||decl.scope_.getFunction() !is sc.getFunction()) continue;
		auto type=typeForDecl(decl);
		if(type&&type.isClassical()) outer~=n;
	}
	if(!outer.length||erroneous()) return 0;
	auto written=changedBy(with_,sc);
	if(outer.any!(n=>n in written)) return 0;
	SetX!Id mentioned;
	foreach(b;[with_.trans,with_.bdy]) walkIdentifiers(b,(Identifier id){ mentioned.insert(id.id); });
	MapSX!(Id,Id) renames;
	void rename(Expression e){ walkIdentifiers(e,(Identifier id){ if(auto p=renames.getPtr(id.id)) id.id=*p; },true); }
	Expression copy(Id n){
		auto name=n;
		do name=name.apos; while(name in mentioned||!sc.canInsert(name));
		renames[n]=name;
		sc.copyNames~=q(name.str,n.str);
		return mk!DefineExp(loc,mk!Identifier(loc,name),mk!CallExp(loc,getDup(loc,sc),mk!Identifier(loc,n),false,false));
	}
	outer.sort!((a,b)=>a.str<b.str);
	Expression[] statements; // (each copy before the first statement that changes the variable: the statements before it use the variable from outside, whose components they can borrow, e.g., `t:=x[0];` in `with { t:=x[0]; x':=dup(x); x'[1]+=t; } do { … }`)
	size_t leading=0;
	foreach(i,s;with_.trans.s){
		auto changed=changedVariables(s,sc,true);
		static if(language==silq) addConsumed(s,changed);
		foreach(n;outer) if(n in changed&&n !in renames) statements~=copy(n);
		if(!i) leading=statements.length;
		rename(s);
		statements~=s;
	}
	rename(with_.bdy);
	with_.trans.s=statements;
	return leading;
}
static if(language==silq)
Expression statementSemanticImpl(WithExp with_,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq){
		auto nacr=sc.aliasedConstReads.length;
		scope(exit) if(sc.aliasedConstReads.length>nacr) sc.aliasedConstReads.length=nacr;
		auto nwer=sc.withErroneousRedefinitions.length;
		scope(exit) sc.withErroneousRedefinitions.length=nwer; // (the version from before is visible after the statement, as after the inverse)
	}
	if(with_.bdy.s.length){
		if(auto ret=cast(ReturnExp)with_.bdy.s[$-1]){ // TODO: generalize?
			if(ret.e.sstate==SemState.initial){
				auto id=temporaryIdentifier(ret.e.loc);
				auto id2=id.copy();
				auto def=mk!DefineExp(ret.loc,id2,ret.e);
				ret.e=id;
				with_.bdy.s[$-1]=def;
				auto r=new CompoundExp([with_,ret]);
				r.loc=with_.loc;
				return statementSemantic(r,sc,flags);
			}
		}
	}
	if(with_.isIndices){
		foreach(e;with_.trans.s){
			auto de=cast(DefineExp)e;
			assert(!!de);
			auto id=cast(Identifier)unwrap(de.e1);
			assert(!!id);
			auto idx=unwrap(de.e2);
			assert(cast(IndexExp)idx||cast(SliceExp)idx);
			id.byRef=true;
			setDefLhsByRef(idx);
		}
	}
	static if(language==silq) auto leadingCopies=!with_.isIndices&&!with_.trans.blscope_&&!with_.itrans?copyChangedVariables(with_,sc):0;
	CompoundExp[] prologues,epilogues;
	bool haveWithTransReplacements=false;
	static if(language==silq){
		Expression[] unsupported;
		bool restructured=false;
		haveWithTransReplacements=prepareWithTransReplacements(with_,leadingCopies,sc,flags,prologues,epilogues,unsupported,restructured);
		if(restructured){
			assert(!haveWithTransReplacements);
			return statementSemanticImpl(with_,sc,flags,resetConst);
		}
		foreach(idx;unsupported){
			sc.error("replacing a component through a type conversion is not supported yet",idx.loc);
			with_.setSemForceError();
		}
	}
	static if(language==silq){
		SetX!Id outerNames; // (variables declared before the transformation, which it may redefine)
		for(Scope osc=sc;osc&&!cast(TopScope)osc;osc=osc.parentScope())
			foreach(d;osc.rnsymtab.liveValues()) if(d.name) outerNames.insert(d.name.id);
		bool consumedByError(Id name){ // (before the statement, by an erroneous use, also in a branch, after which the uses of the variable are erroneous, see `DeadDecl.consumedByError`)
			for(Scope osc=sc;osc&&!cast(TopScope)osc;osc=osc.parentScope()){
				if(auto d=osc.peekSymtab(name,false)){
					auto dd=cast(DeadDecl)d;
					return dd&&dd.consumedByError();
				}
			}
			return false;
		}
	}
	static if(language==silq)
	if(haveWithTransReplacements) sc.withTransTransformation=sc;
	static if(language==silq) if(!with_.isIndices){
		if(!with_.trans.blscope_) with_.trans.blscope_=new BlockScope(sc,Annotation.mfree,RestrictionCause(with_));
		with_.trans.blscope_.isWithTransformation=true;
	}
	with_.trans=compoundExpSemantic(with_.trans, sc, flags, Annotation.mfree, blscope: !with_.isIndices, resetConst: !with_.isIndices, restrictionCause: RestrictionCause(with_));
	static if(language==silq)
	if(haveWithTransReplacements) sc.withTransTransformation=null;
	static if(language==silq)
	if(with_.isIndices&&!with_.trans.isSemError()){ // (as for the replacement of components it is lowered from, see `buildIndexReplacements`, e.g., in a copy of a loop body that is lowered)
		promoteQuantumReadAggregates(with_.trans.s,with_.trans,sc);
		foreach(x;with_.trans.s) if(auto de=cast(DefineExp)x) if(auto id=getIdFromComponent(unwrap(de.e2))) if(id.meaning&&!id.meaning.isSemError()) sc.replacesComponents(dependencyDecl(id,sc),id.meaning,id);
	}
	Q!(Id,bool)[] transLocals; // (locals of the transformation are scoped to the whole `with`)
	Id[] erroneousTransLocals; // (error recovery: they are not visible after the statement either, see below)
	Id[] redefinedOuters; // (variables from outside that the transformation defines again, e.g., `x` for `with{ x:=x as !uint[5]; … }do{ … }`)
	Declaration[] redefinedVersions; // (their versions after the transformation)
	if(auto bsc=with_.trans.blscope_){
		static if(language==silq) foreach(d;bsc.rnsymtab.liveValues()){
			if(!cast(VarDecl)d&&!cast(FunctionDef)d||cast(Parameter)d) continue;
			auto origin=d;
			while(origin.splitFrom) origin=origin.splitFrom;
			if(origin.scope_&&origin.scope_.isNestedIn(bsc)&&(isConstLocal(d)||d.name.id !in outerNames)){
				if(!d.isSemError()) transLocals~=q(d.name.id,isConstLocal(d));
				else if(d.name.id !in outerNames&&!consumedByError(d.name.id)) erroneousTransLocals~=d.name.id; // (not an erroneous version of a variable from outside, e.g., `xs` for `with{ for i in 0..5{ xs[i]:=H(xs[i]); } }do{ }` with a `const` variable `xs`, or of one that an erroneous use consumed, e.g., `a` for `b:=tqx(a); with a:=H(a) do { }`)
			}else if(origin.scope_&&origin.scope_.isNestedIn(bsc)&&!d.isSemError()) redefinedOuters~=d.name.id;
		}
		bsc.keepConstLocals=true;
		sc.merge(false,bsc);
		foreach(name;redefinedOuters) redefinedVersions~=sc.peekSymtab(name,false);
	}
	Declaration transLocal(Q!(Id,bool) local,Scope isc){
		auto d=isc.peekSymtab(local[0],false);
		if(!d) d=sc.peekSymtab(local[0],false);
		if(!d||cast(DeadDecl)d||d.isSemError()) return null;
		return d;
	}
	void forgetTransLocals(CompoundExp itrans,ref StmFlags flags){ // (a classical local that the inverse only checks, which cannot be forgotten after its last use, is forgotten at the end of the inverse)
		static if(language==silq) foreach(local;transLocals){
			if(local[1]) continue;
			auto isc=itrans.blscope_;
			auto d=transLocal(local,isc);
			if(!d||isc.lastUses.canForget(d,false,false)) continue;
			auto type=typeForDecl(d);
			if(!type||!type.isClassical()) continue;
			auto id=mk!Identifier(d.loc,local[0]);
			auto fe=mk!ForgetExp(d.loc,id,null);
			itrans.s~=statementSemantic(fe,isc,flags);
			propErr(itrans.s[$-1],itrans);
		}
	}
	static if(language==silq) void restoreTypes(CompoundExp itrans,ref StmFlags flags){ // (see `restoredTypes`)
		if(!with_.isSemError()&&!with_.bdy.isSemError()&&!itrans.isSemError()) foreach(s;restoredTypes(with_,itrans.blscope_)){
			itrans.s~=statementSemantic(s,itrans.blscope_,flags);
			propErr(itrans.s[$-1],itrans);
		}
	}
	if(auto ret=mayReturn(with_.trans)){
		sc.error("cannot return from within `with` transformation",ret.loc);
		with_.trans.setSemForceError();
	}
	propErr(with_.trans,with_);
	static if(language==silq)
	if(haveWithTransReplacements&&!with_.isSemError()){
		foreach(crepl;sc.localComponentReplacements())
			if(crepl.write){
				if(auto id=getIdFromComponent(crepl.write)) useCurrentVersion(id,sc); // (e.g., the transformation may write another component after it borrows this one: the splits of the borrowed version are not reset)
				refreshWithTransReplMeanings(crepl.write,sc);
			}
		auto bodyCrepls=sc.localComponentReplacements();
		auto blocks=convertedAggregateBlocks(sc);
		finishIndexReplacement(with_,sc,&with_.replacements);
		sc.clearConsumed();
		foreach(crepl;bodyCrepls)
			if(crepl.write){
				if(auto cid=getIdFromComponent(crepl.write)){
					auto nid=mk!Identifier(crepl.write.loc,cid.meaning&&cid.meaning.name?cid.meaning.name.id:cid.id); // (the name of the declaration, under which the symbol table has it: not that of a renamed use, e.g., `x'` for the variable `x` of the function of a loop of `--remove-loops`)
					if(auto meaning=lookupMeaning(nid,Lookup.probing,sc,false,null)){
						cid.meaning=meaning;
						cid.type=cid.typeFromMeaning;
						sc.reregisterComponentReplacement(crepl.write,crepl.name,crepl.read);
					}
				}
			}
		blockConvertedAggregates(sc,blocks);
	}
	static if(language==silq)
	if(haveWithTransReplacements) sc.withTransBody=sc;
	static if(language==silq) auto transTypes=!with_.isIndices&&!with_.itrans&&with_.trans.isSemCompleted()?quantumTypes(with_.trans,sc):null;
	static if(language==silq) if(with_.isIndices) sc.replacingComponents++;
	with_.bdy=compoundExpSemantic(with_.bdy, sc, flags, blscope: !with_.isIndices);
	static if(language==silq) if(with_.isIndices) sc.replacingComponents--;
	static if(language==silq)
	if(haveWithTransReplacements) sc.withTransBody=null;
	if(with_.bdy.blscope_) sc.merge(false,with_.bdy.blscope_);
	static if(language==silq) if(transLocals.length){ // (the inverse consumes the type variables of the transformation: the types of the variables of the body stand for their values instead, see `unfoldTypeVariables`)
		bool transTypeVariable(Declaration d){
			if(!d.name||!transLocals.any!(local=>local[0]==d.name.id)) return false;
			auto vd=cast(VarDecl)d;
			return vd&&vd.vtype&&isTypeTy(vd.vtype);
		}
		foreach(_,d;sc.rnsymtab){
			auto vd=cast(VarDecl)d;
			if(!vd||cast(DeadDecl)d||!vd.vtype||transTypeVariable(vd)) continue;
			auto ntype=unfoldTypeVariables(vd.vtype,&transTypeVariable);
			if(ntype is vd.vtype) continue;
			vd.vtype=ntype;
			sc.updateType(vd);
		}
	}
	if(auto ret=mayReturn(with_.bdy)){
		sc.error("early return in `with` body must be last statement",ret.loc);
		with_.bdy.setSemForceError();
	}
	propErr(with_.trans,with_);
	bool consumerFailed=false;
	if(with_.isIndices&&with_.sstate!=SemState.error){
		consumerFailed=!redefineReplacedAggregates(with_.trans.s,with_,sc);
		if(consumerFailed) with_.setSemForceError();
	}
	if(consumerFailed){
		if(with_.itrans) foreach(id;with_.itrans.freeIdentifiers)
			if(auto meaning=lookupMeaning(id,Lookup.probing,sc,false,null))
				if(!meaning.isToplevelDeclaration()) meaning.setSemForceError();
	}else if(with_.itrans){
		if(!with_.itrans.isSemFinal()){
			static if(language==silq){ sc.withTransInverse=true; scope(exit) sc.withTransInverse=false; }
			with_.itrans=compoundExpSemantic(with_.itrans, sc, flags, Annotation.mfree, blscope: !with_.isIndices, resetConst: !with_.isIndices, restrictionCause: RestrictionCause(with_));
			if(auto isc=with_.itrans.blscope_){
				static if(language==silq) restoreTypes(with_.itrans,flags);
				forgetTransLocals(with_.itrans,flags);
				sc.merge(false,isc);
			}
		}
		propErr(with_.itrans,with_);
	}else if(with_.trans.isSemCompleted()){
		enum unchecked=false,noImplicitDup=true;
		static if(language==silq) resolveForgets(with_.trans); // (the inverse recomputes the quantum variables that the transformation forgets)
		auto nerrorsReversal=sc.handler.errorsHere;
		bool unknownInverse=false; // (after an error in the body)
		static if(language==silq){
			Id[] classicalLocals;
			foreach(local;transLocals) if(auto d=transLocal(local,sc)) if(auto type=typeForDecl(d)) if(type.isClassical()) classicalLocals~=local[0];
			with_.itrans=new CompoundExp(reverseTransformation(with_,sc,unchecked,noImplicitDup,(Id n)=>!!(n in outerNames),classicalLocals,transTypes,unknownInverse));
		}
		else with_.itrans=new CompoundExp(reverseStatements(with_.trans.s,[],sc,unchecked,noImplicitDup)); // TODO: fix (this is incomplete)
		with_.itrans.loc=with_.trans.loc;
		static if(language==silq) visitStm(with_.itrans,(Expression x){ // (the values that it opens have the witnesses that the transformation declared, see `openWithKnownWitnesses`, e.g., the length of `z:𝔹[]` for `with { t:=copy(z); }do{ … }` with `def copy[n:!ℕ](const x:𝔹^n)qfree ⇒ dup(x);`)
			if(auto oe=cast(OpenExp)x) if(oe.declares&&oe.witnessNames.length&&oe.witnessNames.all!(n=>transLocals.any!(local=>local[0]==n&&local[1]))) oe.declares=false;
		});
		static if(language==silq){ sc.withTransInverse=true; scope(exit) sc.withTransInverse=false; }
		auto nerrors=sc.handler.errorsHere;
		bool reversalFailed=nerrors!=nerrorsReversal||unknownInverse; // (the statements that it cannot reverse are erroneous copies, whose analysis would report follow-up errors, e.g., for the temporaries of a component replacement in a branch: it is analyzed without reporting them)
		{
			if(reversalFailed) sc.handler.suppress++;
			scope(exit) if(reversalFailed) sc.handler.suppress--;
			with_.itrans=compoundExpSemantic(with_.itrans, sc, flags, Annotation.mfree, blscope: !with_.isIndices, resetConst: !with_.isIndices, restrictionCause: RestrictionCause(with_));
		}
		if(reversalFailed) with_.itrans.setSemForceError();
		if(auto isc=with_.itrans.blscope_){
			static if(language==silq) restoreTypes(with_.itrans,flags);
			forgetTransLocals(with_.itrans,flags);
			sc.merge(false,isc);
		}
		if(with_.itrans.isSemError()&&sc.handler.errorsHere!=nerrors){
			sc.note("unable to reverse with transformation",with_.itrans.loc);
		}
		propErr(with_.itrans,with_);
	}
	static if(language==silq) if(!with_.itrans||with_.itrans.isSemError()){ // (error recovery: there is no inverse, or it has an error, so it does not consume the locals of the transformation, e.g., `h` for `with{ def h(){ … } def g(){ h(); return tqx; } }do{ … }`, and it does not restore the variables that the transformation consumes, which are erroneous after it, e.g., `x` for `with{ y:=X(x); z:=tqx; }do{ … }`)
		foreach(name;chain(transLocals.map!(local=>local[0]),erroneousTransLocals)){ // (they are not visible after the statement, as after the inverse, which consumes them, also for a later definition of the same name)
			auto d=sc.peekSymtab(name,false);
			if(!d||cast(DeadDecl)d) continue;
			d.setSemForceError();
			if(sc.rnsymtab.get(d.getId,null) is d) sc.symtabRemove(d);
		}
		foreach(i,name;redefinedOuters){ // (their versions from the transformation, which the inverse would replace by those from before the statement, are erroneous after it, as those that the transformation consumes, see below, e.g., `x` for `with{ x:=x as !uint[5]; t:=x[tqx(1)]; }do{ … }`)
			auto d=sc.peekSymtab(name,false);
			if(!d||cast(DeadDecl)d||d !is redefinedVersions[i]) continue; // (e.g., defined again by the body)
			d.setSemForceError();
			if(sc.rnsymtab.get(d.getId,null) is d) sc.symtabRemove(d);
			if(sc.canInsert(name)) sc.insert(addVar(name,null,d.loc,sc));
		}
		foreach(e;with_.trans.subexpressions) if(auto id=cast(Identifier)e) if(id.meaning&&!id.constLookup&&!id.implicitDup&&!id.meaning.isToplevelDeclaration()){
			auto origin=id.meaning;
			while(origin.splitFrom) origin=origin.splitFrom; // (e.g., the version of a variable from outside in the scope of the transformation)
			if(auto bsc=with_.trans.blscope_) if(origin.scope_&&origin.scope_.isNestedIn(bsc)) continue; // (a local of the transformation)
			if(sc.canInsert(id.id)) sc.insert(addVar(id.id,null,id.loc,sc));
		}
	}
	static if(language==silq) foreach(local;transLocals){
		auto d=transLocal(local,sc);
		if(!d) continue;
		if(!local[1]){ // (e.g., only implicitly duplicated by the inverse)
			if(sc.lastUses.canForget(d,true,false)) sc.lastUses.forget(d,false);
			continue;
		}
		if(!isConstLocal(d)) continue;
		if(sc.lastUses.canForget(d,true,false)){
			sc.lastUses.forget(d,false);
			continue;
		}
		if(!sc.canSplit(d)||!sc.canForget(d)&&!sc.forgettableUnderFacts(d)){
			if(!sc.lastUses.betterUnforgettableError(d,sc))
				sc.error(format("`const` variable `%s` cannot be forgotten at the end of its scope",d.getName),d.loc);
			d.setSemForceError();
			with_.setSemForceError();
		} // (otherwise, e.g., where the type of a variable after the statement mentions it, it is forgotten as the other `const` locals of the enclosing scope, at the end of that scope, after the uses of the code after the statement, e.g., a loop that forgets that variable: the forget at the end of the scope that `Scope.canForgetAppend` adds here would forget it again)
	}
	with_.type=withType(with_);
	with_.setSemCompleted();
	static if(language==silq)
	if(haveWithTransReplacements){
		if(with_.isSemError()) abandonWithTransReplacements(sc,prologues);
		sc.resetLocalComponentReplacements();
		if(!with_.isSemError())
			foreach_reverse(prologue;prologues) // (as before the inverse of a `with` statement that a replacement is lowered to, see `isIndices`: e.g., the version of the aggregate that the body accesses keeps its type)
				if(!prologue.isSemError()&&!redefineReplacedAggregates(prologue.s,with_,sc)) with_.setSemForceError();
		if(!with_.isSemError()){
			auto r=lowerIndexReplacement(prologues,epilogues,with_,sc,flags);
			propErr(with_.bdy,r);
			return r;
		}
	}
	propErr(with_.bdy,with_); // (only now, e.g., such that replaced components are still put back)
	return with_;
}

Expression statementSemanticImpl(ReturnExp ret,Scope sc,ref StmFlags flags,bool resetConst=true){
	return returnExpSemantic(ret,sc,flags);
}
void registerConstCaptures(FunctionDef fd,Scope sc){
	static if(language==silq){
		if(!fd||fd.isSemError()) return;
		foreach(d;fd.capturedDecls){
			auto ids=fd.captures.get(d,null);
			if(!ids.length||!ids.all!(id=>id.constLookup&&!id.lazyCapture&&!id.isSemError())) continue;
			auto type=ids[0].type?ids[0].type:typeForDecl(d);
			sc.registerConstCapture(d,fd.loc,type);
		}
	}
}
Expression statementSemanticImpl(FunctionDef fd,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq) if(fd.name&&!fd.scope_&&sc.getWithTransInverse()){ // (in the inverse of a `with` transformation, a definition of a function that is still defined checks its value, as for a variable)
		auto decl=sc.lookupHere(fd.name,false,Lookup.probing,null);
		if(decl&&!cast(DeadDecl)decl&&decl.scope_&&!sc.lastUses.canRedefine(decl)){
			auto id=mk!Identifier(fd.name.loc,fd.name.id);
			auto de=mk!DefineExp(fd.loc,id,functionValue(fd));
			return statementSemantic(de,sc,flags,resetConst);
		}
	}
	fd=functionDefSemantic(fd,sc);
	if(!fd.ftypeFinal&&fd.numUpdatesPending&&!fd.isSemError()&&sc.getFunction()) subscribeToTypeUpdates(fd,sc,fd.loc); // (the enclosing function is final only after its local functions, e.g., for their deferred checks)
	registerConstCaptures(fd,sc);
	Expression r=fd;
	if(fd.isSemCompleted()){
		auto ce=new CompoundExp([fd]);
		ce.loc=fd.loc;
		ce.type=fd.type;
		ce.setSemCompleted();
		r=ce;
	}
	if(fd.scope_) sc.lastUses.definition(fd,r);
	return r;
}
Expression statementSemanticImpl(DatDecl dd,Scope sc,ref StmFlags flags,bool resetConst=true){
	return datDeclSemantic(dd,sc);
}
static if(language==silq)
bool canHoistAliasedConstReads(Scope sc){
	return sc.allowsLinear&&!sc.getWithTransBody()&&!sc.getWithTransConsumption()&&!sc.getAliasedConstReadHoistingScope();
}
static if(language==silq)
Expression hoistingAliasedConstReads(Expression stm,Scope sc,ref StmFlags flags,lazy bool colliding,scope Expression delegate() analyze,bool* hoisted=null){ // TODO: replace hoisting with more general solution
	auto nacr=sc.aliasedConstReads.length;
	scope(exit) if(sc.aliasedConstReads.length>nacr) sc.aliasedConstReads.length=nacr;
	if(!(canHoistAliasedConstReads(sc)&&colliding)) return analyze();
	if(hoisted) *hoisted=true;
	sc.aliasedConstReadHoisting=true;
	sc.aliasedConstReadStmt=stm;
	sc.aliasedConstReadFlags=cast(int)flags;
	scope(exit){
		sc.aliasedConstReadHoisting=false;
		sc.aliasedConstReadStmt=null;
	}
	return wrapAliasedConstReadDefs(analyze(),stm,sc);
}
Expression statementSemanticImpl(CommaExp ce,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq){
		if(auto r=parenthesizeAssignment(ce,sc,flags,resetConst)) return r; // e.g., `a, b = b, a` instead of `(a, b) := (b, a)`
		return hoistingAliasedConstReads(ce,sc,flags,containsCollidingDefineOrAssign(ce),()=>expectDefineOrAssignSemantic(ce,sc,flags,resetConst));
	}else return expectDefineOrAssignSemantic(ce,sc,flags,resetConst);
}
Expression statementSemanticImpl(DefineExp de,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq){
		bool hoisted=false;
		auto r=hoistingAliasedConstReads(de,sc,flags,containsIndexLookup(de.e1)&&containsIndexLookup(de.e2),()=>defineSemantic(de,sc,flags,resetConst:resetConst),&hoisted);
		if(de.loopVariable&&!de.isSemError()) loopVariableFact(de,sc);
		return r;
	}else return defineSemantic(de,sc,flags,resetConst:resetConst);
}
static if(language==silq)
private void loopVariableFact(DefineExp de,Scope sc){ // (in the function of a `for` loop of `--remove-loops`, the loop variable is its parameter, which the facts of the parameter mention, see `loopFunctionFacts`: also for the uses of the variable in nested loops, which do not have its known value, see `knownForm`, and in the functions of nested loops, as in the body of the loop, where the facts mention the variable, see `forRangeFacts`)
	auto bs=cast(BlockScope)sc;
	auto fd=sc.getFunction();
	auto lhs=cast(Identifier)unwrap(de.e1),rhs=cast(Identifier)unwrap(de.e2); // (by their names: the analysis may replace them, e.g., for a coercion of the parameter to the type of the loop variable)
	if(!bs||!fd||!fd.loweredFor||!fd.params.length||!lhs||!rhs) return;
	auto param=fd.params[0];
	if(!param.name||param.name.id!=(rhs.meaning&&rhs.meaning.name?rhs.meaning.name.id:rhs.id)) return; // (not, e.g., the variable of a nested loop that runs once, see `singleIteration`)
	auto vd=cast(VarDecl)sc.lookupHere(new Identifier(lhs.meaning&&lhs.meaning.name?lhs.meaning.name.id:lhs.id),false,Lookup.probing,null);
	if(!vd||vd.isSemError()||vd.scope_ !is sc) return;
	auto var=factUse(vd,lhs.loc,sc),p=factUse(param,lhs.loc,sc);
	if(var&&p&&hasKnownValueType(var)&&hasKnownValueType(p)){
		bs.facts~=Fact([cast(Expression)var,p],true,Fact.Order.none,true);
		vd.knownValue=null; // (the variable has no known value, as the variable of the loop in the analysis of the loop, see `forRangeFacts`: the facts mention the variable, e.g., `i=4` for `i:!𝔹` in `for i in 0..1`, whose class gives it the value of `4 coerce !𝔹`, see `FactClasses.representative`, and not the coercion of the parameter that defines it, which is not a value of the type of the parameter, see `unwrapValue`)
	}
}
static if(language==silq)
private Expression evaluatedFirst(ABinaryExp stm,Scope sc,ref StmFlags flags){ // (an assignment to or an update of components of classical aggregates whose value or indices read these aggregates in other ways than by the components of the value: with temporaries for these reads, as the statement replaces the components, e.g., `t:=sum(x); x[0]+=t;` for `x[0]+=sum(x);` and `i:=x[0]; x[i]=1;` for `x[x[0]]=1;`; otherwise `null`)
	if(!sc.allowsLinear) return null;
	SetX!Id roots; // (the names of the aggregates)
	void collect(Expression lhs){
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) collect(x); return; }
		if(auto tae=cast(TypeAnnotationExp)lhs) return collect(tae.e);
		if(!cast(IndexExp)lhs&&!cast(SliceExp)lhs) return;
		auto id=getIdFromComponent(lhs);
		if(!id||id.id in roots) return;
		auto decl=sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null);
		auto type=decl&&!cast(DeadDecl)decl&&!decl.isSemError()?typeForDecl(decl):null;
		if(type&&type.isClassical()) roots.insert(id.id);
	}
	collect(stm.e1);
	if(!roots.length) return null;
	bool reads(Expression e,bool components){ // (whether `e` reads one of the aggregates, not only its length; `components`: not only its components either, at indices that do not read them)
		if(auto id=cast(Identifier)e) return id.id in roots;
		if(auto fe=cast(FieldExp)e) if(fe.f.name=="length"&&cast(Identifier)fe.e) return false;
		if(components&&(cast(IndexExp)e||cast(SliceExp)e)){
			auto idx=cast(IndexExp)e;
			auto sl=cast(SliceExp)e;
			auto base=idx?idx.e:sl.e;
			if(!cast(Identifier)base&&reads(base,true)) return true;
			return idx?reads(idx.a,false):reads(sl.l,false)||reads(sl.r,false);
		}
		if(auto le=cast(LambdaExp)e) return le.fd.freeIdentifiers.any!(id=>id.id in roots);
		foreach(c;e.components) if(reads(c,components)) return true;
		return false;
	}
	static bool calls(Expression e){
		if(cast(CallExp)e) return true;
		foreach(c;e.components) if(calls(c)) return true;
		return false;
	}
	bool needsFirst(Expression lhs){
		if(auto tpl=cast(TupleExp)lhs) return tpl.e.any!needsFirst;
		if(auto tae=cast(TypeAnnotationExp)lhs) return needsFirst(tae.e);
		if(auto idx=cast(IndexExp)lhs) return reads(idx.a,false)||needsFirst(idx.e);
		if(auto sl=cast(SliceExp)lhs) return reads(sl.l,false)||reads(sl.r,false)||needsFirst(sl.e);
		return false;
	}
	bool isAssignment=!!cast(AssignExp)stm;
	bool inTrial=!!sc.getWithTransConsumption(); // (which does not evaluate the components first that may be the replaced one, see `canHoistAliasedConstReads`)
	bool value=isAssignment?cast(Identifier)stm.e2&&reads(stm.e2,true):!cast(AndThenAssignExp)stm&&!cast(OrElseAssignExp)stm&&reads(stm.e2,!inTrial); // (the values of the other assignments are evaluated first anyway, see `assignExpSemantic`)
	bool index=needsFirst(stm.e1);
	if(!value&&!index) return null;
	Expression[] definitions;
	Id[] temporaries;
	Expression first(Expression e){
		auto tmp=temporaryIdentifier(e.loc);
		temporaries~=tmp.id;
		if(cast(IndexExp)e||cast(SliceExp)e) e=mk!CallExp(e.loc,getDup(e.loc,sc),e,false,false); // (which the transformation of a `with` statement would borrow otherwise)
		auto de=mk!DefineExp(e.loc,tmp,e);
		definitions~=de;
		return tmp.copy();
	}
	void indices(Expression lhs){ // (also those with calls, before the value of an update or after that of an assignment, as without the temporaries)
		if(auto tpl=cast(TupleExp)lhs){ foreach(x;tpl.e) indices(x); return; }
		if(auto tae=cast(TypeAnnotationExp)lhs) return indices(tae.e);
		if(auto idx=cast(IndexExp)lhs){
			indices(idx.e);
			if(reads(idx.a,false)||calls(idx.a)) idx.a=first(idx.a);
		}else if(auto sl=cast(SliceExp)lhs){
			indices(sl.e);
			if(reads(sl.l,false)||calls(sl.l)) sl.l=first(sl.l);
			if(reads(sl.r,false)||calls(sl.r)) sl.r=first(sl.r);
		}
	}
	auto lhs=stm.e1.copy(),rhs=stm.e2;
	if(isAssignment&&(value||calls(rhs))) rhs=first(rhs);
	indices(lhs);
	if(!isAssignment&&value) rhs=first(rhs);
	Expression copied=stm;
	auto nstm=cast(ABinaryExp)copied.copy();
	nstm.e1=lhs;
	nstm.e2=rhs;
	auto r=mk!CompoundExp(stm.loc,definitions~nstm);
	foreach(ref x;r.s){
		x=statementSemantic(x,sc,flags);
		propErr(x,r);
	}
	r.type=unit;
	if(!r.isSemError()) r.setSemCompleted();
	else foreach(name;temporaries){ // (not reported as unconsumed, e.g., for a quantum value)
		auto d=sc.peekSymtab(name,false);
		if(!d||cast(DeadDecl)d) continue;
		d.setSemForceError();
		if(sc.rnsymtab.get(d.getId,null) is d) sc.symtabRemove(d);
	}
	return r;
}
Expression statementSemanticImpl(AAssignExp ae,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq) if(auto r=evaluatedFirst(ae,sc,flags)) return r;
	static if(language==silq) if(!cast(AssignExp)ae&&canHoistAliasedConstReads(sc)&&containsIndexLookup(ae.e1)&&containsIndexLookup(ae.e2))
		return hoistingAliasedConstReads(ae,sc,flags,true,()=>assignSemantic(ae,sc,flags));
	return assignSemantic(ae,sc,flags);
}

static if(language==silq)
void recordLoopEntryConversions(ref FixedPointIterState state,CompoundExp bdy,Scope sc){ // (from the types before the loop to those of the state that the last iteration starts from, as the weakenings of the lowering, see `ast.looplowering.lowerLoop`; also of the variables of enclosing scopes that the loop splits into `sc`)
	auto bs=bdy?cast(BlockScope)bdy.blscope_:null;
	if(!bs) return;
	bs.entryConversions=[];
	MapX!(Id,Declaration) before;
	foreach(d;state.origStateSnapshot.declarations()) before[d.getId]=d;
	foreach(d1;state.prevStateSnapshot.declarations()){
		if(!cast(VarDecl)d1) continue;
		auto d0=before.get(d1.getId,null);
		for(auto s=sc.parentScope();!d0&&s;s=s.parentScope()){
			if(auto d=s.rnsymtab.get(d1.getId,null)) if(!cast(DeadDecl)d) d0=d;
			if(cast(FunctionScope)s) break;
		}
		if(!d0||d1 is d0) continue;
		auto from=typeForDecl(d0),to=typeForDecl(d1);
		if(!from||!to||from==to||!isSubtype(from,to)) continue;
		bs.entryConversions~=q(d0,from,to);
	}
}
struct FixedPointIterState{
	Scope.ScopeState origStateSnapshot;
	StmFlags origFlags;
	Scope.ScopeState prevStateSnapshot;
	StmFlags prevFlags;
	Scope.ScopeState nextStateSnapshot;
	StmFlags nextFlags;
	BlockScope loopScope=null;
	BlockScope forgetScope=null;
	CompoundExp prevBdy,nextBdy; // (to explain restrictions due to quantum-controlled `return`)
	MapX!(Declaration,Declaration) mustBeConstFromDummies;
	bool restoreable; // (only a loop that is lowered restores its state before the loop, see `restoreBeforeLoop`, and its lowering reads the `const` blocks of the state before the last iteration, see `ScopeState.loopParams`)
	bool dummyAnalysisRan=false;
	static if(language==silq) UnreachableCode unreachable=null; // (see `lowerLoop`)
	SetX!Id loopChanged; // (see `BlockScope.loopChanged`)
	static if(language==silq) SetX!Id loopRefreshed; // (see `BlockScope.loopRefreshed`)
	static if(language==silq) SetX!Id liftedUnsliced; // (the lifted values that the loop carries or defines, where loop slicing does not lower it: the recursive function of the lowering returns them without their dependencies unless it is `qfree`, see `ast.looplowering.sliceLoop` and `ast.looplowering.lowerLoopImpl`)
	static if(language==silq) Annotation[] annotationsBefore; // (see `inferredAnnotations`, at the start of the iteration)
	static if(language==silq) bool annotationsWeakened=false; // (the iteration weakened an annotation that the analysis infers, of a loop that is lowered: it is not the last one, as the analysis of the copy of its body that the lowering makes would see the weaker annotation, while the iteration saw the earlier one, e.g., for a recursive call in a type, which is opened into a witness if the function is not `qfree`, see `witnessParts`, as the next iteration does)
	void beginIteration(){
		prevStateSnapshot=nextStateSnapshot;
		prevFlags=nextFlags;
		prevBdy=nextBdy;
	}
	Q!(BlockScope,BlockScope)[] earlierScopes; // (the scopes of the earlier iterations, see `pinnedLoopMergeForgetCandidates`)
	BlockScope makeScopes(Scope sc,CompoundExp bdy=null){ // (`bdy`: of a loop other than a `do`-`while` loop, see `BlockScope.completesNoIteration`)
		foreach(s;only(loopScope,forgetScope)) if(s) s.supersededIteration=true; // (the next iteration replaces the copy of the body)
		if(loopScope&&forgetScope) earlierScopes~=q(loopScope,forgetScope);
		auto restriction_=prevFlags&StmFlags.quantumReturn?Annotation.mfree:Annotation.none;
		auto restrictionCause=restriction_&&prevBdy?findQuantumReturn(prevBdy,false):RestrictionCause.init;
		restrictionCause.laterIterations=true;
		forgetScope=new BlockScope(sc,restriction_,restrictionCause);
		forgetScope.isLoopEntry=true;
		auto firstIteration=loopScope?loopScope.firstIteration:null;
		loopScope=new BlockScope(sc,restriction_,restrictionCause);
		loopScope.isLoopBody=true;
		loopScope.firstIteration=firstIteration?firstIteration:loopScope;
		static if(language==silq) loopScope.completesNoIteration=bdy&&definitelyReturns(bdy)&&!sc.quantumControlled&&!insideDoWhileBody(sc)&&sc.returnInBodyBlocks(); // (as `returningBeforeContinuation` after its analysis, see `finalizeLoopIteration`, e.g., for `while n>0 { y:=dup(o); x:=H(x); forget(y); assert(false); }` after `o:=dup(x);`, where the consumption of `x` made `o` unforgettable after the loop)
		static if(language==silq) loopScope.returnsOnSomePath=loopScope.completesNoIteration&&containsReturn(bdy);
		forgetScope.loopChanged=loopScope.loopChanged=loopChanged;
		static if(language==silq) loopScope.loopRefreshed=loopRefreshed;
		static if(language==silq) annotationsBefore=inferredAnnotations(sc);
		return loopScope;
	}
	void endIteration(Scope sc,ref StmFlags flags,CompoundExp bdy){
		nextBdy=bdy;
		sc.clearConsumed();
		if(origStateSnapshot !is prevStateSnapshot){ // TODO: simply avoid aliasing?
			sc.updateStateSnapshot(origStateSnapshot);
			sc.updateStateSnapshot(prevStateSnapshot);
		}else{
			sc.updateStateSnapshot(origStateSnapshot);
			prevStateSnapshot=origStateSnapshot;
		}
		nextStateSnapshot=sc.getStateSnapshot(restoreable);
		nextFlags=flags;
	}
	bool converged(){ return nextStateSnapshot==prevStateSnapshot&&nextFlags==prevFlags; }

	void fixSplitMergeGraph(Scope sc){
		sc.fixLoopSplitMergeGraph(loopScope,forgetScope,origStateSnapshot,prevStateSnapshot);
	}
}
static if(language==silq)
bool dependsOnForgotten(ref Dependency dep,Scope sc,Scope at,Expression through=null){ // (whether a value with the dependency `dep` in `sc` depends on a variable that is forgotten before what it depends on changed, as the code after the statement of `at` does not mention it, see `mentionedAfter`: then the value is forgotten there as well, e.g., `t2` for `t1:=!a; t2:=!t1; a:=X(a); if n=k{ for i in 0..2{ return a; } }`)
	SetX!Declaration visited;
	bool visit(ref Dependency dep){
		foreach(x;dep.dependencies){
			if(x in visited) continue;
			visited.insert(x);
			if(!sc.dependencyTracked(x)) continue;
			auto xdep=sc.getDependency(x);
			if(xdep.isTop?!mentionedAfter(x,at,false,through):visit(xdep)) return true;
		}
		return false;
	}
	return !dep.isTop&&visit(dep);
}
static if(language==silq)
private void forgetBeforeReturningLoop(Expression loop,Scope sc){ // (the variables that neither a loop with returns nor the code after it mentions are forgotten at their last uses, not at the returns, as the loop can change what they depend on, e.g., `t` for `t:=!a; while k<3{ if k=n{ return a; } a:=H(a); k+=1; }`; also for a loop with branches that abort, where `a:=H(a); assert(false);` can change it)
	import ast.looplowering:containsReturn,containsAbort;
	if(!containsReturn(loop)&&!containsAbort(loop)) return;
	Declaration[] unused;
	foreach(d;sc.rnsymtab.liveValues()){
		if(!cast(VarDecl)d||!d.name||d.isSemError()||!d.scope_||d.scope_.getFunction() !is sc.getFunction()) continue;
		auto type=typeForDecl(d);
		if(!type||type.isClassical()||!sc.canSplit(d)||sc.isConst(d)||typeConstBlocked(d,sc)||!sc.dependencyTracked(d)||sc.getDependency(d).isTop) continue;
		auto dep=sc.getDependency(d);
		if(!mentionedAfter(d,sc,false,loop)&&!dependsOnForgotten(dep,sc,sc,loop)) unused~=d;
	}
	for(bool changed=true;changed;){ // (those that depend on others first)
		changed=false;
		foreach(ref d;unused) if(d&&sc.rnsymtab.get(d.getId,null) is d&&!unused.any!(e=>e&&e !is d&&sc.dependencyTracked(e)&&d in sc.getDependency(e).dependencies)&&sc.lastUses.canForget(d,false,false)){
			sc.lastUses.forget(d,false);
			sc.clearConsumed();
			d=null;
			changed=true;
		}
	}
}
FixedPointIterState startFixedPointIteration(Expression loop,Scope sc,ref StmFlags flags){
	static if(language==silq) forgetBeforeReturningLoop(loop,sc);
	auto restoreable=shouldLowerLoop(loop,sc);
	auto origStateSnapshot=sc.getStateSnapshot(restoreable);
	auto r=FixedPointIterState(origStateSnapshot,flags,origStateSnapshot,flags,origStateSnapshot,flags);
	r.restoreable=restoreable;
	return r;
}
struct DummyAnalysisData{
	MapX!(Declaration,Declaration) dummies; // candidate -> dummy placeholder
	bool contextPushed=false;
}
Declaration[] dummyAnalysisCandidates(Scope sc, ref Scope.ScopeState prevState, BlockScope oldLoopScope){
	if(!oldLoopScope) return [];
	Declaration[] result;
	SetX!Declaration consumedOuterSet;
	SymbolTable allDecls=sc.rnsymtab.dup;
	foreach(decl;oldLoopScope.consumedOuter){
		if(!decl||cast(DeadDecl)decl) continue;
		consumedOuterSet[decl]=[];
		allDecls[decl.getId]=decl;
	}
	foreach(id,decl;allDecls){
		if(cast(DeadDecl)decl||decl.isSemError()) continue;
		auto type=typeForDecl(decl);
		if(!type||type.isClassical()) continue;
		bool mayChange=!!(decl in consumedOuterSet);
		if(!mayChange) mayChange=decl.splitInto.any!(d=>d.scope_ is oldLoopScope);
		if(!mayChange) continue;
		if(!prevState.loopEntryCanForget(decl.getId)) continue;
		result~=sc.rnsymtab.get(decl.getId,decl);
	}
	return result;
}
DummyAnalysisData prepareDummyAnalysis(Scope sc, Declaration[] candidates){
	DummyAnalysisData data;
	if(!candidates.length) return data;
	foreach(liveDecl;candidates){
		auto dummyId=mk!Identifier(liveDecl.loc,freshName());
		auto dummyDecl=mk!VarDecl(liveDecl.loc,dummyId);
		dummyDecl.sstate=SemState.completed;
		data.dummies[liveDecl]=dummyDecl;
		auto dep=Dependency(false,SetX!Declaration.init);
		dep.dependencies.insert(dummyDecl);
		sc.addDependency(liveDecl,dep); // joins the placeholder into the current dependency
	}
	sc.pushDummyWitnessContext(data.dummies);
	data.contextPushed=true;
	return data;
}
MapX!(Declaration,Declaration) collectDummyResults(Scope sc, ref FixedPointIterState state, ref DummyAnalysisData data, Declaration[] candidates)in{
	assert(data.contextPushed);
}do{
	auto context=sc.popDummyWitnessContext();
	SetX!Declaration dummySet;
	foreach(v,vprime;context.dummies) dummySet[vprime]=[];
	void resolveTransitively(ref Dependency dep){
		if(dep.isTop) return;
		SetX!Declaration visited;
		Declaration[] worklist;
		foreach(x;dep.dependencies) worklist~=x;
		while(worklist.length){
			auto decl=worklist[$-1];
			worklist=worklist[0..$-1];
			if(decl in visited) continue;
			visited[decl]=[];
			foreach(v,vprime;context.dummies)
				if(decl is vprime)
					context.results[v]=v;
			if(auto cdep=context.consumedDeps.getPtr(decl)){
				if(!cdep.isTop)
					foreach(x;cdep.dependencies) worklist~=x;
			}
		}
	}
	void scanLastUses(ref imported!"ast.lastuse".LastUses lastUses){
		alias LastUse=imported!"ast.lastuse".LastUse;
		foreach(decl,lu;lastUses.entries){
			if(lu.kind==LastUse.Kind.synthesizedForget)
				resolveTransitively(lu.dep);
		}
		foreach(decl,lus;lastUses.retired){
			foreach(lu;lus)
				if(lu&&lu.kind==LastUse.Kind.synthesizedForget)
					resolveTransitively(lu.dep);
		}
	}
	scanLastUses(sc.lastUses);
	foreach(ref dep;context.reconstructed) resolveTransitively(dep);
	if(state.loopScope) scanLastUses(state.loopScope.lastUses);
	if(state.forgetScope) scanLastUses(state.forgetScope.lastUses);
	if(auto fd=sc.getFunction()){
		foreach(candidate;candidates)
			if(candidate.getId in fd.loweredConstIds)
				context.results[candidate]=candidate;
	}
	for(bool changed=true;changed;){
		changed=false;
		auto before=context.results.length;
		foreach(candidate;candidates){
			if(candidate !in context.results) continue;
			if(auto cur=sc.rnsymtab.get(candidate.getId,null)){
				auto dep=sc.getDependency(cur);
				resolveTransitively(dep);
			}
		}
		if(context.results.length!=before) changed=true;
		SetX!Id resultIds;
		foreach(v;context.results.byValue) resultIds.insert(v.getId);
		foreach(ref entry;context.nestedLoopEntries) if(entry[0] in resultIds) resolveTransitively(entry[1]);
		if(context.results.length!=before) changed=true;
		foreach(ref carried;context.nestedLoopCarried){
			if(!carried.any!(id=>!!(id in resultIds))) continue;
			foreach(candidate;candidates){
				if(candidate.getId in carried && candidate !in context.results){
					context.results[candidate]=candidate;
					changed=true;
				}
			}
		}
	}
	return context.results;
}
void restoreDummyDeps(Scope sc, ref DummyAnalysisData data){
	foreach(decl,dummy;data.dummies)
		sc.substituteDependency(dummy,Dependency(false));
}

private bool hasElements(Expression type){ // (of a common type, see `ForContainer.elementType`)
	auto ty=unfoldTypeVariables(type);
	if(cast(VectorTy)ty||cast(ArrayTy)ty||isEmpty(ty)) return true;
	auto tt=cast(TupleTy)ty;
	return tt&&(!tt.length||!!combineComponents(tt,bottom));
}
ForAggregate forAggregateSemantic(ForAggregate aggr,ExpSemContext context,ForExp fe){
	auto sc=context.sc;
	if(auto range=aggr.isRange){
		range.left=expressionSemantic(range.left,context.nestConst);
		propErr(range.left,fe);
		static if(language==silq) sc.clearConsumed();
		if(range.left.isSemCompleted() && !isSubtype(range.left.type, ℝ(true))){
			sc.error(format("lower bound for loop variable should be a classical number, not `%s`",range.left.type),range.left.loc);
			fe.setSemError();
		}
		if(range.step){
			range.step=expressionSemantic(range.step,context.nestConst);
			propErr(range.step,fe);
			if(range.step.isSemCompleted() && !isSubtype(range.step.type, ℤt(true))){
				sc.error(format("step should be a classical integer, not `%s`",range.step.type),range.step.loc);
				fe.setSemError();
			}
		}
		range.right=expressionSemantic(range.right,context.nestConst);
		propErr(range.right,fe);
		static if(language==silq) sc.clearConsumed();
		if(range.right.isSemCompleted() && !isSubtype(range.right.type, ℝ(true))){
			sc.error(format("upper bound for loop variable should be a classical number, not `%s`",range.right.type),range.right.loc);
			fe.setSemError();
		}
		return ForAggregate(range);
	}else if(auto cnt=aggr.isContainer()){
		cnt.e=expressionSemantic(cnt.e,context.nestConsumed);
		cnt.e=openOperand(cnt.e,context.nestConsumed);
		if(cnt.e.isSemCompleted()&&!cnt.e.isSemError()&&!hasElements(cnt.e.type)){
			sc.error(format("cannot iterate over value of type `%s`",cnt.e.type),cnt.loc);
			if(isSubtype(cnt.e.type,ℤt(true))&&cnt.e.type!=Bool(true)) sc.note(format("did you mean to write `0..%s`?",cnt.loc.rep),cnt.loc);
			else if(auto ty=isFixedIntTy(cnt.e.type)){
				auto bits=ty.bits.copy();
				bits.brackets=0;
				sc.note(format("use `%s as %s𝔹^%s` to iterate over its bits",cast(Identifier)cnt.e?cnt.loc.rep:"("~cnt.loc.rep~")",ty.isClassical?"!":"",cast(Identifier)bits||cast(LiteralExp)bits?bits.toString():"("~bits.toString()~")"),cnt.loc);
			}
			cnt.e.setSemForceError();
		}
		propErr(cnt.e,fe);
		return ForAggregate(cnt);
	}else{
		sc.error("for aggregate not supported yet",fe.aggr.loc);
		fe.setSemError();
		return fe.aggr;
	}
}

// TODO: supertypes for define and assign?

Declaration[] loopConstForgetCandidates(Scope sc,NestedScope bodyScope){ // (those whose last uses in the body exist, in the order of the table: the last use of another variable in the body is the one before the loop, which stays its last use after the loop)
	Q!(size_t,Declaration)[] used;
	foreach(cdecl,lu;bodyScope.lastUses.entries){
		size_t pos;
		if(!sc.rnsymtab.tryGetPosition(cdecl.getId,pos)) continue;
		auto decl=sc.rnsymtab.get(cdecl.getId,null);
		if(bodyScope.getSplit(decl) is cdecl) used~=q(pos,decl);
	}
	sort!"a[0]<b[0]"(used);
	Declaration[] result;
	foreach(e;used){
		auto decl=e[1];
		if(cast(DeadDecl)decl||decl.isSemError()) continue;
		if(decl.isToplevelDeclaration()) continue;
		auto type=typeForDecl(decl);
		if(!type) continue;
		auto cdecl=bodyScope.getSplit(decl);
		if(!bodyScope.lastUses.canForget(cdecl,true,false)) continue;
		result~=decl;
	}
	return result;
}
Declaration[] abortingLoopBodyForgetCandidates(Scope sc,BlockScope bodyScope){ // (after the merge of a loop whose body aborts on every path, see `BlockScope.returningBeforeContinuation`: also the variables whose versions the body forgets or consumes, e.g., `o` in `while c { y:=dup(o); x:=H(x); forget(y); assert(false); }` after `o:=dup(x);`, as the code after the loop continues the path that does not run the body, where the loop is the last use of the version before it)
	Declaration[] result;
	if(!bodyScope||!bodyScope.returningBeforeContinuation) return result;
	Q!(size_t,Declaration)[] used;
	foreach(cdecl,lu;bodyScope.lastUses.entries){
		size_t pos;
		if(!sc.rnsymtab.tryGetPosition(cdecl.getId,pos)) continue;
		auto decl=sc.rnsymtab.get(cdecl.getId,null);
		auto origin=cdecl;
		while(origin.splitFrom&&origin.scope_ is bodyScope) origin=origin.splitFrom;
		if(decl is origin||decl.isDerivedFrom(origin)) used~=q(pos,decl);
	}
	sort!"a[0]<b[0]"(used);
	foreach(i,e;used){
		if(i&&used[i-1][0]==e[0]) continue;
		auto decl=e[1];
		if(cast(DeadDecl)decl||decl.isSemError()||decl.isToplevelDeclaration()) continue;
		if(!typeForDecl(decl)||!sc.canSplit(decl)||!sc.dependencyTracked(decl)||sc.getDependency(decl).isTop) continue; // (uncomputation would not be possible here either)
		result~=decl;
	}
	return result;
}

// anchor variables that are redefined within a loop body by giving them a last use just after the loop terminates
Declaration[] pinnedLoopMergeForgetCandidates(Scope sc,BlockScope loopScope,BlockScope forgetScope,Q!(BlockScope,BlockScope)[] earlier=null){
	alias LastUse=imported!"ast.lastuse".LastUse;
	Declaration[] result;
	if(!loopScope||!forgetScope) return result;
	auto iterations=earlier~q(loopScope,forgetScope); // (also the merges of the earlier iterations, whose versions the later ones can keep, e.g., where the type of a variable decays in the first iteration only, see `decayTypeMentions`)
	Q!(size_t,Declaration)[] merged; // (only the merges of the scopes of the loop have last uses whose nested scopes are those, in the order of the table)
	foreach(it;iterations) foreach(lu;it[0].mergeLastUses){
		if(!lu.decl||!lu.nestedScopes.any!(nsc=>nsc is it[1])) continue;
		size_t pos;
		if(sc.rnsymtab.tryGetPosition(lu.decl.getId,pos)) merged~=q(pos,sc.rnsymtab.get(lu.decl.getId,null));
	}
	sort!"a[0]<b[0]"(merged);
	foreach(i,e;merged){
		if(i&&merged[i-1][0]==e[0]) continue;
		auto decl=e[1];
		if(cast(DeadDecl)decl||decl.isSemError()) continue;
		if(decl.isToplevelDeclaration()) continue;
		auto type=typeForDecl(decl);
		if(!type) continue;
		auto lastUse=sc.lastUses.here(decl);
		while(lastUse&&lastUse.kind==LastUse.Kind.lazySplitSink) lastUse=lastUse.forwardTo; // (e.g., from the nested scopes of the condition of a `while` loop on the path that exits it, e.g., `false||k<2`)
		if(!lastUse||lastUse.kind!=LastUse.Kind.constPinned) continue;
		if(!iterations.any!(it=>lastUse.nestedScopes.any!(nsc=>nsc is it[0])&&lastUse.nestedScopes.any!(nsc=>nsc is it[1]))) continue;
		if(!sc.canSplit(decl)) continue;
		if(!sc.dependencyTracked(decl)) continue;
		if(sc.getDependency(decl).isTop) continue; // uncomputation would not be possible here either
		result~=decl;
	}
	return result;
}
// anchor the variables that the discarded analysis of a lowered loop uses but the lowered code does not (`restoreSnapshot` pins their last uses)
Declaration[] discardedLoopForgetCandidates(Scope sc){
	alias LastUse=imported!"ast.lastuse".LastUse;
	Declaration[] result;
	foreach(_,decl;sc.rnsymtab){
		if(cast(DeadDecl)decl||decl.isSemError()) continue;
		if(decl.isToplevelDeclaration()) continue;
		auto lastUse=sc.lastUses.here(decl);
		if(!lastUse||!lastUse.discarded||lastUse.kind!=LastUse.Kind.constPinned) continue;
		if(!sc.canSplit(decl)) continue;
		if(!sc.dependencyTracked(decl)) continue;
		if(sc.getDependency(decl).isTop) continue;
		result~=decl;
	}
	return result;
}
Expression anchorLoopConstForgets(Scope sc,Expression loopExp,scope Declaration[] candidates,BlockScope loopScope=null,BlockScope forgetScope=null,bool lowered=false,Q!(BlockScope,BlockScope)[] earlier=null){
	if(lowered&&sc.inUnreachableCode()) return loopExp; // (code that does not run does not forget its variables, see `Scope.inUnreachableCode`: the forgets would be in the code, e.g., in a `let` expression whose value a type has as well, see `lowersLoops`)
	CompoundExp wrapper=null;
	SetX!Id consumedByError; // (error recovery: the variables that erroneous expressions in the loop consume and that it does not define again without errors are not anchored and are erroneous after it, e.g., `x` in `repeat 1 { g(x); }` for an undefined `g`, also where it defines them again with errors, e.g., `x` in `repeat 3 { x:=tqx(x); }`)
	if(loopExp.isSemError()){
		import ast.reverse: definedIdentifiers,nameOf;
		SetX!Id defined;
		foreach(e;loopExp.subexpressions) if(auto de=cast(DefineExp)e) if(!de.isSemError()) foreach(id;definedIdentifiers(de)) defined.insert(nameOf(id));
		foreach(e;loopExp.subexpressions) if(auto id=cast(Identifier)e) if(id.erroneousUse&&!id.constLookup&&nameOf(id) !in defined) consumedByError.insert(nameOf(id));
	}
	void anchor(Declaration decl){
		if(decl.name&&decl.name.id in consumedByError){
			if(auto cur=sc.rnsymtab.get(decl.getId,null)) if(!cast(DeadDecl)cur) cur.setSemForceError();
			return;
		}
		auto cur=sc.rnsymtab.get(decl.getId,null);
		if(!cur||cur !is decl&&!cur.isDerivedFrom(decl)) return;
		decl=cur; // (e.g., the version merged from the path that skips a loop whose body diverges)
		if(decl.isSemError()) return;
		if(sc.lastUses.canForget(decl,true,false)) return;
		auto use=mk!Identifier(loopExp.loc,decl.getName);
		use.scope_=sc;
		use.meaning=decl;
		use.constLookup=true;
		use.byRef=true;
		use.type=use.typeFromMeaning;
		if(!use.type) return;
		use.setSemCompleted();
		if(!wrapper){
			wrapper=new CompoundExp([loopExp]);
			wrapper.loc=loopExp.loc;
			wrapper.type=definitelyReturns(loopExp)?bottom:unit; // (e.g., `while true` loops)
			if(loopExp.isSemError()) wrapper.setSemError();
			else wrapper.setSemCompleted();
		}
		Expression parent=wrapper;
		sc.lastUses.constUse(use,parent,true,false);
	}
	foreach(decl;candidates) anchor(decl);
	foreach(decl;pinnedLoopMergeForgetCandidates(sc,loopScope,forgetScope,earlier)) anchor(decl);
	foreach(decl;abortingLoopBodyForgetCandidates(sc,loopScope)) anchor(decl);
	if(lowered) foreach(decl;discardedLoopForgetCandidates(sc)) anchor(decl);
	return wrapper?wrapper:loopExp;
}
Mentions mentionsOf(Expression e){ // (the variables that a branch or a loop body that diverges mentions, see `closeUnreachable`)
	auto r=new Mentions;
	foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) r.add(id.meaning?id.meaning.getId:id.id);
	return r;
}
static if(language==silq){
private Id[] readElements; // (the variables of the loop or the vector comprehension over the components of a vector whose body ends, if it does not consume them, see `readVector`)
private Expression consumingUse(Expression[] code,Id[] names,bool copied=false){ // (of a variable of `names` in the analyzed code, or `null` if it only reads and forgets them; `copied`: also of an implicit copy)
	SetX!Expression forgotten;
	foreach(e;code) foreach(x;e.subexpressions) if(auto fe=cast(ForgetExp)x) foreach(y;fe.var.subexpressions) forgotten.insert(y);
	foreach(e;code) foreach(x;e.subexpressions){
		if(x in forgotten) continue;
		if(auto id=cast(Identifier)x){ if(id.meaning&&id.meaning.name&&names.canFind(id.meaning.name.id)&&!id.constLookup&&(copied||!id.implicitDup)) return id; }
		else if(auto fd=cast(LambdaExp)x?(cast(LambdaExp)x).fd:cast(FunctionDef)x) if(fd.capturedDecls.any!(d=>d.name&&names.canFind(d.name.id)&&fd.isConsumedCapture(d))) return x;
	}
	return null;
}
private bool readLoop(Scope sc,scope bool delegate(ForExp) selects){ // (the function around `sc` is analyzed again with a copy of the vector over which the loop or the vector comprehension that `selects` selects iterates, e.g., `for x in dup(xs){ y⊕=x; }` for `for x in xs{ y⊕=x; }`, whose components are forgotten; false if it is not possible)
	if(refreshPending||sc.handler.suppress) return false;
	static FunctionDef functionAt(Scope sc){ // (of the program, see `refreshDefinition`)
		auto fd=sc?sc.getFunction():null;
		while(fd&&(fd.elementOf||Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes)) fd=fd.scope_?fd.scope_.getFunction():null;
		return fd;
	}
	static Identifier variableOf(Expression e){ // (`null` if `e` is not one or a component of one)
		e=unwrap(e);
		if(auto idx=cast(IndexExp)e) return variableOf(idx.e);
		if(auto sl=cast(SliceExp)e) return variableOf(sl.e);
		if(auto fe=cast(FieldExp)e) return variableOf(fe.e);
		return cast(Identifier)e;
	}
	static Expression bodyOf(FunctionDef fd){ return fd.erpStage==2&&fd.erpOrigBody_?fd.erpOrigBody_:fd.origBody_; }
	Identifier variable=null;
	bool change(Expression x,bool find){
		auto vfe=cast(VectorForExp)x;
		auto fe=vfe?vfe.fe:cast(ForExp)x;
		if(!fe||!fe.aggr.isContainer()||!selects(fe)) return false;
		auto vector=fe.aggr.isContainer();
		if(find){
			variable=variableOf(vector.e);
			return true;
		}
		vector.e=mk!CallExp(vector.e.loc,mk!Identifier(vector.e.loc,Id.s!"dup"),vector.e,false,false);
		fe.aggr=ForAggregate(vector);
		fe.readsVector=true;
		if(vfe) vfe.asLoops=true;
		return true;
	}
	auto fd=functionAt(sc);
	if(!fd||!changeCode(bodyOf(fd),x=>change(x,true))||!variable) return false;
	while(fd&&fd.capturedDecls.any!(d=>d.name&&d.name.id==variable.id&&fd.isConsumedCapture(d))) fd=functionAt(fd.scope_); // (the function that defines the variable, as the other ones capture it in another way)
	if(!fd||fd.errorsBeforeAnalysis<0||sc.handler.errorsHere!=fd.errorsBeforeAnalysis||!changeCode(bodyOf(fd),x=>change(x,false))) return false;
	refreshPending=fd;
	sc.handler.suppress++;
	return true;
}
bool readVector(Declaration element,Scope sc){ // (the body of a loop or of a vector comprehension neither consumes the component `element` of a vector, nor can it be forgotten, see `readLoop`)
	if(!element.name||!readElements.canFind(element.name.id)||!element.loc.rep.ptr) return false;
	return readLoop(sc,(ForExp fe){
		bool r=false;
		foreach(e;only(cast(Expression)fe.var,fe.pattern)) if(e) walkIdentifiers(e,(Identifier id){ r|=id.loc.rep.ptr is element.loc.rep.ptr; });
		return r;
	});
}
private bool readEnclosingVector(Identifier use,DeadDecl[] failures,Scope sc){ // (the body of a loop or of a vector comprehension over the components of a vector also uses the vector, e.g., `xs` in `for x in xs{ for y in xs{ … } }`, see `readLoop`)
	auto cd=failures.length?cast(ConsumedDecl)failures[0]:null;
	if(!cd||!cd.use.loc.rep.ptr||!use.loc.rep.ptr) return false;
	return readLoop(sc,(ForExp fe){
		auto vector=cast(Identifier)unwrap(fe.aggr.isContainer().e);
		bool r=false;
		if(vector&&vector.loc.rep.ptr is cd.use.loc.rep.ptr) walkIdentifiers(fe.bdy,(Identifier id){ r|=id.loc.rep.ptr is use.loc.rep.ptr; });
		return r;
	});
}
}
string vectorName(Location vector){ // (for messages)
	import std.uni:isAlphaNum;
	return vector.rep.length&&vector.rep.all!(c=>c.isAlphaNum||c=='_')?"`"~vector.rep~"`":"this vector";
}
string consumesVector(Location vector){ return "consumes "~vectorName(vector); }
void explainUnconsumed(IteExp ite,Scope sc){ // (as the following, for the branches of a conditional)
	bool consumed=false,other=!sc.unconsumed.length;
	foreach(u;sc.unconsumed){
		if(!u.missing) other=true;
		else if(sc.declaredBeforeMerge(u.decl)) consumed=true;
		else sc.note(format("`%s` is declared in only one branch, which has to consume it",u.decl.getName),ite.loc);
	}
	if(consumed) sc.note(ite.filter?"only consumed if this filter holds":"consumed in only one branch of this conditional",ite.loc);
	if(other) sc.note("trying to merge branches of this if expression",ite.loc);
}
void explainUnconsumed(Expression loopExp,string kind,Scope sc){ // (why the variables that the merge of the iterations of a loop reported have to be consumed)
	auto fe=cast(ForExp)loopExp;
	bool outer=!sc.unconsumed.length;
	foreach(u;sc.unconsumed){
		static if(language==silq) if(fe&&fe.elementNames.canFind(u.decl.name.id)){
			auto vector=fe.aggr.isRange.left.loc;
			if(fe.readsVector) sc.note(format(fe.comprehension?"the vector comprehension iterates over the components of %s, which it cannot change":"the loop iterates over the components of %s, which its body cannot change",vectorName(vector)),vector);
			else sc.note(format("the %s %s, so each iteration has to consume `%s`",fe.comprehension?"vector comprehension":"loop",consumesVector(vector),u.decl.getName),vector);
			continue;
		}
		if(!sc.declaredBeforeMerge(u.decl)) sc.note(format("`%s` is declared within the loop, so each iteration has to consume it",u.decl.getName),loopExp.loc);
		else outer=true;
	}
	if(!outer) return;
	if(fe&&fe.comprehension) sc.note("the elements are evaluated for each iteration of this `for`, which cannot consume other variables",loopExp.loc);
	else sc.note("possibly consumed in "~kind~" loop",loopExp.loc);
}
// Common tail for one iteration of a loop (for/while/repeat).
bool finalizeLoopIteration(
	ref FixedPointIterState state,
	Scope sc,
	ref StmFlags flags,
	CompoundExp bdy,
	Expression loopExp,
	string kind,
	ref Declaration[] constForgets,
	ref bool anyDeferredSpecificityCheck,
	bool noNextIteration=false // (e.g., the reset of a `do`-`while` loop returns)
){
	propErr(bdy,loopExp);
	auto returns=definitelyReturns(bdy)||noNextIteration;
	auto bsc=bdy.blscope_;
	static if(language==silq) bsc.returningBeforeContinuation=returns&&!noNextIteration&&(!containsReturn(bdy)||bsc.completesNoIteration)&&!sc.quantumControlled&&!insideDoWhileBody(sc)&&sc.returnInBodyBlocks(); // (a body that aborts on every path, or returns on every path, decided before its analysis, see `BlockScope.completesNoIteration`: the code after the loop continues the path that does not run it, as after a conditional whose branch aborts or returns, see `statementSemanticImpl(IteExp)`, and as the conditional that `--remove-loops` lowers the loop to)
	constForgets=loopConstForgetCandidates(sc,bsc);
	static if(language==silq){
		auto readBefore=readElements;
		scope(exit) readElements=readBefore;
		auto fe=cast(ForExp)loopExp;
		auto start=fe?fe.elementNames.length>1?2:1:0; // (after the definitions of the variables, see `statementSemanticImpl(ForExp)`)
		readElements=[];
		if(fe&&fe.elementNames.length&&bdy.s.length>=start){
			auto use=consumingUse(bdy.s[start..$],fe.elementNames,fe.readsVector);
			if(!use) readElements=fe.elementNames;
			else if(fe.readsVector&&!bdy.isSemError()){
				auto vector=fe.aggr.isRange.left.loc;
				auto id=cast(Identifier)use;
				sc.error(id?format("cannot consume `%s`, as the body of the loop also uses %s",id.displayName,vectorName(vector)):format("cannot consume a component of %s, as the body of the loop also uses it",vectorName(vector)),use.loc);
				sc.note(format("iterate over %s instead, if each iteration should consume a copy",vectorName(vector)=="this vector"?"a copy":"`dup("~vector.rep~")`"),vector);
				loopExp.setSemError();
			}
		}
	}
	if(sc.mergeLoop(returns,state.forgetScope,bsc,noNextIteration?null:mentionsOf(bdy))){
		explainUnconsumed(loopExp,kind,sc);
		loopExp.setSemError();
	}
	if(state.forgetScope.forgottenVars.any!(d=>d.isLinear())){
		sc.error("variables potentially consumed multiple times in "~kind~" loop",loopExp.loc);
		foreach(decl;state.forgetScope.forgottenVars.filter!(d=>d.isLinear()))
			sc.note(format("variable `%s`",decl.name),decl.loc);
		loopExp.setSemError();
	}
	anyDeferredSpecificityCheck|=bsc.loopDeferredSpecificityCheck;
	static if(language==silq) state.annotationsWeakened=shouldLowerLoop(loopExp,sc)&&inferredAnnotations(sc)!=state.annotationsBefore;
	state.endIteration(sc,flags,bdy);
	return returns;
}
bool loopIterationConverged(CompoundExp bdy,Expression loopExp,bool returns,ref FixedPointIterState state){
	if(bdy.isSemError()||loopExp.isSemError()) return true;
	static if(language==silq) if(state.annotationsWeakened) return false;
	return returns||state.converged;
}
static if(language==silq) Annotation[] inferredAnnotations(Scope sc){ // (of the functions around `sc` whose annotations the analysis infers, which the calls in their bodies weaken, see `satisfyRestriction`)
	Annotation[] r;
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null)
		if(fd.inferAnnotation) r~=fd.annotation;
	return r;
}
// The first iteration of a loop that contains loops analyzes them with a single iteration each, as its result usually
// only determines the state at the start of the next iteration (otherwise, the iterations of nested loops multiply)
struct LoopIterations{
	Scope sc;
	bool outer; // (inside such an iteration)
	bool nested;
	bool cutShort; // (stopped before the fixed point, in such an iteration)
	int n=0;
	bool complete=false; // (the iterations do not skip branches any more, see `skipNeverTaken`)
	bool dropping=false; // (after them, if branches cannot run in any iteration, another one skips them again, so that the loop does not have them any more, e.g., for the lowering, which would log values whose types have impossible lengths)
	BlockScope lsc;
	this(Scope sc,Expression bdy){
		this.sc=sc;
		for(auto s=sc;s;s=s.parentScope()){
			if(cast(FunctionScope)s) break;
			if(auto bs=cast(BlockScope)s) if(bs.isLoopBody&&bs.speculative) outer=true;
		}
		foreach(x;bdy.subexpressions) if(isLoopStatement(x)){ nested=true; break; }
	}
	void setup(BlockScope lsc){
		this.lsc=lsc;
		lsc.speculative=outer||nested&&n++==0;
		lsc.skipsNeverTaken=!complete||dropping;
		lsc.dropsNeverTaken=dropping;
	}
	void adjust(ref bool converged,bool error,bool deferred){
		if(outer){
			if(!converged) cutShort=true;
			if(!converged||deferred){ // (the result may differ from the fixed point)
				for(auto s=sc;s;s=s.parentScope()){
					if(cast(FunctionScope)s) break;
					if(auto bs=cast(BlockScope)s) if(bs.isLoopBody&&bs.speculative) bs.cutShort=true;
				}
			}
			converged=true;
		}else if(nested&&n==1){
			if(lsc.cutShort&&!error) converged=false;
			n++;
		}
		if(converged&&!error&&(complete?!dropping&&lsc.neverTaken:lsc.skippedNeverTaken)&&!skipsNeverTaken(sc)){ // (not within an iteration of another loop that can skip branches as well)
			if(complete) dropping=true;
			complete=true;
			converged=false;
		}
	}
}
bool isLoopStatement(Expression e){
	static if(language==silq) if(cast(DoWhileExp)e) return true;
	return cast(ForExp)e||cast(WhileExp)e||cast(RepeatExp)e;
}
// Whether `sc` is inside a loop body of the function it belongs to.
bool insideDoWhileBody(Scope sc){ // (the innermost loop body around `sc` is the body of a `do`-`while` loop)
	for(auto s=sc;s;s=s.parentScope()){
		if(cast(FunctionScope)s) break;
		if(auto bs=cast(BlockScope)s) if(bs.isLoopBody) return bs.isDoWhileBody;
	}
	return false;
}
bool insideLoopBody(Scope sc){
	for(auto s=sc;s;s=s.parentScope()){
		if(cast(FunctionScope)s) break;
		if(auto bs=cast(BlockScope)s) if(bs.isLoopBody) return true;
	}
	return false;
}
// Whether the loop statement analyzed in `sc` should be lowered (and the dummy
// dependency analysis preceding the lowering be performed) on this pass.
//
// A loop nested inside another loop's body is never lowered in place. This both
// skips the fixed-point iterations of the enclosing loop and the enclosing
// loop's final iteration: the lowering of the enclosing loop copies the nested
// loop (without semantic information) into the body of the generated recursive
// function, where it is analyzed and lowered on its own. This way, each loop is
// lowered exactly once, at its final position. (Lowering nested loops in place
// instead would mean that the code generated for them is copied and re-analyzed
// as part of the enclosing lowering, duplicating the work and re-resolving the
// identifiers the lowering synthesized in a context with different shadowing.
// Note that lowering cannot simply be skipped while the scope is in inference
// mode: functions generated by the lowering itself have inferred return types
// that are finalized through type-update callbacks, without any further
// analysis pass in which a deferred lowering could still happen.)
bool shouldLowerLoop(Expression loop,Scope sc){
	if(!removesLoop(loop,sc)) return false;
	static if(language==silq) for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null) if(fd.captureReanalysis) return false; // (the function is analyzed again, as this analysis did not see from the start that it consumes a capture, e.g., `k` in `for i in 0..2{ k:=f(n-1); }` with a recursive call that reads `k`)
	return lowersLoop(loop,sc)&&!insideLoopBody(sc);
}
static if(language==silq)
bool inReversalSource(FunctionDef fd){ // (see `FunctionDef.reversalSource`)
	for(auto f=fd;f;f=f.scope_?f.scope_.getFunction():null) if(f.reversalSource) return true;
	return false;
}
else bool inReversalSource(FunctionDef fd){ return false; }
bool removesLoop(Expression loop,Scope sc){ // (with `--remove-loops`, or in a function that the reversal analyzes again)
	return inReversalSource(sc.getFunction())?ast.looplowering.containsReturn(loop):astopt.removeLoops;
}
bool lowersLoop(Expression loop,Scope sc){ // (`--remove-loops` lowers the loop at `sc`, or the enclosing loop, see `shouldLowerLoop`)
	if(auto fd=sc.getFunction()) if(fd.keepLoops||inReversalSource(fd)&&!ast.looplowering.containsReturn(loop)) return false;
	for(auto s=sc;s;s=s.parentScope()) if(s.droppedCodeAnalysis) return false; // (code that the lowering drops, e.g., a loop with a quantum-controlled `return` at its end, which has no continuation there, see `unreachableSemantic`)
	static if(language==silq) for(auto s=sc;s;s=s.parentScope()) if(s.copiedLengthAnalysis) return false; // (see `lengthWithoutUse`)
	static if(language==silq) if(sc.getWithTransTrial()) return false; // (the trial finds the components that the transformation borrows by its statements, see `prepareWithTransReplacements`)
	static if(language==silq){
		bool inLet=false;
		for(auto bs=cast(BlockScope)sc;bs&&!inLet;bs=cast(BlockScope)bs.parent) inLet=bs.isLetBody||!!bs.typeBoundary;
	}else enum inLet=false;
	if(sc.inUnreachableCode()&&!inLet) return false; // (code that does not run, which the code generator drops; not a `let` expression, whose value can be part of types, which the code generator computes where they are used, e.g., in the return type of a function that only the code after an abort determines, or the length of a vector after a statement of the `let` that aborts)
	return true;
}
// Run the final ("mode-(b)") loop iteration with `loopFinalPass` set, together
// with the dummy dependency analysis of the loop-lowering pass when applicable.
// The final iteration runs if a specificity check was deferred during inference,
// or if the loop is about to be lowered and has a candidate for the dummy
// analysis.
void runFinalLoopIteration(T)(
	T loop, Scope sc, ref StmFlags flags, ref FixedPointIterState state, ref CompoundExp bdy,
	string kind, ref Declaration[] constForgets, ref bool anyDeferredSpecificityCheck,
	scope void delegate(BlockScope) setupIter=null, scope void delegate() checkAfterBody=null,
	scope bool delegate() noNextIteration=null,
){
	bool lowerThisPass=shouldLowerLoop(loop,sc);
	if(loop.isSemError()||bdy.isSemError()) return;
	Declaration[] candidates;
	auto singleIteration=definitelyReturns(bdy); // (lowered as an `if` statement for the first iteration, which passes no variables to a recursive function, see `lowerLoopImpl`)
	if(lowerThisPass){
		if(!singleIteration) candidates=dummyAnalysisCandidates(sc,state.prevStateSnapshot,state.loopScope);
	}else if((astopt.removeLoops||inReversalSource(sc.getFunction()))&&insideLoopBody(sc)&&sc.dummyWitnessActive&&!singleIteration){
		// This loop will be lowered as part of the body of the recursive function
		// generated for an enclosing loop whose dummy analysis is currently in
		// progress; report which variables it carries (see `noteNestedLoopCarried`).
		SetX!Id carried;
		Q!(Id,Dependency)[] entries;
		foreach(candidate;dummyAnalysisCandidates(sc,state.prevStateSnapshot,state.loopScope)){
			auto id=candidate.getId;
			carried.insert(id);
			auto dep=state.prevStateSnapshot.loopEntryDependency(id);
			if(!dep.isTop) entries~=q(id,sc.expandDependency(dep));
		}
		sc.noteNestedLoopCarried(carried,entries);
	}
	if(!anyDeferredSpecificityCheck&&!candidates.length) return;
	state.beginIteration();
	auto dummyData=prepareDummyAnalysis(sc,candidates);
	Expression.CopyArgs cargs={preserveSemantic: true};
	auto drops=state.loopScope&&state.loopScope.dropsNeverTaken;
	bdy=loop.bdy.copy(cargs);
	static if(is(T==DoWhileExp)) auto lsc=bdy.blscope_=state.makeScopes(sc);
	else auto lsc=bdy.blscope_=state.makeScopes(sc,bdy);
	lsc.loopFinalPass=true;
	lsc.skipsNeverTaken=lsc.dropsNeverTaken=drops; // (see `LoopIterations`)
	if(setupIter) setupIter(lsc);
	bdy=compoundExpSemantic(bdy,sc,flags);
	assert(!!bdy);
	if(checkAfterBody) checkAfterBody();
	finalizeLoopIteration(state,sc,flags,bdy,loop,kind,constForgets,anyDeferredSpecificityCheck,noNextIteration !is null&&noNextIteration());
	if(dummyData.contextPushed){
		state.dummyAnalysisRan=true;
		foreach(v;collectDummyResults(sc,state,dummyData,candidates).byValue)
			state.mustBeConstFromDummies[v]=v;
		restoreDummyDeps(sc,dummyData);
	}
}
Expression statementSemanticImpl(ForExp fe,Scope sc,ref StmFlags flags,bool resetConst=true){
	Expression.CopyArgs cargs={preserveSemantic: true};
	auto context=expSemContext(sc,ConstResult.no,InType.no);
	assert(!fe.bdy.blscope_);
	fe.aggr=forAggregateSemantic(fe.aggr,context,fe);
	auto erroneousContainer=replaceErroneousContainer(fe,context); // (error recovery, e.g., for `for i in range(n)`)
	if(auto range=fe.aggr.isRange) if(range.left.isSemError()||range.step&&range.step.isSemError()||range.right.isSemError())
		erroneousContainer=true; // (error recovery: the type of the loop variable is not known either, e.g., for `for i in 0..n` with an erroneous `n`)
	bool converged=false;
	CompoundExp bdy;
	auto state=startFixedPointIteration(fe,sc,flags);
	state.loopChanged=loopChangedNames(fe.bdy);
	static if(language==silq) state.loopRefreshed=loopRefreshedNames(fe.bdy);
	int numTries=-1;
	bool anyDeferredSpecificityCheck=false; // tracks across iterations
	Declaration[] constForgets;
	if(!fe.var){
		fe.var=new Identifier(freshName());
		fe.var.loc=fe.pattern?fe.pattern.loc:fe.loc;
	}
	auto sourceVar=fe.var;
	Expression[] init;
	Expression[] prologue;
	Expression[] uninit;
	if(auto cnt=fe.aggr.isContainer()){
		auto cntId=temporaryIdentifier(cnt.loc);
		auto cde=mk!DefineExp(cnt.loc,cntId,cnt.e);
		init~=cde;
		auto lenId=mk!Identifier(cnt.loc,freshName());
		auto lengthId=mk!Identifier(cnt.loc,Id.s!"length");
		auto fld=mk!FieldExp(cnt.loc,cntId.copy(),lengthId);
		auto lde=mk!DefineExp(cnt.loc,lenId,fld);
		init~=lde;
		auto tpl=new TupleExp([sourceVar]);
		tpl.loc=sourceVar.loc;
		auto upl=mk!CatExp(sourceVar.loc,tpl,cntId.copy());
		auto cntUse=cntId.copy();
		cntUse.moved=true;
		auto upd=mk!DefineExp(sourceVar.loc,upl,cntUse);
		prologue~=upd;
		fe.var=new Identifier(freshName());
		fe.var.loc=sourceVar.loc;
		auto uil=new TupleExp([]);
		uil.loc=cnt.loc;
		auto cntFin=cntId.copy();
		cntFin.moved=true;
		Expression rest=cntFin;
		auto cty=unfoldTypeVariables(cnt.e.type);
		Expression ety=null;
		if(auto vt=cast(VectorTy)cty){
			auto len=vt.num.asIntegerConstant();
			if(!len||len.get()!=0) ety=vt.next;
		}
		if(auto tt=cast(TupleTy)cty) if(tt.length) ety=combineComponents(tt,tt[0]);
		if(ety){ // (the rest of the container is empty after the loop, but where no iteration ends normally, the analysis still sees the static length of a vector or a tuple, e.g., for `[0,1]` in `for i in [0,1] { return 1; }`: the length is checked at run time)
			rest=new TypeAnnotationExp(cntFin,arrayTy(ety),TypeAnnotationType.annotation);
			rest.loc=cnt.loc;
		}
		auto uid=mk!DefineExp(cnt.loc,uil,rest);
		uninit~=uid;
		auto left=LiteralExp.makeInteger(0);
		left.loc=cnt.loc;
		auto right=lenId.copy();
		fe.aggr=ForAggregate(ForRange(false,left,null,true,right));
		static if(language==silq){
			import ast.substitute: defineLhsBoundVarsImpl;
			fe.container=cntId.id;
			fe.elementNames=[sourceVar.id];
			if(fe.pattern) defineLhsBoundVarsImpl(fe.pattern,(id){ fe.elementNames~=id.id; return 0; });
		}
	}
	if(fe.pattern){
		auto varId=sourceVar.copy();
		Expression value=varId;
		if(sourceVar is fe.var) value=dupExp(varId,varId.loc,context); // (the loop variable remains available, e.g., for reversal)
		else varId.moved=true;
		auto pde=mk!DefineExp(fe.pattern.loc,fe.pattern,value);
		prologue~=pde;
		fe.pattern=null;
		sourceVar=null;
	}
	if(prologue.length){
		fe.bdy.s=prologue~fe.bdy.s;
		prologue=[];
	}
	if(init.length||uninit.length){
		Expression[] cont;
		static if(language==silq) if(shouldLowerLoop(fe,sc)) cont=sc.loopContinuation.take(fe); // follows the desugared range loop (where it is lowered, as for the other loops: e.g., not in stage 1 of the early-return elimination, which records the variables after the loop, see `erpAfterStatement`)
		auto s=init~fe~uninit~cont;
		auto ce=mk!CompoundExp(fe.loc,s);
		auto r=statementSemanticImpl(ce,sc,flags,resetConst);
		static if(language==silq) if(cont.length) sc.loopContinuation.absorbedBy=fe;
		return r;
	}
	// Setup the loop variable and scope for one ForExp iteration.
	void setupForIter(BlockScope fesc){
		auto id=mk!Identifier(fe.var.loc,fe.var.id);
		auto vd=mk!VarDecl(fe.var.loc,id);
		vd.vtype=erroneousContainer?bottom:fe.aggr.elementType();
		vd.typeSource=fe;
		if(!vd.vtype) vd.vtype=ℤt(true);
		assert(fe.isSemError()||vd.vtype.isClassical());
		if(fe.isSemError()){
			if(!vd.vtype) vd.vtype=ℤt(true);
			vd.vtype=vd.vtype.getClassical();
		}
		fe.fescope_=fesc;
		fe.var.id=vd.getId;
		fe.var.meaning=vd;
		fe.loopVar=vd;
		if(vd.name.name!="_"&&!fesc.insert(vd)){
			vd.setSemError();
			fe.setSemError();
		}
		vd.setSemCompleted();
		if(vd.scope_) fesc.lastUses.definition(vd,null);
		if(!erroneousContainer&&!fe.isSemError()&&vd.scope_) if(auto range=fe.aggr.isRange){ // (the facts of its bounds, see `forRangeFacts`, not those that mention variables that the loop may change, as for the facts from before the loop, see `Scope.visibleFacts`, except for the loop variable, whose facts are about its value in this iteration, also where the body changes or forgets it, e.g., a copy of an analyzed body, whose end forgets it, which the function of the loop of `--remove-loops` analyzes)
			auto var=new Identifier(vd.getId);
			var.loc=fe.var.loc;
			var.meaning=vd;
			var.type=vd.vtype;
			var.scope_=fesc;
			var.constLookup=true;
			var.setSemCompleted();
			auto changed=state.loopChanged.dup;
			changed.remove(vd.name.id);
			foreach(f;forRangeFacts(range,var)) if(!factMentions(f,changed)) fesc.facts~=f;
		}
	}
	static if(language==silq){
		import ast.looplengths:AppendedVector,appendedVectors;
		auto vectors=fe.lengthsKept?(AppendedVector[]).init:appendedVectors(fe.bdy,sc);
	}
	static if(language==silq){
		auto restartable=vectors.length?restartableFunction(sc):null;
		bool holds=false;
		ErrorHandler.Held held;
		if(restartable){ // (the errors are only reported if the function is not analyzed again, see `keepLengthsInLoop`)
			held=sc.handler.hold();
			holds=true;
		}
		scope(failure) if(holds) sc.handler.drop(held);
	}
	auto iterations=LoopIterations(sc,fe.bdy);
	while(!converged){ // TODO: limit number of iterations?
		state.beginIteration();
		bdy=fe.bdy.copy(cargs);
		auto fesc=bdy.blscope_=state.makeScopes(sc,bdy);
		iterations.setup(fesc);
		setupForIter(fesc);
		bdy=compoundExpSemantic(bdy,sc,flags);
		assert(!!bdy);
		auto returns=finalizeLoopIteration(state,sc,flags,bdy,fe,"for",constForgets,anyDeferredSpecificityCheck);
		converged|=loopIterationConverged(bdy,fe,returns,state);
		iterations.adjust(converged,bdy.isSemError()||fe.isSemError(),anyDeferredSpecificityCheck);
		if(!converged && ++numTries>astopt.inferenceLimit){
			sc.error("cannot determine types for variables in for loop",fe.loc);
			sc.note("you may need to manually widen the type of loop-carried variables, increase the `--inference-limit=...`, or write a different loop",fe.loc);
			fe.setSemError();
			break;
		}
	}
	if(!iterations.outer) runFinalLoopIteration(fe,sc,flags,state,bdy,"for",constForgets,anyDeferredSpecificityCheck,
		(BlockScope fesc){ setupForIter(fesc); });
	static if(language==silq) if(holds){
		holds=false;
		if((bdy.isSemError()||fe.isSemError())&&!refreshPending&&sc.handler.errorsHere!=restartable.errorsBeforeAnalysis&&keepLengthsInLoop(restartable,fe,bdy,vectors,state.loopChanged,sc)){
			sc.handler.drop(held);
			refreshPending=restartable;
			sc.handler.suppress++;
		}else sc.handler.release(held);
	}
	state.fixSplitMergeGraph(sc);
	static if(language==silq) recordLoopEntryConversions(state,bdy,sc);
	fe.bdy=bdy;
	fe.type=unit;
	static if(language==silq) if(!fe.isSemError()&&lowersLoop(fe,sc)&&!checkBorrowedComponents(fe,state,sc,flags)) fe.setSemError(); // (also without `--remove-loops`, see `ast.looplowering.borrowAccessedComponents`)
	fe.setSemCompleted();
	Expression result=fe;
	static if(language==silq) if(fe.isSemCompleted()&&shouldLowerLoop(fe,sc))
		result=lowerLoop(fe,state,sc,flags,constForgets);
	if(result.isSemCompleted()||result.isSemError()) // (also after an error in the loop, e.g., for `q` in `while k<2 { if tqx { forget(q); assert(false); } k+=1; }`)
		result=anchorLoopConstForgets(sc,result,constForgets,state.loopScope,state.forgetScope,result !is fe,state.earlierScopes);
	static if(language==silq) if(vectors.length&&result.isSemCompleted()&&!result.isSemError()&&!fe.isSemError()) result=keepLengths(fe,fe.bdy,result,vectors,state.loopChanged,sc,flags,resetConst);
	return result;
}
static if(language==silq){
private FunctionDef restartableFunction(Scope sc){ // (the function of the program at `sc`, if its analysis did not find errors so far, so that it can start again with a changed body, see `restartForRefresh`)
	if(refreshPending||sc.handler.suppress) return null;
	auto fd=sc.getFunction();
	while(fd&&(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes)) fd=fd.scope_?fd.scope_.getFunction():null; // (see `refreshDefinition`)
	return fd&&fd.errorsBeforeAnalysis>=0&&sc.handler.errorsHere==fd.errorsBeforeAnalysis?fd:null;
}
bool openBeforeDependents(Declaration decl,Declaration[] dependents,Scope sc){ // (the types of the live variables `dependents` mention the length of the array `decl`, so the current statement cannot consume it, which would be an error: the function is analyzed again with a statement before the definition of the first one of them that opens the array, so that the types mention its witness, e.g., `y:=y;` before `w:=vector(y.length,0:𝔹);` in `if c{ y~=[0:𝔹]; } w:=vector(y.length,0:𝔹); return (w,y);`, see `openUnions`)
	auto vd=cast(VarDecl)decl;
	if(!vd||!vd.name||vd.isConst||!vd.scope_||!dependents.length) return false;
	auto type=typeForDecl(vd);
	if(!type||!cast(ArrayTy)type&&!cast(UnionTy)type) return false;
	auto fd=restartableFunction(sc);
	auto body_=fd?fd.erpStage==2?fd.erpOrigBody_:fd.origBody_:null;
	if(!body_) return false;
	auto name=vd.name.id;
	SetX!(const(char)*) keys;
	foreach(d;dependents) foreach(x;d.derivedSequence) if(x.loc.rep.ptr) keys.insert(x.loc.rep.ptr); // (also the versions before a loop that changes them)
	bool insert(CompoundExp ce){
		foreach(k,s;ce.s){
			if(auto de=cast(DefineExp)s) if(updatedVariables(de.e1).any!(id=>id.id!=name&&id.loc.rep.ptr in keys)){
				if(k) if(auto previous=cast(DefineExp)ce.s[k-1]) if(auto id=cast(Identifier)previous.e1) if(id.id==name&&previous.loc.rep.ptr is s.loc.rep.ptr) return false; // (it is open already)
				auto loc=vd.loc.rep.ptr?vd.loc:s.loc; // (for messages about the array)
				auto lhs=mk!Identifier(loc,name),rhs=mk!Identifier(loc,name);
				rhs.moved=true;
				ce.s=ce.s[0..k]~mk!DefineExp(s.loc,lhs,rhs)~ce.s[k..$];
				return true;
			}
			foreach(x;s.subexpressions) if(auto b=cast(CompoundExp)x) if(insert(b)) return true;
		}
		return false;
	}
	if(!insert(body_)) return false;
	refreshPending=fd;
	sc.handler.suppress++;
	return true;
}
private bool changeCode(Expression x,scope bool delegate(Expression) change){ // (applies `change` to the expressions in the unanalyzed code `x`, also in the bodies of functions, until it succeeds)
	if(!x) return false;
	if(change(x)) return true;
	if(auto lam=cast(LambdaExp)x){ // (later copies are made from the changed definition)
		auto orig=lam.orig.copy();
		if(!changeCode(orig,change)) return false;
		lam.orig=orig;
		lam.fd=orig.copy();
		return true;
	}
	if(auto fd=cast(FunctionDef)x) return changeCode(fd.body_,change);
	if(auto vfe=cast(VectorForExp)x) return changeCode(vfe.fe,change);
	if(auto le=cast(LetExp)x) return changeCode(le.s,change)||changeCode(le.e,change);
	foreach(c;x.components) if(changeCode(c,change)) return true;
	return false;
}
bool copyInClosure(Declaration decl,Location use,FunctionDef closure,Scope sc){ // (the body of `closure` consumes the classical variable `decl` that it captures, which its signature mentions, e.g., `t` for `λ(x:!𝔹^t){ t=3; return t; }`: the function around it is analyzed again with a copy in the body, `λ(x:!𝔹^t){ t₍₁₎:=dup(t); t₍₁₎=3; return t₍₁₎; }`, which each call makes anew; false if it is not possible)
	if(refreshPending||sc.handler.suppress||!decl||!decl.name||decl.isSemError()||!cast(VarDecl)decl||decl.isToplevelDeclaration()||!closure.loc.rep.ptr) return false;
	auto type=typeForDecl(decl);
	if(!type||!type.isClassical()||isTypeTy(type)&&!isEmpty(type)) return false;
	auto outer=closure.scope_?closure.scope_.getFunction():null;
	while(outer&&(Id.s!"silq-loop" in outer.attributes||Id.s!"silq-join" in outer.attributes)) outer=outer.scope_?outer.scope_.getFunction():null;
	if(!outer||outer.errorsBeforeAnalysis<0||sc.handler.errorsHere!=outer.errorsBeforeAnalysis) return false;
	auto body_=outer.erpStage==2&&outer.erpOrigBody_?outer.erpOrigBody_:outer.origBody_;
	if(!body_) return false;
	auto name=decl.name.id;
	Id copy;
	bool inBody(FunctionDef fd){
		if(!fd.body_||!fd.body_.s.length) return false;
		bool found=false;
		walkIdentifiers(fd.body_,(Identifier id){ found|=id.id==name&&id.loc.rep.ptr is use.rep.ptr; });
		if(!found) return false;
		if(!copy) copy=witnessName(name);
		walkIdentifiers(fd.body_,(Identifier id){ if(id.id==name) id.id=copy; },true);
		auto value=mk!CallExp(use,mk!Identifier(use,Id.s!"dup"),mk!Identifier(use,name),false,false);
		fd.body_.s=mk!DefineExp(use,mk!Identifier(use,copy),value)~fd.body_.s;
		return true;
	}
	if(!changeCode(body_,(Expression x){ auto fd=cast(FunctionDef)x; return fd&&fd.loc.rep.ptr is closure.loc.rep.ptr&&inBody(fd); })) return false;
	if(outer.scope_) outer.scope_.copyNames~=q(copy.str,name.str);
	refreshPending=outer;
	sc.handler.suppress++;
	return true;
}
bool copyForTypes(Declaration decl,Location use,Declaration[] dependents,Scope sc){ // (the code at `use` consumes the classical variable `decl`, but the types of the variables `dependents` or, without any, those of other values in the statement mention it, and they do not decay, which would be an error: the function is analyzed again with a copy for them, e.g., `n₍₁₎:=dup(n); y:=(3:!uint[n₍₁₎])+f(move(n));`)
	if(refreshPending||sc.handler.suppress||!decl||!decl.name||decl.isSemError()||!cast(VarDecl)decl||decl.isToplevelDeclaration()) return false;
	auto type=typeForDecl(decl);
	if(!type||!type.isClassical()||isTypeTy(type)&&!isEmpty(type)) return false;
	auto name=decl.name.id;
	static bool isCopy(Expression s){ // (such a statement, or the definition of another witness)
		auto de=cast(DefineExp)s;
		auto id=de?cast(Identifier)de.e1:null;
		return id&&id.id.str.canFind("₍");
	}
	static void visitBlocks(Expression x,scope void delegate(CompoundExp) dg){ // (the blocks in `x`, not those in them)
		if(auto ce=cast(CompoundExp)x) return dg(ce);
		foreach(c;x.components) visitBlocks(c,dg);
	}
	static Expression inner(FunctionDef fd){ // (the function with the other parameters, e.g., `λ(x:𝔹^n){ … }` for `def f[n:!ℕ](x:𝔹^n){ … }`)
		auto ret=Id.s!"artificial" in fd.attributes&&fd.body_&&fd.body_.s.length==1?cast(ReturnExp)fd.body_.s[0]:null;
		return ret?cast(LambdaExp)ret.e:null;
	}
	static Expression[] operands(Expression s){ // (the parts of a statement that it evaluates before it defines variables, for whose uses of the variable a copy can stand; not those of the statements in it)
		if(cast(CompoundExp)s||cast(ForExp)s||cast(WhileExp)s||cast(RepeatExp)s||cast(DoWhileExp)s||cast(WithExp)s) return null;
		if(auto ite=cast(IteExp)s) return [ite.cond];
		if(auto fd=cast(FunctionDef)s) return fd.params.filter!(p=>!!p.dtype).map!(p=>p.dtype).array~(fd.rret?[fd.rret]:[])~(inner(fd)?[inner(fd)]:[]); // (the types of its signature)
		if(!cast(DefineExp)s&&!cast(AAssignExp)s) return [s];
		auto be=cast(ABinaryExp)s;
		auto r=[be.e2];
		foreach(x;be.e1.subexpressions) if(auto tae=cast(TypeAnnotationExp)x) r~=tae.t;
		return r;
	}
	bool replace(Expression x,Id copy,const(char)* limit){ // (the uses before `limit`, not the variables of lambdas and comprehensions with this name)
		bool r=false;
		bool binds(Expression x){
			if(auto le=cast(LambdaExp)x) return le.fd.params.any!(p=>p.name&&p.name.id==name);
			auto vfe=cast(VectorForExp)x;
			bool bound=false;
			if(vfe) foreach(f;vfe.subexpressions) if(auto fe=cast(ForExp)f) foreach(e;only(cast(Expression)fe.var,fe.pattern)) if(e) walkIdentifiers(e,(Identifier id){ bound|=id.id==name; });
			return bound;
		}
		void visit(Expression x){
			if(auto id=cast(Identifier)x){
				if(id.id!=name||!id.loc.rep.ptr||limit&&id.loc.rep.ptr>=limit) return;
				id.id=copy;
				r=true;
			}else if(cast(LambdaExp)x||cast(VectorForExp)x){
				if(!binds(x)) walkIdentifiers(x,(Identifier id){ visit(id); },true);
			}else if(auto le=cast(LetExp)x){
				visit(le.s);
				visit(le.e);
			}else foreach(c;x.components) visit(c);
		}
		visit(x);
		return r;
	}
	bool copyIn(FunctionDef fd,scope bool delegate(Expression) isStatement,const(char)* limit){ // (for the statement that `isStatement` selects, where only its uses before `limit` can refer to the copy, if it is not `null`; or for the definitions of the variables that it uses, whose types its values have, e.g., `y` for `const x:=f(y);`)
		if(!fd||fd.errorsBeforeAnalysis<0||sc.handler.errorsHere!=fd.errorsBeforeAnalysis||inner(fd)) return false;
		auto body_=fd.erpStage==2&&fd.erpOrigBody_?fd.erpOrigBody_:fd.origBody_;
		if(!body_) return false;
		Q!(CompoundExp,size_t)[] statements; // (in the order of the program)
		void collect(CompoundExp ce){
			foreach(k,s;ce.s){
				if(!isCopy(s)) statements~=q(ce,k);
				if(!cast(FunctionDef)s) visitBlocks(s,&collect);
			}
		}
		collect(body_);
		SetX!size_t tried;
		bool insert(size_t i,const(char)* limit){
			if(i in tried) return false;
			tried.insert(i);
			auto ce=statements[i][0];
			auto k=statements[i][1];
			auto s=ce.s[k];
			auto parts=operands(s);
			auto copy=witnessName(name);
			bool uses=false;
			foreach(p;parts) uses|=replace(p,copy,limit);
			if(uses){
				auto value=mk!CallExp(s.loc,mk!Identifier(s.loc,Id.s!"dup"),mk!Identifier(s.loc,name),false,false);
				ce.s=ce.s[0..k]~mk!DefineExp(s.loc,mk!Identifier(s.loc,copy),value)~ce.s[k..$];
				return true;
			}
			SetX!Id names;
			foreach(p;parts) walkIdentifiers(p,(Identifier id){ if(!limit||id.loc.rep.ptr<limit) names.insert(id.id); });
			foreach_reverse(j;0..i) if(auto de=cast(DefineExp)statements[j][0].s[statements[j][1]])
				if(de.e1.subexpressions.any!(x=>cast(Identifier)x&&(cast(Identifier)x).id in names)&&insert(j,null)) return true;
			return false;
		}
		foreach(i,s;statements) if(isStatement(s[0].s[s[1]])&&insert(i,limit)){
			refreshPending=fd;
			sc.handler.suppress++;
			return true;
		}
		return false;
	}
	static FunctionDef functionAt(Scope sc){ // (of the program, see `refreshDefinition`)
		auto fd=sc?sc.getFunction():null;
		while(fd&&(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes)) fd=fd.scope_?fd.scope_.getFunction():null;
		return fd;
	}
	bool byUse=!dependents.length;
	auto at=sc;
	foreach(d;dependents){
		if(auto p=cast(Parameter)d){ // (of a function in the scope of `decl`, whose type mentions it)
			auto fd=p.scope_?p.scope_.getFunction():null;
			if(!fd||fd is decl.scope_.getFunction()) continue;
			byUse=true;
			at=fd.scope_;
			continue;
		}
		MapSX!(const(char)*,Id) names; // (of its versions: the copies have the locations of the statements for which they are)
		foreach(x;d.derivedSequence) if(x.name&&x.loc.rep.ptr) names[x.loc.rep.ptr]=x.getId;
		bool defines(Expression x){
			auto id=cast(Identifier)x;
			auto p=id?names.getPtr(id.loc.rep.ptr):null;
			return p&&*p==id.id;
		}
		if(copyIn(functionAt(d.scope_),(Expression s){ auto de=cast(DefineExp)s; return de&&de.e1.subexpressions.any!defines; },null)) return true;
	}
	if(byUse&&use.rep.ptr) for(auto fd=functionAt(at);fd;fd=functionAt(fd.scope_)){
		bool isStatement(Expression s){
			if(!cast(FunctionDef)s&&!operands(s).length) return false;
			auto ite=cast(IteExp)s;
			bool found=false;
			walkIdentifiers(ite?ite.cond:s,(Identifier id){ found|=id.loc.rep.ptr is use.rep.ptr; });
			return found;
		}
		if(copyIn(fd,&isStatement,use.rep.ptr)) return true;
		if(decl.canonicalSource.scope_&&functionAt(decl.canonicalSource.scope_) is fd) break;
	}
	return false;
}
bool neededByInverse(Declaration decl,Scope sc){ // (a quantum variable that the transformation of a `with` statement whose body contains `sc` defines or reads)
	auto type=typeForDecl(decl);
	if(!type||type.isClassical()||!decl.name) return false;
	foreach_reverse(p;analyzedPositions) if(auto we=cast(WithExp)p[0].s[p[1]]) if(we.trans&&we.bdy&&we.bdy.blscope_&&sc.isNestedIn(we.bdy.blscope_)){
		bool mentioned=false;
		walkIdentifiers(we.trans,(Identifier id){ mentioned|=id.id==decl.getId; });
		if(mentioned) return true;
	}
	return false;
}
private bool keepLengthsInLoop(FunctionDef fd,ForExp fe,CompoundExp bdy,imported!"ast.looplengths".AppendedVector[] vectors,ref SetX!Id changed,Scope sc){ // (the analysis of `fe` found errors in its body `bdy`, where the variables `vectors`, to which it appends, are arrays: if their lengths at the start of an iteration are known, the body starts with `xs:=xs coerce _^i` in the next analysis of `fd`)
	import ast.looplengths:lengthInLoop;
	auto key=fe.loc.rep.ptr;
	auto body_=fd.erpStage==2?fd.erpOrigBody_:fd.origBody_;
	if(!key||!body_) return false;
	ForExp source=null;
	foreach(x;body_.subexpressions) if(auto l=cast(ForExp)x) if(l.loc.rep.ptr is key){ source=l; break; }
	if(!source||!source.bdy||!source.var||source.pattern||!source.aggr.isRange) return false;
	bool keepsLength(Expression s,Id name){
		auto de=cast(DefineExp)s;
		auto id=de?cast(Identifier)de.e1:null;
		return id&&id.id==name&&s.loc.rep.ptr is key;
	}
	Q!(CompoundExp,size_t)[] around; // (the blocks around `source`, with the statements in them that contain it, the innermost last)
	bool find(Expression x){
		if(x is source) return true;
		static CompoundExp[] blocks(Expression x){
			if(auto ce=cast(CompoundExp)x) return [ce];
			if(auto ite=cast(IteExp)x) return [ite.then,ite.othw];
			if(auto l=cast(ForExp)x) return [l.bdy];
			if(auto l=cast(WhileExp)x) return [l.bdy];
			if(auto l=cast(RepeatExp)x) return [l.bdy];
			if(auto l=cast(DoWhileExp)x) return [l.bdy,l.reset];
			if(auto we=cast(WithExp)x) return [we.trans,we.bdy];
			return null;
		}
		foreach(ce;blocks(x)) if(ce) foreach(k,y;ce.s){
			around~=q(ce,k);
			if(find(y)) return true;
			around=around[0..$-1];
		}
		return false;
	}
	if(!find(body_)) return false;
	bool general(Id name){ // (the vector has the same type before `fe` in all iterations of the loops around it: their bodies define it before, or start with its length as well)
		foreach_reverse(k,b;around){
			foreach(x;b[0].s[0..b[1]]) if(cast(DefineExp)x||cast(AssignExp)x){
				auto de=cast(ABinaryExp)x;
				auto id=cast(Identifier)de.e1;
				if(id&&id.id==name&&(!de.e2.subexpressions.any!((y){ auto o=cast(Identifier)y; return o&&o.id==name; })||x.loc.rep.ptr<b[0].loc.rep.ptr)) return true;
			}
			if(k&&isLoopStatement(around[k-1][0].s[around[k-1][1]])) return false;
		}
		return true;
	}
	auto analyzed=fe.bdy;
	fe.bdy=bdy;
	scope(exit) fe.bdy=analyzed;
	Expression[] s,body__=source.bdy.s;
	foreach(v;vectors){
		if(source.bdy.s.any!(x=>keepsLength(x,v.name))||!general(v.name)) continue;
		Expression keep(bool end){
			auto length=lengthInLoop(fe,v,changed,sc,end);
			if(!length) return null;
			foreach(x;length.subexpressions) x.loc=fe.loc;
			auto value=mk!TypeAnnotationExp(fe.loc,mk!Identifier(fe.loc,v.name),mk!PowExp(fe.loc,mk!WildcardExp(fe.loc),length),TypeAnnotationType.coercion);
			return mk!DefineExp(fe.loc,mk!Identifier(fe.loc,v.name),value);
		}
		auto start=keep(false);
		if(!start) continue;
		s~=start;
		foreach_reverse(k,x;body__) if(loopChangedNames(x).any!(n=>n==v.name)){ // (e.g., `(i+2) div 2` elements after `if i%2=0{ xs~=[i]; }`)
			if(cast(IteExp)x) if(auto end=keep(true)) body__=body__[0..k+1]~end~body__[k+1..$];
			break;
		}
	}
	if(!s.length) return false;
	source.bdy.s=s~body__;
	return true;
}
}
static if(language==silq)
private Expression keepLengths(Expression loop,CompoundExp bdy,Expression result,imported!"ast.looplengths".AppendedVector[] vectors,ref SetX!Id changed,Scope sc,ref StmFlags flags,bool resetConst){ // (the analysis of `loop` with the body `bdy` to `result` made arrays of the variables `vectors`, to which it appends: vectors again, if the lengths after the loop are known, see `ast.looplengths`)
	import ast.looplowering:containsReturn;
	import ast.looplengths:lengthAfterLoop;
	if(containsReturn(bdy)) return result;
	Expression[] s;
	foreach(v;vectors){
		auto d=cast(VarDecl)sc.lookup(mk!Identifier(loop.loc,v.name),false,true,Lookup.probing,null);
		if(!d||d.isSemError()) continue;
		auto current=unfoldTypeVariable(typeForDecl(d));
		auto ut=cast(UnionTy)current,member=ut?cast(VectorTy)ut.cod:null; // (e.g., `⋃[i:!ℕ]. !ℕ^(i+1)`)
		if(auto vt=cast(VectorTy)current){ // (or `!ℕ^(i+1)` with the witness `i` of such a union)
			if(!vt.num.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))) continue;
		}else if(!cast(ArrayTy)current&&(!member||ut.name&&member.next.hasFreeVar(ut.name))) continue;
		auto length=lengthAfterLoop(loop,v,changed,sc);
		if(!length) continue;
		auto type=mk!PowExp(loop.loc,member?member.next.copy():mk!WildcardExp(loop.loc),length.copy());
		foreach(x;type.subexpressions) x.loc=loop.loc;
		auto value=mk!TypeAnnotationExp(loop.loc,mk!Identifier(loop.loc,v.name),type,TypeAnnotationType.coercion);
		s~=mk!DefineExp(loop.loc,mk!Identifier(loop.loc,v.name),value);
	}
	if(!s.length) return result;
	if(auto fe=cast(ForExp)loop) fe.lengthsKept=true;
	else (cast(RepeatExp)loop).lengthsKept=true;
	auto r=mk!CompoundExp(loop.loc,[result]);
	foreach(x;s){
		x=statementSemantic(x,sc,flags,resetConst);
		propErr(x,r);
		r.s~=x;
	}
	r.type=unit;
	r.setSemCompleted();
	return r;
}

Expression statementSemanticImpl(WhileExp we,Scope sc,ref StmFlags flags,bool resetConst=true){
	Expression.CopyArgs cargs={preserveSemantic: true};
	static if(language==silq) sc.clearConsumed();
	CompoundExp bdy;
	auto state=startFixedPointIteration(we,sc,flags);
	state.loopChanged=loopChangedNames(we.bdy,we.cond);
	static if(language==silq) state.loopRefreshed=loopRefreshedNames(we.bdy);
	bool converged=false;
	bool condSucceeded=false;
	Expression ncond=null;
	int numTries=-1;
	bool anyDeferredSpecificityCheck=false; // tracks across iterations
	Declaration[] constForgets;
	static if(language==silq){ // TODO: this is a bit hacky
		SetX!Id redefined; // (the condition consumes the variables that the body redefines)
		void collectDefinitions(Expression e){
			if(auto ce=cast(CompoundExp)e){
				foreach(x;ce.s) collectDefinitions(x);
			}else if(auto de=cast(DefineExp)e){
				import ast.substitute:defineLhsBoundVarsImpl;
				defineLhsBoundVarsImpl(de.e1,(id){ redefined.insert(id.id); return 0; });
			}else if(auto ite=cast(IteExp)e){
				collectDefinitions(ite.then);
				if(ite.othw) collectDefinitions(ite.othw);
			}else if(auto fe=cast(ForExp)e) collectDefinitions(fe.bdy);
			else if(auto nwe=cast(WhileExp)e) collectDefinitions(nwe.bdy);
			else if(auto re=cast(RepeatExp)e) collectDefinitions(re.bdy);
			else if(auto dw=cast(DoWhileExp)e){
				collectDefinitions(dw.bdy);
				if(dw.reset) collectDefinitions(dw.reset);
			}else if(auto nwe=cast(WithExp)e){
				collectDefinitions(nwe.trans);
				collectDefinitions(nwe.bdy);
			}
		}
		collectDefinitions(we.bdy);
	}
	bool condReported=false; // (the errors of the condition in an earlier iteration, which the next iterations do not report again)
	// Setup the condition and body scope for one WhileExp iteration.
	void setupWhileIter(BlockScope wesc,ref Expression ncond){
		FunctionDef reason;
		ncond=we.cond.copy(cargs);
		static if(language==silq) auto numLastUses=wesc.lastUses.numAdded;
		{
			auto handler=wesc.handler,suppress=condReported;
			if(suppress) handler.suppress++;
			scope(exit) if(suppress) handler.suppress--;
			ncond=conditionSemantic(we,ncond,wesc,InType.no); // TODO: treat like `if cond { do { ... } until cond; }` instead.
		}
		condReported|=ncond.isSemError();
		static if(language==silq){
			import ast.type:freeIdentifiers;
			foreach(id;ncond.freeIdentifiers)
				if(id.meaning&&id.meaning.name&&id.meaning.name.id !in redefined)
					if(auto lu=wesc.lastUses.get(id.meaning,true)) if(lu.use is id||lu.index>=numLastUses) lu.loopGuard=true; // (also one merged from a `let` expression in the condition, e.g., for `k` in `(let{ a:=dup(k); } in a)<2`)
			wesc.clearConsumed();
		}
		wesc.facts=conditionFacts(ncond,true);
		propErr(ncond,we);
		condSucceeded|=ncond.isSemCompleted();
	}
	auto iterations=LoopIterations(sc,we.bdy);
	while(!converged){ // TODO: limit number of iterations?
		state.beginIteration();
		bdy=we.bdy.copy(cargs);
		auto wesc=bdy.blscope_=state.makeScopes(sc,bdy);
		iterations.setup(wesc);
		setupWhileIter(wesc,ncond);
		bdy=compoundExpSemantic(bdy,sc,flags);
		if(condSucceeded&&ncond.isSemError())
			sc.note("variable declaration may be missing in while loop body", we.loc);
		auto returns=finalizeLoopIteration(state,sc,flags,bdy,we,"while",constForgets,anyDeferredSpecificityCheck);
		converged|=loopIterationConverged(bdy,we,returns,state);
		iterations.adjust(converged,bdy.isSemError()||we.isSemError(),anyDeferredSpecificityCheck);
		if(!converged && ++numTries>astopt.inferenceLimit){
			sc.error("cannot determine types for variables in while loop",we.loc);
			sc.note("you may need to manually widen the type of loop-carried variables, increase the `--inference-limit=...`, or write a different loop",we.loc);
			we.setSemError();
			break;
		}

	}
	// Final mode-(b) pass: one more iteration with loopFinalPass=true.
	if(!iterations.outer) runFinalLoopIteration(we,sc,flags,state,bdy,"while",constForgets,anyDeferredSpecificityCheck,
		(BlockScope wesc){ setupWhileIter(wesc,ncond); },
		(){
			if(condSucceeded&&ncond.isSemError())
				sc.note("variable declaration may be missing in while loop body", we.loc);
		});
	state.fixSplitMergeGraph(sc);
	auto fcond=we.cond.copy(cargs);
	static if(language==silq) auto numLastUses=sc.lastUses.numAdded;
	{
		auto handler=sc.handler,suppress=ncond&&ncond.isSemError(); // (its errors are reported already, see `setupWhileIter`)
		if(suppress) handler.suppress++;
		scope(exit) if(suppress) handler.suppress--;
		fcond=conditionSemantic(we,fcond,sc,InType.no); // TODO: treat like `if cond { do { ... } until cond; }` instead.
	}
	withdrawWitnesses(fcond,sc);
	propErr(fcond,we);
	auto exitFacts=fcond.isSemCompleted()&&!loopContainsReturn(we)?LoopExitFacts.make(conditionFacts(fcond,false),sc):LoopExitFacts.init; // (of the condition that the analysis evaluates after the loop; not after a loop that returns, whose lowering continues the code after the loop in the function of the loop, see `lowerLoopImpl`)
	static if(language==silq){
		import ast.type:freeIdentifiers;
		SetX!Id consumedByCond; // (every evaluation of the condition consumes the same variables, including the final one)
		if(ncond) foreach(id;ncond.freeIdentifiers)
			if(cast(VarDecl)id.meaning&&!id.constLookup&&!id.implicitDup) consumedByCond.insert(id.id);
		foreach(id;fcond.freeIdentifiers){ // (`fcond` is not kept: its uses cannot be consumed later)
			if(!id.meaning) continue;
			if(id.implicitDup&&id.id in consumedByCond&&sc.lastUses.canCancelImplicitDup(id.meaning)){
				sc.lastUses.cancelImplicitDup(id.meaning);
				continue;
			}
			if(auto lu=sc.lastUses.get(id.meaning,true)) if(lu.use is id||lu.index>=numLastUses) lu.pin(); // (e.g., merged from a `let` in `fcond`)
		}
	}
	if(ncond) we.cond=ncond;
	if(bdy) we.bdy=bdy;
	static if(language==silq) recordLoopEntryConversions(state,bdy,sc);
	we.type=isTrue(we.cond)?bottom:unit;
	static if(language==silq) if(!we.isSemError()&&lowersLoop(we,sc)&&!checkBorrowedComponents(we,state,sc,flags)) we.setSemError(); // (also without `--remove-loops`, see `ast.looplowering.borrowAccessedComponents`)
	we.setSemCompleted();
	Expression result=we;
	static if(language==silq) if(we.isSemCompleted()&&shouldLowerLoop(we,sc))
		result=lowerLoop(we,state,sc,flags,constForgets);
	if(result.isSemCompleted()||result.isSemError()) // (also after an error in the loop, e.g., for `q` in `while k<2 { if tqx { forget(q); assert(false); } k+=1; }`)
		result=anchorLoopConstForgets(sc,result,constForgets,state.loopScope,state.forgetScope,result !is we,state.earlierScopes);
	result=openExitArrays(we,result,exitFacts,sc,flags,resetConst,fcond);
	exitFacts.add(we,result,sc);
	return result;
}

Expression statementSemanticImpl(RepeatExp re,Scope sc,ref StmFlags flags,bool resetConst=true){
	Expression.CopyArgs cargs={preserveSemantic: true};
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	re.num=expressionSemantic(re.num,context.nestConst);
	static if(language==silq) sc.clearConsumed();
	propErr(re.num,re);
	if(re.num.isSemCompleted() && !isSubtype(re.num.type, ℤt(true))){
		sc.error(format("number of iterations should be a classical integer, not `%s`",re.num.type),re.num.loc);
		explainNumericType(sc,re.num,NumericType.ℤt);
		re.setSemError();
	}
	bool converged=false;
	CompoundExp bdy;
	auto state=startFixedPointIteration(re,sc,flags);
	state.loopChanged=loopChangedNames(re.bdy);
	static if(language==silq) state.loopRefreshed=loopRefreshedNames(re.bdy);
	int numTries=-1;
	bool anyDeferredSpecificityCheck=false; // tracks across iterations
	Declaration[] constForgets;
	static if(language==silq){
		import ast.looplengths:AppendedVector,appendedVectors;
		auto vectors=re.lengthsKept?(AppendedVector[]).init:appendedVectors(re.bdy,sc);
	}
	auto iterations=LoopIterations(sc,re.bdy);
	while(!converged){ // TODO: limit number of iterations?
		state.beginIteration();
		bdy=re.bdy.copy(cargs);
		bdy.blscope_=state.makeScopes(sc,bdy);
		iterations.setup(bdy.blscope_);
		bdy=compoundExpSemantic(bdy,sc,flags);
		auto returns=finalizeLoopIteration(state,sc,flags,bdy,re,"repeat",constForgets,anyDeferredSpecificityCheck);
		converged|=loopIterationConverged(bdy,re,returns,state);
		iterations.adjust(converged,bdy.isSemError()||re.isSemError(),anyDeferredSpecificityCheck);
		if(!converged && ++numTries>astopt.inferenceLimit){
			sc.error("cannot determine types for variables in repeat loop",re.loc);
			sc.note("you may need to manually widen the type of loop-carried variables, increase the `--inference-limit=...`, or write a different loop",re.loc);
			re.setSemError();
			break;
		}
	}
	// Final mode-(b) pass: one more iteration with loopFinalPass=true.
	if(!iterations.outer) runFinalLoopIteration(re,sc,flags,state,bdy,"repeat",constForgets,anyDeferredSpecificityCheck);
	state.fixSplitMergeGraph(sc);
	static if(language==silq) recordLoopEntryConversions(state,bdy,sc);
	re.bdy=bdy;
	re.type=isPositive(re.num)&&definitelyReturns(re.bdy)?bottom:unit;
	static if(language==silq) if(!re.isSemError()&&lowersLoop(re,sc)&&!checkBorrowedComponents(re,state,sc,flags)) re.setSemError(); // (also without `--remove-loops`, see `ast.looplowering.borrowAccessedComponents`)
	re.setSemCompleted();
	Expression result=re;
	static if(language==silq) if(re.isSemCompleted()&&shouldLowerLoop(re,sc))
		result=lowerLoop(re,state,sc,flags,constForgets);
	if(result.isSemCompleted()||result.isSemError()) // (also after an error in the loop, e.g., for `q` in `while k<2 { if tqx { forget(q); assert(false); } k+=1; }`)
		result=anchorLoopConstForgets(sc,result,constForgets,state.loopScope,state.forgetScope,result !is re,state.earlierScopes);
	static if(language==silq) if(vectors.length&&result.isSemCompleted()&&!result.isSemError()&&!re.isSemError()) result=keepLengths(re,re.bdy,result,vectors,state.loopChanged,sc,flags,resetConst);
	return result;
}

// the loop scope has two nested scopes: the reset, which continues with the next iteration, and the exit,
// which is merged into the enclosing scope after the last iteration (the definitions of the body remain visible)
static if(language==silq)
Expression statementSemanticImpl(DoWhileExp dw,Scope sc,ref StmFlags flags,bool resetConst=true){
	Expression.CopyArgs cargs={preserveSemantic: true};
	sc.clearConsumed();
	if(dw.implicitReset) dw.reset=null; // (e.g., a copy of an analyzed loop)
	CompoundExp bdy,rst;
	Expression ncond=null;
	BlockScope lsc=null,xsc=null;
	auto state=startFixedPointIteration(dw,sc,flags);
	static if(language==silq) state.loopChanged=loopChangedNames(dw.bdy,dw.cond,dw.reset);
	static if(language==silq) state.loopRefreshed=loopRefreshedNames(dw.bdy,dw.reset);
	bool converged=false;
	int numTries=-1;
	bool anyDeferredSpecificityCheck=false; // tracks across iterations
	Declaration[] constForgets;
	bool resetReturns=false;
	bool restrictOuterForgets=false,retryRestricted=false; // (a block of the reset returns after a forget of a variable from outside the loop, see `outerForgetBlocks`)
	Declaration[] exitDrops; // (versions at the exit of variables of the body that the next iteration can only forget at their last uses)
	void finishIteration(){
		xsc=null;
		resetReturns=false;
		ncond=dw.cond.copy(cargs);
		rst=dw.reset?dw.reset.copy(cargs):new CompoundExp([]);
		if(!dw.reset) rst.loc=dw.cond.loc;
		if(definitelyReturns(bdy)) return; // (the condition and the reset are not reached)
		ncond=conditionSemantic(dw,ncond,lsc,InType.no);
		propErr(ncond,dw);
		lsc.clearConsumed();
		auto rsc=new BlockScope(lsc);
		rsc.isLoopReset=true;
		rsc.restrictOuterForgets=restrictOuterForgets;
		xsc=new BlockScope(lsc);
		xsc.isDoWhileExit=true;
		foreach(_,d;xsc.rnsymtab.dup) // (the state at the exit is not affected by the reset)
			if(d.scope_ is lsc&&!cast(DeadDecl)d&&!d.isSemError()) xsc.forkSplit(d);
		rst.blscope_=rsc;
		rst=compoundExpSemantic(rst,lsc,flags);
		propErr(rst,dw);
		resetReturns=definitelyReturns(rst);
		if(!restrictOuterForgets&&!dw.isSemError()&&rsc.outerForgetBlocks.any!(b=>definitelyReturns(b))) restrictOuterForgets=retryRestricted=true; // (e.g., `c+=1; fail();` for a function `fail` that aborts: the forget does not continue with the next iteration after all)
		if(resetReturns) rsc.closeUnreachable(lsc,sc); // (bounded like the closing of the loop scope that follows, while the exit scope still gets the splits)
		exitDrops=[];
		Q!(Declaration,Declaration)[] kept,dropped; // (the versions at the exit and in the reset)
		void drop(Declaration d,Declaration r){ // (they are not available after the loop, which allows the next iteration to forget them)
			xsc.forgottenVarsOnEntry~=d;
			if(!rsc.lastUses.canForget(r,true,false)){
				xsc.forgottenVarsOnEntry=xsc.forgottenVarsOnEntry[0..$-1];
				return;
			}
			xsc.symtabRemove(d);
			if(xsc.dependencyTracked(d)) xsc.pushDependencies(d,false);
			exitDrops~=d;
			dropped~=q(d,r);
			auto ld=new LoopForgottenDecl(d.splitFrom);
			if(d.rename){
				ld.rename=new Identifier(d.rename.id);
				ld.rename.loc=d.rename.loc;
			}
			ld.scope_=xsc;
			ld.setSemCompleted();
			if(xsc.canInsert(ld.name.id)) xsc.symtabInsert(ld);
		}
		if(!resetReturns) foreach(_,d;xsc.rnsymtab.dup){
			if(d.scope_ !is xsc||cast(DeadDecl)d||d.isSemError()||!d.splitFrom) continue;
			auto o=d.splitFrom,h=state.forgetScope.rnsymtab.get(o.getId,null);
			if(h&&!cast(DeadDecl)h) continue; // (carried to the next iteration)
			auto r=rsc.rnsymtab.get(o.getId,null);
			if(!r||cast(DeadDecl)r||r !is o&&r.splitFrom !is o) continue; // (consumed or defined again by the reset)
			if(rsc.canRecompute(r)) continue;
			if(rsc.lastUses.canForget(r,true,false)) kept~=q(d,r);
			else drop(d,r);
		}
		static Dependency resetDependency(BlockScope rsc,Declaration r){ // (with which the reset forgets `r`)
			auto lu=rsc.lastUses.get(r,true);
			while(lu&&lu.forwardTo) lu=lu.forwardTo;
			return lu?lu.dep:Dependency(true);
		}
		bool throughDropped(Declaration r){ // (the reset would forget `r` after a dropped variable that its dependency mentions, which the next iteration forgets at its last use in the body, e.g., `u` after `t` for `t:=dup(p); u:=dup(t); p:=X(p);`)
			auto dep=resetDependency(rsc,r);
			if(dep.isTop) return false;
			dep=dep.dup;
			auto done=new bool[](dropped.length);
			for(bool changed=true;changed&&!dep.isTop;){ // (also through the dependencies of the dropped variables, e.g., `w` after `u` and `t` for `w:=dup(u)`)
				changed=false;
				foreach(i,x;dropped){
					if(done[i]) continue;
					auto o=x[0].splitFrom;
					Declaration[] vs;
					foreach(y;dep.dependencies) if(y is o||y.isSplitFrom(o)||o.isSplitFrom(y)) vs~=y;
					if(!vs.length) continue;
					done[i]=changed=true;
					foreach(y;vs) dep.replace(y,resetDependency(rsc,x[1]));
				}
			}
			return dep.isTop;
		}
		for(size_t n=0;n!=dropped.length;){
			n=dropped.length;
			foreach(ref k;kept) if(k[0]&&throughDropped(k[1])){
				if(lsc.lastUses.canForget(k[0].splitFrom,true,false)) drop(k[0],k[1]); // (at its last use in the body)
				k[0]=null;
			}
		}
		xsc.diverges=true; // (the exit does not continue the loop body)
		if(lsc.merge(false,rsc,xsc)) dw.setSemError();
		xsc.diverges=false;
		foreach(d;rsc.mergedVars){ // (the next iteration does not see the definitions of the body that the types of the versions at the end mention)
			auto vd=cast(VarDecl)d.mergedInto;
			if(!vd||!vd.vtype||!lsc.splitVars.any!(h=>h.getId==vd.getId)) continue;
			SetX!Id gone;
			foreach(id;vd.vtype.freeIdentifiers){
				if(!id.meaning||!id.meaning.scope_||!id.meaning.scope_.isNestedIn(lsc)) continue;
				if(!lsc.splitVars.any!(h=>h.getId==id.meaning.getId)) gone.insert(id.id);
			}
			if(!gone.length) continue;
			static if(language==silq){ // (or the type at the start of the body, where it is the same by the known values of the definitions of the body, as at the merges of other loops, see `knownBranchType`)
				auto h=lsc.splitVars.find!(h=>h.getId==vd.getId);
				auto ht=typeForDecl(h.front);
				if(ht) if(auto k=knownBranchType([ht,vd.vtype],[cast(Scope)lsc],lsc)){
					vd.vtype=k;
					lsc.updateType(vd);
					continue;
				}
				bool bodyLocal(Declaration x){ return x.scope_&&x.scope_.isNestedIn(lsc)&&!lsc.splitVars.any!(h=>h.getId==x.getId); }
				if(auto packed=eliminateVariables(vd.vtype,&bodyLocal,(Declaration x)=>isPackable(x))) if(ht&&joinTypes(ht,packed)){ // (a union keeps the values of the classical definitions, as at the merges of other loops, see `ast.scope_.Scope.merge`, if the iteration can start with it, unlike, e.g., `⋃[n:!ℕ]. !uint[n]` for a variable of type `!ℕ` before the loop)
					vd.vtype=packed;
					lsc.updateType(vd);
					continue;
				}
			}
			import ast.looplowering: weakenedExitType;
			if(auto weak=weakenedExitType(vd.vtype,gone)){
				vd.vtype=weak;
				lsc.updateType(vd);
			}
		}
	}
	auto iterations=LoopIterations(sc,dw.bdy);
	if(dw.reset) foreach(x;dw.reset.subexpressions) if(isLoopStatement(x)) iterations.nested=true;
	while(!converged){
		state.beginIteration();
		bdy=dw.bdy.copy(cargs);
		lsc=bdy.blscope_=state.makeScopes(sc);
		lsc.isDoWhileBody=true;
		iterations.setup(lsc);
		bdy=compoundExpSemantic(bdy,sc,flags);
		finishIteration();
		auto returns=finalizeLoopIteration(state,sc,flags,bdy,dw,"do-while",constForgets,anyDeferredSpecificityCheck,resetReturns);
		converged|=loopIterationConverged(bdy,dw,returns,state);
		if(retryRestricted){ // (the next iteration reports the updates of the reset that forget variables from outside the loop)
			retryRestricted=false;
			if(!bdy.isSemError()&&!dw.isSemError()) converged=false;
		}
		iterations.adjust(converged,bdy.isSemError()||dw.isSemError(),anyDeferredSpecificityCheck);
		if(!converged && ++numTries>astopt.inferenceLimit){
			sc.error("cannot determine types for variables in do-while loop",dw.loc);
			sc.note("you may need to manually widen the type of loop-carried variables, increase the `--inference-limit=...`, or write a different loop",dw.loc);
			dw.setSemError();
			break;
		}
	}
	if(!iterations.outer) runFinalLoopIteration(dw,sc,flags,state,bdy,"do-while",constForgets,anyDeferredSpecificityCheck,
		(BlockScope nlsc){ lsc=nlsc; nlsc.isDoWhileBody=true; },
		(){ finishIteration(); },
		()=>resetReturns);
	state.fixSplitMergeGraph(sc);
	if(xsc&&lsc&&!resetReturns&&!iterations.cutShort){ // (the exit of a later iteration follows the resets of the earlier ones; not the exit of the first iteration, where the analysis stops before the fixed point, whose types still relate to the versions before the loop, e.g., `uint[c]` for `c+=1` in the reset, see `LoopIterations`)
		foreach(n;lsc.splitVars){
			auto end=lsc.rnsymtab.get(n.getId,null);
			if(end&&!cast(DeadDecl)end&&end.isDerivedFrom(n)) continue; // (not changed by the loop)
			if(auto x=xsc.rnsymtab.get(n.getId,null))
				if(!cast(DeadDecl)x&&x.isDerivedFrom(n)) x.cutDerivation();
		}
	}
	dw.implicitReset=!dw.reset;
	recordLoopEntryConversions(state,bdy,sc);
	dw.bdy=bdy;
	dw.cond=ncond;
	dw.reset=rst;
	if(xsc) foreach(_,d;xsc.rnsymtab) // (the versions at the exit are only forgotten after the loop, the versions before it can still be forgotten before it, e.g., when the analysis of an enclosing loop continues without them)
		if(d.scope_ is xsc) if(auto lu=xsc.lastUses.get(d,true)) lu.pinHere();
	if(xsc&&sc.mergeLoopExit(xsc)) dw.setSemError();
	static if(language==silq) auto exitFacts=xsc&&dw.cond.isSemCompleted()&&!loopContainsReturn(dw)?LoopExitFacts.make(rebasedFacts(conditionFacts(dw.cond,false,true).filter!(f=>f.sides[].all!(side=>side.freeIdentifiers.all!(id=>!id.meaning||!id.meaning.scope_||!id.meaning.scope_.isNestedIn(lsc)||lsc.splitVars.any!(h=>h.getId==id.meaning.getId)))).array,sc,(Declaration d)=>true)~definedAtExit(xsc,lsc,sc),sc):LoopExitFacts.init; // (of the condition at the end of the body, whose versions have the values at the exit, with the versions after the loop; only about variables from outside of the loop, declared outside of its body or split into it: its lowering does not keep the others after the loop; not after a loop that returns, see `statementSemanticImpl(WhileExp)`)
	dw.exitScope=xsc;
	if(xsc) xsc.forgottenVarsOnEntry=xsc.forgottenVarsOnEntry.filter!(d=>!exitDrops.canFind(d)).array; // (already forgotten in the body)
	if(xsc) foreach(d;xsc.mergedVars){ // (variables defined in the loop are forgotten after it unless used later)
		auto decl=d.mergedInto;
		auto type=typeForDecl(decl);
		if(!type||!sc.canSplit(decl)||!sc.dependencyTracked(decl)||sc.getDependency(decl).isTop) continue;
		constForgets~=decl;
	}
	dw.type=definitelyReturns(bdy)||isTrue(dw.cond)?bottom:unit;
	static if(language==silq) if(!dw.isSemError()&&lowersLoop(dw,sc)&&!checkBorrowedComponents(dw,state,sc,flags)) dw.setSemError(); // (also without `--remove-loops`, see `ast.looplowering.borrowAccessedComponents`)
	dw.setSemCompleted();
	Expression result=dw;
	if(dw.isSemCompleted()&&shouldLowerLoop(dw,sc))
		result=lowerLoop(dw,state,sc,flags,constForgets);
	if(result.isSemCompleted()||result.isSemError()) // (also after an error in the loop, e.g., for `q` in `while k<2 { if tqx { forget(q); assert(false); } k+=1; }`)
		result=anchorLoopConstForgets(sc,result,constForgets,state.loopScope,state.forgetScope,result !is dw,state.earlierScopes);
	static if(language==silq) result=openExitArrays(dw,result,exitFacts,sc,flags,resetConst);
	static if(language==silq) exitFacts.add(dw,result,sc);
	return result;
}

Expression statementSemanticImpl(ObserveExp oe,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==psi) inferImpure(sc,oe);
	oe.e=conditionSemantic(oe,oe.e,sc,InType.no);
	propErr(oe.e,oe);
	oe.type=isFalse(oe.e)?bottom:unit;
	if(!oe.isSemError()) if(auto bs=cast(BlockScope)sc) bs.facts~=conditionFacts(oe.e,true);
	return oe;
}

Expression statementSemanticImpl(CObserveExp oe,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==psi) inferImpure(sc,oe);
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	oe.var=expressionSemantic(oe.var,context.nestConst);
	oe.val=expressionSemantic(oe.val,context.nestConst);
	propErr(oe.var,oe);
	propErr(oe.val,oe);
	if(oe.isSemError())
		return oe;
	if(!oe.var.type.isSubtype(ℝ(true)) || !oe.val.type.isSubtype(ℝ(true))){
		static if(language==silq)
			sc.error("both arguments to cobserve should be classical real numbers",oe.loc);
		else sc.error("both arguments to cobserve should be real numbers",oe.loc);
		oe.setSemError();
	}
	oe.type=unit;
	return oe;
}

Expression statementSemanticImpl(AssertExp ae,Scope sc,ref StmFlags flags,bool resetConst=true){
	ae.e=conditionSemantic(ae,ae.e,sc,InType.no);
	propErr(ae.e,ae);
	ae.type=isFalse(ae.e)?bottom:unit;
	if(!ae.isSemError()) if(auto bs=cast(BlockScope)sc) bs.facts~=conditionFacts(ae.e,true); // (for the code after it, see `BlockScope.facts`)
	return ae;
}

Expression statementSemanticImpl(ForgetExp fe,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq) if(fe.refresh) return refreshSemantic(fe,sc,flags,resetConst);
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	fe.isStatement=true;
	return expressionSemantic(fe,context.nestConst);
}
static if(language==silq){
// (values that were computed from components of aggregates of which other components changed, see `ComponentRefresh`)
ComponentRefresh[] activeRefreshes; // (between their definitions and their statements in the current analysis)
int loweringDepth=0; // (within the analysis of lowered loops, whose code changes the variables that the loops change in other ways)
private MapX!(const(char)*,ComponentRefresh[]) refreshes; // (by the locations of the variables in the definitions)
private MapX!(Q!(const(char)*,const(char)*),size_t) refreshed; // (tried: the locations of the definitions and of the statements with the changes, with the length of `succeeded` for the former at the last attempt)
private MapX!(const(char)*,const(char)*[]) succeeded; // (the latter for the former: other statements can have failed because the variable was not available any more without them)
private MapX!(const(char)*,const(char)*[]) otherChanges; // (after which such statements failed, see `ComponentRefresh.changed`; by the locations of the variables in the definitions)
private FunctionDef refreshPending=null; // (the function that is analyzed again once the analysis of the current statement ends, whose errors are suppressed)
private bool refreshing=false; // (the analysis of the statement that computes a value again)
private Q!(CompoundExp,size_t)[] analyzedPositions; // (the statements under analysis, the innermost last)
private final class RefreshRestart: Exception{ // (see `functionDefSemantic`)
	FunctionDef fd;
	this(FunctionDef fd){ this.fd=fd; super("refresh restart"); }
}
private struct RefreshState{ // (of the analysis of a function: the one of another top-level function can start within a statement of it, e.g., where it is called before its definition)
	ComponentRefresh[] active;
	Q!(CompoundExp,size_t)[] positions;
	FunctionDef pending;
	int depth;
	bool refreshing;
	bool forReversal,orderedRangesNeeded; // (see `assumeOrderedRanges`)
	static RefreshState suspend(){
		auto r=RefreshState(activeRefreshes,analyzedPositions,refreshPending,loweringDepth,.refreshing,.forReversal,.orderedRangesNeeded);
		RefreshState.init.resume();
		return r;
	}
	void resume(){
		activeRefreshes=active;
		analyzedPositions=positions;
		refreshPending=pending;
		loweringDepth=depth;
		.refreshing=refreshing;
		.forReversal=forReversal;
		.orderedRangesNeeded=orderedRangesNeeded;
	}
}
void clearRefreshState(){ // (see `ast.looplowering.clearLoopLoweringState`)
	orderedVersions.clear();
	orderedFunctions=null;
	orderedRangesNeeded=false;
	activeRefreshes=null;
	refreshes.clear();
	refreshed.clear();
	succeeded.clear();
	otherChanges.clear();
	refreshPending=null;
	refreshing=false;
	analyzedPositions=null;
	loweringDepth=0;
}
private bool collectReads(ComponentRefresh r,Expression e){ // (what the unanalyzed value reads; false if it cannot be computed again)
	if(!e) return true;
	if(cast(LambdaExp)e||cast(LetExp)e||cast(FunctionDef)e||cast(DefineExp)e||cast(AAssignExp)e||cast(ForgetExp)e||cast(ReturnExp)e) return false;
	import ast.reverse:nameOf;
	if(auto id=cast(Identifier)e){
		r.variables.insert(nameOf(id));
		return true;
	}
	if(auto fe=cast(FieldExp)e) if(fe.f.name=="length") if(auto id=cast(Identifier)fe.e){ // (which the changes of components keep)
		if(nameOf(id) !in r.components) r.components[nameOf(id)]=[];
		return true;
	}
	if(cast(IndexExp)e||cast(SliceExp)e){
		Expression base=e;
		Expression[] indices;
		for(;;){
			if(auto idx=cast(IndexExp)base){ indices~=idx.a; base=idx.e; }
			else if(auto sl=cast(SliceExp)base){ indices~=[sl.l,sl.r]; base=sl.e; }
			else break;
		}
		if(auto id=cast(Identifier)base){
			foreach(i;indices) if(!collectReads(r,i)) return false;
			r.components[nameOf(id)]=r.components.get(nameOf(id),null)~e;
			return true;
		}
	}
	if(auto tae=cast(TypeAnnotationExp)e) if(!collectReads(r,tae.t)) return false;
	foreach(c;e.components) if(!collectReads(r,c)) return false;
	return true;
}
private void definitionsIn(Expression s,scope void delegate(Identifier,Expression) dg){ // (the variables that the unanalyzed statement `s` defines, and their values)
	void rec(Expression l,Expression r){
		if(auto id=cast(Identifier)l) return dg(id,r);
		if(auto tae=cast(TypeAnnotationExp)l) return rec(tae.e,mk!TypeAnnotationExp(r.loc,r,tae.t,tae.annotationType));
		auto lt=cast(TupleExp)l,rt=cast(TupleExp)r;
		if(lt&&rt&&lt.length==rt.length) foreach(i;0..lt.length) rec(lt.e[i],rt.e[i]);
		auto lv=cast(VectorExp)l,rv=cast(VectorExp)r;
		if(lv&&rv&&lv.e.length==rv.e.length) foreach(i;0..lv.e.length) rec(lv.e[i],rv.e[i]);
	}
	if(cast(DefineExp)s||cast(AssignExp)s) rec((cast(ABinaryExp)s).e1,(cast(ABinaryExp)s).e2);
}
private struct RefreshPlacement{ // (of the statements that compute a variable again after changes of components of the aggregates that its value reads)
	import ast.reverse:nameOf;
	FunctionDef fd;
	CompoundExp body_; // (the original one of `fd`)
	CompoundExp block; // (of the definition)
	size_t start; // (of the code after the definition in it)
	Q!(CompoundExp,size_t)[] outer; // (the blocks around it, the innermost first, with the positions of the statements that contain it)
	Q!(ComponentRefresh,Expression,Expression[])[] chain; // (the variables from which the value is computed that definitions before it compute, and at last the variable itself, with their definitions and the statements after those)
	SetX!Id users; // (the variable and those that are computed from it)
	const(char)*[] userDefinitions; // (the locations of the latter in their definitions)
	const(char)*[] others; // (see `otherChanges`; for the variables in `chain`)
	bool initialize(const(char)* key){
		Id name;
		foreach(x;body_.subexpressions) if(auto ce=cast(CompoundExp)x) foreach(i,s;ce.s) definitionsIn(s,(Identifier id,Expression value){
			if(id.loc.rep.ptr !is key) return;
			block=ce;
			start=i+1;
			name=nameOf(id);
		});
		if(!block) return false;
		foreach(x;body_.subexpressions) if(auto ce=cast(CompoundExp)x) if(ce !is block) foreach(i,s;ce.s) if(s.subexpressions.any!(y=>y is block)) outer=q(ce,i)~outer;
		users.insert(name);
		for(bool more=true;more;){
			more=false;
			foreach(s;block.s[start..$]) foreach(x;s.subexpressions) definitionsIn(x,(Identifier id,Expression value){
				auto n=nameOf(id);
				if(n in users||!mentions(value)) return;
				foreach(y;value.subexpressions) if(auto yid=cast(Identifier)y) if(nameOf(yid)==n) return; // (a new value of a variable)
				users.insert(n);
				userDefinitions~=id.loc.rep.ptr;
				more=true;
			});
		}
		return true;
	}
	bool find(CompoundExp block,size_t at,const(char)* key,int depth=0){ // (computes `chain`; the definition is `block.s[at]`)
		auto r=new ComponentRefresh;
		definitionsIn(block.s[at],(Identifier id,Expression value){
			if(id.loc.rep.ptr !is key) return;
			r.name=nameOf(id);
			r.value=value;
		});
		if(depth>8||!collectReads(r,r.value)||r.name in r.variables||r.name in r.components) return false;
		foreach(n,_;r.components) if(n in r.variables) return false;
		r.fd=fd;
		r.definition=key;
		void source(Id n){
			bool search(CompoundExp b,size_t to){ // (the last definition before `b.s[to]`)
				foreach_reverse(i,s;b.s[0..to]){
					const(char)* nkey=null;
					definitionsIn(s,(Identifier id,Expression value){ if(nameOf(id)==n) nkey=id.loc.rep.ptr; });
					if(!nkey) continue;
					if(chain.any!(x=>x[0].definition is nkey)||find(b,i,nkey,depth+1)) foreach(x;chain) if(x[0].definition is nkey){
						foreach(m;x[0].variables) r.sources_.insert(m);
						foreach(m;x[0].sources_) r.sources_.insert(m);
					}
					return true;
				}
				return false;
			}
			if(search(block,at)) return;
			auto inside=block is this.block;
			foreach(o;outer){
				if(inside&&search(o[0],o[1])) return;
				if(o[0] is block) inside=true;
			}
		}
		foreach(n;r.variables) source(n);
		foreach(n,_;r.components) source(n);
		chain~=q(r,block.s[at],block.s[at+1..$]);
		return true;
	}
	bool mentions(Expression e){
		foreach(x;e.subexpressions){
			if(auto id=cast(Identifier)x) if(nameOf(id) in users) return true;
			auto le=cast(LambdaExp)x;
			auto fd=le?le.fd:cast(FunctionDef)x;
			if(fd&&fd.body_&&mentions(fd.body_)) return true;
		}
		return false;
	}
	bool mentionedFrom(Expression s){ // (by the statement `s` of the block of the definition or one after it)
		return block.s.find!(x=>x is s).any!(x=>!isRefresh(x)&&mentions(x));
	}
	static CompoundExp[] continuingBranches(IteExp ite){ // (those after which the code after the conditional can run)
		return [ite.then,ite.othw].filter!(b=>b&&!definitelyReturns(b)).array;
	}
	bool changes(Expression e,ComponentRefresh r){ // (whether `e` contains assignments to components of an aggregate of which the value reads components, on the paths to the code after it)
		if(auto ite=cast(IteExp)e) return changes(ite.cond,r)||continuingBranches(ite).any!(b=>changes(b,r));
		auto de=cast(DefineExp)e;
		auto ae=cast(AAssignExp)e;
		if(de||ae) foreach(y;(de?de.e1:ae.e1).subexpressions) if(cast(IndexExp)y||cast(SliceExp)y)
			if(auto id=getIdFromComponent(y)) if(nameOf(id) in r.components) return true;
		foreach(c;e.components) if(changes(c,r)) return true;
		return false;
	}
	bool changesBefore(Expression e,CompoundExp target,ptrdiff_t at,ComponentRefresh r,ref bool reached){ // (as `changes`, on the paths to the end of `target.s[at]`, or to the start of `target`, if `e` contains it; `reached`: whether it does)
		if(!e.subexpressions.any!(x=>x is target)) return changes(e,r);
		if(e is target&&at<0) reached=true;
		if(reached) return false;
		if(auto ce=cast(CompoundExp)e){
			foreach(i,s;ce.s){
				if(changesBefore(s,target,at,r,reached)) return true;
				if(ce is target&&i==at) reached=true;
				if(reached) return false;
			}
			return false;
		}
		if(auto ite=cast(IteExp)e) return changes(ite.cond,r)||[ite.then,ite.othw].any!(b=>b&&b.subexpressions.any!(x=>x is target)&&changesBefore(b,target,at,r,reached));
		if(changes(e,r)) return true; // (e.g., in an earlier iteration of a loop)
		foreach(c;e.components) if(c.subexpressions.any!(x=>x is target)) return changesBefore(c,target,at,r,reached);
		return false;
	}
	bool changesOthers(Expression e){ // (whether something else than other components changed in `e`, on these paths)
		bool contains(Expression x,const(char)* p){ return x.loc.rep.ptr<=p&&p<x.loc.rep.ptr+x.loc.rep.length; }
		return others.any!((p){
			if(!contains(e,p)) return false;
			foreach(x;e.subexpressions) if(auto ite=cast(IteExp)x) if([ite.then,ite.othw].any!(b=>b&&contains(b,p)&&definitelyReturns(b))) return false;
			return true;
		});
	}
	static bool isRefresh(Expression e){
		auto fe=cast(ForgetExp)e;
		return fe&&fe.refresh;
	}
	bool place(CompoundExp target,size_t from,Expression end,bool ifUsed){ // (after the last change before the last use, or, except for `ifUsed`, after the first one after it, where nothing else has changed yet; also in the branches of a conditional in which something else changes. Returns whether there are new statements)
		auto to=end?target.s.countUntil!(s=>s is end):target.s.length;
		if(to<0) to=target.s.length;
		auto stop=from;
		while(stop<to&&!changesOthers(target.s[stop])) stop++;
		ptrdiff_t last=-1;
		foreach(i;from..stop<to?stop+1:target.s.length) if(!isRefresh(target.s[i])&&mentions(target.s[i])) last=i;
		bool added=false;
		if(stop<to&&last==stop&&placeInBranches(target.s[stop])) added=true;
		ptrdiff_t change=-1;
		foreach(i;from..stop) if(!isRefresh(target.s[i])&&(change<0||i<=last)) if(chain.any!(x=>changes(target.s[i],x[0]))) change=i;
		if(change<0||ifUsed&&change>last) return added; // (it can be uncomputed after its last use if no change is before)
		return insert(target,change)||added;
	}
	bool placeInBranches(Expression e){
		bool added=false;
		if(auto ite=cast(IteExp)e) foreach(b;continuingBranches(ite)) if(place(b,0,null,true)) added=true;
		return added;
	}
	bool insert(CompoundExp target,ptrdiff_t change){ // (after `target.s[change]`, or at the start of `target`)
		const(char)* after=(change>=0?target.s[change]:target).loc.rep.ptr;
		static bool reads(ComponentRefresh a,ComponentRefresh b){ return b.name in a.variables||b.name in a.components; }
		auto visiting=new bool[](chain.length);
		bool affected(size_t i){
			if(visiting[i]) return false; // (values that read each other by name, e.g., those of `a` and `b` for `(b,a):=(a,b)` in a loop)
			visiting[i]=true;
			scope(exit) visiting[i]=false;
			bool reached=false;
			foreach(s;chain[i][2]){
				if(changesBefore(s,target,change,chain[i][0],reached)) return true;
				if(reached) break;
			}
			return iota(chain.length).any!(j=>reads(chain[i][0],chain[j][0])&&affected(j));
		}
		bool added=false;
		foreach(k,x;chain){
			auto r=x[0];
			auto at=change+1;
			bool present=false;
			for(auto i=change+1;i<target.s.length&&isRefresh(target.s[i]);i++){
				auto y=(cast(ForgetExp)target.s[i]).refresh;
				if(y.definition is r.definition) present=true;
				else if(reads(r,y)) at=i+1;
			}
			if(present) continue;
			if(!affected(k)) continue;
			auto tried=q(r.definition,after);
			auto numSucceeded=succeeded.get(r.definition,null).length;
			if(tried in refreshed&&refreshed[tried]==numSucceeded) return added;
			refreshed[tried]=numSucceeded;
			auto n=new ComponentRefresh;
			n.name=r.name;
			n.value=r.value.copy();
			n.fd=fd;
			n.block=target;
			n.definition=r.definition;
			n.after=after;
			n.variables=r.variables;
			n.components=r.components;
			n.sources_=r.sources_;
			Identifier variable=null;
			definitionsIn(x[1],(Identifier id,Expression value){ if(id.loc.rep.ptr is r.definition) variable=id; });
			auto fe=mk!ForgetExp(x[1].loc,mk!Identifier(variable.loc,r.name),r.value.copy());
			fe.refresh=n;
			n.statement=fe;
			target.s=target.s[0..at]~fe~target.s[at..$];
			refreshes[r.definition]=refreshes.get(r.definition,null)~n;
			added=true;
		}
		return added;
	}
}
private void removeRefresh(ComponentRefresh r){ // (with those of the variables that read it)
	SetX!Id removed;
	removed.insert(r.name);
	Expression[] rest;
	foreach(x;r.block.s){
		auto forget=cast(ForgetExp)x;
		auto y=forget?forget.refresh:null;
		bool remove=y is r;
		if(y&&y.after is r.after){
			foreach(n;y.variables) if(n in removed) remove=true;
			foreach(n,_;y.components) if(n in removed) remove=true;
		}
		if(!remove){ rest~=x; continue; }
		removed.insert(y.name);
		refreshes[y.definition]=refreshes[y.definition].filter!(z=>z !is y).array;
	}
	r.block.s=rest;
}
bool refreshAfterChange(Declaration decl,Scope sc,ReturnExp earlyReturn=null){ // (`earlyReturn`: the one that needs the value, if it is not the current statement; `decl` cannot be uncomputed, which would be an error: if a statement after its definition changes components of an aggregate of which the definition only reads others, its function is analyzed again with a statement after the change that computes the value again; the errors of the current statement are then suppressed)
	if(refreshPending||sc.handler.suppress||!decl||!decl.name||decl.isSemError()||!cast(VarDecl)decl) return false;
	auto type=typeForDecl(decl);
	if(!type||type.isClassical()) return false;
	postponeReturns(sc);
	if(refreshPending) return true;
	foreach(d;decl.derivedSequence) if(!d.splitFrom&&!d.mergedFrom.length) if(refreshDefinition(d,sc,earlyReturn)) return true; // (also a definition in an earlier iteration of a loop)
	return false;
}
private bool refreshDefinition(Declaration source,Scope sc,ReturnExp earlyReturn){ // (`source`: the version that a definition introduces)
	auto key=source.loc.rep.ptr;
	if(!key||!source.name||!source.scope_) return false;
	auto fd=source.scope_.getFunction();
	while(fd&&(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes)) fd=fd.scope_?fd.scope_.getFunction():null; // (the functions of lowered loops, and those of join points)
	if(!fd||fd.errorsBeforeAnalysis<0||sc.handler.errorsHere!=fd.errorsBeforeAnalysis) return false;
	auto body_=fd.erpStage==2?fd.erpOrigBody_:fd.origBody_;
	if(!body_) return false;
	Expression current(CompoundExp ce,Q!(CompoundExp,size_t) p){
		auto loc=p[0].s[p[1]].loc.rep.ptr;
		foreach(s;ce.s) if(s.loc.rep.ptr is loc&&!cast(ForgetExp)s) return s;
		return null;
	}
	bool add(ref RefreshPlacement placement,const(char)* key,bool ifUsed){
		if(!placement.find(placement.block,placement.start-1,key)) return false;
		foreach(x;placement.chain) foreach(r;refreshes.get(x[0].definition,null)) if(r.otherChanges.length){ // (after it, the variables that the value reads could not be uncomputed)
			otherChanges[x[0].definition]=otherChanges.get(x[0].definition,null)~r.otherChanges;
			r.otherChanges=null;
			removeRefresh(r);
		}
		foreach(x;placement.chain) placement.others~=otherChanges.get(x[0].definition,null);
		if(earlyReturn) foreach(x;placement.body_.subexpressions) if(auto ce=cast(CompoundExp)x) foreach(s;ce.s)
			if(cast(ReturnExp)s&&s.loc.rep.ptr is earlyReturn.loc.rep.ptr&&(placement.place(ce,0,s,ifUsed)||placement.insert(ce,-1))) return true;
		Expression end=null; // (the statement in the block of the definition whose analysis needs the value, `null` for the end of the block)
		Q!(CompoundExp,Expression)[] inner; // (the blocks in the branches of `end` that contain the current statement, the innermost first, with the statements in them)
		foreach_reverse(p;analyzedPositions){
			end=current(placement.block,p);
			if(end) break;
		}
		void branches(Expression s){
			void add(CompoundExp ce){
				if(!ce) return;
				foreach(p;analyzedPositions) if(auto x=current(ce,p)){
					inner=q(ce,x)~inner;
					return branches(x);
				}
			}
			if(auto ce=cast(CompoundExp)s) add(ce);
			else if(auto ite=cast(IteExp)s){
				add(ite.then);
				add(ite.othw);
			}else if(auto fe=cast(ForExp)s) add(fe.bdy); // (for a `return` in the body)
			else if(auto we=cast(WhileExp)s) add(we.bdy);
			else if(auto re=cast(RepeatExp)s) add(re.bdy);
		}
		if(end) branches(end);
		if(end&&isLoopStatement(end)&&!placement.mentionedFrom(end)&&placement.place(placement.block,placement.start,end,ifUsed)) return true; // (it can be uncomputed before the loop, see `forgetBeforeReturningLoop`)
		if(end&&isLoopStatement(end)) foreach(b;inner) // (a `return` in a loop, whose earlier iterations can also have changed components, e.g., in `for i in 0..3{ if i=k{ return w; } w[1]⊕=t; }`; also before a change in an enclosing block that returns)
			if(definitelyReturns(b[0])&&(placement.place(b[0],0,b[1],ifUsed)||placement.insert(b[0],-1))) return true;
		return placement.placeInBranches(inner.length?inner[0][1]:end) // (e.g., where the analysis merges the branches of a conditional)
			||inner.any!(b=>placement.place(b[0],0,b[1],ifUsed))||placement.place(placement.block,placement.start,end,ifUsed)
			||inner.any!(b=>definitelyReturns(b[0])&&placement.insert(b[0],-1)); // (e.g., for `u:=!t; if k{ return (w,u); }` if the dependency of `t` is unknown before)
	}
	RefreshPlacement placement;
	placement.fd=fd;
	placement.body_=body_;
	if(!placement.initialize(key)) return false;
	bool addUser(const(char)* user){ // (a variable that is computed from it, whose uncomputation needs it)
		RefreshPlacement placement;
		placement.fd=fd;
		placement.body_=body_;
		return placement.initialize(user)&&add(placement,user,true);
	}
	if(!add(placement,key,false)&&!placement.userDefinitions.any!addUser) return false;
	refreshPending=fd;
	sc.handler.suppress++;
	return true;
}
private bool postponeMore(FunctionDef fd){ // (whether `--remove-loops` has rewritten the loops with returns of `fd`, and can still rewrite them in another way when `fd` is analyzed again, see `ast.looplowering.erpPostponing`)
	import ast.looplowering:erpPostponing,hasReturningLoop,hasAbortingLoop,startsPostponing;
	auto key=fd.loc.rep.ptr;
	if(startsPostponing(fd)){
		erpPostponing[key]=1;
		return true;
	}
	if(fd.erpStage!=2||!fd.erpOrigBody_) return false;
	auto attempt=key?erpPostponing.get(key,0):2;
	if(attempt>1||!hasReturningLoop(fd.erpOrigBody_)&&!hasAbortingLoop(fd.erpOrigBody_)) return false;
	erpPostponing[key]=attempt+1;
	return true;
}
void postponeReturns(Scope sc){ // (an error in a function whose loops with returns `--remove-loops` has rewritten, while the analysis before that had none: the function is analyzed again, with returns that run after the loops, see `postponeMore`; the errors of the current statement are then suppressed)
	if(refreshPending||sc.handler.suppress) return;
	auto fd=sc.getFunction();
	import ast.looplowering:startsPostponing;
	bool candidate(FunctionDef fd){ return fd.erpStage==2||fd.errorsBeforeAnalysis>=0&&sc.handler.errorsHere==fd.errorsBeforeAnalysis&&startsPostponing(fd); }
	while(fd&&!candidate(fd)) fd=fd.scope_?fd.scope_.getFunction():null; // (e.g., for the function of a lowered loop)
	if(!fd||fd.errorsBeforeAnalysis<0||sc.handler.errorsHere!=fd.errorsBeforeAnalysis||!postponeMore(fd)) return;
	refreshPending=fd;
	sc.handler.suppress++;
}
bool refreshOperands(Expression e,Scope sc){ // (for a temporary that cannot be uncomputed)
	foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&!id.constLookup) if(refreshAfterChange(id.meaning,sc)) return true;
	return false;
}
private void restartForRefresh(Scope sc){ // (once no analysis of a statement is in progress)
	if(!refreshPending) return;
	auto fd=refreshPending;
	refreshPending=null;
	sc.handler.suppress--;
	throw new RefreshRestart(fd);
}
private Declaration currentVersion(Id name,Location loc,Scope sc){
	auto d=sc.lookup(mk!Identifier(loc,name),false,true,Lookup.probing,null);
	return cast(DeadDecl)d?null:d;
}
private void beginRefresh(Expression original,Scope sc){ // (after the analysis of a statement: if it is the definition)
	if(!refreshes.length||!cast(DefineExp)original&&!cast(AssignExp)original) return;
	foreach(x;(cast(ABinaryExp)original).e1.subexpressions) if(auto id=cast(Identifier)x) foreach(r;refreshes.get(id.loc.rep.ptr,null)){
		if(loweringDepth&&r.verified) continue;
		r.active=false;
		r.changed=[];
		r.sourcesChanged=[];
		r.otherChanges=[];
		r.loopEnd=null;
		r.sources=[];
		r.analyzed=typeof(r.analyzed).init;
		activeRefreshes=activeRefreshes.filter!(y=>y !is r).array;
		if(original.isSemError()) continue;
		auto names=[r.name];
		foreach(n;r.variables) names~=n;
		bool ok=true;
		foreach(n;names){
			auto d=currentVersion(n,original.loc,sc);
			if(!d){ ok=false; break; }
			r.sources~=q(d,d.canonicalSource);
		}
		if(!ok) continue;
		auto preState=sc.getStateSnapshot(true);
		sc.handler.suppress++;
		foreach(n,es;r.components){
			if(!currentVersion(n,original.loc,sc)) ok=false;
			Expression[] a;
			foreach(e;es){
				a~=expressionSemantic(e.copy(),expSemContext(sc,ConstResult.yes,InType.no));
				if(!a[$-1].isSemCompleted()) ok=false;
			}
			r.analyzed[n]=a;
		}
		sc.handler.suppress--;
		sc.restoreStateSnapshot(preState);
		if(!ok) continue;
		r.active=true;
		activeRefreshes~=r;
	}
}
private Expression[] swappedComponents; // (of the aggregate that a swap consumes, which only changes these)
void noteRefreshConsumption(Declaration decl,Identifier use,Expression component,Scope sc,bool isForget){ // (see `Scope.consume`)
	if(!component&&swappedComponents.length){
		foreach(c;swappedComponents) noteRefreshConsumption(decl,use,c,sc,isForget);
		return;
	}
	if(loweringDepth||refreshing||!decl.name) return;
	if(use.scope_&&use.scope_.isNestedIn(sc)) sc=use.scope_; // (e.g., a branch that returns)
	foreach(r;activeRefreshes){
		const(char)* at=analyzedPositions.length?analyzedPositions[$-1][0].s[analyzedPositions[$-1][1]].loc.rep.ptr:null;
		if(!component&&!isForget&&decl.name.id in r.sources_) if(!r.sourcesChanged.any!(x=>x[0] is sc&&x[1] is at)) r.sourcesChanged~=q(sc,at);
		if(decl.name.id !in r.analyzed&&decl.name.id !in r.variables&&decl.name.id!=r.name) continue;
		if(component&&decl.name.id in r.analyzed&&r.analyzed[decl.name.id].all!(x=>guaranteedDisjointComponents(x,component,use.loc,sc,InType.no))) continue;
		if(decl.name.id==r.name) at=null; // (its value is still the same)
		if(!r.changed.any!(x=>x[0] is sc&&x[1] is at)) r.changed~=q(sc,at);
	}
}
private bool reachesFrom(Scope csc,Scope sc){ // (whether a path leads from `csc` to the current position in `sc`: not if `csc` returns or aborts on all of its paths, or if the two are in different branches of a conditional)
	if(sc.isNestedIn(csc)) return true;
	Scope branch=null,common=csc;
	for(;common&&!sc.isNestedIn(common);common=common.parentScope()) branch=common;
	if(!common) return true;
	if(common !is sc){
		auto other=sc;
		while(other&&other.parentScope() !is common) other=other.parentScope();
		auto b=cast(BlockScope)branch,o=cast(BlockScope)other;
		if(b&&o&&b.isBranch&&o.isBranch&&b.conditional is o.conditional) return false;
	}
	return !Scope.divergesWithin(csc,common);
}
private bool sameSource(ComponentRefresh r,Declaration d,int depth=0){ // (whether `d` has the value that its variable had at the definition, see `ComponentRefresh.sources`)
	if(r.sources.any!(s=>s[0].name.id==d.name.id&&(d is s[0]||d.canonicalSource is s[1]))) return true;
	auto versions=d.mergedFrom.length?d.mergedFrom:d.canonicalSource.mergedFrom; // (also of a merged version that `d` is split from, e.g., in a loop within another one)
	return versions.length&&depth<16&&versions.all!(m=>m.name&&sameSource(r,m,depth+1));
}
private bool sameValue(ComponentRefresh r,Scope sc){ // (whether the value is still the same)
	if(!r.active||r.changed.any!(x=>reachesFrom(x[0],sc))) return false;
	foreach(s;r.sources){
		auto d=currentVersion(s[0].name.id,r.statement.loc,sc);
		if(!d||!sameSource(r,d)) return false;
	}
	foreach(n,_;r.analyzed) if(!currentVersion(n,r.statement.loc,sc)) return false;
	return true;
}
void refreshAcrossLoop(Expression loop,Scope sc){ // (before the lowering of the analyzed loop `loop`, whose code can contain the code after the loop)
	if(loweringDepth) return;
	foreach(r;activeRefreshes) if(r.after is loop.loc.rep.ptr&&sameValue(r,sc)) r.loopEnd=r.after;
}
private Expression refreshSemantic(ForgetExp fe,Scope sc,ref StmFlags flags,bool resetConst){
	auto r=fe.refresh;
	auto ok=(loweringDepth||r.fd.erpStage==2)&&(r.verified||r.loopEnd)||sameValue(r,sc); // (also in the code without early returns, where merges give the variables other versions in loops that return, see `ast.looplowering.erpRewrite`)
	const(char)*[] before(Q!(Scope,const(char)*)[] changes){ return changes.filter!(x=>x[1]&&reachesFrom(x[0],sc)).map!(x=>x[1]).array; }
	r.otherChanges=ok?before(r.sourcesChanged):[];
	activeRefreshes=activeRefreshes.filter!(x=>x !is r).array;
	Expression[] s;
	if(ok){
		auto previous=currentVersion(r.name,fe.loc,sc);
		auto tmp=freshName();
		Identifier name(Id id){ return mk!Identifier(fe.var.loc,id); }
		auto value=fe.val.copy();
		if(cast(Identifier)value||cast(IndexExp)value||cast(SliceExp)value) value=mk!CallExp(value.loc,getPreludeSymbol("dup",value.loc,sc),value,false,false); // (it is only read)
		s=[cast(Expression)mk!DefineExp(fe.loc,name(tmp),value),mk!ForgetExp(fe.loc,name(r.name),name(tmp)),mk!DefineExp(fe.loc,name(r.name),name(tmp))];
		refreshing=true;
		sc.handler.suppress++;
		scope(exit){
			refreshing=false;
			sc.handler.suppress--;
		}
		foreach(ref x;s){
			x=statementSemantic(x,sc,flags,resetConst);
			if(x.isSemError()){ ok=false; break; }
		}
		if(ok&&previous) if(auto current=currentVersion(r.name,fe.loc,sc)){ // (the others that read the variable or compute it again later)
			foreach(x;activeRefreshes) if(x.sources.any!(y=>y[0].name.id==r.name)&&sameSource(x,previous))
				x.sources~=q(current,current.canonicalSource);
			if(r.active&&insideLoopBody(sc)){ // (the next iteration of the loop computes it again, unless the code after this statement changes what it reads)
				r.sources~=q(current,current.canonicalSource);
				activeRefreshes~=r;
			}
		}
	}
	if(!ok){ // (the function is analyzed as before, which reports the error)
		if(postponeMore(r.fd)) throw new RefreshRestart(r.fd);
		auto others=before(r.changed);
		if(!others.length&&currentVersion(r.name,fe.loc,sc)&&!r.changed.any!(x=>!x[1]&&reachesFrom(x[0],sc))) others~=r.after;
		if(others.length) otherChanges[r.definition]=otherChanges.get(r.definition,null)~others;
		removeRefresh(r);
		throw new RefreshRestart(r.fd);
	}
	r.verified=true;
	if(!succeeded.get(r.definition,null).any!(x=>x is r.after)) succeeded[r.definition]=succeeded.get(r.definition,null)~r.after;
	auto result=mk!CompoundExp(fe.loc,s);
	result.type=unit;
	result.setSemCompleted();
	return result;
}
}

Expression statementSemanticImplDefault(Expression e,Scope sc,ref StmFlags flags,bool resetConst=true){
	auto context=expSemContext(sc,ConstResult.yes,InType.no),oe=e;
	e=expressionSemantic(e,context);
	if(!e.isSemError()){
		sc.error("not supported at this location",oe.loc);
		e=oe; // (`e` could e.g. be a type)
		e.setSemForceError();
	}
	return e;
}

static if(language==silq)
private Expression withHeadersFirst(Expression s,Scope sc,ref StmFlags flags,bool resetConst){ // (an `if` statement or a loop of the transformation of a `with` statement whose condition or bounds read the length of an array or another classical part of a quantum value that its blocks change, with variables for them, as the inverse cannot evaluate them again, e.g., `c:=xs[0].length=2; if c{ … }` for `if xs[0].length=2{ xs[0]:=xs[0]~[0:𝔹]; }`; otherwise, `null`)
	import ast.reverse:readsChangedPart;
	static void headers(Expression s,scope Expression delegate(Expression) dg){ // (also replaces them)
		if(auto ite=cast(IteExp)s) ite.cond=dg(ite.cond);
		else if(auto re=cast(RepeatExp)s) re.num=dg(re.num);
		else if(auto fe=cast(ForExp)s) if(auto range=fe.aggr.isRange) fe.aggr=ForAggregate(ForRange(range.leftExclusive,dg(range.left),range.step?dg(range.step):null,range.rightExclusive,dg(range.right)));
	}
	static CompoundExp[] blocks(Expression s){
		if(auto ite=cast(IteExp)s) return [ite.then,ite.othw];
		if(auto re=cast(RepeatExp)s) return [re.bdy];
		return [(cast(ForExp)s).bdy];
	}
	static Expression statement(Expression r){ // (without the statements that the analysis adds)
		auto ce=cast(CompoundExp)r;
		if(!ce) return cast(IteExp)r||cast(RepeatExp)r||cast(ForExp)r?r:null;
		if(ce.loweredFrom) return statement(ce.loweredFrom);
		foreach(s;ce.s) if(auto f=statement(s)) return f;
		return null;
	}
	bool reads=false; // (only for quantum values whose types do not show their sizes)
	headers(s,(Expression e){
		foreach(id;e.freeIdentifiers){
			auto vd=cast(VarDecl)sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null);
			if(vd&&!cast(DeadDecl)vd&&vd.vtype&&!vd.vtype.isClassical()&&vd.vtype.hasClassicalComponent()) reads=true;
		}
		return e;
	});
	if(!reads) return null;
	auto original=s.copy();
	auto state=sc.getStateSnapshot(true);
	auto before=flags;
	auto r=statementSemantic(s,sc,flags,resetConst,false);
	auto analyzed=r.isSemError()?null:statement(r);
	if(!analyzed) return r;
	bool changed=false;
	headers(analyzed,(Expression e){ changed|=e&&readsChangedPart(e,blocks(analyzed)); return e; });
	if(!changed) return r;
	sc.restoreStateSnapshot(state);
	flags=before;
	Expression[] statements;
	headers(original,(Expression e){
		if(!e||cast(LiteralExp)e) return e;
		auto value=temporaryIdentifier(e.loc);
		statements~=mk!DefineExp(e.loc,value,e);
		return cast(Expression)value.copy();
	});
	auto lowered=mk!CompoundExp(s.loc,statements~original);
	foreach(ref x;lowered.s){
		x=statementSemantic(x,sc,flags,resetConst);
		propErr(x,lowered);
	}
	lowered.type=unit;
	if(!lowered.isSemError()) lowered.setSemCompleted();
	return lowered;
}
Expression statementSemantic(Expression e,Scope sc,ref StmFlags flags,bool resetConst=true,bool headersFirst=true)in{
	assert(sc.allowsLinear());
}do{
	if(e.isSemCompleted()) return e;
	if(auto r=openUpdatedVariable(e,sc,flags,resetConst)) return r;
	static if(language==silq) if(headersFirst&&isWithTransformation(sc)&&(cast(IteExp)e||cast(RepeatExp)e||cast(ForExp)e)) if(auto r=withHeadersFirst(e,sc,flags,resetConst)) return r;
	Expression[] decays;
	static if(language==silq) decays~=forgetsBeforeLoopRedefinition(e,sc,flags,resetConst);
	decays~=decayTypeMentions(e,sc,flags,resetConst);
	auto typeConstBlockSave=sc.saveTypeConstBlocks();
	static if(language==silq) scope(failure) sc.releaseTypeConstBlocks(typeConstBlockSave,true); // (a restart of the function from the analysis of a closure in the statement, whose variables do not stay `const`)
	static if(language==silq) auto factBlock=cast(BlockScope)sc,numFacts=factBlock?factBlock.facts.length:0;
	e = e.dispatchStm!(statementSemanticImpl,statementSemanticImplDefault,true)(sc,flags,resetConst);
	if(!e.type) e.type=unit;
	e.setSemCompleted();
	if(resetConst&&!sc.resetConst(e,true,InType.no))
		e.setSemForceError();
	static if(language==silq) warnDiscardedCall(e,sc); // e.g., `X(x);` instead of `x := X(x);`
	sc.releaseTypeConstBlocks(typeConstBlockSave,resetConst);
	static if(language==silq) sc.clearConsumed();
	static if(language==silq) if(factBlock) factBlock.recordPosition(e,numFacts);
	if(decays.length){
		auto r=mk!CompoundExp(e.loc,decays~e);
		r.type=definitelyReturns(r)?bottom:unit; // (as for a block, see `compoundExpSemantic`, e.g., for the decays before a `return` whose value calls a closure that consumes a variable that the types of live variables mention, e.g., `return ((λ()⇒move(s))(),y);` with `y:𝔹^s`)
		foreach(x;r.s) propErr(x,r);
		if(!r.isSemError()) r.setSemCompleted();
		return r;
	}
	return e;
}

CompoundExp controlledCompoundExpSemantic(CompoundExp ce,Scope sc,ref StmFlags flags,Expression control,Dependency controlDependency,Annotation restriction_,RestrictionCause restrictionCause=RestrictionCause.init)in{
	//assert(!ce.blscope_);
}do{
	static if(language==silq){
		if(flags&StmFlags.quantumReturn) restriction_=max(Annotation.mfree,restriction_);
		if(control.type&&!control.type.isClassical()){
			if(!ce.blscope_) ce.blscope_=new BlockScope(sc,restriction_,restrictionCause);
			ce.blscope_.addControlDependency(controlDependency);
		}
	}
	return compoundExpSemantic(ce,sc,flags,restriction_,restrictionCause:restrictionCause);
}

CompoundExp compoundExpSemantic(CompoundExp ce, Scope sc, ref StmFlags flags, Annotation restriction_=Annotation.none, bool blscope=true, bool resetConst=true, RestrictionCause restrictionCause=RestrictionCause.init){
	static if(language==silq){
		if(flags&StmFlags.quantumReturn) restriction_=max(Annotation.mfree,restriction_);
	}
	auto bsc = sc;
	if(blscope) {
		if(!ce.blscope_) ce.blscope_=new BlockScope(sc,restriction_,restrictionCause);
		bsc = ce.blscope_;
		ce.blscope_.block=ce;
		static if(language==silq) ce.blscope_.startAnalysis();
		static if(language==silq) bsc.unreachableCode=false; // (of an earlier analysis)
	}
	foreach(i,ref e;ce.s){
		//imported!"util.io".writeln("BEFORE: ",e," ",typeid(e)," ",e.sstate," ",bsc.getStateSnapshot());
		static if(language==silq){
			auto original=e;
			bool offered=bsc.loopContinuation.offer(ce.s,i,bsc,restriction_,resetConst);
			auto codeAfter=bsc.codeAfterStatement;
			bsc.codeAfterStatement=codeAfter||i+1<ce.s.length; // (also after a block of statements in the same scope)
		}
		static if(language==silq){
			bsc.positions~=q(ce,i);
			scope(exit) bsc.positions=bsc.positions[0..$-1];
			analyzedPositions~=q(ce,i);
			scope(exit) analyzedPositions=analyzedPositions[0..$-1];
		}
		static if(language==silq) erpBeforeStatement(ce,i,bsc);
		e=statementSemantic(e,bsc,flags,resetConst:resetConst);
		static if(language==silq){
			if(orderedRangesNeeded){
				orderedRangesNeeded=false;
				if(auto fd=bsc.getFunction()) fd.weakenedByRanges=true;
			}
			restartForRefresh(bsc);
			beginRefresh(original,bsc);
		}
		static if(language==silq) bsc.codeAfterStatement=codeAfter;
		static if(language==silq) if(i+1<ce.s.length&&definitelyReturns(e)) bsc.unreachableCode=true; // (the rest of the block never runs, e.g., after `assert(false)`)
		propErr(e,ce);
		if(blscope&&resetConst) bsc.afterStatement();
		static if(language==silq){
			erpAfterStatement(original,ce.s,i,bsc);
			if(offered&&bsc.loopContinuation.finish(original)){
				ce.s=ce.s[0..i+1]; // the lowered loop absorbed the rest of the block
				break;
			}
		}
		if(restriction_<Annotation.mfree && flags&StmFlags.quantumReturn && i+1<ce.s.length){
			auto nce=new CompoundExp(ce.s[i+1..$]);
			nce.loc=ce.s[i+1].loc.to(ce.s[$-1].loc);
			ce.s=ce.s[0..i+1];
			nce=compoundExpSemantic(nce,bsc,flags,max(restriction_,Annotation.mfree),blscope:true,resetConst:resetConst,restrictionCause:findQuantumReturn(ce.s[i]));
			propErr(nce,ce);
			ce.s~=nce;
			if(nce.blscope_) bsc.merge(false,nce.blscope_);
			break;
		}
		//imported!"util.io".writeln("AFTER: ",e," ",typeid(e)," ",e.sstate," ",bsc.getStateSnapshot());
	}
	ce.type=definitelyReturns(ce)?bottom:unit;
	ce.setSemCompleted();
	return ce;
}
static if(language==silq)
CompoundExp unreachableSemantic(Expression[] stms,Expression prev,Scope sc,ref StmFlags flags,Annotation restriction_,bool resetConst){ // (copies of the statements after `prev` in a block of `sc`, as `compoundExpSemantic` analyzes them, e.g., after a loop whose lowering drops them)
	sc.droppedCodeAnalysis++; // (their loops are analyzed as without the lowering, see `shouldLowerLoop`)
	scope(exit) sc.droppedCodeAnalysis--;
	static if(language==silq){ // (they do not run, see `Scope.inUnreachableCode`)
		auto unreachable=sc.unreachableCode;
		sc.unreachableCode=true;
		scope(exit) sc.unreachableCode=unreachable;
	}
	auto codeAfter=sc.codeAfterStatement;
	sc.codeAfterStatement=false; // (they are the rest of the block)
	scope(exit) sc.codeAfterStatement=codeAfter;
	auto ce=new CompoundExp(stms.map!(s=>s.copy()).array);
	ce.loc=stms[0].loc.to(stms[$-1].loc);
	if(restriction_<Annotation.mfree&&flags&StmFlags.quantumReturn){
		ce=compoundExpSemantic(ce,sc,flags,Annotation.mfree,blscope:true,resetConst:resetConst,restrictionCause:findQuantumReturn(prev));
		if(ce.blscope_) sc.merge(false,ce.blscope_);
		return ce;
	}
	return compoundExpSemantic(ce,sc,flags,restriction_,blscope:false,resetConst:resetConst);
}

VarDecl varDeclSemantic(VarDecl vd,Scope sc){
	bool success=true;
	vd.type=unit;
	if(!vd.vtype){
		assert(vd.dtype,text(vd));
		vd.dtype=expressionSemantic(vd.dtype, ExpSemContext.forType(sc));
		vd.vtype=typeSemantic(vd.dtype,sc);
		propErr(vd.dtype, vd);
	}
	if(vd.name && !vd.scope_) makeDeclaration(vd,success,sc,false,false);
	if(!success) vd.setSemError();
	vd.setSemCompleted();
	return vd;
}

Dependency getDependencyImpl(Expression e,Scope sc){
	auto result=Dependency(false);
	if(e.type&&e.type.isClassical()) return result;
	foreach(c;e.components)
		result.joinWith(getDependency(c,sc));
	return result;
}
private Declaration dependencyDecl(Identifier id,Scope sc){ return dependencyDecl(id.meaning,sc); }
private Declaration dependencyDecl(Declaration decl,Scope sc){ // (the declaration through which `sc` tracks `decl`)
	while(decl&&decl.splitFrom&&decl.scope_&&(decl.scope_.getFunction()!=sc.getFunction()||decl.scope_ !is sc&&decl.scope_.isNestedIn(sc)))
		decl=decl.splitFrom; // (captures, and versions split into nested scopes that were merged, e.g., the branches of an `if` expression)
	return decl;
}
private Dependency consumedDependency(Declaration decl,Scope sc){
	if(!sc.dependencyTracked(decl))
		if(auto pd=sc.consumedDepLog.getPtr(decl))
			return pd.dup;
	return sc.getDependency(decl);
}
Dependency getDependencyImpl(Identifier id,Scope sc){
	auto result=Dependency(false);
	if(!id.meaning||id.type&&id.type.isClassical()) return result;
	auto decl=dependencyDecl(id,sc);
	if(!sc.dependencyTracked(decl)&&!sc.consumedDepLog.getPtr(decl))
		sc.addDefaultDependency(decl); // TODO: ideally can be removed
	result.dependencies.insert(decl);
	if(!id.constLookup&&!id.implicitDup||id.byRef)
		result.replace(decl,consumedDependency(decl,sc));
	return result;
}
Dependency getDependencyImpl(LambdaExp le,Scope sc){
	return getFunctionDependency(le.fd,sc);
}

Dependency getDependencyImpl(CallExp ce,Scope sc){
	auto result=Dependency(false);
	if(ce.type&&ce.type.isClassical()) return result;
	if(auto ft=cast(ProductTy)ce.e.type){
		if(ft.annotation<Annotation.qfree){
			result.isTop=true;
			return result;
		}
	}
	foreach(c;ce.components)
		result.joinWith(getDependency(c,sc));
	return result;
}

bool hasOnlyQfreeCalls(Expression e){
	if(auto ce=cast(CallExp)e){
		if(auto ft=cast(ProductTy)ce.e.type)
			if(ft.annotation<Annotation.qfree)
				return false;
	}
	if(auto vfe=cast(VectorForExp)e){
		if(vfe.fd){
			if(auto ft=cast(ProductTy)typeForDecl(vfe.fd))
				if(ft.annotation<Annotation.qfree)
					return false;
		}
	}
	if(cast(FunctionDef)e||cast(LambdaExp)e) return true;
	foreach(c;e.components)
		if(!hasOnlyQfreeCalls(c))
			return false;
	return true;
}

Dependency getDependencyImpl(LetExp le,Scope sc){ // TODO: fix
	auto result=Dependency(false);
	if(le.type&&le.type.isClassical()) return result;
	if(!le.isForward(true)&&!le.s.s.all!(s=>hasOnlyQfreeCalls(s))){
		result.isTop=true;
		return result;
	}
	if(auto bsc=le.s.blscope_) if(auto id=cast(Identifier)le.e){ // (the result is a local of the `let`)
		auto decl=id.meaning;
		if(decl&&decl.scope_&&decl.scope_.isNestedIn(bsc)&&sc.consumedDepLog.getPtr(decl)){
			result.dependencies.insert(decl);
			Scope.substituteConsumed(result,sc.consumedDepLog);
			return result;
		}
	}
	foreach(c;le.components)
		result.joinWith(getDependency(c,sc));
	if(le.s.blscope_) Scope.substituteConsumed(result,sc.consumedDepLog); // (the `let`'s locals are replaced by what they depended on)
	return result;
}

Dependency getDependencyImpl(VectorForExp vfe,Scope sc){
	auto result=Dependency(false);
	if(vfe.type&&vfe.type.isClassical()) return result;
	if(vfe.fd){
		if(auto ft=cast(ProductTy)typeForDecl(vfe.fd))
			if(ft.annotation<Annotation.qfree){
				result.isTop=true;
				return result;
			}
	}
	foreach(c;vfe.components)
		result.joinWith(getDependency(c,sc));
	return result;
}

Dependency getDependency(Expression e,Scope sc){
	static if(language==psi) return Dependency(false); // (in PSI, all data is classical: dependencies are not tracked)
	return e.dispatchExp!(getDependencyImpl,getDependencyImpl)(sc);
}

// what `getDependency(e,sc)` is formed from (see `DefinitionSources`)
DefinitionSources getDependencySources(Expression e,Scope sc){
	auto r=DefinitionSources.empty;
	void add(Expression e){
		if(!r.known||e.type&&e.type.isClassical()) return;
		if(auto id=cast(Identifier)e){
			if(!id.meaning) return;
			auto decl=dependencyDecl(id,sc);
			if(!id.constLookup&&!id.implicitDup||id.byRef) r.consume(decl,consumedDependency(decl,sc));
			else r.reads.insert(decl);
			return;
		}
		if(auto le=cast(LambdaExp)e){
			r.join(getFunctionDependencySources(le.fd,sc));
			return;
		}
		if(auto ce=cast(CallExp)e){
			if(auto ft=cast(ProductTy)ce.e.type) if(ft.annotation<Annotation.qfree) r=DefinitionSources.init;
		}else if(auto le=cast(LetExp)e){
			if(!le.isForward(true)&&!le.s.s.all!(s=>hasOnlyQfreeCalls(s))) r=DefinitionSources.init;
		}else if(auto vfe=cast(VectorForExp)e){
			if(vfe.fd) if(auto ft=cast(ProductTy)typeForDecl(vfe.fd)) if(ft.annotation<Annotation.qfree) r=DefinitionSources.init;
		}
		foreach(c;e.components) add(c);
	}
	add(e);
	return r;
}
DefinitionSources getFunctionDependencySources(FunctionDef fd,Scope sc){ // (see `getFunctionDependency`)
	auto r=DefinitionSources.empty;
	foreach(decl;fd.capturedDecls){
		if(decl.isSemError()||fd.captures[decl][0].isSemError()) continue;
		auto type=typeForDecl(decl);
		if(type&&type.isClassical()) continue;
		if(fd.isConsumedCapture(decl)) r.consume(decl,sc.getDependency(decl));
		else r.reads.insert(dependencyDecl(decl,sc));
	}
	return r;
}

static if(language==silq) LambdaExp definingLambda(Declaration meaning){ // (the lambda that a variable is defined as, also through the versions that it is split from, e.g., for the spent version of a `once` function, see `callSemantic`)
	for(auto d=meaning;d;d=d.splitFrom){
		auto vd=cast(VarDecl)d;
		if(!vd||!vd.definition) continue;
		auto le=cast(LambdaExp)unwrap(vd.definition.e2);
		if(!le||!le.fd||vd.definition.e1.isSemError()) return null;
		if(auto id=cast(Identifier)unwrap(vd.definition.e1)) if(id.meaning is vd) return le;
		return null;
	}
	return null;
}
Dependency getFunctionDependency(FunctionDef fd,Scope sc,bool constOnly=false){
	auto dep=Dependency();
	foreach(decl;fd.capturedDecls){
		if(decl.isSemError()||fd.captures[decl][0].isSemError()) continue;
		auto type=typeForDecl(decl);
		if(type&&type.isClassical()) continue;
		if(fd.isConsumedCapture(decl)){
			if(!constOnly) dep.joinWith(sc.getDependency(decl));
		}else dep.dependencies.insert(dependencyDecl(decl,sc)); // (a variable of an enclosing function can have versions in the functions between it and `sc`, e.g., for `a` in `def h(){ u:=0:𝔹; for k in 0..2{ def g(const y:𝔹)lifted⇒y⊕a; u=g(a); } return a; }` within another closure)
	}
	return dep;
}

void updateFunctionDependency(FunctionDef fd){
	auto sc=fd.scope_;
	if(!sc) return;
	if(fd.isToplevelDeclaration()) return;
	if(sc.rnsymtab.get(fd.getId,null) !is fd) return;
	auto tracked=sc.dependencyTracked(fd);
	auto sources=fd.definitionSources;
	sc.addDependency(fd,getFunctionDependency(fd,sc));
	if(tracked) sources.join(getFunctionDependencySources(fd,sc));
	else sources=getFunctionDependencySources(fd,sc);
	fd.definitionSources=sources;
}

Identifier consumes(Expression e){
	if(!e.constLookup){
		if(auto id=cast(Identifier)e)
			if(!id.implicitDup)
				return id;
	}
	foreach(c;e.components)
		if(auto id=c.consumes())
			return id;
	return null;
}

bool isLiftedImpl(Expression e,Scope sc){
	if(e.type&&e.type.isClassical()) return true;
	foreach(c;e.components)
		if(!isLifted(c,sc))
			return false;
	return true;
}

bool isLiftedImpl(Identifier id,Scope sc){
	return id.constLookup/+||id.implicitDup+/; // implicit dup may change, so have to track
}

bool isLiftedImpl(CallExp ce,Scope sc){
	if(ce.type&&ce.type.isClassical()) return true;
	if(auto ft=cast(ProductTy)ce.e.type){
		if(ft.annotation<Annotation.qfree){
			return false;
		}
	}
	foreach(c;ce.components){
		if(c is ce.e&&c.type&&c.type.isClassical()) continue; // (e.g., the function of a lowered operator)
		if(!isLifted(c,sc))
			return false;
	}
	return true;
}

static if(language==silq)
bool isLiftedImpl(VectorForExp vfe,Scope sc){ // (not, e.g., `[H(0) for i in 0..n]`)
	if(vfe.type&&vfe.type.isClassical()) return true;
	return !(vfe.fd&&vfe.fd.annotation<Annotation.qfree)&&isLiftedImpl(cast(Expression)vfe,sc);
}

static if(language==silq)
bool isLiftedImpl(LetExp le,Scope sc){
	if(le.type&&le.type.isClassical()) return true;
	if(le.isForward(true)) return isLiftedImpl(cast(Expression)le,sc);
	auto bsc=le.s.blscope_;
	bool isLocal(Declaration meaning){
		if(!bsc||!meaning) return false;
		for(auto d=meaning;d;d=d.splitFrom){
			if(!d.scope_||!d.scope_.isNestedIn(bsc)) return false;
			if(!d.splitFrom) return true;
		}
		return false;
	}
	bool checkCaptures(FunctionDef fd){ // (not if it consumes a variable from outside, e.g., `t` for `let{ def g()⇒X(t); } in g()`)
		return fd.capturedDecls.all!(d=>!(d in fd.captures)||fd.captures[d].all!(id=>id.constLookup||isLocal(id.meaning)||id.type&&id.type.isClassical()));
	}
	bool check(Expression e){
		if(auto id=cast(Identifier)e)
			return id.constLookup||isLocal(id.meaning); // (as for identifiers, an implicit `dup` may become a consumption)
		if(auto le=cast(LambdaExp)e) return checkCaptures(le.fd);
		if(auto ce=cast(CallExp)e){
			if(auto ft=cast(ProductTy)ce.e.type)
				if(ft.annotation<Annotation.qfree)
					return false;
		}
		foreach(c;e.components)
			if(!check(c))
				return false;
		return true;
	}
	bool checkStm(Expression s){
		if(auto ce=cast(CompoundExp)s) return ce.s.all!(x=>checkStm(x));
		if(auto ite=cast(IteExp)s) return check(ite.cond)&&checkStm(ite.then)&&(!ite.othw||checkStm(ite.othw));
		if(auto fe=cast(ForgetExp)s) return check(fe.var);
		if(auto fd=cast(FunctionDef)s) return checkCaptures(fd);
		return check(s);
	}
	if(!le.s.s.all!(s=>checkStm(s))) return false;
	return check(le.e);
}

bool isLifted(Expression e,Scope sc){
	/+if(e.isQfree()){
		if(!consumes(e)) return true;
		if(astopt.allowUnsafeCaptureConst && !e.getDependency(sc).isTop) return true;
	}
	return false;+/
	if(astopt.allowUnsafeCaptureConst&&!e.getDependency(sc).isTop) return true;
	if(auto id=cast(Identifier)e) return isLiftedImpl(id,sc);
	if(auto id=cast(CallExp)e) return isLiftedImpl(id,sc);
	if(auto le=cast(LetExp)e) return isLiftedImpl(le,sc);
	static if(language==silq) if(auto vfe=cast(VectorForExp)e) return isLiftedImpl(vfe,sc);
	return isLiftedImpl(e,sc);
}
bool isLiftedBuiltIn(Expression e){ // TODO: implement in terms of dispatchExp?
	if(e.implicitDup) return true;
	if(cast(AddExp)e||cast(SubExp)e||cast(NSubExp)e||cast(MulExp)e||cast(DivExp)e||cast(IDivExp)e||cast(ModExp)e||cast(PowExp)e||cast(BitOrExp)e||cast(BitXorExp)e||cast(BitAndExp)e||cast(UPlusExp)e||cast(UMinusExp)e||cast(UNotExp)e||cast(UBitNotExp)e||cast(AndThenExp)e||cast(OrElseExp)e||cast(OrExp)e||cast(XorExp)e||cast(AndExp)e||cast(LtExp)e||cast(LeExp)e||cast(GtExp)e||cast(GeExp)e||cast(EqExp)e||cast(NeqExp)e||cast(AssertExp)e)
		return true;
	if(cast(LiteralExp)e) return true;
	if(cast(SliceExp)e) return true;
	if(auto tae=cast(TypeAnnotationExp)e)
		return isLiftedBuiltIn(tae.e);
	return false;
}

struct DefineLhsContext{
	ExpSemContext expSem;
	@property sc(){ return expSem.sc; }
	@property constResult(){ return expSem.constResult; }
	@property inType(){ return expSem.inType; }
	static if(language==silq)
	Id nameIndex(Expression component,Expression original=null,Expression[] checks=null){ // (an index, or a slice, see `getIdFromComponent`; `original`, `checks`: an access through slices, see `Scope.DeclProp.ComponentReplacement`)
		auto name=freshName();
		sc.nameIndex(component,name,original,checks,!assignment);
		return name;
	}
	bool erroneousInitializer=false; // (error recovery: the type of the right-hand side may be incomplete, e.g., with the provisional return type of a function in a cycle that turns out to have an error, so the number of its entries is not checked)
	bool assignment=false; // (the left-hand side of an assignment, which is not a reversed call)
	Expression type;
	Expression initializer;
}
private Expression withoutLets(Expression e){ // (`e` with the values of its `let` expressions if the evaluation determines them, also of those that the analysis adds for the forgets of variables after their last uses in `e`, e.g., in `n:=xs.length-1`, see `ast.lastuse`)
	return e.subexpressions.any!(x=>!!cast(LetExp)x)?e.eval():e;
}
void defineKnownValue(VarDecl vd,Expression e){ // (`vd` has the value of `e`, see `knownValueOf` and `knownSourceOf`)
	vd.knownValue=definedValue(e);
	if(vd.knownValue) foreach(x;vd.knownValue.subexpressions) if(auto fe=cast(FieldExp)x) if(fe.f.name=="length") if(auto id=cast(Identifier)fe.e) if(auto source=cast(VarDecl)id.meaning) source.lengthKnown=true;
	static if(language==silq) if(vd.knownValue) vd.knownSource=withoutLets(e);
}
Expression definedValue(Expression e){ // (the known value of a variable that `e` defines, a deterministic classical number, in terms of variables without known values, see `knownValueOf`)
	static if(language==psi) e=withoutForwarding(e);
	if(!hasKnownValueType(e)||e.getAnnotation()<deterministic) return null;
	e=withoutLets(e);
	if(hasBinders(e)) return null;
	e=withoutImplicitDups(e);
	auto r=knownForm(e,null);
	return r is e?e.eval():r;
}
private Expression withoutImplicitDups(Expression e){ // (`e` as a value, e.g., `n` for an implicit duplicate of `n`)
	if(!e.subexpressions.any!(x=>x.implicitDup)) return e;
	Expression.CopyArgs args={preserveSemantic: true};
	args.postCopy=(Expression x,Expression c){
		if(!c.implicitDup) return;
		c.implicitDup=false;
		c.constLookup=true;
	};
	return e.copy(args);
}
package Expression unwrapValue(Expression e){ // (as `unwrap`, but not through a coercion that can change the value of a classical integer, to `!𝔹` from another type, e.g., `n coerce !𝔹`, which is `1` for `n=2`, see `factAtom`)
	if(auto tae=cast(TypeAnnotationExp)e){
		if(tae.type&&isSubtype(tae.type,Bool(true))&&!(tae.e.type&&isSubtype(tae.e.type,Bool(true)))) return e;
		return unwrapValue(tae.e);
	}
	if(auto let=cast(LetExp)e)
		if(auto fwd=let.isForward(false))
			return unwrapValue(fwd);
	return e;
}
package Expression factAtom(Expression e,bool raw=false){ // (the side of a fact for `e`, a deterministic classical integer, see `Fact`: its known form, if that is a variable without a known value or an integer constant, or else another expression, e.g., `m+1` or `f(m)` for a deterministic function `f`; `raw`: `e`, not its known form, e.g., at the end of the body of a `do`-`while` loop, whose versions have the values at its exit, see `statementSemanticImpl(DoWhileExp)`)
	if(!e||!e.isSemCompleted()||e.isSemError()||!hasKnownValueType(e)) return null;
	if(e.subexpressions.any!(x=>!!cast(FieldExp)x)) e=e.eval(); // (with the lengths that the types give, e.g., `n₍₁₎` for `w.length` with `w:𝔹^n₍₁₎` after a merge)
	else e=withoutLets(e);
	if(!e.isDeterministic()||hasBinders(e)) return null;
	if(e.freeIdentifiers.any!(id=>id.meaning&&id.meaning.isToplevelDeclaration()&&cast(VarDecl)id.meaning&&id.getInitializer())) e=e.eval(); // (with the values of the constants of the program, e.g., `2+k` for `START+k` after `START:=2;`)
	auto k=unwrapValue(raw?e:knownForm(e,null));
	if(k.isSemError()) return null;
	if(k.isSemCompleted()&&!k.isSemEvaluated()) foreach(x;k.subexpressions) if(cast(CallExp)x){ k=unwrapValue(k.eval()); break; } // (with the values of the calls of simple value aliases, e.g., `i₍₀₎` for `tag[τs][i₍₀₎](x)` after `def tag[τs:*[]][i:!ℕ](const x:τs[i])⇒i;`, see `ast.expression.valueAliasBody`)
	if(auto c=k.asIntegerConstant(true)) return makeIntConstant(c.get,k.type);
	if(auto id=cast(Identifier)k){
		auto vd=cast(VarDecl)id.meaning;
		if(vd&&!vd.isToplevelDeclaration()&&hasKnownValueType(id)) return id; // (also one whose known value its known form does not use, e.g., of a variable from before a loop in its body, which is a variable without a known value there, e.g., `d` for `x[b..d]` and `x[d+1..8]` in `for t in 0..c { … }` after `d:=a+1`)
		return null;
	}
	if(!k.isSemCompleted()||!k.type||!hasKnownValueType(k)||!k.isDeterministic()||hasBinders(k)) return null;
	return k;
}
private Expression factAtomType(Expression a){ // (of the values of a side of a fact, see `factAtom`)
	if(auto id=cast(Identifier)a) return typeForDecl(id.meaning);
	return a.type;
}
private Fact contradiction(){ // (of code that does not run, as the known values of variables contradict its condition, e.g., `n>0` after `n:=0`, see `contradicted`: a fact without variables that does not hold)
	return Fact([makeIntConstant(ℤ(1),ℕt(true)),makeIntConstant(ℤ(0),ℕt(true))],false,Fact.Order.less);
}
private bool isContradiction(Fact f){
	if(f.order!=Fact.Order.less) return false;
	auto a=f.sides[0].asIntegerConstant(),b=f.sides[1].asIntegerConstant();
	return a&&b&&!(a.get()<b.get());
}
bool contradicted(Scope sc){ // (the code at `sc` does not run, see `contradiction`)
	return sc.visibleFacts().any!isContradiction;
}
bool skipsNeverTaken(Scope sc){ // (the analysis at `sc` is part of an iteration of the analysis of a loop that can skip branches, see `skipNeverTaken`)
	for(auto s=sc;s;s=s.parentScope()){
		if(cast(FunctionScope)s) break;
		if(auto bs=cast(BlockScope)s) if(bs.isLoopBody&&bs.skipsNeverTaken) return true;
	}
	return false;
}
private bool endsAsWritten(Expression s,Scope sc){ // (whether a statement that is not analyzed returns or aborts on each path, also by a call of a function whose return type is `⊥`)
	if(auto ce=cast(CompoundExp)s) return ce.s.any!(x=>endsAsWritten(x,sc));
	if(auto ite=cast(IteExp)s) return ite.othw&&endsAsWritten(ite.then,sc)&&endsAsWritten(ite.othw,sc);
	static if(language==silq) if(auto we=cast(WithExp)s) return endsAsWritten(we.trans,sc)||endsAsWritten(we.bdy,sc);
	if(definitelyReturns(s)) return true;
	auto de=cast(DefineExp)s;
	Expression e=de?de.e2:s;
	bool[] squares; // (for each call, whether it passes arguments in brackets, e.g., the inner one of `fail[n]()`)
	for(;;){
		if(auto ce=cast(CallExp)e){ squares~=ce.isSquare; e=ce.e; }
		else if(auto idx=cast(IndexExp)e){ squares~=true; e=idx.e; }
		else break;
	}
	auto id=squares.length?cast(Identifier)e:null;
	auto decl=id?sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null):null;
	auto type=decl?typeForDecl(decl):null;
	foreach_reverse(square;squares){
		auto ft=cast(ProductTy)type;
		while(ft&&ft.isSquare&&!square) ft=cast(ProductTy)ft.cod; // (implicit arguments)
		if(!ft) return false;
		type=ft.cod;
	}
	return type&&isEmpty(type);
}
private void definesAsWritten(Expression s,Scope sc,ref SetX!Id defined,ref SetX!Id forgotten){ // (adds the variables that a statement which is not analyzed defines and that are available after it, and those that it forgets or moves)
	void define(Id id){ defined.insert(id); forgotten.remove(id); }
	void forget(Expression e){
		foreach(x;e.subexpressions) if(auto id=cast(Identifier)x){ defined.remove(id.id); forgotten.insert(id.id); }
	}
	void moves(Expression e){
		foreach(x;e.subexpressions) if(auto ce=cast(CallExp)x) if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") forget(ce.arg);
	}
	static if(language==silq){
		if(auto we=cast(WithExp)s) return definesAsWritten(we.bdy,sc,defined,forgotten);
		if(auto fe=cast(ForgetExp)s) return forget(fe.var);
	}
	if(auto ce=cast(CompoundExp)s) foreach(x;ce.s) definesAsWritten(x,sc,defined,forgotten);
	else if(auto ite=cast(IteExp)s){
		SetX!Id[2] defs=[defined.dup,defined.dup],forgets=[forgotten.dup,forgotten.dup];
		bool[2] ends;
		foreach(i,b;[ite.then,ite.othw]) if(b){
			ends[i]=endsAsWritten(b,sc);
			definesAsWritten(b,sc,defs[i],forgets[i]);
		}
		if(ends[0]!=ends[1]){ // (only the paths of one branch reach the code after it)
			defined=defs[ends[0]];
			forgotten=forgets[ends[0]];
			return;
		}
		defined=SetX!Id.init;
		foreach(id;defs[0]) if(id in defs[1]) defined.insert(id);
		forgotten=forgets[0];
		foreach(id;forgets[1]) forgotten.insert(id);
	}else if(auto fd=cast(FunctionDef)s){ if(fd.name) define(fd.name.id); }
	else if(auto de=cast(DefineExp)s){
		moves(de.e2);
		foreach(x;de.e1.subexpressions) if(auto id=cast(Identifier)x) define(id.id);
	}else if(auto ce=cast(CallExp)s) moves(ce);
}
private CompoundExp skipNeverTaken(IteExp ite,Scope sc,ref SetX!Id written,ref SetX!Id forgotten){ // (an early iteration of the analysis of a loop knows more about the variables that the loop changes than later ones, so that it can know that a branch does not run, e.g., that of `if y.length=3` while `y` has the type `𝔹^1` from before the loop: the statements of the branch may not type-check with these types, but they do not run with them, so that the iteration skips them; a later iteration analyzes all branches, see `LoopIterations`, but the variables have the types of the other branch after the conditional)
	CompoundExp skipped=null; // (the result, `null` if the branch returns or aborts anyway; `written` and `forgotten`: the variables that this branch defines and forgets, as written)
	auto skips=skipsNeverTaken(sc);
	if(!skips&&!insideLoopBody(sc)) return null;
	import ast.looplowering:erpKey,erpRecording,erpNeverTaken;
	auto key=erpRecording(sc)?erpKey(ite):0;
	auto previous=key?erpNeverTaken.get(key,0):0;
	if(previous) erpNeverTaken.remove(key);
	foreach(i,b;[ite.then,ite.othw]){
		if(previous==i+1&&b&&b.s.length&&isFalseAssert(b.s[0])) erpNeverTaken[key]=previous; // (an analysis of the same copy)
		if(!b||!b.s.length||isFalseAssert(b.s[0])||!conditionFacts(ite.cond,!i).any!isContradiction) continue;
		auto other=i?ite.then:ite.othw;
		if(other&&endsAsWritten(other,sc)) continue; // (otherwise, no path would reach the code after the conditional, which may use variables that this branch defines)
		if(!endsAsWritten(b,sc)){
			skipped=b;
			definesAsWritten(b,sc,written,forgotten);
		}
		if(key) erpNeverTaken[key]=cast(int)i+1;
		auto no=LiteralExp.makeBoolean(false);
		no.loc=b.loc;
		auto abort=mk!AssertExp(b.loc,no);
		if(!skips){
			b.s~=abort;
			for(auto s=sc;s;s=s.parentScope()) if(auto bs=cast(BlockScope)s) if(bs.isLoopBody){ bs.neverTaken=true; break; }
			continue;
		}
		b.s=[cast(Expression)abort];
		for(auto s=sc;s;s=s.parentScope()){
			if(cast(FunctionScope)s) break;
			if(auto bs=cast(BlockScope)s) if(bs.isLoopBody) bs.skippedNeverTaken=true;
		}
	}
	return skipped;
}
static if(language==silq)
private void forgetBranchLocals(CompoundExp branch,SetX!Id outer,SetX!Id written,SetX!Id forgotten,ref StmFlags flags){ // (the classical variables of a branch whose other branch never runs, see `skipNeverTaken`, are not available after the conditional, e.g., `j` for `if n==0 { … } else { j:=5; … }` in a loop where `n` is known to be `1`, as the code after it may define them again; `outer`: the variables from before the conditional; `written`: those that the other branch defines as well; `forgotten`: those that it forgets, e.g., `v` for `if n==0 { forget(v); }`)
	auto bsc=branch.blscope_;
	Declaration[] locals;
	foreach(d;bsc.rnsymtab.liveValues()){
		if(!cast(VarDecl)d&&!cast(FunctionDef)d||cast(Parameter)d||!d.name||d.isSemError()||(d.name.id in outer||d.name.id in written)&&d.name.id !in forgotten) continue;
		auto type=typeForDecl(d);
		if(!type||!type.isClassical()) continue;
		locals~=d;
	}
	bool mentioned(Declaration d){ // (the type of another variable would decay)
		foreach(o;bsc.rnsymtab.liveValues()) if(!locals.canFind!(l=>l is o)) if(auto type=typeForDecl(o)) if(type.freeIdentifiers.any!(id=>id.meaning&&id.meaning.getId==d.getId)) return true;
		return false;
	}
	foreach(d;locals.sort!((a,b)=>a.getId.str<b.getId.str)){
		if(mentioned(d)) continue;
		auto fe=mk!ForgetExp(branch.loc,mk!Identifier(branch.loc,d.name.id),null);
		branch.s~=statementSemantic(fe,bsc,flags);
		propErr(branch.s[$-1],branch);
	}
}
private Fact[] openingFacts(Expression e,Expression type){ // (the length of the variable `e`, which is opened as a value of type `type`, in terms of the witnesses, e.g., `y.length=n₍₁₎%2+1` for `y:⋃[n:!ℕ]. 𝔹^(n%2+1)`)
	while(auto tae=cast(TypeAnnotationExp)e){ // (e.g., `w:!ℕ[]`, see `openedAsArray`)
		if(tae.annotationType!=TypeAnnotationType.annotation) break;
		e=tae.e;
	}
	auto id=cast(Identifier)e;
	auto vt=id&&id.meaning&&type?cast(VectorTy)type:null;
	auto len=vt?lengthOfVariable(id):null;
	auto a=len?factAtom(len):null,b=len?factAtom(vt.num):null;
	return a&&b?[Fact([a,b],true)]:[];
}
static if(language==silq)
private Fact[] openingFacts(Expression e){ // (of the variables that `e` opens, which relate the facts of a condition to the other uses of the variables, which open them separately, see `coerceArguments`)
	Fact[] r;
	foreach(x;e.subexpressions) if(auto oe=cast(OpenExp)x) r~=openingFacts(oe.e,oe.type);
	return r;
}
Fact[] conditionFacts(Expression cond,bool polarity,bool raw=false){ // (the facts that hold where the classical condition `cond` has the value `polarity`, e.g., `n=m` in the `then` branch of `if n=m`: of the operands of a conjunction where it holds, of those of a disjunction where it does not; `raw`: see `factAtom`)
	cond=unwrap(cond);
	if(!cond.type||!cond.type.isClassical()||cond.isSemError()) return null;
	if((cast(CallExp)cond||cast(LetExp)cond)&&cond.isSemCompleted()&&cond.isDeterministic()){ // (a call of a simple value alias, e.g., `n=0` for `isZero(n)` after `def isZero(n:!ℕ)⇒n=0;`, see `ast.expression.valueAliasBody`; or a `let` expression, see `withoutLets`)
		auto v=unwrap(cond.eval());
		if(!cast(CallExp)v&&!cast(LetExp)v) return conditionFacts(v,polarity,raw);
	}
	if(auto ne=cast(UNotExp)cond) return conditionFacts(ne.e,!polarity,raw);
	if(polarity){
		if(auto ae=cast(AndExp)cond) return conditionFacts(ae.e1,true,raw)~conditionFacts(ae.e2,true,raw);
		if(auto ae=cast(AndThenExp)cond) return conditionFacts(ae.e1,true,raw)~conditionFacts(ae.e2,true,raw);
	}else{
		if(auto oe=cast(OrExp)cond) return conditionFacts(oe.e1,false,raw)~conditionFacts(oe.e2,false,raw);
		if(auto oe=cast(OrElseExp)cond) return conditionFacts(oe.e1,false,raw)~conditionFacts(oe.e2,false,raw);
	}
	Expression[2] sides;
	bool equal=false;
	auto order=Fact.Order.none; // (for the alias analysis, see `FactClasses.distinct`)
	if(auto ee=cast(EqExp)cond){ sides=[ee.e1,ee.e2]; equal=polarity; }
	else if(auto ne=cast(NeqExp)cond){ sides=[ne.e1,ne.e2]; equal=!polarity; }
	else if(auto le=cast(LtExp)cond){ sides=polarity?[le.e1,le.e2]:[le.e2,le.e1]; order=polarity?Fact.Order.less:Fact.Order.lessEqual; }
	else if(auto ge=cast(GtExp)cond){ sides=polarity?[ge.e2,ge.e1]:[ge.e1,ge.e2]; order=polarity?Fact.Order.less:Fact.Order.lessEqual; }
	else if(auto le=cast(LeExp)cond){ sides=polarity?[le.e1,le.e2]:[le.e2,le.e1]; order=polarity?Fact.Order.lessEqual:Fact.Order.less; }
	else if(auto ge=cast(GeExp)cond){ sides=polarity?[ge.e2,ge.e1]:[ge.e1,ge.e2]; order=polarity?Fact.Order.lessEqual:Fact.Order.less; }
	else{ // (a boolean, e.g., `x=1` in the `then` branch of `if x`)
		if(auto id=cast(Identifier)cond) if(!raw){ // (also those of the comparison whose result it is, e.g., `n=3` for `if b` after `b:=n=3;`)
			auto k=unwrap(knownForm(id,null));
			if(k !is cond&&!cast(Identifier)k&&!k.asIntegerConstant()&&k.isSemCompleted()) if(auto fs=conditionFacts(k,polarity)) return fs~conditionFacts(cond,polarity,true);
		}
		auto a=factAtom(cond,raw);
		return a&&!a.asIntegerConstant()&&isSubtype(factAtomType(a),Bool(true))?[Fact([a,makeIntConstant(ℤ(polarity?1:0),Bool(true))],true)]:null;
	}
	Fact[] openings;
	static if(language==silq) foreach(s;sides) openings~=openingFacts(s);
	foreach(ref s;sides){
		s=factAtom(s,raw);
		if(!s) return null;
	}
	auto c0=sides[0].asIntegerConstant(),c1=sides[1].asIntegerConstant();
	if(c0&&c1){ // (no variable)
		auto a=c0.get(),b=c1.get();
		bool holds=equal?a==b:order==Fact.Order.less?a<b:order==Fact.Order.lessEqual?a<=b:a!=b;
		if(holds) return null;
		auto r=[contradiction()];
		if(!raw) r~=conditionFacts(cond,polarity,true).filter!(f=>!isContradiction(f)).array; // (as the types in the branch may need the condition, e.g., for `if n=2 { y:=swap(y); }` with `def swap(x:𝔹^2):𝔹^2` and `y:𝔹^n` after `n:=1`)
		return r;
	}
	auto r=[Fact(sides,equal,order)]; // (also of values of different types, e.g., `i:!𝔹` and `n:!ℕ` in the first iteration of the analysis of the body of `while i<n` after `i:=0`: comparisons substitute the variables of a class only by representatives of their own types, see `FactClasses.representative`)
	if(!equal&&!order) foreach(k;0..2) if(auto c=k?c1:c0) if(c.get()==0&&isSubtype(factAtomType(sides[1-k]),ℕt(true))) r~=Fact([sides[k],sides[1-k]],false,Fact.Order.less); // (a natural number other than `0` is positive, e.g., `0<n` for `n≠0` in the `else` branch of `if n=0`, which orders `1` and `n`, see `naturalDifference`)
	if(order&&!c0&&c1&&isSubtype(factAtomType(sides[0]),ℕt(true))) if(c1.get()==(order==Fact.Order.less?1:0)) r~=Fact([sides[0],makeIntConstant(ℤ(0),sides[1].type)],true); // (a natural number that is not positive is `0`, e.g., `n=0` for `n<1` or in the `else` branch of `if n>0`, which makes `𝔹^n` a unit type, see `classicalUnderFacts`)
	return r~openings;
}
bool hasIntegerBounds(ForRange range){ return only(range.left,range.right).all!(e=>!e.type||isSubtype(e.type,ℤt(true))); }
bool alignsFirstValue(ForRange range){ // (the step aligns the first value to the closed end or to the middle: it is not simply the left bound or the next value)
	if(!range.leftExclusive&&range.rightExclusive) return false;
	if(!range.step) return !range.hasIntegerBounds;
	if(range.leftExclusive==range.rightExclusive) return true;
	auto v=range.step.eval().asIntegerConstant();
	return !range.hasIntegerBounds||!v||!util.among(v.get(),-1,1);
}
LoweredForRange forRangeShape(ForRange range){ // (how the function of a `for` loop over `range` of `--remove-loops` bounds its parameter for the loop variable, see `makeForCond` and `modMatchName` in `ast.looplowering`, without the names of its bounds)
	LoweredForRange r;
	if(!range.step||isSubtype(range.step.type,ℕt(true))){
		r.sign=1;
		r.staticCondition=true;
	}else if(auto v=range.step.eval().asIntegerConstant()){ // (also a constant of type `!ℤ` that is not negative, e.g., `-(-1)` for the reversal of `(n..-1..0]`, see `ForRange.copyReversed`)
		r.sign=v.get()<0?-1:1;
		r.staticCondition=true;
	}
	r.leftStrict=range.leftExclusive&&alignsFirstValue(range); // (otherwise, the left variable is updated to the next value)
	return r;
}
Fact[] forRangeFacts(ForRange range,Expression var){ // (the facts that hold for the value `var` of the variable of a `for` loop over `range` in its body, as an assertion at its start that it is within the values of the bounds before the loop would establish, e.g., `l≤i` and `i<r` for `i` in `[l..r)`, or `r<i` and `i≤l` for a negative step: those that the function of the loop of `--remove-loops` has as well, see `forRangeShape` and `loopFunctionFacts`)
	auto shape=forRangeShape(range);
	if(!shape.sign) return null;
	Fact[] r;
	void order(Expression a,Expression b,bool strict){
		if(!a||!b||a.asIntegerConstant()&&b.asIntegerConstant()) return;
		r~=Fact([a,b],false,strict?Fact.Order.less:Fact.Order.lessEqual);
	}
	auto l=factAtom(range.left);
	if(shape.sign>0) order(l,var,range.leftExclusive);
	else order(var,l,range.leftExclusive);
	if(shape.staticCondition){
		auto b=factAtom(range.right);
		if(shape.sign>0) order(var,b,range.rightExclusive);
		else order(b,var,range.rightExclusive);
	}
	return r;
}
package final class FactClasses{ // (the classes of the variables, constants and other expressions that facts equate, see `Scope.visibleFacts`)
	Expression[] atoms;
	size_t[] parent;
	Expression[] normalized; // (the atoms with the representatives of the variables that they mention, see `normalize`)
	Fact[] facts;
	private Expression[] factAtoms; // (`atoms` and `parent` after the facts, before `normalize`, for `extend`)
	private size_t[] factParent;
	private static struct Pair{ void* a,b; }
	private static final class SameMemo{ MapSX!(Pair,bool) table; } // (of `sameByArithmetic`, which only depends on the expressions that it compares, the same ones for the atoms whose normalized forms do not change, see `normalize`: shared with the extensions)
	private SameMemo sameMemo;
	this(Fact[] facts){
		this.facts=facts;
		sameMemo=new SameMemo;
		add(facts);
	}
	private this(FactClasses prefix,Fact[] facts){ // (as `this(facts)`, where `prefix` has the classes of the first facts)
		this.facts=facts;
		atoms=prefix.factAtoms.dup;
		parent=prefix.factParent.dup;
		sameMemo=prefix.sameMemo;
		add(facts[prefix.facts.length..$]);
	}
	private void add(Fact[] facts){
		foreach(f;facts){
			auto i=index(f.sides[0]),j=index(f.sides[1]);
			if(f.equal) unite(i,j);
		}
		factAtoms=atoms.dup;
		factParent=parent.dup;
		normalize();
	}
	FactClasses extend(Fact[] facts){ // (the classes of `facts`, whose first ones are the facts of `this`: the same as `new FactClasses(facts)`, as it compares the atoms of the other facts with the same ones in the same order, e.g., after each statement `if x[i]≠y[i] { return false; }` of the lowering of a comparison of tuples, where building them anew from all facts made the analysis cubic in their number)
		return new FactClasses(this,facts);
	}
	private static bool syntacticallyEqual(Expression a,Expression b){
		EqualityContext ctx;
		ctx.syntactic=true;
		return isEqual(a,b,&ctx);
	}
	static bool same(Expression a,Expression b){
		auto ca=a.asIntegerConstant(),cb=b.asIntegerConstant();
		if(ca||cb) return ca&&cb&&ca.get()==cb.get();
		auto ia=cast(Identifier)a,ib=cast(Identifier)b;
		if(ia||ib) return ia&&ib&&ia.meaning&&ib.meaning&&ia.meaning.canonicalSource is ib.meaning.canonicalSource;
		return syntacticallyEqual(a,b); // (the known forms of the sides, see `factAtom`)
	}
	private static bool isExpression(Expression a){ return !cast(Identifier)a&&!a.asIntegerConstant(); }
	private void normalize(){ // (also puts expressions that are the same with the representatives of the variables that they mention into the same class, e.g., `m+1` and `k+1` where `m=k`, and those that are then constants into the class of the constant, e.g., `m+1` and `3` where `m=2`)
		for(bool changed=true;changed;){
			changed=false;
			normalized=atoms.map!(a=>isExpression(a)?knownForm(a,null,(Identifier id)=>id.meaning?representative(id.meaning,null,id.loc):null):a).array;
			foreach(i;0..normalized.length) if(isExpression(atoms[i])){
				if(auto v=normalized[i].asIntegerConstant(true)){
					auto j=index(makeIntConstant(v.get(),atoms[i].type));
					if(find(i)!=find(j)){
						unite(i,j);
						changed=true;
					}
					continue;
				}
				if(auto id=cast(Identifier)normalized[i]) if(id.meaning&&(cast(ALogicExp)atoms[i]||cast(AndExp)atoms[i]||cast(OrExp)atoms[i])){ // (e.g., `y` for `x&&y` where `x` holds)
					auto j=index(id);
					if(find(i)!=find(j)){
						unite(i,j);
						changed=true;
					}
					continue;
				}
				foreach(j;0..i) if(isExpression(atoms[j])&&find(i)!=find(j)&&sameNormalized(normalized[i],normalized[j])){
					unite(i,j);
					changed=true;
				}
			}
		}
	}
	private bool sameNormalized(Expression a,Expression b){
		auto key=Pair(cast(void*)a,cast(void*)b);
		if(auto r=sameMemo.table.getPtr(key)) return *r;
		return sameMemo.table[key]=sameByArithmetic(a,b);
	}
	private ptrdiff_t nontrivial(size_t c){ // (`c`, or `-1` if no other atom is in the class)
		foreach(j;0..atoms.length) if(j!=c&&find(j)==c) return c;
		return -1;
	}
	ptrdiff_t classOfNormalized(Expression e){ // (of `e` with the representatives of the variables that it mentions, see `congruent`; `-1` if no fact equates it to another value)
		if(auto v=e.asIntegerConstant()){
			foreach(i,a;atoms) if(auto w=a.asIntegerConstant()) if(v.get()==w.get()) return nontrivial(find(i));
			return -1;
		}
		if(auto id=cast(Identifier)e) return id.meaning?classOfDecl(id.meaning):-1;
		if(!hasKnownValueType(e)) return -1;
		foreach(i,a;atoms) if(isExpression(a)&&syntacticallyEqual(e,normalized[i])) return nontrivial(find(i));
		return -1;
	}
	bool congruent(Expression a,Expression b,ref EqualityContext ctx){ // (the facts equate the values of `a` and `b`, with the representatives of the variables that they mention, e.g., `n` and `m+1` for `n=m+1`, also through the laws of arithmetic, e.g., `n+1` and `m+2`, see `knownValuesEqual`)
		auto ca=classOfNormalized(a);
		if(ca>=0&&ca==classOfNormalized(b)) return true;
		return arithmeticallyEqual(a,b,ctx,equations());
	}
	private Expression[2][] equations_;
	private bool equationsDone=false;
	Expression[2][] equations(){ // (the facts that equate values, with the representatives of the variables that they mention, see `arithmeticallyEqual`)
		if(equationsDone) return equations_;
		equationsDone=true;
		Expression side(Expression s){
			if(isExpression(s)) return normalized[index(s)];
			if(auto id=cast(Identifier)s) if(id.meaning) if(auto r=representative(id.meaning,null,id.loc)) return r;
			return s;
		}
		foreach(f;facts) if(f.equal){
			Expression[2] equation=[side(f.sides[0]),side(f.sides[1])];
			equations_~=equation;
		}
		return equations_;
	}
	private size_t index(Expression a){
		foreach(i,b;atoms) if(same(a,b)) return i;
		atoms~=a;
		parent~=parent.length;
		return atoms.length-1;
	}
	private size_t find(size_t i){
		while(parent[i]!=i) i=parent[i];
		return i;
	}
	private void unite(size_t i,size_t j){
		i=find(i), j=find(j);
		if(i!=j) parent[max(i,j)]=min(i,j);
	}
	ptrdiff_t classOf(Expression a){
		foreach(i,b;atoms) if(same(a,b)) return find(i);
		return -1;
	}
	bool mentionedInClass(Declaration d){ // (by an expression that the facts equate with another value, e.g., `m` for `n=m+1`, see `rescope`)
		foreach(i,a;atoms){
			if(cast(Identifier)a||a.asIntegerConstant()) continue;
			auto c=find(i);
			if(!iota(atoms.length).any!(j=>j!=i&&find(j)==c)) continue;
			if(a.freeIdentifiers.any!(x=>x.meaning&&x.meaning.canonicalSource is d.canonicalSource)) return true;
		}
		return false;
	}
	ptrdiff_t classOfDecl(Declaration d){ // (that equates `d` with another variable or with a constant)
		foreach(i,b;atoms) if(auto id=cast(Identifier)b) if(id.meaning.canonicalSource is d.canonicalSource){
			auto c=find(i);
			foreach(j;0..atoms.length) if(j!=i&&find(j)==c) return c;
			return -1;
		}
		return -1;
	}
	Expression representative(Declaration d,Scope sc,Location loc){ // (the same for all variables of the class of `d`, with the scope `sc`: its constant, or else the variable declared first; the other expressions of the class are not substituted, but compared through `congruent`)
		auto c=classOfDecl(d);
		if(c<0) return null;
		auto type=typeForDecl(d);
		if(!type) return null;
		foreach(i,a;atoms) if(find(i)==c) if(auto v=a.asIntegerConstant()){
			auto w=fitToType(v.get(),type);
			if(!w) return null; // (the code is not reachable)
			auto r=makeIntConstant(w.get(),type);
			r.loc=loc;
			return r;
		}
		Declaration best=null;
		foreach(i,a;atoms) if(find(i)==c) if(auto id=cast(Identifier)a){
			auto src=id.meaning.canonicalSource;
			if(typeForDecl(src)!=type) continue;
			if(!best||declaredBefore(src,best)) best=src;
		}
		if(!best) return null;
		auto r=new Identifier(best.getId);
		r.meaning=best;
		r.type=type;
		r.scope_=sc;
		r.loc=loc;
		r.constLookup=true;
		r.setSemEvaluated();
		return r;
	}
	private static bool declaredBefore(Declaration a,Declaration b){
		auto pa=a.loc.rep.ptr,pb=b.loc.rep.ptr;
		if(pa!=pb) return pa<pb;
		return a.getId.str<b.getId.str;
	}
	bool distinct(Expression a,Expression b){ // (a fact `≠` relates their classes, or they are different constants)
		auto ca=classOf(a),cb=classOf(b);
		bool constant(Expression e,ptrdiff_t c,out ℤ v){
			if(auto x=e.asIntegerConstant()){ v=x.get(); return true; }
			if(c>=0) foreach(i,x;atoms) if(find(i)==c) if(auto y=x.asIntegerConstant()){ v=y.get(); return true; }
			return false;
		}
		ℤ va,vb;
		if(constant(a,ca,va)&&constant(b,cb,vb)) return va!=vb;
		if(ca>=0&&cb>=0&&ca!=cb) foreach(f;facts) if(!f.equal&&f.order!=Fact.Order.lessEqual){
			auto c0=classOf(f.sides[0]),c1=classOf(f.sides[1]);
			if(c0==ca&&c1==cb||c0==cb&&c1==ca) return true;
		}
		// (the facts that equate values imply a difference that is a constant other than zero, e.g., for `i` and `j` where `i=j+1`, see `arithmeticDifference`)
		EqualityContext ctx;
		ctx.syntactic=true;
		ctx.congruent=&congruent;
		Arithmetic.Polynomial d;
		auto na=normalizedForm(a),nb=normalizedForm(b);
		if(arithmeticDifference(na,nb,ctx,equations(),d)&&d.length==1&&Arithmetic.Monomial.init in d) return true;
		return orderedApart(na,nb,ctx,equations(),orderFacts(false))||arithmeticallyDistinct(na,nb,ctx,equations(),orderFacts(true));
	}
	bool ordered(Expression a,Expression b,bool strict){ // (the facts imply `a<b`, or `a≤b` if not `strict`, see `factsOrdered`)
		EqualityContext ctx;
		ctx.syntactic=true;
		ctx.congruent=&congruent;
		return arithmeticallyOrdered(normalizedForm(a),normalizedForm(b),strict,ctx,equations(),orderFacts(true));
	}
	bool contradictory(){ // (no values satisfy the facts that equate and order integers, e.g., `4≤i` and `i<3`)
		EqualityContext ctx;
		ctx.syntactic=true;
		ctx.congruent=&congruent;
		return arithmeticallyOrdered(makeIntConstant(ℤ(1),ℕt(true)),makeIntConstant(ℤ(0),ℕt(true)),false,ctx,equations(),orderFacts(true),true);
	}
	private Expression normalizedForm(Expression e){ // (with the representatives of the variables that it mentions, see `normalize`)
		if(auto id=cast(Identifier)e) if(id.meaning) if(auto r=representative(id.meaning,null,id.loc)) return r;
		if(!isExpression(e)) return e;
		return knownForm(e,null,(Identifier id)=>id.meaning?representative(id.meaning,null,id.loc):null);
	}
	private Fact[] orderFacts(bool onlyOrders){ // (the facts that order values or set them apart, e.g., `1<ℓ` for `n-1` and `n-ℓ-1`, or `j≠k` for `j+1` and `k+1`, see `orderedApart`, with normalized sides)
		Fact[] orders;
		foreach(f;facts) if(!f.equal&&(!onlyOrders||f.order)){
			Expression[2] sides=[normalizedForm(f.sides[0]),normalizedForm(f.sides[1])];
			orders~=Fact(sides,f.equal,f.order);
		}
		return orders;
	}
}
package struct Arithmetic{ // (classical integers as polynomials with rational coefficients in their other subexpressions, the atoms, for comparisons that apply the laws of the arithmetic of integers, e.g., to `n+m` and `m+n`, also with the facts that equate values, e.g., to `n+1` and `m+2` where `n=m+1`, see `arithmeticDifference`)
	enum maxTerms=64,maxExponent=8;
	alias Monomial=immutable(size_t)[]; // (the indices of the atoms of a product, in ascending order, with repetitions; the constant has none)
	alias Polynomial=MapX!(Monomial,ℚ);
	static Polynomial term(Monomial m,ℚ c){
		Polynomial p;
		p[m]=c;
		return p;
	}
	EqualityContext* ctx;
	Expression[] atoms;
	int[] sides; // (of the atoms: `0` and `1` for the two sides of the comparison, `2` for the facts)
	bool failed=false; // (a polynomial has too many terms, or an atom is not deterministic, e.g., a call of a function that measures)
	bool booleans=false; // (also represents `a⊕b` and `¬a` for values of `!𝔹`, whose squares are the values themselves, for comparisons of indices)
	private static bool isBoolean(Expression e){ return e.type&&e.type.isClassical()&&isNumericTy(e.type)==NumericType.Bool; }
	private bool same(Expression a,int sa,Expression b,int sb){ // (in the orientation of the comparison, which binds the variables of its left side to those of its right side, see `EqualityContext.lookup`; an atom of the facts only by the laws of arithmetic, as a comparison of the arguments with the facts would compare the atoms of the facts again, e.g., `n` and `inc(n)` for `twice(n)=twice(inc(n))`: the other comparisons only compare smaller expressions)
		if(sa==2||sb==2){
			auto laws=*ctx;
			laws.congruent=(Expression x,Expression y,ref EqualityContext c)=>arithmeticallyEqual(x,y,c,null);
			return a.isEqualImpl(b,laws);
		}
		if(sa==1&&sb==0) return b.isEqualImpl(a,*ctx);
		return a.isEqualImpl(b,*ctx);
	}
	private size_t atom(Expression e,int side){
		if(!e.isDeterministic()) failed=true; // (e.g., `f()-f()` is not `0`)
		if(e.type&&isEmpty(e.type)) failed=true; // (no value, e.g., `m` after `m:=u coerce ⊥`)
		foreach(i,a;atoms) if(same(a,sides[i],e,side)) return i;
		atoms~=e;
		sides~=side;
		return atoms.length-1;
	}
	static bool integral(Expression e,bool bools=true){ // (a value of `!𝔹`, `!ℕ` or `!ℤ`, whose operations compute exactly, unlike, e.g., those of `!uint[8]`; `!𝔹` for the results of `·`, `sub` and `^` on values `0` and `1`, e.g., `0 sub k`)
		if(!e||!e.isSemCompleted()||!e.type||!e.type.isClassical()) return false;
		auto nt=isNumericTy(e.type);
		return nt==NumericType.ℕt||nt==NumericType.ℤt||bools&&nt==NumericType.Bool;
	}
	static bool compound(Expression e){ // (an operation that the polynomials represent, see `polynomial`)
		if(!integral(e)) return false;
		if(cast(AddExp)e||cast(SubExp)e||cast(NSubExp)e||cast(MulExp)e||cast(UMinusExp)e||cast(UPlusExp)e) return true; // (`sub` subtracts, where the result is not negative, otherwise it fails)
		if(auto pe=cast(PowExp)e){
			if(auto k=pe.e2.asIntegerConstant()) return 0<=k.get()&&k.get()<=maxExponent;
			auto c=pe.e1.asIntegerConstant();
			ℤ degree;
			return c&&c.get()>1&&integral(pe.e2)&&nonNegative(pe.e2)&&(compound(pe.e2)||primitiveRoot(c.get(),degree)!=c.get()); // (see `power`)
		}
		if(auto tae=cast(TypeAnnotationExp)e) return integral(tae,false)&&integral(tae.e); // (not a conversion to `!𝔹`, e.g., `2 coerce !𝔹` is `1`)
		return false;
	}
	static void add(ref Polynomial p,Polynomial q,ℚ factor){
		foreach(m,c;q){
			auto s=p.get(m,ℚ(0))+c*factor;
			if(s==0) p.remove(m);
			else p[m]=s;
		}
	}
	Polynomial product(Polynomial p,Polynomial q){
		Polynomial r;
		if(p.length*q.length>4*maxTerms){ failed=true; return r; }
		foreach(m1,c1;p) foreach(m2,c2;q){
			auto m=(m1~m2).dup;
			sort(m);
			if(booleans){
				size_t n=0;
				foreach(i,x;m) if(!i||x!=m[i-1]||!isBoolean(atoms[x])) m[n++]=x;
				m=m[0..n];
			}
			auto key=m.idup;
			auto s=r.get(key,ℚ(0))+c1*c2;
			if(s==0) r.remove(key);
			else r[key]=s;
		}
		return r;
	}
	static ℤ primitiveRoot(ℤ c,out ℤ degree){ // (the smallest number of which `c` is a power, with the exponent `degree`, e.g., `2` for `8`)
		import ast.expression:integerRoot;
		degree=1;
		if(c<4||c>=ℤ(1)<<64) return c;
		for(int k=2;ℤ(1)<<k<=c;){
			auto r=integerRoot(c,ℤ(k));
			if(r<0){ k++; continue; }
			c=r;
			degree*=k;
		}
		return c;
	}
	private struct Power{ // (an atom that is a power of a constant)
		ℤ base;
		Monomial exponent;
		size_t atom; // (its index)
	}
	Power[] powers;
	private bool power(PowExp e,int side,out Polynomial r){ // (a power of a constant whose exponent is not constant: the product of the powers of the root of the constant for the terms of the exponent, which are atoms, e.g., `2·x` with `x=2^k` for `2^(k+1)`, or `x·x` for `4^k`; false if it is an atom itself, e.g., `2^(n sub k)`)
		enum maxConstant=1024;
		auto c=e.e1.asIntegerConstant();
		if(!c||c.get()<2||!integral(e.e2)||!nonNegative(e.e2)) return false;
		ℤ degree;
		auto base=primitiveRoot(c.get(),degree);
		auto exponent=polynomial(e.e2,side);
		if(failed){ // (`atom` decides whether `e` is one)
			failed=false;
			return false;
		}
		auto constant=exponent.get(Monomial.init,ℚ(0))*ℚ(degree);
		if(constant.den!=1||abs(constant.num)>maxConstant) return false;
		ℤ length=0;
		foreach(m,k;exponent) if(m.length){
			if(k.den!=1||k.num<0||m.any!(i=>sides[i]!=sides[m[0]])) return false;
			length+=k.num*degree;
			if(length>maxExponent) return false;
		}
		r[Monomial.init]=pow(ℚ(base),constant.num);
		foreach(m,k;exponent) if(m.length){
			auto i=powers.countUntil!(x=>x.base==base&&x.exponent==m);
			if(i<0){
				auto a=atom(analyzedOperation!PowExp(makeIntConstant(base,ℕt(true)),expression(term(m,ℚ(1)),e.loc),ℕt(true)),sides[m[0]]);
				i=powers.length;
				powers~=Power(base,m,a);
			}
			foreach(_;0..cast(size_t)(k.num*degree).toLong()) r=product(r,term([powers[i].atom].idup,ℚ(1)));
		}
		return true;
	}
	Polynomial polynomial(Expression e,int side){
		Polynomial r;
		if(failed) return r;
		if(auto c=e.asIntegerConstant()){
			if(c.get()!=0) r[Monomial.init]=ℚ(c.get());
			return r;
		}
		if(auto pe=cast(PowExp)e) if(integral(pe)&&!pe.e2.asIntegerConstant()){
			if(!power(pe,side,r)) r=term([atom(e,side)].idup,ℚ(1));
			return r;
		}
		if(compound(e)){
			if(auto ae=cast(AddExp)e){
				r=polynomial(ae.e1,side);
				add(r,polynomial(ae.e2,side),ℚ(1));
			}else if(auto se=cast(SubExp)e){
				r=polynomial(se.e1,side);
				add(r,polynomial(se.e2,side),ℚ(-1));
			}else if(auto nse=cast(NSubExp)e){
				r=polynomial(nse.e1,side);
				add(r,polynomial(nse.e2,side),ℚ(-1));
			}else if(auto me=cast(MulExp)e) r=product(polynomial(me.e1,side),polynomial(me.e2,side));
			else if(auto ne=cast(UMinusExp)e) add(r,polynomial(ne.e,side),ℚ(-1));
			else if(auto ue=cast(UPlusExp)e) r=polynomial(ue.e,side);
			else if(auto we=cast(PowExp)e){
				auto b=polynomial(we.e1,side);
				r[Monomial.init]=ℚ(1);
				foreach(_;0..cast(size_t)we.e2.asIntegerConstant().get().toLong()) r=product(r,b);
			}else if(auto tae=cast(TypeAnnotationExp)e) r=polynomial(tae.e,side); // (the value, where the conversion succeeds)
			else assert(0);
			if(r.length>maxTerms) failed=true;
			return r;
		}
		if(booleans&&isBoolean(e)){
			if(auto xe=cast(BitXorExp)e) if(isBoolean(xe.e1)&&isBoolean(xe.e2)){ // (`a+b-2·a·b`)
				auto p=polynomial(xe.e1,side),q=polynomial(xe.e2,side);
				add(r,p,ℚ(1));
				add(r,q,ℚ(1));
				add(r,product(p,q),ℚ(-2));
				return r;
			}
			if(auto ne=cast(UNotExp)e) if(isBoolean(ne.e)){
				r[Monomial.init]=ℚ(1);
				add(r,polynomial(ne.e,side),ℚ(-1));
				return r;
			}
		}
		r[[atom(e,side)].idup]=ℚ(1);
		return r;
	}
	static T analyzedOperation(T)(Expression a,Expression b,Expression type){
		auto r=mk!T(a.loc,a,b);
		r.type=type;
		r.setSemCompleted();
		return r;
	}
	Polynomial[] atomBounds(){ // (`x≥1` for the powers `x` of constants, see `power`, (`q≥0` for the atoms `x div n` and `x%n` with `n:!ℕ`, for which `x=n·(x div n)+x%n` and `0≤x%n<n`, also for the atoms of `x` and `n`, e.g., `n-2·q≥0` for `q=n div 2`, and for those of type `!𝔹`)
		enum maxDivisions=8;
		Polynomial[] r;
		foreach(x;powers){
			auto q=term([x.atom].idup,ℚ(1));
			q[Monomial.init]=ℚ(-1);
			r~=q;
		}
		Expression[2][] done;
		for(size_t i=0;i<atoms.length&&done.length<maxDivisions;i++){
			if(isBoolean(atoms[i])){
				Polynomial q;
				q[Monomial.init]=ℚ(1);
				q[[i].idup]=ℚ(-1);
				r~=q;
			}
			static if(language==silq) if(isEndOfRange(atoms[i])){ // (at least the start and the end)
				auto ite=cast(IteExp)atoms[i];
				foreach(e;only(ite.then.s[0],ite.othw.s[0])){
					auto q=term([i].idup,ℚ(1));
					add(q,polynomial(e,sides[i]),ℚ(-1));
					r~=q;
				}
				if(failed) return [];
			}
			auto me=cast(ModExp)atoms[i],de=cast(IDivExp)atoms[i];
			if(!me&&!de) continue;
			auto x=me?me.e1:de.e1,n=me?me.e2:de.e2;
			if(!integral(x)||!integral(n)||!nonNegative(n)) continue;
			if(done.any!(p=>p[0]==x&&p[1]==n)) continue;
			Expression[2] pair=[x,n];
			done~=pair;
			auto side=sides[i];
			auto pn=polynomial(n,side),rest=polynomial(me?atoms[i]:analyzedOperation!ModExp(x,n,ℕt(true)),side);
			auto difference=polynomial(x,side); // (`x-n·(x div n)-x%n=0`)
			add(difference,product(pn,polynomial(de?atoms[i]:analyzedOperation!IDivExp(x,n,nonNegative(x)?ℕt(true):ℤt(true)),side)),ℚ(-1));
			add(difference,rest,ℚ(-1));
			Polynomial negated,last; // (`n-1-x%n≥0`)
			add(negated,difference,ℚ(-1));
			add(last,pn,ℚ(1));
			add(last,term(Monomial.init,ℚ(1)),ℚ(-1));
			add(last,rest,ℚ(-1));
			r~=[difference,negated,rest,last];
			if(failed) return [];
		}
		return r;
	}
	static bool indivisible(Polynomial p,ℤ n){ // (no integer values of the monomials make `p` a multiple of `n`, or `0` for `n=0`, e.g., `2·i-7`)
		ℤ l=1,g=0;
		foreach(_,c;p) l=lcm(l,c.den);
		foreach(m,c;p) if(m.length) g=gcd(g,c.num*(l/c.den));
		g=gcd(g,l*n);
		auto c=p.get(Monomial.init,ℚ(0));
		auto k=c.num*(l/c.den);
		return g==0?k!=0:k%g!=0;
	}
	static bool less(Monomial a,Monomial b){ return a.length<b.length||a.length==b.length&&cmp(a,b)<0; } // (also for the products with another monomial)
	static bool quotient(Polynomial p,Polynomial factor,out Polynomial q){ // (`p` is `factor·q`, e.g., `k·l+l` is `(k+1)·l`)
		static Monomial largest(Polynomial p){ return p.byKey.fold!((a,b)=>less(a,b)?b:a); }
		auto divisor=largest(factor);
		auto rest=p.dup;
		foreach(_;0..maxTerms){
			if(!rest.length) return true;
			auto m=largest(rest);
			Monomial part; // (of `m` without `divisor`)
			size_t j=0;
			foreach(i;m) if(j<divisor.length&&divisor[j]==i) j++; else part~=i;
			if(j<divisor.length) return false;
			auto c=rest[m]/factor[divisor];
			q[part]=c;
			foreach(k,d;factor){
				auto n=(k~part).dup;
				sort(n);
				add(rest,term(n.idup,d),-c);
			}
		}
		return false;
	}
	Expression expression(Polynomial p,Location loc){ // (`null` if a coefficient is not an integer)
		Expression operation(O)(Expression a,Expression b,bool natural=true){
			auto r=new O(a,b);
			r.loc=loc;
			r.type=natural&&isSubtype(a.type,ℕt(true))&&isSubtype(b.type,ℕt(true))?ℕt(true):ℤt(true);
			r.setSemCompleted();
			return r.eval();
		}
		Expression literal(ℤ c){
			auto r=LiteralExp.makeInteger(c);
			r.loc=loc;
			return r;
		}
		if(p.byValue.any!(c=>c.den!=1)) return null;
		Expression[2] sums; // (of the terms, and of those that are subtracted)
		auto ms=p.keys.array;
		sort!((a,b)=>!a.length||!b.length?a.length>b.length:cmp(a,b)<0)(ms); // (in the order of the atoms, and the constant last)
		foreach(m;ms){
			auto c=p[m].num,k=c<0?-c:c;
			auto term=k!=1||!m.length?literal(k):null;
			foreach(i;m) term=term?operation!MulExp(term,atoms[i]):atoms[i];
			auto sum=&sums[c<0];
			*sum=*sum?operation!AddExp(*sum,term):term;
		}
		if(!sums[0]) sums[0]=literal(ℤ(0));
		return sums[1]?operation!SubExp(sums[0],sums[1],false):sums[0];
	}
	static bool pivot(Polynomial p,out Monomial m){ // (the largest monomial that is not the constant)
		bool found=false;
		foreach(x,_;p) if(x.length&&(!found||x.length>m.length||x.length==m.length&&cmp(x,m)>0)){ m=x; found=true; }
		return found;
	}
	static void reduce(ref Polynomial p,Polynomial[] rows,Monomial[] pivots){ // (by the rows in their order, each of which has no pivot of the rows before it, see `arithmeticDifference`)
		foreach(i,row;rows) if(pivots[i] in p) add(p,row,-(p[pivots[i]]/row[pivots[i]]));
	}
	bool lowerBound(Polynomial p,out ℚ low){ // (of the values of `p`, if its terms other than the constant are not negative: products with positive coefficients of atoms that are not negative, e.g., of type `!ℕ`, or that are squares, e.g., `i·i`, see `arithmeticallyOrdered`)
		low=ℚ(0);
		foreach(m,c;p){
			if(!m.length){ low=c; continue; }
			if(c<0||!nonNegativeMonomial(m)) return false;
		}
		return true;
	}
	bool nonNegativeMonomial(Monomial m){ // (a product of atoms that are not negative and of squares)
		for(size_t i=0;i<m.length;){
			size_t j=i;
			while(j<m.length&&m[j]==m[i]) j++;
			if((j-i)%2&&!nonNegative(atoms[m[i]])) return false;
			i=j;
		}
		return true;
	}
	bool implied(Polynomial d,ℚ need,Polynomial[] bounds,bool anyBounds=false){ // (the bounds `q≥0` and the monomials that are not negative, see `nonNegativeMonomial`, imply `d≥need`, where `d` has integer values: the Fourier–Motzkin elimination of the monomials, as independent rational variables, derives a contradiction from them and `need-1-d≥0`, e.g., `i<3` from `i<k` and `k≤2`, see `arithmeticallyOrdered`; only with the bounds that share monomials with `d`, also through other bounds; false if there are too many, see `maxBounds`)
		enum maxBounds=64;
		Polynomial goal;
		if(need-ℚ(1)!=0) goal[Monomial.init]=need-ℚ(1);
		add(goal,d,ℚ(-1));
		Polynomial[] cs=[goal];
		SetX!Monomial relevant;
		foreach(m,_;goal) if(m.length) relevant.insert(m);
		if(anyBounds) foreach(q;bounds) foreach(m,_;q) if(m.length) relevant.insert(m);
		auto used=new bool[](bounds.length);
		for(bool changed=true;changed;){
			changed=false;
			foreach(i,q;bounds){
				if(used[i]||!q.byKey.any!(m=>m.length&&!!(m in relevant))) continue;
				foreach(m,_;q) if(m.length) relevant.insert(m);
				cs~=q;
				used[i]=changed=true;
			}
		}
		if(cs.length==1) return false; // (no bound shares a monomial with `d`, see `lowerBound`)
		Monomial[] ms;
		foreach(m;relevant) ms~=m;
		sort!((a,b)=>cmp(a,b)<0)(ms);
		foreach(m;ms) if(nonNegativeMonomial(m)){
			Polynomial q;
			q[m]=ℚ(1);
			cs~=q;
		}
		if(cs.length>maxBounds) return false;
		auto eliminated=new bool[](ms.length);
		for(;;){
			foreach(q;cs) if(q.length==1&&Monomial.init in q&&q[Monomial.init]<0) return true; // (`c≥0` for `c<0`)
			ptrdiff_t best=-1;
			size_t bestCount;
			foreach(k,m;ms){
				if(eliminated[k]) continue;
				size_t np=0,nn=0;
				foreach(q;cs) if(m in q){ if(q[m]>0) np++; else nn++; }
				if(!np&&!nn){ eliminated[k]=true; continue; }
				auto count=cs.length-np-nn+np*nn;
				if(best<0||count<bestCount){ best=k; bestCount=count; }
			}
			if(best<0||bestCount>maxBounds) return false;
			eliminated[best]=true;
			auto m=ms[best];
			Polynomial[] next,pos,neg;
			foreach(q;cs){
				if(m in q){
					if(q[m]>0) pos~=q;
					else neg~=q;
				}else next~=q;
			}
			foreach(p;pos) foreach(n;neg){
				Polynomial r;
				add(r,p,-n[m]);
				add(r,n,p[m]);
				Monomial rm;
				if(!pivot(r,rm)){ // (a constant: `c≥0`)
					if(r.length&&r[Monomial.init]<0) return true;
					continue;
				}
				auto c=r[rm];
				Polynomial t; // (normalized, to find duplicates)
				add(t,r,ℚ(1)/(c<0?-c:c));
				if(!next.any!(q=>q==t)) next~=t;
			}
			cs=next;
		}
	}
	static bool nonNegative(Expression e){
		auto nt=e.type?isNumericTy(e.type):NumericType.none;
		return nt==NumericType.ℕt||nt==NumericType.Bool;
	}
}
private bool arithmeticDifference(Expression a,Expression b,ref EqualityContext ctx,Expression[2][] equations,out Arithmetic.Polynomial d){ // (`a-b` for classical integers, with the multiples of the facts `equations` that remove the largest of their monomials, which shows whether linear combinations of the facts imply that `a` and `b` are equal, see `arithmeticallyEqual`, or that they differ, see `FactClasses.distinct`; false if it is not computed, see `Arithmetic.failed`)
	if(!hasKnownValueType(a)||!hasKnownValueType(b)) return false;
	if(!equations.length&&!Arithmetic.compound(a)&&!Arithmetic.compound(b)) return false; // (atoms, which the comparison compares already)
	enum maxDepth=32;
	if(ctx.arithmeticDepth>=maxDepth) return false; // (a bound for the nesting of the comparisons of arguments of atoms, see `Arithmetic.same`)
	++ctx.arithmeticDepth;
	scope(exit) --ctx.arithmeticDepth;
	Arithmetic ar;
	ar.ctx=&ctx;
	d=ar.polynomial(a,0);
	Arithmetic.add(d,ar.polynomial(b,1),ℚ(-1));
	if(ar.failed) return false;
	if(!d.length||!equations.length) return true;
	Arithmetic.Polynomial[] rows;
	Arithmetic.Monomial[] pivots;
	foreach(eq;equations){
		auto p=ar.polynomial(eq[0],2);
		Arithmetic.add(p,ar.polynomial(eq[1],2),ℚ(-1));
		if(ar.failed) return false;
		Arithmetic.reduce(p,rows,pivots);
		Arithmetic.Monomial m;
		if(!Arithmetic.pivot(p,m)) continue; // (no variable: none, or contradicting facts, e.g., `n=1` and `n=2`, which are not used)
		rows~=p;
		pivots~=m;
	}
	Arithmetic.reduce(d,rows,pivots);
	return true;
}
private bool orderedApart(Expression a,Expression b,ref EqualityContext ctx,Expression[2][] equations,Fact[] orders){ // (facts `orders` that order values or set them apart imply that the classical integers `a` and `b` differ: `a-b` is the difference of the sides of such a fact or its negation, plus a constant that keeps it away from zero, e.g., `ℓ` for `n-1` and `n-ℓ-1`, which is `(ℓ-1)+1`, where `1<ℓ`, or `j-k` for `j+1` and `k+1`, where `j≠k`, also with the multiples of the facts `equations` that equate values, see `arithmeticDifference`)
	if(!orders.length||!hasKnownValueType(a)||!hasKnownValueType(b)) return false;
	enum maxDepth=32;
	if(ctx.arithmeticDepth>=maxDepth) return false;
	++ctx.arithmeticDepth;
	scope(exit) --ctx.arithmeticDepth;
	Arithmetic ar;
	ar.ctx=&ctx;
	auto d=ar.polynomial(a,0);
	Arithmetic.add(d,ar.polynomial(b,1),ℚ(-1));
	if(ar.failed||!d.length) return false;
	Arithmetic.Polynomial[] rows;
	Arithmetic.Monomial[] pivots;
	foreach(eq;equations){
		auto p=ar.polynomial(eq[0],2);
		Arithmetic.add(p,ar.polynomial(eq[1],2),ℚ(-1));
		if(ar.failed) return false;
		Arithmetic.reduce(p,rows,pivots);
		Arithmetic.Monomial m;
		if(!Arithmetic.pivot(p,m)) continue;
		rows~=p;
		pivots~=m;
	}
	Arithmetic.reduce(d,rows,pivots);
	foreach(f;orders){
		auto p=ar.polynomial(f.sides[1],2); // (`p` is at least `low`)
		Arithmetic.add(p,ar.polynomial(f.sides[0],2),ℚ(-1));
		if(ar.failed) return false;
		Arithmetic.reduce(p,rows,pivots);
		auto low=ℚ(f.order==Fact.Order.less?1:0);
		foreach(sign;[ℚ(1),ℚ(-1)]){
			auto r=d.dup;
			Arithmetic.add(r,p,-sign);
			if(r.length>1||r.length==1&&Arithmetic.Monomial.init !in r) continue; // (`a-b` is not `sign·p` plus a constant)
			auto c=r.get(Arithmetic.Monomial.init,ℚ(0));
			if(!f.order){ if(c==0) return true; continue; } // (`a-b=sign·p≠0`)
			if(sign>0?low+c>0:c-low<0) return true; // (`a-b≥low+c>0`, or `a-b≤c-low<0`)
		}
	}
	return false;
}
private void xorOperands(Expression e,ref Expression[] r){ // (of `⊕` on classical integers, also nested ones)
	auto xe=cast(BitXorExp)e;
	if(xe&&Arithmetic.integral(xe)&&Arithmetic.integral(xe.e1)&&Arithmetic.integral(xe.e2)){
		xorOperands(xe.e1,r);
		xorOperands(xe.e2,r);
	}else r~=e;
}
private bool arithmeticallyDistinct(Expression a,Expression b,ref EqualityContext ctx,Expression[2][] equations,Fact[] orders){ // (the classical integers `a` and `b` differ by divisibility, e.g., `7-i` and `i`, as `7-2·i` is odd, or `i` and `(i+1)%n` where `1<n`, as `n` does not divide the difference of `i+1` and `i`, or as `⊕` with the same value keeps values apart, e.g., `i` and `i⊕4`, see `guaranteedDifferentValues`)
	if(!hasKnownValueType(a)||!hasKnownValueType(b)) return false;
	enum maxDepth=32;
	if(ctx.arithmeticDepth>=maxDepth) return false;
	++ctx.arithmeticDepth;
	scope(exit) --ctx.arithmeticDepth;
	static ModExp asModulo(Expression e){ // (also `x&3` as `x%4`)
		if(auto me=cast(ModExp)e) return me;
		auto ae=cast(BitAndExp)e;
		if(!ae||!Arithmetic.integral(ae)||!Arithmetic.integral(ae.e1)||!Arithmetic.nonNegative(ae.e1)) return null;
		auto c=ae.e2.asIntegerConstant();
		if(!c||c.get()<=0||(c.get()&(c.get()+1))!=0) return null;
		return Arithmetic.analyzedOperation!ModExp(ae.e1,makeIntConstant(c.get()+1,ℕt(true)),ℕt(true));
	}
	Expression[2] apart; // (two values whose difference divides the last difference and that differ where it is not `0`, e.g., `j⊕1` and `j` for `i+(j⊕1)` and `i+j`)
	bool difference(Expression x,Expression y,out Arithmetic.Polynomial d){ // (with the multiples of the facts `equations` that remove its largest monomials, see `arithmeticDifference`)
		Arithmetic ar;
		ar.ctx=&ctx;
		ar.booleans=true;
		d=ar.polynomial(x,0);
		Arithmetic.add(d,ar.polynomial(y,1),ℚ(-1));
		if(ar.failed) return false;
		Arithmetic.Polynomial[] rows;
		Arithmetic.Monomial[] pivots;
		foreach(eq;equations){
			auto p=ar.polynomial(eq[0],2);
			Arithmetic.add(p,ar.polynomial(eq[1],2),ℚ(-1));
			if(ar.failed) return false;
			Arithmetic.reduce(p,rows,pivots);
			Arithmetic.Monomial m;
			if(!Arithmetic.pivot(p,m)) continue;
			rows~=p;
			pivots~=m;
		}
		Arithmetic.reduce(d,rows,pivots);
		apart=[null,null];
		if(d.length==2&&d.byKey.all!(m=>m.length==1)&&d.byValue.fold!((c,e)=>c+e)==0) foreach(m,c;d) apart[c<0]=ar.atoms[m[0]];
		return true;
	}
	bool ordered(Expression x,Expression y){ return arithmeticallyOrdered(x,y,true,ctx,equations,orders); }
	Arithmetic.Polynomial d;
	if(difference(a,b,d)){
		if(Arithmetic.indivisible(d,ℤ(0))) return true;
		auto x=apart[0],y=apart[1];
		if(x&&(cast(BitXorExp)x||cast(ModExp)x||cast(BitXorExp)y||cast(ModExp)y)&&(x !is a||y !is b)&&arithmeticallyDistinct(x,y,ctx,equations,orders)) return true;
	}
	foreach(k;0..2){ // (`x%n=y` or `x%n=y%n` only if `n` divides `x-y`)
		auto e=k?b:a,me=asModulo(e);
		if(!me||!Arithmetic.integral(me.e1)||!Arithmetic.integral(me.e2)||!Arithmetic.nonNegative(me.e2)) continue;
		auto y=k?a:b,oe=asModulo(y);
		if(oe&&difference(me.e2,oe.e2,d)&&!d.length) y=oe.e1;
		if(!Arithmetic.integral(y)||!difference(me.e1,y,d)) continue;
		if(auto n=me.e2.asIntegerConstant()) if(Arithmetic.indivisible(d,n.get())) return true;
		foreach(sign;0..2){
			auto distance=Arithmetic.analyzedOperation!SubExp(sign?y:me.e1,sign?me.e1:y,ℤt(true));
			if(ordered(makeIntConstant(ℤ(0),ℤt(true)),distance)&&ordered(distance,me.e2)) return true;
		}
	}
	Expression[] os;
	xorOperands(a,os);
	xorOperands(b,os);
	if(os.length<=2) return false;
	for(size_t i=0;i<os.length;){ // (without the operands of both)
		auto j=i+1;
		while(j<os.length&&!(difference(os[i],os[j],d)&&!d.length)) j++;
		if(j<os.length) os=os[0..i]~os[i+1..j]~os[j+1..$];
		else i++;
	}
	if(os.length==1) os~=makeIntConstant(ℤ(0),ℤt(true));
	return os.length==2&&(ordered(os[0],os[1])||ordered(os[1],os[0])||arithmeticallyDistinct(os[0],os[1],ctx,equations,orders));
}
private string distinctCondition(Expression a,Expression b){ // (under which the values of `a` and `b`, which may be the same, differ, e.g., `n>1` for `i` and `(i+1)%n`, or `k≠0` for `i` and `i+k`, or `null`, see `arithmeticallyDistinct`)
	EqualityContext ctx;
	ctx.syntactic=true;
	bool difference(Expression x,Expression y,out ℤ c,out Expression atom){ // (a constant or a variable)
		Arithmetic ar;
		ar.ctx=&ctx;
		auto d=ar.polynomial(x,0);
		Arithmetic.add(d,ar.polynomial(y,1),ℚ(-1));
		if(ar.failed||d.length!=1) return false;
		foreach(m,k;d){
			if(k.den!=1||m.length>1||m.length&&!cast(Identifier)ar.atoms[m[0]]) return false;
			c=abs(k.num);
			atom=m.length?ar.atoms[m[0]]:null;
		}
		return true;
	}
	ℤ c;
	Expression atom;
	if(difference(a,b,c,atom)) return atom?format("%s≠0",(cast(Identifier)atom).name):null;
	foreach(k;0..2){
		auto e=k?b:a,me=cast(ModExp)e;
		if(!me||!Arithmetic.integral(me.e1)||!Arithmetic.integral(me.e2)||me.e2.asIntegerConstant()) continue;
		auto y=k?a:b;
		if(auto oe=cast(ModExp)y) if(oe.e2==me.e2) y=oe.e1;
		if(Arithmetic.integral(y)&&difference(me.e1,y,c,atom)&&!atom) return format("%s>%s",me.e2,c);
	}
	Expression[] os;
	xorOperands(a,os);
	xorOperands(b,os);
	if(os.length==3) foreach(i;0..3){ // (e.g., `i⊕k` and `i`)
		auto x=os[(i+1)%3],y=os[(i+2)%3];
		if(x==y&&cast(Identifier)os[i]) return format("%s≠0",(cast(Identifier)os[i]).name);
	}
	return null;
}
static if(language==silq)
void explainOverlap(Expression c1,Expression c2,Location loc,Scope sc){ // (two components that may be the same)
	auto e=componentsAtSameDepth(c1,c2);
	auto idx1=cast(IndexExp)e[0],idx2=cast(IndexExp)e[1];
	if(!idx1||!idx2||!guaranteedSameLocations(idx1.e,idx2.e,loc,sc,InType.no)) return;
	auto a=factAtom(idx1.a),b=factAtom(idx2.a);
	if(!a||!b) return;
	if(auto condition=distinctCondition(a,b)) sc.note(format("`%s` and `%s` only differ if `%s`",componentText(e[0]),componentText(e[1]),condition),loc);
}
static if(language==silq)
private string componentText(Expression e){ return e.loc.rep.length?imported!"ast.callfailure".stripParens(e.loc).rep:e.toString(); }
private bool arithmeticallyOrdered(Expression a,Expression b,bool strict,ref EqualityContext ctx,Expression[2][] equations,Fact[] orders,bool anyFacts=false){ // (`anyFacts`: also by facts that do not mention the variables of `a` and `b`, which contradict each other) // (`a<b`, or `a≤b` if not `strict`, for classical integers: `b-a` is a constant, plus terms that are not negative, e.g., `i≤2·i+1` for `i:!ℕ`, see `Arithmetic.lowerBound`, plus the difference of the sides of a fact `orders` that orders values, e.g., `i<j+1` where `i≤j`, also with the multiples of the facts `equations` that equate values, see `arithmeticDifference`; e.g., for the bounds of slices, see `guaranteedOrderedValues`)
	if(!hasKnownValueType(a)||!hasKnownValueType(b)) return false;
	enum maxDepth=32;
	if(ctx.arithmeticDepth>=maxDepth) return false;
	++ctx.arithmeticDepth;
	scope(exit) --ctx.arithmeticDepth;
	Arithmetic ar;
	ar.ctx=&ctx;
	auto d=ar.polynomial(b,1);
	Arithmetic.add(d,ar.polynomial(a,0),ℚ(-1));
	if(ar.failed) return false;
	Arithmetic.Polynomial[] rows;
	Arithmetic.Monomial[] pivots;
	foreach(eq;equations){
		auto p=ar.polynomial(eq[0],2);
		Arithmetic.add(p,ar.polynomial(eq[1],2),ℚ(-1));
		if(ar.failed) return false;
		Arithmetic.reduce(p,rows,pivots);
		Arithmetic.Monomial m;
		if(!Arithmetic.pivot(p,m)){
			if(anyFacts&&p.length) return true; // (e.g., for `n=n+2`)
			continue;
		}
		rows~=p;
		pivots~=m;
	}
	Arithmetic.reduce(d,rows,pivots);
	auto need=ℚ(strict?1:0);
	ℚ low;
	if(ar.lowerBound(d,low)&&low>=need) return true;
	Arithmetic.Polynomial[] bounds; // (`p-1≥0` for `less`, `p≥0` for `lessEqual`)
	foreach(f;orders){
		if(!f.order) continue;
		auto p=ar.polynomial(f.sides[1],2); // (`p` is at least `0`, or `1` for `less`)
		Arithmetic.add(p,ar.polynomial(f.sides[0],2),ℚ(-1));
		if(ar.failed) return false;
		Arithmetic.reduce(p,rows,pivots);
		Arithmetic.Polynomial opposite;
		Arithmetic.add(opposite,p,ℚ(-1));
		if(ar.lowerBound(opposite,low)&&-low<ℚ(f.order==Fact.Order.less?1:0)) return true; // (a fact that cannot hold, e.g., `4≤i` for `i=0`, or `j<0` for a natural number: the code does not run)
		auto r=d.dup;
		Arithmetic.add(r,p,ℚ(-1));
		if(ar.lowerBound(r,low)&&low+ℚ(f.order==Fact.Order.less?1:0)>=need) return true; // (`b-a=p+r≥low(p)+low(r)`)
		if(f.order==Fact.Order.less) Arithmetic.add(p,Arithmetic.term(Arithmetic.Monomial.init,ℚ(1)),ℚ(-1));
		bounds~=p;
	}
	foreach(p;ar.atomBounds()){
		Arithmetic.reduce(p,rows,pivots);
		bounds~=p;
	}
	return !ar.failed&&ar.implied(d,need,bounds,anyFacts); // (several facts, e.g., `i<3` from `i<k` and `k≤2`)
}
Expression linearSolution(Expression e,Id variable,Expression rhs){ // (the value of the variable of a type for which the classical integers `e` and `rhs` are the same by the laws of arithmetic, if `e` is linear in it, e.g., `k+1` for `m` in `(m+1)+m` and `2·k+3`, or for `(k+l)·m` and `(k+l)·(k+1)`, or `null`, see `ast.expression.BinaryExp.unifyLinear`)
	if(!Arithmetic.integral(e)||!Arithmetic.integral(rhs)) return null;
	EqualityContext ctx;
	ctx.syntactic=true;
	ctx.congruent=(Expression x,Expression y,ref EqualityContext c)=>arithmeticallyEqual(x,y,c,null);
	Arithmetic ar;
	ar.ctx=&ctx;
	auto rest=ar.polynomial(rhs,1),p=ar.polynomial(e,0);
	if(ar.failed) return null;
	Arithmetic.Polynomial factor,q;
	foreach(m,c;p){
		Arithmetic.Monomial others;
		foreach(i;m) if(!ar.atoms[i].hasFreeVar(variable)) others~=i;
			else if(!cast(Identifier)ar.atoms[i]) return null;
		if(others.length==m.length) Arithmetic.add(rest,Arithmetic.term(m,c),ℚ(-1));
		else if(others.length+1==m.length) Arithmetic.add(factor,Arithmetic.term(others,c),ℚ(1));
		else return null;
	}
	return factor.length&&Arithmetic.quotient(rest,factor,q)?ar.expression(q,rhs.loc):null;
}
Expression exponentByArithmetic(Expression e,ℤ base){ // (`x` where the classical integer `e` is `base^x` by the laws of arithmetic, the known values of variables and the facts, e.g., `n sub 1` for `2^n sub 2^k` after `k:=n sub 1;`, or `null`; only in terms of the variables that `e` mentions)
	if(!Arithmetic.integral(e)) return null;
	ℤ degree;
	auto root=Arithmetic.primitiveRoot(base,degree);
	Expression solution(Expression e){
		EqualityContext ctx;
		ctx.syntactic=true;
		ctx.congruent=(Expression x,Expression y,ref EqualityContext c)=>arithmeticallyEqual(x,y,c,null);
		Arithmetic ar;
		ar.ctx=&ctx;
		auto p=ar.polynomial(e,0);
		if(ar.failed||p.length!=1) return null;
		Arithmetic.Polynomial x;
		foreach(m,c;p){
			ℤ k=0;
			if(c<=0) return null;
			for(;c.num%root==0;c=c/ℚ(root)) k+=1;
			for(;c.den%root==0;c=c*ℚ(root)) k-=1;
			if(c!=ℚ(1)) return null;
			if(k!=0) x[Arithmetic.Monomial.init]=ℚ(k);
			foreach(i;m){
				auto j=ar.powers.countUntil!(y=>y.atom==i);
				if(j<0||ar.powers[j].base!=root) return null;
				Arithmetic.add(x,Arithmetic.term(ar.powers[j].exponent,ℚ(1)),ℚ(1));
			}
		}
		Arithmetic.Polynomial quotient;
		Arithmetic.add(quotient,x,ℚ(1)/ℚ(degree));
		auto r=ar.expression(quotient,e.loc);
		if(auto se=cast(SubExp)r) r=Arithmetic.analyzedOperation!NSubExp(se.e1,se.e2,ℕt(true)); // (a natural number, as the power is one)
		return r&&r.type&&isSubtype(r.type,ℕt(true))?r:null;
	}
	if(auto r=solution(e)) return r;
	auto r=solution(knownForm(e,null,factSubstitution(e,e).representative));
	return r&&r.freeIdentifiers.all!(x=>e.freeIdentifiers.any!(y=>y.id==x.id&&y.meaning is x.meaning))?r:null;
}
bool sameByArithmetic(Expression a,Expression b){ // (`a` and `b` are the same by the laws of arithmetic alone, e.g., `n+m` and `m+n`, without the known values of variables and facts, e.g., for joins, see `ast.type.VectorTy.combineTypesImpl`, as the facts of the branches do not hold where they merge)
	EqualityContext ctx;
	ctx.syntactic=true;
	ctx.congruent=(Expression x,Expression y,ref EqualityContext c)=>arithmeticallyEqual(x,y,c,null);
	return isEqual(a,b,&ctx);
}
private Expression[2] differenceOperands(Expression e){ // (`a` and `b` for a difference `a-b` that only exists where it is a natural number, e.g., `n sub 1`, otherwise `null`)
	if(e.type&&isSubtype(e.type,ℕt(true))){
		if(auto se=cast(SubExp)e) return [se.e1,se.e2];
		if(auto nse=cast(NSubExp)e) return [nse.e1,nse.e2];
		if(auto tae=cast(TypeAnnotationExp)e) if(Arithmetic.compound(tae)&&!isSubtype(tae.e.type,ℕt(true))) return [tae.e,cast(Expression)LiteralExp.makeInteger(0)]; // (e.g., `(n-1) coerce !ℕ`)
	}
	return [null,null];
}
private bool existsWith(Expression e,Expression other,Scope branch=null){ // (the differences in `e`, a type or a size, are natural numbers where `other` exists, as they occur in it, or by the facts at `branch`)
	auto r=branch?rescope(e,branch):e;
	foreach(x;r.subexpressions){
		auto d=differenceOperands(x);
		if(!d[0]) continue;
		bool occurs=false;
		foreach(y;other.subexpressions){
			auto o=differenceOperands(y);
			if(o[0]&&o[0]==d[0]&&o[1]==d[1]){ occurs=true; break; }
		}
		if(!occurs&&!(branch&&factsOrdered(d[1],d[0],false,branch))) return false;
	}
	return true;
}
private Expression withoutPartialDifferences(Expression e){ // (a size `e` with one difference for all of those in its sums and products, e.g., `(n+k) sub 1` for `(n sub 1)+k`, or without one, e.g., `n+k` for `((n sub 1)+k)+1`)
	static bool subtracts(Expression e){ // (in the operations that the polynomial represents, see `Arithmetic.polynomial`)
		if(!Arithmetic.compound(e)) return false;
		if(differenceOperands(e)[0]) return true;
		if(auto ae=cast(AddExp)e) return subtracts(ae.e1)||subtracts(ae.e2);
		if(auto se=cast(SubExp)e) return subtracts(se.e1)||subtracts(se.e2);
		if(auto me=cast(MulExp)e) return subtracts(me.e1)||subtracts(me.e2);
		if(auto ne=cast(UMinusExp)e) return subtracts(ne.e);
		if(auto ue=cast(UPlusExp)e) return subtracts(ue.e);
		if(auto pe=cast(PowExp)e) return subtracts(pe.e1);
		if(auto tae=cast(TypeAnnotationExp)e) return subtracts(tae.e);
		return false;
	}
	if(!e.isSemCompleted()||hasBinders(e)||!e.subexpressions.any!subtracts) return e;
	Expression.CopyArgs args={preserveSemantic: true};
	args.mapExp=(Expression x,ref Expression.CopyArgs args){
		if(!subtracts(x)) return cast(Expression)null;
		EqualityContext ctx;
		ctx.syntactic=true;
		auto ar=Arithmetic(&ctx);
		auto p=ar.polynomial(x,0);
		if(ar.failed) return cast(Expression)null;
		foreach(ref a;ar.atoms) a=withoutPartialDifferences(a);
		auto r=ar.expression(p,x.loc);
		auto se=cast(SubExp)r;
		if(!isSubtype(x.type,ℕt(true))) return r;
		if(!se) return isSubtype(r.type,ℕt(true))?r:cast(Expression)null; // (e.g., `3 sub 4`, which has no value)
		auto nse=new NSubExp(se.e1,se.e2);
		nse.loc=x.loc;
		nse.type=ℕt(true);
		nse.setSemCompleted();
		return cast(Expression)nse;
	};
	return e.copy(args).eval();
}
Expression joinedSize(Expression a,Expression b){ // (the length or width in the join of two types for `a` and `b`, which are the same by the laws of arithmetic: one that exists for the values of both, e.g., `n+k` for `((n sub 1)+k)+1` and `n+k`, also where `n=0` in the branch of the latter)
	if(existsWith(a,b)) return a;
	if(existsWith(b,a)) return b;
	return withoutPartialDifferences(a);
}
Expression withJoinedSizes(Expression type,Expression[] types,Scope[] branches=null){ // (`type`, the type of a merged value that has one of `types` in each branch, the same types by the laws of arithmetic or the facts of the branches, with sizes that exist in all of them, see `joinedSize`, e.g., `𝔹^(n+k)` for `𝔹^(((n sub 1)+k)+1)` where another branch has `𝔹^k` and the fact `n=0`; `branches`: or the scope of all of them)
	return mapSizes(type,(Expression e){
		foreach(i,t;types) if(!existsWith(e,t,branches.length?branches[min(i,$-1)]:null)){
			if(e.subexpressions.any!(x=>differenceOperands(x)[0]&&x.freeIdentifiers.any!(id=>!id.meaning))) return e; // (only the members of a union for which they exist)
			return withoutPartialDifferences(e);
		}
		return e;
	});
}
bool arithmeticallyEqual(Expression a,Expression b,ref EqualityContext ctx,Expression[2][] equations){ // (the laws of the arithmetic of integers and the facts `equations` show that `a` and `b`, classical integers, have the same value, e.g., `n+m` and `m+n`, or `n+1` and `m+2` for `n=m+1`, see `knownValuesEqual`)
	Arithmetic.Polynomial d;
	return arithmeticDifference(a,b,ctx,equations,d)&&!d.length;
}
private FactClasses factClasses(Scope sc,Fact[] facts){ // (of the facts visible at `sc`, which it keeps for the next comparisons there with the same facts, or with more facts, as the classes compare the expressions of the facts with each other, see `FactClasses.normalize`)
	auto bs=cast(BlockScope)sc;
	FactClasses prefix=null;
	if(bs) if(auto c=cast(FactClasses)bs.factClasses) if(c.facts.length<=facts.length&&zip(c.facts,facts).all!(p=>p[0].sides[0] is p[1].sides[0]&&p[0].sides[1] is p[1].sides[1]&&p[0].equal==p[1].equal&&p[0].order==p[1].order&&p[0].aliasOnly==p[1].aliasOnly)){
		if(c.facts.length==facts.length) return c;
		prefix=c;
	}
	auto r=prefix?prefix.extend(facts):new FactClasses(facts);
	if(bs) bs.factClasses=r;
	return r;
}
private Expression withScope(Expression t,Scope sc,scope bool delegate(Identifier) which){ // (`t` with the uses `which` selects at `sc` instead, unless another variable of the same name is used as well; not for a type that defines functions, e.g., in a `let` expression, whose copy would define other ones: the comparisons do not replace variables in it, see `knownForm`)
	foreach(x;t.subexpressions) if(cast(LambdaExp)x||cast(LetExp)x||cast(FunctionDef)x) return t;
	MapSX!(Id,Expression) subst;
	MapSX!(Id,Declaration) meanings;
	SetX!Id other;
	foreach(id;t.freeIdentifiers){
		if(!id.meaning){ other.insert(id.id); continue; }
		if(auto p=meanings.getPtr(id.id)){ if(*p !is id.meaning) other.insert(id.id); }
		else meanings[id.id]=id.meaning;
		if(id.id in subst||!which(id)) continue;
		auto r=new Identifier(id.id);
		r.meaning=id.meaning;
		r.type=id.type;
		r.scope_=sc;
		r.loc=id.loc;
		r.constLookup=true;
		static if(language==silq){
			r.classical=id.classical;
			if(id.classical) if(auto q=cast(Identifier)id.getQuantum()){ r.classical=false; r.type=q.type; } // (the type variable, not its classical version, which the substitution makes classical again where the type mentions it, see `Identifier.substituteImpl`, e.g., `a` for both in `!a × a`)
		}
		r.setSemEvaluated();
		subst[id.id]=r;
	}
	foreach(x;other) subst.remove(x);
	if(!subst.length) return t;
	return t.substitute(subst);
}
int conditionValue(Expression cond){ // (`1` or `0` where the known values of variables and the facts where `cond` is used decide this classical condition, or `-1`)
	cond=unwrap(cond);
	if(!cond.isSemCompleted()||cond.isSemError()||!cond.type||!cond.type.isClassical()||!cond.isDeterministic()||hasBinders(cond)) return -1;
	static int not(int v){ return v<0?v:1-v; }
	static int and(int a,int b){ return !a||!b?0:a<0||b<0?-1:1; }
	static int or(int a,int b){ return not(and(not(a),not(b))); }
	if(auto ne=cast(UNotExp)cond) return not(conditionValue(ne.e));
	int composed=-1; // (otherwise, the facts can decide the conjunction or disjunction itself, e.g., in the `else` branch of `if x&&y`)
	if(auto ae=cast(AndExp)cond) composed=and(conditionValue(ae.e1),conditionValue(ae.e2));
	if(auto ae=cast(AndThenExp)cond) composed=and(conditionValue(ae.e1),conditionValue(ae.e2));
	if(auto oe=cast(OrExp)cond) composed=or(conditionValue(oe.e1),conditionValue(oe.e2));
	if(auto oe=cast(OrElseExp)cond) composed=or(conditionValue(oe.e1),conditionValue(oe.e2));
	if(composed>=0) return composed;
	Scope at=null; // (the innermost scope of its uses of variables)
	foreach(id;cond.freeIdentifiers){
		if(!id.meaning) return -1; // (a bound variable)
		auto s=id.scope_;
		if(!s||at&&at.isNestedIn(s)) continue;
		if(at&&!s.isNestedIn(at)) return -1;
		at=s;
	}
	Expression e1=null,e2=null; // (of a comparison)
	bool order=false,strict=false,negated=false; // (`e1<e2` or `e1≤e2`)
	if(auto ee=cast(EqExp)cond) e1=ee.e1,e2=ee.e2;
	else if(auto ne=cast(NeqExp)cond) e1=ne.e1,e2=ne.e2,negated=true;
	else if(auto le=cast(LtExp)cond) e1=le.e1,e2=le.e2,order=strict=true;
	else if(auto ge=cast(GtExp)cond) e1=ge.e2,e2=ge.e1,order=strict=true;
	else if(auto le=cast(LeExp)cond) e1=le.e1,e2=le.e2,order=true;
	else if(auto ge=cast(GeExp)cond) e1=ge.e2,e2=ge.e1,order=true;
	auto a1=e1?factAtom(e1):null,a2=e2?factAtom(e2):null;
	size_t[] ends;
	auto facts=at?at.visibleFacts(&ends):null;
	foreach(n;ends){ // (first by those of the innermost scopes: in code that does not run, those of the scopes around them can contradict them)
		if(!n) continue;
		auto classes=new FactClasses(facts[0..n]);
		if(order&&a1&&a2){
			auto holds=classes.ordered(a1,a2,strict);
			if(holds!=classes.ordered(a2,a1,!strict)) return holds;
		}
		EqualityContext ctx;
		auto k=knownForm(cond,&ctx,(Identifier id)=>id.meaning?classes.representative(id.meaning,at,id.loc):null);
		if(auto c=k.asIntegerConstant(true)) return c.get()!=0;
		ctx.syntactic=true;
		ctx.congruent=&classes.congruent;
		foreach(v;0..2) if(isEqual(k,LiteralExp.makeBoolean(!!v),&ctx)) return v; // (e.g., `i%2=0`, which a fact equates to `1`)
		if(a1&&a2&&!order){
			auto less=classes.ordered(a1,a2,true),greater=classes.ordered(a2,a1,true);
			if(less&&greater) continue; // (contradictory facts, e.g., in the body of `for i in 0..0`)
			if(classes.congruent(a1,a2,ctx)) return !negated;
			if(less||greater||classes.distinct(a1,a2)) return negated;
		}
	}
	if(auto c=knownForm(cond,null).asIntegerConstant(true)) return c.get()!=0;
	if(a1&&a2){ // (by the laws of arithmetic)
		EqualityContext ctx;
		ctx.syntactic=true;
		if(order){
			if(arithmeticallyOrdered(a1,a2,strict,ctx,[],[])) return 1;
			if(arithmeticallyOrdered(a2,a1,!strict,ctx,[],[])) return 0;
		}else{
			if(arithmeticallyEqual(a1,a2,ctx,null)) return !negated;
			if(arithmeticallyDistinct(a1,a2,ctx,[],[])) return negated;
		}
	}
	return -1;
}
int conditionValue(Expression cond,Scope sc){ // (where it is used at `sc`)
	return conditionValue(withScope(cond,sc,(Identifier id)=>id.scope_&&id.scope_ !is sc&&!id.scope_.isNestedIn(sc)));
}
private SetX!Declaration conditionVariables(Expression t){ // (the variables that the conditions of the conditional types in `t` mention)
	SetX!Declaration r;
	if(conditionalTypes) foreach(x;t.subexpressions){
		auto ite=conditionalType(x);
		if(!ite) ite=conditionalValue(x); // (in the length of a vector)
		if(ite) foreach(id;ite.cond.freeIdentifiers) if(id.meaning) r.insert(id.meaning);
		if(auto id=cast(Identifier)x) if(auto v=typeVariableValue(id.meaning)) if(conditionVariables(v).length) r.insert(id.meaning); // (a type variable with such a value)
	}
	return r;
}
private bool isTypeCondition(Expression cond){ return cond.isSemCompleted()&&!cond.isSemError()&&cond.type&&cond.type.isClassical()&&cond.isDeterministic(); }
private Expression positive(Expression cond){ // (without negations)
	for(cond=unwrap(cond);;cond=unwrap((cast(UNotExp)cond).e)) if(!cast(UNotExp)cond) return cond;
}
private bool dependsOn(Expression type,Expression cond){ // (`type` mentions a conditional type with this condition, see `ast.expression.conditionalType`)
	if(type.isLeafType()) return false;
	cond=cond.eval();
	return unfoldTypeVariables(type,(Declaration d)=>true).subexpressions.any!((x){ auto ite=conditionalType(x); return ite&&sameCondition(positive(ite.cond),positive(cond)); });
}
private Expression conditionalBranchType(Expression[2] types,IteExp ite,Scope sc){ // (of the values `types` of the branches of an `if` expression, where they depend on its condition: a common type of those that they have there, e.g., `!ℕ` for `if x then y+1 else y` with `y:if x then !𝔹 else !ℕ`, or else the type that depends on the condition, as where both do, e.g., for `if x then (0:if x then !ℕ else ⊥) else ([1,2]:if x then ⊥ else !ℕ^2)`)
	if(!isTypeCondition(ite.cond)) return null;
	bool[2] depends;
	foreach(k,ref d;depends) d=dependsOn(types[k],ite.cond);
	if(!depends[0]&&!depends[1]) return null;
	Scope[2] branches=[ite.then.blscope_,ite.othw.blscope_];
	Expression[2] known;
	foreach(k,ref t;known) t=sanitize(unfoldTypeVariables(rescope(types[k],branches[k])),sc);
	if(!depends[0]||!depends[1]) if(auto r=joinTypes(known[0],known[1])) return r;
	return outsideBranches(ite.cond,branches)?joinUnderCondition(sanitize(ite.cond.eval(),sc),sanitize(types[0],sc),sanitize(types[1],sc)):null; // (which can also depend on other conditions, e.g., on that of an enclosing `if` expression)
}
MapSX!(Id,Expression) conditionalVariables(Expression cond,Scope sc){ // (the types of the variables at `sc` that depend on the condition `cond` of a conditional, which their types after it can depend on as well, see `conditionalJoin`)
	MapSX!(Id,Expression) r;
	if(!conditionalTypes||!isTypeCondition(cond)) return r;
	for(auto s=sc;s;s=s.parentScope()){
		foreach(d;s.rnsymtab.liveValues()){
			auto type=d.name&&d.getId !in r?typeForDecl(d):null;
			if(type&&dependsOn(type,cond)) r[d.getId]=type;
		}
		if(cast(FunctionScope)s) break;
	}
	return r;
}
bool hasConditionalJoin(Id id,Scope[] branches){ // (see `conditionalJoin`)
	auto bs=conditionalTypes&&branches.length==2?cast(BlockScope)branches[0]:null;
	auto ite=bs&&bs.isBranch?cast(IteExp)bs.conditional:null;
	return ite&&id in ite.conditionalVariables&&outsideBranches(ite.cond,branches);
}
Expression conditionalJoin(Id id,Expression[2] types,Scope[] branches,Scope parent){ // (the type of the variable `id` after a conditional whose branches `branches` give it the types `types`, where its type before the conditional depends on the same condition, e.g., `if x then !ℕ else !ℕ^2` after `if x { y+=1; } else { y=[y[0],2]; }`, or `null`)
	if(!hasConditionalJoin(id,branches)) return null;
	auto ite=cast(IteExp)(cast(BlockScope)branches[0]).conditional;
	auto k=ite.then.blscope_ is branches[0];
	foreach(ref t;types) t=sanitize(t,parent);
	return joinUnderCondition(sanitize(ite.cond.eval(),parent),types[!k],types[k]);
}
Expression rescope(Expression t,Scope sc){ // (`t` with the uses of the variables that the facts visible at `sc` equate to others at `sc`, so that comparisons apply those facts, see `factSubstitution`: the types of the expressions analyzed at `sc`)
	if(!t||!sc||!t.isSemCompleted()||t.isSemError()||t.isLeafType()) return t;
	auto conditions=conditionVariables(t);
	if(conditions.length&&sc.visibleFacts().length) t=withScope(t,sc,(Identifier id)=>id.scope_&&id.scope_ !is sc&&!id.scope_.isNestedIn(sc)&&id.meaning in conditions); // (whose values also facts of other kinds can decide, see `conditionValue`; also from the scope of a branch of a conditional type, or of the type of a function)
	if(conditions.length) t=withKnownKinds(t);
	auto facts=sc.visibleEqualities();
	if(!facts.length) return t;
	auto classes=factClasses(sc,facts);
	bool related(Declaration d){ // (a variable that the facts equate to others or that an expression that they equate to another value mentions, or one whose known value mentions one, e.g., `k` after `k:=m` where `n=m`)
		if(classes.classOfDecl(d)>=0||classes.mentionedInClass(d)) return true;
		if(changesAcrossLoop(sc,d)) return false; // (see `knownForm`)
		auto kv=knownValueOf(d);
		return kv&&kv.freeIdentifiers.any!(x=>x.meaning&&(classes.classOfDecl(x.meaning)>=0||classes.mentionedInClass(x.meaning)));
	}
	return withScope(t,sc,(Identifier id)=>id.scope_ !is sc&&related(id.meaning));
}
static if(language==silq)
bool classicalUnderFacts(Expression type,Scope sc){ // (a type that the facts visible at `sc` make classical by the constants that they equate variables to, e.g., the unit type `𝔹^n` in the branch of `if n=0`: a value of it has no quantum components, so that a variable of it can be forgotten without an uncomputation, see `Scope.canForget`, and the code generator deallocates its empty register)
	if(!type||!sc||!type.isSemCompleted()||type.isSemError()||type.isClassical()) return false;
	if(conditionalTypes&&rescope(type,sc).isClassical()) return true;
	foreach(x;type.subexpressions) if(cast(LambdaExp)x||cast(LetExp)x||cast(FunctionDef)x) return false; // (as for `withScope`)
	auto facts=sc.visibleEqualities();
	if(!facts.length) return false;
	auto classes=factClasses(sc,facts);
	MapSX!(Id,Expression) subst;
	MapSX!(Id,Declaration) meanings;
	SetX!Id other;
	foreach(id;type.freeIdentifiers){
		if(!id.meaning){ other.insert(id.id); continue; }
		if(auto p=meanings.getPtr(id.id)){ if(*p !is id.meaning) other.insert(id.id); }
		else meanings[id.id]=id.meaning;
		if(id.id in subst) continue;
		if(auto r=classes.representative(id.meaning,sc,id.loc)) if(r.asIntegerConstant()) subst[id.id]=r;
	}
	foreach(x;other) subst.remove(x);
	if(!subst.length) return false;
	auto t=type.substitute(subst).eval();
	return t.isSemCompleted()&&t.isClassical();
}
private bool scopedFacts(Scope s,Scope target){ // (facts visible at `s` that are not visible at `target`, which encloses it, and equate values, see `factScope`)
	for(;s&&s !is target;s=s.parentScope()){
		if(cast(RawProductScope)s) continue;
		auto bs=cast(BlockScope)s;
		if(!bs) break;
		if(bs.facts.any!(f=>f.equal&&!f.aliasOnly)) return true;
	}
	return false;
}
private bool leavesLoops(Identifier id,Scope target){ // (a use in the bodies of loops nested in `target` of a variable from outside of them that they do not change: it is the same as one at `target`, see `ast.expression.unchangedInLoopsEqual`)
	auto d=id.meaning;
	if(!d||!d.scope_||!d.name||!target.isNestedIn(d.scope_)) return false;
	bool leaves=false;
	for(auto s=id.scope_;s&&s !is target;s=s.parentScope()) if(auto bs=cast(BlockScope)s) if(bs.isLoopBody){
		if(d.name.id in bs.loopChanged) return false;
		leaves=true;
	}
	return leaves;
}
Expression sanitize(Expression t,Scope target){ // (`t`, a type from a scope nested in `target` that leaves it, e.g., the type of a merged variable or the return type of a function, with the uses at scopes that have facts at `target` instead, as those facts do not hold for all of its values there, see `factSubstitution`; also those in the bodies of loops, whose comparisons with uses outside of them do not use known values, see `leavesLoops`)
	if(!t||!target||!t.isSemCompleted()||t.isSemError()||t.isLeafType()) return t;
	auto conditions=conditionVariables(t);
	t=withScope(t,target,(Identifier id)=>id.scope_&&id.scope_ !is target&&id.scope_.isNestedIn(target)&&(scopedFacts(id.scope_,target)||leavesLoops(id,target)||id.meaning in conditions));
	return conditions.length?withKnownKinds(t):t;
}
struct FactContext{ // (see `factSubstitution`)
	Expression delegate(Identifier) representative; // (of a variable that facts equate to other values; `null` without facts)
	Scope at; // (where the facts are visible; `null` without facts)
	bool delegate(Expression,Expression,ref EqualityContext) congruent; // (values that facts or the laws of arithmetic equate, with the representatives of the variables that they mention, e.g., `n` and `m+1` for `n=m+1`, or `n+m` and `m+n`, see `arithmeticallyEqual`)
}
private Scope factScope(Scope s){ // (the innermost scope that encloses `s` or is `s` and adds facts that equate values, whose visible facts are those of `s` that equate values; `null` if `s` has none)
	if(BlockScope.outerFactsOnly) return s&&s.visibleEqualities().length?s:null;
	for(;s;s=s.parentScope()){
		if(cast(RawProductScope)s) continue;
		auto bs=cast(BlockScope)s;
		if(!bs) return null;
		if(bs.facts.any!(f=>f.equal&&!f.aliasOnly)) return bs;
		static if(language==silq) if(bs.isReturnFacts) return null;
	}
	return null;
}
FactContext factSubstitution(Expression a,Expression b){ // (the representatives of the variables that the facts at the comparison of `a` and `b` equate to others, and the values that they equate, see `knownValuesEqual`: the facts visible at the innermost of the scopes of the uses of variables in them that have facts, where it is compared, as the types that leave scopes with facts do not keep uses at those scopes, see `sanitize`; uses at such scopes of which none encloses the others are compared at a scope that encloses them, e.g., at a merge; a scope that adds no facts that equate values counts as the scope that adds the ones that it sees, see `factScope`, e.g., the other branch of `if n=m` within `assert(m=k)`)
	Scope at=null;
	foreach(e;only(a,b)) foreach(id;e.freeIdentifiers){
		auto s=id.scope_?factScope(id.scope_):null;
		if(!s||s is at) continue;
		if(!at||s.isNestedIn(at)){ at=s; continue; }
		if(at.isNestedIn(s)) continue;
		while(at&&!s.isNestedIn(at)) at=at.parentScope();
	}
	auto none=FactContext(null,null,(Expression x,Expression y,ref EqualityContext ctx)=>arithmeticallyEqual(x,y,ctx,null));
	if(!at) return none;
	SetX!Id changed; // (by the loops whose bodies are around uses in `a` and `b` and not around `at`: their facts do not hold for them, see `Scope.visibleFacts`)
	foreach(e;only(a,b)) foreach(id;e.freeIdentifiers){
		for(auto s=id.scope_;s&&s !is at&&!at.isNestedIn(s);s=s.parentScope())
			if(auto bs=cast(BlockScope)s) if(bs.isLoopBody||bs.isLoopEntry) foreach(n;bs.loopChanged) changed.insert(n);
	}
	auto facts=at.visibleEqualities();
	if(changed.length) facts=facts.filter!(f=>!factMentions(f,changed)).array;
	if(!facts.length) return none;
	auto classes=factClasses(at,facts);
	if(!classes.atoms.length) return none;
	return FactContext((Identifier id)=>id.meaning?classes.representative(id.meaning,at,id.loc):null,at,&classes.congruent);
}
private Declaration currentVersion(Declaration d,Scope sc){ // (of the value of `d` at `sc`, which the function of `sc` declares or captures)
	auto probe=new Identifier(d.canonicalSource.getId);
	auto cur=sc.lookup(probe,true,false,Lookup.probing,null);
	if(!cur||cast(DeadDecl)cur||cur.canonicalSource !is d.canonicalSource) return null;
	auto fd=sc.getFunction();
	if(cur.scope_&&cur.scope_.getFunction() !is fd&&!(fd&&fd.capturedDecls.any!(x=>x is cur))) return null;
	return cur;
}
private bool outsideBranches(Expression t,Scope[] branches,scope bool delegate(Declaration) merged=null){ // (`t` mentions only variables from outside the branches whose versions are current in each of them, not, e.g., a version that a branch changes, which the merge replaces; or versions of the branches that the merge merges (`merged`), which the type of the merged variable mentions with the merged versions instead, see `mergeTypeSubst` in `Scope.merge`, e.g., the version of `n` that a loop with a `return` in a branch merges there)
	foreach(id;t.freeIdentifiers){
		if(!id.meaning||id.meaning.isToplevelDeclaration()) continue;
		if(merged&&merged(id.meaning)) continue;
		if(id.meaning.scope_&&branches.any!(b=>id.meaning.scope_.isNestedIn(b))) return false;
		if(branches.any!(b=>!currentVersion(id.meaning,b))) return false;
	}
	foreach(x;t.subexpressions) if(auto se=cast(SubExp)x) if(se.type==ℕt(true)) // (nor a difference that is a natural number only by the facts of one of them, e.g., `n-1` in the branch of `if n≠0`, whose evaluation fails after the other one, also where the whole length is the same there, e.g., `1+(n-1)`)
		if(branches.any!(b=>!factsOrdered(se.e2,se.e1,false,b))) return false;
	return true;
}
private bool mentionsVersion(Fact f,Declaration d){ return f.sides[].any!(s=>s.freeIdentifiers.any!(id=>id.meaning&&id.meaning.canonicalSource is d.canonicalSource)); } // (also as a branch refers to it)
bool factMentions(Fact f,ref SetX!Id names){ // (one of the variables of `names`, by their names, see `BlockScope.loopChanged`)
	foreach(side;f.sides) foreach(id;side.freeIdentifiers) if((id.meaning&&id.meaning.name?id.meaning.name.id:id.id) in names) return true;
	return false;
}
static if(language==silq)
private SetX!Id loopRefreshedNames(Expression[] parts...){ // (those of `loopChangedNames` whose variables the loop only computes again with the same values, see `ComponentRefresh`)
	SetX!Id r;
	if(!refreshes.length) return r;
	foreach(e;parts) if(e) visitStm(e,(Expression x){ if(auto fe=cast(ForgetExp)x) if(fe.refresh) r.insert(fe.refresh.name); });
	if(!r.length) return r;
	auto changed=changedNames!false(parts);
	foreach(n;r.dup) if(n in changed) r.remove(n);
	return r;
}
SetX!Id loopChangedNames(Expression[] parts...){ return changedNames!true(parts); }
private SetX!Id changedNames(bool refreshes)(Expression[] parts){ // (the names of the variables that the parts of a loop may change, see `BlockScope.loopChanged`: that they define, assign, forget or move, not, e.g., those that the types of the definitions mention, e.g., `m` for `w:!𝔹^m:=x`)
	SetX!Id r;
	void target(Expression x){
		if(auto id=cast(Identifier)x) r.insert(id.meaning&&id.meaning.name?id.meaning.name.id:id.id);
		else if(auto tpl=cast(TupleExp)x) foreach(c;tpl.e) target(c);
		else if(auto vec=cast(VectorExp)x) foreach(c;vec.e) target(c);
		else if(auto tae=cast(TypeAnnotationExp)x) target(tae.e);
		else if(auto idx=cast(IndexExp)x) target(idx.e);
		else if(auto sl=cast(SliceExp)x) target(sl.e);
		else if(auto fe=cast(FieldExp)x) target(fe.e);
		else if(auto ce=cast(CallExp)x) target(ce.arg); // (a reversed call)
		else if(auto cat=cast(BinaryExp!(Tok!"~"))x){ target(cat.e1); target(cat.e2); }
		else foreach(c;x.components) target(c); // (conservatively)
	}
	foreach(e;parts) if(e) visitStm(e,(Expression x){
		if(auto fe=cast(ForgetExp)x){
			static if(language==silq&&!refreshes) if(fe.refresh) return;
			target(fe.var);
		}else if(auto ae=cast(AAssignExp)x) target(ae.e1);
		else if(auto de=cast(DefineExp)x) target(de.e1);
		else if(auto ce=cast(CallExp)x){ if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") target(ce.arg); }
		else if(auto id=cast(Identifier)x){ if(id.moved) target(id); }
	});
	return r;
}
private Identifier factUse(Declaration d,Location loc,Scope at){ // (a use of `d` for a side of a fact, see `Fact`)
	auto r=new Identifier(d.getId);
	r.loc=loc;
	r.meaning=d;
	r.type=typeForDecl(d);
	r.scope_=at;
	r.constLookup=true;
	if(!r.type) return null;
	r.setSemCompleted();
	return r;
}
static if(language==silq){
private Declaration versionAtLoop(FunctionDef fd,Id name){ // (of the variable `name` of the program, or of the lowering, at the loop that `fd` lowers, where its parameter of this name stands for it, e.g., the parameter `m'` of the function of an enclosing loop, not the variable `m` from before that loop, whose value differs if the enclosing loop changes it)
	return fd.scope_.lookup(new Identifier(name),false,true,Lookup.probing,null);
}
private Expression inLoopFunction(FunctionDef fd,Expression e){ // (`e`, a side of a fact at the loop that `fd` lowers, with the `const` parameters of `fd` instead of the variables of the same names that they stand for, see `loopFunctionFacts`; `null` if it mentions a variable that the loop changes)
	auto sc=fd.scope_;
	MapSX!(Id,Expression) subst;
	foreach(id;e.freeIdentifiers){
		auto d=id.meaning;
		if(!d||d.isToplevelDeclaration()||!d.name) continue;
		if(fd.params.any!(p=>p is d)) continue; // (a parameter, see `loweredFor`)
		auto i=fd.params.countUntil!(p=>p.name&&p.name.id==d.name.id);
		if(i<0) continue; // (captured, or not in the loop)
		auto p=fd.params[i];
		if(!p.isConst) return null; // (a version that the loop changes, which `fd` passes on as a parameter that is not `const`)
		auto current=!!currentVersion(d,sc);
		if(p.knownValue&&!(current&&knownValueOf(d))) continue; // (the known form of a use of the parameter mentions the variables from outside of the loop as well, see `knownParameters`, also other versions than the one at the loop, e.g., `m` in `m+1=n` for the loop in `m+=1; if m=n { repeat s { … } }`, or `m` in `n=m` for the function of the inner loop in `if n=m { repeat s { repeat s { … } } }`, where the outer one has a parameter for `m`; not in facts that contradict the known values, which mention variables with known values, e.g., `n=k` for `if n=k { repeat s { … } }` after `n:=2; k:=3;`)
		if(!current) return null; // (another version than the one at the loop, whose value the parameter has)
		auto nid=factUse(p,id.loc,fd.body_.blscope_);
		if(!nid) return null;
		if(auto q=subst.getPtr(id.id)){ if((cast(Identifier)*q).meaning !is p) return null; }
		else subst[id.id]=nid;
	}
	return e.substitute(subst);
}
private void knownParameters(FunctionDef fd){ // (the `const` parameters of the function of a loop of `--remove-loops` have the values of the variables that they stand for at the loop, e.g., `n` for `n'`, so that comparisons in the function know the same values as in the body of the loop, see `ast.expression.knownForm`)
	auto sc=fd.scope_;
	foreach(p;fd.params){
		if(!p.isConst||!p.name||!p.vtype||!p.vtype.isClassical()) continue;
		auto d=versionAtLoop(fd,p.name.id);
		auto use=d&&!cast(DeadDecl)d?factUse(d,fd.loc,sc):null;
		if(use&&hasKnownValueType(use)&&isSubtype(use.type,p.vtype)) p.knownValue=knownForm(use,null), p.knownSource=use;
	}
}
private Expression loweredForBound(FunctionDef fd,Id name){ // (the value of the variable `name` for a bound of the `for` loop that `fd` lowers before its definition, in its body, see `LoweredForRange`)
	auto sc=fd.scope_;
	auto d=versionAtLoop(fd,name);
	if(!d||cast(DeadDecl)d) return null;
	auto u=factUse(d,fd.loc,sc);
	auto b=u?factAtom(u):null;
	return b?inLoopFunction(fd,b):null;
}
Fact[] loopFunctionFacts(FunctionDef fd){ // (the facts at the loop that `fd` lowers, see `ast.looplowering`, as in its body, see `Scope.visibleFacts`: for the variables that the loop does not change, which `fd` captures or has as `const` parameters of the same names; not those that mention the variables that the loop changes, which `fd` passes on as other parameters; for a `for` loop, also the bound of its parameter for the loop variable from which it increases or decreases, see `LoweredForRange`, and the other one in the branch of its condition, see `branchFacts`)
	auto sc=fd.scope_;
	if(!sc||!fd.body_||!fd.body_.blscope_) return null;
	Fact[] r;
	foreach(f;sc.visibleFacts()){
		Expression[2] sides=[inLoopFunction(fd,f.sides[0]),inLoopFunction(fd,f.sides[1])];
		if(sides[0]&&sides[1]) r~=Fact(sides,f.equal,f.order,f.aliasOnly);
	}
	if(auto lf=fd.loweredFor) if(lf.sign&&fd.params.length) if(auto var=factUse(fd.params[0],fd.loc,fd.body_.blscope_)){ // (the parameter for the loop variable is first, see `ast.looplowering`)
		if(auto l=loweredForBound(fd,lf.left)){
			auto order=lf.leftStrict?Fact.Order.less:Fact.Order.lessEqual;
			r~=lf.sign>0?Fact([l,var],false,order):Fact([var,l],false,order);
		}
	}
	return r;
}
}
Fact[] comprehensionFacts(FunctionDef fd){ // (the facts at the vector comprehension whose elements `fd` computes, which evaluates `fd` there, and for its parameter, the element of a range, those of its bounds, as for the variable of a `for` loop, see `forRangeFacts`, e.g., `1≤i` and `i<10` for `[dup(x[i]) for i in 1..10]`)
	auto vfe=fd.elementOf;
	auto sc=fd.scope_;
	if(!vfe||!sc||!fd.body_||!fd.body_.blscope_||!fd.params.length) return null;
	Fact[] r=sc.visibleFacts();
	if(vfe.fe.var&&!vfe.fe.pattern) if(auto range=vfe.fe.aggr.isRange()) if(auto var=factUse(fd.params[0],fd.loc,fd.body_.blscope_))
		r~=forRangeFacts(range,var);
	return r;
}
Fact[] closureFacts(FunctionDef fd){ // (the facts at the definition of a nested function, which hold for the values that it captures there, e.g., `k<2` for `x[k]` in `λ()qfree⇒dup(x[k])` after `assert(k<2)`, for its alias analysis: the equalities only for that, see `Fact.aliasOnly`, as the function has a type of its own, unlike the elements of a vector comprehension, see `comprehensionFacts`)
	auto sc=fd.scope_;
	if(!sc||!fd.body_||!fd.body_.blscope_) return null;
	auto r=sc.visibleFacts();
	static if(language==silq) if(fd.changedCaptures.length){ // (they do not hold for the values that recursive calls capture)
		SetX!Id changed;
		foreach(name,_;fd.changedCaptures) changed.insert(name);
		r=r.filter!(f=>!factMentions(f,changed)).array;
	}
	foreach(ref f;r) if(f.equal) f.aliasOnly=true;
	return r;
}
Fact[] branchFacts(IteExp ite,bool polarity,Scope sc){ // (of a branch of `ite`, see `conditionFacts`; in the function of a `for` loop of `--remove-loops`, the branch of its condition also has the fact of the condition with the value of the bound instead of the parameter for it, as the loop variable in the body of the loop, see `forRangeFacts`)
	auto r=conditionFacts(ite.cond,polarity);
	static if(language==silq){
		if(!polarity||r.length!=1) return r;
		auto fd=sc.getFunction();
		if(!fd||!fd.loweredFor||!fd.loweredFor.staticCondition||!fd.params.length||!fd.body_||!fd.body_.blscope_||!fd.scope_) return r;
		auto i=fd.params.countUntil!(p=>p.name&&p.name.id==fd.loweredFor.right);
		if(i<0) return r;
		bool isParam(Expression e,Parameter p){ auto id=cast(Identifier)e; return id&&id.meaning is p; }
		foreach(k;0..2) if(isParam(r[0].sides[k],fd.params[i])&&isParam(r[0].sides[1-k],fd.params[0])){
			if(auto b=loweredForBound(fd,fd.loweredFor.right)){
				auto f=r[0];
				f.sides[k]=b;
				r~=f;
			}
			break;
		}
	}
	return r;
}
Fact[] rebasedFacts(Fact[] facts,Scope sc,scope bool delegate(Declaration) which){ // (`facts` with uses at `sc` of the current versions there of the same names instead of the uses of the versions that `which` selects, e.g., the versions after a loop that its lowering by `--remove-loops` defines anew, see `loopExitFacts`, also of versions that are current, whose uses in the condition of a `do`-`while` loop are in its body, where they stand for other variables, see `sameLoopContexts`; not those that mention a variable that `sc` does not have)
	Fact[] r;
	foreach(f;facts){
		MapX!(Declaration,Identifier) subst; // (by declaration: uses of other versions of the same names stay, e.g., of `n` before the loop in `n=n₀+5` after `while n≠m+5 { n+=1; }` where `m` has the known value `n₀`)
		bool ok=true;
		foreach(side;f.sides) foreach(id;side.freeIdentifiers){
			auto d=id.meaning;
			if(!d||d.isToplevelDeclaration()||!which(d)||d in subst) continue;
			auto c=d.name?sc.rnsymtab.get(d.getId,null):null;
			if(!c||cast(DeadDecl)c){ ok=false; break; }
			auto nid=new Identifier(c.getId);
			nid.loc=id.loc;
			nid.meaning=c;
			nid.type=typeForDecl(c);
			nid.scope_=sc;
			nid.constLookup=true;
			if(!nid.type){ ok=false; break; }
			nid.setSemCompleted();
			subst[d]=nid;
		}
		if(!ok) continue;
		if(!subst.length){ r~=f; continue; }
		Expression rebased(Expression side){
			Expression.CopyArgs cargs={preserveSemantic: true};
			cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
				if(auto id=cast(Identifier)e) if(id.meaning) if(auto nid=subst.get(id.meaning,null)){
					Expression.CopyArgs nargs={preserveSemantic: true};
					return cast(Expression)nid.copy(nargs);
				}
				return null;
			};
			return side.copy(cargs).eval();
		}
		Expression[2] sides=[rebased(f.sides[0]),rebased(f.sides[1])];
		r~=Fact(sides,f.equal,f.order,f.aliasOnly);
	}
	return r;
}
static if(language==silq)
private Fact[] definedAtExit(BlockScope xsc,BlockScope lsc,Scope sc){ // (the known values of the classical integers that the last iteration of a `do`-`while` loop defines, in terms of variables that the loop does not change, e.g., `m=n` after `do{ m:=x.length; x:=g[m](x); }while c;` for `x:𝔹^n`; `xsc`: the scope of the exit, whose versions `sc` has merged, and `lsc`: of the body)
	Fact[] r;
	foreach(d;xsc.mergedVars){
		auto m=d.mergedInto;
		if(!m||m.isSemError()||cast(DeadDecl)d||cast(DeadDecl)m||!m.name||sc.rnsymtab.get(m.getId,null) !is m) continue;
		auto value=knownValueOf(d);
		if(!value||value.freeIdentifiers.any!(id=>!id.meaning||id.meaning.scope_&&id.meaning.scope_.isNestedIn(lsc))) continue;
		auto use=factUse(m,m.loc,sc);
		auto a=use&&hasKnownValueType(use)?factAtom(use,true):null,b=a?factAtom(sanitize(value,sc)):null;
		if(b) r~=Fact([a,b],true);
	}
	return r;
}
struct LoopExitFacts{ // (the facts that the condition of a loop has after it, where it does not hold, e.g., `n=10` after `while n≠10 { n+=1; }`, see `BlockScope.facts`)
	Fact[] facts; // (with the versions after the loop)
	SetX!Declaration exitVersions; // (the versions after the loop that `facts` mention, which its lowering by `--remove-loops` defines anew: they become the versions of the same names after the lowered code, see `rebasedFacts`)
	static LoopExitFacts make(Fact[] facts,Scope sc){
		LoopExitFacts r;
		r.facts=facts;
		foreach(f;facts) foreach(side;f.sides) foreach(id;side.freeIdentifiers)
			if(id.meaning&&id.meaning.name&&sc.rnsymtab.get(id.meaning.getId,null) is id.meaning) r.exitVersions.insert(id.meaning);
		return r;
	}
	void add(Expression loop,Expression result,Scope sc){ // (for the code after the loop, or after the code that lowers it)
		if(!facts.length||result.isSemError()) return;
		auto bs=cast(BlockScope)sc;
		if(!bs) return;
		bs.facts~=result is loop?facts:rebasedFacts(facts,sc,(Declaration d)=>d in exitVersions);
	}
}
Expression commonBranchType(Expression[] types,Scope[] branches,Scope parent){ // (the first of `types`, the types of a value in the branches of a conditional, that is the type of the values of all of them under the facts of their branches and mentions only variables visible at `parent`, e.g., `𝔹^m` for `𝔹^n` where `n=m` and `𝔹^m` in a branch without that fact, see `BlockScope.facts`; or `null`)
	static if(language==silq) auto open=conditionalTypes&&types.any!(t=>t&&t.subexpressions.any!isEndOfRange); // (the order of values also matters)
	else enum open=false;
	if(!open&&!branches.any!(b=>b.visibleEqualities().length)) return null;
	foreach(c;chain(types.filter!(t=>!t||!mentionsNegative(t)),types.filter!(t=>t&&mentionsNegative(t)))){
		if(!c||!outsideBranches(c,branches)) continue;
		auto pc=sanitize(c,parent);
		if(iota(types.length).all!(i=>types[i]&&(types[i]==c||isEqual(rescope(pc,branches[i]),rescope(types[i],branches[i]),null)))) return withJoinedSizes(pc,types,branches); // (also the type of a version from before the branch, e.g., `𝔹^(n+k)` where `k=0`)
	}
	return null;
}
Expression knownBranchType(Expression[] types,Scope[] branches,Scope parent,scope bool delegate(Declaration) gone=null,scope bool delegate(Declaration) merged=null){ // (the first of `types`, the types of a value in the branches of a merge, that is the type of the values of all of them by the known values of the variables that they mention and the laws of arithmetic, see `knownForm` and `sameByArithmetic`, and mentions only variables visible at `parent`, e.g., `!𝔹^k` for `!𝔹^k` after `k:=n` and `!𝔹^n`, or `!𝔹^n` for `!𝔹^m` after `m:=n` in one branch and `!𝔹^n` in the other, where `m` is a local of the branch, which the merge does not keep; not by facts, which do not hold for all of the values there, see `commonBranchType`; or `null`)
	if(types.any!(t=>!t||!t.isSemCompleted()||t.isSemError())) return null;
	auto i=types.countUntil!(t=>outsideBranches(t,branches)&&!mentionsNegative(t));
	if(i<0) i=types.countUntil!(t=>outsideBranches(t,branches));
	Scope loop=null; // (the body of the loop that the merge merges, or the innermost loop body around it, or the scope of the function of a loop of `--remove-loops`, which merges as the loop, e.g., where the witness of the merge of the loop is a result of the function, as for `y` in `if !d { n1:=y.length; y:=y coerce !𝔹^n1; } else { n2:=y.length; y:=y coerce !𝔹^n2; }` with `y:!𝔹^s`)
	foreach(b;branches) if(auto bs=cast(BlockScope)b) if(bs.isLoopBody) loop=b;
	if(!loop) for(Scope s=parent;s;s=s.parentScope()){
		if(cast(RawProductScope)s) continue;
		static if(language==silq) if(auto fsc=cast(FunctionScope)s) if(fsc.fd&&fsc.fd.lowersLoop){ loop=s; break; }
		auto bs=cast(BlockScope)s;
		if(!bs) break;
		if(bs.isLoopBody){ loop=s; break; }
	}
	Expression versions(){ return loop||!gone||!merged?null:mergedForms(types,branches,parent,gone,merged); }
	if(i<0){
		if(loop||!gone) return null;
		if(auto r=localForms(types,branches,parent,gone)) return r;
		return versions();
	}
	Expression[] forms;
	foreach(t;types){
		EqualityContext ctx;
		forms~=knownForm(t,&ctx);
	}
	if(!forms.all!(f=>f is forms[i]||sameByArithmetic(f,forms[i]))) return versions();
	return withJoinedSizes(sanitize(types[i],parent),types,branches);
}
private Expression localForms(Expression[] types,Scope[] branches,Scope parent,scope bool delegate(Declaration) gone){ // (where no type of the branches mentions only variables visible at `parent`: the first of the types with the known values of the locals of their branches that the merge does not keep (`gone`), where those mention only variables visible there and are the same by the laws of arithmetic, e.g., `!𝔹^(n+n)` for `!𝔹^m` after `m:=n+n` in one branch and `!𝔹^k` after `k:=2·n` in the other; not with the values of witnesses, nor in loops, whose merges keep the forms of the types, which `--remove-loops` matches for the parameters of the functions of the loops, see `typeDecayLowerLoop1`)
	Expression[] forms;
	foreach(j,t;types){
		auto b=branches[j];
		bool inBranch(Declaration d){ return d.scope_&&d.scope_.isNestedIn(b)&&gone(d)&&!isUnionWitness(d); }
		EqualityContext ctx;
		auto f=knownForm(t,&ctx,null,&inBranch);
		if(f is t||!outsideBranches(f,branches)) return null;
		forms~=f;
	}
	if(!forms.all!(f=>f is forms[0]||sameByArithmetic(f,forms[0]))) return null;
	return withJoinedSizes(sanitize(forms[0],parent),forms);
}
private Expression mergedForms(Expression[] types,Scope[] branches,Scope parent,scope bool delegate(Declaration) gone,scope bool delegate(Declaration) merged){ // (where the types mention the versions of the branches of variables that the merge merges (`merged`), e.g., the versions of `n` of the branches for `𝔹^a` after `a:=n+2` in one branch and `𝔹^(n+2)` in the other, after a loop with a `return` in the first branch, which merges a version of `n` there: the types with the known values of the locals of their branches that the merge does not keep (`gone`), where the versions of the same variable stand for its merged version, whose value each of them has on the paths of its branch, see `mergeTypeSubst` in `Scope.merge`; not with their known values, nor where the types mention other versions of the branches, e.g., one that a branch changes after the definition of a local whose known value mentions it)
	MapSX!(Id,Identifier) representatives; // (the first version of each variable that the types mention, see `knownForm`)
	Expression representative(Identifier id){
		auto d=id.meaning;
		if(!d||!merged(d)) return null;
		if(auto r=representatives.get(d.getId,null)) return r;
		representatives[d.getId]=id;
		return id;
	}
	Expression[] forms;
	foreach(j,t;types){
		auto b=branches[j];
		bool inBranch(Declaration d){ return d.scope_&&d.scope_.isNestedIn(b)&&gone(d)&&!isUnionWitness(d); }
		EqualityContext ctx;
		auto f=knownForm(t,&ctx,&representative,&inBranch);
		if(!outsideBranches(f,branches,merged)) return null;
		forms~=f;
	}
	if(!forms.all!(f=>f is forms[0]||sameByArithmetic(f,forms[0]))) return null;
	return withJoinedSizes(sanitize(forms[0],parent),forms);
}
bool factsDistinct(Expression e1,Expression e2,Scope sc){ // (the facts visible at `sc` imply that the values of `e1` and `e2` differ, see `guaranteedDifferentValues`)
	auto facts=sc.visibleFacts();
	auto a1=factAtom(e1),a2=factAtom(e2);
	if(!a1||!a2) return false;
	if(facts.length) return new FactClasses(facts).distinct(a1,a2);
	EqualityContext ctx;
	ctx.syntactic=true;
	return arithmeticallyDistinct(a1,a2,ctx,[],[]);
}
bool factsOrdered(Expression e1,Expression e2,bool strict,Scope sc){ // (the laws of arithmetic, the known values of variables and the facts visible at `sc` imply `e1<e2`, or `e1≤e2` if not `strict`, for classical integers, see `guaranteedOrderedValues`)
	if(conditionalTypes) e1=withKnownBranches(rescope(e1,sc)), e2=withKnownBranches(rescope(e2,sc));
	auto a1=factAtom(e1),a2=factAtom(e2);
	if(!a1||!a2) return false;
	auto facts=sc.visibleFacts();
	if(facts.length) return factClasses(sc,facts).ordered(a1,a2,strict);
	EqualityContext ctx;
	ctx.syntactic=true;
	return arithmeticallyOrdered(a1,a2,strict,ctx,[],[]);
}
auto defineLhsContext(ExpSemContext expSem,Expression type,Expression initializer){
	return DefineLhsContext(expSem,false,false,type,initializer);
}
auto defineLhsContext(ExpSemContext expSem,bool erroneousInitializer,Expression type,Expression initializer){
	return DefineLhsContext(expSem,erroneousInitializer,false,type,initializer);
}
auto defineLhsContext(ExpSemContext expSem,bool erroneousInitializer,bool assignment,Expression type,Expression initializer){
	return DefineLhsContext(expSem,erroneousInitializer,assignment,type,initializer);
}
auto nest(DefineLhsContext context,ConstResult newConstResult,Expression newType,Expression newInitializer){
	return defineLhsContext(context.expSem.nest(newConstResult),context.tupleof[1..$-2],newType,newInitializer);
}
auto nestConst(ref DefineLhsContext context,Expression newType,Expression newInitializer){
	return context.nest(ConstResult.yes,newType,newInitializer);
}
auto nestConsumed(ref DefineLhsContext context,Expression newType,Expression newInitializer){
	return context.nest(ConstResult.no,newType,newInitializer);
}

// Mark that a specificity check was deferred during inference mode.
void markDeferredSpecificityCheck(Scope sc){
	for(auto s=sc; s; s=s.parentScope()){
		if(auto fd=s.getFunction()){
			fd.deferredSpecificityCheck=true;
		}
		if(auto bs=cast(BlockScope)s){
			if(bs.isLoopBody) bs.loopDeferredSpecificityCheck=true;
		}
	}
}
// Report a specificity error, or defer it if in inference mode (a).
void specificityErrorOrDefer(Scope sc,lazy string msg,Location loc,Expression errExp){
	if(!sc.inferenceMode){
		sc.error(msg,loc);
		errExp.setSemError();
	}else markDeferredSpecificityCheck(sc);
}
static if(language==silq){
private bool unreachable(Scope sc){ // (the facts at `sc` contradict each other or the known values of variables, e.g., in the body of `for i in 4..n` after `n:=3`: the code there does not run)
	if(contradicted(sc)) return true;
	auto facts=sc.visibleFacts();
	return facts.length&&factClasses(sc,facts).contradictory();
}
private Expression negativeDifference(Expression size,Scope sc){ // (a difference whose result is negative by the known values of variables or the facts, so that the evaluation of `size` always fails, e.g., `n sub 4` after `n:=3`, or `null`)
	if(cast(LetExp)size||cast(LambdaExp)size||cast(VectorForExp)size) return null;
	if(auto ite=cast(IteExp)size) return negativeDifference(ite.cond,sc);
	if(auto ae=cast(AndThenExp)size) return negativeDifference(ae.e1,sc);
	if(auto oe=cast(OrElseExp)size) return negativeDifference(oe.e1,sc);
	foreach(x;size.components) if(auto r=negativeDifference(x,sc)) return r;
	if(auto tae=cast(TypeAnnotationExp)size){ // (its evaluated form, `-1 coerce !ℕ`)
		if(tae.type&&isSubtype(tae.type,ℕt(true))) if(auto c=tae.e.asIntegerConstant(true)) if(c.get()<0) return tae.e;
		return null;
	}
	auto nse=cast(NSubExp)size;
	auto se=size.type&&isSubtype(size.type,ℕt(true))?cast(SubExp)size:null;
	if(nse?factsOrdered(nse.e1,nse.e2,true,sc):se&&factsOrdered(se.e1,se.e2,true,sc)) return size;
	return null;
}
private Expression negativeSize(Expression type,Scope sc,ref string what){ // (see `negativeDifference`: a size that the evaluation of each value of the type needs, not, e.g., those of the components of an array, which can be empty)
	if(!type||type.isLeafType()) return null;
	if(auto vt=cast(VectorTy)type){
		what="length";
		if(auto r=negativeDifference(vt.num,sc)) return r;
		auto k=knownForm(vt.num,null).eval().asIntegerConstant(true);
		return k&&k.get()>0?negativeSize(vt.next,sc,what):null;
	}
	if(auto tt=cast(TupleTy)type){
		foreach(run;tt.runs) if(auto r=negativeSize(run.type,sc,what)) return r;
		return null;
	}
	if(auto it=isFixedIntTy(type)){
		what="width";
		return negativeDifference(it.bits,sc);
	}
	return null;
}
private string knownValuesIn(Expression[] es...){ // (for error messages, e.g., ` for `n=3` and `m=2``, or ` here` if the facts are needed)
	string[] r;
	bool other=false;
	foreach(e;es) foreach(id;e.freeIdentifiers){
		if(!id.meaning||id.meaning.isToplevelDeclaration()) continue;
		auto k=knownForm(id,null).eval().asIntegerConstant(true);
		auto s=k?text("`",id.meaning.getId,"=",k.get(),"`"):null;
		if(!s) other=true;
		else if(!r.canFind(s)) r~=s;
	}
	if(!r.length||other) return other?" here":"";
	return " for "~(r.length>1?r[0..$-1].join(", ")~" and ":"")~r[$-1];
}
private string withoutBrackets(Expression e){
	auto brackets=e.brackets;
	e.brackets=0;
	scope(exit) e.brackets=brackets;
	return e.toString();
}
int generatedCode=0; // (the analysis of the lowering of an analyzed expression, see `ast.lowerings.getLowering`)
private bool createsSizes(Expression e,Scope sc){ // (in code of the program that can run: the sizes of ranges are also negative where they end before they start, see `assumeOrderedRanges`; not if an operand has a negative size, e.g., a parameter, which has no value there)
	if(generatedCode||assumesOrderedRanges(sc)||unreachable(sc)) return false;
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null) if(fd.lowersLoop) return false;
	string what;
	foreach(x;e.subexpressions){
		if(x is e) continue;
		if((cast(Identifier)x||cast(IndexExp)x)&&x.type&&!isType(x)&&negativeSize(x.type,sc,what)) return false;
		if(cast(NSubExp)x) foreach(id;x.freeIdentifiers) if(id.typeCopy&&negativeDifference(x,sc)) return false; // (the length of such an operand, e.g., for `x.length`)
	}
	return true;
}
private bool definiteError=false; // (see `assumeOrderedRanges`)
private void sizeError(Scope sc,lazy string msg,Location loc,Expression e){
	if(sc.inferenceMode) return markDeferredSpecificityCheck(sc);
	definiteError=true;
	scope(exit) definiteError=false;
	sc.error(msg,loc);
	e.setSemForceError();
}
private void checkSizes(Expression e,ExpSemContext context){ // (a value whose type has a negative size, e.g., `vector(n sub 4,0)` after `n:=3`: its evaluation always fails)
	if(!cast(CallExp)e&&!cast(TypeAnnotationExp)e||!e.type||e.isSemError()||e.type.isLeafType()||context.inType||context.loweringOfAnalyzed||isType(e)) return;
	if(!e.type.subexpressions.any!(x=>cast(NSubExp)x||cast(SubExp)x||cast(TypeAnnotationExp)x)) return;
	string what;
	auto size=negativeSize(e.type,context.sc,what);
	if(size&&createsSizes(e,context.sc)) sizeError(context.sc,format("%s `%s` of type `%s` is negative%s",what,withoutBrackets(size),e.type,knownValuesIn(size)),e.loc,e);
}
}
// Mark the function being analyzed as tainted by a speculative type.
void markCallerTainted(Scope sc,FunctionDef speculativeFd){
	if(!sc) return;
	if(auto cfd=sc.getFunction()){
		if(cfd !is speculativeFd) cfd.tainted=true;
	}
}

template defineLhsSemanticImpls(bool isPresemantic){

CompoundExp branchBlockSemanticLhs(CompoundExp branch, DefineLhsContext context, bool quantumControl){

	assert(branch.s.length == 1);
	branch.s[0] = branchSemanticLhs(branch.s[0], DefineLhsContext(expSemContext(branch.blscope_, context.expSem.constResult, context.expSem.inType), context.erroneousInitializer, context.assignment, context.type, context.initializer), quantumControl);
	static if(language==silq) branch.blscope_.clearConsumed();

	static if(!isPresemantic){
		branch.type=branch.s[0].type;
		propErr(branch.s[0], branch);
		branch.setSemCompleted();
	}
	return branch;
}

Expression branchSemanticLhs(Expression branch,DefineLhsContext context,bool quantumControl){ // TODO: actually introduce a bottom type?
	if(quantumControl){
		if(context.type&&context.type.hasClassicalComponent()){
			if(auto qtype=context.type.getQuantum()){
				if(isType(qtype)){
					auto nbranch=mk!TypeAnnotationExp(branch.loc,branch,qtype,TypeAnnotationType.annotation);
					branch=nbranch;
				}
			}
		}
	}
	return defineLhsSemantic!isPresemantic(branch,context);
}

Expression defineLhsSemanticImpl(IteExp ite,DefineLhsContext context){ // TODO: merge with forward semantic to avoid code duplication?
	static if(isPresemantic) return ite;
	if(ite.isSemError()) return ite;
	auto sc=context.sc, inType=context.inType;
	if(!sc.allowsLinear()) return defineLhsSemanticImplCurrentlyUnsupported(ite,context);
	ite.cond=conditionSemantic!true(ite, ite.cond, sc, inType);
	if(ite.then.s.length!=1||ite.othw&&ite.othw.s.length!=1){
		sc.error("branch of if expression must be single expression",ite.then.s.length!=1?ite.then.loc:ite.othw.loc);
		ite.setSemError();
		return ite;
	}
	if(!ite.othw){ // (before the scope of the branch, which would stay nested)
		sc.error("missing else for if expression",ite.loc);
		ite.setSemError();
		return ite;
	}
	static if(language==silq){
		auto quantumControl=ite.cond.type&&!ite.cond.type.isClassical();
		auto restriction_=quantumControl?Annotation.mfree:Annotation.none;
	}else{
		enum quantumControl=false;
		enum restriction_=Annotation.none;
	}
	// initialize both scopes first, to allow captures to be inserted
	if(!ite.then.blscope_) ite.then.blscope_ = new BlockScope(sc, restriction_, RestrictionCause(quantumControl?ite:null));
	if(ite.othw && !ite.othw.blscope_) ite.othw.blscope_ = new BlockScope(sc, restriction_, RestrictionCause(quantumControl?ite:null));
	ite.then.blscope_.isBranch=true;
	ite.then.blscope_.conditional=ite;
	ite.then.blscope_.facts=quantumControl?null:branchFacts(ite,true,sc); // (see `BlockScope.facts`)
	if(ite.othw){
		ite.othw.blscope_.isBranch=true;
		ite.othw.blscope_.conditional=ite;
		ite.othw.blscope_.facts=quantumControl?null:branchFacts(ite,false,sc);
	}
	ite.then=branchBlockSemanticLhs(ite.then, context, quantumControl);
	ite.othw=branchBlockSemanticLhs(ite.othw, context, quantumControl);
	propErr(ite.then,ite);
	propErr(ite.othw,ite);
	static if(!isPresemantic){
		propErr(ite.cond,ite);
		if(!ite.isSemError()){
			auto t1=ite.then.type;
			auto t2=ite.othw.type;
			if(t1&&t2&&t1!=t2){
				Scope[] branches=[ite.then.blscope_,ite.othw.blscope_];
				if(auto c=commonBranchType([t1,t2],branches,sc)) t1=t2=c; // (see `BlockScope.facts`)
				else if(auto k=knownBranchType([t1,t2],branches,sc)) t1=t2=k;
			}
			ite.type=joinTypes(t1,t2);
			if(ite.type) ite.type=sanitize(ite.type,sc);
			if(t1 && t2 && !ite.type){
				sc.error(format("incompatible types `%s` and `%s` for branches of if expression",t1,t2),ite.loc);
				ite.setSemError();
			}
			if(quantumControl&&ite.type&&ite.type.hasClassicalComponent()){
				sc.error(format("type `%s` of if expression with quantum control has classical components",ite.type),ite.loc);
				ite.setSemError();
			}
		}
		auto thenRepl=ite.then.blscope_.moveLocalComponentReplacements();
		auto othwRepl=ite.othw.blscope_.moveLocalComponentReplacements();
		if(!thenRepl.empty()||!othwRepl.empty()){
			sc.error("replacing components within conditional expression not yet supported", ite.loc);
			ite.setSemError();
		}
		if(mergeBranches(ite,sc,quantumControl)){
			sc.note("consumed in one branch of if expression", ite.loc);
			ite.setSemError();
		}
		static if(language==silq) imported!"ast.lastuse".queueBranchOrder(sc,[ite.then.blscope_,ite.othw.blscope_]);
		ite.setSemCompleted();
	}
	return ite;
}

Expression defineLhsSemanticImpl(LetExp let,DefineLhsContext context){
	if(auto fwd=let.isForward(false)) return defineLhsSemantic!isPresemantic(fwd,context);
	static if(language==silq){
		if(context.sc.allowsLinear()){
			static if(!isPresemantic){
				if(context.type&&!let.type)
					let.type=context.type;
			}
			return let;
		}
	}
	return defineLhsSemanticImplUnsupported(let,context);
}
Expression defineLhsSemanticImpl(LambdaExp le,DefineLhsContext context){
	return defineLhsSemanticImplUnsupported(le,context);
}

static if(language==silq)
Expression defineLhsSemanticImpl(CallExp ce,DefineLhsContext context){
	if(isLhsMove(ce,context.sc)) return defineLhsSemantic!isPresemantic(ce.arg,context); // (e.g., in an argument of a reversed call that the reversal defines, `X(move(q)):=r`, see `unwrapLhsMoves`)
	Expression result=ce;
	if(isPresemantic?!ce.e.type:!ce.isSemFinal()){
		result=callSemantic!isPresemantic(ce,context);
		assert(isPresemantic||ce.isSemError()||ce.e.isSemFinal());
		if(auto ce2=cast(CallExp)result) ce=ce2;
	}
	static if(!isPresemantic){ // TODO: move into callSemantic!(false,DefineLhsContext)?
		auto sc=context.sc;
		bool ok=true;
		if(!ce.isSemError()){
			auto f=ce.e,ft=cast(ProductTy)f.type;
			if(ft&&ft.isSquare==ce.isSquare){
				if(ft.annotation<Annotation.mfree){
					sc.error("reversed function must be `mfree`",f.loc);
					explainAnnotation(sc,f,Annotation.mfree);
					ok=false;
				}
				if(!(ft.captureAnnotation==CaptureAnnotation.const_||ft.isClassical())){
					sc.error("reversed function must be classical or cannot have `moved` captures",f.loc);
					noteMovedCaptures(f,sc);
					ok=false;
				}
				if(!ce.type&&ft.cod.hasAnyFreeVar(ft.names)){
					sc.error("arguments to reversed function call cannot appear in result type",f.loc);
					ok=false;
				}else{
					auto r=reverseCallRewriter(ft,ce.loc);
					if(ce.checkReverse&&r.movedType.hasClassicalComponent()){
						sc.error("reversed function cannot have classical components in `moved` arguments", f.loc);
						ok=false;
					}
					if(!ce.type) ce.type=ft.cod;
					if(context.type&&!isSubtype(context.type,ce.type)){
						if(!mayOverlap(context.type,ce.type)){
							sc.error(format("cannot call reversed function with return type `%s` with a result type of `%s`",ce.type,context.type),ce.loc);
							ok=false;
						}else if(!isForgettableCallLhs(ce)){
							auto nresult=mk!TypeAnnotationExp(result.loc,result,context.type,TypeAnnotationType.coercion);
							nresult.type=context.type;
							result=nresult;
						}
					}
				}
			}
		}
	}
	static if(!isPresemantic) if(!ok){
		result.setSemForceError();
		if(ce.newFunctionVar) ce.newFunctionVar.setSemForceError();
		foreach(e;result.subexpressions()){
			if(auto id=cast(Identifier)e){
				if(!id.constLookup&&!id.implicitDup){
					if(id.meaning&&id.meaning.sstate!=SemState.completed)
						id.meaning.setSemError();
				}
			}
		}
	}
	static if(!isPresemantic) if(result.isSemError()) if(auto id=cast(Identifier)unwrap(ce.e)){ // (error recovery: the reversal, which would consume the function, is not analyzed, e.g., `reverse(f)` for `f(tqx(y)):=y` with a closure `f`: it consumes it without diagnostics, see `argSemanticWithoutFunction`)
		Declaration meaning=id.meaning;
		if(!meaning) meaning=sc.lookup(id,false,true,Lookup.probing,null);
		if(auto vd=cast(VarDecl)meaning) if(!vd.isSemError()){
			auto handler=sc.handler;
			handler.suppress++;
			scope(exit) handler.suppress--;
			auto use=mk!Identifier(id.loc,id.id);
			auto consumed=expressionSemantic(use,expSemContext(sc,ConstResult.no,InType.no));
			foreach(e;consumed.subexpressions) if(auto rid=cast(Identifier)e) rid.erroneousUse=true;
		}
	}
	return result;
}

static if(language==psi)
Expression defineLhsSemanticImpl(CallExp ce,DefineLhsContext context){
	return defineLhsSemanticImplDefault(ce,context);
}

static if(language==psi)
Expression defineLhsSemanticImpl(PlaceholderExp pl,DefineLhsContext context){
	return defineLhsSemanticImplCurrentlyUnsupported(pl,context);
}

Expression defineLhsSemanticImpl(ForgetExp fe,DefineLhsContext context){
	static if(isPresemantic){
		fe.type=unit;
	}else{
		if(context.type&&fe.type&&!isSubtype(context.type,fe.type)){
			context.sc.error(format("cannot assign `%s` to `%s`",context.type,fe.type),fe.loc);
			fe.setSemError();
		}
	}
	return fe;
}
Expression defineLhsSemanticImpl(Identifier id,DefineLhsContext context){
	static if(!isPresemantic){
		static if(language==silq) if(id.keepsMeaning&&!id.isSemFinal()){ // (it declares a new version, e.g., `n` in the inverse of `m:=n` in the copy of a loop body, where the use of `n` keeps its meaning, see `ast.looplowering.restoreShadowedMeanings`)
			id.meaning=null;
			id.keepsMeaning=false;
		}
		if(!id.isSemError()){
			bool success=true;
			if(!id.meaning){
				auto nid=mk!Identifier(id.loc,id.name);
				auto vd=mk!VarDecl(id.loc,nid);
				vd.setTemporary(id.isTemporary);
				vd.vtype=context.type;
				id.meaning=vd;
			}
			if(auto vd=cast(VarDecl)id.meaning){
				if(context.type){
					if(vd.vtype&&!vd.replaceType){
						if(auto nt=joinTypes(vd.vtype,context.type)){
							vd.vtype=nt;
							context.sc.updateType(vd);
						}else{
							context.sc.error(format("incompatible types `%s` and `%s` for variable `%s`",vd.vtype,context.type,id.name),id.loc);
							id.setSemError();
						}
					}else{
						vd.vtype=context.type;
						vd.replaceType=false;
					}
				}else if(!context.sc.inferenceMode) id.setSemError();
				id.type=id.typeFromMeaning;
				if(context.initializer){
					assert(!vd.initializer||vd.initializer is context.initializer);
					vd.initializer=context.initializer;
					if(!vd.isToplevelDeclaration()) defineKnownValue(vd,vd.initializer);
				}
			}
		}
		if(id.meaning){
			propErr(id,id.meaning);
			propErr(id.meaning,id);
		}else if(context.type){
			id.type=context.type;
		}
		if(!id.type){
			if(context.sc.inferenceMode){
				id.type=bottom;
			}else{
				context.sc.error(format("cannot determine type for `%s`",id),id.loc);
				id.setSemError();
				if(id.meaning) id.meaning.setSemForceError();
			}
		}
	}
	return id;
}
Expression defineLhsSemanticImpl(FieldExp fe,DefineLhsContext context){
	// TODO: add new fields to records?
	return defineLhsSemanticImplUnsupported(fe,context);
}

static if(language==silq){
Expression defineLhsSemanticImpl(IndexExp idx,DefineLhsContext context){
	return defineLhsComponentSemantic(idx,context);
}
Expression defineLhsSemanticImpl(SliceExp slc,DefineLhsContext context){
	return defineLhsComponentSemantic(slc,context);
}
Expression defineLhsComponentSemantic(T)(T comp,DefineLhsContext context)if(is(T==IndexExp)||is(T==SliceExp)){ // (a component that the definition replaces: an index, e.g., `x[i]` in `x[i]:=H(x[i])`, or a slice, e.g., `x[l..r]` in `x[l..r]:=f(x[l..r])`, see `Scope.DeclProp.ComponentReplacement`)
	assert(!context.constResult);
	static if(is(T==SliceExp)){
		if(!context.sc.allowsLinear()) return defineLhsSemanticImplCurrentlyUnsupported(comp,context); // (not at the top level, which does not write back replaced components)
	}
	Expression analyzeAggregate(E)(E e,DefineLhsContext context){
		auto next=unwrap(e.e);
		propErr(next,e);
		propErr(e,comp);
		if(e.isSemError())
			return e;
		if(auto id=cast(Identifier)next){
			auto meaning=id.meaning?id.meaning:context.sc.lookup(id,false,true,Lookup.probing,null);
			static if(is(E==IndexExp)){
				bool call=meaning&&cast(FunTy)typeForDecl(meaning);
				static if(is(E==T)) bool outermost=e is comp;
				else enum outermost=false;
				if(!call&&!context.assignment&&outermost&&meaning&&meaning.isSemError()&&!typeForDecl(meaning)) // (error recovery: an erroneous variable without a type may be a function, e.g., `f` in `f[x]:=f[H(1:𝔹)]`, whose reversed call defines `x`, see `makeDeclaration`)
					call=e.a.freeIdentifiers.any!(x=>!context.sc.lookup(x,false,true,Lookup.probing,null));
				if(call){ // (a call, e.g., `f[x]:=g[y];`, analyzed as `f(x):=g(y);`, which looks up `f` after the right-hand side)
					auto ce=mk!CallExp(e.loc,id,e.a,true,false);
					if(context.constResult) return callSemantic(ce,context.expSem);
					else return callSemantic!isPresemantic(ce,context);
				}
			}
			id.byRef=true;
			id.scope_=context.sc;
			DeadDecl[] failures;
			if(!id.meaning) id.meaning=lookupMeaning(id,Lookup.probingWithCapture,context.sc,false,&failures);
			propErr(next,e);
			if(id.meaning){
				static if(language==silq) if(!id.meaning.typeConstBlocker&&typeConstBlocked(id.meaning,context.sc))
					context.sc.tryUncomputeTypeDependents(id.meaning,id,"assign to"); // (the aggregate is updated, so it has to be split)
				id.meaning=context.sc.split(id.meaning,id);
				if(id.meaning.rename) id.id=id.meaning.rename.id;
				id.type=id.typeFromMeaning;
			}else{
				undefinedIdentifierError(id,failures,context.sc);
				e.e.setSemError();
				e.setSemError();
				comp.setSemError();
				return e;
			}
		}
		if(auto idx=cast(IndexExp)next){
			if(auto r=analyzeAggregate(idx,context.nestConst(null,null))){
				e.e=r;
				propErr(e.e,e);
				return e;
			}
		}
		if(auto sl=cast(SliceExp)next){ // (a component through a slice, e.g., `x[l..r][i]`, which is replaced as the component that it accesses, see `componentThroughSlices`)
			if(auto r=analyzeAggregate(sl,context.nestConst(null,null))){
				e.e=r;
				propErr(e.e,e);
				return e;
			}
		}
		if(next!is e.e) propErr(next,e.e);
		propErr(next,e);
		return null;
	}
	if(auto r=analyzeAggregate(comp,context))
		if(comp.isSemError()||!cast(T)unwrap(r))
			return r;
	static if(is(T==IndexExp)) if(!context.sc.allowsLinear()) return defineLhsSemanticImplCurrentlyUnsupported(comp,context); // (not at the top level, as for a slice, e.g., `y[0]:=4`, which it would not write back; not a reversed call, e.g., `f[x]:=g[y]`, see `analyzeAggregate`)
	auto sc=context.sc;
	void analyzeBound(ref Expression b,string which){ // (as an index: the write-back evaluates it again, see `buildIndexReplacements`)
		auto loc=b.loc;
		b=expressionSemantic(b,context.expSem.nestConst);
		propErr(b,comp);
		if(!b.isSemCompleted()) return;
		if(b.type&&!isSubtype(b.type,ℤt(true))){
			sc.error(format("%s bound should be classical integer, not `%s`",which,b.type),loc);
			explainNumericType(sc,b,NumericType.ℤt);
			comp.setSemError();
		}else if(!b.isQfree()){
			sc.error("bound of slice for component replacement must be `qfree`",b.loc);
			comp.setSemError();
		}else if(auto id=consumes(b)){
			sc.error("bound of slice for component replacement cannot consume variables",b.loc);
			sc.note(format("consumes `%s`",id.meaning?id.meaning:id),id.loc);
			comp.setSemError();
		}
	}
	void analyzePath(Expression e,Expression parent){ // (the indices of the component and of the components that contain it, e.g., `x[i]` for `x[i][j]`, and the bounds of its slice and of the slices through which it is accessed, e.g., `x[l..r]` for `x[l..r][i]`)
		e=unwrap(e);
		if(auto idx=cast(IndexExp)e){
			analyzePath(idx.e,idx);
			idx.a=expressionSemantic(idx.a,context.expSem.nestConst);
			propErr(idx.a,idx);
			propErr(idx.a,comp);
			if(idx.a.isSemCompleted()){
				if(idx.a.type&&!isBasicIndexType(idx.a.type)){
					sc.error(format("index for component replacement must be integer, not `%s`",idx.a.type),idx.a.loc);
					explainNumericType(sc,idx.a,NumericType.ℤt);
					comp.setSemError();
				}else if(!idx.a.isQfree()){
					sc.error("index for component replacement must be `qfree`",idx.a.loc);
					comp.setSemError();
				}else if(auto id=consumes(idx.a)){
					sc.error("index for component replacement cannot consume variables",idx.a.loc); // TODO: support
					sc.note(format("consumes `%s`",id.meaning?id.meaning:id),id.loc);
					comp.setSemError();
				}
			}
			if(idx !is parent) propErr(idx,parent);
		}else if(auto sl=cast(SliceExp)e){
			analyzePath(sl.e,sl);
			analyzeBound(sl.l,"lower");
			analyzeBound(sl.r,"upper");
			if(sl !is parent) propErr(sl,parent);
		}
	}
	analyzePath(comp,comp);
	Expression original=null; // (a component through slices, e.g., `x[l..r][i]`, is replaced as the component that it accesses, `x[l+i]`, see `componentThroughSlices`)
	Expression[] checks; // (the bounds that it checks, which the component does not, are checked before the replacement, see `buildIndexReplacements`)
	if(!comp.byRef&&!comp.isSemError()){
		bool imprecise=false;
		if(auto c=cast(T)componentThroughSlices(comp,&imprecise)){
			if(imprecise||!throughSliceChecks(comp,checks,sc)){ // (e.g., a quantum index of a slice, or a slice of an array)
				sc.error("not supported at this location",comp.loc);
				comp.setSemError();
				return comp;
			}
			original=comp;
			comp=c;
		}
	}
	if(comp.byRef){
		auto result=expressionSemantic(comp,context.expSem);
		static if(!isPresemantic){
			if(result.isSemCompleted()&&context.type){
				assert(!!result.type);
				bool ok=true;
				if(auto id=getIdFromComponent(comp)){
					if(auto nt=updatedType(comp,context.type)){
						if(auto vd=cast(VarDecl)id.meaning){
							if(vd.vtype&&!isEqual(vd.vtype,nt,null)&&sc.rnsymtab.get(vd.getId,null) is vd&&sc.lastUses.get(vd,true)){ // (a new version of the aggregate with the type after the write, e.g., `x[0]:=H(x[0])` for `x:!𝔹×!𝔹`)
								if(auto meaning=sc.consume(vd,id,comp)){ // (the write changes only the component: a `const` block of another component, e.g., of the condition of a quantum `if` that contains the write, allows it, as it allows writes that keep the type, see `checkReplaceable`)
									auto dep=getDependency(id,sc);
									auto var=addVar(meaning.name.id,nt,context.initializer?context.initializer.loc:comp.loc,sc);
									sc.deriveVersion(meaning,var);
									if(nt.isClassical) sc.addDefaultDependency(var);
									else sc.addDependency(var,dep);
									sc.declProps.moveComponentReplacements(meaning,var);
									sc.lastUses.definition(var,comp); // (the enclosing statement defines it again, see `recordArrayDefinitions`)
									id.meaning=var;
									propErr(var,id);
								}
							}else{
								if(nt.isClassical) sc.removeDependency(vd);
								vd.vtype=nt;
								if(nt.isClassical) sc.addDefaultDependency(vd);
							}
							id.type=id.typeFromMeaning;
							ok&=updateComponentTypes(comp);
						}
					}else ok=false;
				}else if(!joinTypes(context.type,result.type)){
					ok=false;
				}
				if(!ok){
					context.sc.error(format("cannot assign `%s` to `%s`",context.type,result.type),result.loc);
					result.setSemForceError();
				}
			}
		}
		return result;
	}
	bool checkReplaceable(E)(E e){
		if(auto id=cast(Identifier)unwrap(e.e)){
			if(id.meaning){
				static if(language==silq)
				auto allowComponentConstBlocks=!id.meaning.isSemError()&&sc.componentConstBlocksAllow(id.meaning,comp,comp.e.loc);
				else enum allowComponentConstBlocks=false;
				auto r=checkAssignable(id.meaning,comp.e.loc,sc,true,allowComponentConstBlocks,true,language==silq?comp:null);
				static if(language==silq)
				if(r){
					if(auto blocking=sc.blockingComponentReplacement(id.meaning)){
						if(!comp.isSemError()){
							sc.error(format("cannot access aggregate `%s` while its components are being replaced",id.meaning.getName),comp.loc);
							sc.note("replaced component is here",blocking.location.loc);
						}
						comp.setSemError();
						r=false;
					}
				}
				static if(language==silq)
				if(r&&(sc.getWithTransBody()||sc.getWithTransTransformation())){
					foreach(vcrepl;sc.versionComponentReplacements(id.meaning)){
						auto crepl=vcrepl[1];
						if(!crepl.write||crepl.write.isSemError()) continue;
						if(guaranteedDisjointAccesses(crepl.write,comp,comp.loc,sc,InType.no)) continue; // (also within the bounds of slices, e.g., `x[0..2][k]` while `x[2]` is borrowed)
						if(!comp.isSemError()) componentOverlapError(crepl.write,comp,sc);
						comp.setSemError();
						r=false;
						break;
					}
				}
				if(!r) id.meaning.setSemForceError();
				return r;
			}
			assert(id.isSemError());
			return true; // TODO: ok?
		}
		if(auto idx2=cast(IndexExp)unwrap(e.e)) return checkReplaceable(idx2);
		if(!e.e.isSemError()){
			context.sc.error("not supported at this location",unwrap(e.e).loc);
			unwrap(e.e).setSemError();
			e.e.setSemError();
		}
		return false;
	}
	auto unknownComponent=erroneousComponent(comp); // (error recovery: e.g., `a[tqx(i)]:=X(a[i])`)
	if(unknownComponent||!checkReplaceable(comp)||comp.isSemError()){ // (e.g., the index is not `qfree`)
		if(unknownComponent) if(auto id=getIdFromComponent(comp)) if(id.meaning) id.meaning.setSemForceError(); // (the replaced component is not known: the right-hand side does not consume a component that is being replaced, e.g., `a[i]`, and it is not checked against the components that are `const` or being replaced)
		comp.setSemError();
		return comp;
	}
	auto name=context.nameIndex(comp,original,checks);
	auto id=mk!Identifier((original?original:comp).loc,name); // TODO: subclass Identifier and give it the original component?
	return defineLhsSemantic!isPresemantic(id,context);
}
}else{ // language!=silq
Expression defineLhsSemanticImpl(IndexExp idx,DefineLhsContext context){
	return defineLhsSemanticImplDefault(idx,context);
}
Expression defineLhsSemanticImpl(SliceExp slc,DefineLhsContext context){
	return defineLhsSemanticImplCurrentlyUnsupported(slc,context);
}
}

Expression defineLhsSemanticImpl(T)(T agg,DefineLhsContext context)if(is(T==TupleExp)||is(T==VectorExp)){ // TODO: do we even keep this for `VectorExp`?
	enum isTuple=is(T==TupleExp);
	enum what=isTuple?"tuple":"vector";
	auto ctype=unfoldTypeVariable(context.type); // (the structure of the value of a type variable)
	auto at=cast(ArrayTy)ctype;
	auto vt=cast(VectorTy)ctype;
	auto tt=!at&&!vt&&ctype?ctype.isTupleTy:null;
	Expression[] es=[];
	if(auto te=cast(TupleExp)context.initializer) es=te.e;
	if(auto ve=cast(VectorExp)context.initializer) es=ve.e;
	bool isBottom=context.type&&isEmpty(context.type);
	foreach(i,ref e;agg.e){
		auto ttype=at?at.next:vt?vt.next:tt&&i<tt.length?tt[i]:isBottom?bottom:null;
		auto ninit=i<es.length?es[i]:null;
		e=defineLhsSemantic!isPresemantic(e,context.nest(context.constResult,ttype,ninit));
		propErr(e,agg);
	}
	static if(isTuple&&!isPresemantic) static if(language==silq) foreach(e;agg.e){ // (a later component can make a new version of the aggregate of an earlier one, e.g., `(x[3],x[k]):=(x[k],x[3])` with `x:!𝔹×!ℕ×!ℕ×!ℕ`, which the second one makes `!ℕ^4`: the earlier one also writes that version)
		if(!cast(IndexExp)e&&!cast(SliceExp)e||!e.byRef||e.isSemError()) continue;
		auto id=getIdFromComponent(e);
		if(!id||!id.meaning) continue;
		auto cur=context.sc.rnsymtab.get(id.meaning.getId,null);
		if(!cur||cur is id.meaning||cast(DeadDecl)cur) continue;
		id.meaning=cur;
		id.type=id.typeFromMeaning;
		updateComponentTypes(e);
		propErr(e,agg);
	}
	static if(!isPresemantic){
		auto sc=context.sc;
		if(context.type){
			if(tt){
				if(agg.e.length!=tt.length){
					if(context.erroneousInitializer) agg.setSemError();
					else specificityErrorOrDefer(sc,text("inconsistent number of ",what," entries for definition: ",agg.e.length," vs. ",tt.length),agg.loc,agg);
				}
			}else if(vt){
				// TODO: technically this violates type refinement
				auto lit=LiteralExp.makeInteger(agg.e.length);
				Expression neq=new NeqExp(lit,vt.num);
				neq=expressionSemantic(neq,context.expSem.nestConst);
				assert(neq.isSemCompleted());
				if(neq.eval()==LiteralExp.makeBoolean(1)){
					if(context.erroneousInitializer) agg.setSemError();
					else specificityErrorOrDefer(sc,text("inconsistent number of ",what," entries for definition: ",agg.e.length," vs. ",vt.num.eval),agg.loc,agg);
				}
			}else if(!at&&!isBottom){
				if(!(context.erroneousInitializer&&cast(UnionTy)ctype)){ // (error recovery: the definition opens a union only if its initializer has no error, see `openUnions`)
					sc.error(format("cannot unpack type `%s` as a %s",context.type,what),agg.loc);
					static if(isTuple) explainUnpacking(agg,context.initializer,context.type,sc);
				}
				agg.setSemError();
			}
		}else{
			if(!sc.inferenceMode) agg.setSemError(); // TODO: ok?
			else markDeferredSpecificityCheck(sc);
		}
		if(isBottom) agg.type=bottom;
		static if(isTuple){
			if(!isBottom&&agg.e.all!(e=>!!e.type))
				agg.type=tupleTy(agg.e.map!(e=>e.type).array);
		}else if(agg.e.all!(e=>!!e.type)){ // (also for `⊥`)
			Expression t=bottom;
			EqualityContext here; // (the entries are at the same point, see `combineTypes`)
			foreach(e;agg.e){
				t=joinTypes(t,e.type,&here);
				if(!t) break;
			}
			if(t) agg.type=vectorTy(t, agg.e.length);
			else if(agg.e.length) agg.type=tupleTy(agg.e.map!(e=>e.type).array);
			else agg.type=vectorTy(bottom, 0);
		}
	}
	return agg;
}
Expression defineLhsSemanticImpl(VectorForExp vfe,DefineLhsContext context){
	return vfe; // handled by `lowerDefine`
}

Expression defineLhsSemanticImpl(TypeAnnotationExp tae,DefineLhsContext context){
	if(isLiftedBuiltIn(tae)) return defineLhsSemanticImplLifted(tae,context);
	auto sc=context.sc;
	static if(!isPresemantic){
		if(context.type){
			if(auto r=resolveWildcards(tae.t,context.type)){
				if(!tae.unresolvedT) tae.unresolvedT=tae.t; // preserve for adjoints
				tae.t=r;
			}
		}
		tae.t = expressionSemantic(tae.t, context.expSem.nestType());
		if(sharedUnrealizable(tae.t)) tae.setSemError(); // (see `sharedUnrealizable`)
		else tae.type = typeSemantic(tae.t, context.sc);
	}
	auto initializer=context.initializer;
	static if(!isPresemantic) if(initializer&&tae.type&&!context.sc.allowsLinear()){ // (the definition is not lowered, so the annotation is applied to the initializer here)
		auto ninit=mk!TypeAnnotationExp(tae.loc,initializer,tae.t,tae.annotationType);
		initializer=expressionSemantic(ninit,context.expSem.nestConst);
		propErr(initializer,tae);
	}
	static if(!isPresemantic) auto ntype=!tae.type&&(tae.t.isSemError()||tae.isSemError())?bottom:tae.type; // (error recovery: as for `⊥`, e.g., for `[a]~xs` in `([a]~xs:_^m)~ys:=e` with an erroneous `m`)
	else auto ntype=tae.type;
	tae.e=defineLhsSemantic!isPresemantic(tae.e,context.nest(context.constResult,ntype,initializer));
	static if(!isPresemantic){
		if(cast(CallExp)unwrap(tae.e)){
			if(context.type&&tae.type&&!tae.e.isSemError()&&context.sc.allowsLinear()){ // (the reversed call gets the annotated type, so the right-hand side must have it, as for a variable, where the definition is lowered, e.g., not the function `foo` for `foo(t):𝔹^2:=foo` with `def foo(x:𝔹)⇒(0,x);`)
				bool ok=initializer?!!explicitConversion(initializer,tae.type,tae.annotationType,statedType(initializer)):!!typeExplicitConversion(context.type,tae.type,tae.annotationType);
				if(!ok){
					final switch(tae.annotationType){
						case TypeAnnotationType.annotation: sc.error(format("type is `%s`, not `%s`",context.type,tae.type),tae.loc); break;
						case TypeAnnotationType.conversion: sc.error(format("cannot convert from type `%s` to `%s`",context.type,tae.type),tae.loc); break;
						case TypeAnnotationType.coercion: sc.error(format("cannot coerce type `%s` to `%s`",context.type,tae.type),tae.loc); break;
						case TypeAnnotationType.punning: sc.error(format("punning type `%s` to `%s` not supported",context.type,tae.type),tae.loc); break;
					}
					tae.e.setSemForceError();
				}
			}
			return tae.e;
		}
		if(auto inner=cast(TypeAnnotationExp)tae.e) if(tae.type&&inner.type&&!tae.isSemError()&&!inner.isSemError()){ // (the value is converted from the type of the outer annotation to the type of the inner one, by the inner annotation or the inverse of the outer one, e.g., not a quantum value for `(l:!𝔹^1):𝔹^1` in a pattern, but `𝔹^n` for `a:uint[n] as 𝔹^n`)
			if(typeExplicitConversion(tae.type,inner.type,inner.annotationType)||typeExplicitConversion(tae.type,inner.type,tae.annotationType)){
				tae.setSemCompleted();
				return tae;
			}
			final switch(inner.annotationType){
				case TypeAnnotationType.annotation: sc.error(format("type is `%s`, not `%s`",tae.type,inner.type),inner.loc); break;
				case TypeAnnotationType.conversion: sc.error(format("cannot convert from type `%s` to `%s`",tae.type,inner.type),inner.loc); break;
				case TypeAnnotationType.coercion: sc.error(format("cannot coerce type `%s` to `%s`",tae.type,inner.type),inner.loc); break;
				case TypeAnnotationType.punning: sc.error(format("punning type `%s` to `%s` not supported",tae.type,inner.type),inner.loc); break;
			}
			inner.setSemForceError();
			tae.setSemError();
			return tae;
		}
		return expressionSemantic(tae,context.expSem);
	}else return tae;
	// TODO: need to do anything else?
}

Expression defineLhsSemanticImpl(CatExp ce,DefineLhsContext context){
	auto sc=context.sc;
	static if(isPresemantic){
		ce.e1=defineLhsSemantic!isPresemantic(ce.e1,context.nest(context.constResult,null,null));
		propErr(ce.e1,ce);
		ce.e2=defineLhsSemantic!isPresemantic(ce.e2,context.nest(context.constResult,null,null));
		propErr(ce.e2,ce);
	}
	auto l1=knownLength(ce.e1,true),l2=knownLength(ce.e2,true);
	static if(!isPresemantic){
		Expression speculativeLength(Expression e){ // TODO: use ce.e.type instead?
			auto ce2=cast(CallExp)e;
			if(!ce2) return null;
			auto snap=sc.getStateSnapshot(true);
			scope(exit) sc.restoreStateSnapshot(snap);
			auto probe=cast(CallExp)ce2.copy();
			if(!probe) return null;
			foreach(id;probe.arg.freeIdentifiers){
				if(id.meaning) continue;
				if(!lookupMeaning(id,Lookup.probing,sc,false,null)) return null;
			}
			auto ncontext=expSemContext(sc,ConstResult.no,InType.no);
			auto fwd=expressionSemantic(probe,ncontext.nestConsumed);
			if(fwd.isSemError()) return null;
			return knownLength(fwd,false);
		}
		if(!l1) l1=speculativeLength(ce.e1);
		if(!l2) l2=speculativeLength(ce.e2);
		Expression ntype1=null,ntype2=null;
		if(!l1&&!l2||!context.type){
			return defineLhsSemanticImplCurrentlyUnsupported(ce,context);
		}
		if(l1){
			l1=expressionSemantic(l1,context.expSem.nestConst);
			propErr(l1,ce);
		}
		if(l2){
			l2=expressionSemantic(l2,context.expSem.nestConst);
			propErr(l2,ce);
		}
		if(context.type&&
		   (!l1||l1.isSemCompleted()&&isSubtype(l1.type,ℕt(true)))&&
		   (!l2||l2.isSemCompleted()&&isSubtype(l2.type,ℕt(true)))
		){
			auto rtype=unfoldTypeVariables(context.type); // (the structure of the value of a type variable, e.g., `!ℕ[]` for `V` after `V:=!ℕ[]`)
			if(auto vt=cast(VectorTy)rtype){
				if(l1){
					if(!l2){
						auto sub=mk!NSubExp(l1.loc,vt.num,l1);
						sub.type=ℕt(true);
						sub.setSemCompleted();
						ntype2=vectorTy(vt.next,sub.eval());
					}
					ntype1=vectorTy(vt.next,l1.eval());
				}
				if(l2){
					if(!l1){
						auto sub=mk!NSubExp(l2.loc,vt.num,l2);
						sub.type=ℕt(true);
						sub.setSemCompleted();
						ntype1=vectorTy(vt.next,sub.eval());
					}
					ntype2=vectorTy(vt.next,l2.eval());
				}
			}else if(auto at=cast(ArrayTy)rtype){
				ntype1=ntype2=rtype;
				if(l1) ntype1=vectorTy(at.next,l1.eval());
				if(l2) ntype2=vectorTy(at.next,l2.eval());
			}else if(auto tt=rtype.isTupleTy){
				size_t mid;
				bool ok=false;
				if(!ok&&l1){
					if(auto x=l1.asIntegerConstant(true)){
						ok=true;
						try mid=min(x.get.to!size_t,tt.length);
						catch(Exception) ok=false;
					}
				}
				if(!ok&&l2){
					if(auto x=l2.asIntegerConstant(true)){
						ok=true;
						try mid=tt.length-min(x.get.to!size_t,tt.length);
						catch(Exception) ok=false;
					}
				}
				if(ok){
					assert(mid<=tt.length);
					ntype1=tt[0..mid];
					ntype2=tt[mid..tt.length];
				}else if(l1||l2){
					EqualityContext here; // (the components are at the same point, see `combineTypes`)
					if(auto elemTy=combineComponents(tt,bottom,false,&here)){
						if(l1) ntype1=vectorTy(elemTy,l1);
						if(l2) ntype2=vectorTy(elemTy,l2);
					}
				}
			}else if(isEmpty(rtype)) ntype1=ntype2=bottom; // (as for a tuple)
		}else if(l1&&l1.isSemError()||l2&&l2.isSemError()) ntype1=ntype2=bottom; // (error recovery: as for `⊥`, e.g., for `_` in `(x:_^n)~y:=z` with an erroneous `n`)
		//imported!"util.io".writeln("!! ",ce," ",ntype1," ",ntype2," ",l1," ",l2," ",context.type);
	}else auto ntype1=null,ntype2=null;
	Expression ninit1=null,ninit2=null;
	if(context.initializer&&context.initializer.isSemCompleted()){
		assert(!!context.initializer.type);
		bool isTupleExp=false,isVectorExp=false;
		Expression[] es;
		if(auto te=cast(TupleExp)context.initializer){
			es=te.e;
			isTupleExp=true;
		}
		if(auto ve=cast(VectorExp)context.initializer){
			es=ve.e;
			isVectorExp=true;
		}
		if(isTupleExp||isVectorExp){
			bool ok=false,known=false;
			size_t mid;
			if(!known&&l1){
				if(auto x=l1.asIntegerConstant(true)){
					known=true;
					if(0<=x.get&&x.get<=es.length){
						ok=true;
						mid=x.get.to!size_t;
					}
				}
			}
			if(!known&&l2){
				if(auto x=l2.asIntegerConstant(true)){
					known=true;
					if(0<=x.get&&x.get<=es.length){
						ok=true;
						mid=es.length-x.get.to!size_t;
					}
				}
			}
			static if(!isPresemantic) if(known&&!ok&&cast(TopScope)context.sc){
				context.sc.error(format("split does not fit global constant initializer of length %s",es.length),ce.loc);
				ce.setSemError();
			}
			if(ok){
				ninit1=expressionSemantic(isTupleExp?new TupleExp(es[0..mid]):new VectorExp(es[0..mid]),context.expSem);
				ninit2=expressionSemantic(isTupleExp?new TupleExp(es[mid..$]):new VectorExp(es[mid..$]),context.expSem);
			}
		}
	}
	auto ncontext1=context.nest(context.constResult,ntype1,ninit1);
	auto ncontext2=context.nest(context.constResult,ntype2,ninit2);
	ce.e1=defineLhsSemantic!isPresemantic(ce.e1,ncontext1);
	propErr(ce.e1,ce);
	ce.e2=defineLhsSemantic!isPresemantic(ce.e2,ncontext2);
	propErr(ce.e2,ce);
	static if(!isPresemantic){
		ce.type=ce.e1.type&&ce.e2.type?concatType(ce.e1.type,ce.e2.type):null;
		if(!ce.type){
			if(ce.e1.type&&ce.e2.type){
				sc.error(format("incompatible types `%s` and `%s` for ~",ce.e1.type,ce.e2.type),ce.loc);
				ce.setSemError();
			}
		}else if(context.type&&!isSubtype(context.type,ce.type)){
			if(!mayOverlap(context.type,ce.type)){ // TODO: ok?
				sc.error(format("incompatible types for split: `%s` vs `%s`",ce.type,context.type),ce.loc);
				ce.setSemError();
			}else foreach(i,e;[ce.e1,ce.e2]){ // (parts are converted to the types of the defined locations)
				auto ntype=i?ntype2:ntype1,u=unwrap(e);
				if(!ntype||!e.type||!(cast(Identifier)u||cast(IndexExp)u||cast(SliceExp)u)) continue;
				if(!typeExplicitConversion(ntype,e.type,TypeAnnotationType.coercion)){
					sc.error(format("incompatible types for split: `%s` vs `%s`",e.type,ntype),e.loc);
					ce.setSemError();
				}
			}
		}
	}
	return ce;
}

Expression defineLhsSemanticImpl(WildcardExp e,DefineLhsContext context){
	e.type=context.type;
	static if(!isPresemantic){
		if(e.type) e.setSemCompleted();
		else if(!context.sc.inferenceMode) e.setSemError();
		else markDeferredSpecificityCheck(context.sc);
	}
	return e;
}

alias liftedLhsKinds=AliasSeq!(
	AssertExp,LiteralExp,OpenExp,UPlusExp,UMinusExp,UNotExp,UBitNotExp,
	AddExp,SubExp,NSubExp,MulExp,DivExp,IDivExp,ModExp,PowExp,BitOrExp,BitXorExp,BitAndExp,
	AndThenExp,OrElseExp,OrExp,XorExp,AndExp,LtExp,LeExp,GtExp,GeExp,EqExp,NeqExp
);
Expression defineLhsSemanticImpl(T)(T e,DefineLhsContext context)if(isOneOf!(T,liftedLhsKinds)){
	return defineLhsSemanticImplLifted(e,context);
}
alias unsupportedLhsKinds=AliasSeq!( // (the other kinds that are not dispatched, e.g., `CompoundExp`, are unsupported by default)
	CommaExp,TypeofExp,BinaryExp!(Tok!"×"),BinaryExp!(Tok!"→"),
	ClassicalTy,TupleTy,ArrayTy,VectorTy,ProductTy,VariadicTy,UnionTy,TypeTy,QNumericTy,BottomTy,NumericTy,StringTy
);
Expression defineLhsSemanticImpl(T)(T e,DefineLhsContext context)if(isOneOf!(T,unsupportedLhsKinds)){
	return defineLhsSemanticImplDefault(e,context);
}

Expression defineLhsSemanticImplLifted(Expression e,DefineLhsContext context){ // (also a slice, e.g., `dup(r[0..2]):=s` in the inverse of `with{ s:=r[0..2]; }do{ … }` for a classical `r`, which forgets `s` with its value, as for an index; not a slice that is replaced, see `defineLhsSemanticImpl(SliceExp)`)
	auto result=expressionSemantic(e,context.expSem);
	static if(!isPresemantic){
		if(context.type&&result.type){
			if(!joinTypes(context.type,result.type)){ // TODO: generate coerce expression instead?
				context.sc.error(format("`lifted` expression of type `%s` incompatible with right-hand side type `%s`",result.type,context.type),result.loc);
				result.setSemForceError();
			}
		}
	}
	return result;
}

Expression defineLhsSemanticImplCurrentlyUnsupported(Expression e,DefineLhsContext context){
	auto sc=context.sc;
	if(context.type&&context.type==bottom){
		auto lit=LiteralExp.makeBoolean(false);
		lit.loc=e.loc;
		auto r=mk!AssertExp(e.loc,lit); // TODO: detect and error out if this makes it past type checking?
		return defineLhsSemantic!isPresemantic(r,context);
	}
	if(!e.isSemError()){
		sc.error("currently not supported as definition left-hand side",e.loc);
		e.setSemError();
	}
	return e;
}
Expression defineLhsSemanticImplUnsupported(Expression e,DefineLhsContext context){
	auto sc=context.sc;
	if(!e.isSemError()){
		sc.error("not supported as definition left-hand side",e.loc);
		if(e.isSemFinal()){ // e.g. a type, which may be shared
			auto r=mk!ErrorExp(e.loc);
			e=r;
		}
		e.setSemError();
	}
	return e;
}

Expression defineLhsSemanticImplDefault(Expression e,DefineLhsContext context){
	return defineLhsSemanticImplUnsupported(e,context);
}

}

alias defineLhsSemanticImpl(bool isPresemantic)=defineLhsSemanticImpls!isPresemantic.defineLhsSemanticImpl;
alias defineLhsSemanticImplLifted(bool isPresemantic)=defineLhsSemanticImpls!isPresemantic.defineLhsSemanticImplLifted;
alias defineLhsSemanticImplDefault(bool isPresemantic)=defineLhsSemanticImpls!isPresemantic.defineLhsSemanticImplDefault;


Expression defineLhsSemantic(bool isPresemantic=false)(Expression lhs,DefineLhsContext context){
	if(lhs.implicitDup) return defineLhsSemanticImplLifted!isPresemantic(lhs,context);
	Expression r;
	static if(!isPresemantic) scope(success){
		assert(!!r);
		if(!r.isSemError()){
			r.constLookup=context.constResult!=ConstResult.no;
			if(r.type) r.setSemCompleted();
		}
	}
	if(context.constResult) return r=expressionSemantic(lhs,context.expSem);
	return r=dispatchExp!(defineLhsSemanticImpl!isPresemantic,defineLhsSemanticImplDefault!isPresemantic,true)(lhs,context);
}

Expression defineLhsPresemantic(Expression lhs,DefineLhsContext context){
	return defineLhsSemantic!true(lhs,context);
}

void recordIndexConstUses(Expression index,ref Expression parent,Scope sc){ // (`index` is evaluated again at `parent`)
	foreach(id;index.freeIdentifiers){
		if(!id.meaning||!id.constLookup) continue;
		auto use=id;
		if(id.scope_ !is sc){ // (e.g., within a branch of an `if` expression: a use of the version in `sc`)
			auto decl=id.meaning;
			while(decl.splitFrom&&!(decl.scope_&&sc.isNestedIn(decl.scope_))) decl=decl.splitFrom;
			if(!decl.scope_||!sc.isNestedIn(decl.scope_)) continue;
			use=new Identifier(decl.getId);
			use.loc=id.loc;
			use.scope_=sc;
			use.meaning=decl;
			use.constLookup=true;
			use.byRef=true;
			use.type=use.typeFromMeaning;
			if(!use.type) continue;
			use.setSemCompleted();
		}
		sc.lastUses.constUse(use,parent,true,false);
	}
}

static if(language==silq)
Conversion[] componentwiseDefinition(DefineExp be,out UnionPackConversion pack){ // (the conversions of the components of a tuple of values with a type annotation that converts them on their own, also into a union that the definition of a tuple of variables from it opens, e.g., `(x,y):=(x,y):⋃[n:!ℕ]. 𝔹^n×𝔹^n`: the code generator defines each variable from its own value, see `ast.conversion.componentConversions`; null otherwise)
	auto ltpl=cast(TupleExp)be.e1,tae=cast(TypeAnnotationExp)be.e2;
	if(!ltpl||!tae) return null;
	auto rtpl=cast(TupleExp)tae.e;
	if(!rtpl||rtpl.length!=ltpl.length||!rtpl.type||!tae.type||isEmpty(rtpl.type)||isEmpty(tae.type)) return null;
	auto conv=typeExplicitConversion!true(rtpl.type,tae.type,tae.annotationType,statedType(rtpl));
	if(!conv) return null;
	auto r=componentConversions(conv,rtpl.length,pack);
	if(!r||(pack?be.witnesses.length!=1||be.opened.length!=2:!!be.witnesses.length)) return null;
	auto member=(pack?be.opened[1]:tae.type).isTupleTy(); // (the member that the definition opens)
	if(!member||member.length!=rtpl.length) return null;
	return r;
}

static if(language==silq)
Expression swapSemantic(DefineExp be,Scope sc){
	bool isSwap=false;
	auto tpl1=cast(TupleExp)unwrap(be.e1);
	auto tpl2=cast(TupleExp)unwrap(be.e2);
	if(!tpl1||!tpl2) return null;
	if(tpl1.length!=2||tpl2.length!=2) return null;
	IndexExp[2] idx1=[cast(IndexExp)tpl1.e[0],cast(IndexExp)tpl1.e[1]];
	IndexExp[2] idx2=[cast(IndexExp)tpl2.e[0],cast(IndexExp)tpl2.e[1]];
	if(!idx1[0]||!idx1[1]||!idx2[0]||!idx2[1]) return null;
	if(!getIdFromIndex(idx1[0])||!getIdFromIndex(idx1[1])||!getIdFromIndex(idx2[0])||!getIdFromIndex(idx2[1]))
		return null;
	auto preState=sc.getStateSnapshot(true);
	foreach(i;0..2){
		if(!guaranteedSameLocations(idx2[$-1-i],idx1[i],be.loc,sc,InType.no)){ // (analyzes the index on the right first, as it is evaluated first)
			sc.restoreStateSnapshot(preState);
			return null;
		}
	}
	if(guaranteedDifferentLocations(idx2[0],idx2[1],be.loc,sc,InType.no)){
		sc.restoreStateSnapshot(preState);
		return null;
	}
	be.isSwap=true;
	foreach(idx;chain(idx1[],idx2[])) setDefLhsByRef(idx);
	auto econtext=expSemContext(sc,ConstResult.no,InType.no);
	auto id=getIdFromIndex(idx2[0]);
	assert(!!id&&id.byRef);
	id.meaning=lookupMeaning(id,Lookup.probingWithCapture,sc,false,null);
	if(id.meaning&&!id.meaning.isSemError()&&!checkAssignable(id.meaning,idx1[0].e.loc,sc,true,false,true)) id.setSemForceError(); // (as for other definitions of components)
	if(id.meaning) id.meaning=sc.split(id.meaning,id);
	propErr(id,be.e2);
	be.e2=expressionSemantic(be.e2,econtext);
	propErr(be.e2,be);
	if(!be.isSemError()&&idx2[].any!((idx){
		bool anyQuantum=false;
		for(auto idx2=idx;idx2;idx2=cast(IndexExp)idx2.e)
			anyQuantum|=!idx2.a.type.isClassical();
		return anyQuantum;
	})){
		void updateTypes(IndexExp cidx,Expression e,bool isFirst){ // promote aggregate to quantum for quantum swaps
			if(auto cid=cast(Identifier)e){
				if(isFirst){
					assert(cidx is idx2[0]);
					if(cid.meaning && cid.type){
						if(auto type=getQuantumElements(cid.type)){
							cid.meaning=sc.consume(cid.meaning,cid);
							auto dep=getDependency(cid,sc);
							auto var=addVar(cid.meaning.name.id,type,cidx.loc,sc);
							sc.deriveVersion(cid.meaning,var);
							sc.addDependency(var,dep);
							var.scope_=sc;
							sc.lastUses.definition(var,be);
							idx2[0].replacements~=AAssignExp.Replacement(cid.meaning,var);
							auto prev=cid.meaning;
							cid.meaning=var;
							propErr(var,cid);
							cid.type=cid.typeFromMeaning;
							assert(cid.type||cid.isSemError());
						}
					}
				}else{
					foreach(repl;idx2[0].replacements){
						if(cid.meaning is repl.previous) {
							cid.meaning=repl.new_;
							propErr(cid.meaning,cid);
							cid.type=cid.typeFromMeaning;
						}
						assert(cid.type||cid.isSemError());
					}
				}
				return;
			}
			if(auto idx=cast(IndexExp)e){
				updateTypes(cidx,idx.e,isFirst);
				if(idx.e.type&&idx.a.type){
					idx.type=checkIndex(idx.e.type,idx.a,idx,idx.isSemError?null:sc);
					if(!idx.type) idx.setSemForceError();
				}
				return;
			}
		}
		foreach(i,idx;enumerate(idx2[])) updateTypes(idx,idx,i==0);
	}
	if(!be.isSemError()){
		ArrayConsumer consumer;
		consumer.recordReplacementsInto(&be.replacements);
		//imported!"util.io".writeln("!!! ",idx2[0]," ",idx2[0].sstate);
		swappedComponents=idx2[].map!(x=>cast(Expression)x).array;
		scope(exit) swappedComponents=null;
		consumer.consumeArray(idx2[0].copy(),econtext);
		consumer.redefineArrays(be,sc);
		if(consumer.failed) be.setSemForceError();
	}
	be.e1=defineLhsSemantic(be.e1,DefineLhsContext(econtext,be.e2.isSemError(),false,be.e2.type,be.e2));
	propErr(be.e1,be);
	if(!be.isSemError()){ // (the aggregate depends on the indices, e.g., `x` on `i` and `j` after `(x[i],x[j]):=(x[j],x[i]);`, as for the components that other definitions write, see `getIndexDependency` in `defineSemantic`)
		auto dep=Dependency(false);
		auto sources=DefinitionSources.empty;
		foreach(idx;idx2[]) for(auto cidx=idx;cidx;cidx=cast(IndexExp)unwrap(cidx.e)){
			dep.joinWith(getDependency(cidx.a,sc));
			sources.join(getDependencySources(cidx.a,sc));
		}
		foreach(repl;be.replacements){
			auto var=repl.new_;
			if(!var||!sc.dependencyTracked(var)) continue;
			auto type=typeForDecl(var);
			if(!type||type.isClassical()) continue;
			sc.addDependencies([q(var,dep.dup)],true);
			var.definitionSources.join(sources);
		}
	}
	be.type=unit;
	be.setSemCompleted();
	if(!be.isSemCompleted) return be;
	auto ce=new CompoundExp([be]);
	ce.loc=be.loc;
	ce.type=be.type;
	ce.setSemCompleted();
	Expression parent=ce;
	sc.resetConst(parent,true,false);
	assert(parent is ce);
	auto cid=getIdFromIndex(idx1[0]);
	assert(cid&&cid.meaning);
	sc.lastUses.definition(cid.meaning,ce);
	foreach(idx;idx1){
		recordIndexConstUses(idx.a,parent,sc);
		assert(parent is ce);
	}
	return ce;
}

bool prepareIndexReplacements(ref Expression lhs,Scope sc,ref StmFlags flags,ref CompoundExp[] prologues,ref CompoundExp[] epilogues,Location loc,bool assignment){
	auto econtext=expSemContext(sc,ConstResult.no,InType.no);
	auto dcontext=defineLhsContext(econtext,false,assignment,null,null);
	auto creplsCtx=sc.moveLocalComponentReplacements(); // TODO: get rid of this
	lhs=defineLhsPresemantic(lhs,dcontext);
	//writeln("{",indicesToReplace.map!(x=>text(x[0]?x[0].toString:"null",",",x[1],",",x[2]?x[2].toString():"null")).join(";"),"}");
	auto creplss=sc.localComponentReplacementsByDecl();
	if(!creplss.length){
		sc.restoreLocalComponentReplacements(creplsCtx); // TODO: get rid of this
		return false;
	}
	if(astopt.splitComponents)
		creplss=unnestComponentReplacements(creplss,loc,sc);
	return buildIndexReplacements(creplss,sc,flags,prologues,epilogues,loc);
}
void abandonIndexReplacements(Scope sc,bool unknownValues){ // (error recovery: the replaced components are not written back, so the aggregates are erroneous where their values are not known, e.g., `xs` after `xs[0]:=app0(tqx(xs[0]))`, whose type is not known either)
	if(unknownValues) foreach(decl;sc.declProps.withReplacements()) decl.setSemForceError();
	sc.resetLocalComponentReplacements();
}

void abandonWithTransReplacements(Scope sc,CompoundExp[] prologues){ // (error recovery: a `with` statement with an error does not write the components that its transformation borrows back: they and the aggregates are erroneous after it, and not reported as unconsumed, e.g., for `with { t:=q[0]; } do { with { u:=q[0]; } do { } }`)
	abandonIndexReplacements(sc,true);
	foreach(prologue;prologues) foreach(s;prologue.s) if(auto de=cast(DefineExp)s) if(auto id=cast(Identifier)unwrap(de.e1)){
		auto d=sc.rnsymtab.get(id.meaning?id.meaning.getId:id.id,null);
		if(!d||cast(DeadDecl)d) continue;
		d.setSemForceError();
		sc.symtabRemove(d);
	}
}

void replacePromotedMeanings(Expression e,ref MapX!(Declaration,Declaration) replacements,Scope sc){
	if(auto id=cast(Identifier)e){
		if(!id.meaning) return; // (e.g., an unnested component replacement is analyzed when it is written back)
		auto prev=id.meaning;
		auto new_=replacements.get(prev,prev);
		id.meaning=new_;
		propErr(new_,id.meaning);
		id.type=id.typeFromMeaning;
		assert(id.type||id.isSemError());
		return;
	}
	if(auto idx=cast(IndexExp)e){
		if(auto rid=getIdFromIndex(idx)) if(!rid.meaning) return;
		replacePromotedMeanings(idx.e,replacements,sc);
		propErr(idx.e,e);
		propErr(idx.a,e);
		if(idx.e.type&&idx.a.type)
			idx.type=checkIndex(idx.e.type,idx.a,idx,idx.isSemError?null:sc);
		if(!idx.type) idx.setSemError();
		assert(idx.type||idx.isSemError());
		return;
	}
	if(auto sl=cast(SliceExp)e){
		if(auto rid=getIdFromComponent(sl)) if(!rid.meaning) return;
		replacePromotedMeanings(sl.e,replacements,sc);
		propErr(sl.e,e);
		sl.type=sliceType(sl.e.type,sl);
		if(!sl.type) sl.setSemError();
		return;
	}
	if(auto le=cast(LetExp)e){
		if(auto lef=le.isForward(true)){
			replacePromotedMeanings(lef,replacements,sc);
			propErr(lef,le);
			le.type=lef.type;
			assert(le.type||le.isSemError());
		}
		return;
	}
}

MapX!(Declaration,Declaration) promoteQuantumReadAggregates(Expression[] reads,CompoundExp prologue,Scope sc){ // promote aggregate to quantum for by-ref quantum reads
	MapX!(Declaration,Declaration) replacements;
	static Expression forwarded(Expression e){ // (e.g., nested again by the analysis of a copy, for a component of type `⊥`)
		for(auto le=cast(LetExp)e;le;le=cast(LetExp)e){
			auto lef=le.isForward(true);
			if(!lef) break;
			e=lef;
		}
		return e;
	}
	static Expression aggregate(Expression e){ // (the aggregate of a component: also of an annotated one, e.g., `(bits:(𝔹^n)^4)[anc]`, as for `getIdFromComponent`)
		for(;;){
			if(auto tae=cast(TypeAnnotationExp)e) e=tae.e;
			else{
				auto f=forwarded(e);
				if(f is e) return e;
				e=f;
			}
		}
	}
	static Expression component(Expression read){
		auto de=cast(DefineExp)read;
		assert(!!de);
		return forwarded(de.e2);
	}
	static Expression promotedType(Expression comp,VarDecl prev,bool first){ // (the type to which a read of the component `comp` promotes its aggregate, whose current version is `prev`, if any)
		auto idx=cast(IndexExp)comp,sl=cast(SliceExp)comp;
		if(!idx&&!sl||!comp.byRef||!comp.type||!prev||!prev.vtype) return null;
		bool anyQuantum=false,quantumTuple=false; // (a tuple that a quantum index selects from is promoted to a vector, e.g., `𝔹×𝔹` to `𝔹^2`, also for a slice of a component, e.g., `x[i][l..r]`)
		for(auto idx2=idx?idx:cast(IndexExp)aggregate(sl.e);idx2;idx2=cast(IndexExp)aggregate(idx2.e)){
			if(!idx2.a.type||idx2.a.type.isClassical()) continue;
			anyQuantum=true;
			quantumTuple|=!!cast(TupleTy)idx2.e.type;
		}
		bool quantumPromotion=anyQuantum&&(!prev.vtype.isQuantum||quantumTuple);
		bool dynamicSlice=sl&&(!sl.l.eval().asIntegerConstant()||!sl.r.eval().asIntegerConstant()); // (a tuple that a slice with bounds that are not constants is moved out of is promoted to a vector, as the write-back of the slice's own type would, e.g., `𝔹×!𝔹×𝔹` to `𝔹^3` for `t[0..k]` and `(𝔹×!𝔹)×(!𝔹×𝔹)` to `(𝔹^2)^2` for `t[i][0..k]`, see `updatedSliceType`)
		if(!quantumPromotion&&!dynamicSlice) return null;
		auto type=updatedType(comp,comp.type,first?null:prev.vtype);
		assert(type||!quantumPromotion||sl); // (for a slice, the write-back reports a value that does not fit, see `updatedSliceType`)
		if(type&&(quantumPromotion&&first||!isEqual(prev.vtype,type,null))) return type;
		return null;
	}
	auto present=reads.filter!(read=>!!read).array;
	bool promotes(Expression read){
		auto comp=component(read);
		auto cid=getIdFromComponent(comp);
		return cid&&cid.meaning&&promotedType(comp,cast(VarDecl)cid.meaning,true);
	}
	auto ordered=present.filter!(read=>!promotes(read)).array~present.filter!promotes.array; // (the reads that promote the aggregate last, so that the promotion does not change the types of the others, e.g., of `x[j][1]` for `(x[i][0],x[j][1]):=…` with `x:(!𝔹^2)^2` and a quantum `i`, which promotes `x` to `(𝔹^2)^2`: the components are disjoint, so the order of the reads does not matter otherwise)
	if(equal!"a is b"(prologue.s,present)) prologue.s=ordered;
	else ordered=present;
	foreach(read;ordered){
		auto de=cast(DefineExp)read;
		auto comp=component(read);
		auto idx=cast(IndexExp)comp;
		if(!idx&&!cast(SliceExp)comp||!comp.byRef){
			sc.error("component is already being replaced",de.loc);
			de.setSemForceError();
			prologue.setSemForceError();
			continue;
		}
		auto sl=cast(SliceExp)comp;
		if(auto cid=getIdFromComponent(comp)){
			auto prev=cid.meaning?cast(VarDecl)replacements.get(cid.meaning,cid.meaning):null;
			if(auto type=promotedType(comp,prev,prev is cid.meaning)){
				if(cast(Parameter)prev&&!checkNonConstDecl("consume",prev,comp.loc,sc,true)){ // (e.g., `v` for `with { t:=v[a]; } do { … }` with a quantum index `a` of a classical `const` parameter `v`)
					de.setSemForceError();
					prologue.setSemForceError();
					continue;
				}
				if(auto meaning=sc.consume(prev,cid,comp)){
					assert(meaning is prev);
					auto dep=getDependency(cid,sc);
					auto var=addVar(meaning.name.id,type,comp.loc,sc);
					var.promotedFrom=meaning;
					sc.deriveVersion(meaning,var);
					sc.addDependency(var,dep);
					if(idx) idx.replacements~=AAssignExp.Replacement(meaning,var);
					else sl.replacements~=AAssignExp.Replacement(meaning,var);
					replacements[cid.meaning]=var;
					sc.declProps.moveComponentReplacements(meaning,var);
					sc.lastUses.definition(var,de);
				}
			}
		}
		if(replacements.length){
			replacePromotedMeanings(de.e2,replacements,sc);
			if(!de.isSemError()&&de.e1.type&&de.e2.type&&!isEqual(de.e1.type,de.e2.type,null)){ // TODO (the promotion by an earlier read changes the type of this one, which then promotes as well, see above)
				sc.error("replacement of components whose reads promote the aggregate differently not supported yet",de.loc);
				de.setSemForceError();
				prologue.setSemForceError();
			}
		}
	}
	if(replacements.length) sc.clearConsumed(); // (as after the reads, which are statements: e.g., the transformation of a `with` statement is analyzed in a nested scope, which would keep the dependency of the consumed version)
	return replacements;
}

bool buildIndexReplacements(Scope.DeclProp.ComponentReplacement[][] creplss,Scope sc,ref StmFlags flags,ref CompoundExp[] prologues,ref CompoundExp[] epilogues,Location loc){
	foreach(crepls;creplss){
		assert(crepls.length);
		auto reads=new Expression[](crepls.length); // (null for components without a write)
		foreach(i,ref crepl;crepls){
			if(!crepl.write) continue;
			auto id=temporaryIdentifier(crepl.name,loc);
			id.byRef=true;
			auto idx=crepl.write.copy();
			idx.loc=crepl.write.loc;
			auto read=mk!(BinaryExp!(Tok!":="))(crepl.write.loc,id,moveExp(idx));
			reads[i]=read;
		}
		Expression[] checks; // (the bounds of the slices through which the components are accessed, see `throughSliceChecks`)
		foreach(ref crepl;crepls) foreach(c;crepl.checks) checks~=mk!AssertExp(c.loc,c.copy());
		auto creplsCtx2=sc.moveLocalComponentReplacements(); // TODO: get rid of this
		CompoundExp boundsChecks=null;
		if(checks.length){
			boundsChecks=statementSemanticImpl(mk!CompoundExp(loc,checks),sc,flags,resetConst:false);
			if(!boundsChecks.isSemError()) boundsChecks.setSemCompleted();
		}
		auto prologue=mk!CompoundExp(loc,reads.filter!(read=>!!read).array);
		prologue=statementSemanticImpl(prologue,sc,flags,resetConst:false);
		static if(language==silq) prologue.boundsChecks=boundsChecks;
		if(boundsChecks) propErr(boundsChecks,prologue);
		if(prologue.isSemError()){
			foreach(i,ref crepl;crepls){
				if(reads[i]) propErr(reads[i],crepl.write);
			}
		}else prologue.setSemCompleted();
		prologues~=prologue;
		sc.restoreLocalComponentReplacements(creplsCtx2); // TODO: get rid of this
		prologue.loc=loc;
		if(prologue.isSemCompleted()){
			auto replacements=promoteQuantumReadAggregates(reads,prologue,sc);
			if(replacements.length){
				foreach(crepl;crepls){
					replacePromotedMeanings(crepl.write,replacements,sc);
					replacePromotedMeanings(crepl.read,replacements,sc);
				}
			}
			static if(language==silq) foreach(ref crepl;crepls){
				if(!crepl.write||crepl.write.isSemError()) continue;
				if(auto cid=getIdFromComponent(crepl.write)) if(cid.meaning) sc.replacesComponents(dependencyDecl(cid,sc),cid.meaning,cid);
			}
		}
		Expression[] writes;
		foreach_reverse(i,ref crepl;crepls){
			if(!crepl.write) continue;
			auto id=mk!Identifier(loc,crepl.name);
			id.byRef=true;
			auto idx=crepl.write.copy();
			propErr(reads[i],idx);
			idx.loc=crepl.write.loc;
			idx.byRef=true;
			auto write=new BinaryExp!(Tok!":=")(moveExp(idx),id);
			write.loc=crepl.write.loc;
			writes~=write;
		}
		auto epilogue=mk!CompoundExp(loc,writes);
		epilogues~=epilogue;
	}
	return true;
}

static if(language==silq){
void useCurrentVersion(Identifier id,Scope sc){ // of an aggregate whose components are replaced (e.g., after a split and a merge of it, or after a write of another of its components)
	if(!id.meaning) return;
	auto current=sc.peekSymtab(id.meaning.getId,true);
	if(!current||current is id.meaning||cast(DeadDecl)current||current.name.id!=id.meaning.name.id) return;
	id.meaning=current;
	id.type=id.typeFromMeaning;
}
void refreshWithTransReplMeanings(Expression e,Scope sc){
	if(auto id=cast(Identifier)e){
		id.meaning=sc.updateDecl(id.meaning);
		id.type=id.typeFromMeaning;
		return;
	}
	if(auto idx=cast(IndexExp)e){
		refreshWithTransReplMeanings(idx.e,sc);
		refreshWithTransReplMeanings(idx.a,sc);
		return;
	}
	if(auto sl=cast(SliceExp)e){ // (as for an index)
		refreshWithTransReplMeanings(sl.e,sc);
		refreshWithTransReplMeanings(sl.l,sc);
		refreshWithTransReplMeanings(sl.r,sc);
		return;
	}
	if(cast(AddExp)e) foreach(c;e.components) if(!cast(Identifier)c||(cast(Identifier)c).meaning) refreshWithTransReplMeanings(c,sc); // (e.g., an index through slices, see `componentThroughSlices`)
}
Scope.DeclProp.ComponentReplacement[][] groupWithTransReplacements(Scope.DeclProp.ComponentReplacement[] crepls){
	Declaration[] decls;
	Scope.DeclProp.ComponentReplacement[][] r;
	foreach(crepl;crepls){
		if(!crepl.write) continue;
		auto decl=getIdFromComponent(crepl.write).meaning;
		auto i=decls.countUntil(decl);
		if(i<0){
			decls~=decl;
			r~=[crepl];
		}else r[i]~=crepl;
	}
	auto sorted=zip(decls,r).array.sort!"a[0].getName<b[0].getName";
	return sorted.map!"a[1]".array;
}
struct ConvertedAggregateBlock{
	Declaration aggregate;
	IndexExp convertedWrite;
	Id name;
}
ConvertedAggregateBlock[] convertedAggregateBlocks(Scope sc){
	// a variable is being replaced as a whole while components of a temporary converted copy of it are being replaced
	// (e.g., `with{ x:=(t as T)[i]; }do C` becomes `with{ c:=t as T; x:=c[i]; }do C`, `t` cannot be accessed in `C`)
	ConvertedAggregateBlock[] r;
	foreach(crepl;sc.localComponentReplacements()){
		if(!crepl.write) continue;
		auto id=getIdFromComponent(crepl.write);
		auto var=id&&id.meaning?cast(VarDecl)id.meaning.canonicalSource:null;
		if(!var||!var.isTemporary) continue;
		auto e=var.initializer;
		bool converts=false;
		for(auto tae=cast(TypeAnnotationExp)e;tae;tae=cast(TypeAnnotationExp)e){
			converts|=tae.annotationType!=TypeAnnotationType.annotation;
			e=tae.e;
		}
		auto aggregate=cast(Identifier)e;
		if(!converts||!aggregate||!aggregate.meaning) continue;
		if(auto iw=cast(IndexExp)crepl.write) r~=ConvertedAggregateBlock(sc.updateDecl(aggregate.meaning),iw,crepl.name); // (not a slice, which a `with` transformation does not replace)
	}
	return r;
}
Declaration accessRoot(Declaration decl){ // (the declaration a variable access refers to, up to splits, merges and promotions)
	for(;;){
		decl=decl.canonicalSource;
		if(!decl.promotedFrom) return decl;
		decl=decl.promotedFrom;
	}
}
void blockConvertedAggregates(Scope sc,ConvertedAggregateBlock[] blocks){
	foreach(block;blocks)
		sc.blockConvertedAggregate(block.aggregate,block.convertedWrite,block.name);
}
bool prepareWithTransReplacements(WithExp with_,size_t leadingCopies,Scope sc,ref StmFlags flags,ref CompoundExp[] prologues,ref CompoundExp[] epilogues,ref Expression[] unsupported,ref bool restructured){
	if(with_.isIndices||mayReturn(with_.trans)) return false; // (a `return` in the transformation is an error, and the trial analysis cannot undo what it does to the enclosing scopes, e.g., the forgets of their variables)
	bool hasIndexExp=false;
	foreach(e;with_.trans.subexpressions){
		if(cast(IndexExp)e||cast(SliceExp)e){ // (also a slice, which is borrowed as an index)
			hasIndexExp=true;
			break;
		}
	}
	if(!hasIndexExp) return false;
	foreach(e;with_.trans.subexpressions){ // (the functions of the top level that the transformation mentions are analyzed before the trial, whose errors are suppressed: it restores the declarations that it makes erroneous only if they were analyzed before, see `localDecls`, e.g., `h` for `h⊕=a[0]` where `h` calls the function of the statement)
		auto id=cast(Identifier)e;
		if(!id||id.meaning) continue;
		auto fd=cast(FunctionDef)sc.lookup(id,false,true,Lookup.probing,null);
		if(fd&&cast(TopScope)fd.scope_&&fd.sstate==SemState.initial) reportingErrorsOf(fd,functionDefSemantic(fd,fd.scope_));
	}
	auto preCrepls=sc.localComponentReplacements();
	// TODO: avoid recursive snapshotting
	Scope[] chain;
	FunctionDef[] fds;
	size_t[] nCapturedDecls,nMovedCaptures;
	static if(language==silq) size_t[] nComponentCaptures,nWholeAggregates; // (see `captureComponent`)
	MapX!(Declaration,size_t)[] captureLengths;
	Declaration[][] consumedOuters;
	Declaration[][] splitVars;
	WithTransTrial[] withTransTrials;
	for(auto s=sc;s;s=s.parentScope()){
		chain~=s;
		consumedOuters~=s.consumedOuter;
		splitVars~=s.splitVars;
		withTransTrials~=s.withTransTrial;
		if(auto fd=s.getFunction()){
			if(!fds.canFind(fd)){
				fds~=fd;
				nCapturedDecls~=fd.capturedDecls.length;
				nMovedCaptures~=fd.movedCaptures.length;
				static if(language==silq){ nComponentCaptures~=fd.componentCaptures.length; nWholeAggregates~=fd.wholeAggregates.length; }
				MapX!(Declaration,size_t) lens;
				foreach(decl,ids;fd.captures)
					lens[decl]=ids.length;
				captureLengths~=lens;
			}
		}
	}
	Scope.ScopeState[] states;
	foreach(s;chain) states~=s.getStateSnapshot(true);
	foreach(s;chain) s.isolateComponentReplacements();
	Q!(Declaration,SemState)[] localDecls; // (errors are suppressed in the trial analysis: it must not leave declarations erroneous)
	foreach(s;chain) foreach(_,decl;s.rnsymtab) if(!cast(TopScope)s||decl.sstate!=SemState.initial) localDecls~=q(decl,decl.sstate); // (a top-level declaration that the trial analyzes reports its errors itself; one analyzed before, also a function whose type is not final yet or that is being analyzed, e.g., `g` for `g+=1:uint[4]` after `def g()⇒0;`, must not stay erroneous either: the analysis that is kept would not report the error)
	sc.withTransConsumption=sc;
	auto handler=sc.handler;
	handler.suppress++;
	scope(exit) handler.suppress--;
	auto trans=with_.trans.copy();
	Expression[] origSubexps,trialSubexps; // (to find nodes of the trial copy in the original transformation)
	foreach(e;with_.trans.subexpressions) origSubexps~=e;
	foreach(e;trans.subexpressions) trialSubexps~=e;
	assert(origSubexps.length==trialSubexps.length);
	auto trial=new WithTransTrial(sc);
	trial.written=changedBy(with_,sc,true);
	{ // mark the scope chain as belonging to the trial analysis (trial effects on scopes not belonging to the trial are rolled back)
		foreach(s;chain) s.withTransTrial=trial;
		scope(exit){
			foreach(i,s;chain) s.withTransTrial=withTransTrials[i];
			trial.active=false;
		}
		trans=compoundExpSemantic(trans,sc,flags,Annotation.mfree,blscope:true,resetConst:true,restrictionCause:RestrictionCause(with_));
	}
	sc.withTransConsumption=null;
	if(trans.blscope_){
		trans.blscope_.keepConstLocals=true;
		sc.merge(false,trans.blscope_);
	}
	auto crepls=sc.localComponentReplacements();
	foreach(i,fd;fds){
		foreach(decl;fd.capturedDecls[nCapturedDecls[i]..$])
			fd.captures.remove(decl);
		fd.capturedDecls=fd.capturedDecls[0..nCapturedDecls[i]];
		fd.movedCaptures=fd.movedCaptures[0..nMovedCaptures[i]];
		static if(language==silq){ fd.componentCaptures=fd.componentCaptures[0..nComponentCaptures[i]]; fd.wholeAggregates=fd.wholeAggregates[0..nWholeAggregates[i]]; }
		foreach(decl,len;captureLengths[i])
			if(decl in fd.captures)
				fd.captures[decl]=fd.captures[decl][0..len];
	}
	foreach(i,s;chain){
		foreach(split;s.splitVars[splitVars[i].length..$]){ // undo splits introduced by the trial analysis
			auto splitFrom=split.splitFrom;
			if(!splitFrom) continue;
			splitFrom.splitInto=splitFrom.splitInto.filter!(d=>d !is split).array;
			s.replaceDecl(split,splitFrom);
			foreach(t;chain[0..i]) t.replaceDecl(split,splitFrom); // (nested scopes may refer to the split)
		}
		s.consumedOuter=consumedOuters[i];
		s.splitVars=splitVars[i];
	}
	foreach_reverse(i,s;chain)
		s.restoreStateSnapshot(states[i],forWithTransTrial:true);
	foreach(d;localDecls) if(d[0].isSemError()&&d[1]!=SemState.error) d[0].sstate=d[1];
	if(preCrepls.length){
		SetX!Expression preWrites;
		foreach(crepl;preCrepls)
			if(crepl.write)
				preWrites.insert(crepl.write);
		crepls=crepls.filter!(crepl=>!crepl.write||crepl.write !in preWrites).array;
	}
	crepls=crepls.filter!((crepl){
		auto idx=crepl.write; // (an index or a slice)
		if(!cast(IndexExp)idx&&!cast(SliceExp)idx||crepl.name !in trial.liftedComponents) return true;
		if(crepl.name in trial.rereadComponents) return false;
		bool mayOverlap(Expression e){ // (another component that the transformation reads and that may overlap the lifted one, which is then copied, as the other one could not be read while it is borrowed, e.g., `dup(x[1])` and `t:=x[1][0]`, as `dup(x)` and `t:=x[1]`, `dup(x[0..2])` and `t:=x[1]`, or, if classical, `a:=x[0]`, `b:=x[1]` and `c:=x[k]`; not the same component, see `rereadComponents`)
			if(e is idx||guaranteedDisjointAccesses(idx,e,e.loc,sc,InType.no)||guaranteedSameLocations(e,idx,e.loc,sc,InType.no)) return false;
			if(idx.type&&idx.type.isClassical()) return true;
			if(!guaranteedOverlappingComponents(idx,e,e.loc,sc,InType.no)) return false; // (a quantum component that may alias is not duplicated instead, see `expressionSemanticImpl(IndexExp)`)
			return numIndexes(e)<numIndexes(idx)||cast(SliceExp)e||cast(SliceExp)idx; // (one that contains it)
		}
		if(trial.accessedComponents.any!mayOverlap) return false;
		auto id=getIdFromComponent(idx);
		return !id||!id.meaning||accessRoot(id.meaning) !in trial.accessedAggregates;
	}).array;
	if(!crepls.length) return false;
	static bool isOperand(Expression e,Expression target,bool classical=false){ // (not within a nested statement; `classical`: `target` is a classical component, which assignments copy, e.g., `v=x[0];`)
		if(e is target) return true;
		if(cast(CompoundExp)e||classical&&cast(AssignExp)e) return false;
		if(auto ite=cast(IteExp)e) return isOperand(ite.cond,target,classical); // (`components` includes the contents of `othw`)
		foreach(c;e.components) if(isOperand(c,target,classical)) return true;
		return false;
	}
	Expression originalIndex(Expression idx){ // (the node of the original transformation corresponding to `idx`, an index or a slice)
		auto j=trialSubexps.countUntil!(e=>e is idx);
		return j<0?null:origSubexps[j];
	}
	// a component accessed within a nested statement of the transformation (e.g., in a branch of an `if`) is not replaced,
	// as replaced components are extracted before the transformation
	crepls=crepls.filter!((crepl){
		auto idx=crepl.write;
		if(!cast(IndexExp)idx&&!cast(SliceExp)idx) return true;
		if(crepl.name in trial.loopComponents) return false; // (analyzed as copies, see below)
		auto oidx=originalIndex(crepl.original?crepl.original:idx); // (through slices, the access that it stands for, see `componentThroughSlices`)
		return !oidx||with_.trans.s.any!(s=>isOperand(s,oidx,idx.type&&idx.type.isClassical()));
	}).array;
	if(!crepls.length) return false;
	if(trans.blscope_){ // a component of a variable declared within the transformation, or at an index declared within it, can only be borrowed after the declaration
		bool declaredInTrans(Declaration decl){ // (not a split of a variable from outside of it, e.g., into the scope of the transformation by a later consumption)
			for(auto s=decl?decl.canonicalSource.scope_:null;s;s=s.parentScope())
				if(s is trans.blscope_) return true;
			return false;
		}
		SetX!Id later;
		foreach(crepl;crepls){
			auto idx=crepl.write;
			if(!cast(IndexExp)idx&&!cast(SliceExp)idx) continue;
			auto id=getIdFromComponent(idx);
			if(id&&declaredInTrans(id.meaning)||indexIdentifiers(idx).any!(i=>declaredInTrans(i.meaning))) later.insert(crepl.name);
		}
		while(later.length){
			auto k=trans.s.countUntil!(s=>s.subexpressions.any!((e){
				auto id=cast(Identifier)e;
				return id&&id.id in later;
			}));
			if(k>0&&k==leadingCopies&&trans.s.length==with_.trans.s.length){ // (only the copies that `copyChangedVariables` made are declared before the statement, e.g., for `if x[0] { x[1]+=1; }`, which another `with` statement would copy again)
				foreach(e;trans.s[k].subexpressions) if(auto id=cast(Identifier)e) if(id.id in later){
					later.remove(id.id);
					crepls=crepls.filter!(crepl=>crepl.name !is id.id).array;
				}
				continue;
			}
			if(k>0&&trans.s.length==with_.trans.s.length){ // split the transformation before the first statement borrowing such a component
				// (`with{ A; B }do C` is equivalent to `with{ A }do{ with{ B }do C }`)
				auto inner=new WithExp(new CompoundExp(with_.trans.s[k..$]),with_.bdy);
				inner.trans.loc=with_.trans.s[k].loc.to(with_.trans.s[$-1].loc);
				inner.loc=with_.loc;
				with_.trans.s=with_.trans.s[0..k];
				with_.trans.loc=with_.trans.s[0].loc.to(with_.trans.s[$-1].loc);
				with_.bdy=new CompoundExp([inner]);
				with_.bdy.loc=inner.bdy.loc;
				restructured=true;
				return false;
			}
			crepls=crepls.filter!(crepl=>crepl.name !in later).array; // (declared within the same statement)
			break;
		}
	}
	static bool pathConverts(IndexExp idx){
		for(Expression e=idx.e;;){
			if(auto tae=cast(TypeAnnotationExp)e){
				if(tae.annotationType!=TypeAnnotationType.annotation) return true;
				e=tae.e;
			}else if(auto i=cast(IndexExp)e) e=i.e;
			else return false;
		}
	}
	foreach(crepl;crepls){
		auto idx=cast(IndexExp)crepl.write; // (not a slice, which is not borrowed through a type conversion, see `expressionSemanticImpl(SliceExp)`)
		if(!idx||!pathConverts(idx)) continue;
		auto oidx=cast(IndexExp)originalIndex(idx);
		auto k=oidx?with_.trans.s.countUntil!(s=>isOperand(s,oidx)):-1;
		if(k<0){ // (not found)
			unsupported~=idx;
			continue;
		}
		// name the converted value, so that its components can be borrowed after the conversion:
		// `with{ x:=(t as T)[i]; }do C` becomes `with{ c:=t as T; x:=c[i]; }do C`
		for(auto p=&oidx.e;;){
			auto tae=cast(TypeAnnotationExp)*p;
			if(tae&&tae.annotationType!=TypeAnnotationType.annotation){
				auto id=temporaryIdentifier(tae.loc);
				auto def=mk!DefineExp(tae.loc,id,tae);
				*p=new Identifier(id.id);
				(*p).loc=id.loc;
				with_.trans.s=with_.trans.s[0..k]~def~with_.trans.s[k..$];
				restructured=true;
				return false;
			}
			if(tae) p=&tae.e;
			else if(auto i=cast(IndexExp)*p) p=&i.e;
			else assert(0);
		}
	}
	if(unsupported.length) return false;
	void useCurrentVersions(){ // (the trial analysis may have split the aggregate into the scope of the transformation, e.g., when it consumes the aggregate after borrowing the component)
		foreach(crepl;crepls) if(crepl.write) if(auto id=getIdFromComponent(crepl.write)) useCurrentVersion(id,sc);
	}
	useCurrentVersions();
	auto creplss=groupWithTransReplacements(crepls);
	auto r=buildIndexReplacements(creplss,sc,flags,prologues,epilogues,with_.loc);
	useCurrentVersions();
	foreach(crepl;crepls){
		if(crepl.write){
			refreshWithTransReplMeanings(crepl.write,sc);
			if(crepl.original) refreshWithTransReplMeanings(crepl.original,sc);
			sc.nameIndex(crepl.write,crepl.name,crepl.original); // (also through slices, the access that the transformation reads, see `expressionSemanticImpl(IndexExp)`)
		}
	}
	blockConvertedAggregates(sc,convertedAggregateBlocks(sc));
	return r;
}
}

static if(language==silq)
Expression[] changedSliceBounds(CompoundExp prologue,CompoundExp epilogue,Scope sc){ // (the slices that the prologue of a `with` statement borrows whose bounds its body changes, e.g., `x[0..k]` for `with{ s:=x[0..k]; }do{ k=0; }`, reported before the epilogue is analyzed, see `lowerIndexReplacement`)
	Expression[] r;
	foreach(s;prologue.s){
		auto dr=cast(DefineExp)s;
		if(!dr||dr.isSemError()) continue;
		auto tmp=cast(Identifier)unwrap(dr.e1);
		auto ir=cast(SliceExp)unwrap(dr.e2);
		if(!tmp||!ir||ir.isSemError()) continue;
		foreach(t;epilogue.s){
			auto dw=cast(DefineExp)t;
			if(!dw) continue;
			auto wid=cast(Identifier)unwrap(dw.e2);
			auto iw=cast(SliceExp)unwrap(dw.e1);
			if(!wid||!iw||wid.id!=tmp.id) continue;
			Identifier[] modified;
			bool same=true;
			foreach(b;[q(ir.l,iw.l),q(ir.r,iw.r)]){
				auto handler=sc.handler;
				handler.suppress++; // (the write-back reports the errors, e.g., for a variable that the body consumes)
				auto nb=expressionSemantic(b[1].copy(),expSemContext(sc,ConstResult.yes,InType.no));
				handler.suppress--;
				if(nb.isSemError()||guaranteedSameValues(b[0],nb,ir.loc,sc,InType.no)) continue;
				same=false;
				foreach(id;nb.freeIdentifiers) if(id.meaning&&!b[0].freeIdentifiers.any!(jd=>jd.meaning is id.meaning)&&!modified.any!(jd=>jd.name==id.name)) modified~=id;
			}
			if(same) continue;
			sc.error(format("bounds of borrowed slice `%s` may change within `with` body",ir.loc.rep),ir.loc);
			foreach(id;modified) sc.note(format("`%s` is modified here",id.name),id.meaning.loc);
			r~=ir;
		}
	}
	return r;
}

Expression lowerIndexReplacement(CompoundExp[] prologues,CompoundExp[] epilogues,Expression r,Scope sc,ref StmFlags flags){
	static if(language==silq) sc.clearConsumed();
	if(!prologues.length||!epilogues.length) return r;
	assert(prologues.length==epilogues.length);
	assert(prologues.all!(prologue=>prologue.isSemFinal()));
	assert(r&&r.isSemFinal());
	Expression current=r;
	static if(language==silq) SetX!Expression changedBounds; // (slices that a `with` statement borrows whose bounds its body changes, see `changedSliceBounds`)
	foreach_reverse(i,eplg;epilogues){
		static if(language==silq){
			auto changed=cast(WithExp)r?changedSliceBounds(prologues[i],eplg,sc):null;
			foreach(ir;changed) changedBounds.insert(ir);
			if(changed.length){
				r.setSemForceError();
				sc.handler.suppress++; // (the write-back does not type-check, as the type of the borrowed value mentions the old bounds)
			}
			scope(exit) if(changed.length) sc.handler.suppress--;
		}
		eplg=statementSemanticImpl(eplg,sc,flags,resetConst:false);
		eplg.setSemCompleted();
	}
	static if(language==silq)
	foreach(prlg,eplg;zip(prologues,epilogues)){
		if(prlg.s.length!=eplg.s.length) continue;
		Expression[] reads,writes; // (indices or slices)
		foreach(k;0..prlg.s.length){
			auto dr=cast(DefineExp)prlg.s[k], dw=cast(DefineExp)eplg.s[k];
			if(!dr||!dw) continue;
			auto ir=unwrap(dr.e2), iw=unwrap(dw.e1);
			if(!cast(IndexExp)ir&&!cast(SliceExp)ir||!cast(IndexExp)iw&&!cast(SliceExp)iw) continue;
			if(dr.isSemError()||dw.isSemError()||ir.isSemError()||iw.isSemError()) continue;
			reads~=ir; writes~=iw;
		}
		if(reads.length!=writes.length) continue;
		MapX!(string,Declaration) curIdx;
		foreach(iw;writes)
			foreach(id;indexIdentifiers(iw))
				if(id.meaning) curIdx[id.name]=id.meaning;
		auto unmatched=writes.dup;
		foreach(ir;reads){
			if(ir in changedBounds) continue; // (reported)
			bool found=false;
			foreach(j,iw;unmatched){
				if(!iw) continue;
				if(guaranteedSameLocations(ir,iw,r.loc,sc,InType.no)){
					unmatched[j]=null; found=true; break;
				}
			}
			if(!found){
				if(cast(WithExp)r){
					if(cast(SliceExp)ir) sc.error(format("bounds of borrowed slice `%s` may change within `with` body",ir.loc.rep),ir.loc);
					else sc.error(format("index of borrowed component `%s` may change within `with` body",ir.loc.rep),ir.loc);
				}else if(cast(SliceExp)ir) sc.error(format("bounds of slice `%s` may change within the statement that replaces it",ir.loc.rep),ir.loc);
				else sc.error(format("index of component `%s` may change within the statement that replaces it",ir.loc.rep),ir.loc);
				SetX!string noted;
				foreach(id;indexIdentifiers(ir)){
					if(!id.meaning||id.name in noted) continue;
					if(auto p=curIdx.get(id.name,null))
						if(p !is id.meaning){
							noted.insert(id.name);
							sc.note(format("`%s` is modified here",id.name),p.loc);
						}
				}
				r.setSemForceError();
			}
		}
	}
	foreach_reverse(prlg,eplg;zip(prologues,epilogues)){
		auto prev=cast(CompoundExp)current;
		if(!prev){
			prev=new CompoundExp([current]);
			prev.loc=current.loc;
			prev.type=definitelyReturns(current)?bottom:unit; // (as for an analyzed block, e.g., `⊥` for a `with` statement whose transformation aborts, `with { t:=(x[k] coerce ⊥); } do { … }`, which then replaces `x[k]`: so does the replacement, see `withType`)
			propErr(current,prev);
			prev.setSemCompleted();
		}
		auto with_=new WithExp(prlg,prev);
		with_.itrans=eplg;
		with_.loc=r.loc;
		with_.isIndices=true;
		with_.type=withType(with_);
		propErr(prlg,with_);
		propErr(prev,with_);
		propErr(eplg,with_);
		with_.setSemCompleted();
		current=with_;
	}
	if(current.isSemCompleted()){
		Expression stmt=current;
		static if(language==silq){
			Expression[] boundsChecks; // (of the slices through which the components are accessed, before the replacement, see `buildIndexReplacements`)
			foreach(prlg;prologues) if(prlg.boundsChecks) boundsChecks~=prlg.boundsChecks;
			if(boundsChecks.length){ // (within one statement, after which forgets can be added, see `canAddForget`)
				auto inner=new CompoundExp(boundsChecks~current);
				inner.loc=current.loc;
				inner.type=current.type;
				inner.setSemCompleted();
				stmt=inner;
			}
		}
		auto ce=new CompoundExp([stmt]);
		ce.loc=current.loc;
		ce.type=current.type;
		ce.setSemCompleted();
		Expression parent=ce;
		sc.resetConst(parent,true,false);
		assert(parent is ce);
		void recordArrayDefinitions(WithExp we){
			if(!we||!we.isIndices) return;
			if(we.bdy.s.length) recordArrayDefinitions(cast(WithExp)we.bdy.s[0]); // (the replacement of components of another variable, e.g., of `y[0]` for `(x[0],y[0])=(dup(a),dup(b));`)
			foreach(s;we.itrans.s){
				auto de=cast(DefineExp)s;
				assert(!!de);
				auto cid=getIdFromComponent(de.e1);
				assert(cid&&cid.meaning);
				sc.lastUses.definition(cid.meaning,ce);
				if(auto idx=cast(IndexExp)de.e1) recordIndexConstUses(idx.a,parent,sc);
				else if(auto sl=cast(SliceExp)de.e1){
					recordIndexConstUses(sl.l,parent,sc);
					recordIndexConstUses(sl.r,parent,sc);
				}else assert(0);
				assert(parent is ce);
			}
		}
		recordArrayDefinitions(cast(WithExp)current);
		current=ce;
	}
	return current;
}

static if(language==silq)  // e.g. `H(x[0]) = 1` has to forget the temporary
Scope.DeclProp.ComponentReplacement*[] getPatternComponentForgets(DefineExp be,Scope sc){
	Scope.DeclProp.ComponentReplacement*[] patternComponentForgets;
	if(!sc.allowsLinear) return patternComponentForgets;
	if(auto le=cast(LetExp)be.e2){
		if(le.forgetPatternVars){
			foreach(crepl;sc.localComponentReplacements()){
				if(!crepl.write||crepl.write.isSemError()) continue;
				auto fid=mk!Identifier(crepl.write.loc,crepl.name);
				auto fe=mk!ForgetExp(crepl.write.loc,fid,null);
				le.s.s~=fe;
				if(auto id=getIdFromComponent(crepl.write)){
					if(id.meaning){
						foreach(p;sc.componentReplacements(id.meaning)){
							if(p.name==crepl.name)
								patternComponentForgets~=p;
						}
					}
				}
			}
		}
	}
	return patternComponentForgets;
}

static if(language==silq)
void resolvePatternComponentForgets(Scope.DeclProp.ComponentReplacement*[] patternComponentForgets,DefineExp be,Scope sc){
	foreach(crepl;patternComponentForgets)
		if(!crepl.read){
			crepl.read=crepl.write; // (consumed by the forget)
			crepl.constRead=null;
		}
}

static if(language==silq)
void unwrapConstLocals(ref Expression lhs,Expression* rhs,ref Identifier[] ids,ref Identifier[] checkLifted,ref CallExp[] initializers){
	Identifier constId(Expression e){
		if(auto ce=cast(UnaryExp!(Tok!"const"))e) return cast(Identifier)ce.e;
		return null;
	}
	void add(Identifier id){
		ids~=id;
		if(rhs){
			auto dupe=new CallExp(new Identifier(Id.s!"dup"),*rhs,false,false);
			dupe.loc=(*rhs).loc;
			*rhs=dupe;
			initializers~=dupe;
		}else{
			checkLifted~=id;
			initializers~=null;
		}
	}
	if(auto id=constId(lhs)){
		lhs=id;
		return add(id);
	}
	if(auto tae=cast(TypeAnnotationExp)lhs){
		if(auto id=constId(tae.e)){
			tae.e=id;
			add(id);
		}
		return;
	}
	void components(Expression[] lhss,Expression[] rhss){
		foreach(i,ref e;lhss) unwrapConstLocals(e,rhss.length==lhss.length?&rhss[i]:null,ids,checkLifted,initializers);
	}
	if(auto tpl=cast(TupleExp)lhs){
		auto rtpl=rhs?cast(TupleExp)*rhs:null;
		components(tpl.e,rtpl?rtpl.e:[]);
		return;
	}
	if(auto vec=cast(VectorExp)lhs){
		auto rvec=rhs?cast(VectorExp)*rhs:null;
		components(vec.e,rvec?rvec.e:[]);
		return;
	}
	if(auto cat=cast(CatExp)lhs){
		unwrapConstLocals(cat.e1,null,ids,checkLifted,initializers);
		unwrapConstLocals(cat.e2,null,ids,checkLifted,initializers);
	}
}
static if(language==silq)
private void convertReversedResult(DefineExp be,Scope sc,ExpSemContext context){ // (the value of a union type that a reversed call takes has the widths that the call needs, which the run checks, as the length of an array, e.g., `f[2](x):=y;` for `y:⋃[n:!ℕ]. uint[n]`)
	auto tae=cast(TypeAnnotationExp)be.e1;
	auto ce=tae&&!tae.isSemError()?cast(CallExp)tae.e:null;
	if(!ce||!ce.type||!tae.type||be.e2.isSemError()||typeExplicitConversion(tae.type,ce.type,TypeAnnotationType.coercion)) return;
	if(auto qtype=ce.type.getQuantum()) if(typeExplicitConversion(tae.type,qtype,TypeAnnotationType.coercion)) return; // (the reversed call classicalizes it)
	auto converted=withWidth(be.e2,ce.type,context);
	if(converted !is be.e2){
		be.e2=converted;
		be.e1=ce;
		propErr(be.e2,be);
	}else{
		sc.error(format("cannot call reversed function with return type `%s` with a result type of `%s`",ce.type,be.e2.type),ce.loc);
		be.e1.setSemForceError();
	}
}
static if(language==silq)
private bool mayBeLowered(DefineExp be,Scope sc){ // (by `lowerNondeterministicType` or `lowerDefine` after the analysis of the right-hand side, which needs the state from before it: otherwise, `defineSemantic` does not copy it)
	static bool entry(Expression e){ return !e.implicitDup&&(cast(Identifier)e||cast(IndexExp)e||cast(SliceExp)e); } // (see `validDefLhs`)
	if(sc.getWithTransInverse()) return true; // (a definition of a variable that is still defined checks its value, see `makeDeclaration`)
	if(auto tpl=cast(TupleExp)be.e1) return !tpl.e.all!entry;
	if(!entry(be.e1)) return true;
	return cast(Identifier)be.e1&&mayHaveSortType(be.e2,sc,true); // (only a variable can get a type that is not deterministic)
}
static if(language==silq)
private bool mayHaveSortType(Expression e,Scope sc,bool whole=false){ // (before its analysis: whether its type can be a sort or empty, e.g., `*` or `⊥`, see `isTypeTy`; `whole`: the right-hand side of a definition, which `lowerNondeterministicType` lowers only if it is a type construction, see `isTypeConstruction`)
	if(cast(LiteralExp)e) return false;
	if(auto tae=cast(TypeAnnotationExp)e){
		if(whole&&tae.annotationType!=TypeAnnotationType.annotation) return false; // (e.g., `measure(x) as !ℕ`: not a type construction)
		return !cast(LiteralExp)tae.e; // (e.g., `0:𝔹`)
	}
	Declaration probe(Expression e){
		auto id=cast(Identifier)e;
		if(!id) return null;
		auto probe=mk!Identifier(id.loc,id.id);
		return sc.lookup(probe,false,true,Lookup.probing,null);
	}
	if(cast(Identifier)e){
		if(whole) return false; // (not a type construction)
		auto vd=cast(VarDecl)probe(e);
		return !vd||!vd.vtype||mayBeSortType(vd.vtype);
	}
	if(auto operands=arithmeticOperands(e)) return operands.any!(x=>mayHaveSortType(x,sc)); // (e.g., `a+b`, whose type is numeric, or empty if the type of an operand is, see `arithmeticType`)
	auto ce=cast(CallExp)e;
	if(!ce||ce.isSquare) return true;
	auto fd=cast(FunctionDef)probe(ce.e);
	if(!fd||!fd.isToplevelDeclaration()) return true;
	auto ft=fd.ftype;
	if(!ft||!ft.cod) return true;
	auto callee=ft; // (after an implicit instantiation, e.g., `measure[τ]` for `measure(x)`, see `tryCall`)
	if(ft.isSquare){
		callee=cast(FunTy)ft.cod;
		if(!callee||callee.isSquare||!callee.cod) return true;
	}
	if(whole&&callee.annotation<deterministic) return false; // (a call of a function that measures is not a type construction)
	if(!ft.isSquare) return mayBeSortType(ft.cod);
	auto id=cast(Identifier)callee.cod;
	if(!id||ft.names.countUntil(id.id)<0) return mayBeSortType(callee.cod);
	Expression[] args=[ce.arg]; // (the type parameter is the type of the arguments of its parameters, e.g., `τ` for `dup(x)`)
	if(callee.isTuple){
		auto tpl=cast(TupleExp)ce.arg;
		if(!tpl||tpl.e.length!=callee.names.length) return true;
		args=tpl.e;
	}else if(callee.names.length!=1) return true;
	bool bound=false;
	foreach(i,type;callee.params.map!(p=>p.vtype).enumerate){
		if(!type) return true;
		if(!type.freeIdentifiers.any!(x=>x.id==id.id)) continue;
		auto tid=cast(Identifier)type;
		if(!tid||tid.id!=id.id||mayHaveSortType(args[i],sc)) return true;
		bound=true;
	}
	return !bound;
}
static if(language==silq)
private bool mayBeSortType(Expression type){ // (whether the values of `type` can be types, or `type` can be empty, e.g., `*` or `⊥`, or `T` for a type variable `T`)
	return isTypeTy(type)||isEmptyTy(type)||type.freeIdentifiers.any!((id){
		auto t=id.meaning?id.meaning.typeNoAnalyze():null;
		return !t||isTypeTy(t);
	});
}
static if(language==silq)
private Expression[] arithmeticOperands(Expression e){ // (of an operator on numbers and Booleans, whose result is not a type)
	if(auto be=cast(ABinaryExp)e){
		static foreach(op;["+","-","sub","·","/","div","%","|","⊕","&","<","≤",">","≥","=","≠","||","&&","∨","⊻","∧"])
			if(cast(BinaryExp!(Tok!op))e) return [be.e1,be.e2];
	}else if(auto ue=cast(AUnaryExp)e){
		static foreach(op;["-","~","¬"])
			if(cast(UnaryExp!(Tok!op))e) return [ue.e];
	}
	return null;
}
static if(language==silq)
private bool inLetBody(Scope sc){ // (not in a loop body within it, which a lowering moves into a function, see `DefineExp.constLocal`)
	for(auto bs=cast(BlockScope)sc;bs;bs=cast(BlockScope)bs.parent){
		if(bs.isLoopBody) return false;
		if(bs.isLetBody) return true;
	}
	return false;
}
static if(language==silq)
private bool inLoopBody(Scope sc){ // (whose lowerings copy it, also into a function, see `DefineExp.constLocal`)
	for(auto bs=cast(BlockScope)sc;bs;bs=cast(BlockScope)bs.parent) if(bs.isLoopBody) return true;
	return false;
}
static if(language==silq)
private bool isWithTransformation(Scope sc){
	auto bs=cast(BlockScope)sc;
	return bs&&bs.isWithTransformation;
}
Expression defineSemantic(DefineExp be,Scope sc,ref StmFlags flags,bool resetConst=true){
	static if(language==silq){
		be.e1=unwrapLhsMoves(be.e1,sc);
		if(cast(IndexExp)be.e1&&!be.e2.isSemFinal()&&!sc.getWithTransInverse()){
			auto type=componentType(be.e1,sc);
			if(type&&!type.isClassical()) if(auto r=lengthsFirst(be,false,sc,flags)) return r;
		}
		Identifier[] constIds,checkLiftedIds;
		CallExp[] initializers;
		unwrapConstLocals(be.e1,&be.e2,constIds,checkLiftedIds,initializers);
		if(constIds.length==1&&initializers[0]&&(inLetBody(sc)||isWithTransformation(sc)||inLoopBody(sc))){ // (see `DefineExp.constLocal`)
			auto lhs=be.e1;
			if(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
			if(lhs is constIds[0]) be.constLocal=true;
		}
		if(constIds.length){
			auto previous=new Declaration[](constIds.length); // (without a closure, which `defineSemantic` would allocate on each call)
			foreach(i,id;constIds) previous[i]=sc.peekSymtab(id.id,false);
			Expression r=defineSemantic(be,sc,flags,resetConst);
			if(auto ce=cast(CompoundExp)r) if(!ce.blscope_&&ce.s.length!=1){ // (`be` was lowered)
				auto s=new CompoundExp([r]);
				s.loc=r.loc;
				s.type=r.type;
				if(r.isSemError()) s.setSemError();
				else s.setSemCompleted();
				r=s;
			}
			foreach(i,id;constIds){
				auto vd=cast(VarDecl)id.meaning;
				if(vd&&!vd.scope_){ // (`be` was lowered, the variable was declared by a copy of `id`)
					auto decl=sc.peekSymtab(id.id,false);
					vd=decl !is previous[i]?cast(VarDecl)decl:null;
				}
				if(!vd||vd.isSemError()) continue;
				vd.isConst_=true;
				if(!vd.vtype||vd.vtype.isClassical()) continue;
				if(initializers[i]&&!initializers[i].isSemError()&&sc.getDependency(vd).isTop){
					import ast.type:freeIdentifiers;
					SetX!Declaration read;
					foreach(rid;initializers[i].arg.freeIdentifiers) if(rid.meaning) read.insert(rid.meaning);
					Identifier cause=null;
					foreach(cid;be.e2.freeIdentifiers){
						if(cid.meaning&&cid.meaning in read&&!cid.constLookup&&!cid.implicitDup){
							cause=cid;
							break;
						}
					}
					sc.error(format("`const` variable `%s` goes out of scope immediately",vd.getName),id.loc);
					if(cause) sc.note(format("because `%s` is consumed here",cause.name),cause.loc);
					vd.setSemForceError();
					continue;
				}
				if(checkLiftedIds.canFind!"a is b"(id)&&sc.getDependency(vd).isTop){
					sc.error(format("`const` variable `%s` must be initialized with a `lifted` expression",vd.getName),id.loc);
					vd.setSemForceError();
					continue;
				}
				auto use=mk!Identifier(id.loc,vd.getId);
				use.meaning=vd;
				use.scope_=sc;
				use.constLookup=true;
				use.type=vd.vtype;
				use.setSemCompleted();
				sc.lastUses.constUse(use,r,true,false);
			}
			return r;
		}
	}
	CompoundExp[] prologues,epilogues;
	static if(language==silq){
		auto regrouping=ComponentRegrouping(sc,be.loc);
		if(sc.allowsLinear){
			if(auto r=swapSemantic(be,sc)) return r;
			if(prepareIndexReplacements(be.e1,sc,flags,prologues,epilogues,be.loc,false)&&!be.e1.isSemError()) regrouping.regroup(be.e2);
			if(!regrouping.failed) ComponentRegrouping.consumeVariables(be.e2,sc);
		}
	}
	propErr(be.e1,be);
	auto lhsError=be.e1.isSemError()||prologues.any!(p=>p.isSemError()); // (see `abandonIndexReplacements`)
	static if(language==silq) auto patternComponentForgets=getPatternComponentForgets(be,sc);
	static if(language==psi){ // TODO: remove this?
		if(auto ce=cast(CallExp)be.e2){
			if(auto id=cast(Identifier)ce.e){
				if(id.name=="array" && !ce.isSquare){
					ce.arg=expressionSemantic(ce.arg,expSemContext(sc,ConstResult.yes,InType.no));
					if(isSubtype(ce.arg.type,ℕt)){
						ce.e.type=funTy(ℝ,arrayTy(ℝ),false,false,Annotation.pure_,true);
						ce.e.setSemCompleted();
					}
				}
			}
		}
	}
	auto context=expSemContext(sc,ConstResult.no,InType.no);
	bool success=true;
	enum ldflags=LowerDefineFlags.createFresh, unchecked=false, noImplicitDup=false;
	bool attemptLowering=sc.allowsLinear;
	static if(language==silq) auto typeConstBlocks=sc.saveTypeConstBlocks();
	void updateLhs(){
		static if(language==silq) be.e2=weakenUpdated(be.assignee?be.assignee:be.e1,be.e2,typeConstBlocks,!!be.assignee,context);
		if(be.e2.type){
			static if(language==silq) if(be.e2.implicitDup&&!be.e2.type.isClassical()&&opensParameter(be.e2)){ // (the copy of the `const` parameter has its witnesses, see `openCopied`)
				auto parameter=mk!Identifier(be.e2.loc,(cast(Identifier)be.e2).meaning.name.id);
				be.e2=expressionSemantic(mk!CallExp(be.e2.loc,getDup(be.e2.loc,sc),parameter,false,false),context);
			}
			be.e2=openedAsOriginal(be.e2,be.openedArray,be.openedUnion,be.witnessNames,context);
			if(!be.e2.isSemError()) be.e2=openPatternComponents(be.e1,be.e2,context.nestConsumed);
			auto initializer=be.e2;
			if(initializer.isSemCompleted()&&initializer.isConstant())
				if(auto folded=initializer.eval()) initializer=folded;
			auto lhsType=be.e2.type;
			if(!be.e2.isSemError()&&(cast(UnionTy)lhsType||cast(ArrayTy)lhsType)&&!(cast(Identifier)be.e1&&(cast(Identifier)be.e1).byRef)){ // (not a variable that stands for a component, which keeps its type, e.g., during the update of the component, see `buildIndexReplacements`)
				static if(language==silq) if(be.exitWitnesses.length&&!be.witnessNames.length) bindExitWitnesses(be,lhsType);
				lhsType=openUnions(be.e1,be.e2,be.witnesses,be.opened,be.witnessNames,lhsType,sc,be.carriedWitnesses);
				if(be.witnesses.length) relateOpening(be.e2,lhsType,sc,be.exitOpening);
				if(be.decay) decayWitnessValue(be);
				if(lhsType !is be.e2.type) initializer=null;
			}
			auto dcontext=defineLhsContext(context,be.e2.isSemError(),lhsType,initializer);
			be.e1=defineLhsSemantic(be.e1,dcontext);
			static if(language==silq) convertReversedResult(be,sc,context.nestConsumed);
			propErr(be.e1,be);
			recordExplicitType(be); // (for diagnostics)
		}else static if(language==silq) if(auto ce=cast(CallExp)unwrap(be.e1)){
			auto handler=sc.handler;
			handler.suppress++;
			scope(exit) handler.suppress--;
			if(!ce.e.isSemError()) ce.e=expressionSemantic(ce.e,context.nestConsumed);
			auto ft=cast(ProductTy)ce.e.type;
			auto tpl=cast(TupleExp)ce.arg;
			if(ft&&ft.isSquare==ce.isSquare&&ft.isTuple&&tpl&&tpl.length==ft.nargs){ // (the arguments of `const` parameters are only read, e.g., `y` in `CNOT(y,t):=e`)
				foreach(i,ref a;tpl.e) a=expressionSemantic(a,ft.isConstForReverse[i]?context.nestConst:context.nestConsumed);
				tpl.setSemForceError();
			}else ce.arg=expressionSemantic(ce.arg,context.nestConsumed);
			foreach(e;ce.subexpressions) if(auto id=cast(Identifier)e) id.erroneousUse=true;
			ce.setSemForceError();
		}
		static if(language==silq) auto redefined=cast(Identifier)be.e1&&!be.isSemError()?sc.symtabLookup(cast(Identifier)be.e1,false,null):null;
		auto declared=success;
		makeDeclaration(be,success,sc,attemptLowering||be.isSemError(),false);
		static if(language==silq) if(redefined&&declared&&!success&&!redefined.isSemError()&&!redefined.isConst){ // (e.g., `n:=n+1;`)
			if(auto type=typeForDecl(redefined)) if(be.e2.freeIdentifiers.any!(x=>x.meaning is redefined)) suggestUpdate(be,be.e2,type,null,sc);
		}
	}
	if(attemptLowering){
		static if(language==silq) auto mayLower=mayBeLowered(be,sc);
		else enum mayLower=true;
		Scope.ScopeState preState;
		if(mayLower) preState=sc.getStateSnapshot(true);
		static if(language==silq) if(regrouping.failed) sc.handler.suppress++; // (already an error)
		be.e2=expressionSemantic(be.e2,context.nestConsumed);
		static if(language==silq){
			if(regrouping.failed){
				sc.handler.suppress--;
				be.e2.setSemForceError();
			}else if(regrouping.regions.length) regrouping.check(be);
		}
		propErr(be.e2,be);
		static if(language==silq) resolvePatternComponentForgets(patternComponentForgets,be,sc);
		static if(language==silq) checkIndexReplacement(be,sc,regrouping.failed);
		updateLhs();
		if(!be.isSemError()){
			if(auto e=lowerNondeterministicType(be)){
				assert(mayLower,text("not expected to be lowered: ",be));
				sc.restoreStateSnapshot(preState);
				auto r=statementSemantic(e,sc,flags);
				static if(language==silq){
					finishIndexReplacement(be,sc);
					if(be.isSemError()){
						sc.clearConsumed();
						return be;
					}
					return lowerIndexReplacement(prologues,epilogues,r,sc,flags);
				}else return r;
			}
			if(auto e=lowerDefine!ldflags(be,sc,unchecked,noImplicitDup)){
				if(!e.isSemError()){
					assert(mayLower,text("not expected to be lowered: ",be));
					sc.restoreStateSnapshot(preState);
					//imported!"util.io".writeln("SEMANTIC ON: ",e);
					auto r=statementSemantic(e,sc,flags);
					//imported!"util.io".writeln("SEMANTIC OFF: ",r);
					static if(language==silq){
						finishIndexReplacement(be,sc);
					}
					if(be.isSemError()){
						sc.clearConsumed();
						return be;
					}
					return lowerIndexReplacement(prologues,epilogues,r,sc,flags);
				}else{
					static if(language==silq)
						finishIndexReplacement(be,sc);
					return lowerIndexReplacement(prologues,epilogues,e,sc,flags);
				}
			}
		}else{
			foreach(crepl;sc.localComponentReplacements()){
				if(!crepl.name) continue;
				if(auto d=sc.rnsymtab.get(crepl.name,null)) sc.symtabRemove(d);
			}
			abandonIndexReplacements(sc,!lhsError&&be.e2.isSemError());
			epilogues=[]; // (avoids error messages)
			// TODO: clean up other temporaries
		}
	}else{
		while(auto tae=cast(TypeAnnotationExp)be.e1){
			auto ntae=mk!TypeAnnotationExp(be.e2.loc,be.e2,tae.t,tae.annotationType);
			be.e1=tae.e;
			be.e2=ntae;
		}
		be.e2=expressionSemantic(be.e2,context.nestConsumed);
		propErr(be.e2,be);
		updateLhs();
	}
	auto e2orig=be.e2;
	bool badUnpackLhs=false; // (to check that makeDeclaration will indeed produce an error)
	if(be.e2.isSemCompleted()&&sc.getFunction()){
		//getIndexDependency(be.e1)
		Dependency getIndexDependency(Expression e){
			if(auto idx=cast(IndexExp)e){
				auto dep=getIndexDependency(idx.e);
				dep.joinWith(idx.a.getDependency(sc));
				return dep;
			}
			return Dependency(false);
		}
		DefinitionSources getIndexSources(Expression e){
			if(auto idx=cast(IndexExp)e){
				auto r=getIndexSources(idx.e);
				r.join(getDependencySources(idx.a,sc));
				return r;
			}
			return DefinitionSources.empty;
		}
		void addDependenciesWithSources(Q!(Declaration,Dependency)[] dependencies,DefinitionSources[] sources){
			auto tracked=new bool[](dependencies.length);
			foreach(i,d;dependencies) tracked[i]=sc.dependencyTracked(d[0]);
			sc.addDependencies(dependencies,true);
			foreach(i,d;dependencies){
				if(tracked[i]) d[0].definitionSources.join(sources[i]); // (replaced component)
				else d[0].definitionSources=sources[i].dup;
			}
		}
		void addDependencies(Expression[] lhs,Expression[] rhs)in{
			assert(lhs.length==rhs.length);
		}do{
			Q!(Declaration,Dependency)[] dependencies;
			DefinitionSources[] sources;
			foreach(i;0..lhs.length){
				if(auto id=getIdFromDefLhs(lhs[i])){
					if(id.meaning&&id.type&&id.meaning.scope_ is sc&&sc.rnsymtab.get(id.meaning.getId,null) is id.meaning){ // (not for component replacements removed after an error)
						auto dep=rhs[i].getDependency(sc);
						dep.joinWith(getIndexDependency(lhs[i]));
						dependencies~=q(id.meaning,dep);
						auto src=getDependencySources(rhs[i],sc);
						src.join(getIndexSources(lhs[i]));
						sources~=src;
					}else badUnpackLhs=true;
				}else badUnpackLhs=true;
			}
			addDependenciesWithSources(dependencies,sources);
		}
		void addDependencyMulti(Expression[] lhs,Dependency dependency,DefinitionSources dsources){
			Q!(Declaration,Dependency)[] dependencies;
			DefinitionSources[] sources;
			foreach(i;0..lhs.length){
				if(auto id=getIdFromDefLhs(lhs[i])){
					if(id.meaning&&id.type&&id.meaning.scope_ is sc&&sc.rnsymtab.get(id.meaning.getId,null) is id.meaning){ // (not for component replacements removed after an error)
						if(!id.type.isClassical()){
							auto dep=dependency.dup;
							dep.joinWith(getIndexDependency(lhs[i]));
							dependencies~=q(id.meaning,dep);
							auto src=dsources.dup;
							src.join(getIndexSources(lhs[i]));
							sources~=src;
						}
					}else badUnpackLhs=true;
				}else badUnpackLhs=true;
			}
			addDependenciesWithSources(dependencies,sources);
		}
		if(auto id=getIdFromDefLhs(be.e1)){
			addDependencies([be.e1],[be.e2]);
		}else if(auto tpl1=cast(TupleExp)be.e1){
			bool ok=false;
			auto rhs=be.e2;
			static if(language==silq){
				UnionPackConversion pack;
				if(componentwiseDefinition(be,pack)) rhs=(cast(TypeAnnotationExp)be.e2).e; // (each variable depends on its own value, e.g., for the decay `(x,y):=(x,y):⋃[n:!ℕ]. …` of the variables whose types mention `n`, see `decayTypeMentions`)
			}
			if(auto tpl2=cast(TupleExp)rhs){
				if(tpl1.length==tpl2.length){
					ok=true;
					addDependencies(tpl1.e,tpl2.e);
				}
			}
			if(!ok){
				auto dep=be.e2.getDependency(sc);
				addDependencyMulti(tpl1.e,dep,getDependencySources(be.e2,sc));
			}
		}else if(auto ce=cast(CallExp)unwrap(be.e1)){
			auto dep=Dependency(true);
			DefinitionSources sources;
			Expression[] lhs;
			if(auto ft=cast(FunTy)ce.e.type){
				bool isQfree=ft.annotation>=Annotation.qfree;
				if(isQfree){
					dep=ce.e.getDependency(sc);
					sources=getDependencySources(ce.e,sc);
				}
				void addArg(Expression arg,bool isConst){
					if(!arg.isSemCompleted)
						return;
					if(!isConst){
						lhs~=arg;
						return;
					}
					if(isQfree){
						dep.joinWith(arg.getDependency(sc));
						sources.join(getDependencySources(arg,sc));
					}
				}
				if(ft.isTuple){
					bool defaultIsConst=ft.isSquare;
					if(auto tpl=cast(TupleExp)ce.arg){
						if(ft.nargs!=tpl.length)
							defaultIsConst=ft.isConst.all;
						foreach(i,arg;tpl.e){
							auto isConst=(ft.nargs==tpl.e.length?ft.isConstForReverse[i]:defaultIsConst);
							addArg(arg,isConst);
						}
					}else{
						auto isConst=(ft.isConst.length?ft.isConstForReverse[0]:defaultIsConst);
						addArg(ce.arg,isConst);
					}
				}else{
					assert(ft.isConst.length==1);
					addArg(ce.arg,ft.isConstForReverse[0]);
				}
				if(isQfree){
					dep.joinWith(be.e2.getDependency(sc));
					sources.join(getDependencySources(be.e2,sc));
				}
				addDependencyMulti(lhs,dep,sources);
			}
		}else if(auto ce=cast(CatExp)be.e1){
			Expression[] ids;
			if(auto id=cast(Identifier)unwrap(ce.e1))
				ids~=id;
			if(auto id=cast(Identifier)unwrap(ce.e2))
				ids~=id;
			auto dep=be.e2.getDependency(sc);
			addDependencyMulti(ids,dep,getDependencySources(be.e2,sc));
		}else badUnpackLhs=true;
	}
	if(sc.allowsLinear)
		finishIndexReplacement(be,sc);
	if(badUnpackLhs&&be&&!be.isSemError()){ // (error recovery: a definition of a variable that the scope did not take after an error, e.g., the write-back of a component by the inverse of a `with` transformation in a closure that captures the aggregate, which redefines the captured variable, see `Scope.checkCaptureRedefinition`)
		assert(sc.handler.nerrors||sc.handler.suppress);
		be.setSemForceError();
	}
	assert(success || be.isSemError());
	auto tt=be.e2.type?be.e2.type.isTupleTy:null;
	auto isBottom=be.e2.type&&isEmpty(be.e2.type);
	if(be.e2.isSemCompleted()){
		auto tpl=cast(TupleExp)be.e1;
		if(be){
			if(be.e1.isSemError()) be.setSemForceError();
			if(!be.isSemError()){
				int i=0;
				foreach(vd;&be.varDecls){
					scope(success) i++;
					if(vd){
						auto nvd=varDeclSemantic(vd,sc);
						assert(nvd is vd);
					}else if(tpl&&tt){
						if(tpl.e.length>i&&tpl.e[i].type&&tt.length>i){
							if(!isSubtype(tt[i],tpl.e[i].type)){
								sc.error(format("cannot assign `%s` to `%s`",tt[i],tpl.e[i].type),tpl.e[i].loc);
								be.setSemError();
							}
						}
					}else if(be.e1.type&&be.e2.type){
						if(!isSubtype(be.e2.type,be.e1.type)){
							sc.error(format("cannot assign `%s` to `%s`",be.e2.type,be.e1.type),be.loc);
							be.setSemError();
						}
					}
				}
			}
			be.type=isBottom?bottom:unit;
		}
		if(cast(TopScope)sc){
			static if(language==silq) auto constant=isConstantInitializer(be.e2,sc);
			else auto constant=be.e2.isConstant();
			if(!constant && !cast(PlaceholderExp)be.e2 && !(isType(be.e2)||isQNumeric(be.e2))){
				sc.error("global constant initializer must be a constant",e2orig.loc);
				be.setSemForceError();
			}
		}
	}
	be.type=isBottom?bottom:unit;
	be.setSemCompleted();
	Expression r=be;
	if(be.isSemCompleted()&&resetConst&&cast(NestedScope)sc){
		auto ce=new CompoundExp([be]);
		ce.loc=be.loc;
		ce.type=be.type;
		ce.setSemCompleted();
		r=ce;
	}
	static if(language==silq) foreach(w;be.witnesses) if(w&&!w.isConst&&w.scope_) sc.lastUses.definition(w,r); // (a variable of the program, which later code can consume, see `DefineExp.carriedWitnesses`)
	foreach(vd;&be.varDecls){
		if(!vd) continue;
		propErr(be,vd);
		if(vd.scope_) sc.lastUses.definition(vd,r);
	}
	static if(language==silq) inheritLoopArgumentConstBlocks(be,sc);
	return lowerIndexReplacement(prologues,epilogues,r,sc,flags);
}
static if(language==silq)
private void inheritLoopArgumentConstBlocks(DefineExp be,Scope sc){ // (the variables that the call of the function of a loop of `--remove-loops` consumes and defines again keep their `const` blocks, those of the components that the conditions around the loop read, as after the loop itself, see `Identifier.loopArgument` and `Scope.merge`, e.g., `a` for `if a[0] { repeat 2 { a[2]:=Z(a[2]); } a[0]:=X(a[0]); }`)
	auto ce=cast(CallExp)unwrap(be.e2);
	if(!ce||!ce.arg) return;
	auto tpl=cast(TupleExp)unwrap(ce.arg);
	foreach(arg;tpl?tpl.e:[ce.arg]){
		auto id=cast(Identifier)unwrap(arg);
		if(!id||!id.loopArgument||!id.meaning||!id.meaning.name) continue;
		foreach(vd;&be.varDecls)
			if(vd&&vd.name&&vd.name.id==id.meaning.name.id)
				sc.inheritConstBlocks(id.meaning,vd);
	}
}

Identifier getIdFromIndex(IndexExp e){
	if(auto idx=cast(IndexExp)unwrap(e.e)) return getIdFromIndex(idx);
	return cast(Identifier)unwrap(e.e);
}
Identifier getIdFromComponent(Expression e){ // (the aggregate of a replaced component: an index, or a slice of an aggregate or of an index, see `Scope.DeclProp.ComponentReplacement`)
	e=unwrap(e);
	if(auto idx=cast(IndexExp)e) return getIdFromIndex(idx);
	if(auto sl=cast(SliceExp)e){
		if(auto idx=cast(IndexExp)unwrap(sl.e)) return getIdFromIndex(idx);
		return cast(Identifier)unwrap(sl.e);
	}
	return null;
}
static if(language==silq){
Expression componentThroughSlices(Expression e,bool* imprecise=null,Expression[]* ranges=null){ // (an index or a slice whose aggregate is a slice of a variable or of a component of one, e.g., `x[1..3][0]`, as the component that it accesses, e.g., `x[1+0]`, or `x[1+0..1+2]` for `x[1..4][0..2]`, which the analysis compares with the components that are being replaced; null otherwise; `imprecise`: the access is only known to be within the slice, e.g., `x[1..3]` for `x[1..3][q]` with a quantum `q`; `ranges`: the slices within which it accesses components, e.g., `x[1..3]` for `x[1..3][k]` and `x[1..3][k..k+1]`)
	bool through=false,within=false;
	Expression[] rs;
	auto r=componentThroughSlicesImpl(e,through,within,rs);
	if(imprecise) *imprecise=within;
	if(ranges) *ranges=rs;
	if(through&&!within) setThroughSlices(r,e); // (a new expression, see `IndexExp.throughSlices`)
	return through?r:null;
}
private Expression componentThroughSlicesImpl(Expression e,ref bool through,ref bool within,ref Expression[] ranges){
	e=unwrap(e);
	if(cast(Identifier)e) return e;
	Expression offset(Expression l,Expression i){
		Expression.CopyArgs cargs={ preserveSemantic: true };
		return mk!AddExp(i.loc,l.copy(cargs),i.copy(cargs));
	}
	if(auto idx=cast(IndexExp)e){
		auto agg=componentThroughSlicesImpl(idx.e,through,within,ranges);
		if(!agg||within) return agg;
		if(auto sl=cast(SliceExp)agg){
			through=true;
			if(!idx.a.type||!idx.a.type.isClassical()){ // (e.g., a quantum index)
				within=true;
				return sl;
			}
			ranges~=sl; // (the index is within its bounds if the access succeeds)
			return mk!IndexExp(idx.loc,unwrap(sl.e),offset(sl.l,idx.a));
		}
		return agg is unwrap(idx.e)?idx:mk!IndexExp(idx.loc,agg,idx.a);
	}
	if(auto sl=cast(SliceExp)e){
		auto agg=componentThroughSlicesImpl(sl.e,through,within,ranges);
		if(!agg||within) return agg;
		if(auto asl=cast(SliceExp)agg){
			through=true;
			ranges~=asl; // (the slice is within its bounds if the access succeeds)
			return mk!SliceExp(sl.loc,unwrap(asl.e),offset(asl.l,sl.l),offset(asl.l,sl.r));
		}
		return agg is unwrap(sl.e)?sl:mk!SliceExp(sl.loc,agg,sl.l,sl.r);
	}
	return null;
}
void setThroughSlices(Expression component,Expression original){ // (see `IndexExp.throughSlices`)
	if(auto idx=cast(IndexExp)component) idx.throughSlices=original;
	else if(auto sl=cast(SliceExp)component) sl.throughSlices=original;
}
Expression throughSlicesOf(Expression component){ // (see `IndexExp.throughSlices`)
	if(auto idx=cast(IndexExp)component) return idx.throughSlices;
	if(auto sl=cast(SliceExp)component) return sl.throughSlices;
	return null;
}
Expression[] sliceRanges(Expression original){ // (the slices within whose bounds the access `original` through slices is, as its bounds are checked, see `componentThroughSlices`)
	Expression[] ranges;
	if(original) componentThroughSlices(original,null,&ranges);
	return ranges;
}
bool guaranteedDisjointAccesses(Expression e1,Expression e2,Location loc,Scope sc,InType inType){ // (the components `e1` and `e2`, also as they are within the bounds of the slices of accesses through slices that they stand for, e.g., `x[0+k]` for `x[0..2][k]`, which is disjoint from `x[2]`, see `IndexExp.throughSlices`, and with the facts of the bounds that those accesses check, which hold where both run, e.g., `k+4≤4` for `x[k..k+4][2]` with `x:τ^4`, which makes it `x[2]`, disjoint from `x[3]`)
	if(guaranteedDisjointComponents(e1,e2,loc,sc,inType)) return true;
	auto o1=throughSlicesOf(e1),o2=throughSlicesOf(e2);
	auto ranges1=sliceRanges(o1),ranges2=sliceRanges(o2);
	bool withinRanges(){
		if(ranges1.any!(r=>guaranteedDisjointComponents(r,e2,loc,sc,inType))) return true;
		if(ranges2.any!(r=>guaranteedDisjointComponents(e1,r,loc,sc,inType))) return true;
		return ranges1.any!(r1=>ranges2.any!(r2=>guaranteedDisjointComponents(r1,r2,loc,sc,inType)));
	}
	if(withinRanges()) return true;
	return underAccessFacts(e1,e2,sc,()=>guaranteedDisjointComponents(e1,e2,loc,sc,inType)||withinRanges());
}
bool underAccessFacts(Expression e1,Expression e2,Scope sc,scope bool delegate() test){ // (`test` with the facts of the bounds that the accesses through slices that the components `e1` and `e2` stand for check, which hold where both run, see `throughSliceFacts`; false if there are none)
	auto o1=throughSlicesOf(e1),o2=throughSlicesOf(e2);
	if(!o1&&!o2) return false;
	Scope s=sc;
	while(s&&cast(RawProductScope)s) s=s.parentScope();
	auto bs=cast(BlockScope)s; // (where the facts that are visible at `sc` start, see `Scope.visibleFacts`)
	if(!bs) return false;
	Fact[] facts;
	foreach(o;only(o1,o2)) if(o) facts~=throughSliceFacts(o,sc);
	if(!facts.length) return false;
	auto prev=bs.facts;
	bs.facts=prev~facts; // (assumed for the comparisons, see `factClasses`)
	scope(exit) bs.facts=prev;
	return test();
}
Fact[] throughSliceFacts(Expression path,Scope sc){ // (of the bounds that the access `path` through slices checks, which hold where it runs, see `throughSliceChecks`)
	Expression[] checks;
	if(!throughSliceChecks(path,checks,sc,true)) return null;
	auto handler=sc.handler;
	handler.suppress++; // (the checks of an access that the analysis has accepted)
	scope(exit) handler.suppress--;
	Fact[] r;
	foreach(c;checks){
		auto ac=expressionSemantic(c,expSemContext(sc,ConstResult.yes,InType.no));
		if(!ac.isSemError()) r~=conditionFacts(ac,true);
	}
	return r;
}
}

static if(language==silq)
bool throughSliceChecks(Expression path,ref Expression[] checks,Scope sc,bool analyzed=false){ // (the bounds that the access `path` through slices checks and the component that it accesses does not, see `componentThroughSlices`, unless they are guaranteed, e.g., `i<r-l` and `r≤n` for `x[l..r][i]` with `x:τ^n`; false if the length of an aggregate that it slices is not known, e.g., of an array; `analyzed`: of the analyzed expressions, see `throughSliceFacts`)
	Expression.CopyArgs cargs={ preserveSemantic: analyzed };
	Expression[] chain; // (the indices and slices from the aggregate outward)
	auto base=unwrap(path);
	for(;;){
		if(auto idx=cast(IndexExp)base){ chain=idx~chain; base=unwrap(idx.e); continue; }
		if(auto sl=cast(SliceExp)base){ chain=sl~chain; base=unwrap(sl.e); continue; }
		break;
	}
	auto id=cast(Identifier)base;
	if(!id||!id.meaning) return false;
	auto loc=path.loc;
	Expression ty=typeForDecl(id.meaning); // (of the aggregate that the next node indexes or slices, or that the slices through which it does so slice)
	Expression len=null; // (if the next node indexes or slices a slice: its length)
	ℤ offset=0; // (if the next node indexes or slices a slice of a tuple, which has constant bounds: its lower bound)
	void check(Expression b,Expression bound,bool strict){ // (`0≤b` and `b<bound`, or `b≤bound`)
		if(!b.type||!isSubtype(b.type,ℕt(true))) if(!guaranteedOrderedValues(LiteralExp.makeInteger(0),b,false,loc,sc,InType.no)) checks~=mk!LeExp(b.loc,LiteralExp.makeInteger(0),b.copy(cargs));
		if(!guaranteedOrderedValues(b,bound,strict,loc,sc,InType.no)) checks~=strict?mk!LtExp(b.loc,b.copy(cargs),bound.copy(cargs)):mk!LeExp(b.loc,b.copy(cargs),bound.copy(cargs));
	}
	foreach(t,n;chain){
		auto uty=ty?unfoldTypeVariable(ty):null;
		auto vt=cast(VectorTy)uty,at=cast(ArrayTy)uty;
		auto tt=!vt&&!at&&uty?uty.isTupleTy():null; // (not a vector, which is also one)
		if(!vt&&!at&&!tt) return false;
		Expression aggLen=len?len:vt?vt.num:tt?LiteralExp.makeInteger(tt.length):null; // (of the value that `n` indexes or slices)
		if(auto idx=cast(IndexExp)n){
			if(len) check(idx.a,len,true);
			if(tt){
				auto c=idx.a.asIntegerConstant(true);
				if(!c) return false;
				auto k=offset+c.get();
				if(k<0||k>=tt.length) return false;
				ty=tt[cast(size_t)k];
			}else ty=vt?vt.next:at.next;
			len=null;
			offset=0;
		}else{
			auto sl=cast(SliceExp)n;
			if(t+1<chain.length||len){ // (the component does not check the bounds against the length of the aggregate that this slice slices)
				if(!aggLen) return false;
				check(sl.l,sl.r,false);
				check(sl.r,aggLen,false);
			}
			if(tt){
				auto l=sl.l.asIntegerConstant(true);
				if(!l) return false;
				offset+=l.get();
			}
			len=mk!SubExp(sl.loc,sl.r.copy(cargs),sl.l.copy(cargs));
		}
	}
	return true;
}

Identifier getIdFromDefLhs(Expression e){
	if(auto idx=cast(IndexExp)unwrap(e)) return getIdFromDefLhs(idx.e);
	if(auto sl=cast(SliceExp)unwrap(e)) return getIdFromDefLhs(sl.e);
	return cast(Identifier)unwrap(e);
}

void setDefLhsByRef(Expression e){
	e.byRef=true;
	if(auto tae=cast(TypeAnnotationExp)e)
		setDefLhsByRef(tae.e);
	if(auto idx=cast(IndexExp)e)
		setDefLhsByRef(idx.e);
	if(auto sl=cast(SliceExp)e)
		setDefLhsByRef(sl.e);
}

Expression moveExp(Expression e){
	setDefLhsByRef(e);
	return e;
}

bool isBasicIndexType(Expression ty){
	return isSubtype(ty,ℤt(true))||isSubtype(ty,Bool(false))||isFixedIntTy(ty)||isℤmodTy(ty);
}

bool guaranteedDifferentValues(Expression e1,Expression e2,Location loc,Scope sc,InType inType){
	if(auto tpl1=cast(TupleExp)unwrap(e1)){
		if(auto tpl2=cast(TupleExp)unwrap(e2))
			return zip(tpl1.e,tpl2.e).any!(x=>guaranteedDifferentValues(x.expand,loc,sc,inType));
		return false;
	}
	e1=expressionSemantic(e1,expSemContext(sc,ConstResult.yes,inType));
	e2=expressionSemantic(e2,expSemContext(sc,ConstResult.yes,inType));
	if(isEmpty(e1.type)||isEmpty(e2.type)) return true; // (no values, e.g., the variable of a loop over an erroneous range, see `replaceErroneousContainer`)
	if(e1.isSemError()||e2.isSemError()) return true; // (after an error, e.g., in the definition of an index: no further error about the aliasing)
	if(!util.among(e1.type,Bool(true),ℕt(true),ℤt(true))||!util.among(e2.type,Bool(true),ℕt(true),ℤt(true)))
		return false;
	if(factsDistinct(e1,e2,sc)) return true; // (see `BlockScope.facts`)
	if(factsOrdered(e1,e2,true,sc)||factsOrdered(e2,e1,true,sc)) return true; // (one is less than the other, also by the known values of variables, e.g., `i` and `j` after `j:=i+1`, or as values of `!ℕ` are not negative, e.g., `i` and `2·i+1`, see `arithmeticallyOrdered`)
	Expression neq=mk!NeqExp(loc,e1,e2);
	neq=expressionSemantic(neq,expSemContext(sc,ConstResult.yes,inType));
	if(neq.isSemError()) return true; // (as above)
	assert(neq.isSemCompleted());
	return neq.eval()==LiteralExp.makeBoolean(1);
}
Identifier[] indexIdentifiers(Expression idx){ // (the variables that the indices of `idx` mention, also the bounds of a slice)
	Identifier[] r;
	if(auto sl=cast(SliceExp)unwrap(idx)){
		foreach(id;sl.l.freeIdentifiers) r~=id;
		foreach(id;sl.r.freeIdentifiers) r~=id;
		idx=sl.e;
	}
	for(Expression e=idx;;){
		auto ie=cast(IndexExp)unwrap(e);
		if(!ie) break;
		foreach(id;ie.a.freeIdentifiers) r~=id;
		e=ie.e;
	}
	return r;
}

bool guaranteedOrderedValues(Expression e1,Expression e2,bool strict,Location loc,Scope sc,InType inType){ // (`e1<e2`, or `e1≤e2` if not `strict`, for classical integers, e.g., for the bounds of slices, see `guaranteedDisjointSlices`)
	e1=expressionSemantic(e1,expSemContext(sc,ConstResult.yes,inType));
	e2=expressionSemantic(e2,expSemContext(sc,ConstResult.yes,inType));
	if(!e1.isSemCompleted()||!e2.isSemCompleted()) return false;
	if(!util.among(e1.type,Bool(true),ℕt(true),ℤt(true))||!util.among(e2.type,Bool(true),ℕt(true),ℤt(true)))
		return false;
	if(factsOrdered(e1,e2,strict,sc)) return true; // (see `BlockScope.facts`)
	Expression cmp=strict?mk!LtExp(loc,e1,e2):mk!LeExp(loc,e1,e2);
	cmp=expressionSemantic(cmp,expSemContext(sc,ConstResult.yes,inType));
	return cmp.isSemCompleted()&&cmp.eval()==LiteralExp.makeBoolean(1);
}
bool guaranteedOutsideSlice(Expression i,SliceExp sl,Location loc,Scope sc,InType inType){ // (the index `i` is not within the bounds of the slice `sl`, e.g., `0` and `x[1..n]`, or the slice is empty)
	return guaranteedOrderedValues(i,sl.l,true,loc,sc,inType)||guaranteedOrderedValues(sl.r,i,false,loc,sc,inType)||guaranteedOrderedValues(sl.r,sl.l,false,loc,sc,inType);
}
bool guaranteedInsideSlice(Expression i,SliceExp sl,Location loc,Scope sc,InType inType){
	return guaranteedOrderedValues(sl.l,i,false,loc,sc,inType)&&guaranteedOrderedValues(i,sl.r,true,loc,sc,inType);
}
bool guaranteedDisjointSlices(SliceExp sl1,SliceExp sl2,Location loc,Scope sc,InType inType){ // (the bounds of `sl1` and `sl2` do not overlap, e.g., `x[0..k]` and `x[k..n]`, or one of them is empty)
	return guaranteedOrderedValues(sl1.r,sl2.l,false,loc,sc,inType)||guaranteedOrderedValues(sl2.r,sl1.l,false,loc,sc,inType)||guaranteedOrderedValues(sl1.r,sl1.l,false,loc,sc,inType)||guaranteedOrderedValues(sl2.r,sl2.l,false,loc,sc,inType);
}
bool guaranteedOverlappingSlices(SliceExp sl1,SliceExp sl2,Location loc,Scope sc,InType inType){
	return guaranteedOrderedValues(sl1.l,sl2.r,true,loc,sc,inType)&&guaranteedOrderedValues(sl2.l,sl1.r,true,loc,sc,inType)&&guaranteedOrderedValues(sl1.l,sl1.r,true,loc,sc,inType)&&guaranteedOrderedValues(sl2.l,sl2.r,true,loc,sc,inType);
}
private Expression componentAggregate(Expression e){ // (of an index or a slice, see `getIdFromComponent`)
	e=unwrap(e);
	if(auto idx=cast(IndexExp)e) return idx.e;
	if(auto sl=cast(SliceExp)e) return sl.e;
	return null;
}
bool guaranteedDifferentLocations(Expression e1,Expression e2,Location loc,Scope sc,InType inType){
	e1=unwrap(e1), e2=unwrap(e2);
	if(auto id1=cast(Identifier)e1)
		if(auto id2=cast(Identifier)e2){
			import ast.reverse: nameOf;
			if(nameOf(id1)!=nameOf(id2)) // (of the variables: an identifier may have the renamed name of its declaration, e.g., `b'` and `b` for the same `b` in a lowered loop, see `ArrayConsumer.consumeArray`) TODO: this may become imprecise
				return true;
		}
	auto agg1=componentAggregate(e1),agg2=componentAggregate(e2);
	if(agg1&&agg2){
		if(guaranteedDifferentLocations(agg1,agg2,loc,sc,inType))
			return true;
		auto idx1=cast(IndexExp)e1,idx2=cast(IndexExp)e2;
		auto sl1=cast(SliceExp)e1,sl2=cast(SliceExp)e2;
		if(idx1&&idx2) return guaranteedDifferentValues(idx1.a,idx2.a,loc,sc,inType);
		if(idx1) return guaranteedOutsideSlice(idx1.a,sl2,loc,sc,inType);
		if(idx2) return guaranteedOutsideSlice(idx2.a,sl1,loc,sc,inType);
		return guaranteedDisjointSlices(sl1,sl2,loc,sc,inType);
	}
	return agg1||agg2;
}

bool guaranteedSameValues(Expression e1,Expression e2,Location loc,Scope sc,InType inType){
	if(guaranteedSameLocations(e1,e2,loc,sc,inType,true)) return true; // TODO: more complete check
	e1=expressionSemantic(e1,expSemContext(sc,ConstResult.yes,inType));
	e2=expressionSemantic(e2,expSemContext(sc,ConstResult.yes,inType));
	if(e1.isSemError()||e2.isSemError())
		return false;
	static if(language==silq) if(sameQfreeComputation(e1,e2)) return true;
	if(!util.among(e1.type,Bool(true),ℕt(true),ℤt(true))||!util.among(e2.type,Bool(true),ℕt(true),ℤt(true)))
		return false;
	if(e1.isDeterministic()&&e2.isDeterministic()&&sc.visibleEqualities().length&&isEqual(e1,e2,null)) return true; // (the facts equate them, see `BlockScope.facts`)
	Expression eq=new EqExp(e1,e2);
	eq=expressionSemantic(eq,expSemContext(sc,ConstResult.yes,inType));
	eq.loc=loc;
	assert(eq.isSemCompleted());
	return eq.eval()==LiteralExp.makeBoolean(1);
}
static if(language==silq)
private bool sameQfreeComputation(Expression e1,Expression e2){ // (e.g., `i&3` for a quantum `i`: the same `qfree` computation from the same versions)
	if(!e1.isSemCompleted()||!e2.isSemCompleted()||!e1.isQfree()||!e2.isQfree()||e1!=e2) return false;
	import ast.type:freeIdentifiers;
	auto ids1=e1.freeIdentifiers.array,ids2=e2.freeIdentifiers.array;
	return ids1.length==ids2.length&&zip(ids1,ids2).all!(p=>p[0].meaning&&p[0].meaning is p[1].meaning);
}
bool guaranteedSameLocations(Expression e1,Expression e2,Location loc,Scope sc,InType inType,bool checkMeaning=false){
	if(auto id1=cast(Identifier)e1){
		if(auto id2=cast(Identifier)e2){
			if(checkMeaning){
				if(id1.meaning&&id2.meaning) return id1.meaning==id2.meaning;
				if(id1.meaning) return id1.meaning.name.name==id2.name;
				if(id2.meaning) return id1.name==id2.meaning.name.name;
			}
			return id1.name==id2.name;
		}
	}
	if(auto idx1=cast(IndexExp)e1){
		if(auto idx2=cast(IndexExp)e2){
			if(!guaranteedSameLocations(idx1.e,idx2.e,loc,sc,inType))
				return false;
			return guaranteedSameValues(idx1.a,idx2.a,loc,sc,inType);
		}
	}
	if(auto sl1=cast(SliceExp)e1){
		if(auto sl2=cast(SliceExp)e2){
			if(!guaranteedSameLocations(sl1.e,sl2.e,loc,sc,inType))
				return false;
			return guaranteedSameValues(sl1.l,sl2.l,loc,sc,inType)&&guaranteedSameValues(sl1.r,sl2.r,loc,sc,inType);
		}
	}
	return false;
}

size_t numIndexes(Expression e){ // (a slice is at the depth of the components that it consists of)
	if(auto agg=componentAggregate(e)) return 1+numIndexes(agg);
	return 0;
}

private Expression[2] componentsAtSameDepth(Expression e1,Expression e2){ // (the components of the aggregates of `e1` and `e2` that contain them, at the depth of the less deeply nested one)
	Expression[2] e=[unwrap(e1),unwrap(e2)];
	size_t[2] d=[numIndexes(e[0]),numIndexes(e[1])];
	foreach(k;0..2){
		while(d[k]>d[!k]){
			auto agg=componentAggregate(e[k]);
			assert(!!agg);
			e[k]=agg;
			d[k]--;
		}
	}
	return e;
}
bool guaranteedDisjointComponents(Expression e1,Expression e2,Location loc,Scope sc,InType inType){
	auto e=componentsAtSameDepth(e1,e2);
	return guaranteedDifferentLocations(e[0],e[1],loc,sc,inType);
}
bool guaranteedOverlappingComponents(Expression e1,Expression e2,Location loc,Scope sc,InType inType){ // (e.g., `x[1]` and `x[1][0]`, or `x[1]` and `x[0..2]`)
	auto e=componentsAtSameDepth(e1,e2);
	if(guaranteedSameLocations(e[0],e[1],loc,sc,inType)) return true;
	auto c0=unwrap(e[0]),c1=unwrap(e[1]);
	auto sl1=cast(SliceExp)c0,sl2=cast(SliceExp)c1;
	if(!sl1&&!sl2||!guaranteedSameLocations(componentAggregate(c0),componentAggregate(c1),loc,sc,inType)) return false;
	if(sl1&&sl2) return guaranteedOverlappingSlices(sl1,sl2,loc,sc,inType);
	auto idx=sl1?cast(IndexExp)c1:cast(IndexExp)c0;
	return idx&&guaranteedInsideSlice(idx.a,sl1?sl1:sl2,loc,sc,inType);
}


struct ArrayConsumer{
	MapX!(Id,Q!(Expression,Declaration,Dependency,SemState,Scope,DefinitionSources)) consumed;
	bool failed=false;
	Q!(Id,Identifier)[] ids;
	AAssignExp.Replacement[]* replacements;
	void recordReplacementsInto(AAssignExp.Replacement[]* replacements){
		this.replacements=replacements;
	}
	void consumeArray(Expression component,ExpSemContext context){ // (`component`: an index, or a slice of an aggregate, see `getIdFromComponent`)
		Identifier id=null;
		void doIt(T)(T e)if(is(T==IndexExp)||is(T==SliceExp)){
			if(auto idx=cast(IndexExp)unwrap(e.e)){
				doIt(idx);
				propErr(idx,e.e);
				return;
			}
			auto id=cast(Identifier)unwrap(e.e);
			assert(!!id);
			auto origId=id.id;
			if(id.meaning) origId=id.meaning.name.id;
			if(origId in consumed){
				auto tpl=consumed[origId];
				id.constLookup=true;
				id.type=tpl[0];
				id.meaning=tpl[1];
				id.sstate=tpl[3];
				id.scope_=tpl[4];
				if(id.meaning) context.sc.consumeFurtherComponent(id.meaning,id,component);
				return;
			}
			if(id.meaning) id.id=id.meaning.name.id;
			if(id.meaning){
				if(!context.sc.checkConsumable(id,id.meaning,component)){
					failed=true;
					return;
				}
				if(auto nmeaning=context.sc.consume(id.meaning,id,component)){ // consume array
					id.meaning=nmeaning;
					id.constLookup=false; // TODO: this is a bit hacky
					context.sc.lastUses.consumption(nmeaning,id,context.sc,component);
				}
			}else{
				e.e=expressionSemantic(e.e,context.nestConsumed);
				if(!e.e.isSemCompleted()||e.e.implicitDup){
					failed=true;
					return;
				}
			}
			auto dep=getDependency(e.e,context.sc);
			auto sources=getDependencySources(e.e,context.sc);
			e.e.constLookup=true;
			id=cast(Identifier)unwrap(e.e);
			assert(!!id);
			ids~=q(origId,id);
			consumed[origId]=q(id.type,id.meaning,dep,e.e.sstate,id.scope_,sources);
		}
		if(auto idx=cast(IndexExp)component) doIt(idx);
		else if(auto sl=cast(SliceExp)component) doIt(sl);
		else assert(0);
	}
	void redefineArrays(Expression parent,Scope sc){
		SetX!Id added;
		foreach(origId,id;ids.map!(t=>t)){
			if(id&&id.meaning&&id.type&&origId !in added){
				auto var=addVar(origId,id.type,parent.loc,sc);
				sc.deriveVersion(id.meaning,var);
				static if(language==silq)
					sc.inheritConstBlocks(id.meaning,var);
				if(origId in consumed){
					sc.addDependency(var,consumed[origId][2]);
					var.definitionSources=consumed[origId][5].dup;
				}else sc.addDefaultDependency(var);
				added.insert(origId);
				if(replacements) *replacements~=AAssignExp.Replacement(id.meaning,var);
				if(var.scope_) sc.lastUses.definition(var,parent);
			}
		}
	}
}

static if(language==silq){
bool erroneousIndex(IndexExp idx){ // (of the component or of an enclosing aggregate)
	for(auto e=idx;e;e=cast(IndexExp)unwrap(e.e)) if(e.a.isSemError()) return true;
	return false;
}
bool erroneousComponent(Expression e){ // (an erroneous index or bound of the component `e`, an index or a slice, or of an enclosing aggregate)
	e=unwrap(e);
	if(auto idx=cast(IndexExp)e) return erroneousIndex(idx);
	if(auto sl=cast(SliceExp)e){
		if(sl.l.isSemError()||sl.r.isSemError()) return true;
		if(auto idx=cast(IndexExp)unwrap(sl.e)) return erroneousIndex(idx);
	}
	return false;
}
void componentOverlapError(Expression other,Expression comp,Scope sc){ // (the components `other` and `comp`, which are replaced together, may overlap)
	auto surely=guaranteedOverlappingComponents(other,comp,comp.loc,sc,InType.no);
	auto e=componentsAtSameDepth(other,comp); // (as the alias analysis compares them, e.g., the indices `x[0]` and `x[0]` for `x[0]` and `x[0][1..3]`)
	auto otherSlice=!!cast(SliceExp)e[0],slice=!!cast(SliceExp)e[1];
	if(!otherSlice&&!slice){
		sc.error(surely?"indices refer to same value in reassignment":"indices may refer to same value in reassignment",comp.loc);
		sc.note("other index is here",other.loc);
		if(!surely) explainOverlap(other,comp,comp.loc,sc);
	}else if(otherSlice&&slice){
		sc.error(surely?"slices overlap in reassignment":"slices may overlap in reassignment",comp.loc);
		sc.note("other slice is here",other.loc);
	}else{
		sc.error(surely?"index is within slice in reassignment":"index may be within slice in reassignment",comp.loc);
		sc.note(otherSlice?"slice is here":"index is here",other.loc);
	}
}
bool erroneousComponentAccess(Expression e,Expression component){ // (whether `e` accesses a component of the aggregate of `component` with an erroneous index, which may be `component`, e.g., `a[j]` with an undefined `j` for `a[i]`, also within a lambda, e.g., `() ⇒ a[tqx(0)]`)
	import ast.reverse: nameOf;
	auto id=getIdFromComponent(component);
	if(!id||!e) return false;
	foreach(x;e.subexpressions){
		if(auto le=cast(LambdaExp)x){
			if(le.fd&&le.fd.body_&&erroneousComponentAccess(le.fd.body_,component)) return true;
			continue;
		}
		if(auto sl=cast(SliceExp)x){ // (or with an erroneous bound, e.g., `a[0..tqx(2)]` for `a[0..2]`)
			if(!sl.l.isSemError()&&!sl.r.isSemError()) continue;
			if(auto oid=getIdFromComponent(sl)) if(nameOf(oid)==nameOf(id)) return true;
			continue;
		}
		auto idx=cast(IndexExp)x;
		if(!idx||!idx.a.isSemError()) continue;
		if(auto oid=getIdFromIndex(idx)) if(nameOf(oid)==nameOf(id)) return true;
	}
	return false;
}
}
static if(language==silq)
private struct ComponentRegrouping{ // the parts of replaced components that a right-hand side consumes, or other components that cover the same part of the variable, e.g., `x[0][1]` and `x[0][0]` in `x[0]:=[x[0][1],H(x[0][0])];`, or `x[1..n]` and `x[0]` in `(x[0..n-1],x[n-1]):=(x[1..n],x[0]);`: the right-hand side splits the replaced components first, e.g., `let [a,b]:=x[0] in [b,H(a)]` or `let [a]~b:=x[0..n-1]~[x[n-1]] in (b,a)`
	Scope sc;
	Location loc;
	static final class Access{
		Expression e; // (an index or a slice, or the variable)
		Expression[] steps; // (the indices and slices that access it, from the variable outward)
		Id name; // (of the variable that stands for it on the right-hand side)
		Expression value; // (or its value from such variables, if the right-hand side also uses its parts, e.g., `[a,b]` for `x[0]` in `(y,x[0]):=(dup(x[0]),[x[0][1],x[0][0]]);`)
	}
	enum Mode{ pattern, replaced, value } // (of expressions for a component: defining variables for its parts, from its replaced parts, or from those variables)
	static struct Part{ // (the component `l` of an aggregate, or its slice from `l` to `r`)
		Expression l,r;
		bool isIndex;
		Access[] accesses; // (of it or of its components)
	}
	static struct Region{ // (`pattern:=value` splits it)
		Expression pattern,value;
		Access[] consumed; // (the accesses of it on the right-hand side)
	}
	Region[] regions;
	Access[] bound; // (those that `composed` and `split` give names or values)
	Expression missing; // (a component that the right-hand side does not consume, if `solve` fails, e.g., `x[0][0]` for `x[0]:=[x[0][1],H(0)];`)
	Access[] incomplete; // (the replaced components that contain it)
	Access exceeding; // (or a slice that also contains other components, e.g., `x[0..3]` for `x[0..2]:=x[0..3];`)
	bool failed=false; // (reported)
	private static Id nameOf(Identifier id){
		import ast.reverse:nameOf;
		return nameOf(id);
	}
	private static Access accessOf(Expression e){ // (null if `e` is not a variable or a component of one)
		auto r=new Access;
		r.e=e;
		for(;;){
			if(auto idx=cast(IndexExp)e){ r.steps=[e]~r.steps; e=idx.e; }
			else if(auto sl=cast(SliceExp)e){ r.steps=[e]~r.steps; e=sl.e; }
			else return cast(Identifier)e?r:null;
		}
	}
	private static Id variable(Access a){
		auto e=a.steps.length?a.steps[0]:a.e;
		if(auto idx=cast(IndexExp)e) e=idx.e;
		else if(auto sl=cast(SliceExp)e) e=sl.e;
		return nameOf(cast(Identifier)e);
	}
	private static bool collect(Expression e,Id name,ref Access[] r){ // (the accesses of the variable in the unanalyzed expression `e`; false if it mentions the variable in other ways)
		if(!e) return true;
		auto a=accessOf(e);
		if(a&&variable(a)==name){
			r~=a;
			foreach(s;a.steps){
				if(auto idx=cast(IndexExp)s){ if(!collect(idx.a,name,r)) return false; }
				else if(auto sl=cast(SliceExp)s) if(!collect(sl.l,name,r)||!collect(sl.r,name,r)) return false;
			}
			return true;
		}
		if(cast(LambdaExp)e||cast(FunctionDef)e) return !e.freeIdentifiers.any!(id=>nameOf(id)==name);
		foreach(c;e.components) if(!collect(c,name,r)) return false;
		return true;
	}
	private static bool onlyReads(Expression e,Scope sc,bool consumed=false){ // (whether the unanalyzed expression `e`, whose value is consumed if `consumed`, cannot consume variables)
		if(cast(Identifier)e) return !consumed;
		if(cast(LambdaExp)e||cast(LetExp)e||cast(FunctionDef)e||cast(DefineExp)e||cast(AAssignExp)e) return false;
		if(consumed&&(cast(IndexExp)e||cast(SliceExp)e)) return false;
		if(auto ce=cast(CallExp)e) if(!ce.isSquare){
			auto tpl=cast(TupleExp)ce.arg;
			auto args=tpl?tpl.e:[ce.arg];
			foreach(i,arg;args) if(!onlyReads(arg,sc,isBuiltInCall(ce)==BuiltIn.move||argumentUse(ce.e,i,args.length,sc)!=ArgumentUse.read)) return false;
			return onlyReads(ce.e,sc);
		}
		foreach(c;e.components) if(!onlyReads(c,sc,consumed)) return false;
		return true;
	}
	private static bool analyzable(Access a,Scope sc){ // (the analysis of copies of its indices has no effects, unlike, e.g., for `x[H(i)]`, where it would make `i` erroneous without reporting the error)
		return a.steps.all!(s=>cast(IndexExp)s?onlyReads((cast(IndexExp)s).a,sc):onlyReads((cast(SliceExp)s).l,sc)&&onlyReads((cast(SliceExp)s).r,sc));
	}
	private static bool sameSource(Expression a,Expression b){ // (so that most replacements need no further analysis)
		if(auto x=cast(Identifier)a){ auto y=cast(Identifier)b; return y&&nameOf(x)==nameOf(y); }
		if(cast(LiteralExp)a) return cast(LiteralExp)b&&a==b;
		if(typeid(a) !is typeid(b)) return false;
		Expression[] ca,cb;
		foreach(c;a.components) ca~=c;
		foreach(c;b.components) cb~=c;
		return ca.length&&ca.length==cb.length&&zip(ca,cb).all!(p=>p[0]&&p[1]&&sameSource(p[0],p[1]));
	}
	private static bool throughSlice(Access a){ return a.steps.length&&a.steps[0..$-1].any!(s=>!!cast(SliceExp)s); } // (e.g., `x[0..2][1]`, see `componentThroughSlices`)
	private static bool usesPart(Access a,Access[] replaced){ // (whether `a` may be a part of a replaced component that is not a component of the same depth with another index)
		if(replaced.any!(w=>sameSource(w.e,a.e))) return false;
		foreach(w;replaced){
			if(a.steps.length<w.steps.length) continue;
			auto s=a.steps[w.steps.length-1];
			if(a.steps.length>w.steps.length&&sameSource(s,w.e)||cast(SliceExp)w.e||cast(SliceExp)s) return true;
		}
		return false;
	}
	private Expression analyzed(Expression e){
		if(e.isSemCompleted()) return e;
		auto r=expressionSemantic(e.copy(),expSemContext(sc,ConstResult.yes,InType.no));
		return r.isSemCompleted()?r:null;
	}
	private static bool isInteger(Expression e){ return e&&e.type&&isSubtype(e.type,ℤt(true)); }
	private bool same(Expression a,Expression b){
		if(!a||!b) return false;
		auto ca=a.asIntegerConstant(true),cb=b.asIntegerConstant(true);
		if(ca&&cb) return ca.get()==cb.get();
		return guaranteedSameValues(a,b,loc,sc,InType.no);
	}
	private Expression end(ref Part p){ // (null if it is not known, e.g., for a quantum index)
		if(!p.r&&isInteger(p.l)) p.r=analyzed(mk!AddExp(p.l.loc,p.l,LiteralExp.makeInteger(1)));
		return p.r;
	}
	private bool parts(Access[] as,size_t depth,ref Part[] r){ // (the parts of a component at `depth` that `as` access)
		foreach(a;as){
			Part p;
			if(auto idx=cast(IndexExp)a.steps[depth]){
				p.isIndex=true;
				p.l=analyzed(idx.a);
				if(!p.l) return false;
			}else if(auto sl=cast(SliceExp)a.steps[depth]){
				if(a.steps.length!=depth+1) return false;
				p.l=analyzed(sl.l),p.r=analyzed(sl.r);
				if(!isInteger(p.l)||!isInteger(p.r)) return false;
			}else return false;
			auto i=r.countUntil!(q=>q.isIndex==p.isIndex&&same(q.l,p.l)&&(p.isIndex||same(q.r,p.r)));
			if(i<0){ i=r.length; r~=p; }
			r[i].accesses~=a;
		}
		return true;
	}
	private static Expression componentType(Expression type,ref Part p){
		if(auto vt=cast(VectorTy)type) return vt.next;
		if(auto at=cast(ArrayTy)type) return at.next;
		auto tt=cast(TupleTy)type,c=p.l.asIntegerConstant(true);
		return tt&&c&&0<=c.get()&&c.get()<tt.length?tt[cast(size_t)c.get()]:null;
	}
	private static Expression lengthOf(Expression type){
		if(auto vt=cast(VectorTy)type) return vt.num;
		if(auto tt=cast(TupleTy)type) return LiteralExp.makeInteger(tt.length);
		return null;
	}
	private static string source(Expression e){ return e.loc.rep.length?imported!"ast.callfailure".stripParens(e.loc).rep:e.toString(); }
	private Expression leaf(Access[] as,Mode mode){
		if(mode==Mode.replaced) return as[0].e.copy();
		if(mode==Mode.pattern){
			auto name=freshName();
			foreach(a;as) a.name=name;
			bound~=as;
			setComponentName(name,source(as[0].e));
		}
		return mk!Identifier(as[0].e.loc,as[0].name);
	}
	private Expression joined(Expression type,Part[] ps,size_t depth,Mode mode){ // (of adjacent parts of a component of type `type`)
		auto isTuple=!!cast(TupleTy)type,annotate=mode==Mode.pattern&&ps.count!(p=>!p.isIndex)>1;
		Expression r=null;
		Expression[] components;
		void append(Expression e){ r=r?mk!CatExp(loc,r,e):e; }
		void flush(){
			if(!components.length) return;
			append(isTuple?mk!TupleExp(components[0].loc,components):mk!VectorExp(components[0].loc,components));
			components=[];
		}
		foreach(ref p;ps){
			if(p.isIndex){
				auto c=composed(componentType(type,p),p.accesses,depth+1,mode);
				if(!c) return null;
				components~=c;
				continue;
			}
			flush();
			auto e=leaf(p.accesses,mode);
			if(annotate){ // (the lengths determine where it is split)
				auto sl=new SliceExp(null,p.l,p.r),stype=sliceType(type,sl);
				if(!stype) return null;
				e=mk!TypeAnnotationExp(e.loc,e,stype,TypeAnnotationType.annotation);
			}
			append(e);
		}
		flush();
		return r;
	}
	private Expression composed(Expression type,Access[] as,size_t depth,Mode mode){ // (a component of type `type` from the accesses that cover it, or null if they do not)
		if(!type||!as.length) return null;
		auto wholes=as.filter!(a=>a.steps.length==depth).array,inner=as.filter!(a=>a.steps.length>depth).array;
		if(!inner.length) return leaf(wholes,mode);
		if(wholes.length&&mode==Mode.replaced) return null;
		type=unfoldTypeVariable(type);
		Part[] ps;
		auto length=lengthOf(type);
		if(!length||!parts(inner,depth,ps)) return null;
		auto from=LiteralExp.makeInteger(0);
		if(mode==Mode.pattern){
			auto r=split(type,ps,from,length,depth);
			if(r) foreach(a;wholes){
				a.value=composed(type,inner,depth,Mode.value);
				bound~=a;
			}
			return r;
		}
		auto covering=cover(ps,from,length,depth);
		return covering.length&&(mode==Mode.value||covering.length==ps.length)?joined(type,covering,depth,mode):null;
	}
	private Expression split(Expression type,Part[] ps,Expression from,Expression to,size_t depth,Part[] larger=[]){ // (the pattern for the part from `from` to `to` of a component of type `type` that defines variables for the smallest ones of the parts `ps`, which also give the values of the larger ones, or null if they do not cover it)
		auto covering=cover(ps,from,to,depth);
		if(!covering.length) return null;
		auto r=joined(type,covering,depth,Mode.pattern);
		if(!r) return null;
		foreach(ref p;ps~larger){
			if(p.isIndex||covering.any!(q=>q.accesses is p.accesses)) continue;
			if(same(p.l,p.r)){ // (an empty slice, e.g., `x[1..x.length]` for `x:𝔹^1`)
				auto sl=new SliceExp(null,p.l,p.r),empty=sliceType(type,sl);
				if(empty) foreach(a;p.accesses){
					a.value=mk!TypeAnnotationExp(a.e.loc,mk!VectorExp(a.e.loc,(Expression[]).init),empty,TypeAnnotationType.annotation);
					bound~=a;
				}
				continue;
			}
			auto i=covering.countUntil!(q=>same(q.l,p.l));
			if(i<0) continue;
			auto j=i;
			while(j<covering.length&&!same(end(covering[j]),p.r)) j++;
			if(j<covering.length) foreach(a;p.accesses){
				a.value=joined(type,covering[i..j+1],depth,Mode.value);
				bound~=a;
			}
		}
		return r;
	}
	private Part[] cover(Part[] ps,Expression from,Expression to,size_t depth){ // (the adjacent parts from `from` to `to`, the smallest ones, or null)
		Part[] r;
		for(auto at=from;!same(at,to);at=end(r[$-1])){
			ptrdiff_t i=-1;
			if(at) foreach(j,ref p;ps){
				if(!same(p.l,at)||same(p.r,at)) continue;
				if(i<0||p.isIndex&&!ps[i].isIndex||!p.isIndex&&!ps[i].isIndex&&guaranteedOrderedValues(p.r,ps[i].r,true,loc,sc,InType.no)) i=j;
			}
			if(at) if(auto x=ps.find!(p=>!p.isIndex&&guaranteedOrderedValues(p.l,at,false,loc,sc,InType.no)&&guaranteedOrderedValues(at,p.r,true,loc,sc,InType.no)&&(i<0||guaranteedOrderedValues(to,p.r,true,loc,sc,InType.no)))) if(x.length&&(i<0||x[0].accesses is ps[i].accesses)){
				exceeding=x[0].accesses[0];
				return null;
			}
			if(i<0||r.length==ps.length){
				if(at&&!missing&&ps.length&&ps[0].accesses.length){
					auto a=ps[0].accesses[0],c=at.asIntegerConstant(true);
					auto e=depth?a.steps[depth-1].copy():mk!Identifier(a.e.loc,variable(a));
					missing=mk!IndexExp(a.e.loc,e,c?LiteralExp.makeInteger(c.get()):at.eval());
				}
				return null;
			}
			r~=ps[i];
		}
		return r;
	}
	private bool add(lazy Expression pattern,lazy Expression value){
		bound=[];
		auto p=pattern;
		if(!p) return false;
		auto accesses=bound,v=value;
		if(!v) return false;
		regions~=Region(p,v,accesses);
		return true;
	}
	private static bool isSame(ref Part p,ref Part q,scope bool delegate(Expression,Expression) same){ return p.isIndex==q.isIndex&&same(p.l,q.l)&&(p.isIndex||same(p.r,q.r)); }
	private bool solve(Expression type,Access[] replaced,Access[] accessed,size_t depth){ // (of a component of type `type` at `depth`; false if the accesses do not cover what is replaced)
		if(!accessed.length||!type) return false;
		auto wr=replaced.count!(a=>a.steps.length==depth),wa=accessed.count!(a=>a.steps.length==depth);
		if(wr){
			if(wa==accessed.length) return true; // (consumed as a whole)
			if(replaced.length==1&&add(composed(type,accessed,depth,Mode.pattern),leaf(replaced,Mode.replaced))||wa) return true;
			incomplete=replaced;
			return false;
		}
		if(wa) return add(composed(type,accessed,depth,Mode.pattern),composed(type,replaced,depth,Mode.replaced));
		type=unfoldTypeVariable(type);
		Part[] rs,as;
		if(!parts(replaced,depth,rs)||!parts(accessed,depth,as)) return false;
		Part[] rest;
		foreach(ref p;rs){
			auto i=as.countUntil!(q=>isSame(p,q,&same));
			if(i<0){ rest~=p; continue; }
			if(!p.isIndex){ // (or its parts, which the right-hand side also uses)
				if(as.length>1) add(split(type,as[0..i]~as[i+1..$],p.l,p.r,depth,[as[i]]),leaf(p.accesses,Mode.replaced));
				continue;
			}
			if(!solve(componentType(type,p),p.accesses,as[i].accesses,depth+1)) return false;
			as=as[0..i]~as[i+1..$];
		}
		while(rest.length){ // (adjacent replaced parts)
			auto chain=[rest[0]];
			rest=rest[1..$];
			for(bool grown=true;grown;){
				grown=false;
				foreach(i,ref p;rest){
					if(same(end(chain[$-1]),p.l)) chain~=p;
					else if(same(end(p),chain[0].l)) chain=p~chain;
					else continue;
					rest=rest[0..i]~rest[i+1..$];
					grown=true;
					break;
				}
			}
			auto to=end(chain[$-1]);
			if(!to||!add(split(type,as,chain[0].l,to,depth),joined(type,chain,depth,Mode.replaced))){
				foreach(ref p;chain) incomplete~=p.accesses;
				return false;
			}
		}
		return true;
	}
	private Expression rewritten(Expression e,Region[] rs){ // (splits the replaced components as close to the accesses as the tuples and vectors of the right-hand side allow)
		bool contains(Expression x,ref Region r){
			foreach(s;x.subexpressions) if(r.consumed.any!(a=>a.e is s)) return true;
			return false;
		}
		auto tpl=cast(TupleExp)e,vec=cast(VectorExp)e;
		auto components=tpl?tpl.e:vec?vec.e:null;
		Region[] outer;
		auto inner=new Region[][](components.length);
		foreach(ref r;rs){
			size_t n=0,at=0;
			foreach(i,c;components) if(contains(c,r)){ n++; at=i; }
			if(n==1) inner[at]~=r;
			else outer~=r;
		}
		Expression r;
		if(inner.any!(x=>!!x.length)){
			auto nes=components.enumerate.map!(x=>rewritten(x.value,inner[x.index])).array;
			r=tpl?mk!TupleExp(e.loc,nes):mk!VectorExp(e.loc,nes);
		}else{
			Expression.CopyArgs cargs;
			cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
				foreach(ref g;regions) foreach(a;g.consumed) if(a.e is x) return a.value?a.value.copy():mk!Identifier(x.loc,a.name);
				return null;
			};
			r=e.copy(cargs);
		}
		if(!outer.length) return r;
		auto splits=outer.map!(g=>cast(Expression)mk!(BinaryExp!(Tok!":="))(e.loc,g.pattern,g.value)).array;
		return mk!LetExp(e.loc,mk!CompoundExp(e.loc,splits),r);
	}
	private void report(Access[] accessed){ // (replaced components of which the right-hand side only consumes parts, unless it only uses other components, see `checkIndexReplacement`)
		static bool isPart(Access a,Access w){ return a.steps.length>w.steps.length||a.steps.length==w.steps.length&&(cast(SliceExp)a.e||cast(SliceExp)w.e); } // (not another index, which may alias, see `indexReplacementAliasError`)
		auto uses=accessed.filter!(a=>incomplete.any!(w=>isPart(a,w)&&!guaranteedDisjointComponents(w.e,a.e.copy(),loc,sc,InType.no))).array;
		if(!uses.length) return;
		if(exceeding){
			failed=true;
			sc.handler.suppress--;
			scope(exit) sc.handler.suppress++;
			sc.error(format("`%s` contains components that are not replaced",source(exceeding.e)),exceeding.e.loc);
			sc.note(format("only %s %s replaced here",listed(incomplete),incomplete.length==1?"is":"are"),incomplete[0].e.loc);
			return;
		}
		auto w=incomplete[0];
		if(missing) foreach(x;incomplete) if(guaranteedOverlappingComponents(x.e,missing,loc,sc,InType.no)) w=x;
		failed=true;
		sc.handler.suppress--;
		scope(exit) sc.handler.suppress++;
		sc.error("replaced component must be consumed in right-hand side",w.e.loc);
		size_t n;
		auto list=listed(uses,&n);
		sc.note(format("only %s %s used here%s",list,n==1?"is":"are",missing?format(", but not `%s`",missing):""),uses[0].e.loc);
	}
	private static string listed(Access[] as,size_t* n=null){ // (for messages)
		string[] texts;
		foreach(a;as){ auto s=format("`%s`",source(a.e)); if(!texts.canFind(s)) texts~=s; }
		if(n) *n=texts.length;
		return texts.length==1?texts[0]:texts.length<=4?texts[0..$-1].join(", ")~" and "~texts[$-1]:format("%s and %s other components",texts[0..3].join(", "),texts.length-3);
	}
	bool regroup(ref Expression rhs){ // (false if there is nothing to split)
		if(auto ite=cast(IteExp)rhs){ // (each branch consumes the replaced components)
			if(!ite.then||!ite.othw||ite.then.s.length!=1||ite.othw.s.length!=1) return false;
			auto then=ite.then.s[0],othw=ite.othw.s[0];
			auto r=regroup(then);
			if(regroup(othw)) r=true;
			if(r) rhs=mk!IteExp(ite.loc,ite.cond.copy(),mk!CompoundExp(ite.then.loc,[then is ite.then.s[0]?then.copy():then]),mk!CompoundExp(ite.othw.loc,[othw is ite.othw.s[0]?othw.copy():othw]));
			return r;
		}
		if(auto le=cast(LetExp)rhs) if(le.forgetPatternVars) return false; // (see `getPatternComponentForgets`)
		loc=rhs.loc;
		auto previous=regions;
		regions=[];
		scope(exit) regions=previous~regions;
		foreach(crepls;sc.localComponentReplacementsByDecl()){
			Access[] replaced,accessed;
			foreach(ref crepl;crepls) if(crepl.write&&!crepl.read&&!crepl.write.isSemError()) replaced~=accessOf(crepl.write);
			if(!replaced.length||replaced.any!(a=>!a)) continue;
			auto id=getIdFromComponent(crepls.find!(c=>c.write&&!c.read&&!c.write.isSemError()).front.write);
			if(!id||!id.meaning||!collect(rhs,nameOf(id),accessed)||!accessed.length) continue;
			if(accessed.any!throughSlice||crepls.any!(c=>!!c.original)) continue;
			if(replaced.all!(a=>accessed.any!(b=>sameSource(a.e,b.e)))&&!accessed.any!(b=>usesPart(b,replaced))) continue;
			if(!accessed.all!(a=>analyzable(a,sc))) continue;
			auto preState=sc.getStateSnapshot(true);
			sc.handler.suppress++;
			auto n=regions.length;
			missing=null;
			incomplete=[];
			exceeding=null;
			if(!solve(rescope(typeForDecl(id.meaning),sc),replaced,accessed,0)){
				regions=regions[0..n];
				report(accessed);
			}
			sc.handler.suppress--;
			sc.restoreStateSnapshot(preState);
		}
		if(!regions.length) return false;
		rhs=rewritten(rhs,regions);
		return true;
	}
	private enum ArgumentUse{ unknown, read, consumed }
	private static ArgumentUse argumentUse(Expression callee,size_t i,size_t n,Scope sc){ // (what the function that the unanalyzed expression `callee` stands for does with the `i`-th of its `n` arguments)
		for(;;){
			if(auto idx=cast(IndexExp)callee) callee=idx.e; // (e.g., `f[n]`)
			else if(auto ce=cast(CallExp)callee){
				if(!ce.isSquare) return ArgumentUse.unknown;
				callee=ce.e;
			}else break;
		}
		auto id=cast(Identifier)callee;
		auto decl=id?sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null):null;
		if(auto fd=cast(FunctionDef)decl) if(cast(TopScope)fd.scope_&&fd.sstate==SemState.initial) reportingErrorsOf(fd,functionDefSemantic(fd,fd.scope_)); // (its call needs its type anyway)
		auto type=decl?typeForDecl(decl):null;
		auto ft=type?cast(ProductTy)type:null;
		while(ft&&ft.isSquare) ft=cast(ProductTy)ft.cod;
		if(!ft||ft.nargs!=(ft.isTuple?n:1)) return ArgumentUse.unknown;
		return ft.isConst[ft.isTuple?i:0]?ArgumentUse.read:ArgumentUse.consumed;
	}
	private static Expression[] consumedComponents(Expression e,Scope sc){ // (of variables, by the unanalyzed expression `e`)
		if(auto a=accessOf(e)) return a.steps.length&&!e.byRef?[e]:[]; // (not those that a replacement of components takes out, see `buildIndexReplacements`)
		if(auto tae=cast(TypeAnnotationExp)e) return consumedComponents(tae.e,sc);
		if(auto cat=cast(CatExp)e) return consumedComponents(cat.e1,sc)~consumedComponents(cat.e2,sc);
		Expression[] r;
		if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) r~=consumedComponents(c,sc);
		if(auto vec=cast(VectorExp)e) foreach(c;vec.e) r~=consumedComponents(c,sc);
		if(auto ce=cast(CallExp)e) if(!ce.isSquare){
			auto tpl=cast(TupleExp)ce.arg;
			auto args=tpl?tpl.e:[ce.arg];
			foreach(i,arg;args) if(auto c=consumedComponents(arg,sc)) if(isBuiltInCall(ce)==BuiltIn.move||argumentUse(ce.e,i,args.length,sc)==ArgumentUse.consumed) r~=c;
		}
		return r;
	}
	static string[2] unconsumed; // (a variable of which the expression under analysis only consumes some components, and another one of its components, for messages)
	static void explainUnconsumed(Identifier id,Location loc,Scope sc){
		if(!unconsumed[0]||unconsumed[0]!=nameOf(id).str) return;
		sc.note(format("the components can only be consumed together, but `%s` is not consumed here",unconsumed[1]),loc);
		unconsumed=typeof(unconsumed).init; // (once)
	}
	static bool consumeVariables(ref Expression e,Scope sc){ // (the expression `e` whose value is consumed splits the variables whose components it consumes completely, e.g., `let [a,b]:=x in (H(b),a)` for `(H(x[1]),x[0])` with `x:𝔹^2`; false if there are none: other components cannot be consumed)
		if(cast(LiteralExp)e||cast(Identifier)e) return false;
		if(auto ite=cast(IteExp)e){
			if(!ite.then||!ite.othw||ite.then.s.length!=1||ite.othw.s.length!=1) return false;
			auto then=ite.then.s[0],othw=ite.othw.s[0];
			auto r=consumeVariables(then,sc);
			if(consumeVariables(othw,sc)) r=true;
			if(r) e=mk!IteExp(ite.loc,ite.cond.copy(),mk!CompoundExp(ite.then.loc,[then is ite.then.s[0]?then.copy():then]),mk!CompoundExp(ite.othw.loc,[othw is ite.othw.s[0]?othw.copy():othw]));
			return r;
		}
		unconsumed=typeof(unconsumed).init;
		auto consumed=consumedComponents(e,sc);
		if(!consumed.length||sc.getWithTransConsumption()||sc.getWithTransTrial()) return false; // (a `with` transformation borrows the components)
		SetX!Id names;
		foreach(x;consumed) names.insert(variable(accessOf(x)));
		auto r=ComponentRegrouping(sc,e.loc);
		foreach(n;names){
			auto decl=cast(VarDecl)sc.lookup(mk!Identifier(e.loc,n),false,true,Lookup.probing,null);
			auto type=decl?rescope(typeForDecl(decl),sc):null; // (e.g., `[X(x[0])]` consumes `x:𝔹^(n+1)` in the branch of `if n=0`)
			if(!type||type.isClassical()||decl.isConst||sc.versionComponentReplacements(decl).length) continue;
			Access[] accessed;
			if(!collect(e,n,accessed)||accessed.any!throughSlice||!accessed.all!(a=>analyzable(a,sc))) continue;
			auto preState=sc.getStateSnapshot(true);
			sc.handler.suppress++;
			auto m=r.regions.length;
			auto id=expressionSemantic(mk!Identifier(e.loc,n),expSemContext(sc,ConstResult.yes,InType.no));
			auto whole=new Access;
			whole.e=mk!Identifier(accessed[0].e.loc,n);
			bool consumes(Access a){ return consumed.any!(x=>x is a.e); }
			bool solves(Access[] accessed){
				r.missing=null;
				r.incomplete=[];
				r.exceeding=null;
				if(r.solve(type,[whole],accessed,0)) return true;
				if(r.missing&&accessed.all!(a=>!!a.steps.length)) unconsumed=[n.str,text(r.missing)];
				return false;
			}
			bool taken(){ // (it consumes all components, and does not read them in other ways)
				if(!solves(accessed.filter!consumes.array)) return false;
				r.regions=r.regions[0..m];
				return solves(accessed);
			}
			bool computable(){ // (a variable that can be computed again is duplicated implicitly)
				auto aid=cast(Identifier)unwrap(id);
				if(!aid||!aid.meaning) return true;
				auto dep=getDependency(id,sc);
				sc.pushUp(dep,dependencyDecl(aid,sc)); // (see `expressionSemanticImpl(IndexExp)`)
				return !dep.isTop;
			}
			if(!id.isSemCompleted()||computable()||!taken()) r.regions=r.regions[0..m];
			sc.handler.suppress--;
			sc.restoreStateSnapshot(preState);
		}
		if(!r.regions.length) return false;
		e=r.rewritten(e,r.regions);
		return true;
	}
	void check(ABinaryExp be){ // (the analyzed right-hand side consumes all parts: the analysis does not report this for classical ones, e.g., for `x[0]:=[x[0][1]+x[0][0],0];`)
		if(be.e2.isSemError()) return;
		SetX!Expression defined;
		foreach(x;be.e2.subexpressions) if(auto de=cast(DefineExp)x) foreach(y;de.e1.subexpressions) defined.insert(y);
		SetX!Id read,consumed;
		foreach(x;be.e2.subexpressions) if(auto id=cast(Identifier)x) if(id !in defined&&id.type&&id.type.isClassical()){
			if(id.constLookup||id.implicitDup) read.insert(nameOf(id));
			else consumed.insert(nameOf(id));
		}
		foreach(ref g;regions) foreach(a;g.consumed){
			if(a.value||a.name !in read||a.name in consumed) continue;
			sc.error("replaced component must be consumed in right-hand side",be.e1.loc);
			sc.note(format("`%s` is only read here",source(a.e)),a.e.loc);
			suggestUpdate(be,be.e2,null,null,sc);
			be.e2.setSemForceError();
			return;
		}
	}
}
static if(language==silq)
private void suggestUpdate(ABinaryExp be,Expression value,Expression type,Expression component,Scope sc){ // (for a definition or an assignment `be` of a variable or a component whose value only reads the old one: the update that it appears to intend, e.g., `x[2] += 1` for `x[2]:=x[2]+1`, otherwise an assignment if the old value is classical; `value`: the analyzed right-hand side; `type`: of the old value, `null` if it is classical and there is no such update; `component`: which one `be` replaces)
	import ast.callfailure:stripParens;
	auto old=stripParens(be.e1.loc).rep;
	void suggest(string operator,Location operand){
		if(!old.length||!operand.rep.length||old.length+operand.rep.length>70||operand.rep.canFind('\n')) return;
		sc.note(format("did you mean to write `%s %s %s`?",old,operator,operand.rep),be.loc);
	}
	bool isOld(Expression e){ return old.length&&stripParens(e.loc).rep==old; }
	auto variable=component?getIdFromComponent(component):cast(Identifier)unwrap(be.e1);
	bool readsOld(Expression e){ // (maybe)
		if(isOld(e)) return true;
		if(cast(IndexExp)e||cast(SliceExp)e){
			auto id=getIdFromComponent(e);
			if(component&&id&&variable&&id.id==variable.id&&guaranteedDisjointComponents(component.copy(),e.copy(),be.loc,sc,InType.no)) return false;
		}
		if(auto id=cast(Identifier)e) return variable&&id.id==variable.id;
		if(auto fe=cast(FieldExp)e) if(fe.f.name=="length") return false;
		foreach(c;e.components) if(readsOld(c)) return true;
		return false;
	}
	bool update(string op)(){
		auto e=cast(BinaryExp!(Tok!op))unwrap(value);
		if(!e||!e.type) return false;
		enum commutative=op=="+"||op=="⊕"||op=="⊻"||op=="·";
		auto first=e.e1,operand=e.e2.loc;
		auto operands=[e.e2];
		static if(commutative||op=="~") for(;;){ // (e.g., `x+a+b`)
			auto l=cast(BinaryExp!(Tok!op))first;
			if(!l||l.brackets) break;
			operands~=l.e2;
			operand=l.e2.loc.to(operand);
			first=l.e1;
		}
		if(!isOld(first)){
			if(!commutative||!isOld(e.e2)) return false;
			operands=[e.e1];
			operand=e.e1.loc;
		}
		if(operands.any!readsOld) return false;
		static if(op=="·"||op=="/") if(!operands.all!((x){
			if(!x.type) return false;
			auto zmod=isℤmodTy(x.type);
			return zmod&&zmod.isStar;
		})) return false; // (see `isInvertibleOpAssignExp`)
		if(type.isClassical()?(isFixedIntTy(e.type)||isℤmodTy(e.type))&&!joinTypes(type,e.type):!isSubtype(e.type,type)) return false; // (see `opAssignExpSemantic`)
		suggest(op=="·"?"*=":op~"=",stripParens(operand));
		return true;
	}
	if(type){
		static foreach(op;["+","-","sub","~","⊕","⊻","·","/"]) if(update!op()) return;
	}
	if(!type||type.isClassical()) suggest("=",be.e2.loc);
}
static if(language==silq)
private void explainUnconsumedComponent(ABinaryExp be,Scope.DeclProp.ComponentReplacement crepl,Scope sc){ // (the right-hand side only reads the component, e.g., `x[2]` in `x[2]:=x[2]+1;`)
	Identifier read=null;
	foreach(x;be.e2.subexpressions) if(auto id=cast(Identifier)x) if(id.id==crepl.name&&(!id.scope_||id.scope_.getFunction() is sc.getFunction())){ read=id; break; }
	string reason;
	if(read) foreach(x;be.e2.subexpressions){
		if(auto ce=cast(CallExp)x){
			auto ft=ce.e.type?cast(ProductTy)ce.e.type:null;
			if(!ft||ft.isSquare!=ce.isSquare) continue;
			auto tpl=ft.isTuple?cast(TupleExp)ce.arg:null;
			foreach(i;0..ft.nargs){
				auto arg=tpl?tpl.length==ft.nargs?tpl.e[i]:null:ft.nargs==1?ce.arg:null;
				if(!arg||unwrap(arg) !is read||!ft.isConst[i]) continue;
				auto fd=cast(Identifier)unwrap(ce.e);
				reason=fd&&ft.names[i].str.length?format(", as `%s` is a `const` parameter of `%s`",ft.names[i],fd.displayName):", as it is a `const` argument";
			}
		}else if(auto op=cast(ABinaryExp)x){
			if(!cast(CatExp)x&&(unwrap(op.e1) is read||unwrap(op.e2) is read)) reason=", as operators do not consume their operands";
		}else if(cast(UNotExp)x||cast(UMinusExp)x||cast(UBitNotExp)x) if(unwrap((cast(AUnaryExp)x).e) is read) reason=", as operators do not consume their operands";
	}
	if(read) sc.note(format("it is only read here%s",reason),read.loc);
	auto lhs=cast(Identifier)be.e1,decl=sc.rnsymtab.get(crepl.name,null),type=decl?typeForDecl(decl):null;
	if(lhs&&lhs.id==crepl.name&&type) suggestUpdate(be,be.e2,type,crepl.write,sc);
}
static if(language==silq)
void checkIndexReplacement(Expression be,Scope sc,bool reported=false){ // (`reported`: the right-hand side only consumes parts of a component, see `ComponentRegrouping`)
	auto inType=InType.no;
	auto lhs=cast(ABinaryExp)be?(cast(ABinaryExp)be).e1:null, rhs=cast(ABinaryExp)be?(cast(ABinaryExp)be).e2:null;
	auto creplss=sc.localComponentReplacementsByDecl();
	foreach(crepls;creplss){
		auto indicesToReplace=crepls.map!(x=>x.write).filter!(x=>!!x).array;
		assert(indicesToReplace.all!(x=>!!getIdFromComponent(x)));
		foreach(i;0..indicesToReplace.length){
			auto idx1=indicesToReplace[i];
			if(idx1.isSemError()) continue;
			foreach(j;i+1..indicesToReplace.length){
				auto idx2=indicesToReplace[j];
				// (scope will handle this)
				if(idx2.isSemError()) continue;
				if(!guaranteedDisjointAccesses(idx1,idx2,be.loc,sc,inType)){ // (also within the bounds of slices, see `IndexExp.throughSlices`)
					if(!erroneousComponentAccess(rhs,idx2)) // (error recovery: the right-hand side may swap them, e.g., `(x[i],x[j]):=(x[j],x[tqx(i)])`, see `swapSemantic`)
						componentOverlapError(idx1,idx2,sc);
					idx2.setSemError();
					//return;
				}
			}
		}
		foreach(crepl;crepls){
			if(crepl.write&&!crepl.read){
				if(!reported&&!erroneousComponentAccess(rhs,crepl.write)&&!erroneousComponentAccess(lhs,crepl.write)){
					sc.error("replaced component must be consumed in right-hand side", crepl.write.loc);
					if(rhs) explainUnconsumedComponent(cast(ABinaryExp)be,crepl,sc);
				} // (error recovery: the right-hand side may consume it, e.g., `a[i]:=H(a[j])` with an undefined `j`, or it does not as the aggregate is erroneous, e.g., `a[0]` in `(a[0],a[tqx(1)]):=(a[1],a[0])`, see `defineLhsSemanticImpl(IndexExp)`)
				crepl.write.setSemError();
				be.setSemError();
				if(auto d=sc.rnsymtab.get(crepl.name,null)) sc.symtabRemove(d); // (avoids redefinition error)
			}
		}
	}
}

void finishIndexReplacement(Expression be,Scope sc,AAssignExp.Replacement[]* replacements=null){
	auto inType=InType.no;
	auto context=expSemContext(sc,ConstResult.yes,inType);

	auto crepls=sc.localComponentReplacements();
	scope(exit) sc.resetLocalComponentReplacements();
	static if(language==silq)
	if(!replacements)
		foreach(crepl;crepls){
			// a component that was read (or may have been read) as `const`
			// for its last access cannot be written back (the evaluation
			// order of the right-hand side decides whether this is valid)
			if(!crepl.write||!crepl.constRead) continue;
			if(crepl.write.isSemError()) continue;
			if(guaranteedSameLocations(crepl.write,crepl.constRead,crepl.constRead.loc,sc,InType.no)){
				sc.error("cannot write back component that was read as `const`",crepl.write.loc);
				sc.note("component was read as `const` here",crepl.constRead.loc);
			}else{
				sc.error("cannot write back component that may have been read as `const`",crepl.write.loc);
				sc.note("component may have been read as `const` here",crepl.constRead.loc);
			}
		}
	auto indicesToReplace=crepls.map!(x=>x.write).filter!(x=>!!x).array;
	assert(indicesToReplace.all!(x=>!!getIdFromComponent(x)));
	ArrayConsumer consumer;
	if(replacements) consumer.recordReplacementsInto(replacements);
	foreach(theIndex;indicesToReplace)
		consumer.consumeArray(theIndex,context);
	consumer.redefineArrays(be,sc);
	if(consumer.failed) be.setSemForceError();
	foreach(theIndex;indicesToReplace)
		if(!theIndex.isSemError())
			theIndex.sstate = SemState.completed; // TODO
	foreach(idx;indicesToReplace)
		if(auto id=getIdFromComponent(idx))
			if(id.meaning&&id.meaning.rename)
				id.id=id.meaning.rename.id;
}

IndexExp getBaseIndex(IndexExp e){
	if(cast(Identifier)unwrap(e.e)) return e;
	if(auto idx=cast(IndexExp)unwrap(e.e)) return getBaseIndex(idx);
	return null;
}

Expression replaceBaseIndex(T)(T e,Expression newBase)if(is(T==IndexExp)||is(T==TypeAnnotationExp)){
	static if(is(T==IndexExp)) if(cast(Identifier)unwrap(e.e)) return newBase;
	if(auto tae=cast(TypeAnnotationExp)e.e){
		if(auto ne=replaceBaseIndex(tae,newBase)){
			e.e=ne;
			return e;
		}
	}
	if(auto idx=cast(IndexExp)e.e){
		if(auto ne=replaceBaseIndex(idx,newBase)){
		   e.e=ne;
		   return e;
		}
	}
	return null;
}

Scope.DeclProp.ComponentReplacement[][] unnestComponentReplacements(Scope.DeclProp.ComponentReplacement[][] creplss,Location loc,Scope sc){
	Scope.DeclProp.ComponentReplacement[][] result;
	foreach(crepls;creplss){
		void doIt(Scope.DeclProp.ComponentReplacement[] crepls){
			Scope.DeclProp.ComponentReplacement[] curGroup;
			static struct MapEntry{
				IndexExp idx;
				Id name;
			}
			MapEntry[] entries;
			Scope.DeclProp.ComponentReplacement[][] newGroups;
			foreach(crepl;crepls){
				assert(!!crepl.write);
				auto iw=cast(IndexExp)crepl.write;
				auto idx=iw?getBaseIndex(iw):null;
				if(!iw||idx is iw){ // (a slice is of a variable, see `defineLhsSemanticImpl(SliceExp)`)
					curGroup~=crepl;
					continue;
				}
				assert(!!idx);
				auto nname=freshName();
				auto outer=Scope.DeclProp.ComponentReplacement(idx,nname);
				outer.checks=crepl.checks; // (of the bounds of slices through which the component is accessed, before it is replaced, see `buildIndexReplacements`)
				curGroup~=outer;
				auto id=mk!Identifier(idx.loc,nname);
				auto nidx=cast(IndexExp)replaceBaseIndex(iw.copy(),id);
				assert(!!nidx,text(crepl.write," ",id));
				auto ncrepl=Scope.DeclProp.ComponentReplacement(nidx,crepl.name);
				bool ok=false;
				foreach(i,entry;entries){
					if(guaranteedSameLocations(entry.idx,idx,loc,sc,InType.no)){
						newGroups[i]~=ncrepl;
						ok=true;
						break;
					}
				}
				if(!ok){
					entries~=MapEntry(nidx,nname);
					newGroups~=[ncrepl];
				}
			}
			bool ok=false;
			foreach(i;0..curGroup.length){
				foreach(j;i+1..curGroup.length){
					auto a=curGroup[i],b=curGroup[j];
					assert(a.write&&b.write);
					if(a.write.isSemError()||b.write.isSemError())
						continue;
					if(!guaranteedDifferentLocations(a.write,b.write,loc,sc,InType.no)){
						if(guaranteedSameLocations(a.write,b.write,loc,sc,InType.no)){
							sc.error("aliasing of partial index expression not supported yet by component-splitting lowering pass",b.write.loc);
						}else{
							sc.error("potential aliasing of partial index expression not supported yet by component-splitting lowering pass",b.write.loc);
						}
						sc.note("other index is here",a.write.loc);
						a.write.setSemError();
						b.write.setSemError();
						ok=false;
					}
				}
				if(!ok) break;
			}

			result~=curGroup;
			foreach(newGroup;newGroups)
				doIt(newGroup);
		}
		doIt(crepls);
	}
	return result;
}

private bool mentionsVersionOf(Expression e,Declaration decl){
	return e.freeIdentifiers.any!(id=>id.meaning&&id.meaning.canonicalSource is decl.canonicalSource);
}
private bool mentionsVersionOf(Identifier[] ids,Declaration decl){ // (`ids`: the free identifiers of the expression)
	return ids.any!(id=>id.meaning&&id.meaning.canonicalSource is decl.canonicalSource);
}
private bool isLiveTypeDependent(Declaration d,Declaration decl){
	auto type=d.typeNoAnalyze();
	if(!type||d.typeWithoutMentions is type) return false;
	if(cast(DeadDecl)d) return false;
	if(d.isSemError()) return false;
	auto ids=type.isSemEvaluated()?d.typeIdentifiers(type):null; // (collected once, as each query for a variable looks at the types of all the others)
	if(type.isSemEvaluated()&&!ids.any!(id=>isVariableMention(id))){ // (e.g., `𝔹`: an analyzed type does not come to mention a variable, see `liveTypeDependent`)
		d.typeWithoutMentions=type;
		return false;
	}
	if(!(type.isSemEvaluated()?mentionsVersionOf(ids,decl):mentionsVersionOf(type,decl))){
		// (or the values of the type variables that it mentions, e.g., `x:t` after `t:=𝔹^n`, see `unfoldTypeVariables`)
		if(type.isSemEvaluated()&&!ids.any!(id=>!!id.typeVariableValue())) return false; // (it mentions no type variable with a value: `unfoldTypeVariables` would return it)
		auto utype=unfoldTypeVariables(type);
		if(utype is type||!mentionsVersionOf(utype,decl)) return false;
	}
	if(d.mergedInto&&isLiveTypeDependent(d.mergedInto,decl)) return false; // consumed by merging; the merged declaration is checked separately (unless the merge weakens the type, e.g., for the next iteration of a loop)
	return true;
}
Expression typeVariableDependency(Declaration decl){ // (the value of a type variable through the values of the type variables that it mentions, e.g., `𝔹^n` for `t` after `s:=𝔹^n; t:=s;`, which can consume `s`)
	auto value=typeVariableValue(decl);
	return value?unfoldTypeVariables(value):null;
}
bool typeVariableValueUnavailable(Declaration decl,Scope sc){ // (the value of a type variable mentions a version that is no longer available at `sc`, e.g., `t` after `t:=𝔹^n; n+=1;`, whose uses then do not look through it)
	auto value=typeVariableDependency(decl);
	return value&&value.freeIdentifiers.any!(id=>id.meaning&&unavailableAt(id.meaning,sc));
}
string typeDependency(Declaration dependent,Declaration decl){ // (the type of `dependent` that depends on `decl`, see `isLiveTypeDependent`)
	auto type=typeForDecl(dependent);
	if(type&&!mentionsVersionOf(type,decl)){
		auto utype=unfoldTypeVariables(type);
		if(utype !is type) return format("type `%s` (`%s`)",type,utype);
	}
	return format("type `%s`",type);
}
private Declaration eachLiveTypeDependent(Declaration decl,SymbolTable rnsymtab,scope bool delegate(Declaration) dg){ // (the live declarations whose types depend on `decl`, until `dg` returns `true`: those of the table, and then of the scope of `decl`)
	foreach(_,d;rnsymtab) if(isLiveTypeDependent(d,decl)&&dg(d)) return d;
	if(decl.scope_&&decl.scope_.rnsymtab!is rnsymtab)
		foreach(_,d;decl.scope_.rnsymtab) if(isLiveTypeDependent(d,decl)&&dg(d)) return d;
	return null;
}
private Declaration eachLiveTypeDependent(Declaration decl,Scope sc,scope bool delegate(Declaration) dg){ // (as for `sc.rnsymtab`, and then among the declarations of the scopes between `sc` and the scope of `decl`, e.g., of the body of a loop that contains a closure that captures `decl`, but only of those whose types may mention variables)
	foreach(d;sc.typeMentioning) if(isLiveTypeDependent(d,decl)&&dg(d)) return d;
	if(decl.scope_&&decl.scope_ !is sc&&decl.scope_.rnsymtab !is sc.rnsymtab)
		foreach(d;decl.scope_.typeMentioning) if(isLiveTypeDependent(d,decl)&&dg(d)) return d;
	if(!decl.scope_||sc is decl.scope_||!sc.isNestedIn(decl.scope_)) return null; // (then so are the scopes between them)
	Scope[] visited; // (the declarations of `sc` and of the scopes visited so far shadow those of the scopes around them, e.g., versions consumed in an inner scope)
	for(auto nsc=cast(NestedScope)sc;nsc;nsc=cast(NestedScope)nsc.parent){
		auto csc=nsc.parent;
		if(!csc||csc is decl.scope_) break;
		foreach(d;csc.typeMentioning){
			auto id=d.getId;
			if(id !in sc.rnsymtab&&!visited.any!(vsc=>id in vsc.rnsymtab))
				if(isLiveTypeDependent(d,decl)&&dg(d)) return d;
		}
		visited~=csc;
	}
	return null;
}
Declaration liveTypeDependent(T)(Declaration decl,T where)if(is(T:Scope)||is(T==SymbolTable)){ // (the first one, see `eachLiveTypeDependent`)
	return eachLiveTypeDependent(decl,where,(Declaration d)=>true);
}
Declaration[] liveTypeDependents(T)(Declaration decl,T where)if(is(T:Scope)||is(T==SymbolTable)){ // (all of them)
	Declaration[] r;
	eachLiveTypeDependent(decl,where,(Declaration d){ if(!r.canFind!((a,b)=>a is b)(d)) r~=d; return false; });
	return r;
}

bool typeConstBlocked(T)(Declaration decl,T where)if(is(T:Scope)||is(T==SymbolTable)){
	return decl.typeConstBlocker!is null||!!liveTypeDependent(decl,where);
}
bool typeConstBlockedInState(Declaration decl,SymbolTable rnsymtab){ // (`rnsymtab` is a state of the scope of `decl`, which may differ from its current state, e.g., before a loop)
	return decl.typeConstBlocker!is null||rnsymtab.anyValue(d=>isLiveTypeDependent(d,decl));
}
Declaration[] liveTypeDependentsInState(Declaration decl,SymbolTable rnsymtab){
	return rnsymtab.byValue.filter!(d=>isLiveTypeDependent(d,decl)).array;
}

void typeConstBlockDecl(Declaration decl,Expression blocker,Scope sc)in{
	assert(!!decl&&blocker&&sc);
}do{
	sc.recordTypeConstBlock(decl);
	decl.typeConstBlocker=blocker;
	sc.pinLastUse(decl);
	assert(!isAssignable(decl,sc));
}

bool isAssignable(Declaration meaning,Scope sc){
	if(meaning.isConst||typeConstBlocked(meaning,sc)||sc.isConst(meaning)) return false;
	for(auto csc=sc;csc !is meaning.scope_&&cast(NestedScope)csc;csc=(cast(NestedScope)csc).parent)
		if(auto fsc=cast(FunctionScope)csc)
			return false;
	return true;
}

void typeConstBlockNote(Declaration decl,Scope sc){
	if(auto dependent=liveTypeDependent(decl,sc)){
		sc.note(format("`%s` cannot be consumed because the %s of live %s `%s` depends on it",decl.name,typeDependency(dependent,decl),dependent.kind,dependent.getName),dependent.loc);
		return;
	}
	if(decl.typeConstBlocker){
		string name;
		if(auto blocker=cast(Declaration)decl.typeConstBlocker) name=blocker.getName;
		if(name.length){ // NB: `if(name)` would only test for null, not for the empty name of an anonymous function
			sc.note(format("`%s` was made `const` because it appeared in type of `%s`",decl.name,name),decl.typeConstBlocker.loc);
		}else{
			if(cast(Declaration)decl.typeConstBlocker||cast(DefineExp)decl.typeConstBlocker){
				sc.note(format("`%s` was made `const` because it appeared in type of local variable",decl.name),decl.typeConstBlocker.loc);
			}else{
				sc.note(format("`%s` was made `const` because it appeared in type of expression",decl.name),decl.typeConstBlocker.loc);
			}
		}
		return;
	}
}

bool isNonConstDecl(Declaration decl,Scope sc,bool allowComponentConstBlocks=false,bool allowRecomputable=false,bool component=false){ // (`component`: for an update of a component of `decl`)
	if(!decl) return false;
	if(decl.isConst||typeConstBlocked(decl,sc))
		return false;
	static if(language==silq)
		if(allowComponentConstBlocks){
			if(sc.hasNonComponentConstBlock(decl)) return false;
			return true;
		}
	if(sc.isConstForUpdate(decl,component)){
		if(allowRecomputable&&sc.canRecompute(decl)){ // (const-blocked reads can be recomputed)
			static if(language==silq) sc.noteDependencyResolved(sc.getDependency(decl)); // (as in `canSplit`)
			return true;
		}
		return false;
	}
	return true;
}

static if(language==silq)
bool constComponentError(Identifier read,Expression write,Location loc,Scope sc){ // (for the replacement of the component `write` of an aggregate that is `const` because of `read`; false if that does not read a component)
	auto c=sc.constComponent(read);
	if(!c) return false;
	auto w=componentText(write),r=componentText(c);
	if(guaranteedSameLocations(c,write,loc,sc,InType.no)) sc.error(format("cannot replace component `%s`, which is `const` here",w),write.loc);
	else if(guaranteedOverlappingComponents(c,write,loc,sc,InType.no)) sc.error(format("cannot replace component `%s`, which overlaps `%s`, which is `const` here",w,r),write.loc);
	else sc.error(format("cannot replace component `%s`, which may overlap `%s`, which is `const` here",w,r),write.loc);
	sc.note(format("`%s` was made `const` here",r),imported!"ast.callfailure".stripParens(c.loc));
	explainOverlap(c,write,write.loc,sc);
	return true;
}
bool checkNonConstDecl(string action,Declaration meaning,Location loc,Scope sc,bool allowComponentConstBlocks=false,bool allowRecomputable=false,bool component=false,Expression write=null){ // (`write`: the component that is replaced) TODO: also use this for variables that were originally forgettable
	if(!meaning) return false;
	if(isNonConstDecl(meaning,sc,allowComponentConstBlocks,allowRecomputable,component)) return true;
	if(!meaning.isSemError()){
		static if(language==silq) if(typeConstBlocked(meaning,sc)){
			auto dependents=liveTypeDependents(meaning,sc);
			if(!openBeforeDependents(meaning,dependents,sc)) copyForTypes(meaning,loc,dependents,sc);
		}
		static if(language==silq) if(write&&!typeConstBlocked(meaning,sc)) if(auto read=sc.isConstForUpdate(meaning,component)) if(constComponentError(read,write,loc,sc)) return false;
		sc.error(text("cannot "~action~" `const` ",meaning.kind," ",meaning.name),loc);
		if(typeConstBlocked(meaning,sc)) typeConstBlockNote(meaning,sc);
		else if(auto read=sc.isConstForUpdate(meaning,component)) sc.note(text(meaning.kind," was made `const` here"), read.loc);
	}
	return false;
}

Expression typeForDeclAnalyzing(Declaration meaning){ // (analyzes a top-level definition referenced before it is defined)
	auto type=typeForDecl(meaning);
	if(!type) if(auto vd=cast(VarDecl)meaning) if(vd.definition){
		reportingErrorsOf(vd,toplevelSemantic(vd.definition,vd.scope_));
		type=typeForDecl(meaning);
	}
	return type;
}

bool checkAssignable(Declaration meaning,Location loc,Scope sc,bool isReversible,bool allowComponentConstBlocks=false,bool component=false,Expression write=null,scope void delegate(Expression) explain=null){ // (`explain`: if the previous value cannot be uncomputed)
	if(!meaning||meaning.isSemError()) return false;
	if(!checkNonConstDecl("assign to",meaning,loc,sc,allowComponentConstBlocks,true,component,write))
		return false;
	static if(language==silq) if(consumesOutsideType(meaning,sc.letTypeBoundary())){ // (the assignment consumes the previous value)
		sc.error(format("cannot consume `%s` in a type",meaning.name),loc);
		return false;
	}
	auto type=typeForDeclAnalyzing(meaning);
	if(!type){
		sc.error("invalid forward reference",loc);
		return false;
	}
	static if(language==silq){
		if(!isReversible&&!type.isClassical()&&!sc.canRecompute(meaning)&&!sc.forgettableUnderFacts(meaning)){
			static if(language==silq) refreshAfterChange(meaning,sc);
			sc.error(format("cannot assign to quantum variable `%s`, as its previous value cannot be uncomputed",meaning.name), loc);
			sc.explainUnforgettable(meaning);
			if(explain) explain(type);
			return false;
		}
	}
	if(isTypeTy(type)&&!isEmpty(type)){
		sc.error(format("cannot assign to type variable `%s`",meaning.name), loc);
		return false;
	}
	for(auto csc=sc;csc !is meaning.scope_&&cast(NestedScope)csc;csc=(cast(NestedScope)csc).parent){
		if(auto fsc=cast(FunctionScope)csc){
			// TODO: what needs to be done to lift this restriction?
			// TODO: method calls are also implicit assignments.
			auto crepls=meaning.scope_.versionComponentReplacements(meaning);
			if(crepls.length){
				sc.error(format("cannot access aggregate `%s` while its components are being replaced",meaning.getName),loc);
				if(crepls[0][1].location) sc.note("replaced component is here",crepls[0][1].location.loc);
				return false;
			}else{
				sc.error("cannot assign to variable in closure context",loc);
				sc.note("declared here",meaning.loc);
				return false;
			}

		}
	}
	return true;
}

Expression updatedType(Expression lhs,Expression rhsty,Expression baseTyOverride=null)in{
	assert(lhs&&lhs.type);
	assert(!!rhsty);
}do{
	if(cast(Identifier)lhs) return rhsty;
	Identifier base;
	Expression[] indices;
	FieldExp field=null;
	SliceExp slice=null; // (of the component that the indices select, see `defineLhsComponentSemantic`)
	void collect(Expression e){
		if(auto id=cast(Identifier)e){ base=id; return; }
		if(auto tae=cast(TypeAnnotationExp)e) return collect(tae.e); // (an annotated aggregate, e.g., `(bits:(𝔹^n)^4)[anc]`, as for `getIdFromComponent`)
		if(auto le=cast(LetExp)e) if(auto lef=le.isForward(true)) return collect(lef); // (a component of type `⊥` that the analysis of a copy nested again, see `promoteQuantumReadAggregates`)
		if(auto fe=cast(FieldExp)e){
			collect(fe.e);
			field=fe;
			indices=[];
			return;
		}
		if(auto sl=cast(SliceExp)e){
			assert(e is lhs,text(lhs));
			collect(sl.e);
			slice=sl;
			return;
		}
		auto idx=cast(IndexExp)e;
		assert(!!idx,text(lhs));
		collect(idx.e);
		indices~=idx.a;
	}
	collect(lhs);
	if(field){ // fields are not updated strongly
		auto ntype=updatedType(field.type,indices,rhsty,slice);
		if(!ntype||!isSubtype(ntype,field.type)) return null;
		return baseTyOverride?baseTyOverride:base.type;
	}
	return updatedType(baseTyOverride?baseTyOverride:base.type,indices,rhsty,slice);
}

Expression getQuantumElements(Expression type){ // (as `getQuantum`, but the lengths of arrays stay classical, e.g., for a quantum swap)
	if(auto qtype=type.getQuantum()) return qtype;
	if(auto at=cast(ArrayTy)type){
		auto next=getQuantumElements(at.next);
		return next?arrayTy(next):null;
	}
	if(auto vt=cast(VectorTy)type){
		auto next=getQuantumElements(vt.next);
		return next?vectorTy(next,vt.num):null;
	}
	if(auto tt=cast(TupleTy)type) return mapComponents!getQuantumElements(tt);
	return null;
}

private bool updatedByComponent(Expression type){ // (whether updates of values of type `type` at constant indices change the types of only these components: for longer vectors, the code generators, which represent the components of a tuple one by one, would need too much time and memory)
	enum maxExpandedVector=1<<20; // TODO: runs of components in the code generators
	if(auto vt=cast(VectorTy)type) if(auto n=vt.num.asIntegerConstant(true)) return n.get()<=maxExpandedVector;
	return true;
}
Expression updatedType(Expression baseTy,Expression[] indices,Expression rhsty,SliceExp slice=null)in{
	assert(!!baseTy);
	assert(!!rhsty);
}do{
	EqualityContext here; // (the written value and the components that it may replace are at the same point, e.g., `(!𝔹^n)^2` for `t[i]=vector(k,true)` after `k:=n` for `t:(!𝔹^n)^2`, not `!𝔹[]^2`, see `combineTypes`)
	Expression rec(Expression baseTy,Expression[] indices){
		if(!indices.length) return slice?updatedSliceType(baseTy,slice,rhsty,&here):rhsty;
		auto ubase=unfoldTypeVariable(baseTy); // (the structure of the value of a type variable, which remains the type if the write does not change it)
		if(ubase !is baseTy){
			auto r=rec(ubase,indices);
			return r&&isEqual(r,ubase,null)?baseTy:r;
		}
		Expression impl(){
			bool quantumIndex=!indices[0].type.isClassical;
			if(auto tt=updatedByComponent(baseTy)?baseTy.isTupleTy:null){
				if(auto lit=indices[0].asIntegerConstant(true)){
					auto c=lit.get();
					if(c<0||c>=tt.length) return baseTy;
					auto i=cast(size_t)c;
					auto ntype=rec(tt[i],indices[1..$]);
					if(!ntype) return null; // (the value does not fit the component, e.g., a pair for a bit of an integer, or an array of unknown length for a slice)
					return ntype==tt[i]?baseTy:replaceComponents(tt,i,i+1,[ComponentRun(ntype,1)]);
				}
				if(cast(TupleTy)baseTy) return mapComponents!((type){
					auto ntype=joinTypes(type,rec(type,indices[1..$]),&here);
					return ntype&&quantumIndex?ntype.getQuantum():ntype;
				})(tt);
			}
			if(auto vt=cast(VectorTy)baseTy){
				if(auto lit=indices[0].asIntegerConstant(true))
					if(auto n=vt.num.asIntegerConstant(true))
						if(lit.get()<0||lit.get()>=n.get()) return baseTy;
				auto nnext=joinTypes(vt.next,rec(vt.next,indices[1..$]),&here);
				if(nnext&&quantumIndex) nnext=nnext.getQuantum();
				if(!nnext) return null;
				return vectorTy(nnext,vt.num);
			}
			if(auto at=cast(ArrayTy)baseTy){
				auto nnext=joinTypes(at.next,rec(at.next,indices[1..$]),&here);
				if(nnext&&quantumIndex) nnext=nnext.getQuantum();
				if(!nnext) return null;
				return arrayTy(nnext);
			}
			if(isFixedIntTy(baseTy)){
				if(!isSubtype(rhsty,Bool(false))) return null;
				auto rtype=baseTy;
				if(!rhsty.isClassical||quantumIndex) rtype=rtype.getQuantum();
				return rtype;
			}
			if(isEmpty(baseTy)) return bottom;
			return null;
		}
		return impl();
	}
	return rec(baseTy,indices);
}

private Expression updatedSliceType(Expression baseTy,SliceExp sl,Expression rhsty,EqualityContext* here){ // (the type of an aggregate of type `baseTy` after the write of a value of type `rhsty` to its slice `sl`, which must have the length of the slice, e.g., `𝔹^n` for `x[1..n]:=f(x[1..n])` with `x:!𝔹^n` and `f:𝔹^(n sub 1)→𝔹^(n sub 1)`, see `updatedType`)
	if(isEmpty(rhsty)) return baseTy; // (nothing is written)
	auto ubase=unfoldTypeVariable(baseTy);
	if(ubase !is baseTy){
		auto r=updatedSliceType(ubase,sl,rhsty,here);
		return r&&isEqual(r,ubase,null)?baseTy:r;
	}
	if(isEmpty(baseTy)) return bottom;
	Expression len,elem; // (of the written value)
	if(auto rtt=cast(TupleTy)rhsty){
		len=LiteralExp.makeInteger(rtt.length);
		elem=combineComponents(rtt,bottom,false,here);
	}else if(auto rvt=cast(VectorTy)rhsty){
		len=rvt.num;
		elem=rvt.next;
	}
	if(!len||!sl.type) return null; // (e.g., an array, whose length is not known)
	Expression slen; // (of the slice)
	if(auto stt=cast(TupleTy)sl.type) slen=LiteralExp.makeInteger(stt.length);
	else if(auto svt=cast(VectorTy)sl.type) slen=svt.num;
	if(!slen||!isEqual(len,slen,here)) return null;
	auto lc=sl.l.eval().asIntegerConstant(true),rc=sl.r.eval().asIntegerConstant(true);
	auto tt=updatedByComponent(baseTy)?baseTy.isTupleTy:null;
	if(tt){
		if(lc&&rc){ // (componentwise, as for an index that is a constant)
			auto l=lc.get(),r=rc.get();
			if(l<0||r<l||r>tt.length) return baseTy; // (the write fails)
			auto rtt=rhsty.isTupleTy;
			if(!rtt||rtt.length!=r-l) return null;
			auto type=replaceComponents(tt,cast(size_t)l,cast(size_t)r,rtt.runs);
			return type==baseTy?baseTy:type;
		}
	}
	if(!elem) return null; // (e.g., `!ℕ × !ℕ^2`)
	if(tt){
		if(cast(TupleTy)baseTy){ // (bounds that are not constants: a vector of the join, from which the slice is moved, as the read promotes the tuple to a vector, see `promoteQuantumReadAggregates`; also where the write-back of another component made the vector a tuple again, e.g., `t[2..4]` for `(t[0..k],t[2..4])=(v,w)`, see `hqir.implSliceSwap`)
			auto next=combineComponents(tt,elem,false,here);
			return next?vectorTy(next,tt.length):null;
		}
	}
	if(auto vt=cast(VectorTy)baseTy){
		auto nnext=joinTypes(vt.next,elem,here);
		return nnext?vectorTy(nnext,vt.num):null;
	}
	if(auto at=cast(ArrayTy)baseTy){
		auto nnext=joinTypes(at.next,elem,here);
		return nnext?arrayTy(nnext):null;
	}
	return null;
}
Expression sliceType(Expression aty,SliceExp sl){ // (of the slice `sl` of a value of type `aty`, as `expressionSemanticImpl(SliceExp)` computes it, but without diagnostics, e.g., after a write that changes the type of the aggregate, see `updateComponentTypes`)
	if(!aty||!sl.l.type||!sl.r.type) return null;
	aty=unfoldTypeVariable(aty);
	if(isEmpty(aty)) return bottom;
	auto lval=sl.l.eval(),rval=sl.r.eval();
	auto mlc=lval.asIntegerConstant(),mrc=rval.asIntegerConstant();
	auto at=cast(ArrayTy)aty,vt=cast(VectorTy)aty,tt=cast(TupleTy)aty;
	auto next=at?at.next:vt?vt.next:null;
	if(!next&&tt&&(!mlc||!mrc)){
		EqualityContext here; // (the components are at the same point, see `combineTypes`)
		next=combineComponents(tt,bottom,false,&here);
	}
	if(next){
		if(!lval.isDeterministic()||!rval.isDeterministic()) return arrayTy(next);
		auto se=new NSubExp(rval,lval);
		se.type=nSubType(sl.r.type,sl.l.type);
		if(!se.type) return null;
		se.setSemCompleted();
		return vectorTy(next,se.eval());
	}
	if(tt&&mlc&&mrc){
		auto lc=mlc.get(),rc=mrc.get();
		if(lc<0||lc>rc||rc>tt.length) return null;
		return tt[cast(size_t)lc..cast(size_t)rc];
	}
	return null;
}
bool updateComponentTypes(Expression e){ // (of the index expressions and of the slice `e` after a write that changed the type of their aggregate, see `updatedType`)
	bool ok=true;
	if(auto idx=cast(IndexExp)e){
		if(auto nidx=cast(IndexExp)idx.e) ok&=updateComponentTypes(nidx);
		idx.type=idx.e.type?indexType(idx.e.type,idx.a):null;
		if(!idx.type){
			idx.setSemError();
			ok=false;
		}
	}else if(auto sl=cast(SliceExp)e){
		if(auto nidx=cast(IndexExp)sl.e) ok&=updateComponentTypes(nidx);
		sl.type=sliceType(sl.e.type,sl);
		if(!sl.type){
			sl.setSemError();
			ok=false;
		}
	}
	return ok;
}
Expression checkIndex(Expression aty,Expression index,IndexExp idx,Scope sc)in{
	assert(!idx||aty is idx.e.type && index is idx.a);
}do{
	aty=unfoldTypeVariable(aty); // (the structure of the value of a type variable)
	Expression check(Expression next,Expression index,Expression indexTy,Location indexLoc){
		if(isBasicIndexType(indexTy)){
			if(!indexTy.isClassical()&&next.hasClassicalComponent()){
				if(auto qty=next.getQuantum()){
					return qty;
				}else{
					if(sc) sc.error(format("cannot use quantum index to index aggregate whose elements of type `%s` have classical components",next),indexLoc);
					return null;
				}
			}
			return next;
		}
		/+if(auto tpl=cast(TupleExp)index){
			auto types=tpl.e.map!(e=>check(next,e,e.type,e.loc)).array;
			if(types.all!(e=>e!is null)) return tupleTy(types);
			return null;
		}
		if(auto at=cast(ArrayTy)indexTy){
			auto type=check(next,null,at.next,indexLoc);
			if(type) return arrayTy(type);
			return null;
		}
		if(auto vt=cast(VectorTy)indexTy){
			auto type=check(next,null,vt.next,indexLoc);
			if(type) return vectorTy(type,vt.num);
			return null;
		}
		if(auto tt=cast(TupleTy)indexTy){
			auto types=tt.types.map!(ty=>check(next,null,ty,indexLoc)).array;
			if(types.all!(e=>e!is null)) return tupleTy(types);
			return null;
		}+/
		if(isEmpty(indexTy)) return bottom;
		if(sc){
			sc.error(format("index should be integer, not `%s`",indexTy),indexLoc);
			explainNumericType(sc,index,NumericType.ℤt);
		}
		return null;
	}
	auto constIndex=index.asIntegerConstant(index.isSemCompleted);
	if(constIndex){
		auto c=constIndex.get();
		if(c<0){
			if(sc){
				sc.error(format("index for type `%s` is smaller than `0`",aty),index.loc);
				explainNegativeIndex(idx,c,sc);
			}
			return null;
		}
	}
	bool mayBeInBounds(ℤ len){
		if(constIndex){
			auto c=constIndex.get();
			if(c<0||c>=len){
				return false;
			}
		}
		/+if(auto tpl=cast(TupleExp)index)
			return tpl.e.all!(e=>mayBeInBounds(e,len));+/
		return true;
	}
	if(auto at=cast(ArrayTy)aty){
		return check(at.next, index, index.type, index.loc);
	}else if(auto vt=cast(VectorTy)aty){
		if(constIndex){
			if(auto mlen=vt.num.asIntegerConstant()){
				auto len=mlen.get();
				if(!mayBeInBounds(len))
					return bottom;
			}
		}
		return check(vt.next, index, index.type, index.loc);
	}else if(auto idxInt=isFixedIntTy(aty)){
		if(auto mlen=idxInt.bits.asIntegerConstant()){
			auto len=mlen.get();
			if(!mayBeInBounds(len)){
				if(sc) sc.error(format("index for type `%s` is out of bounds `[0..%s)`",aty,len),index.loc);
				return null;
			}
		}
		return check(Bool(idxInt.isClassical), index, index.type, index.loc);
	}else if(auto tt=cast(TupleTy)aty){
		Expression checkTpl(Expression index){
			EqualityContext here; // (the components are at the same point, e.g., `!𝔹^k` for `(vector(k,false),vector(n,true))[i]` after `k:=n`, not `!𝔹[]`, see `combineTypes`)
			auto next=combineComponents(tt,bottom,false,&here);
			if(auto lit=index.asIntegerConstant(index.isSemCompleted)){
				auto c=lit.get();
				if(c<0||c>=tt.length){
					if(!next){
						if(sc) sc.error(format("index for type `%s` is out of bounds `[0..%s)`",tt,tt.length),index.loc);
						return null;
					}else return bottom;
				}else{
					return tt[cast(size_t)c.toLong()];
				}
			}
			/+if(auto tpl=cast(TupleExp)index){
				auto types=tpl.e.map!(e=>checkTpl(e)).array;
				if(types.all!(e=>e!is null)) return tupleTy(types);
				return null;
			}+/
			if(next) return check(next,index,index.type,index.loc);
			if(isEmpty(index.type)) return bottom;
			if(sc) sc.error(format("index for type `%s` should be integer constant",tt),index.loc);
			return null;
		}
		return checkTpl(index);
	}else if(auto vt=cast(VariadicTy)aty){
		if(!index.type||!index.type.isClassical()||!isSubtype(index.type,ℕt(true))){
			if(isEmpty(index.type)) return bottom;
			if(sc) sc.error(format("index for type `%s` should be a classical natural number",aty),index.loc);
			return null;
		}
		Expression.CopyArgs cargs={ preserveSemantic: true };
		auto elt=mk!IndexExp(index.loc,vt.next.copy(cargs),index.copy(cargs));
		Expression kind=null;
		if(auto at=cast(ArrayTy)vt.next.type) kind=at.next;
		else if(auto vecTy=cast(VectorTy)vt.next.type) kind=vecTy.next;
		if(!kind) return null;
		elt.type=kind;
		elt.setSemCompleted();
		Expression r=elt.eval();
		if(vt.isClassical_) if(auto cr=r.getClassical()) r=cr;
		return r;
	}else if(isEmpty(aty)){
		return bottom;
	}else{
		if(idx&&sc){
			sc.error(format("type `%s` is not indexable",aty),idx.loc);
			explainConditions(sc,idx.e.loc,aty);
			if(isType(idx.e)||isQNumeric(idx.e)){
				if(index.type?isBasicIndexType(index.type):!cast(TupleExp)index&&!cast(CatExp)index)
					sc.note(format("did you mean to write `%s^%s`?",idx.e,index),idx.loc);
			}
		}
		return null;
	}
}

Expression indexType(Expression aty,Expression index){
	return checkIndex(aty,index,null,null);
}

static if(language==silq){
bool hasPatternLhs(Expression e){
	e=unwrap(e);
	if(cast(CallExp)e) return true;
	if(auto tpl=cast(TupleExp)e) return tpl.e.any!hasPatternLhs;
	if(auto vec=cast(VectorExp)e) return vec.e.any!hasPatternLhs;
	return false;
}
LetExp patternForgetLet(Expression b,Identifier[] vars){
	auto tmp=temporaryIdentifier(b.loc);
	Expression[] ss=[new DefineExp(tmp,b)];
	ss[0].loc=b.loc;
	foreach(v;vars){
		auto vid=mk!Identifier(v.loc,v.name);
		auto fe=mk!ForgetExp(v.loc,vid,null);
		ss~=fe;
	}
	auto le=mk!LetExp(b.loc,new CompoundExp(ss),tmp.copy());
	le.s.loc=b.loc;
	le.forgetPatternVars=true; // e.g. H(x[0])=1, temporary resolved later
	return le;
}
}

static if(language==psi)
Expression destructuringAssignment(AssignExp ae,Scope sc,ref StmFlags flags){ // (a left-hand side with the patterns of definitions that assignments do not destructure themselves, concatenations and `_`, e.g., `[a,b]~c = e`: a definition of the pattern with temporaries in place of the targets destructures the value, and an assignment of the temporaries then updates all targets at once, e.g., `[t₁,t₂]~t₃ := e; (a,b,c) = (t₁,t₂,t₃);`)
	static bool destructures(Expression e){
		if(cast(CatExp)e||cast(WildcardExp)e) return true;
		if(auto tpl=cast(TupleExp)e) return tpl.e.any!destructures;
		if(auto vec=cast(VectorExp)e) return vec.e.any!destructures;
		if(auto tae=cast(TypeAnnotationExp)e) return destructures(tae.e);
		return false;
	}
	if(!destructures(ae.e1)) return null;
	Expression[] targets,temporaries;
	Expression pattern(Expression e){
		if(cast(WildcardExp)e) return e.copy();
		if(cast(Identifier)e||cast(IndexExp)e||cast(FieldExp)e){
			auto tmp=temporaryIdentifier(e.loc);
			targets~=e;
			temporaries~=tmp.copy();
			return tmp;
		}
		Expression[] components(Expression[] es){
			Expression[] r;
			foreach(c;es){
				auto p=pattern(c);
				if(!p) return null;
				r~=p;
			}
			return r;
		}
		if(auto tpl=cast(TupleExp)e){
			auto cs=components(tpl.e);
			return cs.length==tpl.e.length?mk!TupleExp(tpl.loc,cs):null;
		}
		if(auto vec=cast(VectorExp)e){
			auto cs=components(vec.e);
			return cs.length==vec.e.length?mk!VectorExp(vec.loc,cs):null;
		}
		if(auto cat=cast(CatExp)e){
			auto e1=pattern(cat.e1),e2=e1?pattern(cat.e2):null;
			return e2?mk!CatExp(cat.loc,e1,e2):null;
		}
		if(auto tae=cast(TypeAnnotationExp)e){
			auto p=pattern(tae.e);
			return p?mk!TypeAnnotationExp(tae.loc,p,tae.t.copy(),tae.annotationType):null;
		}
		return null; // (not a target, as the assignment reports, see `checkLhs`)
	}
	auto lhs=pattern(ae.e1);
	if(!lhs) return null;
	bool known(Expression e){ // (the lengths of the parts of each concatenation, as a definition needs them, see `defineLhsSemanticImpl(CatExp)`)
		import ast.reverse: knownLength;
		bool r=true;
		if(auto cat=cast(CatExp)e){
			if(!knownLength(cat.e1,true)&&!knownLength(cat.e2,true)){
				sc.error(format("cannot assign to concatenation whose parts have unknown lengths: `%s`",cat),cat.loc);
				r=false;
			}
			r&=known(cat.e1);
			r&=known(cat.e2);
		}else if(auto tpl=cast(TupleExp)e){
			foreach(c;tpl.e) r&=known(c);
		}else if(auto vec=cast(VectorExp)e){
			foreach(c;vec.e) r&=known(c);
		}else if(auto tae=cast(TypeAnnotationExp)e) r=known(tae.e);
		return r;
	}
	if(!known(ae.e1)){
		ae.e2=expressionSemantic(ae.e2,expSemContext(sc,ConstResult.no,InType.no)); // (its own errors)
		ae.setSemError();
		return ae;
	}
	auto de=mk!DefineExp(ae.loc,lhs,ae.e2);
	Expression[] stms=[statementSemantic(de,sc,flags)];
	if(targets.length&&!stms[0].isSemError()){
		auto e1=targets.length==1?targets[0]:mk!TupleExp(ae.e1.loc,targets);
		auto e2=temporaries.length==1?temporaries[0]:mk!TupleExp(ae.e2.loc,temporaries);
		stms~=statementSemantic(mk!AssignExp(ae.loc,e1,e2),sc,flags);
	}
	auto ce=mk!CompoundExp(ae.loc,stms);
	ce.type=unit;
	foreach(st;stms) propErr(st,ce);
	if(!ce.isSemError()) ce.setSemCompleted();
	return ce;
}
Expression assignExpSemantic(AssignExp ae,Scope sc,ref StmFlags flags){
	auto context=expSemContext(sc,ConstResult.yes,InType.no);
	static if(language==silq){
		auto undefinedLhs=isUndefinedAssignment(ae,sc); // e.g., `x = 3` instead of `x := 3`
		auto undefinedNote=UndefinedAssignmentNote(ae,sc); // (also, e.g., for `x = H(x)`, where `H(x)` consumes `x`)
		if(undefinedLhs) if(auto r=defineUndefinedAssignment(ae,sc,flags,undefinedNote)) return r; // (error recovery)
	}
	static if(language==psi){ // e.g., `(a,(b,c))[1] = e` assigns `e` to `(b,c)`
		Expression selectTupleComponents(Expression lhs){
			// [x,y] and (x,y) both destructure a product. Normalize the
			// pattern before marking its components as assignment targets.
			if(auto vec=cast(VectorExp)lhs) lhs=mk!TupleExp(vec.loc,vec.e);
			if(auto idx=cast(IndexExp)lhs){
				auto e=selectTupleComponents(idx.e);
				if(auto tpl=cast(TupleExp)e){
					if(auto lit=cast(LiteralExp)idx.a){
						if(lit.lit.type==Tok!"0"&&lit.lit.str.length&&lit.lit.str.all!(c=>'0'<=c&&c<='9')){
							auto i=lit.lit.str.to!size_t;
							if(i<tpl.length) return tpl.e[i];
						}
					}
				}
			}else if(auto tpl=cast(TupleExp)lhs){
				foreach(ref e;tpl.e) e=selectTupleComponents(e);
			}else if(auto ann=cast(TypeAnnotationExp)lhs){
				ann.e=selectTupleComponents(ann.e);
			}
			return lhs;
		}
		ae.e1=selectTupleComponents(ae.e1);
		if(auto r=destructuringAssignment(ae,sc,flags)) return r;
	}
	static if(language==silq)
	if(sc.allowsLinear&&hasPatternLhs(ae.e1)){ // TODO: handle via `with` instead?
		Identifier[] vars;
		ProductTy callPatternType(CallExp ce,Scope sc){
			auto state=sc.getStateSnapshot(true);
			auto analyzedFun=expressionSemantic(ce.e.copy(),context.nestCalled);
			sc.restoreStateSnapshot(state);
			if(analyzedFun.isSemError()) return null;
			return cast(ProductTy)analyzedFun.type;
		}
		void collectPatternVars(Expression e){
			e=unwrap(e);
			if(auto id=cast(Identifier)e){ vars~=id; return; }
			if(auto tpl=cast(TupleExp)e){ foreach(exp;tpl.e) collectPatternVars(exp); return; }
			if(auto vec=cast(VectorExp)e){ foreach(exp;vec.e) collectPatternVars(exp); return; }
			auto ce=cast(CallExp)e;
			if(!ce) return;
			void collectAll(Expression arg){
				arg=unwrap(arg);
				if(auto tpl=cast(TupleExp)arg) foreach(exp;tpl.e) collectPatternVars(exp);
				else collectPatternVars(arg);
			}
			if(auto ft=callPatternType(ce,sc))
			if(ft.isSquare==ce.isSquare){
				if(auto tpl=cast(TupleExp)unwrap(ce.arg)){
					if(tpl.length==ft.nargs){
						foreach(i,exp;tpl.e)
							if(!ft.isConstForReverse[i])
								collectPatternVars(exp);
						return;
					}
				}else if(!ft.nargs||!ft.isConstForReverse[0]){
					collectPatternVars(ce.arg);
					return;
				}
			}
			collectAll(ce.arg); // (unresolved or invalid pattern; will error later)
		}
		collectPatternVars(ae.e1);
		auto le=patternForgetLet(ae.e2,vars);
		le.loc=ae.loc;
		le.s.loc=ae.loc;
		auto de=mk!DefineExp(ae.loc,ae.e1,le);
		return statementSemantic(de,sc,flags);
	}
	static if(language==silq){
		// as in a definition, a type annotation of the left-hand side applies to the assigned value (`(x:T) = e` assigns
		// `e:T` to `x`): annotated components of a tuple apply to the components of a tuple expression, which are first
		// defined separately if the value is not a tuple expression (or if one of its components is not)
		static bool hasAnnotation(Expression lhs){
			if(cast(TypeAnnotationExp)lhs) return true;
			if(auto tpl=cast(TupleExp)lhs) return tpl.e.any!hasAnnotation;
			return false;
		}
		static Expression unannotated(Expression lhs){
			while(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
			if(auto tpl=cast(TupleExp)lhs) foreach(ref e;tpl.e) e=unannotated(e);
			return lhs;
		}
		static bool needsComponents(Expression lhs,Expression rhs){
			bool annotated=false;
			for(auto tae=cast(TypeAnnotationExp)lhs;tae;tae=cast(TypeAnnotationExp)lhs){
				lhs=tae.e;
				annotated=true;
			}
			auto ltpl=cast(TupleExp)lhs;
			if(!ltpl||!hasAnnotation(ltpl)) return false;
			auto rtpl=cast(TupleExp)rhs;
			if(annotated||!rtpl) return true;
			return rtpl.e.length==ltpl.e.length&&iota(ltpl.e.length).any!(i=>needsComponents(ltpl.e[i],rtpl.e[i]));
		}
		Expression[] componentDefs;
		void moveAnnotations(ref Expression lhs,ref Expression rhs){
			while(auto tae=cast(TypeAnnotationExp)lhs){
				auto ntae=mk!TypeAnnotationExp(rhs.loc,rhs,tae.t,tae.annotationType);
				lhs=tae.e;
				rhs=ntae;
			}
			auto ltpl=cast(TupleExp)lhs;
			if(!ltpl||!hasAnnotation(ltpl)) return;
			auto rtpl=cast(TupleExp)rhs;
			if(rtpl&&rtpl.e.length!=ltpl.e.length){ // (reported by the assignment)
				lhs=unannotated(lhs);
				return;
			}
			if(!rtpl||iota(ltpl.e.length).any!(i=>needsComponents(ltpl.e[i],rtpl.e[i]))){
				Expression[] tmps,uses;
				foreach(i;0..ltpl.e.length){
					auto tmp=temporaryIdentifier(rhs.loc);
					tmps~=tmp;
					auto use=tmp.copy();
					use.byRef=true;
					uses~=use;
				}
				auto ttpl=mk!TupleExp(rhs.loc,tmps);
				auto de=mk!DefineExp(ae.loc,ttpl,rhs);
				componentDefs~=de;
				rtpl=new TupleExp(uses);
				rtpl.loc=rhs.loc;
				rhs=rtpl;
			}
			foreach(i;0..ltpl.e.length) moveAnnotations(ltpl.e[i],rtpl.e[i]);
		}
		moveAnnotations(ae.e1,ae.e2);
		if(componentDefs.length){
			auto nae=mk!AssignExp(ae.loc,ae.e1,ae.e2);
			Expression[] stms;
			foreach(de;componentDefs) stms~=statementSemantic(de,sc,flags);
			stms~=statementSemantic(nae,sc,flags);
			undefinedNote.explain((cast(DefineExp)componentDefs[0]).e2.type,sc,ae.e1);
			auto ce=mk!CompoundExp(ae.loc,stms);
			ce.type=unit;
			foreach(s;stms) propErr(s,ce);
			if(!ce.isSemError()) ce.setSemCompleted();
			return ce;
		}
	}
	CompoundExp[] prologues,epilogues;
	bool lhsError=false; // (see `abandonIndexReplacements`)
	bool consumesReplaced=false; // (reported, without a further error about the old value of the component)
	Expression tde=null;
	static if(language==silq) auto replaced=cast(IndexExp)ae.e1||cast(SliceExp)ae.e1?ae.e1.copy():null; // (for messages)
	static if(language==silq)
	if(sc.allowsLinear){
		static bool hasComponent(Expression lhs){ // (the right-hand side is evaluated before the components are replaced, also for a tuple, e.g., `(x[0],x[1])=(x[1],x[0])`)
			if(cast(IndexExp)lhs||cast(SliceExp)lhs) return true;
			if(auto tpl=cast(TupleExp)lhs) return tpl.e.any!hasComponent;
			return false;
		}
		if(hasComponent(ae.e1)&&!cast(Identifier)ae.e2){
			auto tmp=temporaryIdentifier(ae.e2.loc);
			auto vde=new DefineExp(tmp,ae.e2);
			vde.assignee=ae.e1;
			tde=vde;
			tde.loc=ae.loc;
			tmp=tmp.copy();
			tmp.byRef=true;
			auto outerAssignment=assignment;
			assignment=ae;
			replacesComponent=false;
			tde=statementSemantic(tde,sc,flags);
			assignment=outerAssignment;
			consumesReplaced=replacesComponent;
			propErr(tde,ae);
			propErr(tde,tmp);
			ae.e2=tmp;
		}
		auto oe1=ae.e1.copy();
		prepareIndexReplacements(oe1,sc,flags,prologues,epilogues,ae.loc,true);
		propErr(oe1,ae.e1); // (e.g., invalid index for component replacement)
		lhsError=oe1.isSemError()||prologues.any!(p=>p.isSemError());
	}
	static if(language==silq) auto typeConstBlocks=sc.saveTypeConstBlocks();
	ae.e2=expressionSemantic(ae.e2,context.nestConsumed);
	propErr(ae.e2,ae);
	sc.resetConst(ae.e2,false,false);
	static if(language==silq) ae.e2=weakenUpdated(ae.e1,ae.e2,typeConstBlocks,true,context.nestConsumed);
	void prepareLhs(Expression lhs){
		if(auto id=cast(Identifier)lhs){
			id.byRef=true;
		}else if(cast(IndexExp)lhs||cast(SliceExp)lhs){
			lhs.byRef=true;
		}else if(auto tpl=cast(TupleExp)lhs){
			foreach(exp;tpl.e)
				prepareLhs(exp);
		}else if(auto tae=cast(TypeAnnotationExp)lhs){
			prepareLhs(tae.e);
		}
	}
	prepareLhs(ae.e1);
	ae.e1=expressionSemantic(ae.e1,context.nestLhs);
	propErr(ae.e1,ae);
	static bool assignsDefinedVariables(Expression lhs){ // (a tuple of variables some of which are undefined or erroneous, e.g., `(x,y) = e` with `x` undefined, also nested, e.g., `((x,y),z) = e`: the assignment still replaces the others, so that their later uses are not reported)
		if(!cast(TupleExp)lhs) return false;
		bool defined=false;
		bool variables(Expression e){
			if(auto tpl=cast(TupleExp)e) return tpl.e.all!variables;
			auto id=cast(Identifier)e;
			if(!id||id.meaning&&id.isSemError()&&!id.meaning.isSemError()) return false;
			if(id.meaning&&!id.meaning.isSemError()) defined=true;
			return true;
		}
		return variables(lhs)&&defined;
	}
	if(ae.e1.isSemError()&&!(language==silq&&assignsDefinedVariables(ae.e1))){
		static if(language==silq) undefinedNote.explain(ae.e2.type,sc,ae.e1);
		sc.resetLocalComponentReplacements();
		void keepErroneous(Expression lhs){ // (error recovery: the lookup consumed an erroneous variable, whose new version stays erroneous, as for an update, see `opAssignExpSemantic`)
			if(auto id=cast(Identifier)lhs){
				if(id.meaning&&id.meaning.isSemError()&&id.meaning.name&&sc.canInsert(id.meaning.name.id))
					sc.insert(addVar(id.meaning.name.id,null,id.loc,sc,ae));
			}else if(auto tpl=cast(TupleExp)lhs){
				foreach(exp;tpl.e) keepErroneous(exp);
			}else if(auto tae=cast(TypeAnnotationExp)lhs) keepErroneous(tae.e);
		}
		keepErroneous(ae.e1);
		return ae;
	}
	static if(language==silq) checkIndexReplacement(ae,sc);
	void checkLhs(Expression lhs,bool indexed,IndexExp component=null){
		if(auto id=cast(Identifier)lhs){
			static if(language==silq)
			auto allowComponentConstBlocks=component&&id.meaning&&!id.meaning.isSemError()&&sc.componentConstBlocksAllow(id.meaning,component,component.loc);
			else enum allowComponentConstBlocks=false;
			void explain(Expression type){ // (e.g., for `x=x+1;`)
				static if(language==silq) if(id is ae.e1){
					Expression value=ae.e2;
					if(tde) foreach(x;tde.subexpressions) if(auto de=cast(DefineExp)x) value=de.e2;
					suggestUpdate(ae,value,type,replaced,sc);
				}
			}
			if(!checkAssignable(id.meaning,id.loc,sc,false,allowComponentConstBlocks,indexed,null,&explain)){
				id.setSemForceError();
				if(id.meaning) id.meaning.setSemForceError();
				ae.setSemError();
			}else if(!!id.meaning&&!(language==psi&&indexed)){ // (in PSI, indexed aggregates are updated, not forgotten)
				assert(!id.constLookup);
				sc.lastUses.synthesizedForget(id.meaning,id,sc,ae);
			}
		}else if(auto tpl=cast(TupleExp)lhs){
			if(indexed){
				sc.error("cannot index into tuple expression in left-hand side of assignment",lhs.loc);
				ae.setSemError();
				return;
			}
			foreach(exp;tpl.e)
				checkLhs(exp,indexed,component);
		}else if(auto idx=cast(IndexExp)lhs){
			checkLhs(idx.e,true,component?component:idx);
		}else if(auto fe=cast(FieldExp)lhs){
			if(isBuiltIn(fe))
				goto LbadAssgnmLhs;
			checkLhs(fe.e,true,component);
		}else if(auto tae=cast(TypeAnnotationExp)lhs){
			checkLhs(tae.e,indexed,component);
		}else{
		LbadAssgnmLhs:
			sc.error(format("cannot assign to %s",lhs),lhs.loc);
			ae.setSemError();
		}
	}
	{
		auto handler=sc.handler;
		if(consumesReplaced) handler.suppress++;
		scope(exit) if(consumesReplaced) handler.suppress--;
		checkLhs(ae.e1,false);
	}
	propErr(ae.e1,ae);
	void checkCompat(Expression lhs,Expression type){
		if(auto id=cast(Identifier)lhs)
			return; // strong update allowed
		if(auto tpl=cast(TupleExp)lhs){
			if(auto tt=type.isTupleTy){
				if(tpl.length!=tt.length){
					// TODO: technically this violates monotonicity of type checking w.r.t. subtyping
					specificityErrorOrDefer(sc,text("inconsistent number of tuple entries for assignment: ",tpl.length," vs. ",tt.length),lhs.loc,ae);
				}else{
					foreach(i,exp;tpl.e)
						checkCompat(exp,tt[i]);
				}
			}else if(auto at=cast(ArrayTy)unfoldTypeVariable(type)){
				foreach(exp;tpl.e)
					checkCompat(exp,at.next);
			}else if(!isEmpty(type)){ // (`⊥`: as for a definition)
				sc.error(format("cannot unpack type %s as a tuple",type),lhs.loc);
				ae.setSemError();
			}
		}else if(auto idx=cast(IndexExp)lhs){
			if(!joinTypes(type,lhs.type)){
				sc.error(format("cannot assign `%s` to array entry `%s` of type `%s`",type,lhs,lhs.type),lhs.loc);
				ae.setSemError();
			}
		}else if(auto fe=cast(FieldExp)lhs){
			// TODO: add strong field updates
			if(!isSubtype(type,lhs.type)){
				sc.error(format("cannot assign `%s` to field `%s` of type `%s`",type,lhs,lhs.type),lhs.loc);
				ae.setSemError();
			}
		}else if(auto tae=cast(TypeAnnotationExp)lhs){
			checkCompat(tae.e,type); // TODO: ok?
		}else assert(ae.isSemError());
	}
	if(!ae.isSemError()) ae.e2=openedAsOriginal(ae.e2,ae.openedArray,ae.openedUnion,ae.witnessNames,context.nestConsumed);
	auto rhsType=ae.e2.type;
	if(!ae.isSemError()&&(cast(UnionTy)rhsType||cast(ArrayTy)rhsType)) rhsType=openUnions(ae.e1,ae.e2,ae.witnesses,ae.opened,ae.witnessNames,rhsType,sc); // (a strong update, as a definition)
	if(rhsType) checkCompat(ae.e1,rhsType);
	enum Stage{
		collectDeps,
		consumeLhs,
		defineVars,
	}
	MapX!(Declaration,Dependency) dependencies;
	MapX!(Declaration,DefinitionSources) definitionSources;
	MapX!(Declaration,Declaration) consumed;
	MapX!(Id,Declaration) defined;
	void updateVars(Expression lhs,Expression rhs,Stage stage){
		Dependency rhsdep(){
			if(stage!=Stage.collectDeps) return Dependency(true);
			return rhs.getDependency(sc);
		}
		DefinitionSources rhsSources(){
			if(stage!=Stage.collectDeps) return DefinitionSources.init;
			return getDependencySources(rhs,sc);
		}
		void updateVars2(Expression lhs,Expression olhs,bool indexed,Expression rhsty,Dependency rhsdep,DefinitionSources rhsSources,Stage stage){
			if(auto id=cast(Identifier)lhs){
				if(id&&id.meaning&&id.meaning.name){
					static if(language==psi){
						if(auto fd=sc.getFunction){
							if(id.meaning is fd.context)
								return; // TODO: this is a hack. treat "this" parameter as ref instead.
						}
					}
					auto decl=id.meaning;
					final switch(stage){
						case Stage.collectDeps:
							auto dep=rhsdep.dup;
							auto sources=rhsSources.dup;
							if(indexed){
								dep.joinWith(lhs.getDependency(sc)); // TODO: index-aware dependency tracking?
								if(decl in dependencies) dep.joinWith(dependencies[decl]);
								if(decl in definitionSources) sources.join(definitionSources[decl]);
							}
							auto updates=decl in dep.dependencies; // (the new value depends on the previous one, as for an update, see `opAssignExpSemantic`)
							if(updates){
								dep.remove(decl);
								dep.joinWith(sc.getDependency(decl));
							}
							if(sources.known&&(updates||decl in sources.reads)){
								sources.reads.remove(decl);
								sources.consume(decl,sc.getDependency(decl));
							}
							dependencies[decl]=dep;
							definitionSources[decl]=sources;
							break;
						case Stage.consumeLhs:
							if(decl !in consumed){
								if(!indexed) id.constLookup=false;
								if(decl.scope_ is sc){
									if(sc.rnsymtab.get(decl.getId,null) !is decl) // (indexed aggregates are not consumed by lookup)
										sc.unconsume(decl);
									foreach(k,ref v;dependencies)
										sc.pushUp(v,decl);
									consumed[decl]=sc.consume(decl,id);
								}else{
									consumed[decl]=decl;
									assert(ae.isSemError());
								}
							}
							break;
						case Stage.defineVars:
							if(decl.getId !in defined){
								auto origId=decl.name.id;
								Expression ntype=indexed?null:rhsty;
								if(!rhsty&&ae.e2.isSemError()) ntype=bottom; // (error recovery: the uses of the new version are not reported, as for the variable of a loop over an erroneous container)
								if(id.type&&rhsty){
									ntype=updatedType(olhs,rhsty);
									if(!ntype){
										sc.error("assignment not yet supported",ae.loc);
										ae.setSemError();
										ntype=indexed?id.type:rhsty;
									}
								}
								auto var=addVar(origId,ntype,lhs.loc,sc,ae);
								if(indexed) sc.deriveVersion(consumed[decl],var);
								if(var.scope_ is sc){
									if(ntype.isClassical) sc.addDefaultDependency(var);
									else{
										sc.addDependency(var,dependencies[decl]);
										var.definitionSources=definitionSources[decl].dup;
									}
								}
								defined[decl.getId]=var;
								ae.replacements~=AssignExp.Replacement(consumed[decl],var);
							}
							break;
					}
				}
			}else if(auto tpll=cast(TupleExp)lhs){
				if(auto tt=rhsty?rhsty.isTupleTy:null){
					if(tpll.length!=tt.length){
						assert(ae.isSemError()||sc.inferenceMode);
						foreach(i,exp;tpll.e[0..min($,tt.length)]) updateVars2(exp,exp,indexed,tt[i],rhsdep,rhsSources,stage);
						if(ae.isSemError()) foreach(exp;tpll.e[min($,tt.length)..$]) updateVars2(exp,exp,indexed,null,rhsdep,rhsSources,stage); // (error recovery: as for a right-hand side without a type, e.g., `(a,b)=f(3)` for an erroneous `f` with the inferred return type `⊥^0` of `return []`)
						return;
					}
					foreach(i,exp;tpll.e) updateVars2(exp,exp,indexed,tt[i],rhsdep,rhsSources,stage);
				}else if(auto at=cast(ArrayTy)rhsty){
					foreach(exp;tpll.e) updateVars2(exp,exp,indexed,at.next,rhsdep,rhsSources,stage);
				}else if(rhsty&&isEmpty(rhsty)){ // (as for a definition, e.g., `(x,y)=f()` for `f` that does not return)
					foreach(exp;tpll.e) updateVars2(exp,exp,indexed,rhsty,rhsdep,rhsSources,stage);
				}else{
					assert(ae.isSemError());
					if(!rhsty) foreach(exp;tpll.e) updateVars2(exp,exp,indexed,null,rhsdep,rhsSources,stage); // (error recovery: as for a single variable, e.g., `(x,y)=tqx(x,y)`)
				}
			}else if(auto idx=cast(IndexExp)lhs){
				auto nrhsdep=rhsdep;
				auto nrhsSources=rhsSources;
				if(stage==Stage.collectDeps){
					nrhsdep=nrhsdep.dup;
					nrhsdep.joinWith(idx.a.getDependency(sc));
					nrhsSources=nrhsSources.dup;
					nrhsSources.join(getDependencySources(idx.a,sc));
				}
				updateVars2(idx.e,olhs,true,rhsty,nrhsdep,nrhsSources,stage); // TODO: pass indices down?
			}else if(auto fe=cast(FieldExp)lhs){
				updateVars2(fe.e,olhs,true,rhsty,rhsdep,rhsSources,stage);
			}else if(auto tae=cast(TypeAnnotationExp)lhs){
				updateVars2(tae.e,olhs,indexed,rhsty,rhsdep,rhsSources,stage);
			}else assert(ae.isSemError());
		}
		if(auto tpll=cast(TupleExp)lhs){
			bool ok=false;
			if(auto tplr=cast(TupleExp)rhs){
				if(tpll.e.length==tplr.e.length){
					foreach(i;0..tpll.e.length)
						updateVars(tpll.e[i],tplr.e[i],stage);
					return;
				}
			}
		}else if(auto tae=cast(TypeAnnotationExp)lhs){
			return updateVars(tae.e,rhs,stage);
		}
		updateVars2(lhs,lhs,false,rhs is ae.e2?rhsType:rhs.type,rhsdep,rhsSources,stage);
		if(stage==Stage.defineVars&&!ae.witnesses.length) if(auto id=cast(Identifier)lhs) if(id.meaning) // (the new version, see `knownValueOf`)
			if(auto var=cast(VarDecl)defined.get(id.meaning.getId,null)) defineKnownValue(var,rhs);
	}
	updateVars(ae.e1,ae.e2,Stage.collectDeps);
	updateVars(ae.e1,ae.e2,Stage.consumeLhs);
	sc.clearConsumed();
	updateVars(ae.e1,ae.e2,Stage.defineVars);
	ae.type=unit;
	if(!ae.isSemError()){
		static if(language==silq){
			finishIndexReplacement(ae,sc);
		}
	}else{
		abandonIndexReplacements(sc,!lhsError&&ae.e2.isSemError());
		epilogues=[]; // (avoids error messages)
		foreach(prologue;prologues) foreach(s;prologue.s) if(auto de=cast(DefineExp)s) if(auto id=cast(Identifier)unwrap(de.e1)){ // (the components, which are not put back, e.g., of `x[0]=X(a);` where `x[0]` cannot be uncomputed)
			auto d=sc.peekSymtab(id.id,false);
			if(!d||cast(DeadDecl)d) continue;
			d.setSemForceError();
			if(sc.rnsymtab.get(d.getId,null) is d) sc.symtabRemove(d);
		}
		// TODO: clean up other temporaries
	}
	ae.setSemCompleted();
	Expression r=ae;
	if(ae.isSemCompleted()){
		auto ce=new CompoundExp([r]);
		ce.loc=ae.loc;
		ce.type=ae.type;
		ce.setSemCompleted();
		r=ce;
	}
	foreach(_,var;defined){
		if(var&&var.scope_)
			sc.lastUses.definition(var,r);
	}
	r=lowerIndexReplacement(prologues,epilogues,r,sc,flags);
	if(r.isSemCompleted&&tde){
		auto ce=new CompoundExp([tde,r]);
		ce.loc=r.loc;
		ce.type=r.type;
		ce.setSemCompleted();
		r=ce;
	}
	return r;
}

AAssignExp isOpAssignExp(Expression e){ return cast(AssignExp)e?null:cast(AAssignExp)e; }

AAssignExp isInvertibleOpAssignExp(Expression e){
	auto r=isOpAssignExp(e);
	if(!r) return null;
	if(cast(AddAssignExp)e||cast(SubAssignExp)e||cast(NSubAssignExp)e||cast(CatAssignExp)e||cast(BitXorAssignExp)e||cast(XorAssignExp)e)
		return r;
	if((cast(MulAssignExp)e||cast(DivAssignExp)e)&&r.e2.type){
		if(auto zmod=isℤmodTy(r.e2.type))
			if(zmod.isStar)
				return r;
	}
	return null;
}

static if(language==silq)
private Expression componentType(Expression e,Scope sc){ // (the type of a component before its analysis, e.g., `⋃[n:!ℕ]. !ℕ^(n+1)` for `x[0]` with `x:(⋃[n:!ℕ]. !ℕ^(n+1))^2`, or `null`)
	e=unwrap(e);
	if(auto id=cast(Identifier)e){
		auto decl=id.meaning?id.meaning:sc.lookup(mk!Identifier(id.loc,id.id),false,true,Lookup.probing,null);
		return cast(VarDecl)decl?typeForDecl(decl):null;
	}
	auto idx=cast(IndexExp)e;
	auto type=idx?componentType(idx.e,sc):null;
	while(auto ut=cast(UnionTy)type) type=ut.cod;
	if(auto at=cast(ArrayTy)type) return at.next;
	if(auto vt=cast(VectorTy)type) return vt.next;
	if(auto tt=cast(TupleTy)type){
		auto i=idx.a.asIntegerConstant(idx.a.isSemCompleted());
		if(i&&0<=i.get&&i.get<tt.length) return tt[cast(size_t)i.get.toLong];
	}
	return null;
}
static if(language==silq)
private Expression updateUnionComponent(AAssignExp be,Scope sc){ // (the update of a component of a union type as an assignment or a definition, which opens the operand and converts the result to the type of the component, e.g., `x[0]=x[0]~[1]` for `x[0]~=[1]`; `null` for other updates)
	if(!cast(IndexExp)be.e1) return null;
	auto type=cast(UnionTy)componentType(be.e1,sc);
	if(!type) return null;
	auto classical=type.isClassical();
	import ast.parser;
	static foreach(op;binaryOps){
		static if(op.endsWith("←")&&op!="←"&&op!="&&←"&&op!="||←"){
			if(cast(BinaryExp!(Tok!op))be){
				if(!classical&&op!="~←") return null;
				auto value=mk!(BinaryExp!(Tok!(op[0..$-"←".length])))(be.loc,be.e1.copy(),be.e2);
				return classical?mk!AssignExp(be.loc,be.e1,value):mk!DefineExp(be.loc,be.e1,value);
			}
		}
	}
	return null;
}
static if(language==silq)
private Expression lengthsFirst(ABinaryExp be,bool all,Scope sc,ref StmFlags flags){ // (an update or a definition of a quantum component whose value reads the length of the component or of an array that contains it, e.g., `n:=xs[0].length; xs[0]~=vector(n,0:𝔹);` for `xs[0]~=vector(xs[0].length,0:𝔹);`; `all`: also if it only reads lengths of other components; otherwise `null`)
	auto id=getIdFromComponent(be.e1);
	if(!id||hasBinders(be.e2)||!be.e2.freeIdentifiers.any!(x=>x.id==id.id)) return null;
	auto definition=!!cast(DefineExp)be; // (its value also consumes the component: only lengths that it reads before)
	static Expression[] indices(Expression e){
		e=unwrap(e);
		if(auto idx=cast(IndexExp)e) return indices(idx.e)~idx.a;
		if(auto sl=cast(SliceExp)e) return indices(sl.e)~sl;
		return null;
	}
	Expression variableOf(Expression e){ // (`e` if it is the variable or a component of it)
		auto variable=cast(Identifier)unwrap(e);
		if(!variable) variable=getIdFromComponent(e);
		return variable&&variable.id==id.id?e:null;
	}
	auto replaced=indices(be.e1);
	bool needed=all,consumed=false;
	Expression[] statements;
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression x,ref Expression.CopyArgs _){
		auto fe=cast(FieldExp)x;
		if(!fe||fe.f.name!="length"||!variableOf(fe.e)){
			if(definition&&variableOf(x)) consumed=true;
			return null;
		}
		if(consumed) return null;
		auto read=indices(fe.e);
		if(read.length&&read.length<=replaced.length&&iota(read.length).all!((i){ // (different constant indices are different components)
			auto a=cast(LiteralExp)read[i],b=cast(LiteralExp)replaced[i];
			return !a||!b||a==b;
		})) needed=true;
		auto length=temporaryIdentifier(fe.loc);
		statements~=mk!DefineExp(fe.loc,length,fe.copy());
		return cast(Expression)length.copy();
	};
	auto value=be.e2.copy(cargs);
	if(!needed||!statements.length||!definition&&value.freeIdentifiers.any!(x=>x.id==id.id)) return null;
	be.e2=value;
	auto r=mk!CompoundExp(be.loc,statements~be);
	foreach(ref s;r.s){
		s=statementSemantic(s,sc,flags);
		propErr(s,r);
	}
	r.type=unit;
	if(!r.isSemError()) r.setSemCompleted();
	return r;
}
Expression opAssignExpSemantic(AAssignExp be,Scope sc,ref StmFlags flags)in{
	assert(isOpAssignExp(be));
}do{
	auto context=expSemContext(sc,ConstResult.no,InType.no);
	CompoundExp[] prologues,epilogues;
	if(auto le=cast(LetExp)be.e1) if(auto fwd=le.isForward(false)) be.e1=fwd; // (as for definitions)
	static if(language==silq) be.e1=unwrapLhsMoves(be.e1,sc);
	static if(language==silq) if(auto update=updateUnionComponent(be,sc)) return statementSemantic(update,sc,flags);
	static if(language==silq) auto unionComponent=cast(IndexExp)be.e1&&cast(UnionTy)componentType(be.e1,sc); // (a quantum component, whose value the variable of the `with` statement below opens)
	static if(language==silq) if(cast(IndexExp)be.e1){
		auto type=componentType(be.e1,sc);
		if(type&&!type.isClassical()) if(auto r=lengthsFirst(be,!!unionComponent,sc,flags)) return r;
	}
	static if(language==silq) if(unionComponent){
		auto id=getIdFromComponent(be.e1);
		if(id&&be.e2.freeIdentifiers.any!(x=>x.id==id.id)){ // (the `with` statement borrows a component that its body reads)
			sc.error(format("quantum update of component of type `%s` with a value that depends on `%s` not supported yet",componentType(be.e1,sc),id),be.loc);
			be.setSemForceError();
			return be;
		}
	}
	Expression oe1=be.e1;
	static if(language==silq)
	if(sc.allowsLinear){
		oe1=be.e1.copy();
		prepareIndexReplacements(be.e1,sc,flags,prologues,epilogues,be.loc,true);
		propErr(be.e1,oe1); // (e.g., invalid index for component replacement)
		if(!cast(Identifier)oe1) if(auto id=cast(Identifier)be.e1) setComponentName(id.id,componentText(oe1));
	}
	auto lhsError=oe1.isSemError()||prologues.any!(p=>p.isSemError()); // (see `abandonIndexReplacements`)
	static if(language==silq)
	if(!oe1.isSemError()&&!cast(CatExp)be.e1&&(!cast(Identifier)be.e1||unionComponent)){
		auto tmp=temporaryIdentifier(be.e1.loc);
		auto de=mk!DefineExp(be.e1.loc,tmp,be.e1.copy());
		be.e1=tmp.copy();
		auto trans=new CompoundExp([de]);
		trans.loc=de.loc;
		auto bdy=new CompoundExp([be]);
		bdy.loc=be.loc;
		auto we=mk!WithExp(be.loc,trans,bdy);
		auto r=statementSemantic(we,sc,flags);
		if(r.isSemError()){
			abandonIndexReplacements(sc,!lhsError); // (the update has an error)
			epilogues=[]; // (avoids error messages)
		}else finishIndexReplacement(r,sc);
		return lowerIndexReplacement(prologues,epilogues,r,sc,flags);
	}
	be.e1=oe1;
	static if(language==silq){
		// TODO: assignments to fields
		auto semanticDone=false;
		if(auto id=cast(Identifier)be.e1){
			if(cast(AndThenAssignExp)be||cast(OrElseAssignExp)be){
				auto cond=be.e1.copy();
				if(cast(OrElseAssignExp)be){
					auto ncond=mk!UNotExp(cond.loc,cond);
					cond=ncond;
				}
				be.e2.implicitDup=true;
				auto set=mk!AssignExp(be.loc,be.e1,be.e2);
				auto bdy=new CompoundExp([set]);
				bdy.loc=set.loc;
				Expression result=mk!IteExp(be.loc,cond,bdy,null);
				result=statementSemantic(result,sc,flags); // TODO: better error messages
				if(result.isSemCompleted&&!logicType(be.e1.type,be.e2.type)){
					sc.error(format("incompatible types `%s` and `%s` for %s",be.e1.type,be.e2.type,cast(OrElseAssignExp)be?"disjunction":"conjunction"),be.loc);
					result.setSemForceError();
				}
				return result;
			}
			id.byRef=true;
			id.meaning=lookupMeaning(id,Lookup.probingWithCapture,sc,false,null);
			if(id.meaning) typeForDeclAnalyzing(id.meaning);
			if(id.meaning){
				if(!id.meaning.typeConstBlocker&&typeConstBlocked(id.meaning,sc))
					sc.tryUncomputeTypeDependents(id.meaning,id,"assign to"); // (as for other consumptions of the old value)
				id.meaning=sc.split(id.meaning,id);
				id.id=id.meaning.getId;
				id.scope_=sc;
				id.type=id.typeFromMeaning;
				propErr(id.meaning, id);
				if(!id.type&&!id.isSemError()){
					sc.error("invalid forward reference",id.loc);
					id.setSemError();
					be.setSemError();
				}
				if(!id.isSemError()) id.setSemCompleted();
				id.constLookup=false;
			}
			semanticDone=true;
		}
	}else enum semanticDone=false;
	static if(language==silq) auto typeConstBlocks=sc.saveTypeConstBlocks();
	be.e2=expressionSemantic(be.e2,context.nest(cast(CatAssignExp)be?ConstResult.no:ConstResult.yes));
	static if(language==silq) be.e2=weakenUpdated(be.e1,be.e2,typeConstBlocks,true,context.nest(cast(CatAssignExp)be?ConstResult.no:ConstResult.yes));
	propErr(be.e2,be);
	if(!semanticDone){
		void prepareLhs(Expression lhs){
			if(auto id=cast(Identifier)lhs){
				id.byRef=true;
			}else if(cast(IndexExp)lhs||cast(SliceExp)lhs){
				lhs.byRef=true;
			}
		}
		prepareLhs(be.e1);
		be.e1=expressionSemantic(be.e1,context.nestLhs);
		propErr(be.e1,be);
		if(auto id=cast(Identifier)be.e1){
			if(id.meaning&&!id.meaning.isToplevelDeclaration()){ // (not consumed, see `Scope.checkConsumable`)
				if(sc.canInsert(id.meaning.name.id))
					sc.unconsume(id.meaning); // TODO: ok?
			}
		}
	}
	if(be.isSemError()){
		abandonIndexReplacements(sc,!lhsError&&be.e2.isSemError());
		if(auto id=cast(Identifier)be.e1){
			if(id.meaning){
				id.meaning.setSemForceError();
			}
		}
		return be;
	}
	static if(language==silq) checkIndexReplacement(be,sc);
	void checkULhs(Expression lhs,bool indexed=false){
		if(auto id=cast(Identifier)lhs){
			bool isReversible=!!isInvertibleOpAssignExp(be);
			if(!checkAssignable(id.meaning,id.loc,sc,isReversible,false,indexed)){
				id.setSemForceError();
				if(id.meaning) id.meaning.setSemForceError();
				be.setSemError();
			}else if(!isReversible&&!(language==psi&&indexed)){ // (in PSI, indexed aggregates are updated, not forgotten)
				assert(!!id.meaning&&!id.constLookup);
				sc.lastUses.synthesizedForget(id.meaning,id,sc,be);
			}else static if(language==silq) if(!indexed&&id.meaning&&!id.meaning.isSemError()){ // (the update consumes the old version, as a call that defines the new one from it does: e.g., the forgets in a branch of values that depend on it are checked against the consumption, see `updateDependenciesOnConsumption`)
				assert(!id.constLookup&&!id.implicitDup);
				sc.lastUses.consumption(id.meaning,id,sc);
			}
		}else if(auto idx=cast(IndexExp)lhs){
			checkULhs(idx.e,true);
		}else if(auto fe=cast(FieldExp)lhs){
			checkULhs(fe.e,true);
		}else{
		LbadAssgnmLhs:
			sc.error(format("cannot update-assign to %s",lhs),be.e1.loc);
			be.setSemError();
		}
	}
	ABinaryExp ce=null;
	import ast.parser;
	static foreach(op;binaryOps){
		static if(op.endsWith("←")&&op!="←"){
			if(auto ae=cast(BinaryExp!(Tok!op))be){
				ce=new BinaryExp!(Tok!(op[0..$-"←".length]))(be.e1.copy(), be.e2);
				ce.loc=be.loc;
				ae.operation=ce;
			}
		}
	}
	assert(!!ce);
	auto nce=expressionSemantic(ce,context.nestConsumed);
	assert(nce is ce||cast(LetExp)nce&&(cast(LetExp)nce).isForward(true) is ce);
	if(cast(OpenExp)ce.e2) be.e2=ce.e2; // (the operand that the operation opens, see `openOperand`)
	if(auto id=cast(Identifier)be.e1)
		if(auto nid=cast(Identifier)ce.e1)
			if(nid.meaning)
				id.meaning=nid.meaning;
	propErr(ce, be);
	checkULhs(be.e1);
	static if(language==silq){
		if(!be.isSemError()&&!be.e1.type.isClassical()){
			auto id=cast(Identifier)be.e1;
			if(!id){
				sc.error(format("cannot update-assign to quantum expression %s",be.e1),be.e1.loc);
				be.setSemError();
			}else if(!cast(CatAssignExp)be&&(!isInvertibleOpAssignExp(be)||hasQuantumFreeIdentifier(be.e2,id.id))&&id.meaning&&!sc.canForget(id.meaning)){
				sc.error("quantum update must be invertible",be.loc);
				be.setSemError();
			}
		}
	}
	Declaration var=null;
	auto id=cast(Identifier)be.e1;
	auto resultType=ce.type;
	static if(language==psi) if(!be.isSemError()&&ce.type) if(auto idx=cast(IndexExp)be.e1){
		// The operation computes an element. The replacement binds the
		// updated aggregate, just as for an ordinary indexed assignment.
		if(auto root=getIdFromIndex(idx)){
			if(auto t=updatedType(idx,ce.type)){
				id=root;
				resultType=t;
			}else{
				sc.error("incompatible indexed compound assignment",be.loc);
				be.setSemError();
			}
		}
	}
	if(id&&id.meaning&&id.meaning.name){
		void consume(){
			id.constLookup=false;
			sc.consume(id.meaning,id);
			sc.clearConsumed();
		}
		void define(Dependency dependency,DefinitionSources sources){
			auto origId=id.meaning.name.id;
			assert(!var);
			var=addVar(origId,resultType?resultType:!ce.e1.isSemError()?typeForDecl(id.meaning):null,be.loc,sc,be); // (error recovery: keep the type if the operation does not type check, but not where the previous version is erroneous, as its type may not be the type of the operation, e.g., `!ℤ` for `x%=n` with `n:!ℕ`: the new version is erroneous as well)
			if(auto nvd=cast(VarDecl)var) defineKnownValue(nvd,ce); // (the new version)
			static if(language==psi) if(cast(IndexExp)be.e1) sc.deriveVersion(id.meaning,var);
			be.replacements~=AAssignExp.Replacement(id.meaning,var);
			if(var.scope_ is sc){
				sc.addDependency(var,dependency);
				var.definitionSources=sources;
			}else if(var.isSemError()&&sc.canInsert(origId)) sc.insert(var); // (error recovery: an erroneous version, whose uses are not reported, as for a definition, see `makeDeclaration`)
			auto from=typeForDecl(id.meaning),to=typeForDecl(var);
			if(to&&(isFixedIntTy(to)||isℤmodTy(to))&&!joinTypes(from,to)){ // TODO: generalize?
				sc.error(format("operator assign from type `%s` to type `%s` is disallowed",from,to),be.loc);
				static if(language==silq) auto name=id.meaning.name?componentName(id.meaning.name.id):null;
				else string name=null;
				sc.note(format("change the type of `%s` or use a regular assignment",name?name:text(id.meaning)),id.meaning.loc);
				be.setSemError();
			}
		}
		auto dependency=sc.getDependency(id.meaning);
		auto sources=getDependencySources(be.e2,sc);
		if(sources.known){
			sources.reads.remove(id.meaning);
			sources.consume(id.meaning,dependency);
		}
		auto rhsDep=be.e2.getDependency(sc);
		rhsDep.remove(id.meaning);
		dependency.joinWith(rhsDep);
		consume();
		define(dependency,sources);
	}
	be.type=unit;
	if(!be.isSemError()){
		static if(language==silq){
			finishIndexReplacement(be,sc);
		}
	}else{
		abandonIndexReplacements(sc,!lhsError&&be.e2.isSemError());
		epilogues=[]; // (avoids error messages)
		if(id&&id.meaning&&id.meaning.getName.startsWith("__"))
			sc.consume(id.meaning,id);
		foreach(repl;be.replacements)
			if(repl.new_.getName.startsWith("__"))
				sc.consume(repl.new_,null);
	}
	be.setSemCompleted();
	Expression r=be;
	if(be.isSemCompleted()){
		auto ce2=new CompoundExp([be]);
		ce2.loc=be.loc;
		ce2.type=be.type;
		ce2.setSemCompleted();
		r=ce2;
	}
	if(var&&var.scope_) sc.lastUses.definition(var,r);
	return lowerIndexReplacement(prologues,epilogues,r,sc,flags);
}

bool isAssignment(Expression e){
	return cast(AssignExp)e||isOpAssignExp(e);
}

Expression assignSemantic(Expression e,Scope sc,ref StmFlags flags)in{
	assert(isAssignment(e));
}do{
	if(auto ae=cast(AssignExp)e) return assignExpSemantic(ae,sc,flags);
	if(auto be=isOpAssignExp(e)) return opAssignExpSemantic(be,sc,flags);
	assert(0);
}

bool isDefineOrAssign(Expression e){
	return isAssignment(e)||cast(DefineExp)e;
}

Expression defineOrAssignSemantic(Expression e,Scope sc,ref StmFlags flags,bool resetConst=true)in{
	assert(isDefineOrAssign(e));
}do{
	if(isAssignment(e)) return assignSemantic(e,sc,flags);
	if(auto be=cast(DefineExp)e) return defineSemantic(be,sc,flags,resetConst:resetConst);
	assert(0);
}

Expression expectDefineOrAssignSemantic(Expression e,Scope sc,ref StmFlags flags,bool resetConst=true){
	if(auto ce=cast(CommaExp)e){
		static if(language==silq) Expression[] decaying; // (the statements instead of `ce`, if types decay between its parts)
		void part(ref Expression x){
			static if(language==silq){ // (the types that mention a variable that it updates decay before it, e.g., for `x:=vector(k,0:𝔹), k+=1;`, as before a statement, see `statementSemantic`)
				auto isComma=!!cast(CommaExp)x;
				auto decays=isComma?[]:decayTypeMentions(x,sc,flags,resetConst);
				auto typeConstBlockSave=sc.saveTypeConstBlocks();
			}
			x=expectDefineOrAssignSemantic(x,sc,flags,resetConst);
			propErr(x,ce);
			static if(language==silq){
				sc.releaseTypeConstBlocks(typeConstBlockSave,resetConst);
				auto first=x is ce.e1,nested=isComma?cast(CompoundExp)x:null;
				if(!decays.length&&!nested&&!decaying.length) return;
				if(!first&&!decaying.length) decaying=[ce.e1];
				decaying~=decays~(nested?nested.s:[x]);
			}
		}
		part(ce.e1);
		part(ce.e2);
		auto type=definitelyReturns(ce.e1)||definitelyReturns(ce.e2)?bottom:unit;
		static if(language==silq) if(decaying.length){
			auto r=mk!CompoundExp(ce.loc,decaying);
			r.type=type;
			foreach(x;r.s) propErr(x,r);
			if(!r.isSemError()) r.setSemCompleted();
			return r;
		}
		ce.type=type;
		ce.setSemCompleted();
		return ce;
	}
	if(auto ce=cast(CompoundExp)e){
		foreach(ref s;ce.s){
			s=expectDefineOrAssignSemantic(s,sc,flags,resetConst);
			propErr(s,ce);
		}
		ce.type=definitelyReturns(ce)?bottom:unit;
		ce.setSemCompleted();
		return ce;
	}
	if(isDefineOrAssign(e)) return defineOrAssignSemantic(e,sc,flags,resetConst);
	sc.error("expected assignment or variable declaration",e.loc);
	e.setSemError();
	return e;
}


static if(language==silq){

Identifier getReverse(Location loc,Scope isc,Annotation annotation,bool outerWanted)in{
	assert(annotation>=Annotation.mfree);
}do{
	auto r=getPreludeSymbol(annotation==Annotation.qfree?"__reverse_qfree":"reverse",loc,isc);
	if(!outerWanted) r.outerWanted=false; // TODO: is there a better solution than this?
	return r;
}

bool isReverse(Identifier id){
	return isPreludeSymbol(id) == "reverse";
}

bool isReverse(Declaration decl){
	return isPreludeSymbol(decl) == "reverse";
}

Parameter[] makeParams(C,R,T)(C isConst,R paramNames,T types,Location loc)in{
	assert(isConst.length==paramNames.length);
}do{
	return zip(isConst,paramNames,types).map!((x){
		auto isConst=x[0], name=new Identifier(x[1]), type=x[2];
		name.loc=loc;
		name.type=type;
		auto param=mk!Parameter(loc,isConst,name,type);
		return param;
	}).array;
}

Expression[] makeIdentifiers(S)(S names,Location loc){
	return names.map!((name){
		Expression id=mk!Identifier(loc,name);
		return id;
	}).array;
}

Expression[] makeIndexLookups(I)(Id name,I indices,Location loc){
	return indices.map!((i){
		auto id=mk!Identifier(loc,name);
		auto index=LiteralExp.makeInteger(i);
		index.loc=loc;
		Expression idx=mk!IndexExp(loc,id,index);
		return idx;
	}).array;
}

Expression lookupParams(Parameter[] params, bool isTuple,Location loc)in{
	assert(isTuple||params.length==1);
}do{
	auto args=params.map!((p){
		auto id=new Identifier(p.name.id);
		id.meaning=p;
		id.loc=p.loc;
		Expression r=id;
		return r;
	}).array;
	auto narg=isTuple?new TupleExp(args):args[0];
	narg.loc=loc;
	return narg;
}

Expression makeReverseCall(Expression ce1,Annotation annotation,bool check,Scope sc,Location loc,bool outerWanted){
	auto ce2=new CallExp(getReverse(loc,sc,annotation,outerWanted),ce1,false,false);
	ce2.checkReverse=check;
	ce2.loc=loc;
	return ce2;
}

CompoundExp makeLambdaBody(Expression ce2,Location loc){
	auto ret=mk!ReturnExp(loc,ce2);
	auto body_=new CompoundExp([ret]);
	body_.loc=loc;
	return body_;
}

Expression makeLambda(Parameter[] params,bool isTuple,bool isSquare,Annotation annotation,CompoundExp body_,Location loc){
	auto def=new FunctionDef(null,params,isTuple,null,body_);
	def.isSquare=isSquare;
	def.annotation=annotation;
	def.loc=loc;
	auto le=mk!LambdaExp(loc,def);
	return le;
}

void noteMovedCaptures(Expression f,Scope sc){ // (if the definition of the function is known)
	FunctionDef fd=null;
	for(f=unwrap(f);f&&!fd;){
		if(auto le=cast(LambdaExp)f) fd=le.fd;
		auto id=cast(Identifier)f;
		f=null;
		if(!id) break;
		auto meaning=id.meaning;
		while(meaning&&meaning.splitFrom) meaning=meaning.splitFrom;
		if(auto mfd=cast(FunctionDef)meaning) fd=mfd;
		if(auto vd=cast(VarDecl)meaning) if(vd.initializer) f=unwrap(vd.initializer);
	}
	if(!fd||!fd.fscope_) return;
	foreach(capture;fd.capturedDecls){
		auto type=typeForDecl(capture);
		if(!type||type.isClassical()||!fd.isConsumedCapture(capture)) continue;
		sc.note(format("`%s` is moved into the function here",capture.getName),fd.captures[capture][0].loc);
	}
}

Expression tryReverse(Identifier reverse,Expression f,bool isSquare,bool isClassical,Scope sc,bool check,bool simplify){
	bool errors=false;
	auto ft=cast(FunTy)f.type;
	if(!ft) return null;
	bool outerWanted=reverse.outerWanted;
	auto ft2=cast(FunTy)ft.cod;
	if(ft2&&ft.isSquare&&ft.isConst.all&&!ft2.isSquare){
		auto loc=f.loc;
		auto names=iota(ft.names.length).map!(i=>"`arg_"~(ft.names[i]?ft.names[i].str:text(i)));
		auto types=iota(ft.nargs).map!((i){
			auto type=ft.argTy(i);
			if(type==typeTy){
				bool checkType(Expression ty){
					if(ty.isQuantum) return true;
					return !ty.hasFreeVar(ft.names[i]);
				}
				bool ok=true;
				foreach(j;0..ft2.nargs){
					if(ft2.isConstForReverse[j]) continue;
					ok&=checkType(ft2.argTy(j));
					if(!ok) break;
				}
				if(ok) ok&=checkType(ft2.cod);
				if(!ok) type=qtypeTy;
			}
			return type;
		});
		auto params=makeParams(ft.isConst,names,types,loc);
		auto narg=lookupParams(params,ft.isTuple,loc);
		auto ce1=new CallExp(f.copy,narg,true,false);
		ce1.e.implicitDup=false;
		ce1.loc=loc;
		auto ce2=makeReverseCall(ce1,Annotation.mfree,check,sc,loc,outerWanted);
		auto body_=makeLambdaBody(ce2,loc);
		auto le=makeLambda(params,ft.isTuple,ft.isSquare,ft.annotation,body_,loc);
		return le;
	}
	if(check && ft.annotation<Annotation.mfree){
		sc.error("reversed function must be `mfree`",f.loc);
		explainAnnotation(sc,f,Annotation.mfree);
		f.setSemForceError();
		errors=true;
	}
	if(check && !(ft.captureAnnotation==CaptureAnnotation.const_||ft.isClassical())){
		sc.error("reversed function must be classical or cannot have `moved` captures",f.loc);
		noteMovedCaptures(f,sc);
		f.setSemForceError();
		if(auto id=cast(Identifier)unwrap(f)) if(id.meaning&&!id.meaning.isToplevelDeclaration()) id.meaning.setSemForceError(); // (not consumed by the reversal)
		errors=true;
	}
	Expression weakCod=null;
	if(ft.cod.hasAnyFreeVar(ft.names)){
		import ast.type:eliminateNames;
		weakCod=eliminateNames(ft.cod,ft.names); // (e.g., `𝔹[]` for `𝔹^n`: the reversed function checks the length)
		if(!weakCod){
			sc.error("arguments of reversed function call cannot appear in result type",f.loc);
			f.setSemForceError();
			errors=true;
		}
	}
	if(!errors){
		auto loc=f.loc;
		auto r=reverseCallRewriter(ft,loc);
		if(weakCod){
			r.returnType=weakCod;
			r.weakened=true;
		}
		if(!r.innerNeeded){
			if(!check){
				if(equal(ft.isConst,only(true,false))){
					auto τ=ft.argTy(0),χ=ft.argTy(1),φ=ft.cod;
					auto arg=new TupleExp([τ,χ,φ]);
					arg.loc=reverse.loc;
					arg.type=tupleTy([τ.type,χ.type,φ.type]);
					arg.setSemCompleted();
					auto nce=mk!CallExp(reverse.loc,reverse,arg,true,false);
					auto rtype=funTy([true,false],tupleTy([τ,φ]),χ,ft.isSquare,true,ft.annotation,ft.isClassical);
					nce.type=funTy([true],f.type,rtype,false,false,Annotation.qfree,ft.isClassical);
					nce.setSemCompleted();
					auto res=new CallExp(nce,f,isSquare,isClassical);
					res.checkReverse=false;
					res.type=rtype;
					res.setSemCompleted();
					return res;
				}
			}
			return null;
		}
		if(check&&r.movedType.hasClassicalComponent()){
			sc.error("reversed function cannot have classical components in `moved` arguments", f.loc);
			errors=true;
		}
		if(errors) return null;
		auto le=r.wrapInner(f);
		auto rev=makeReverseCall(le,ft.annotation,check,sc,loc,outerWanted);
		if(!r.outerNeeded||!reverse.outerWanted) return rev;
		auto le2=r.wrapOuter(rev,simplify);
		return le2;
	}
	return null;
}

Expression tryReverseSemantic(CallExp ce,ExpSemContext context){
	auto reverse=cast(Identifier)ce.e;
	assert(reverse&&isReverse(reverse));
	static if(language==silq){
		auto forReversalBefore=forReversal;
		forReversal=true;
		scope(failure) forReversal=forReversalBefore;
	}
	ce.arg=expressionSemantic(ce.arg,context.nestConst);
	static if(language==silq) forReversal=forReversalBefore;
	static if(language==silq) if(ce.arg.type&&!ce.arg.isSemError()&&!cast(FunTy)ce.arg.type) if(auto uft=cast(FunTy)unfoldTypeVariables(ce.arg.type)){ // (as for the callee of a call, see `callSemantic`)
		auto narg=mk!TypeAnnotationExp(ce.arg.loc,ce.arg,uft,TypeAnnotationType.annotation);
		ce.arg=expressionSemantic(narg,context.nestConst);
	}
	enum simplify=true;
	auto r=tryReverse(reverse,ce.arg,ce.isSquare,ce.isClassical,context.sc,ce.checkReverse,simplify);
	if(ce.arg.isSemError())
		return null;
	if(!r) return null;
	r=expressionSemantic(r,context);
	if(r.isSemError()){
		ce.setSemForceError();
		return ce;
	}
	return r;
}

}

Expression qabortSemantic(bool isPresemantic,T,string name="__qabort")(CallExp ce,T context)if(is(T==ExpSemContext)&&!isPresemantic||is(T==DefineLhsContext)){
	auto sc=context.sc;
	static if(is(T==ExpSemContext)){
		ce.arg=expressionSemantic(ce.arg,context);
	}else{
		ce.arg=expressionSemantic(ce.arg,context.expSem);
	}
	propErr(ce.arg,ce);
	if(ce.arg.isSemCompleted){
		auto ty=typeSemantic(ce.arg,context.sc);
		if(ty){
			if(!isQuantum(ty)){
				sc.error("argument to `"~name~"` must be a `qtype`",ce.arg.loc);
				sc.note(format("type of argument is `%s`",ty.type),ce.arg.loc);
				ce.setSemError();
			}
		}else ce.setSemError();
		ce.type=ty;
	}
	ce.constLookup=!!context.constResult;
	ce.setSemCompleted();
	auto id=new Identifier("a");
	id.type=qtypeTy;
	id.setSemEvaluated();
	ce.e.type=productTy([true],[Id.intern("a")],qtypeTy,id,false,false,CaptureAnnotation.const_,Annotation.qfree,false);
	return ce;
}

bool satisfyRestriction(Scope sc,Annotation annotation,out Annotation restriction,Expression cause){
	for(;;){ // weakening an annotation may expose another restriction
		FunctionDef reason=null;
		restriction=sc.restriction(reason);
		if(annotation>=restriction) return true;
		if(!reason||!reason.inferAnnotation||annotation>=reason.annotation) return false;
		if(reason.sealed) reason.unseal();
		reason.weakenAnnotation(annotation,cause);
		reason.ftype=null;
		setFtype(reason,true);
		static if(language==silq) restartForAnnotation(reason,sc);
	}
}

/// first `return` in `e` that is executed under quantum control, with the innermost quantum `if` controlling it
/// (with `lenient`, falls back to any `return`)
RestrictionCause findQuantumReturn(Expression e,bool lenient=true){
	static RestrictionCause find(Expression e,Expression control,bool quantumControl){
		if(!e) return RestrictionCause.init;
		if(auto re=cast(ReturnExp)e) return quantumControl?RestrictionCause(re,control):RestrictionCause.init;
		if(auto ce=cast(CompoundExp)e){
			foreach(s;ce.s) if(auto r=find(s,control,quantumControl)) return r;
			return RestrictionCause.init;
		}
		if(auto ite=cast(IteExp)e){
			static if(language==silq) bool quantumCond=ite.cond.type&&!ite.cond.type.isClassical();
			else enum quantumCond=false;
			if(quantumCond) control=ite;
			if(auto r=find(ite.then,control,quantumControl||quantumCond)) return r;
			return find(ite.othw,control,quantumControl||quantumCond);
		}
		if(auto fe=cast(ForExp)e) return find(fe.bdy,control,quantumControl);
		if(auto we=cast(WhileExp)e) return find(we.bdy,control,quantumControl);
		if(auto re=cast(RepeatExp)e) return find(re.bdy,control,quantumControl);
		static if(language==silq) if(auto dw=cast(DoWhileExp)e){
			if(auto r=find(dw.bdy,control,quantumControl)) return r;
			return find(dw.reset,control,quantumControl);
		}
		if(auto we=cast(WithExp)e) return find(we.bdy,control,quantumControl);
		return RestrictionCause.init;
	}
	if(auto r=find(e,null,false)) return r;
	return lenient?find(e,null,true):RestrictionCause.init;
}

/// describes a violation of `restriction` imposed by `cause`, e.g., "function call under quantum control must be `mfree`"
string restrictionViolation(RestrictionCause cause,Annotation restriction,string what,string action){
	auto ann=annotationToString(restriction);
	if(cast(IteExp)cause.cause||cast(ALogicExp)cause.cause||cast(ReturnExp)cause.cause)
		return format("%s under quantum control must be `%s`",what,ann);
	if(cast(WithExp)cause.cause)
		return format("%s in `with` transformation must be `%s`",what,ann);
	if(cast(LetExp)cause.cause)
		return format("%s within type must be `%s`",what,ann);
	if(cast(FunctionDef)cause.cause)
		return format("cannot %s within `%s` function",action,ann);
	return format("cannot %s in `%s` context",action,ann);
}

/// explains why a restriction of at least `annotation` is imposed by `cause`
void explainRestriction(Scope sc,RestrictionCause cause,Annotation annotation){
	if(!cause) return;
	if(auto fd=cast(FunctionDef)cause.cause){
		if(fd.annotationLoc.rep.length)
			sc.note(format("%s is annotated `%s`",fd.name?format("`%s`",fd.getName):"function",fd.annotationLoc.rep),fd.annotationLoc);
	}else if(auto pt=cast(ProductTy)cause.cause){
		sc.note(format("function type is annotated `%s`",annotationToString(pt.annotation)),pt.loc);
	}else if(auto ite=cast(IteExp)cause.cause){
		sc.note("quantum control introduced here",ite.cond.loc);
	}else if(auto le=cast(ALogicExp)cause.cause){
		sc.note("quantum control introduced here",le.e1.loc);
	}else if(auto re=cast(ReturnExp)cause.cause){
		if(cause.laterIterations) sc.note("loop iterations after this quantum-controlled `return` are under quantum control",re.loc);
		else sc.note("code after this quantum-controlled `return` is under quantum control",re.loc);
		if(auto ite=cast(IteExp)cause.control)
			sc.note("`return` is controlled by this quantum condition",ite.cond.loc);
	}else if(auto we=cast(WithExp)cause.cause){
		sc.note(format("transformation of `with` statement must be `%s` (it is reversed)",annotationToString(annotation)),we.trans.loc);
	}
}

FunctionDef calleeFunctionDef(Expression callee,int depth=0){
	if(!callee||depth>8) return null;
	callee=unwrap(callee);
	if(auto id=cast(Identifier)callee){
		if(auto fd=cast(FunctionDef)id.meaning) return fd;
		if(auto vd=cast(VarDecl)id.meaning) return calleeFunctionDef(vd.initializer,depth+1); // (variable initialized with a function)
		return null;
	}
	if(auto le=cast(LambdaExp)callee) return le.fd;
	if(auto ce=cast(CallExp)callee){ // e.g., `f[n]` for `def f[n:!ℕ](...)`
		if(!ce.isSquare) return null;
		auto fd=calleeFunctionDef(ce.e,depth+1);
		if(!fd||!fd.isSquare||!fd.body_||fd.body_.s.length!=1) return null;
		if(auto ret=cast(ReturnExp)fd.body_.s[0]) return calleeFunctionDef(ret.e,depth+1);
	}
	return null;
}
bool returnTypeUnknown(FunctionDef fd){ // (a function with an error whose return type `⊥` is inferred only from `return` statements with errors, e.g., `def f(x:𝔹){ return tqx(x); }`, rather than declared or from its body, e.g., for `def f(){ x:=tqx; assert(false); }`, or whose return type `𝟙` is inferred only from the end of its body, which it may not reach but for an error, e.g., `def f(n:!ℕ){ while tqx(n) { n+=1; } }`, or whose return type annotation has an error, e.g., `def f():tqx(!𝔹){ return true; }`)
	if(fd&&fd.rret) return fd.rret.isSemError();
	return fd&&fd.fscope_&&(fd.fscope_.erroneousReturn||fd.fscope_.endByError);
}
bool returnTypeUnknown(FunctionDef fd,Expression cod){ // (whether the return type `cod` of `fd` is such a type)
	return fd&&(isEmpty(cod)||cod==unit&&fd.fscope_&&fd.fscope_.endByError)&&returnTypeUnknown(fd);
}
bool returnTypeUnknown(CallExp ce){ // (a call of such a function)
	if(!ce.e.isSemError()) return false;
	auto ft=cast(FunTy)ce.e.type;
	return ft&&returnTypeUnknown(calleeFunctionDef(ce.e),ft.cod);
}
string describeCallee(Expression callee){
	if(cast(LambdaExp)unwrap(callee)) return "lambda";
	return format("`%s`",callee);
}

/// explains why the inferred annotation of `fd` is below `annotation`, following the call path (returns whether any note was given)
bool explainAnnotation(Scope sc,FunctionDef fd,string description,Annotation annotation){
	FunctionDef[] visited;
	while(fd&&fd.annotation<annotation&&!visited.canFind(fd)){
		visited~=fd;
		auto cause=fd.weakenedBy[annotation];
		if(!cause) break;
		auto ann=annotationToString(annotation);
		if(auto ce=cast(CallExp)cause){
			sc.note(format("%s is not `%s` because it calls %s",description,ann,describeCallee(ce.e)),ce.loc);
			fd=calleeFunctionDef(ce.e);
			description=describeCallee(ce.e);
		}else if(auto vfe=cast(VectorForExp)cause){
			sc.note(format("%s is not `%s` because of this vector comprehension",description,ann),vfe.loc);
			fd=vfe.fd;
			description="vector comprehension";
		}else{
			sc.note(format("%s is not `%s` because of this",description,ann),cause.loc);
			break;
		}
	}
	return visited.length&&visited[0].weakenedBy[annotation];
}
bool explainAnnotation(Scope sc,Expression callee,Annotation annotation){
	return explainAnnotation(sc,calleeFunctionDef(callee),describeCallee(callee),annotation);
}

Expression callSemantic(bool isPresemantic=false,T)(CallExp ce,T context)if(is(T==ExpSemContext)&&!isPresemantic||is(T==DefineLhsContext)){
	enum isRhs=is(T==ExpSemContext);
	static if(!isRhs){
		bool analyzeConstArgs=!isPresemantic;
	}
	auto argSemantic(Expression e,T context)in{
		assert(!!e);
	}do{
		static if(!isRhs){
			if(context.constResult){
				if(!analyzeConstArgs) return e;
				return expressionSemantic(e,context.expSem);
			}
			return defineLhsSemantic!isPresemantic(e,context);
		}else{
			static if(language==silq) if(!context.constResult) if(auto trial=context.sc.getWithTransTrial()){ // (see `WithTransTrial.copiesComponents`)
				trial.movedArguments++;
				scope(exit) trial.movedArguments--;
				return expressionSemantic(e,context);
			}
			return expressionSemantic(e,context);
		}
	}
	void argSemanticWithoutFunction(){ // (assumed to consume the argument, or to borrow it in a condition, which usually reads it, without further diagnostics: the uses are erroneous)
		static if(!isPresemantic){
			auto handler=context.sc.handler;
			handler.suppress++;
			scope(exit) handler.suppress--;
			static if(isRhs){
				auto fd=calleeFunctionDef(ce.e); // (a function whose parameters are known, e.g., with an erroneous parameter type)
				if(fd&&fd.isSquare&&!ce.isSquare&&fd.body_&&fd.body_.s.length==1) if(auto ret=cast(ReturnExp)fd.body_.s[0]) fd=calleeFunctionDef(ret.e); // (omitted square-bracket arguments)
				auto isConst=fd&&fd.isSquare==ce.isSquare?fd.params.map!(p=>p.isConst).array:[];
				if(isConst.length&&isConst.all!(c=>c==isConst[0])) ce.arg=expressionSemantic(ce.arg,isConst[0]?context.nestConst:context.nestConsumed);
				else ce.arg=expressionSemantic(ce.arg,context.condition?context.nestConst:context.nestConsumed);
			}else ce.arg=defineLhsSemantic!isPresemantic(ce.arg,context.nest(ConstResult.no,bottom,null));
			foreach(e;ce.arg.subexpressions) if(auto id=cast(Identifier)e) id.erroneousUse=true;
		}else foreach(e;ce.arg.subexpressions) if(auto idx=cast(IndexExp)e) if(auto id=getIdFromIndex(idx)){ // (the replaced components are not known, e.g., `b[0]` in `X(tqx(b[0])):=b[0]`, see `defineLhsSemanticImpl(IndexExp)`)
			auto meaning=id.meaning?id.meaning:context.sc.lookup(id,false,true,Lookup.probing,null);
			if(meaning&&!cast(DeadDecl)meaning) meaning.setSemForceError();
		}
	}
	static if(language==silq&&isRhs) if(!ce.checkReverse&&!ce.isSquare) if(auto sce=cast(CallExp)ce.e){
		if(sce.isSquare&&!sce.isSemCompleted()&&cast(Identifier)sce.e){
			sce.e=expressionSemantic(sce.e,context.nestCalled);
			if(auto id=cast(Identifier)sce.e) if(isReverse(id)) ce.e=id;
		}
	}
	static if(isRhs){
		ce.e=expressionSemantic(ce.e,context.nestCalled);
		ce.e=openOperand(ce.e,context.nestCalled);
		static if(language==silq) if(isBuiltInCall(ce)==BuiltIn.move) return moveSemantic(ce,context);
		static if(language==silq) if(!context.inType&&!cast(Identifier)ce.e) holdValue(ce.e,context.sc); // (while the arguments are evaluated)
	}else static if(!isPresemantic){
		static if(language==silq){
			auto forReversalBefore=forReversal;
			forReversal=true;
			scope(failure) forReversal=forReversalBefore;
		}
		ce.e=expressionSemantic(ce.e,context.expSem.nestCalled);
		static if(language==silq) forReversal=forReversalBefore;
	}else{
		auto state=context.sc.getStateSnapshot(true);
		auto analyzedFun=expressionSemantic(ce.e.copy(),context.expSem.nestCalled);
		if(analyzedFun.isSemError()) ce.e=analyzedFun;
		else{
			ce.e.type=analyzedFun.type;
			context.sc.restoreStateSnapshot(state);
		}
	}
	if(ce.e.type&&!ce.e.isSemError()&&!cast(FunTy)ce.e.type) if(auto uft=cast(FunTy)unfoldTypeVariables(ce.e.type)){ // (the value of a type variable, e.g., `f(x)` for `f:t` after `t:=!ℕ→!ℕ`, as for operators)
		static if(isPresemantic) ce.e.type=uft;
		else{
			auto nfun=mk!TypeAnnotationExp(ce.e.loc,ce.e,uft,TypeAnnotationType.annotation);
			static if(isRhs) ce.e=expressionSemantic(nfun,context.nestCalled);
			else ce.e=expressionSemantic(nfun,context.expSem.nestCalled);
		}
	}
	static if(!isPresemantic)
	if(ce.e.type){
		if(auto ft=cast(FunTy)ce.e.type){
			if(ft.captureAnnotation==CaptureAnnotation.once){
				Dependency getDependency(Declaration meaning,bool isLambda){
					if(auto fd=cast(FunctionDef)meaning)
						return getFunctionDependency(fd,context.sc,true);
					static if(language==silq) if(auto le=definingLambda(meaning)) // (the spent version keeps only the `const` captures, as for a local function, e.g., of `y` for `foo:=λ()qfree{ x⊕=y; return x; }`)
						return getFunctionDependency(le.fd,context.sc,true);
					return context.sc.getDependency(meaning);
				}
				bool ok=false;
				void handleDeclaration(Declaration meaning){
					if(!meaning) return;
					auto dep=getDependency(meaning,false);
					auto nft=ft.setCaptureAnnotation(CaptureAnnotation.spent);
					auto var=addVar(meaning.getId,nft,meaning.loc,context.sc);
					var.scope_=context.sc;
					if(meaning.isSemError())
						var.setSemForceError();
					context.sc.addDependency(var,dep);
					context.sc.lastUses.definition(var,ce);
					auto nid=mk!Identifier(ce.e.loc,var.getId);
					nid.scope_=context.sc;
					nid.meaning=var;
					nid.constLookup=true;
					nid.type=nft;
					nid.sstate=SemState.completed;
					context.sc.blockConst(var,nid);
					ce.newFunctionVar=var;
					ok=true;
				}
				if(auto id=cast(Identifier)unwrap(ce.e)){
					handleDeclaration(id.meaning);
				}
				if(!ok){
					Dependency dep;
					if(auto le=cast(LambdaExp)unwrap(ce.e)){
						dep=getDependency(le.fd,true);
					}else{
						dep=.getDependency(ce.e,context.sc);
					}
					if(dep.isTop){
						context.sc.error("unable to forget `const` captures of `once` function",ce.e.loc);
						ce.e.setSemForceError();
					}
				}
			}else if(ft.captureAnnotation==CaptureAnnotation.spent){
				context.sc.error("cannot call `once` function again",ce.e.loc);
				// TODO: show location of first call if possible
				ce.e.setSemForceError();
			}
		}
	}
	propErr(ce.e,ce);
	if(!ce.e.type){
		assert(ce.isSemError());
		argSemanticWithoutFunction();
		return ce;
	}
	static if(isRhs) scope(success){ // (error recovery: the return type is not known, e.g., for `f(x)` with `def f(x:𝔹){ return tqx(x); }`, whose return type `⊥` is not inferred from a `return`: as for a callee without a type, the call has no type, rather than `⊥`, and the consumption of the argument is not reported again)
		if(ce&&ce.type&&returnTypeUnknown(ce)){
			ce.type=null;
			ce.setSemError();
			foreach(e;ce.arg.subexpressions) if(auto id=cast(Identifier)e) id.erroneousUse=true;
		}
	}
	auto sc=context.sc, constResult=context.constResult, inType=context.inType;
	scope(success){
		if(ce&&!ce.isSemError()&&sc){ // (sc can be null when called from combineTypes)
			if(auto ft=cast(FunTy)ce.e.type){
				if(inType){
					static if(language==silq){
						if(ft.annotation<Annotation.qfree){
							sc.error(format("function called within type must be `qfree`"),ce.loc);
							explainAnnotation(sc,ce.e,Annotation.qfree);
							ce.setSemError();
						}
					}else static if(language==psi){
						if(ft.annotation<Annotation.pure_){
							sc.error(format("function called within type must be `pure`"),ce.loc);
							explainAnnotation(sc,ce.e,Annotation.pure_);
							ce.setSemError();
						}
					}
				}
				auto restriction=Annotation.none;
				if(sc&&!satisfyRestriction(sc,ft.annotation,restriction,ce)){
					auto cause=sc.restrictionCause(restriction);
					auto action=ft.annotation==Annotation.none?format("call function `%s`",ce.e):format("call `%s` function `%s`",annotationToString(ft.annotation),ce.e);
					sc.error(restrictionViolation(cause,restriction,"function call",action),ce.loc);
					explainRestriction(sc,cause,restriction);
					explainAnnotation(sc,ce.e,restriction);
					ce.setSemError();
				}
				static if(language==silq && isRhs){
					if((isType(ce)||isQNumeric(ce))&&ce.isClassical_)
						ce.type=getClassicalTy(ce.type);
					if(ce.e.type.isClassical()&&ce.arg.type.isClassical()&&ft.annotation>=Annotation.qfree&&!callsLoopFunction(ce)){
						if(auto classical=ce.type.getClassical())
							ce.type=classical;
					}
					setConstResult(ce,context);
				}
			}
		}
	}
	auto fun=ce.e;
	bool matchArg(FunTy ft){
		bool error=false, explained=false;
		void checkArg(size_t i,ref Expression exp,ExpSemContext acontext)in{
			assert(exp.isSemFinal(),text(exp));
		}do{
			if(exp.isSemError()) return;
			bool dependent=i<ft.names.length&&ft.cod.hasFreeVar(ft.names[i]);
			if(dependent){
				bool whole=ft.isTuple&&!cast(TupleExp)ce.arg; // (an argument for all parameters)
				auto aty=exp.type;
				if(whole){
					auto tt=aty?aty.isTupleTy():null;
					aty=tt&&i<tt.length?tt[i]:null;
				}
				dependent=dependsOnValue(ft.cod,ft.names[i],aty); // (e.g., not on `measure(q)` for `!𝔹^x.length` with `q:𝔹^n`)
				static bool ofVectors(Expression type){ // (e.g., `⋃[n:!ℕ]. !ℕ^(2·n)`)
					auto ut=cast(UnionTy)type;
					while(ut&&cast(UnionTy)ut.cod) ut=cast(UnionTy)ut.cod;
					return ut&&cast(VectorTy)ut.cod;
				}
				if(dependent&&!whole&&(cast(ArrayTy)aty&&!(aty.isClassical()&&exp.getAnnotation()>=pure_)||ofVectors(aty))&&lengthOnly(ft.cod,ft.names[i])){ // (only on the length of the array, which it opens, as for a generic parameter, see `openArguments`)
					exp=openOperand(exp,acontext,true);
					dependent=dependsOnValue(ft.cod,ft.names[i],exp.type);
				}
			}
			if(dependent){
				void reportImpure()(){
					static if(language==silq){
						sc.error(format("argument must be `qfree` (return type `%s` depends on parameter `%s`)",ft.cod,ft.names[i]),exp.loc);
						sc.note(format("perhaps store it in a local variable before passing it as an argument"),exp.loc);
					}else static if(language==psi){
						sc.error(format("argument must be `pure` (return type `%s` depends on parameter `%s`)",ft.cod,ft.names[i]),exp.loc);
						sc.note(format("perhaps store it in a local variable before passing it as an argument"),exp.loc);
					}else static assert(0);
				}
				auto value=exp;
				if(exp.type.isClassical()&&!acontext.inType){ // (the parts that are not `qfree` are opened into witnesses, see `witnessParts`)
					exp=witnessParts(exp,acontext,ft.names[i]);
					value=exp.eval();
				}
				static if(language==silq){
					bool classical=exp.type.isClassical(), qfree=value.isQfree();
					if((!classical||!qfree)){
						if(classical){ // TODO: could just automatically deduce existential type
							reportImpure();
						}else{
							sc.error(format("argument must be classical (return type `%s` depends on parameter `%s`)",ft.cod,ft.names[i]),exp.loc);
						}
						ce.setSemError();
						error=true;
					}
				}else static if(language==psi){
					if(!value.isPure()){
						reportImpure();
						ce.setSemError();
						error=true;
					}
				}
				void report(string msg,Location loc){
					sc.error(msg,loc);
					sc.note(format("return type `%s` of function call depends on parameter `%s`",ft.cod,ft.names[i]),ce.loc);
					ce.setSemError();
					error=true;
				}
				foreach(id;value.freeVars){
					if(!id.meaning) continue;
					if(isUnionWitness(id.meaning)&&id.meaning.scope_&&id.meaning.scope_ !is sc&&id.meaning.scope_.isNestedIn(sc)) continue; // (a witness that a function within the argument declares, which `freeVars` does not know as bound, see `openUnions`; not other variables of nested scopes, e.g., a capture that a closure in the argument moves)
					if(id.constLookup||id.implicitDup){
						typeConstBlockDecl(id.meaning,ce,sc);
					}else{
						report(format("cannot consume `%s`",id),id.loc);
					}
				}
			}
		}
		static if(!isRhs){
			Declaration consumedMeaning(Identifier id,ref bool available){ // (of a name in the arguments; `available`: it is not consumed)
				DeadDecl[] failures;
				auto meaning=lookupMeaning(id,Lookup.probing,sc,false,&failures);
				available=!!meaning;
				static Declaration consumed(Declaration d){
					if(auto cd=cast(ConsumedDecl)d) return cd.use.meaning;
					if(auto dm=cast(DeadMerge)d) if(dm.mergedFrom.length==1) return consumed(dm.mergedFrom[0]);
					return null;
				}
				return !meaning&&failures.length==1?consumed(failures[0]):meaning;
			}
			bool movesVariable(Expression arg){ // (the argument contains a variable or a component of a variable where a definition with it as its left-hand side would define it, e.g., `r[0]` for `(r[0],1)`: reversed functions may define their classical parameters in the future, so that such arguments must be copies)
				arg=unwrap(arg);
				if(cast(Identifier)arg) return true;
				bool defines(Expression e){
					e=unwrap(e);
					if(auto id=cast(Identifier)e){
						if(id.name.canFind("₍")) return false; // (as below)
						if(!id.name.startsWith("__")) return true;
						bool available; // (a component that the transformation of a `with` statement borrows; other temporaries are inputs)
						return !id.meaning&&consumedMeaning(mk!Identifier(id.loc,id.id),available)&&!available;
					}
					if(cast(IndexExp)e||cast(SliceExp)e) return !!getIdFromComponent(e);
					if(auto tpl=cast(TupleExp)e) return tpl.e.any!defines;
					if(auto vec=cast(VectorExp)e) return vec.e.any!defines;
					if(auto cat=cast(CatExp)e) return defines(cat.e1)||defines(cat.e2);
					return false;
				}
				return defines(arg);
			}
			void badReverseImplicitDup(Expression arg){
				if(!ce.checkReverse) return;
				if(auto id=cast(Identifier)unwrap(arg)) if(id.name.canFind("₍")) return; // (a witness of a union, which programs cannot name, for a length, e.g., `n₍₀₎` for `xs.length` in the function of a lowered loop, see `ast.type.isUnionWitness`)
				auto display=arg; // (without the `dup` that the analysis of a transformation inserts implicitly)
				for(;;){
					auto tae=cast(TypeAnnotationExp)display;
					if(!tae||tae.annotationType!=TypeAnnotationType.annotation) break;
					display=tae.e;
				}
				if(cast(Identifier)display&&(cast(Identifier)display).meaning){
					auto nid=mk!Identifier(display.loc,(cast(Identifier)display).id);
					nid.meaning=(cast(Identifier)display).meaning;
					display=nid;
				}else{ // (display temporaries as their initializers)
					display=display.copy();
					display.brackets=0;
					foreach(x;display.subexpressions) x.implicitDup=false;
					sc.handler.suppress++;
					scope(exit) sc.handler.suppress--;
					foreach(x;display.subexpressions){
						if(auto id=cast(Identifier)x) if(!id.meaning){ bool available; id.meaning=consumedMeaning(id,available); }
						if(auto tae=cast(TypeAnnotationExp)x) if(!tae.t.isSemFinal()){ // (e.g., `!uint[2]`, not `¬uint[2]`)
							auto type=expressionSemantic(tae.t.copy(),ExpSemContext.forType(sc));
							if(type.isSemCompleted()&&!type.isSemError()) tae.t=type;
						}
					}
				}
				sc.error(format("use `dup(%s)` for `moved` classical argument of reversed function call",display),arg.loc);
				arg.setSemForceError();
				error=true;
			}
		}
		if(ft.isTuple){
			if(auto tpl=cast(TupleExp)ce.arg){
				void wrongNumberOfArgs(){
					explainArgumentCount(ce,ft,tpl.length,sc);
					tpl.setSemForceError(); // (the arguments may have been analyzed already)
					error=explained=true;
				}
				bool defaultIsConst=ft.isSquare;
				if(ft.nargs!=tpl.length){
					if(ft.isConst.any!(c=>c!=ft.isConst[0])){
						wrongNumberOfArgs();
					}else{
						defaultIsConst=ft.isConst.all;
					}
				}
				if(!tpl.isSemError()){
					static if(isRhs&&language==silq){
						auto callArgSave=sc.saveTypeConstBlocks();
						Declaration[] heldArgBlocks; // (see `holdValue`)
						ExpSemContext[] argContexts;
						bool acceptsWeakened(size_t j,Expression weak){ // (an argument whose parameter type is not inferred from it, e.g., `𝔹[]` for `x:𝔹^n` in `foo(x,move(n))` with `foo(xs:𝔹[],t:!ℕ)`, see `weakenHeld`)
							if(j>=ft.nargs||tpl.e.length!=ft.nargs) return false;
							auto pty=ft.argTy(j);
							return !pty.freeIdentifiers.any!(id=>!id.meaning)&&!pty.hasAnyFreeVar(ft.names)&&isSubtype(weak,pty);
						}
					}
					foreach(i,ref exp;tpl.e){
						auto realIsConst=(ft.nargs==tpl.e.length?ft.isConst[i]:defaultIsConst);
						static if(isRhs&&language==silq){
							if(i>0){
								sc.filterTypeConstBlocks(callArgSave,(Declaration decl){
									bool mentions(Expression type){
										if(!type) return false;
										foreach(id;type.freeIdentifiers){
											if(id.meaning){
												if(id.meaning.canonicalSource is decl.canonicalSource)
													return true;
											}else if(id.name==decl.getName) return true;
										}
										return false;
									}
									foreach(j;0..min(i,ft.nargs)){ // (the number of arguments can be wrong)
										if(mentions(ft.argTy(j))) return true;
										if(ft.argTy(j).freeIdentifiers.any!(id=>!id.meaning)&&mentions(tpl.e[j].type)) return true; // (a parameter that the call infers from the type of the argument, e.g., `k` for `foo(vector(n,0),…)` with `foo[k:!ℕ](xs:𝔹^k,t:!ℕ)`)
										if(j<ft.names.length&&ft.cod.hasFreeVar(ft.names[j])&&tpl.e[j].freeVars.any!(id=>id.meaning&&id.meaning.canonicalSource is decl.canonicalSource)) return true; // (the return type depends on the argument, e.g., `m` for `vector(m,…)`, see `checkArg`)
									}
									if(heldArgBlocks.canFind!(d=>d is decl)) return true;
									if(mentions(fun.type)) return true;
									if(mentions(ft.cod)) return true;
									return false;
								});
							}
						}
						static if(isRhs){
							auto isConst=realIsConst;
							auto ncontext=context.nest(isConst?ConstResult.yes:ConstResult.no);
						}else{
							auto isConst=(ft.nargs==tpl.e.length?ft.isConstForReverse[i]:defaultIsConst);
							auto aty=ft.nargs==tpl.e.length?ft.argTy(i):null;
							auto ncontext=context.nest(isConst?ConstResult.yes:ConstResult.no,aty,null);
							if(!realIsConst&&isConst&&movesVariable(exp))
								badReverseImplicitDup(exp);
						}
						static if(isRhs) notLifted=null;
						exp=argSemantic(exp,ncontext);
						static if(isRhs) if(isConst&&ft.nargs==tpl.e.length) explainConstArgument(ce,ft,i,exp,notLifted,sc);
						static if(isRhs) checkArg(i,exp,ncontext);
						static if(isRhs&&language==silq){
							argContexts~=ncontext;
							if(!inType&&i+1<tpl.e.length) heldArgBlocks~=holdValue(exp,sc,(Expression weak)=>acceptsWeakened(i,weak)); // (the blocks of its subexpressions are filtered above)
						}
						propErr(exp,tpl);
					}
					static if(isRhs&&language==silq) if(!inType) foreach(j,ref exp;tpl.e) exp=weakenHeld(exp,argContexts[j],(Expression weak)=>acceptsWeakened(j,weak));
				}
				if(!tpl.isSemError()){
					if(ft.nargs!=tpl.length){
						wrongNumberOfArgs();
					}else{
						static if(!isRhs){
							foreach(i,ref exp;tpl.e){
								if(ft.isConstForReverse[i])
									continue;
								if(auto id=cast(Identifier)exp){
									if(!id.type)
										id.type=ft.argTy(i);
								}
							}
						}
					}
				}
				if(tpl.e.all!(e => !!e.type)) {
					tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
				}
				if(tpl.e.all!(e => e.isSemCompleted())) {
					tpl.setSemCompleted();
				}
				assert(!isRhs || tpl.isSemFinal());
			}else{
				auto realIsConst=(ft.isConst.length?ft.isConst[0]:ft.isSquare);
				static if(isRhs){
					auto isConst=realIsConst;
					auto ncontext=context.nest(isConst?ConstResult.yes:ConstResult.no);
				}else{
					auto isConst=(ft.isConst.length?ft.isConstForReverse[0]:ft.isSquare);
					auto aty=ft.dom;
					auto ncontext=context.nest(isConst?ConstResult.yes:ConstResult.no,aty,null);
					if(!realIsConst&&isConst&&movesVariable(ce.arg))
						badReverseImplicitDup(ce.arg);
				}
				ce.arg=argSemantic(ce.arg,ncontext);
				static if(isRhs) foreach(i;0..ft.names.length) checkArg(i,ce.arg,ncontext);
				if(!ft.isConst.all!(x=>x==ft.isConst[0])){
					auto ttpl=ce.arg.type?ce.arg.type.isTupleTy():null;
					if(ce.arg.type&&(!ttpl||ttpl.length!=ft.nargs)){ // (not a tuple of arguments)
						explainArgumentCount(ce,ft,1,sc,ttpl?ttpl.length:size_t.max);
						explained=true;
					}else sc.error("cannot match single tuple to function with mixed `const` and consumed parameters",ce.loc);
					ce.setSemError();
					error=true;
				}
			}
		}else{
			assert(ft.isConst.length==1);
			auto realIsConst=ft.isConst[0];;
			static if(isRhs){
				auto isConst=realIsConst;
				auto ncontext=context.nest(isConst?ConstResult.yes:ConstResult.no);
			}else{
				auto isConst=ft.isConstForReverse[0];
				auto aty=ft.dom;
				auto ncontext=context.nest(isConst?ConstResult.yes:ConstResult.no,aty,null);
				if(!realIsConst&&isConst&&movesVariable(ce.arg))
					badReverseImplicitDup(ce.arg);
			}
			static if(isRhs) notLifted=null;
			ce.arg=argSemantic(ce.arg,ncontext);
			assert(ft.names.length==1);
			static if(isRhs) if(isConst) explainConstArgument(ce,ft,0,ce.arg,notLifted,sc);
			static if(isRhs) checkArg(0,ce.arg,ncontext);
		}
		propErr(ce.arg,ce);
		if(error&&!explained){
			if(auto fid=cast(Identifier)fun){
				if(auto fd=cast(FunctionDef)fid.meaning){
					sc.note(format("`%s` declared here",fd.name),fd.loc);
				}
			}
		}
		return error;
	}
	Expression checkFunCall(FunTy ft){
		void checkArg(Expression arg,Expression paramTy){
			if(arg.type&&!isSubtype(arg.type,paramTy)){
				sc.error(format("cannot pass argument of type `%s` to parameter of type `%s`",arg.type,paramTy),arg.loc);
				ce.setSemError();
			}
		}
		FunTy inferenceType(){ // (type used to infer omitted square-bracket arguments)
			auto nft=ft;
			if(auto id=cast(Identifier)fun){
				if(auto decl=cast(DatDecl)id.meaning){
					if(auto constructor=decl.constructor){
						if(auto cty=cast(FunTy)typeForDecl(constructor)){
							assert(isTypeTy(ft.cod));
							nft=productTy(ft.isConst,ft.names,ft.dom,cty,ft.isSquare,ft.isTuple,ft.captureAnnotation,ft.annotation,true);
						}
					}
				}
			}
			return nft;
		}
		static if(isRhs)
		bool openArguments(ProductTy pft,scope bool delegate() retry,bool explainOpened=false){ // (where the call does not match otherwise, the arguments of union types are opened, and arrays where the parameter is a vector, e.g., `xs` in `len(xs)` for `len[a:type,n:!ℕ](const xs:a^n)` and `xs:!ℕ[]`; `explainOpened`: a failure is explained with the opened arguments, e.g., where their witnesses differ)
			if(ce.isSquare||!ce.arg.isSemCompleted()) return false;
			if(context.inType&&!(pft.isTuple&&cast(TupleExp)ce.arg?(cast(TupleExp)ce.arg).e:[ce.arg]).any!opensParameter) return false;
			auto arg=ce.arg;
			auto tpl=cast(TupleExp)arg;
			auto separate=pft.isTuple&&tpl&&tpl.length==pft.nargs;
			auto originals=separate?tpl.e.dup:[];
			auto originalType=arg.type;
			bool opened=false;
			auto bs=cast(BlockScope)sc;
			auto facts=bs?bs.facts:null; // (before the openings)
			OpenExp[] variables; // (the arguments that are opened variables)
			Expression open(Expression a,Expression paramTy,bool isConst){
				if(!a.type||cast(UnionTy)paramTy) return a;
				if(auto parts=cast(TupleExp)a){ // (by component, e.g., `x` in `f((x,q))` for `x:𝔹[]` and `f[n:!ℕ](const t:𝔹^n×𝔹)`)
					auto types=paramTy.isTupleTy();
					if(!types||types.length!=parts.length) return a;
					auto components=iota(parts.length).map!(i=>open(parts.e[i],types[i],isConst)).array;
					if(iota(parts.length).all!(i=>components[i] is parts.e[i])) return a;
					auto r=mk!TupleExp(a.loc,components);
					r.constLookup=a.constLookup;
					r.type=tupleTy(components.map!(c=>c.type).array);
					r.setSemCompleted();
					return r;
				}
				auto arrays=!!cast(VectorTy)paramTy;
				if(auto id=cast(Identifier)a) if(id.meaning&&(id.constLookup||id.implicitDup)&&!consumes(arg)) foreach(oe;variables){ // (another use of the same variable has the same witnesses, e.g., `xs` in `add(xs,xs)`)
					auto oid=cast(Identifier)oe.e;
					if(oid.meaning.canonicalSource !is id.meaning.canonicalSource||oe.e.type!=a.type) continue;
					auto r=mk!OpenExp(a.loc,a);
					r.declares=false;
					r.witnesses=oe.witnesses;
					r.opened=oe.opened;
					r.type=oe.type;
					r.constLookup=a.constLookup;
					r.setSemCompleted();
					return r;
				}
				auto r=openOperand(a,context.nest(isConst?ConstResult.yes:ConstResult.no),arrays);
				if(r !is a){
					opened=true;
					if(auto oe=cast(OpenExp)r) if(oe.declares) if(auto id=cast(Identifier)oe.e) if(id.meaning) variables~=oe;
				}
				return r;
			}
			if(separate){
				foreach(i,ref a;tpl.e) a=open(a,pft.argTy(i),pft.isConst[i]);
				if(opened) tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
			}else if(!pft.isTuple) ce.arg=open(arg,pft.dom,pft.isConst.length?pft.isConst[0]:pft.isSquare);
			if(!opened) return false;
			if(retry()||explainOpened) return true;
			if(bs) bs.facts=facts;
			foreach(i,a;separate?tpl.e:[ce.arg]) if(a !is (separate?originals[i]:arg)) withdrawWitnesses(a,sc); // (e.g., where the argument is coerced to the length of the parameter instead, see `coerceArguments`)
			if(separate){
				tpl.e=originals;
				tpl.type=originalType;
			}else ce.arg=arg;
			return false;
		}
		static if(isRhs&&language==silq)
		bool coerceArguments(ProductTy pft,scope bool delegate() retry){ // (where the call does not match otherwise, arrays whose lengths are those of the parameters by the facts visible here, e.g., `xs` in `if xs.length=2 { sum(xs); }` with `def sum(x:!ℕ^2)⇒x[0]+x[1];`: the copies that the lowering of loops makes keep the coercion where they do not have the facts)
			if(context.inType||ce.isSquare||!ce.arg.isSemCompleted()) return false;
			auto arg=ce.arg;
			auto tpl=cast(TupleExp)arg;
			auto separate=pft.isTuple&&tpl&&tpl.length==pft.nargs;
			if(!separate&&pft.isTuple) return false;
			auto originals=separate?tpl.e.dup:[];
			auto originalType=arg.type;
			bool coerced=false;
			Expression coerce(Expression a,Expression paramTy,bool isConst){
				auto id=cast(Identifier)a;
				auto vt=cast(VectorTy)paramTy;
				auto next=vt&&id&&id.meaning&&a.type?itemsOfUnknownNumber(a.type):null;
				if(!next&&!paramTy.hasAnyFreeVar(pft.names)&&!(ft.isSquare&&paramTy.hasAnyFreeVar(ft.names))&&a.type&&!isSubtype(a.type,paramTy))
					if(auto r=orderedAs(a,context.nest(isConst?ConstResult.yes:ConstResult.no),(Expression type)=>isSubtype(type,paramTy))){
						coerced=true;
						return r;
					}
				if(!next||vt.num.hasAnyFreeVar(pft.names)||ft.isSquare&&vt.num.hasAnyFreeVar(ft.names)||!(ft.isSquare&&vt.next.hasAnyFreeVar(ft.names))&&!isSubtype(next,vt.next)) return a;
				auto r=coercedToLength(a,vt.num,context.nest(isConst?ConstResult.yes:ConstResult.no));
				if(!r) return a;
				coerced=true;
				return r;
			}
			if(separate){
				foreach(i,ref a;tpl.e) a=coerce(a,pft.argTy(i),pft.isConst[i]);
				if(coerced) tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
			}else ce.arg=coerce(arg,pft.dom,pft.isConst.length?pft.isConst[0]:pft.isSquare);
			if(!coerced) return false;
			if(retry()) return true;
			if(separate){
				tpl.e=originals;
				tpl.type=originalType;
			}else ce.arg=arg;
			return false;
		}
		static if(!isRhs&&language==silq)
		bool openRead(ProductTy pft,scope bool delegate() retry){ // (as `openArguments`, for the arguments that the reversed call reads, e.g., `z` in `f(z):=y;` for `z:𝔹[]` and `f[n:!ℕ](const x:𝔹^n)qfree:𝔹^n`)
			auto tpl=pft.isTuple?cast(TupleExp)ce.arg:null;
			if(pft.isTuple&&!(tpl&&tpl.length==pft.nargs)) return false;
			auto originals=tpl?tpl.e.dup:[ce.arg];
			auto originalType=ce.arg.type;
			bool opened=false;
			foreach(i,a;originals){
				auto paramTy=tpl?pft.argTy(i):pft.dom;
				if(!pft.isConstForReverse[i]||cast(UnionTy)paramTy) continue;
				auto o=openOperand(a,expSemContext(sc,ConstResult.yes,InType.no),!!cast(VectorTy)paramTy);
				if(o is a) continue;
				if(tpl) tpl.e[i]=o;
				else ce.arg=o;
				opened=true;
			}
			if(!opened) return false;
			if(tpl&&originalType) tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
			if(retry()) return true;
			withdrawWitnesses(ce.arg,sc);
			if(tpl){
				tpl.e=originals;
				tpl.type=originalType;
			}else ce.arg=originals[0];
			return false;
		}
		bool tryCall(){
			if(!ce.isSquare && ft.isSquare){
				auto nft=inferenceType();
				if(auto codft=nft.calledType()){
					auto several=codft !is nft.cod; // (pairs of square brackets)
					if(several&&!isRhs) return false;
					bool canMatch=isRhs||!isPresemantic&&codft.isConstForReverse.all;
					static if(!isRhs) if(!canMatch&&!isPresemantic&&context.type){
						auto cargsExp=ce.arg;
						if(auto tpl=cast(TupleExp)cargsExp){
							if(codft.isTuple&&tpl.length==codft.nargs){
								foreach(i,ref a;tpl.e)
									if(codft.isConstForReverse[i]&&!a.isSemCompleted()&&!a.isSemError())
										a=expressionSemantic(a,expSemContext(sc,ConstResult.yes,InType.no));
							}
						}else if(codft.nargs==1&&codft.isConstForReverse[0]&&!ce.arg.isSemCompleted()&&!ce.arg.isSemError())
							ce.arg=expressionSemantic(ce.arg,expSemContext(sc,ConstResult.yes,InType.no));
						Expression garg;
						bool matched=!!nft.tryMatchReverse(ce.arg,context.type,garg);
						static if(language==silq) if(!matched) matched=openRead(codft,()=>!!nft.tryMatchReverse(ce.arg,context.type,garg));
						if(matched){
							Expression.CopyArgs cargs={ preserveMeanings: true };
							auto targ=garg.copy(cargs);
							static if(language==silq) markTypeCopy(targ); // (as below)
							auto nce=mk!CallExp(ce.e.loc,ce.e,targ,true,false);
							auto nnce=mk!CallExp(ce.loc,nce,ce.arg,false,false);
							nnce=cast(CallExp)callSemantic(nnce,context);
							assert(!!nnce);
							static if(language==silq) nnce.mergeWitnessArguments=mentionsMergeWitnesses(garg);
							static if(language==silq) nnce.argumentsFirst=readsOpenedWitnesses(garg,ce.arg); // (for the lowering, see `ast.reverse.opensArguments`)
							ce=nnce;
							return true;
						}
					}
					if(!canMatch){
						static if(isPresemantic){ // (the components that the arguments replace, which the right-hand side may read, e.g., `a[0]` for `f(a[0]):=a[0]` with `f[n:!ℕ](x:𝔹^n):𝔹^n`, whose generic arguments the analysis infers from the type of the right-hand side, see `prepareIndexReplacements`)
							auto tpl=cast(TupleExp)ce.arg;
							if(codft.isTuple?tpl&&tpl.length==codft.nargs:codft.nargs==1)
								if(ce.arg.subexpressions.any!(e=>cast(IndexExp)e||cast(SliceExp)e))
									matchArg(codft);
						}
						return true;
					}
					if(matchArg(codft)) return true;
					propErr(ce.arg,ce);
					if(ce.arg.isSemError()) return true;
					static if(isRhs&&language==silq) ce.arg=openCopied(ce.e,ce.arg,context);
					Expression garg;
					auto tt=nft.tryMatch(ce.arg,garg,context.sc,ce.reversed);
					static if(!isRhs&&language==silq) if(!tt) openRead(codft,(){ tt=nft.tryMatch(ce.arg,garg,context.sc,ce.reversed); return !!tt; });
					static if(isRhs){
						bool argumentsFirst=false;
						bool evaluationOrder(){ // (the arguments are evaluated first if the inferred arguments read the witnesses of opened arguments)
							argumentsFirst=readsOpenedWitnesses(garg,ce.arg);
							if(!argumentsFirst||evaluatedAfterArguments(ce.e,ce.arg)&&!consumesRead(ce.arg,garg)) return true;
							tt=null;
							return false;
						}
						if(tt) evaluationOrder();
						else{
							static if(language==silq) auto matched=coerceArguments(codft,(){ tt=nft.tryMatch(ce.arg,garg,context.sc,ce.reversed); return tt&&evaluationOrder(); });
							else enum matched=false;
							if(!matched) openArguments(codft,(){ tt=nft.tryMatch(ce.arg,garg,context.sc,ce.reversed); return tt&&evaluationOrder(); },true);
						}
					}
					if(!tt) return false;
					Expression.CopyArgs cargs={ preserveMeanings: true };
					auto instance=ce.e;
					if(several) foreach(g;(cast(TupleExp)garg).e[0..$-1]){
						auto targ=g.copy(cargs);
						static if(language==silq) markTypeCopy(targ);
						instance=mk!CallExp(ce.e.loc,instance,targ,true,false);
					}
					auto targ=(several?(cast(TupleExp)garg).e[$-1]:garg).copy(cargs);
					static if(language==silq) markTypeCopy(targ); // (the inferred arguments are not mentions of the variables that they mention by the code, e.g., of the generic parameter `n` in the argument `𝔹^n × 𝔹^m` that `dup(y)` infers for `y:=(dup(x),vector(m,0:𝔹))`, which the function can define again afterwards, see `Scope.checkCaptureRedefinition`)
					auto nce=mk!CallExp(ce.e.loc,instance,targ,true,false);
					auto nnce=mk!CallExp(ce.loc,nce,ce.arg,false,false);
					static if(isRhs) nnce.argumentsFirst=argumentsFirst;
					// TODO: this semantic analysis is out-of-order with the one for the arguments
					static if(isRhs) nnce=cast(CallExp)callSemantic(nnce,context);
					else{
						nnce=cast(CallExp)callSemantic(nnce,context.expSem);
						static if(language==silq) if(nnce&&!nnce.isSemError()&&nnce.arg.isSemCompleted()) if(auto called=cast(ProductTy)nnce.e.type) if(auto type=called.tryApply(nnce.arg,false,sc)) nnce.type=type; // (of the value that the reversed call takes, as with explicit arguments: not classical because of classical arguments, unlike the result of a call)
					}
					assert(!!nnce);
					static if(isRhs) nnce.argumentsFirst=argumentsFirst;
					else static if(language==silq) nnce.argumentsFirst=readsOpenedWitnesses(garg,ce.arg);
					static if(language==silq) nnce.mergeWitnessArguments=mentionsMergeWitnesses(garg);
					static if(language==silq) nnce.inferredArguments=true;
					nnce.reversed=ce.reversed;
					ce=nnce;
					return true;
				}
			}
			if(ft.isSquare!=ce.isSquare) return false;
			if(matchArg(ft)) return true;
			propErr(ce.arg,ce);
			if(!ce.arg.isSemCompleted()) return true;
			static if(isRhs){
				ce.type=ft.tryApply(ce.arg,ce.isSquare,context.sc);
				if(!ce.type) openArguments(ft,(){ ce.type=ft.tryApply(ce.arg,ce.isSquare,context.sc); return !!ce.type; });
				static if(language==silq) if(!ce.type) coerceArguments(ft,(){ ce.type=ft.tryApply(ce.arg,ce.isSquare,context.sc); return !!ce.type; });
				return !!ce.type;
			}else{
				auto targs=cast(TupleExp)ce.arg;
				bool separate=ft.isTuple&&targs&&targs.length==ft.nargs;
				foreach(i;0..separate?ft.nargs:1){
					auto arg=separate?targs.e[i]:ce.arg,paramTy=separate?ft.argTy(i):ft.dom;
					if(!arg.type||isSubtype(arg.type,paramTy)) continue;
					auto isConst=separate?ft.isConstForReverse[i]:ft.isConstForReverse.all;
					static if(language==silq) if(isConst){ // (as for a call in a right-hand side, see `openArguments`, e.g., `z` in `f[n](z,y):=y;` for `z:𝔹[]` with the witness `n` and `f[n:!ℕ](const x:𝔹^n,y:𝔹)`)
						auto opened=openOperand(arg,expSemContext(sc,ConstResult.yes,InType.no),!!cast(VectorTy)paramTy);
						if(opened !is arg&&opened.isSemCompleted()&&isSubtype(opened.type,paramTy)){
							if(separate) targs.e[i]=opened;
							else ce.arg=opened;
							continue;
						}
						if(opened !is arg) withdrawWitnesses(opened,sc);
					}
					if(!sc.inferenceMode||isConst) return false;
					markDeferredSpecificityCheck(sc); // (the type of a `moved` argument can be speculative)
				}
				if(!ce.type&&fullyAnalyzed(ce.arg)&&ft.isConstForReverse.all)
					ce.type=ft.tryApply(ce.arg,ce.isSquare,context.sc);
				if(!ce.type){
					if(ft.cod.hasAnyFreeVar(ft.names)){
						Expression ncod=null;
						MapSX!(Id,Expression) subst;
						bool ok=true;
						auto tpl=cast(TupleExp)ce.arg;
						foreach(i,n;ft.names){
							if(!ft.cod.hasFreeVar(n)) continue;
							auto a=ft.isTuple&&tpl&&tpl.length==ft.nargs?tpl.e[i]:!ft.isTuple?ce.arg:null;
							if(!ft.isConstForReverse[i]||!a||!a.isSemCompleted()){ ok=false; break; }
							subst[n]=a;
						}
						if(ok) ncod=ft.cod.substitute(subst);
						if(ncod) ce.type=ncod;
						else{
							sc.error("arguments of reversed function call cannot appear in result type",ce.loc);
							ce.setSemError();
						}
					}else ce.type=ft.cod;
				}
				return true;
			}
		}
		static if(language==silq && isRhs){ // TODO: probably this can work on lhs
			auto calledId=cast(Identifier)ce.e;
			switch(isPreludeSymbol(calledId)){
				default: break;
				case "reverse":
					if(auto r=tryReverseSemantic(ce,context))
						return r;
					break;
			}
		}
		if(!tryCall()){
			auto aty=ce.arg.type;
			static if(isRhs) if(isEmpty(aty)) return ce.arg;
			if(ft.isSquare&&!ce.isSquare&&isEmpty(ft.cod)){
				if(ce.e.isSemError()&&returnTypeUnknown(calleeFunctionDef(ce.e))){ // (error recovery: the type of the function that it returns is not known, e.g., with an erroneous parameter type, as for a callee without a type)
					ce.setSemError();
					argSemanticWithoutFunction();
					return ce;
				}
				auto lit=LiteralExp.makeBoolean(false);
				lit.loc=ce.e.loc;
				auto garg=mk!AssertExp(ce.e.loc,lit); // TODO: detect and error out if this makes it past type checking?
				auto ne=mk!CallExp(ce.e.loc,ce.e,garg,true,false);
				ce.e=ne;
				return callSemantic(ce,context);
			}
			explainCallFailure(ce,ft,ft.isSquare&&!ce.isSquare?inferenceType():null,sc);
			ce.setSemError();
		}
		return ce;
	}
	Expression r=ce;
	if(auto ft=cast(FunTy)fun.type){
		r=checkFunCall(ft);
		static if(!isPresemantic){
			if(r&&r.type&&isTypeTy(r.type)){
				if(auto id=cast(Identifier)ce.e){
					if(id.meaning&&isInPrelude(id.meaning)){
						if(id.name=="ℤstar"&&isZero(ce.arg.eval())){
							specificityErrorOrDefer(sc,"argument of `ℤstar` cannot be `0`",ce.arg.loc,ce);
						}
					}
				}
			}
		}
		if(r !is ce) ce=null;
	}else if(auto at=isRhs?isDataTyId(fun):null){
		auto decl=at.decl;
		assert(isType(fun));
		auto constructor=decl.constructor;
		auto ty=cast(FunTy)typeForDecl(constructor);
		if(ty&&decl.hasParams){
			auto nce=cast(CallExp)fun;
			assert(!!nce);
			auto subst=decl.getSubst(nce.arg);
			ty=cast(ProductTy)ty.substitute(subst);
			assert(!!ty);
		}
		if(!constructor||!ty){
			sc.error(format("no constructor for type `%s`",at),ce.loc);
			explainTypeCall(ce,sc);
			ce.setSemError();
		}else{
			ce=cast(CallExp)checkFunCall(ty);
			assert(!!ce);
			if(ce&&!ce.isSemError()){
				auto id=mk!Identifier(fun.loc,constructor.getId);
				id.scope_=sc;
				id.meaning=constructor;
				id.scope_=sc;
				id.type=ty;
				id.setSemCompleted();
				if(auto fe=cast(FieldExp)fun){
					assert(fe.e.isSemCompleted());
					ce.e=new FieldExp(fe.e,id);
					ce.e.type=id.type;
					ce.e.loc=fun.loc;
					ce.e.setSemCompleted();
				}else ce.e=id;
			}
		}
	}else if(isRhs&&isBuiltIn(cast(Identifier)ce.e)){
		static if(isRhs){
			auto id=cast(Identifier)ce.e;
			switch(id.name){
				static if(language==silq){
					case "__show":
						auto dcontext=context.nestConst;
						dcontext.diagnostic=true;
						ce.arg=expressionSemantic(ce.arg,dcontext);
						if(auto s=ce.arg.asStringConstant()) sc.message(s.get(),ce.loc);
						else sc.message(text(ce.arg),ce.loc);
						ce.type=unit;
						break;
					case "__query":
						return handleQuery(ce,context);
					case "__qabort":
						return qabortSemantic!isPresemantic(ce,context);
					case "__dummy":
						return qabortSemantic!(isPresemantic,T,"__dummy")(ce,context);
				}else static if(language==psi){
					case "Marginal":
						ce.arg=expressionSemantic(ce.arg,context.nestConst);
						propErr(ce.arg,ce);
						if(ce.arg.type) ce.type=distributionTy(ce.arg.type,sc);
						break;
					case "sampleFrom":
						return handleSampleFrom(ce,sc,inType);
				}
				default:
					sc.error(format("cannot call expression of type %s",fun.type),ce.loc);
					ce.setSemError();
					return ce;
			}
		}else assert(0);
	}else if(isType(fun.type)&&isEmpty(fun.type)){
		// TODO: treat as const those arguments that are used again
		if(!isPresemantic){
			static if(isRhs){
				ce.arg=expressionSemantic(ce.arg,context.nestConsumed);
			}else{
				auto ncontext=context.nest(ConstResult.no,bottom,null);
				ce.arg=defineLhsSemantic!isPresemantic(ce.arg,ncontext);
			}
			propErr(ce.arg,ce);
			//imported!"util.io".writeln(ce.arg," ",ce.arg.type);
			auto argTy=ce.arg.type;
			if(!argTy) argTy=bottom;
			auto nfunTy=mk!(BinaryExp!(Tok!"→"))(ce.e.loc,argTy,bottom,CaptureAnnotation.none,Annotation.qfree,false);
			auto cnfunTy=mk!(UnaryExp!(Tok!"¬"))(nfunTy.loc,nfunTy);
			auto nfun=mk!TypeAnnotationExp(ce.e.loc,ce.e,cnfunTy,TypeAnnotationType.annotation);
			ce.e=nfun;
			return callSemantic(ce,context);
		}
	}else if(isLhsBuiltInCall(ce)){
		static if(!isRhs&&language==silq){
			if(isBuiltInCall(ce)==BuiltIn.dummy)
				return qabortSemantic!(isPresemantic,T,"__dummy")(ce,context);
			return qabortSemantic!isPresemantic(ce,context);
		}else assert(0);
	}else{
		explainNotCallable(ce,sc);
		ce.setSemError();
		argSemanticWithoutFunction();
	}
	return r;
}

enum ConstResult:ubyte{
	no,
	yes,
	indexed,
	called,
}
enum InType:bool{
	no,
	yes,
}
enum InConst:bool{
	no,
	yes,
}

Expression unwrap(Expression e){
	if(auto tae=cast(TypeAnnotationExp)e)
		return unwrap(tae.e);
	if(auto let=cast(LetExp)e)
		if(auto fwd=let.isForward(false))
			return unwrap(fwd); // (e.g., nested by a substitution)
	return e;
}

bool unrealizable(Expression e){
	return !isType(e);
}
bool sharedUnrealizable(Expression t){ // (error recovery: an evaluated type that is not realizable, which an annotation takes from the type of an expression whose instances the analysis reports as not realizable, e.g., quantum `ℕ` for the value in `forget(o=x0)` after `o:=x0+x0;` with `x0:𝔹`, or for `_` in `(x0+x0):_`; evaluated types can be shared, e.g., `ℕt(false)`, so `typeSemantic` must not mark it as erroneous)
	return t.isSemEvaluated()&&unrealizable(t);
}

struct ExpSemContext{
	Scope sc;
	ConstResult constResult;
	InType inType;
	InConst inConst;
	Scope typeRoot=null; // (the scope in which the analysis of the enclosing type started)
	bool condition=false; // (the expression is a condition, see `conditionSemantic`)
	bool unliftedIndex=false; // (in the index of an erroneous expression without a type, see `expressionSemanticImpl(IndexExp)`)
	static if(language==silq) bool projected=false; // (only a component of the value of the lookup under analysis is used, e.g., `x[i]` in `x[i][1]`, see `componentOfLookup`)
	static if(language==silq) bool diagnostic=false; // (in the argument of `__show`, which the analysis prints: string literals are supported there, see `expressionSemanticImpl(LiteralExp)`)
	bool loweringOfAnalyzed=false; // (the lowering of an analyzed expression, see `ast.lowerings.makeFunctionCall`: the analysis of that expression checked whether it is lifted or tracked it as a temporary, with the dependencies of its scope, which the scope of the lowering may not have, e.g., in the checker or the code generator)
	static ExpSemContext forType(Scope sc) {
		return ExpSemContext(sc, ConstResult.yes, InType.yes, InConst.yes, sc);
	}
}
auto expSemContext(Scope sc,ConstResult constResult,InType inType,InConst inConst=InConst.no){
	if(constResult&&!inConst) inConst=InConst.yes;
	return ExpSemContext(sc,constResult,inType,inConst);
}
auto nest(ref ExpSemContext context,ConstResult newConstResult){
	auto r=expSemContext(context.sc,newConstResult,context.inType,context.inConst);
	r.typeRoot=context.typeRoot;
	r.unliftedIndex=context.unliftedIndex;
	static if(language==silq) r.diagnostic=context.diagnostic;
	return r;
}
auto nestScope(ref ExpSemContext context,Scope sc,ConstResult constResult,InConst inConst=InConst.no){ // (e.g., for a branch of an `if` expression within a type)
	auto r=expSemContext(sc,constResult,context.inType,inConst);
	r.typeRoot=context.typeRoot;
	return r;
}
auto nestConst(ref ExpSemContext context){
	return context.nest(ConstResult.yes);
}
auto nestConsumed(ref ExpSemContext context){
	return context.nest(ConstResult.no);
}
auto nestLhs(ref ExpSemContext context){ // (for the left-hand sides of assignments)
	auto r=context.nestConsumed;
	static if(language==psi) r.inConst=InConst.yes; // (last uses are recorded with the assignment)
	return r;
}
auto nestIndexed(ref ExpSemContext context){
	return context.nest(ConstResult.indexed);
}
auto nestAggregate(ref ExpSemContext context,Expression agg){ // (of an indexed expression, also of the element type of an array type, see `ArrayTy`)
	agg=unwrap(agg);
	auto composite=cast(CatExp)agg||cast(TupleExp)agg||cast(VectorExp)agg||cast(IteExp)agg||cast(LetExp)agg; // (e.g., an element of a concatenation is not indexed in its operands, while the result of a call is indexed as the result of any other call)
	return composite?context.nestConst:context.nestIndexed;
}
auto nestCalled(ref ExpSemContext context){
	return context.nest(ConstResult.called);
}
auto nestType(ref ExpSemContext context){
	return ExpSemContext.forType(context.sc);
}

Expression conditionSemantic(bool allowQuantum=false)(Expression parent, Expression e,Scope sc,InType inType,Scope typeRoot=null){
	auto context=expSemContext(sc,ConstResult.yes,inType);
	context.typeRoot=typeRoot;
	context.condition=true;
	e=expressionSemantic(e,context);
	static if(language==silq) sc.clearConsumed();
	if(e.isSemCompleted() && !isSubtype(e.type,Bool(!allowQuantum))){
		static if(language==silq){
			static if(allowQuantum) sc.error(format("type of condition should be `!𝔹` or `𝔹`, not `%s`",e.type),e.loc);
			else sc.error(format("type of condition should be `!𝔹`, not `%s`",e.type),e.loc);
		}else sc.error(format("type of condition should be `𝔹`, not `%s`",e.type),e.loc);
		parent.setSemError();
	}
	return e;
}

CompoundExp branchBlockSemantic(CompoundExp branch, ExpSemContext context, bool quantumControl){

	assert(branch.s.length == 1);
	branch.s[0] = branchSemantic(branch.s[0], context.nestScope(branch.blscope_, context.constResult), quantumControl);
	static if(language==silq) branch.blscope_.clearConsumed();

	branch.type=branch.s[0].type;
	propErr(branch.s[0], branch);
	branch.setSemCompleted();
	return branch;
}

Expression branchSemantic(Expression branch,ExpSemContext context,bool quantumControl){ // TODO: actually introduce a bottom type?
	branch=expressionSemantic(branch,context);
	if(quantumControl){
		if(branch.type&&branch.type.hasClassicalComponent()){
			if(auto qtype=branch.type.getQuantum()){
				if(isType(qtype)){
					auto nbranch=mk!TypeAnnotationExp(branch.loc,branch,qtype,TypeAnnotationType.annotation);
					branch=nbranch;
					branch=expressionSemantic(branch,context);
				}
			}
		}
	}
	return branch;
}

Expression expressionSemanticImpl(IteExp ite,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	if(inType) conditionalTypes=true;
	ite.cond=conditionSemantic!true(ite, ite.cond, sc, inType, context.typeRoot);
	if(ite.then.s.length!=1||ite.othw&&ite.othw.s.length!=1){
		sc.error("branch of if expression must be single expression",ite.then.s.length!=1?ite.then.loc:ite.othw.loc);
		ite.setSemError();
		return ite;
	}
	if(!ite.othw){ // (before the scope of the branch, which would stay nested: for the error recovery, its expression is analyzed in this scope, e.g., for what it consumes)
		sc.error("missing else for if expression",ite.loc);
		ite.then.s[0]=expressionSemantic(ite.then.s[0],context);
		ite.setSemError();
		return ite;
	}
	static if(language==silq){
		auto quantumControl=ite.cond.type&&!ite.cond.type.isClassical();
		auto restriction_=quantumControl?Annotation.mfree:Annotation.none;
	}else{
		enum quantumControl=false;
		enum restriction_=Annotation.none;
	}
	// initialize both scopes first, to allow captures to be inserted
	if(!ite.then.blscope_) ite.then.blscope_ = new BlockScope(sc, restriction_, RestrictionCause(quantumControl?ite:null));
	if(ite.othw && !ite.othw.blscope_) ite.othw.blscope_ = new BlockScope(sc, restriction_, RestrictionCause(quantumControl?ite:null));
	ite.then.blscope_.isBranch=true;
	ite.then.blscope_.conditional=ite;
	ite.then.blscope_.facts=quantumControl?null:branchFacts(ite,true,sc); // (see `BlockScope.facts`)
	if(ite.othw){
		ite.othw.blscope_.isBranch=true;
		ite.othw.blscope_.conditional=ite;
		ite.othw.blscope_.facts=quantumControl?null:branchFacts(ite,false,sc);
	}
	static if(language==silq){
		auto crepls=sc.allComponentReplacements(); // (each branch may consume a replaced component)
		auto entryReads=crepls.map!(crepl=>q(crepl.read,crepl.constRead)).array;
	}
	ite.then=branchBlockSemantic(ite.then, context, quantumControl);
	static if(language==silq){
		auto thenReads=crepls.map!(crepl=>q(crepl.read,crepl.constRead)).array;
		foreach(i,crepl;crepls) crepl.read=entryReads[i][0], crepl.constRead=entryReads[i][1];
	}
	ite.othw=branchBlockSemantic(ite.othw, context, quantumControl);
	static if(language==silq) foreach(i,crepl;crepls) if(!crepl.read) crepl.read=thenReads[i][0], crepl.constRead=thenReads[i][1];
	propErr(ite.cond,ite);
	propErr(ite.then,ite);
	propErr(ite.othw,ite);
	if(!ite.isSemError()){
		auto t1=ite.then.type;
		auto t2=ite.othw.type;
		if(t1&&t2&&t1!=t2){
			Scope[] branches=[ite.then.blscope_,ite.othw.blscope_];
			if(conditionalTypes&&!quantumControl) if(auto c=conditionalBranchType([t1,t2],ite,sc)) t1=t2=c;
			if(t1 is t2){}
			else if(auto c=commonBranchType([t1,t2],branches,sc)) t1=t2=c; // (see `BlockScope.facts`)
			else if(auto k=knownBranchType([t1,t2],branches,sc)) t1=t2=k;
		}
		ite.type=joinMembers(t1,t2);
		if(ite.type) ite.type=sanitize(ite.type,sc);
		if(ite.type&&isTypeTy(ite.type)&&!isEmpty(ite.type)) conditionalTypes=true;
		static if(language==silq) if(ite.type){ // (e.g., with the witness of a union that a branch opens, if the other one has type `⊥`)
			bool isLocal(Declaration d){ return !cast(DatDecl)d&&d.scope_&&only(ite.then.blscope_,ite.othw.blscope_).any!(b=>b&&d.scope_.isNestedIn(b)&&d.canonicalSource.scope_&&d.canonicalSource.scope_.isNestedIn(b)); }
			if(auto visible=eliminateVariables(ite.type,&isLocal,&isLocal,(Declaration d)=>!unavailableAt(d,sc))){
				foreach(b;only(ite.then.blscope_,ite.othw.blscope_)) if(b) pinMentioned(visible,ite.type,b);
				pinMentioned(visible,ite.type,sc);
				ite.type=visible;
			}
		}
		if(t1 && t2 && !ite.type){
			sc.error(format("incompatible types `%s` and `%s` for branches of `if` expression",t1,t2),ite.loc);
			ite.setSemError();
		}
		if(quantumControl&&ite.type&&ite.type.hasClassicalComponent()){
			if(isTypeTy(ite.type)&&!isEmpty(ite.type)) sc.error(format("a type cannot depend on the quantum value `%s`",ite.cond),ite.cond.loc);
			else sc.error(format("type `%s` of `if` expression with quantum control has classical components",ite.type),ite.loc);
			ite.setSemError();
		}
		if(ite.type&&ite.cond.type&&isEmpty(ite.cond.type)) ite.type=bottom;
	}
	if(mergeBranches(ite,sc,quantumControl)){
		sc.note("consumed in one branch of if expression", ite.loc);
		ite.setSemError();
	}
	static if(language==silq) imported!"ast.lastuse".queueBranchOrder(sc,[ite.then.blscope_,ite.othw.blscope_]);
	ite.setSemCompleted();
	return ite;
}

Expression expressionSemanticImpl(AssertExp ae,ExpSemContext context){
	auto sc=context.sc,inType=context.inType;
	ae.e=conditionSemantic(ae,ae.e,sc,inType);
	propErr(ae.e,ae);
	ae.type=isFalse(ae.e)?bottom:unit;
	return ae;
}

Expression expressionSemanticImpl(LiteralExp le,ExpSemContext context){
	if(auto v = le.asIntegerConstant()) {
		if(!le.type) {
			if(v.get() < 0) {
				le.type = ℤt(true);
			} else if(v.get() > 1) {
				le.type = ℕt(true);
			} else {
				le.type = Bool(true);
			}
		}
		return le;
	}
	if(auto v = le.asRationalConstant()) {
		if(!le.type){
			auto natural=le.asNaturalScientificValue();
			if(natural<0) le.type = ℚt(true);
			else if(natural<2) le.type = Bool(true);
			else le.type = ℕt(true);
		}
		return le;
	}
	if(auto v = le.asImaginaryRationalConstant()) {
		if(!le.type)
			le.type = ℂ(true); // TODO: more precise type?
		return le;
	}
	if(auto v = le.asStringConstant()) {
		static if(language==silq) if(!context.diagnostic){ // (neither the run nor the code generator has values of type `string`)
			context.sc.error("string literals not supported yet",le.loc);
			le.setSemError();
			return le;
		}
		if(!le.type)
			le.type = stringTy(true);
		return le;
	}
	return expressionSemanticImplDefault(le,context);
}

void walkIdentifiers(Expression x,scope void delegate(Identifier) dg,bool renaming=false,Expression skip=null){ // (unanalyzed code, also within lambdas and local functions)
	if(!x||x is skip) return;
	if(auto id=cast(Identifier)x) return dg(id);
	if(auto lam=cast(LambdaExp)x){
		if(renaming){ // (later copies are made from the renamed definition)
			lam.orig=lam.orig.copy();
			walkIdentifiers(lam.orig,dg,renaming,skip);
		}
		return walkIdentifiers(lam.fd,dg,renaming,skip);
	}
	if(auto fd=cast(FunctionDef)x){
		if(fd.name) dg(fd.name);
		foreach(p;fd.params){ if(p.name) dg(p.name); walkIdentifiers(p.dtype,dg,renaming,skip); }
		walkIdentifiers(fd.rret,dg,renaming,skip);
		return walkIdentifiers(fd.body_,dg,renaming,skip);
	}
	if(auto vfe=cast(VectorForExp)x) return walkIdentifiers(vfe.fe,dg,renaming,skip); // (also its variables)
	if(auto fe=cast(ForExp)x){ walkIdentifiers(fe.var,dg,renaming,skip); walkIdentifiers(fe.pattern,dg,renaming,skip); }
	if(auto we=cast(WithExp)x) walkIdentifiers(we.itrans,dg,renaming,skip);
	if(auto le=cast(LetExp)x){ // (also the definition and the result of a `let` expression that forwards a value, which are not its components, e.g., `j` in `let { j:=e; } in j`)
		walkIdentifiers(le.s,dg,renaming,skip);
		return walkIdentifiers(le.e,dg,renaming,skip);
	}
	foreach(c;x.components) walkIdentifiers(c,dg,renaming,skip);
}

void renameBinders(ForExp loop,int clauses,Scope sc){ // (the variables of the vector comprehension `loop` with `clauses` further clauses shadow others, as the parameters of functions, although variables of loops cannot, e.g., `n` in `[n for n in 0..n if n%2=0]`, or the second `i` in `[i for i in 0..3 for i in 0..i]`; the messages use the names of the source, see `Scope.copyNames`)
	SetX!Id mentioned;
	walkIdentifiers(loop,(Identifier id){ mentioned.insert(id.id); });
	ForExp[] loops;
	SetX!Id[] bound; // (the variables of each)
	SetX!Id outer; // (the names that the clauses mention before they are bound, e.g., `m` in `[m for m in 0..m if m%2=0]`)
	foreach(x;VectorForExp.clauseStatements(loop,clauses)){
		void mention(Expression e){ if(e) walkIdentifiers(e,(Identifier id){ if(!bound.any!(o=>!!(id.id in o))) outer.insert(id.id); }); }
		auto fe=cast(ForExp)x;
		if(!fe){
			mention((cast(IteExp)x).cond);
			continue;
		}
		fe.aggr.componentsImpl((e){ mention(e); return 0; });
		import ast.substitute: defineLhsBoundVarsImpl;
		SetX!Id names;
		if(fe.var) names.insert(fe.var.id);
		if(fe.pattern) defineLhsBoundVarsImpl(fe.pattern,(id){ names.insert(id.id); return 0; });
		loops~=fe;
		bound~=names;
	}
	foreach_reverse(k,fe;loops){
		MapSX!(Id,Id) renames;
		foreach(b;bound[k]){
			if(b.str=="_"||!bound[0..k].any!(o=>!!(b in o))&&b !in outer&&sc.canInsert(b)) continue;
			auto n=b;
			do n=n.apos; while(n in mentioned||!sc.canInsert(n));
			mentioned.insert(n);
			renames[b]=n;
			static if(language==silq) if(!sc.copyNames.canFind(q(n.str,b.str))) sc.copyNames~=q(n.str,b.str);
		}
		if(!renames.length) continue;
		void rename(Expression e){ walkIdentifiers(e,(Identifier id){ if(auto p=renames.getPtr(id.id)) id.id=*p; },true); }
		rename(fe.var);
		rename(fe.pattern);
		rename(fe.bdy);
	}
}

void renameTakenLocals(LetExp le,Scope sc){ // (e.g., of a copy of the length of a vector type, as variables of the same names can be declared after the `let` expression)
	import ast.substitute: collectBoundNamesImpl;
	SetX!Id bound,used;
	foreach(stmt;le.s.s) collectBoundNamesImpl(stmt,bound);
	alias walk=walkIdentifiers;
	walk(le,(Identifier id){ used.insert(id.id); });
	bool taken(Id name){ return !sc.canInsert(name); }
	SetX!Id free; // (a variable that the `let` expression redefines keeps its name, e.g., `q:=let { q:=X(q); } in q`)
	le.freeVarsImpl((Identifier id){ free.insert(id.id); return 0; });
	MapSX!(Id,Id) renames;
	foreach(b;bound){
		if(b in free||!taken(b)) continue;
		auto nb=b;
		do nb=nb.apos; while(taken(nb)||nb in used);
		used.insert(nb);
		renames[b]=nb;
	}
	if(!renames.length) return;
	walk(le,(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; },true);
}

Expression expressionSemanticImpl(LetExp le,ExpSemContext context){
	if(le.analyzed) renameTakenLocals(le,context.sc);
	le.analyzed=true;
	if(!le.isForward(true)||context.constResult||context.inType)
		return generalLetExpSemantic(le,context);
	auto de=cast(DefineExp)le.s.s[0];
	assert(!!de);
	auto ncontext=context;
	ncontext.inConst=InConst.yes; // (const uses end at `le`, which can forget variables after their last uses)
	de.e2=expressionSemantic(de.e2,ncontext);
	auto dId=cast(Identifier)de.e1;
	assert(!!dId);
	dId.scope_=context.sc;
	auto var=addVar(dId.id,de.e2.type,de.e1.loc,context.sc);
	if(var.isSemError()&&!var.scope_&&context.sc.canInsert(dId.id)) context.sc.insert(var); // (error recovery: its use is not reported, e.g., `s` in `let{ s:=tqx(1); } in s`, as for a definition)
	dId.meaning=var;
	dId.id=var.getId; // (renamed, as for other definitions)
	dId.type=dId.typeFromMeaning;
	dId.constLookup=false;
	dId.byRef=true;
	propErr(var,dId);
	if(!var.isSemError()) dId.setSemCompleted();
	if(var.scope_) context.sc.lastUses.definition(var,de);
	propErr(de.e1,de);
	propErr(de.e2,de);
	de.type=unit;
	if(!de.isSemError()) de.setSemCompleted();
	propErr(de,le);
	foreach(ref s;le.s.s[1..$]){
		assert(!!cast(ForgetExp)s);
		s=expressionSemantic(s,context.nestConst);
		propErr(s,le.s);
	}
	le.s.type=unit;
	if(!le.s.isSemError()) le.s.setSemCompleted();
	propErr(le.s,le);
	le.e.byRef=true;
	le.e=expressionSemantic(le.e,context);
	propErr(le.e,le);
	le.type=le.e.type;
	if(!le.isSemError()) le.setSemCompleted();
	return le;
}

private void pinMentioned(Expression type,Expression before,Scope sc){ // (the variables that `type` mentions instead of locals in `before`, see `withKnownSizes`: the code reads them after the last uses in the program, e.g., `n` for `!𝔹^(n+1)` and `let{ m:=n; k:=m+1; } in vector(k,0:!𝔹)`)
	if(type is before) return;
	foreach(id;type.freeIdentifiers){
		if(!id.meaning||id.meaning.isToplevelDeclaration()||before.freeIdentifiers.any!(x=>x.meaning is id.meaning)) continue;
		sc.pinLastUse(id.meaning);
	}
}
Expression generalLetExpSemantic(LetExp le,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	StmFlags flags;
	for(Scope s=sc;s;s=s.parentScope()){ // (a copy of a `let` expression that its own analysis reaches again, e.g., through the inferred type argument of the `dup` of `const w:=k[1];` in `def k[m:!ℕ](x:!𝔹^(let { const w:=k[1]; } in m))⇒x;`, whose type contains it)
		auto bs=cast(BlockScope)s;
		if(!bs||!bs.letExp||bs.letExp.original !is le.original) continue;
		sc.error("type depends on itself",le.loc);
		le.setSemError();
		return le;
	}
	if(!le.s.blscope_){
		static if(language==silq) auto restriction_=inType?Annotation.qfree:Annotation.none; // (like function calls within types)
		else auto restriction_=inType?Annotation.pure_:Annotation.none;
		le.s.blscope_=new BlockScope(sc,restriction_,RestrictionCause(inType?le:null));
	}
	le.s.blscope_.isLetBody=true;
	auto lbs=le.s.blscope_;
	lbs.letExp=le;
	scope(exit) lbs.letExp=null; // (only while it is analyzed)
	static if(language==silq) le.s.blscope_.typeBoundary=inType?context.typeRoot:null;
	static if(language==silq){
		Scope.OuterConstRead[] outerConstReads;
		auto reblockConst=context.inConst&&!inType;
		if(reblockConst) le.s.blscope_.outerConstReads=&outerConstReads;
	}
	le.s=compoundExpSemantic(le.s,sc,flags);
	static if(language==silq) if(reblockConst) le.s.blscope_.outerConstReads=null;
	propErr(le.s,le);
	if(auto ret=mayReturn(le.s)){
		sc.error("cannot return from within `let` expression",ret.loc);
		le.setSemError();
	}
	auto bsc=le.s.blscope_;
	if(bsc) bsc.letResult=le.e;
	le.e=expressionSemantic(le.e,context.nestScope(bsc?bsc:sc,context.constResult,context.inConst));
	if(bsc) bsc.letResult=null;
	static if(language==silq) if(bsc) bsc.clearConsumed();
	propErr(le.e,le);
	le.type=le.e.type;
	if(bsc&&le.type){ // (the type cannot mention the variables of the `let` expression, as for the merge of a block whose `const` locals a type mentions)
		bool isLocal(Declaration d){ return !cast(DatDecl)d&&d.scope_&&d.scope_.isNestedIn(bsc)&&d.canonicalSource.scope_&&d.canonicalSource.scope_.isNestedIn(bsc); }
		if(auto visible=eliminateVariables(le.type,&isLocal,&isLocal,(Declaration d)=>!unavailableAt(d,sc))){
			pinMentioned(visible,le.type,bsc);
			pinMentioned(visible,le.type,sc);
			le.type=visible;
		}
		else foreach(id;le.type.freeIdentifiers){
			if(!id.meaning||!isLocal(id.meaning)) continue;
			sc.error(format("local variable `%s` appears in type `%s` of `let` expression (maybe declare `%s` in the enclosing scope?)",id.name,le.type,id.name),le.e.loc);
			le.setSemError();
			break;
		}
	}
	static if(language==silq){
		if(bsc){
			foreach(_,d;bsc.rnsymtab.dup){
				if(cast(DeadDecl)d) continue;
				if(bsc.rnsymtab.get(d.getId,null) !is d) continue; // TODO: this is a bit hacky
				if(d.scope_ !is bsc) continue;
				if(auto od=sc.rnsymtab.get(d.getId,null)) if(!cast(DeadDecl)od) continue; // TODO: this is a bit hacky
				if(d.isSemError()){ // (error recovery: an erroneous local is not visible after the `let` expression, e.g., `a` for `let{ a:=tqx(n); } in a`, which the merge made a variable of the enclosing scope)
					bsc.symtabRemove(d);
					continue;
				}
				if(auto vd=cast(VarDecl)d) if(!vd.vtype||unrealizable(vd.vtype)){
					d.setSemForceError();
					continue;
				}
				if(auto crepls=bsc.versionComponentReplacements(d)){ // (the new version of an aggregate whose components are being replaced, e.g., `x` in `x[3]:=let { y:=X(x[3]); x[2]:=X(x[2]); } in y`)
					sc.error(format("cannot consume aggregate `%s` while its components are being replaced",d.getName),d.loc);
					if(crepls[0][1].location) sc.note("replaced component is here",crepls[0][1].location.loc);
					sc.note("consumed at the end of `let` expression",le.loc);
					d.setSemForceError();
					le.setSemForceError();
					continue;
				}
				if(!bsc.canForgetAppend(d)&&!bsc.inUnreachableCode()){
					if(!d.isSemError()){
						bool done=bsc.lastUses.betterUnforgettableError(d,bsc);
						auto result=cast(Identifier)le.e,vd=cast(VarDecl)d;
						if(!done&&result&&result.meaning is d&&vd&&(vd.isTemporary||le.comprehension)){ // (e.g., `move(x)` in a `const` position)
							nonLiftedError(le,sc);
						}else if(!done){
							static if(language==silq) if(d.name&&componentName(d.name.id)){ // (a component that a statement splits off, see `ComponentRegrouping`)
								sc.error(format("%s is not consumed",describe(d)),d.loc);
								d.setSemForceError();
								le.setSemForceError();
								continue;
							}
							sc.error(format("%s is not consumed at the end of `let` expression",describe(d,d.kind)),d.loc);
							sc.note("perhaps carry it out through the trailing expression",le.e.loc);
						}
						d.setSemForceError();
					}else bsc.symtabRemove(d);
					le.setSemForceError();
				}else{
					bsc.consume(d,null);
					bsc.clearConsumed();
				}
			}
		}
	}
	if(bsc&&sc.merge(false,bsc)){
		sc.note("at the end of `let` expression",le.loc);
		le.setSemError();
	}
	static if(language==silq) if(bsc&&reblockConst){ // (as in other `const` subexpressions, const reads of outer variables within the statements last until the end of the enclosing statement)
		bool isCurrent(Declaration decl){
			for(Scope s=sc;s;s=s.parentScope()){
				if(auto d=s.peekSymtab(decl.getId,true)) return d is decl;
				if(s is decl.scope_) return false;
			}
			return false;
		}
		foreach(r;outerConstReads){
			auto decl=r.decl;
			while(decl&&decl.scope_&&decl.scope_.isNestedIn(bsc)) decl=decl.splitFrom;
			if(!decl||decl.isToplevelDeclaration()||!isCurrent(decl)) continue;
			if(auto obs=cast(BlockScope)sc) if(obs.isLetBody&&obs.letResult is le&&decl.scope_&&decl.scope_.isNestedIn(obs)) continue; // (a local of the `let` expression whose result this is, which nothing changes after it: blocking it would also give another form to the copies of the types with such `let` expressions that the analysis reaches again, where the result is a `let` expression that it adds, e.g., for the `dup` of a `const` definition)
			Expression.CopyArgs cargs={preserveSemantic: true};
			auto nread=r.read.copy(cargs);
			nread.scope_=sc;
			nread.meaning=decl;
			sc.blockConst(decl,nread);
			sc.recordAccess(nread,decl);
			if(r.component) sc.recordComponentConstBlock(decl,nread,r.component);
		}
	}
	if(!le.isSemError()) le.setSemCompleted();
	return le;
}

Expression expressionSemanticImpl(LambdaExp le,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	FunctionDef nfd=le.fd;
	if(!le.fd.scope_){
		le.fd.scope_=context.sc;
		nfd=cast(FunctionDef)presemantic(nfd,sc);
	}else assert(le.fd.scope_ is sc);
	assert(!!nfd);
	static if(language==silq) if(inType) nfd.typeBoundary=context.typeRoot;
	le.fd=functionDefSemantic(nfd,sc);
	assert(!!le.fd);
	propErr(le.fd,le);
	if(le.fd.sstate==SemState.passive)
		le.fd.setSemCompleted(); // TODO: ok?
	le.type=typeForDecl(le.fd);
	if(le.isSemError()) if(auto ft=cast(FunTy)le.type) if(returnTypeUnknown(le.fd,ft.cod)) le.type=null; // (error recovery: as for a call, see `callSemantic`)
	if(!le.type){
		if(!le.isSemError()) sc.error("invalid forward reference",le.loc); // (not after an error in the function, e.g., in the type of a parameter)
		le.setSemError();
	}else if(!subscribeToTypeUpdates(le.fd,sc,le.loc))
		le.setSemError();
	if(!le.isSemError()){
		le.setSemCompleted();
	}
	if(!inType) registerConstCaptures(le.fd,sc);
	if(inType){
		le.fd.typeOwner=sc.getFunction();
		le.fd.scope_=null;
	}
	return le;
}

Expression expressionSemanticImpl(CallExp ce,ExpSemContext context){
	return callSemantic(ce,context);
}

static if(language==silq){
Expression moveSemantic(CallExp ce,ExpSemContext context){ // (the variables and components that the argument consists of, also as the components of tuples and vectors, are consumed rather than implicitly `dup`ed, e.g., `x` and `y` for `move(x,y)`; any other argument is a temporary, which it passes on, e.g., `move(a+1)`)
	auto sc=context.sc;
	if(ce.isSquare){
		sc.error("argument of `move` must be in parentheses",ce.arg.loc);
		ce.setSemError();
		return ce;
	}
	bool moves=false;
	Expression[] others; // (for error recovery, see below: the parts of the argument that are not moved variables, or the aggregates of moved components)
	void mark(Expression e){
		if(auto id=cast(Identifier)e){
			id.moved=true;
			moves=true;
		}else if(auto idx=cast(IndexExp)e){
			idx.moved=true;
			moves=true;
			if(auto id=getIdFromDefLhs(idx)) others~=id;
		}else if(auto sl=cast(SliceExp)e){
			sl.moved=true;
			moves=true;
			if(auto id=getIdFromDefLhs(sl)) others~=id;
		}else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) mark(c);
		else if(auto vec=cast(VectorExp)e) foreach(c;vec.e) mark(c);
		else if(auto tae=cast(TypeAnnotationExp)e) mark(tae.e);
		else if(auto let=cast(LetExp)e){
			if(auto fwd=let.isForward(false)) mark(fwd); // (e.g., nested by a substitution)
			else others~=e;
		}else others~=e;
	}
	mark(ce.arg);
	Expression r;
	if(moves&&context.constResult!=ConstResult.no&&!context.inType){ // (in a `const` position, the moved value is a temporary)
		auto tmp=temporaryIdentifier(ce.loc);
		auto def=mk!DefineExp(ce.loc,tmp,ce.arg);
		auto le=new LetExp(new CompoundExp([def]),tmp.copy());
		le.loc=le.s.loc=ce.loc;
		r=expressionSemanticImpl(le,context);
	}else r=expressionSemantic(ce.arg,context);
	if(r.isSemError()){
		ce.setSemError();
		if(!context.inType&&others.length){ // (error recovery: the local variables of the other parts of the argument and the aggregates of its components are moved, by an erroneous use, as the argument may be meant to move them, e.g., `a` for `move(tqx(a))` or `xs` for `move(xs[0])`, which is then not reported again, e.g., at a later definition of `a`)
			auto handler=sc.handler;
			handler.suppress++;
			scope(exit) handler.suppress--;
			foreach(other;others) foreach(fid;other.freeIdentifiers){
				auto meaning=sc.lookup(fid,false,true,Lookup.probing,null);
				if(!cast(VarDecl)meaning||meaning.isToplevelDeclaration()) continue;
				auto use=mk!Identifier(fid.loc,fid.id);
				use.moved=true;
				use.erroneousUse=true;
				expressionSemantic(use,context.nestConsumed);
			}
		}
	}
	return r;
}
}

static if(language==psi)
Expression expressionSemanticImpl(PlaceholderExp pl,ExpSemContext context){
	pl.type = ℝ;
	pl.setSemCompleted();
	return pl;
}

static if(language==silq)
bool capturedByForget(Declaration meaning,Scope sc){ // (a classical variable of an enclosing function, which an implicit `forget` in a closure captures by moving it, as `forget(n=v)` and `move(n)` do)
	if(meaning.isToplevelDeclaration()||!meaning.scope_||meaning.scope_.getFunction() is sc.getFunction()) return false;
	auto type=typeForDecl(meaning);
	return type&&type.isClassical();
}

static if(language==silq)
bool undeclaredWitness(Expression var,Scope sc){ // (in a `forget` that the analysis synthesized, which the analysis of a copy repeats: a witness that the copy looks up again by name and does not declare, e.g., of the merge of a variable that the original forgets in the branches only after the merge, see `ast.lastuse.LastUse.forget`, and the witness after a lowered loop, see `anchorLoopConstForgets`)
	auto id=cast(Identifier)var;
	if(!id||id.meaning||!id.name.canFind("₍")) return false; // (see `witnessName`)
	auto probe=mk!Identifier(id.loc,id.id);
	return !sc.lookup(probe,false,true,Lookup.probing,null);
}
static if(language==silq)
bool typeMentionedWitness(Expression var,Expression[] forgotten,Scope sc){ // (in a `forget` that the analysis synthesized, which the analysis of a copy repeats: a witness that the types of variables of the copy that the `forget` does not forget mention, which keep it, e.g., the witness of the merge of a conditional in the body of a nested loop, which the original forgets after the nested loop, where its last iteration gives a variable a union type, but where the first iteration of a copy of the enclosing loop gives the variable a type that mentions the witness)
	auto id=cast(Identifier)var;
	if(!id||id.meaning||!id.name.canFind("₍")) return false; // (see `witnessName`)
	auto probe=mk!Identifier(id.loc,id.id);
	auto decl=sc.lookup(probe,false,true,Lookup.probing,null);
	if(!decl||!isUnionWitness(decl)) return false;
	bool isForgotten(Declaration d){ return forgotten.any!((x){ auto fid=cast(Identifier)x; return fid&&(fid.id==d.getId||d.name&&fid.id==d.name.id); }); }
	return liveTypeDependents(decl,sc).any!(d=>!isForgotten(d));
}
static if(language==silq)
private Expression quantumLike(Expression type,Expression other){ // (`type` with the quantum versions of the classical components that are quantum in `other`, or `null` if there are none)
	if(other.isClassical()) return null;
	auto tt=type.isTupleTy(),ot=other.isTupleTy();
	if(tt&&ot&&tt.length==ot.length){
		bool any=false;
		auto r=mapComponents!((a,b){
			auto promoted=quantumLike(a,b);
			any|=!!promoted;
			return promoted?promoted:a;
		})(tt,ot);
		return any?r:null;
	}
	return type.isClassical()?type.getQuantum():null;
}
static if(language==silq)
bool differOnlyInWidths(Expression from,Expression to){ // (types whose registers have widths that are not known to be different, also a union of such types for `from`, see `withWidth`)
	while(auto ut=cast(UnionTy)from) from=ut.cod;
	auto f=isFixedIntTy(from),t=isFixedIntTy(to);
	if(f||t) return f&&t&&f.isSigned==t.isSigned&&(f.bits==t.bits||!f.bits.asIntegerConstant(true)||!t.bits.asIntegerConstant(true));
	auto fv=cast(VectorTy)from,tv=cast(VectorTy)to;
	if(fv&&tv) return differOnlyInWidths(fv.next,tv.next);
	auto ft=from.isTupleTy(),tt=to.isTupleTy();
	if(ft&&tt) return ft.length==tt.length&&iota(ft.length).all!(i=>differOnlyInWidths(ft[i],tt[i]));
	return from==to;
}
static if(language==silq)
private Expression withWidth(Expression e,Expression type,ExpSemContext context){ // (a register, maybe of a union type, as one of the register type `type` with another width, which is checked at run time as the length of a vector, or `e` itself, e.g., `(f(x) as 𝔹^m coerce 𝔹^n) as uint[n]` for `f(x):uint[m]`; also for tuples and vectors of registers)
	static Expression asBits(Expression type){ // (with vectors of bits for the registers)
		if(auto it=isFixedIntTy(type)) return vectorTy(Bool(type.isClassical()),it.bits);
		if(auto vt=cast(VectorTy)type) return vectorTy(asBits(vt.next),vt.num);
		if(auto tt=type.isTupleTy()) return tupleTy(iota(tt.length).map!(i=>asBits(tt[i])).array);
		return type;
	}
	if(!e.type||!e.isSemCompleted()||asBits(type) is type||typeExplicitConversion(e.type,type,TypeAnnotationType.coercion)) return e;
	auto tpl=cast(TupleExp)e;
	if(auto tt=tpl?type.isTupleTy():null) if(tt.length==tpl.length){
		auto components=tpl.e.dup;
		foreach(i,ref c;components) c=withWidth(c,tt[i],context);
		if(iota(tpl.length).any!(i=>!typeExplicitConversion(components[i].type,tt[i],TypeAnnotationType.coercion))) return e;
		return expressionSemantic(mk!TupleExp(e.loc,components),context);
	}
	auto opened=openOperand(e,context);
	if(typeExplicitConversion(opened.type,type,TypeAnnotationType.coercion)) return opened; // (a `const` parameter, whose witnesses are known)
	if(!differOnlyInWidths(opened.type,type)){
		if(opened !is e) withdrawWitnesses(opened,context.sc);
		return e;
	}
	auto loc=e.loc;
	Expression.CopyArgs cargs={ preserveMeanings: true };
	Expression convert(Expression e,Expression type,TypeAnnotationType kind){
		auto t=type.copy(cargs);
		markTypeCopy(t);
		return mk!TypeAnnotationExp(loc,e,t,kind);
	}
	auto r=convert(opened,asBits(opened.type),TypeAnnotationType.conversion);
	r=convert(r,asBits(type),TypeAnnotationType.coercion);
	return expressionSemantic(convert(r,type,TypeAnnotationType.conversion),context);
}
Expression expressionSemanticImpl(ForgetExp fe,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	if(!fe.val){
		bool checkImplicitForget(Expression var){
			var.constLookup=false;
			if(auto tpl=cast(TupleExp)var){
				auto success=tpl.e.all!checkImplicitForget;
				if(tpl.e.all!(e=>!!e.type))
					tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
				if(success) tpl.setSemCompleted();
				else tpl.setSemError();
				return success;
			}
			auto id=cast(Identifier)var;
			if(!id||var.implicitDup){
				sc.error("forget expression should be variable or tuple of variables",fe.var.loc);
				return false;
			}
			if(id.isSemError()) return false;
			if(id.sstate==SemState.started){
				sc.error("invalid forward reference",id.loc);
				id.setSemError();
				return false;
			}
			id.sstate=SemState.started;
			DeadDecl[] failures;
			if(auto meaning=sc.lookup(id,false,true,Lookup.probing,&failures)){
				/+if(!checkNonConstDecl("forget",meaning,id.loc,sc)) // TODO: improve diagnostic
				 return false;+/
				static if(language==silq) if(auto crepls=sc.versionComponentReplacements(meaning)){ // (as for other uses of the aggregate, e.g., `forget(x)` within `x[i]:=let { … } in …`)
					if(!meaning.isSemError()){
						sc.error(format("cannot access aggregate `%s` while its components are being replaced",meaning.getName),id.loc);
						auto blocking=sc.blockingComponentReplacement(meaning);
						auto crepl=blocking?blocking:crepls[0][1];
						if(crepl.location) sc.note("replaced component is here",crepl.location.loc);
					}
					id.setSemError();
					return false;
				}
				if(!sc.checkConsumable(id,meaning,null,true,!fe.written)){
					id.setSemError();
					return false;
				}
				auto nmeaning=sc.consume(meaning,id); // (null if not available here, e.g., declared outside of an enclosing lambda)
				static if(language==silq) if(!fe.written){ // (see `ConsumedDecl.synthesized`)
					DeadDecl[] dead;
					auto p=mk!Identifier(id.loc,meaning.getId);
					if(!sc.lookup(p,false,true,Lookup.probing,&dead)) foreach(d;dead) if(auto cd=cast(ConsumedDecl)d) if(cd.use is id) cd.synthesized=true;
				}
				static if(language==silq) if(!nmeaning&&capturedByForget(meaning,sc)){
					id.byRef=true;
					nmeaning=sc.lookup(id,false,true,Lookup.consuming,&failures);
					if(!nmeaning||id.isSemError()){
						id.setSemError();
						return false;
					}
				}
				if(nmeaning) meaning=nmeaning;
				static if(language==silq) sc.pinTypeMentions(meaning); // (the variables that its type mentions are live up to here)
				Dependency atSplit;
				imported!"ast.lastuse".LastUse split;
				bool forgettable=nmeaning&&(sc.dependencyTracked(meaning)&&sc.canForget(meaning,true)||sc.forgettableUnderFacts(meaning));
				bool uncomputedAtSplit=nmeaning&&!forgettable&&sc.dependencyTracked(meaning)&&sc.lastUses.dependencyAtSplit(meaning,sc,atSplit,split); // (not used since it was split from a version outside a conditional, before a branch consumed what it depends on)
				if(uncomputedAtSplit&&split.scope_ !is sc){
					auto nsc=cast(NestedScope)split.scope_;
					nsc.forgottenAtSplit~=q(split.decl,split);
					nsc.uncomputedAtSplitByForget~=split.decl; // (the code after the merges cannot recompute it, as the branch consumes what it depends on)
				}
				bool unreachable=nmeaning&&!forgettable&&!uncomputedAtSplit&&sc.inUnreachableCode(); // (code that does not run does not need to forget it: it only consumes it, see `Scope.inUnreachableCode`)
				if(forgettable||uncomputedAtSplit||unreachable){
					id.scope_=sc;
					id.byRef=true;
					assert(!!meaning);
					id.meaning=meaning;
					id.id=meaning.getId;
					id.type=id.typeFromMeaning;
					if(!id.type||meaning.isSemError()){
						if(!meaning.isSemError())
							context.sc.error(format("cannot determine type for `%s`",id),id.loc);
						id.setSemError();
						return false;
					}else id.setSemCompleted();
					if(!subscribeToTypeUpdates(meaning,sc,id.loc)){ // (as other uses, e.g., of a local function in its own body while its return type is inferred, which is analyzed again with the inferred type)
						id.setSemError();
						return false;
					}
					if(!unreachable) sc.lastUses.synthesizedForget(meaning,id,sc,fe,uncomputedAtSplit?&atSplit:null);
					if(uncomputedAtSplit) sc.consumedDepLog[meaning]=atSplit.dup; // (for the versions forgotten at the split that depend on it)
					return true;
				}else{
					if(!meaning.isSemError()){
						if(!sc.dependencyLostByError(meaning)){
							static if(language==silq) refreshAfterChange(meaning,sc);
							sc.error(format("cannot synthesize forget expression for `%s`",meaning.name),fe.var.loc);
							sc.explainUnforgettable(meaning);
						}
						meaning.setSemForceError();
					}
					id.meaning=meaning; // (the consumed version, which later uses mention, see `ConsumedDecl`)
					id.setSemError();
					return false;
				}
			}else{
				undefinedIdentifierError(id,failures,sc);
				return false;
			}
		}
		static if(language==silq) if(!fe.written) if(auto tpl=cast(TupleExp)fe.var){ auto forgotten=tpl.e; tpl.e=tpl.e.filter!(x=>!undeclaredWitness(x,sc)&&!typeMentionedWitness(x,forgotten,sc)).array; } // (see `undeclaredWitness` and `typeMentionedWitness`)
		if(!checkImplicitForget(fe.var))
			fe.setSemError();
	}else{
		void setByRef(Expression var){
			if(var.implicitDup) return;
			if(auto tpl=cast(TupleExp)var)
				tpl.e.each!setByRef;
			if(auto id=cast(Identifier)var)
				id.byRef=true;
		}
		setByRef(fe.var);
		fe.var=expressionSemantic(fe.var,context.nestConsumed);
		propErr(fe.var,fe);
		void classicalForget(Expression var){
			if(var.implicitDup) return;
			if(auto tpl=cast(TupleExp)var){
				tpl.e.each!classicalForget;
				return;
			}
			auto id=cast(Identifier)var;
			if(!id) return;
			auto meaning=id.meaning;
			if(!meaning) return;
			if(!checkNonConstDecl("forget",meaning,id.loc,sc)){
				fe.setSemError();
				return;
			}
		}
		classicalForget(fe.var);
		static if(language==silq) if(!inType&&fe.var.type) holdValue(fe.var,sc,(Expression weak)=>false); // (the value cannot consume the variables that the type of the forgotten value mentions, as the forget converts the value to that type after it evaluates it, e.g., `m` in `forget(z=vector(move(m)+1,false));` with `z:!𝔹^(m+1)`: the forgotten value is held as in a tuple, see `holdValue`, but its type cannot be weakened, as the forget compares the value with it)
		static if(language==silq) if(!inType&&fe.var.type&&!fe.var.isSemError()){ // (a classical value can be the one of a quantum expression, e.g., for `forget(t=dup(q))` after `t:=1`: it is promoted, as for `t:𝔹`)
			fe.val=expressionSemantic(fe.val,context.nestConst); // (as for the coercion below)
			if(fe.val.type&&!fe.val.isSemError()) if(auto promoted=quantumLike(fe.var.type,fe.val.type)){
				Expression.CopyArgs cargs={ preserveMeanings: true };
				promoted=promoted.copy(cargs);
				markTypeCopy(promoted);
				fe.var=expressionSemantic(mk!TypeAnnotationExp(fe.var.loc,fe.var,promoted,TypeAnnotationType.annotation),context.nestConsumed);
			}
		}
		static if(language==silq) if(!inType&&!fe.isSemError()&&fe.var.type){
			auto converted=withWidth(fe.val,fe.var.type,context.nestConst);
			if(converted !is fe.val&&!converted.isSemError()){
				fe.unconverted=fe.val;
				fe.val=converted;
			}
		}
		if(fe.var.type){
			Expression.CopyArgs cargs={ preserveMeanings: true }; // (the variables mentioned by the type are accessed in this scope)
			auto type=fe.var.type.copy(cargs);
			static if(language==silq) markTypeCopy(type);
			auto nval=mk!TypeAnnotationExp(fe.val.loc,fe.val,type,TypeAnnotationType.coercion);
			fe.val=nval;
			fe.convertedValue=true;
		}
		fe.val=expressionSemantic(fe.val,context.nestConst);
		propErr(fe.val,fe);
		if(!fe.isSemError()&&fe.var.type&&fe.val.type)
			assert(fe.var.type==fe.val.type);
		static if(language!=silq){
			bool checkVar(Expression var){
				if(cast(Identifier)var) return true;
				if(auto tpl=cast(TupleExp)var) return tpl.e.all!checkVar;
				return false;
			}
			if(!checkVar(fe.var)){
				sc.error("forget expression should be variable or tuple of variables",fe.var.loc);
				fe.setSemError();
			}
		}
	}
	fe.type=unit;
	return fe;
}

Declaration lookupMeaning(Identifier id,Lookup lookup,Scope sc,bool ignoreExisting,DeadDecl[]* failures){
	if(!ignoreExisting&&id.meaning) return id.meaning;
	int nerr=sc.handler.errorsHere; // TODO: this is a bit hacky
	id.meaning=sc.lookup(id,false,true,lookup,failures);
	if(nerr!=sc.handler.errorsHere&&!id.isSemError()&&(!id.meaning||!id.meaning.isSemError)){ // TODO: still needed?
		sc.note("error caused by lookup",id.loc);
		id.setSemError();
	}
	return id.meaning;
}

void undefinedIdentifierError(Identifier id,DeadDecl[] failures,Scope sc,bool showError=true,bool called=false,bool inType=false){
	static if(language==silq) if(sc.handler.suppress&&sc.getWithTransTrial()){ // (the trial of a `with` transformation, which is analyzed again: the dead declarations report only once, e.g., `EarlyForgottenDecl`, so they report at the analysis that is kept)
		id.setSemError();
		return;
	}
	bool handled=false;
	static if(language==silq) if(showError&&readEnclosingVector(id,failures,sc)){
		id.setSemError();
		return;
	}
	if(showError)
		foreach(f;failures)
			handled=f.reportUndefinedIdentifier(id,sc)||handled;
	static if(language==silq) if(!handled&&showError) handled=reportMissingInReversal(id,sc)||!failures.length&&reportMissingInInverse(id,sc);
	if(!handled&&showError){
		if(failures.length) sc.error(format(failures[0].wasAvailable?"`%s` is no longer available":"`%s` is not available here",id.displayName),id.loc);
		else{
			sc.error(format("undefined identifier `%s`",id.name),id.loc);
			explainUndefinedIdentifier(id,sc,called,inType);
		}
	}
	id.setSemError();
	if(!failures.length||handled) return;
	failures[0].explain("previous declaration",sc); // (the innermost one: the use that captured a variable consumed the versions of the variable in the enclosing scopes as well, maybe in an earlier analysis)
}

Expression expressionSemanticImpl(Identifier id,ExpSemContext context){
	auto sc=context.sc;
	id.scope_=sc;
	if(id.isSemError()) return id;
	if(id.sstate==SemState.started){
		sc.error("invalid forward reference",id.loc);
		id.setSemError();
		return id;
	}
	assert(id.sstate!=SemState.started);
	id.sstate=SemState.started;
	void setImplicitDup()in{
		assert(!!id.meaning);
	}do{
		//id.implicitDup=!context.constResult&&(id.meaning.isConst||!id.byRef&&(id.implicitDup||!id.meaning.isLinear)); // TODO: last-use analysis
		id.implicitDup=!id.constLookup&&(id.meaning.isConst||!id.byRef&&(id.implicitDup||sc.canForget(id.meaning,true))); // TODO: last-use analysis
		static if(language==silq) if(id.moved) id.implicitDup=false;
	}
	static if(language==silq) bool outerCapture(){ // (a variable from outside of the function, which the lookup by its renamed identifier finds)
		auto meaning=id.meaning,fun=sc.getFunction();
		if(!meaning.scope_||meaning.isToplevelDeclaration()||!fun||!fun.fscope_||meaning.scope_.isNestedIn(fun.fscope_)) return false;
		auto probe=mk!Identifier(id.loc,meaning.getId);
		return sc.lookup(probe,true,false,Lookup.probing,null) is meaning;
	}
	bool inOwnParameterTypes(){ // (the type of the function is not known yet)
		auto fd=cast(FunctionDef)id.meaning;
		if(!fd||!fd.declaringParameters) return false;
		if(!fd.isSemError()) sc.error(format("type of function `%s` depends on itself",fd.name),id.loc);
		id.setSemError();
		return true;
	}
	if(!id.meaning){
		id.meaning=lookupMeaning(id,Lookup.probing,sc,false,null);
		if(inOwnParameterTypes()) return id;
		static if(language==silq) if(id.meaning&&sc.erroneouslyRedefined(id.meaning)){ // (see `declareVariable`)
			id.setSemError();
			return id;
		}
		id.constLookup=isConstLookup(id,context);
		if(id.meaning) setImplicitDup();
		bool avoidCapture=false;
		static if(language==silq){
			if(id.meaning&&id.meaning.name&&context.constResult!=ConstResult.indexed)
				if(auto trial=sc.getWithTransTrial()) trial.accessedAggregates.insert(accessRoot(id.meaning));
			if(id.meaning && !id.meaning.isSemError()) {
				auto crepls=sc.versionComponentReplacements(id.meaning);
				auto blocking=sc.blockingComponentReplacement(id.meaning);
				if(crepls.length){
					avoidCapture=true;
					if(context.constResult!=ConstResult.indexed||blocking){
						sc.error(format("cannot access aggregate `%s` while its components are being replaced",id.meaning.getName),id.loc);
						auto crepl=blocking?blocking:crepls[0][1];
						if(crepl.location) sc.note("replaced component is here",crepl.location.loc);
						id.setSemError();
					}
				}
			}
		}
		auto lookup=id.constLookup?Lookup.constant:id.implicitDup?Lookup.probingWithCapture:Lookup.consuming;
		DeadDecl[] failures;
		if(!avoidCapture){
			id.meaning=null;
			id.meaning=lookupMeaning(id,lookup,sc,true,&failures);
		}else if(sc&&!id.isSemError()) sc.recordAccess(id,id.meaning);
		if(!id.meaning){
			if(auto r=builtIn(id,sc)){
				if(context.constResult!=ConstResult.called&&util.among(id.name,"Expectation","Marginal","sampleFrom","__query","__show","__qabort","__dummy","move")){
					sc.error("special operator must be called directly",id.loc);
					id.setSemForceError();
					return id;
				}
				return r;
			}
			undefinedIdentifierError(id,failures,context.sc,true,context.constResult==ConstResult.called,!!context.inType);
			return id;
		}
	}else{
		if(inOwnParameterTypes()) return id;
		if(sc){
			id.meaning=sc.getSplit(id.meaning); // (e.g., a copy of a type that mentions a variable that was split into this scope after the type was analyzed)
			auto fun=sc.getFunction();
			if(cast(VarDecl)id.meaning&&fun&&fun.sstate==SemState.started){ // (or merged, e.g., after an `if` statement or for the next iteration of a loop: the current version, if it has the same value; the symbol table has the current versions only during the analysis of the function, e.g., not when the backend analyzes the target of an assignment again)
				auto probe=mk!Identifier(id.loc,id.meaning.getId);
				auto cur=sc.lookup(probe,true,false,Lookup.probing,null);
				if(cur&&cur !is id.meaning&&!cast(DeadDecl)cur&&cur.isDerivedFrom(id.meaning)) id.meaning=sc.getSplit(cur);
			}
		}
		setConstResult(id,context);
		setImplicitDup();
		static if(language==silq) bool captured=sc&&(!id.constLookup&&!id.implicitDup||id.keepsMeaning)&&outerCapture(); // (consumed, or a meaning that a copy keeps, see `ast.looplowering.restoreShadowedMeanings`, e.g., `n` of `f(const n:!ℕ)` in the code after a loop in a function that `f` defines, which the lowering of the loop puts into the function of the loop)
		else enum captured=false;
		if(captured){ // (as by a lookup, which captures it, e.g., `go` of `move(go)` in a function nested in `go`, whose copy keeps the meaning, see `LetExp.copyImpl`)
			id.id=id.meaning.getId;
			DeadDecl[] failures;
			auto meaning=sc.lookup(id,true,false,id.constLookup?Lookup.constant:id.implicitDup?Lookup.probingWithCapture:Lookup.consuming,&failures);
			if(!meaning){
				undefinedIdentifierError(id,failures,sc);
				return id;
			}
			id.meaning=meaning;
		}else if(sc) sc.recordAccess(id,id.meaning);
		static if(language==silq) if(sc&&context.inType) sc.captureTypeDependencies(id); // (e.g., a copy of a type that keeps its meaning in a lowered loop, see `loopParams`)
	}
	static if(language==silq) if(auto fd=cast(FunctionDef)id.meaning) if(sc&&dependsOnRanges(fd)){
		bool assumed=assumesOrderedRanges(sc);
		if(!assumed) noteOpenRange(sc);
		if(!assumed&&forReversal&&losesRelations(fd)){
			assumed=true;
			if(!fd.isToplevelDeclaration()) assumeOrderedRanges(sc);
		}
		if(assumed) if(auto ordered=orderedVersion(fd,sc)) id.meaning=ordered;
	}
	id.id=id.meaning.getId;
	propErr(id.meaning,id);
	id.opaqueTypeVariable=sc&&typeVariableValueUnavailable(id.meaning,sc);
	id.type=id.typeFromMeaning;
	if(!id.type && !id.isSemError()){
		auto fd=cast(FunctionDef)id.meaning;
		if(fd){
			fd.ret=bottom;
			setFtype(fd,true);
			id.type=id.typeFromMeaning;
		}else if(auto vd=cast(VarDecl)id.meaning){
			if(vd.definition){
				reportingErrorsOf(vd,toplevelSemantic(vd.definition,vd.scope_)); // (also within an analysis whose errors are suppressed, e.g., of a part of a top-level definition, see `toplevelProjection`)
				id.type=id.typeFromMeaning;
				if(!id.type){
					auto td=cast(ToplevelDefinition)vd.definition.toplevel;
					if(td&&td.sstate==SemState.started&&!td.isSemError()) id.type=bottom;
					else if(vd.definition.isSemError()||td&&td.isSemError()) id.setSemError(); // (error recovery: e.g., `g` in `def f(n:!ℕ){ … g(n sub 1) … }` for `g:=tqx(f);`)
				}
			}
		}
		if(!id.type&&!id.isSemError()){
			sc.error("invalid forward reference",id.loc);
			if(fd&&!fd.rret)
				sc.note("possibly caused by missing return type annotation for recursive function",fd.loc);
			id.setSemError();
		}
	}
	if(id.type){
		if(!subscribeToTypeUpdates(id.meaning,sc,id.loc))
			id.setSemError();
	}
	static if(language==silq) if(sc&&id.type&&!id.isSemError()&&(isType(id)||isQNumeric(id))&&id.meaning.isSemFinal()&&id.meaning.canonicalSource.isSemFinal()){
		if(auto init=id.getInitializer()){ // (a use of a type variable is replaced by its value, as if the value was written explicitly)
			sc.pinMentions(init);
			sc.captureTypeDependencies(init);
		}
	}
	if(sc&&!context.inType&&id.type&&!id.isSemError()) if(auto view=arrayLengthView(id,sc)) id.type=view;
	if(!isType(id)){
		if(auto dsc=isInDataScope(id.meaning.scope_)){
			if(auto decl=sc.getDatDecl()){
				if(decl is dsc.decl){
					auto this_=mk!Identifier(id.loc,"this");
					this_.scope_=sc;
					auto fe=mk!FieldExp(id.loc,this_,id);
					return expressionSemantic(fe,context.nestConsumed);
				}
			}
		}
	}
	return id;
}

static if(language==silq)
void markTypeCopy(Expression e){ // (a copy of an analyzed type with its meanings that the analysis adds to the code, e.g., the length of `x:𝔹^n` for `x.length`: its identifiers are not mentions of the variables by the code, e.g., of a captured generic parameter that a variable of its name hides, which the code can then define again, see `Scope.checkCaptureRedefinition`)
	foreach(id;e.freeIdentifiers) id.typeCopy=true;
}
static if(language==silq)
bool readsLengthOfValue(Expression e,Expression type,VectorTy vt,ExpSemContext context){ // (whether `e.length`, for `e` of the vector type `type`, which is `vt`, reads the length of the value of `e` instead of being the length in the type, as that calls functions that `e` does not, e.g., `a.length` for `a:=vector(f())`, of type `!ℕ^(f()[0])`: the length in the type would call `f` again; the evaluation of `e.length` still folds it to the length in the type, see `FieldExp.evalImpl`, so that it is equal to it, also in the types that mention it; not in a type, and not for a quantum vector, as the length of its value would be a use of it, see `lengthWithoutUse`)
	static bool callsFunctions(Expression e){
		foreach(x;e.subexpressions) if(auto ce=cast(CallExp)x) if(!isType(ce)) return true;
		return false;
	}
	return !context.inType&&type&&type.isClassical()&&callsFunctions(vt.num)&&!callsFunctions(e);
}
static if(language==silq)
Expression lengthWithoutUse(FieldExp fe,ExpSemContext context){ // (`x.length` for a variable `x` of a vector type is the length in its type, which the analysis analyzes as if the program had written it there: it is not a use of `x`, e.g., `n` for `q.length` with `q:𝔹^n`, which then does not keep `q` alive, also in a type, e.g., of a parameter of a closure, which then does not capture `q`)
	if(fe.f.name!="length") return null;
	auto id=cast(Identifier)fe.e;
	if(!id||id.meaning||id.isSemStarted()) return null;
	auto probe=mk!Identifier(id.loc,id.id);
	DeadDecl[] failures;
	auto vd=cast(VarDecl)context.sc.lookup(probe,false,true,Lookup.probing,&failures);
	foreach(f;vd?[]:failures) if(auto cd=cast(ConsumedDecl)f) if(typeid(cd) is typeid(ConsumedDecl)&&cd.synthesized){ // (forgotten by a forget that the analysis of the original synthesized before `x.length`, which it did not count as a use, e.g., in a closure that a copy analyzes again from its source, see `LambdaExp.copyImpl`)
		vd=cast(VarDecl)cd.use.meaning;
		break;
	}
	auto ty=vd?typeForDecl(vd):null;
	auto vt=ty?cast(VectorTy)unfoldTypeVariable(ty):null;
	if(!vt||mentionsMergeWitnesses(vt.num)) return null; // (see below)
	if(readsLengthOfValue(fe.e,ty,vt,context)) return null; // (a use of `x`, see below)
	Expression.CopyArgs cargs={ preserveMeanings: true }; // (as below)
	auto len=vt.num.copy(cargs);
	markTypeCopy(len);
	len.loc=fe.loc;
	bool inLoopBody=false; // (also within a function that is nested in it, whose analysis lowers the loops of the copy, e.g., in a `let` expression, which the type of `x` keeps where the body is analyzed, whose lowering copies the function)
	for(auto s=context.sc;s&&!inLoopBody;s=s.parentScope()) if(auto bs=cast(BlockScope)s) inLoopBody=bs.isLoopBody;
	if(inLoopBody) context.sc.copiedLengthAnalysis++;
	scope(exit) if(inLoopBody) context.sc.copiedLengthAnalysis--;
	auto r=expressionSemantic(len,context);
	if(!r.isSemError()) context.sc.captureTypeDependencies(r); // (the closures around the use capture the variables that the length mentions, as for the value of a type variable, see `expressionSemanticImpl(Identifier)`)
	return r;
}
Expression expressionSemanticImpl(FieldExp fe,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	static if(language==silq) if(auto r=toplevelProjection(fe,context)) return r;
	static if(language==silq) if(auto r=lengthWithoutUse(fe,context)) return r;
	fe.e=expressionSemantic(fe.e,context.nestConst);
	fe.e=openOperand(fe.e,context.nestConst);
	propErr(fe.e,fe);
	if(fe.isSemError())
		return fe;
	auto noMember(){
		sc.error(format("no member `%s` for type `%s`",fe.f,fe.e.type),fe.loc);
		explainConditions(sc,fe.e.loc,fe.e.type);
		explainNoMember(fe,sc);
		fe.setSemError();
		return fe;
	}
	DatDecl aggrd=null;
	if(auto aggrty=cast(AggregateTy)fe.e.type) aggrd=aggrty.decl;
	else if(auto id=cast(Identifier)fe.e.type) if(auto dat=cast(DatDecl)id.meaning) aggrd=dat;
	Expression arg=null;
	if(auto ce=cast(CallExp)fe.e.type){
		if(auto id=cast(Identifier)ce.e){
			if(auto decl=cast(DatDecl)id.meaning){
				aggrd=decl;
				arg=ce.arg;
			}
		}
	}
	if(aggrd){
		if(aggrd.body_.ascope_){
			auto meaning=aggrd.body_.ascope_.lookupHere(fe.f,false,Lookup.consuming,null);
			if(!meaning) return noMember();
			fe.f.meaning=meaning;
			fe.f.id=meaning.getId;
			fe.f.scope_=sc;
			fe.f.type=fe.f.typeFromMeaning;
			if(fe.f.type&&aggrd.hasParams){
				auto subst=aggrd.getSubst(arg);
				fe.f.type=fe.f.type.substitute(subst);
			}
			fe.f.setSemCompleted();
			fe.type=fe.f.type;
			if(!fe.type){
				fe.setSemError();
				fe.f.setSemError();
			}
			return fe;
		}else return noMember();
	}else if(auto r=builtIn(fe,sc)){
		if(fe.f.name=="length"&&fe.e.isTotal()){
			auto ety=unfoldTypeVariable(fe.e.type); // (the structure of the value of a type variable)
			if(auto vt=cast(VectorTy)ety){
				if(mentionsMergeWitnesses(vt.num)) return r; // (the copies of the analyzed code declare the witness of a merge, or its version after a conditional whose other branch returns, only where they merge the value, e.g., `y` before `s+=y.length` in a loop body that the removal of loops copies: the evaluation folds the length, see `FieldExp.evalImpl`)
				static if(language==silq) if(readsLengthOfValue(fe.e,fe.e.type,vt,context)) return r;
				if(isArrayLengthView(fe.e)) return arrayLength(cast(Identifier)fe.e,sc,fe.loc);
				Expression.CopyArgs cargs={ preserveMeanings: true };
				auto len=vt.num.copy(cargs);
				static if(language==silq) markTypeCopy(len);
				len.loc=fe.loc;
				auto rlen=expressionSemantic(len,context);
				static if(language==silq) if(!context.inType&&!fe.e.type.isClassical()&&cast(Identifier)rlen&&rlen.isSemCompleted()){ // (a quantum vector can be forgotten after its last use here: the forget follows the length, which it cannot follow if it is an identifier, e.g., `n` for `q.length` with `q:𝔹^n`, see `ast.lastuse.LastUses.constUse`)
					auto tae=mk!TypeAnnotationExp(fe.loc,rlen,rlen.type,TypeAnnotationType.annotation);
					rlen=expressionSemantic(tae,context);
				}
				return rlen;
			}else if(auto tt=cast(TupleTy)ety){
				auto len=LiteralExp.makeInteger(tt.length);
				len.loc=fe.loc;
				return expressionSemantic(len,context);
			}else if(auto vt=cast(VariadicTy)ety){
				Expression.CopyArgs cargs={ preserveMeanings: true };
				auto len=mk!FieldExp(fe.loc,vt.next.copy(cargs),new Identifier(Id.s!"length"));
				return expressionSemantic(len,context);
			}
		}
		return r;
	}else if(isEmpty(fe.e.type)){
		return fe.e;
	}else return noMember();
}

static if(language==silq){

bool containsIndexLookup(Expression e){ // TODO: get rid of this
	if(cast(FunctionDef)e||cast(LambdaExp)e) return true; // the body may be analyzed within this scope
	if(cast(IndexExp)e||cast(SliceExp)e) return true; // (a slice is replaced as an index)
	foreach(c;e.components) if(containsIndexLookup(c)) return true;
	return false;
}
bool containsCollidingDefineOrAssign(Expression e){ // TODO: get rid of this
	if(auto ce=cast(CommaExp)e)
		return containsCollidingDefineOrAssign(ce.e1)||containsCollidingDefineOrAssign(ce.e2);
	Expression e1,e2;
	if(auto de=cast(DefineExp)e){ e1=de.e1; e2=de.e2; }
	else if(auto ae=cast(AAssignExp)e){
		if(cast(AssignExp)ae) return false; // `=` analyzes e2 before the components are replaced
		e1=ae.e1; e2=ae.e2;
	}else return false;
	return containsIndexLookup(e1)&&containsIndexLookup(e2);
}

bool hoistAliasedConstRead(Scope hsc,Expression idx,Scope sc){ // (an index or a slice, also through slices, see `getIdFromComponent` and `componentThroughSlices`) TODO: replace with more general solution
	auto base=getIdFromComponent(idx);
	if(!base) if(auto c=componentThroughSlices(idx)) base=getIdFromComponent(c);
	if(!base) return false;
	{
		auto id=mk!Identifier(idx.loc,base.meaning&&base.meaning.name?base.meaning.name.id:base.id); // (an analyzed identifier has the renamed name of its declaration, e.g., `x'` for a variable `x` of a nested function while one of an enclosing function is visible, but the declaration is looked up by its name)
		auto decl=lookupMeaning(id,Lookup.probing,sc,false,null);
		if(!decl) return false;
		auto type=typeForDecl(decl);
		if(!type||!type.isClassical){
			if(!sc.dependencyTracked(decl)) return false;
			if(!sc.canRecompute(decl)) return false;
		}
	}
	Scope.AliasedConstReads* acr;
	if(hsc.aliasedConstReads.length&&hsc.aliasedConstReads[$-1].stmt is hsc.aliasedConstReadStmt){
		acr=&hsc.aliasedConstReads[$-1];
		if(idx in acr.temps) return true;
	}else{
		Scope.AliasedConstReads nacr;
		nacr.stmt=hsc.aliasedConstReadStmt;
		hsc.aliasedConstReads~=nacr;
		acr=&hsc.aliasedConstReads[$-1];
	}
	auto savedFreshNameCounter=freshNameCounter;
	auto name=freshName();
	auto context=expSemContext(sc,ConstResult.no,InType.no);
	Expression.CopyArgs cargs={preserveSemantic: true};
	cargs.mapExp=(Expression e,ref Expression.CopyArgs args)=>e is idx?null:e; // (the temporary replaces the lookup, and the definition takes over its analyzed operands, e.g., a later split of a variable into this scope updates them, and the block of a `let` expression keeps its scope)
	auto rhs=dupExp(idx.copy(cargs),idx.loc,context);
	rhs.loc=idx.loc;
	auto tid=temporaryIdentifier(name,idx.loc);
	auto de=mk!DefineExp(idx.loc,tid,rhs);
	auto ce=new CompoundExp([de]);
	ce.loc=idx.loc;
	hsc.analyzingAliasedConstReadDef=true;
	scope(exit) hsc.analyzingAliasedConstReadDef=false;
	sc.handler.suppress++;
	scope(exit) sc.handler.suppress--;
	auto fl=cast(StmFlags)hsc.aliasedConstReadFlags;
	auto creplsCtx=sc.moveLocalComponentReplacements();
	auto defs=statementSemanticImpl(ce,sc,fl,resetConst:false);
	sc.restoreLocalComponentReplacements(creplsCtx);
	if(defs.isSemError()){
		import ast.modules: freshNamesOfLibraries;
		freshNameCounter=max(savedFreshNameCounter,freshNamesOfLibraries()); // (not the names that declarations of libraries took meanwhile, which stay analyzed)
		return false;
	}
	defs.setSemCompleted();
	if(acr.analyzedDefs) acr.analyzedDefs.s~=defs.s[0];
	else acr.analyzedDefs=defs;
	acr.temps[idx]=name;
	return true;
}
Expression wrapAliasedConstReadDefs(Expression r,Expression stmt,Scope sc){
	if(!r.isSemFinal()) return r;
	if(!sc.aliasedConstReads.length) return r;
	auto acr=&sc.aliasedConstReads[$-1];
	if(acr.stmt!is stmt) return r;
	if(acr.defsWrapped||!acr.analyzedDefs) return r;
	acr.defsWrapped=true;
	acr.analyzedDefs.s~=r;
	if(definitelyReturns(r)) acr.analyzedDefs.type=bottom; // (as for an analyzed block, e.g., where the statement calls a function that does not return)
	propErr(r,acr.analyzedDefs);
	return acr.analyzedDefs;
}

}

static if(language==silq)
bool disjointFromReplaced(Scope.DeclProp.ComponentReplacement* crepl,Expression idx,Scope sc,InType inType,ConstResult constResult,Expression access=null,Expression[] ranges=[]){ // (the component that `idx` accesses, `access` through slices, is guaranteed to be disjoint from the one that `crepl` replaces, see `indexReplacementAliasError`)
	auto comp=access?access:idx;
	bool indexed=constResult==ConstResult.indexed; // (e.g., `x[1]` in `x[1][1]` while `x[1][0]` is being replaced: the enclosing lookup is checked)
	bool disjoint(){
		if(indexed?guaranteedDifferentLocations(crepl.write,comp,idx.loc,sc,inType):guaranteedDisjointComponents(crepl.write,comp,idx.loc,sc,inType)) return true;
		if(ranges.any!(r=>guaranteedDisjointComponents(crepl.write,r,idx.loc,sc,inType))) return true; // (e.g., `x[0..2][k]` and `x[3]`)
		foreach(r;sliceRanges(throughSlicesOf(crepl.write))) // (a component that is replaced through slices is within their bounds, e.g., `x[0..2][k]` and `x[2]`)
			if(guaranteedDisjointComponents(r,comp,idx.loc,sc,inType)||ranges.any!(s=>guaranteedDisjointComponents(r,s,idx.loc,sc,inType))) return true;
		return false;
	}
	return disjoint()||underAccessFacts(crepl.write,comp,sc,&disjoint); // (also with the facts of the bounds that accesses through slices check, e.g., `k+4≤4` for `x[k..k+4][2]` with `x:τ^4`, which is then `x[2]`, see `guaranteedDisjointAccesses`)
}
static if(language==silq)
Scope.DeclProp.ComponentReplacement* borrowedForTransformation(Declaration aggregate,Expression access,Scope sc){ // (the component that the enclosing `with` statement borrows for `access`, a consumption of a component of `aggregate` in its transformation, see `prepareWithTransReplacements`)
	auto wsc=sc.getWithTransTransformation();
	if(!wsc) return null;
	auto borrowed=wsc.localComponentReplacements().map!(crepl=>crepl.name).array;
	foreach(vcrepl;sc.versionComponentReplacements(aggregate)){
		auto crepl=vcrepl[1];
		if(crepl.write&&!crepl.read&&borrowed.canFind(crepl.name)&&crepl.write.loc.rep is access.loc.rep) return crepl;
	}
	return null;
}
void closureReplacedComponentError(Scope.DeclProp.ComponentReplacement* crepl,Declaration version_,Expression idx,Identifier cid,Scope sc,InType inType,Expression access=null,bool imprecise=false){ // (a closure accesses a component of an aggregate that may be the one that `crepl` replaces, see `captureComponentAggregate`)
	if(idx.isSemError()||crepl.write.isSemError()) return;
	auto comp=access?access:idx;
	auto surely=!imprecise&&guaranteedOverlappingComponents(crepl.write,comp,idx.loc,sc,inType);
	if(surely) sc.error(format("closure accesses component of aggregate `%s` that is being replaced",version_.getName),cid.loc);
	else sc.error(format("closure may access component of aggregate `%s` that is being replaced",version_.getName),cid.loc);
	sc.note("replaced component is here",crepl.write.loc);
}
static if(language==silq)
void captureComponentAggregate(Identifier cid,Scope sc){ // (the aggregate of components that a closure accesses while other components of it are being replaced, from which they are disjoint, e.g., `x` for `[dup(x[i]) for i in 1..10]` in `with t:=H(x[0]) { … }`: the closure captures it as `const`, as other variables, see `Scope.addCapture`; its context holds the components that it accesses instead, where the analysis determines them, see `captureComponent`, or the aggregate with the values of the replaced components that it does not access)
	if(cid.isSemError()||!cid.meaning) return;
	cid.componentCapture=true;
	scope(exit) cid.componentCapture=false;
	DeadDecl[] failures;
	auto meaning=lookupMeaning(cid,Lookup.constant,sc,true,&failures);
	if(!meaning) cid.setSemError();
}
static if(language==silq)
bool callsLoopFunction(CallExp ce){ // (of a loop that `--remove-loops` lowers: the result has the types of the variables of the loop without the lowering, not classical ones as for other `qfree` functions with classical arguments, e.g., `uint[4]` for `y` after `repeat 2 { y+=v as uint[4]; }` with `y:!uint[4]`)
	auto id=cast(Identifier)unwrap(ce.e);
	auto fd=id?cast(FunctionDef)id.meaning:null;
	return fd&&fd.lowersLoop;
}
static if(language==silq)
void captureComponent(Expression e,Identifier cid,Scope sc,InType inType){ // (`e`, an index or a slice in a closure, accesses a component of the aggregate of `cid` while other components of it are being replaced, from which it is disjoint, and the closures around it up to the function of the aggregate capture the aggregate, see `captureComponentAggregate`: their contexts hold the value of that component, or of a slice of the aggregate that contains it, instead, if the analysis determines one that the function of the aggregate can compute where it defines the outermost of them, see `componentRegion`; otherwise the aggregate)
	if(!cid||!cid.meaning) return;
	auto agg=cid.meaning;
	auto aggFun=agg.scope_?agg.scope_.getFunction():null;
	FunctionDef[] chain; // (the closures from the one of the access outward)
	for(auto fd=sc.getFunction();fd&&fd !is aggFun;fd=fd.scope_?fd.scope_.getFunction():null) chain~=fd;
	void whole(){ foreach(fd;chain) if(!fd.wholeAggregates.canFind!(d=>d is agg)) fd.wholeAggregates~=agg; }
	if(!aggFun||!chain.length||!chain[$-1].scope_||chain[$-1].scope_.getFunction() !is aggFun) return whole();
	if(inType||e.isSemError()||!e.type||!e.type.hasQuantumComponent()) return whole(); // (a classical value can be part of a type, which reads the aggregate)
	auto outer=chain[$-1];
	Expression node,index;
	auto region=componentRegion(e,agg,outer,aggFun,sc,inType,node,index);
	if(!region) return whole();
	ComponentCaptureDecl c=null;
	foreach(x;outer.componentCaptures) if(x.aggregate is agg&&x.access==region){ c=x; break; }
	if(!c){
		auto name=region.toString(); // (as the context shows it, e.g., `x[1]`; also the same for the same component of other closures, e.g., the reversal of the closure, which reads it from the context of the original, see `qsim.QState.reverseClosureContext`)
		while(outer.componentCaptures.any!(x=>x.getName==name)) name~="′";
		c=new ComponentCaptureDecl(mk!Identifier(e.loc,Id.intern(name)),agg,region);
		c.loc=e.loc;
		c.vtype=region.type; // (before the scope, which does not track its type, see `Scope.noteType`)
		c.scope_=outer.scope_;
		c.setSemCompleted();
	}
	sc.captureTypeDependencies(c.vtype); // (the closures read its type, e.g., the length of a slice)
	if(index) sc.captureTypeDependencies(index);
	foreach(fd;chain) if(!fd.componentCaptures.canFind!(x=>x is c)) fd.componentCaptures~=c;
	if(auto ie=cast(IndexExp)node){ ie.componentCapture=c; ie.componentIndex=index; }
	else if(auto sl=cast(SliceExp)node){ assert(!index); sl.componentCapture=c; }
	else assert(0);
}
static if(language==silq)
ComponentCaptureDecl[] heldComponents(FunctionDef fd,Declaration capture){ // (the component captures that the context of `fd` holds instead of `capture`, see `captureComponent`; the aggregate of a component capture can be a version that the capture is split from, e.g., for a function nested in a branch, which captures the version that the branch splits)
	if(fd.wholeAggregates.any!(d=>capture.isSplitFrom(d))||fd.isConsumedCapture(capture)) return null;
	return fd.componentCaptures.filter!(c=>capture.isSplitFrom(c.aggregate)).array;
}
static if(language==silq)
Declaration[] contextDecls(FunctionDef fd){ // (the captures of `fd` as its context holds them, see `heldComponents`: the component captures last, as their types can mention other captures, e.g., `k` for `x[k+1..6]`)
	Declaration[] r,cs;
	foreach(capture;fd.capturedDecls){
		if(auto held=heldComponents(fd,capture)) cs~=held;
		else r~=capture;
	}
	return r~cs;
}
static if(language==silq)
Expression componentRegion(Expression e,Declaration agg,FunctionDef outer,FunctionDef aggFun,Scope sc,InType inType,out Expression node,out Expression index){ // (the component of `agg` that the access `e` in a closure reads, or one that contains it, as the function of the aggregate computes it where it defines the outermost closure `outer`: there, all its indices and the bounds of its slices are available, guaranteed to be within the bounds of the aggregate and disjoint from the replaced components, see `captureComponent`; `node`: the lookup of the chain of `e` that reads it, which then reads the component `index` of it, if the component is a slice of the aggregate that contains the one that the next index reads, by the facts at the access, e.g., `x[1..10]` and `i-1` for `x[i]` in `[dup(x[i]) for i in 1..10]`; null if there is none)
	auto osc=outer.scope_,loc=e.loc;
	auto handler=sc.handler;
	handler.suppress++; // (the analysis of the bounds and of the index into the region does not report errors: the access does not use them then)
	scope(exit) handler.suppress--;
	bool available(VarDecl vd){
		if(vd.isToplevelDeclaration()) return true;
		if(!vd.scope_||vd.scope_.isNestedIn(outer.fscope_)) return false;
		if(vd.scope_.getFunction() !is aggFun&&vd !in aggFun.captures) return false;
		auto found=osc.lookup(mk!Identifier(loc,vd.getId),true,false,Lookup.probing,null);
		return found&&!cast(DeadDecl)found&&(found.isSplitFrom(vd)||vd.isSplitFrom(found));
	}
	bool outerValue(Expression x){ // (a classical integer that the function of the aggregate computes where it defines the outermost closure, from constants and variables available there, with operations that do not fail)
		if(!x||!x.type||!x.isSemCompleted()||!isSubtype(x.type,ℤt(true))) return false;
		foreach(s;x.subexpressions){
			if(cast(LiteralExp)s||cast(AddExp)s||cast(SubExp)s||cast(NSubExp)s||cast(MulExp)s||cast(UMinusExp)s) continue;
			auto id=cast(Identifier)s;
			auto vd=id?cast(VarDecl)id.meaning:null;
			if(!vd||!id.type||!id.type.isClassical()||id.byRef||!available(vd)) return false;
		}
		return true;
	}
	bool guaranteed(Expression a,Expression b,bool strict,Scope s){ return guaranteedOrderedValues(a,b,strict,loc,s,inType); }
	bool nonNegative(Expression x){ return isSubtype(x.type,ℕt(true))||guaranteed(LiteralExp.makeInteger(0),x,false,osc); }
	bool inBounds(Expression n){ // (an index or a slice of the chain, within the bounds of its aggregate at the definition of the outermost closure)
		if(auto ie=cast(IndexExp)n){
			if(ie.isClassical_||ie.byRef||!outerValue(ie.a)) return false;
			auto ty=unfoldTypeVariable(ie.e.type);
			if(cast(TupleTy)ty) return !!ie.a.asIntegerConstant(true);
			if(auto vt=cast(VectorTy)ty) return nonNegative(ie.a)&&guaranteed(ie.a,vt.num,true,osc);
			return false;
		}
		if(auto sl=cast(SliceExp)n){
			if(sl.byRef||!outerValue(sl.l)||!outerValue(sl.r)) return false;
			auto ty=unfoldTypeVariable(sl.e.type);
			if(cast(TupleTy)ty) return sl.l.asIntegerConstant(true)&&sl.r.asIntegerConstant(true);
			if(auto vt=cast(VectorTy)ty) return nonNegative(sl.l)&&guaranteed(sl.l,sl.r,false,osc)&&guaranteed(sl.r,vt.num,false,osc);
			return false;
		}
		return false;
	}
	bool disjoint(Expression r){ // (from the components that are being replaced at the definition of the outermost closure)
		foreach(vcrepl;osc.versionComponentReplacements(agg)){
			auto crepl=vcrepl[1];
			if(!crepl.write) continue;
			if(crepl.write.isSemError()||!disjointFromReplaced(crepl,r,osc,inType,ConstResult.yes)) return false;
		}
		return true;
	}
	Expression outerCopy(Expression x){ // (an analyzed copy for the function of the aggregate, which reads it there)
		Expression.CopyArgs cargs={preserveSemantic:true};
		auto r=x.copy(cargs);
		foreach(s;r.subexpressions){
			if(auto id=cast(Identifier)s) id.scope_=osc;
			else if(auto ie=cast(IndexExp)s){ ie.componentCapture=null; ie.componentIndex=null; }
			else if(auto sl=cast(SliceExp)s) sl.componentCapture=null;
		}
		r.constLookup=true;
		r.implicitDup=false;
		if(!r.isSemCompleted()&&r.type) r.setSemCompleted(); // (a copy of the access that is being analyzed)
		return r;
	}
	Expression[] nodes; // (the lookups from the aggregate outward)
	Expression cur=e;
	for(;;){
		if(auto ie=cast(IndexExp)cur){ nodes=ie~nodes; cur=ie.e; continue; }
		if(auto sl=cast(SliceExp)cur){ nodes=sl~nodes; cur=sl.e; continue; }
		break;
	}
	auto root=cast(Identifier)cur;
	if(!root||root.meaning !is agg||!nodes.length) return null;
	size_t k=0; // (the number of lookups whose indices and bounds the function of the aggregate computes)
	while(k<nodes.length&&inBounds(nodes[k])) k++;
	if(k<nodes.length) if(auto ie=cast(IndexExp)nodes[k]) if(!ie.isClassical_&&!ie.byRef&&!nodes[0..k].any!(n=>!!cast(SliceExp)n)){ // (a slice of the aggregate within whose bounds the facts at the access put the index, e.g., the range of a vector comprehension or of a `for` loop)
		auto prefix=k?nodes[k-1]:root;
		auto vt=cast(VectorTy)unfoldTypeVariable(prefix.type);
		auto i=ie.a;
		Expression lo,hi;
		if(vt&&i.type&&isSubtype(i.type,ℤt(true))){
			auto facts=sc.visibleFacts();
			Expression[] same=[i]; // (the index and the values that the facts equate with it, e.g., the parameter for the variable of a `for` loop in the function of the loop of `--remove-loops`, see `loopVariableFact`)
			for(bool grown=true;grown;){
				grown=false;
				foreach(f;facts) if(f.equal) foreach(j;0..2) if(same.canFind(f.sides[j])&&!same.canFind(f.sides[1-j])){ same~=f.sides[1-j]; grown=true; }
			}
			foreach(f;facts){
				if(f.equal||f.order==Fact.Order.none) continue;
				if(!lo&&same.canFind(f.sides[1])&&outerValue(f.sides[0])){
					lo=f.sides[0];
					if(f.order==Fact.Order.less) lo=expressionSemantic(mk!AddExp(loc,lo,LiteralExp.makeInteger(1)),expSemContext(osc,ConstResult.yes,InType.no));
				}
				if(!hi&&same.canFind(f.sides[0])&&outerValue(f.sides[1])){
					hi=f.sides[1];
					if(f.order==Fact.Order.lessEqual) hi=expressionSemantic(mk!AddExp(loc,hi,LiteralExp.makeInteger(1)),expSemContext(osc,ConstResult.yes,InType.no));
				}
			}
		}
		if(lo&&hi&&outerValue(lo)&&outerValue(hi)&&guaranteed(lo,i,false,sc)&&guaranteed(i,hi,true,sc)&&nonNegative(lo)&&guaranteed(lo,hi,false,osc)&&guaranteed(hi,vt.num,false,osc)){
			auto len=new NSubExp(hi,lo);
			len.type=nSubType(hi.type,lo.type);
			len.setSemCompleted();
			auto region=new SliceExp(outerCopy(prefix),outerCopy(lo),outerCopy(hi));
			region.loc=loc;
			region.type=vectorTy(vt.next,len.eval());
			region.constLookup=true;
			region.setSemCompleted();
			if(disjoint(region)){
				Expression.CopyArgs cargs={preserveSemantic:true};
				auto offset=lo.copy(cargs);
				foreach(s;offset.subexpressions) if(auto id=cast(Identifier)s) id.scope_=sc;
				index=expressionSemantic(mk!NSubExp(loc,i.copy(cargs),offset),expSemContext(sc,ConstResult.yes,InType.no));
				if(index.isSemCompleted()&&isSubtype(index.type,ℤt(true))){
					node=ie;
					return region;
				}
				index=null;
			}
		}
	}
	foreach_reverse(j;0..k){ // (the component that the access reads, or one that contains it)
		auto region=outerCopy(nodes[j]);
		if(!disjoint(region)) continue;
		node=nodes[j];
		return region;
	}
	return null;
}
static if(language==silq)
bool indexReplacementAliasError(Scope.DeclProp.ComponentReplacement* crepl,Expression idx,Scope sc,InType inType,ConstResult constResult,Expression access=null,bool imprecise=false,Expression[] ranges=[])in{ // (`access`, `imprecise`, `ranges`: the component that `idx` accesses through slices, see `componentThroughSlices`)
	assert(!!crepl.write);
	assert(cast(IndexExp)idx||cast(SliceExp)idx);
}do{
	auto comp=access?access:idx;
	bool indexed=constResult==ConstResult.indexed; // (e.g., `x[1]` in `x[1][1]` while `x[1][0]` is being replaced: the enclosing lookup is checked)
	if(disjointFromReplaced(crepl,idx,sc,inType,constResult,access,ranges)) return false;
	static if(language==silq)
	if(constResult==ConstResult.yes||constResult==ConstResult.indexed)
		if(!sc.getWithTransBody())
			if(auto hsc=sc.getAliasedConstReadHoistingScope()){
				if(!hsc.analyzingAliasedConstReadDef){
					if(hoistAliasedConstRead(hsc,idx,sc)){
						crepl.constRead=idx;
						return false;
					}
				}
			}
	if(auto cd=cast(ConsumedDecl)sc.rnsymtab.get(crepl.name,null)) if(cd.use&&cd.use.erroneousUse) return true; // (error recovery: consumed by an erroneous expression, e.g., `tqx(x[0])`, as for a variable, see `consumedByError`)
	if(!crepl.write.isSemError()&&!idx.isSemError()){
		auto surely=!imprecise&&(indexed?guaranteedSameLocations(crepl.write,comp,idx.loc,sc,inType):guaranteedOverlappingComponents(crepl.write,comp,idx.loc,sc,inType));
		if(cast(SliceExp)comp){
			if(surely) sc.error("slice overlaps consumed value",idx.loc);
			else sc.error("slice may overlap consumed value",idx.loc);
		}else if(surely){
			sc.error("lookup of index refers to consumed value",idx.loc);
		}else sc.error("lookup of index may refer to consumed value",idx.loc);
		if(crepl.read) // should always be non-null
			sc.note("consumed here",crepl.read.loc);
		else sc.note("reassigned here",crepl.write.loc);
		if(!surely) explainOverlap(crepl.write,idx,idx.loc,sc);
	}
	return true;
}

static if(language==silq)
void consumeReplacedComponentsByError(Expression idx,ExpSemContext context){ // (error recovery: an erroneous index, or bound of a slice, may refer to a component of the aggregate that is being replaced, e.g., `x[tqx(j)]` in `x[j]:=if c { X(x[tqx(j)]) } else { x[j] };`, where the other branch consumes it: it consumes them without diagnostics, see `argSemanticWithoutFunction`)
	auto sc=context.sc;
	auto cid=getIdFromComponent(idx);
	if(!cid||!cid.meaning) return;
	Id[] borrowed; // (by an enclosing `with` statement for all of its transformation and body, whose later accesses use them)
	foreach(wsc;only(sc.getWithTransTransformation(),sc.getWithTransBody())) if(wsc) foreach(crepl;wsc.localComponentReplacements()) borrowed~=crepl.name;
	auto handler=sc.handler;
	handler.suppress++;
	scope(exit) handler.suppress--;
	foreach(vcrepl;sc.versionComponentReplacements(cid.meaning)){
		auto crepl=vcrepl[1];
		if(!crepl.write||crepl.read||borrowed.canFind(crepl.name)&&crepl.write.loc.rep !is idx.loc.rep) continue; // (a borrowed component only by the access it is borrowed for)
		auto id=new Identifier(crepl.name);
		auto meaning=sc.lookup(id,false,true,Lookup.probing,null);
		if(!meaning||cast(DeadDecl)meaning) continue; // (e.g., consumed already)
		id.loc=idx.loc;
		auto r=expressionSemantic(id,context.condition?context.nestConst:context.nestConsumed);
		foreach(e;r.subexpressions) if(auto rid=cast(Identifier)e) rid.erroneousUse=true;
	}
}
static if(language==silq){
Expression annotationComponentType(Expression t,size_t i){ // (the type of the `i`-th component of a value of the annotated type `t`, if its syntax determines it, e.g., `!uint[3]` for `!uint[3]^_`)
	if(auto ue=cast(UnaryExp!(Tok!"¬"))t){
		auto r=annotationComponentType(ue.e,i);
		if(!r) return null;
		auto nr=mk!(UnaryExp!(Tok!"¬"))(r.loc,r);
		return nr;
	}
	if(auto pe=cast(PowExp)t) return pe.e1;
	if(auto pr=cast(BinaryExp!(Tok!"×"))t){
		auto ts=cartesianTypes(pr);
		return i<ts.length?ts[i]:null;
	}
	if(auto idx=cast(IndexExp)t) if(idx.isArraySyntax) if(auto tpl=cast(TupleExp)idx.a) if(!tpl.length) return idx.e;
	return null;
}
Expression annotationLength(Expression t){ // (the length of a value of the annotated type `t`, if its syntax determines it, e.g., `5` for `𝔹^5`, but not for `𝔹^_`)
	if(auto ue=cast(UnaryExp!(Tok!"¬"))t) return annotationLength(ue.e);
	if(auto pe=cast(PowExp)t) if(!cast(WildcardExp)pe.e2&&!cast(PlaceholderExp)pe.e2) return pe.e2;
	if(auto pr=cast(BinaryExp!(Tok!"×"))t){
		auto r=LiteralExp.makeInteger(cartesianTypes(pr).length);
		r.loc=t.loc;
		return r;
	}
	return null;
}
Expression initializerPart(Expression rhs,ptrdiff_t[] path){ // (the part of the value of `rhs` at `path`: indices, and -1 for the length at the end; e.g., `0` at `[0]` of `(0,xs[0]+1)`, and `0:!ℤ` for `(0,xs[0]+1):!ℤ×!ℤ`)
	if(!path.length) return rhs;
	if(auto tae=cast(TypeAnnotationExp)rhs){
		if(path[0]<0){
			if(auto len=annotationLength(tae.t)) return path.length==1?len:null;
			return initializerPart(tae.e,path);
		}
		auto c=initializerPart(tae.e,path[0..1]);
		auto t=c?annotationComponentType(tae.t,path[0]):null;
		if(!t) return null;
		auto r=mk!TypeAnnotationExp(c.loc,c,t,tae.annotationType);
		return initializerPart(r,path[1..$]);
	}
	Expression[] es;
	if(auto tpl=cast(TupleExp)rhs) es=tpl.e;
	else if(auto vec=cast(VectorExp)rhs) es=vec.e;
	else return null;
	if(path[0]<0){
		if(path.length!=1) return null;
		auto r=LiteralExp.makeInteger(es.length);
		r.loc=rhs.loc;
		return r;
	}
	if(path[0]>=es.length) return null;
	return initializerPart(es[path[0]],path[1..$]);
}
Expression toplevelProjection(Expression e,ExpSemContext context){ // (a part of the value of a top-level variable whose definition is being analyzed, e.g., `xs[0]` or `xs.length` in `xs:=(0,xs[0]+1)`, stands for that part of its initializer, unless it depends on itself)
	auto sc=context.sc;
	if(sc.getFunction()) return null;
	auto top=sc.getTopScope();
	if(!top||!top.analyzingDefinitions.length) return null;
	ptrdiff_t[] path;
	Expression base=e;
	for(;;){
		if(auto idx=cast(IndexExp)base){
			auto lit=cast(LiteralExp)idx.a;
			if(!lit) return null;
			auto v=lit.asIntegerConstant();
			if(!v||v.get()<0||v.get()>=size_t.max/2) return null;
			path~=cast(ptrdiff_t)v.get();
			base=idx.e;
		}else if(auto fe=cast(FieldExp)base){
			if(fe.f.name!="length"||path.length) return null;
			path~=-1;
			base=fe.e;
		}else break;
	}
	auto id=cast(Identifier)base;
	if(!id||!path.length) return null;
	reverse(path);
	auto probe=mk!Identifier(id.loc,id.id);
	auto vd=cast(VarDecl)lookupMeaning(probe,Lookup.probing,sc,false,null);
	if(!vd||!vd.definition||!vd.isToplevelDeclaration()) return null;
	auto td=toplevelDefinition(vd.definition);
	if(!td||td.isSemError()||!td.original||td.vars.length!=1||td.vars[0] !is vd||!cast(Identifier)td.original.e1) return null;
	if(td.sstate!=SemState.started&&(td.sstate!=SemState.initial||td.result)) return null; // (being analyzed, or not yet: a definition that refers to a part of another one does not depend on its other parts, e.g., `ys[0]` in `xs:=(0,ys[0]); ys:=(1,xs[1]);`)
	auto part=initializerPart(td.original.e2,path);
	if(!part) return null;
	auto key=text(path);
	if(auto analyzed=td.projections.getPtr(key)){
		Expression.CopyArgs cargs={preserveSemantic: true};
		auto r=analyzed.copy(cargs);
		if(r !is *analyzed) r.loc=e.loc;
		return r;
	}
	if(td.projecting.canFind(key)) return null; // (it depends on itself, see `completeToplevel`)
	td.projecting~=key;
	scope(exit) td.projecting=td.projecting[0..$-1];
	Expression.CopyArgs args={preserveMeanings: true};
	auto r=part.copy(args);
	r.loc=e.loc;
	auto handler=sc.handler;
	handler.suppress++; // (its errors are reported where the initializer has it)
	scope(exit) handler.suppress--;
	r=expressionSemantic(r,context);
	if(r.isSemCompleted()&&r.isConstant()){ // (its value, so that the initializer does not grow with each projection, e.g., for a table `fib:=(0,1,fib[0]+fib[1],fib[1]+fib[2],…)`)
		auto v=r.eval();
		if(v.type!=r.type) if(auto c=v.asIntegerConstant()){
			v=makeIntConstant(c.get,r.type);
			v.loc=r.loc;
		}
		if(v.type==r.type) r=v;
	}else if(r.isSemError()&&!toplevelBottomPart(r)){ // (error recovery: an erroneous expression, so that the initializer does not grow with each projection either, e.g., for a table `fib:=(0,1,fib[0]+fib[1],fib[1]+fib[tqx(2)],fib[2]+fib[3],…)`, unless the part shows that it depends on itself)
		auto err=mk!ErrorExp(e.loc);
		err.type=r.type;
		err.setSemError();
		r=err;
	}else if(r.isSemCompleted()&&!(isType(r)||isQNumeric(r))&&!toplevelBottomPart(r)){ // (not a constant, so the initializer is not one either: only its type, for the same reason, e.g., for `fib:=(0,1,g(fib[0],fib[1]),g(fib[1],fib[2]),…)` with a function `g`)
		auto unknown=mk!ToplevelPartExp(e.loc,e.toString(),r.type);
		unknown.setSemCompleted();
		r=unknown;
	}else if(auto b=toplevelBottomPart(r)){ // (it depends on itself, as its part of type `⊥` shows: only that part, for the same reason, e.g., for `gs:=(1,1,gs[0]+(gs~[])[1],gs[1]+gs[2],…)`, also where the part has an error, e.g., `xs[1]+f(0)` in `xs:=(xs[1]+f(0),xs[0]);` for `f:=dup(f);`, see `completeToplevel`)
		auto bottomPart=mk!ToplevelPartExp(b.loc,e.toString(),bottom);
		bottomPart.setSemCompleted();
		if(b is r||r.isSemError()) r=bottomPart;
		else{ // (with the type of the part, which the reference keeps)
			auto tae=mk!TypeAnnotationExp(e.loc,bottomPart,r.type,TypeAnnotationType.coercion);
			tae.type=r.type;
			tae.setSemCompleted();
			r=tae;
		}
	}
	return td.projections[key]=r;
}
}
static if(language==silq){
private void reportUnrealizable(Expression e,Scope sc){
	if(isQNumeric(e.type)) sc.error(format("instances of type `%s` not realizable (did you mean to use `%s`?)",e.type,e.type.getClassical()),e.loc);
	else sc.error(format("instances of type `%s` not realizable",e.type),e.loc); // (no classical version, e.g., the type `w` of `t` in `return (let { t:=x; } in t);` after the failed annotation `x:=vector(2,0:!𝔹):w;` in a `with` body that redefines `w`, where `w` is a value of an empty type before)
	e.setSemForceError();
}
private IndexExp unrealizableLookup(IndexExp idx){ // (the innermost lookup with a quantum index in `x[i][j]…` whose value cannot be in a superposition, `null` if there is none)
	IndexExp r=null;
	for(auto e=cast(IndexExp)idx.e;e;e=cast(IndexExp)e.e) if(e.type&&!e.isSemError()&&unrealizable(e.type)) r=e;
	return r;
}
private Expression componentOfLookup(IndexExp idx,IndexExp original,IndexExp lookup,ExpSemContext context){ // (`idx` selects a component of `lookup`, which `unrealizableLookup` returns, e.g., `x[i][1]` for `x:(!ℕ×!𝔹)^3`: the analysis of `[y[1] for y in x][i]`, or of `[dup(x[k][1]) for k in 0..x.length][i]` for a quantum vector; `original`: a copy of `idx` that is not analyzed)
	auto table=lookup.e.type;
	if((cast(VectorTy)table||cast(ArrayTy)table)&&original){
		Expression[] indices; // (the innermost first)
		auto e=idx,o=original;
		for(;e !is lookup;e=cast(IndexExp)e.e,o=cast(IndexExp)o.e) indices=o.a~indices;
		auto loc=idx.loc,name=freshName();
		Expression element=mk!Identifier(loc,name);
		ForAggregate aggr;
		auto reads=indices.all!onlyReads; // (they are evaluated for each entry)
		if(table.isClassical()) aggr=ForAggregate(ForContainer(o.e));
		else{
			reads&=onlyReads(o.e);
			auto zero=LiteralExp.makeInteger(0);
			zero.loc=loc;
			aggr=ForAggregate(ForRange(false,zero,null,true,mk!FieldExp(loc,o.e.copy(),mk!Identifier(loc,Id.s!"length"))));
			element=mk!IndexExp(loc,o.e,element);
		}
		if(reads){
			foreach(i;indices) element=mk!IndexExp(loc,element,i);
			if(!table.isClassical()) element=mk!CallExp(loc,mk!Identifier(loc,Id.s!"dup"),element,false,false);
			auto loop=mk!ForExp(loc,mk!Identifier(loc,name),cast(Expression)null,aggr,mk!CompoundExp(loc,[element]));
			return expressionSemantic(mk!IndexExp(loc,mk!VectorForExp(loc,loop),o.a),context);
		}
	}
	reportUnrealizable(lookup,context.sc);
	idx.setSemError();
	return idx;
}
}
Expression expressionSemanticImpl(IndexExp idx,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	static if(language==silq){ idx.componentCapture=null; idx.componentIndex=null; } // (of the analysis of a copy, see `captureComponent`)
	static if(language==silq) if(auto r=toplevelProjection(idx,context)) return r;
	if(idx.byRef){
		if(auto cid=getIdFromIndex(idx)){
			auto meaning=lookupMeaning(cid,Lookup.probingWithCapture,sc,false,null);
			if(meaning) cid.meaning=sc.split(meaning,cid);
		}
	}
	auto aggContext=context.nestAggregate(idx.e);
	static if(language==silq){
		aggContext.projected=!idx.byRef&&!inType&&cast(IndexExp)idx.e;
		IndexExp original=null; // (see `componentOfLookup`)
		if(aggContext.projected&&!context.projected){
			auto variable=false;
			for(auto e=cast(IndexExp)idx.e;e;e=cast(IndexExp)e.e) variable|=!cast(LiteralExp)e.a;
			if(variable) original=idx.copy();
		}
	}
	idx.e=expressionSemantic(idx.e,aggContext);
	if(!idx.byRef) idx.e=openOperand(idx.e,aggContext);
	propErr(idx.e,idx);
	auto ne=asPreludeType(idx.e,sc); // TODO: overloading
	if(!ne&&!idx.e.type&&idx.e.isSemError()){ // (error recovery: the expression may also be a function, e.g., `g` in `g[H(0:𝔹)]`: the index is borrowed, as an index, but it does not have to be lifted, as an argument)
		auto ncontext=context.nestConst;
		ncontext.unliftedIndex=true;
		idx.a=expressionSemantic(idx.a,ncontext);
		foreach(e;idx.a.subexpressions) if(auto id=cast(Identifier)e) id.erroneousUse=true;
		return idx;
	}
	if(!ne){
		if(auto ft=cast(FunTy)idx.e.type){
			auto ce=mk!CallExp(idx.loc,idx.e,idx.a,true,false);
			return callSemantic(ce,context);
		}
	}
	if(idx.e.sstate != SemState.error && idx.isArraySyntax){
		ne=ne?ne:idx.e;
		if((isType(ne)||isQNumeric(ne))){
			if(auto tpl=cast(TupleExp)idx.a){
				if(tpl.length==0) {
					auto r=mk!ArrayTy(idx.loc,ne);
					return expressionSemantic(r, context);
				}
			}
		}
	}
	auto index=idx.a;
	static if(language==silq){
		auto holdAggregate=!inType&&!idx.isSemError()&&!getIdFromIndex(idx); // (e.g., a vector literal, see `holdValue`)
		if(holdAggregate) holdValue(idx.e,sc);
	}
	idx.a=expressionSemantic(idx.a,context.nestConst);
	idx.a=openOperand(idx.a,context.nestConst);
	static if(language==silq) if(holdAggregate) idx.e=weakenHeld(idx.e,aggContext);
	propErr(idx.a,idx);
	explainSliceSyntax(idx,index,sc); // e.g., `x[1:3]` instead of `x[1..3]`
	if(idx.isSemError()){
		static if(language==silq) if(idx.a.isSemError()&&!inType) consumeReplacedComponentsByError(idx,context);
		return idx;
	}
	static if(language==silq){
		bool replaceIndex=false;
		size_t replaceIndexLoc=size_t.max;
		bool componentCaptured=false; // (see `captureComponent`)
		auto cid=getIdFromIndex(idx);
		Expression access=idx; // (the component that it accesses, also through slices, e.g., `x[1+0]` for `x[1..3][0]`, see `componentThroughSlices`)
		bool imprecise=false;
		Expression[] ranges;
		if(!cid&&!inType) if(auto c=componentThroughSlices(idx,&imprecise,&ranges)){ access=c; cid=getIdFromComponent(c); }
		if(cid&&cid.meaning&&!idx.byRef&&context.constResult!=ConstResult.indexed)
			if(auto trial=sc.getWithTransTrial()) trial.accessedComponents~=access;
		auto creplDecl=cid?cid.meaning:null;
		auto crepls=creplDecl?sc.componentReplacements(creplDecl):[];
		if(!crepls.length&&creplDecl&&sc.getWithTransBody()){ // TODO: needed?
			for(auto d=creplDecl.splitFrom;d&&!crepls.length;d=d.splitFrom){
				creplDecl=d;
				crepls=sc.componentReplacements(creplDecl);
			}
		}
		static if(language==silq){
			Id aliasedConstReadTemp;
			if(sc.lookupAliasedConstReadTemp(idx,aliasedConstReadTemp)){
				auto id=mk!Identifier(idx.loc,aliasedConstReadTemp);
				return expressionSemantic(id,context);
			}
		}
	}
	static if(language==silq)
	if(creplDecl){
		int checked=-1; // (whether the bounds that it checks through slices are guaranteed, see `throughSliceChecks`)
		bool readChecked(){
			if(checked<0){
				Expression[] checks;
				checked=!imprecise&&throughSliceChecks(idx,checks,sc)&&!checks.length;
			}
			return !!checked;
		}
		foreach(i,crepl;crepls){
			static assert(is(typeof(crepl):T*,T));
			if(!crepl.write||crepl.read) continue;
			if(access is idx?!guaranteedSameLocations(crepl.write,idx,idx.loc,sc,inType):!(crepl.original&&guaranteedSameLocations(crepl.original,idx,idx.loc,sc,inType)||guaranteedSameLocations(crepl.write,access,idx.loc,sc,inType)&&readChecked())) continue; // (through slices, the access that is replaced, whose bounds the replacement checks, or one whose bounds are guaranteed: others are errors, as their bounds would not be checked)
			{
				auto rid=getIdFromComponent(crepl.write);
				assert(rid && rid.meaning);
				assert(rid.name==cid.name);
				assert(rid.meaning.isSplitFrom(creplDecl)); // (a nested block that splits the aggregate also updates the earlier access, e.g., `a[0]` for `do{ (a[0],a[2])=(a[2],a[0]); }while …` in a branch in a transformation, see `Scope.nameIndex`)
				replaceIndex=true;
				replaceIndexLoc=i;
				static if(language==silq)
					if(auto trial=sc.getWithTransTrial()) if(crepl.name in trial.liftedComponents) trial.rereadComponents.insert(crepl.name);
				break;
			}
		}
		if(!replaceIndex&&!context.constResult) if(auto crepl=borrowedForTransformation(cid.meaning,idx,sc)){ // (registered for an earlier version of the aggregate, e.g., `x[1]` in `(x[0],y):=(x[0],x[1])`, whose write of `x[0]` derives another version)
			crepls~=crepl;
			replaceIndex=true;
			replaceIndexLoc=crepls.length-1;
		}
		if(!replaceIndex){
			bool captureAggregate=false;
			foreach(vcrepl;sc.versionComponentReplacements(cid.meaning)){ // (e.g., also the components of `x` that an enclosing `with` statement borrows after a write of another component in its body)
				auto version_=vcrepl[0],crepl=vcrepl[1];
				if(crepl.write){
					auto rid=getIdFromComponent(crepl.write);
					assert(rid && rid.meaning);
					auto sameScope=rid.scope_ is cid.scope_;
					if(!sameScope&&rid.scope_&&cid.scope_)
						if(rid.scope_.getFunction()&&rid.scope_.getFunction() is cid.scope_.getFunction())
							sameScope=true;
					if(rid.meaning is version_&&cid.scope_&&!sameScope&&cid.meaning.scope_&&cid.scope_.getFunction() !is cid.meaning.scope_.getFunction()){ // (a closure, which captures the aggregate with the replaced components, which it does not access, see `captureComponentAggregate`)
						if(idx.isSemError()||crepl.write.isSemError()||!disjointFromReplaced(crepl,idx,sc,inType,context.constResult,access is idx?null:access,ranges)){
							closureReplacedComponentError(crepl,version_,idx,cid,sc,inType,access is idx?null:access,imprecise);
							idx.setSemError();
							break;
						}
						cid.constLookup=true;
						captureAggregate=true;
						continue;
					}
					if(rid.meaning is version_ && cid.scope_ && sameScope){
						cid.constLookup=true;
						assert(cid.meaning !is version_||cid.type==rid.type||isArrayLengthView(cid)||isArrayLengthView(rid)); // (a use of an array parameter can view its length, see `arrayLengthView`)
						if(indexReplacementAliasError(crepl,idx,sc,inType,context.constResult,access is idx?null:access,imprecise,ranges)){
							static if(language==silq)
								if(auto trial=sc.getWithTransTrial()) if(crepl.name in trial.liftedComponents)
									if(!crepl.write.type||crepl.write.type.isClassical()||!imprecise&&guaranteedSameLocations(crepl.write,access,idx.loc,sc,inType)) // (a quantum component that may alias is not duplicated instead)
										trial.rereadComponents.insert(crepl.name);
							idx.setSemError();
							break;
						}
						Id hoistedConstReadTemp;
						if(sc.lookupAliasedConstReadTemp(idx,hoistedConstReadTemp)){
							auto id=mk!Identifier(idx.loc,hoistedConstReadTemp);
							return expressionSemantic(id,context);
						}
					}
				}
			}
			if(captureAggregate&&!idx.isSemError()&&context.constResult!=ConstResult.indexed){ // (not of an index or a slice that a lookup accesses, e.g., `x[1]` in `x[1][0]`, which the enclosing lookup captures)
				captureComponentAggregate(cid,sc);
				componentCaptured=true;
			}
		}
	}
	static if(language==silq)
		if(replaceIndex)
			propErr(crepls[replaceIndexLoc].write,idx);
	idx.type=checkIndex(idx.e.type,idx.a,idx,idx.isSemError?null:sc);
	if(!idx.type) idx.setSemError();
	static if(language==silq) if(idx.isClassical_&&idx.type&&(isType(idx)||isQNumeric(idx))) idx.type=getClassicalTy(idx.type); // (e.g., a copy of a classical type `!τ[i]`, see `IndexExp.getClassical`)
	static if(language==silq) if(aggContext.projected&&!context.projected&&!idx.isSemError()) if(auto lookup=unrealizableLookup(idx)) return componentOfLookup(idx,original,lookup,context);
	static if(language==silq) if(componentCaptured) captureComponent(idx,cid,sc,inType);
	static if(language==silq)
	if(replaceIndex){
		assert(cid&&cid.meaning);
		assert(replaceIndexLoc<crepls.length);
		auto unconsumed=context.constResult&&!crepls[replaceIndexLoc].inDefinition&&!sc.canForget(cid.meaning); // TODO: ok?
		if(unconsumed){
			sc.error("replaced component must be consumed",idx.loc);
			sc.note("replaced component is here",crepls[replaceIndexLoc].write.loc);
			idx.setSemError();
		}
		if(!context.constResult){
			crepls[replaceIndexLoc].read=idx; // matched
			if(!sc.getWithTransInverse())
				crepls[replaceIndexLoc].constRead=null;
			setDefLhsByRef(idx);
			assert(cid.byRef);
		}
		auto id=mk!Identifier(idx.loc,crepls[replaceIndexLoc].name);
		if(!context.constResult) id.byRef=true;
		auto r=expressionSemantic(id,context);
		if(unconsumed) r.setSemForceError();
		if(auto rid=cast(Identifier)r) if(auto decl=rid.meaning){ // (e.g., a closure in the right-hand side)
			while(decl.splitFrom) decl=decl.splitFrom;
			auto outer=decl.scope_?decl.scope_.getFunction():null;
			for(auto fd=sc.getFunction();fd&&fd !is outer;fd=fd.scope_?fd.scope_.getFunction():null)
				fd.readsReplacedComponent=true;
		}
		return r;
	}
	if(isEmpty(idx.e.type)){
		idx.type=bottom;
		idx.setSemCompleted();
		return idx;
	}
	static if(language==silq)
	if(!idx.byRef&&!context.constResult&&!idx.implicitDup){
		auto dep=getDependency(idx.e,sc);
		if(auto id=getIdFromIndex(idx))
			if(id.meaning)
				sc.pushUp(dep,dependencyDecl(id,sc)); // (the declaration that `getDependency` tracks, e.g., for a closure that captures a version that a branch splits, the version of the enclosing function, whose dependency is unknown in the closure, as for other captures)
		static bool pathConverts(Expression e){ // (see `expressionSemanticImpl(SliceExp)`)
			for(;;){
				if(auto tae=cast(TypeAnnotationExp)e){
					if(tae.annotationType!=TypeAnnotationType.annotation) return true;
					e=tae.e;
				}else if(auto i=cast(IndexExp)e) e=i.e;
				else if(auto s=cast(SliceExp)e) e=s.e;
				else return false;
			}
		}
		if(auto wsc=sc.typeofOperand?null:sc.getWithTransConsumption()){ // (not in the operand of `typeof`, whose consumptions the analysis only simulates: the borrow would outlive it)
			Expression[] checks;
			auto bid=access is idx?getIdFromIndex(idx):!imprecise&&cid&&!pathConverts(idx)&&throughSliceChecks(idx,checks,sc)?cid:null; // (through slices, the component that it accesses, see `componentThroughSlices`, after checking the bounds of the slices, see `buildIndexReplacements`)
			if(auto id=bid)
				if(id.meaning&&!idx.isSemError&&!sc.getWithTransTrial().copiesComponents(id)){
					if(access !is idx) sc.pushUp(dep,dependencyDecl(id,sc)); // (as for an index, above)
					auto name=freshName();
					wsc.nameIndex(access,name,access is idx?null:idx,checks);
					if(auto trial=sc.getWithTransTrial()) trial.borrow(name,sc,wsc,!dep.isTop);
					auto var=addVar(name,idx.type,idx.loc,sc);
					sc.addDependency(var,getDependency(idx,sc));
					sc.lastUses.definition(var,idx);
					auto tid=mk!Identifier(idx.loc,name);
					tid.meaning=var;
					tid.byRef=true;
					tid.type=tid.typeFromMeaning;
					tid.setSemCompleted();
					return tid;
				}
		}
		if(idx.moved){ // (a moved component is not `dup`ed, see `moveSemantic`)
			sc.error("cannot move component that is not being replaced",idx.loc);
			idx.setSemError();
		}else if(dep.isTop&&(idx.isSemError()||idx.e.isSemError()||idx.a.isSemError())) idx.setSemForceError(); // (already an error)
		else if(dep.isTop&&!(idx.type&&idx.type.isClassical())){ // (a classical component is copied, as a classical variable, e.g., `n:=a[0];` for `a:!ℕ×𝔹`)
			sc.error("cannot consume component of quantum aggregate",idx.loc);
			if(explainAssignedComponent(idx,assignment,sc)) replacesComponent=true;
			else{
				if(auto id=getIdFromComponent(idx)) ComponentRegrouping.explainUnconsumed(id,idx.loc,sc);
				if(!explainConsumedComponent(idx,discardedCall,sc))
					sc.note(format("did you mean to write `dup(%s)`?",imported!"ast.callfailure".stripParens(idx.loc).rep),idx.loc);
			}
			idx.setSemError();
		}else idx.implicitDup=true;
	}
	static if(language==silq)
	if(!idx.byRef&&context.constResult!=ConstResult.indexed&&!idx.isSemError()){
		if(auto baseId=access is idx?getIdFromIndex(idx):getIdFromComponent(access))
			if(baseId.meaning&&baseId.constLookup&&!baseId.meaning.isPinned&&!baseId.meaning.isToplevelDeclaration()&&!baseId.typeofSuppressedCapture)
				sc.recordComponentConstBlock(baseId.meaning,baseId,access);
	}
	idx.setSemCompleted();
	return idx;
}

static if(language==silq)
Expression replacedSliceSemantic(SliceExp sl,ExpSemContext context,Expression access=null,bool imprecise=false,Expression[] ranges=[],bool* componentCaptured=null){ // (a slice of an aggregate whose components are being replaced: the slice that is replaced itself, which the right-hand side reads as the value that it borrows, e.g., `x[1..n]` in `x[1..n]:=f(x[1..n])`, or another one that must not overlap them; see `expressionSemanticImpl(IndexExp)`; `access`: the component that a slice of a slice accesses, see `componentThroughSlices`; `componentCaptured`: a closure accesses it, see `captureComponent`)
	auto sc=context.sc,inType=context.inType;
	auto cid=getIdFromComponent(access?access:sl);
	if(!cid||!cid.meaning) return null;
	if(!sl.byRef&&context.constResult!=ConstResult.indexed) if(auto trial=sc.getWithTransTrial()) trial.accessedComponents~=access?access:sl; // (as for an index, see `expressionSemanticImpl(IndexExp)` and `prepareWithTransReplacements`)
	Expression hoisted(){ // (a copy, see `hoistAliasedConstRead`)
		Id temp;
		if(!sc.lookupAliasedConstReadTemp(sl,temp)) return null;
		auto id=mk!Identifier(sl.loc,temp);
		return expressionSemantic(id,context);
	}
	if(auto r=hoisted()) return r;
	auto creplDecl=cid.meaning;
	auto crepls=sc.componentReplacements(creplDecl);
	if(!crepls.length&&sc.getWithTransBody()){
		for(auto d=creplDecl.splitFrom;d&&!crepls.length;d=d.splitFrom){
			creplDecl=d;
			crepls=sc.componentReplacements(creplDecl);
		}
	}
	int checked=-1; // (as for an index)
	bool readChecked(){
		if(checked<0){
			Expression[] checks;
			checked=!imprecise&&throughSliceChecks(sl,checks,sc)&&!checks.length;
		}
		return !!checked;
	}
	Expression matched(Scope.DeclProp.ComponentReplacement* crepl){
		if(auto trial=sc.getWithTransTrial()) if(crepl.name in trial.liftedComponents) trial.rereadComponents.insert(crepl.name); // (as for an index)
		propErr(crepl.write,sl);
		auto unconsumed=context.constResult&&!crepl.inDefinition&&!sc.canForget(cid.meaning);
		if(unconsumed){
			sc.error("replaced component must be consumed",sl.loc);
			sc.note("replaced component is here",crepl.write.loc);
			sl.setSemError();
		}
		if(!context.constResult){
			crepl.read=sl; // matched
			if(!sc.getWithTransInverse()) crepl.constRead=null;
			setDefLhsByRef(sl);
		}
		auto id=mk!Identifier(sl.loc,crepl.name);
		if(!context.constResult) id.byRef=true;
		auto r=expressionSemantic(id,context);
		if(unconsumed) r.setSemForceError();
		if(auto rid=cast(Identifier)r) if(auto decl=rid.meaning){ // (e.g., a closure in the right-hand side)
			while(decl.splitFrom) decl=decl.splitFrom;
			auto outer=decl.scope_?decl.scope_.getFunction():null;
			for(auto fd=sc.getFunction();fd&&fd !is outer;fd=fd.scope_?fd.scope_.getFunction():null)
				fd.readsReplacedComponent=true;
		}
		return r;
	}
	foreach(i,crepl;crepls){
		if(!crepl.write||crepl.read) continue;
		if(!access?!guaranteedSameLocations(crepl.write,sl,sl.loc,sc,inType):!(crepl.original&&guaranteedSameLocations(crepl.original,sl,sl.loc,sc,inType)||guaranteedSameLocations(crepl.write,access,sl.loc,sc,inType)&&readChecked())) continue; // (through slices, as for an index)
		return matched(crepl);
	}
	if(!context.constResult) if(auto crepl=borrowedForTransformation(cid.meaning,sl,sc)) return matched(crepl); // (as for an index)
	bool captureAggregate=false; // (as for an index)
	foreach(vcrepl;sc.versionComponentReplacements(cid.meaning)){
		auto version_=vcrepl[0],crepl=vcrepl[1];
		if(!crepl.write) continue;
		auto rid=getIdFromComponent(crepl.write);
		assert(rid && rid.meaning);
		auto sameScope=rid.scope_ is cid.scope_;
		if(!sameScope&&rid.scope_&&cid.scope_)
			if(rid.scope_.getFunction()&&rid.scope_.getFunction() is cid.scope_.getFunction())
				sameScope=true;
		if(rid.meaning is version_&&cid.scope_&&!sameScope&&cid.meaning.scope_&&cid.scope_.getFunction() !is cid.meaning.scope_.getFunction()){ // (a closure, as for an index, see `expressionSemanticImpl(IndexExp)`)
			if(context.constResult==ConstResult.indexed) continue; // (the aggregate of an index or of a slice, which is checked as the component that it accesses through this slice instead, as below)
			if(sl.isSemError()||crepl.write.isSemError()||!disjointFromReplaced(crepl,sl,sc,inType,context.constResult,access,ranges)){
				closureReplacedComponentError(crepl,version_,sl,cid,sc,inType,access,imprecise);
				sl.setSemError();
				return sl;
			}
			cid.constLookup=true;
			captureAggregate=true;
			continue;
		}
		if(rid.meaning is version_&&cid.scope_&&sameScope){
			cid.constLookup=true;
			if(context.constResult==ConstResult.indexed) continue; // (the aggregate of an index or of a slice, which is checked as the component that it accesses through this slice instead, e.g., `x[1+0]` for `x[1..3][0]`, see `componentThroughSlices`)
			if(indexReplacementAliasError(crepl,sl,sc,inType,context.constResult,access,imprecise,ranges)){
				if(auto trial=sc.getWithTransTrial()) if(crepl.name in trial.liftedComponents) // (as for an index)
					if(!crepl.write.type||crepl.write.type.isClassical()||!imprecise&&guaranteedSameLocations(crepl.write,access?access:sl,sl.loc,sc,inType))
						trial.rereadComponents.insert(crepl.name);
				sl.setSemError();
				return sl;
			}
			if(auto r=hoisted()) return r;
		}
	}
	if(captureAggregate){
		captureComponentAggregate(cid,sc);
		if(componentCaptured) *componentCaptured=true;
	}
	return null;
}
Expression expressionSemanticImpl(SliceExp sl,ExpSemContext context){
	auto sc=context.sc;
	static if(language==silq){
		sl.componentCapture=null; // (as for an index)
		if(sl.byRef){ // (a slice that a replacement moves out or writes back, see `buildIndexReplacements`)
			if(auto cid=getIdFromComponent(sl)){
				auto meaning=lookupMeaning(cid,Lookup.probingWithCapture,sc,false,null);
				if(meaning) cid.meaning=sc.split(meaning,cid);
			}
		}
		auto component=!context.inType&&!!getIdFromComponent(sl); // (a slice of a variable or of a component of one, which the analysis checks against the components that are being replaced)
		Expression access=sl; // (the component that it accesses, also through slices, e.g., `x[1+0..1+1]` for `x[1..3][0..1]`, see `componentThroughSlices`)
		bool imprecise=false;
		Expression[] ranges;
		if(!component&&!context.inType) if(auto c=componentThroughSlices(sl,&imprecise,&ranges)){ access=c; component=true; }
	}else enum component=false;
	auto aggContext=component?context.nestAggregate(sl.e):context.nestConst;
	sl.e=expressionSemantic(sl.e,aggContext);
	if(!sl.byRef) sl.e=openOperand(sl.e,aggContext);
	propErr(sl.e,sl);
	static if(language==silq) if(!context.inType) holdValue(sl.e,sc);
	auto lloc=sl.l.loc,rloc=sl.r.loc; // (an analyzed bound can be a shared type, e.g., the result of `typeof(x)`)
	sl.l=expressionSemantic(sl.l,context.nestConst);
	sl.l=openOperand(sl.l,context.nestConst);
	propErr(sl.l,sl);
	sl.r=expressionSemantic(sl.r,context.nestConst);
	sl.r=openOperand(sl.r,context.nestConst);
	propErr(sl.r,sl);
	static if(language==silq) if(!context.inType) sl.e=weakenHeld(sl.e,context.nestConst);
	if(sl.isSemError()){
		static if(language==silq) if(component&&(sl.l.isSemError()||sl.r.isSemError())) consumeReplacedComponentsByError(sl,context);
		return sl;
	}
	bool boundsInType(){ // (the type of the slice can mention the bounds only if they do not consume variables)
		foreach(b;only(sl.l,sl.r)) foreach(id;b.freeVars) if(id.meaning&&!id.constLookup&&!id.implicitDup) return false;
		foreach(b;only(sl.l,sl.r)) foreach(id;b.freeVars) if(id.meaning&&id.implicitDup) sc.pinLastUse(id.meaning); // (the duplicated values stay available)
		static if(language==silq) foreach(b;only(sl.l,sl.r)) if(b.subexpressions.any!(x=>!!cast(LetExp)x)) foreach(id;b.freeVars) if(id.meaning&&!id.implicitDup) sc.pinLastUse(id.meaning); // (also the values that a `let` expression of a bound reads, which the type evaluates again: not forgotten at their last uses in the `let` expression, e.g., `j` in `x[j..(let { t:=dup(j); t+=0; } in t+1)]`)
		return true;
	}
	// TODO: quantum slicing (at least when length is known)
	if(!isSubtype(sl.l.type,ℤt(true))){
		sc.error(format("lower bound should be classical integer, not `%s`",sl.l.type),lloc);
		explainNumericType(sc,sl.l,NumericType.ℤt);
		if(!isType(sl.l)) sl.l.setSemForceError();
		sl.setSemError();
	}
	if(!isSubtype(sl.r.type,ℤt(true))){
		sc.error(format("upper bound should be classical integer, not `%s`",sl.r.type),rloc);
		explainNumericType(sc,sl.r,NumericType.ℤt);
		if(!isType(sl.r)) sl.r.setSemForceError();
		sl.setSemError();
	}
	if(sl.isSemError())
		return sl;
	static if(language==silq) bool componentCaptured=false; // (see `captureComponent`)
	static if(language==silq) if(component) if(auto r=replacedSliceSemantic(sl,context,access is sl?null:access,imprecise,ranges,&componentCaptured)) return r; // (also the left-hand side of an assignment, which assigns to the temporary, see `assignExpSemantic`)
	static if(language==silq) scope(exit) if(componentCaptured) captureComponent(sl,getIdFromComponent(access),sc,context.inType); // (once its type is known; also if it is not kept, which leaves the aggregate to the closures)
	auto ety=unfoldTypeVariable(sl.e.type); // (the structure of the value of a type variable)
	auto at=cast(ArrayTy)ety;
	auto vt=cast(VectorTy)ety;
	auto tt=cast(TupleTy)ety;
	if(auto vart=cast(VariadicTy)ety){
		Expression.CopyArgs cargs={ preserveSemantic: true };
		auto tsl=mk!SliceExp(sl.loc,vart.next.copy(cargs),sl.l.copy(cargs),sl.r.copy(cargs));
		auto lv=sl.l.eval(), rv=sl.r.eval();
		if(auto lat=cast(ArrayTy)vart.next.type) tsl.type=lat;
		else if(auto lvt=cast(VectorTy)vart.next.type){
			if(lv.isDeterministic()&&rv.isDeterministic()&&boundsInType()){
				auto se=new NSubExp(rv,lv);
				se.type=nSubType(sl.r.type,sl.l.type);
				se.setSemCompleted();
				tsl.type=vectorTy(lvt.next,se.eval());
			}else tsl.type=arrayTy(lvt.next);
		}else{
			sc.error(format("cannot slice `%s`",sl.e.type),sl.loc);
			sl.setSemError();
			return sl;
		}
		tsl.setSemCompleted();
		sl.type=variadicTy(tsl.eval(),vart.isClassical_);
		return sl;
	}
	auto lval=sl.l.eval(), rval=sl.r.eval();
	auto mlc=lval.asIntegerConstant();
	auto mrc=rval.asIntegerConstant();
	auto next=at?at.next:vt?vt.next:null;
	if(!next&&(!mlc||!mrc)){
		if(tt){
			EqualityContext here; // (the components are at the same point, see `combineTypes`)
			next=combineComponents(tt,bottom,false,&here);
		}
	}
	if(next){
		if(lval.isDeterministic()&&rval.isDeterministic()&&boundsInType()){
			auto se=new NSubExp(rval,lval);
			se.type=nSubType(sl.r.type,sl.l.type);
			assert(!!se.type);
			se.setSemCompleted();
			sl.type=vectorTy(next,se.eval());
		}else{
			sl.type=arrayTy(next);
		}
		import util.maybe:Maybe,just;
		auto mnum=vt?vt.num.asIntegerConstant():tt?just(ℤ(tt.length)):Maybe!ℤ();
		bool runs(){ // (the errors about constants are not reported in code that does not run, as those about other values, e.g., for `x[3..4]` with `x:!ℕ^2` in the branch of `if x.length>3`)
			static if(language==silq) return !unreachable(sc);
			else return true;
		}
		if(mlc&&mlc.get()<0){
			sc.error(format("slice lower bound for type `%s` cannot be negative",sl.e.type),sl.loc);
			sl.setSemError();
		}
		if(mlc&&mrc){
			if(mlc.get()>mrc.get()&&runs()){
				sc.error("slice lower bound exceeds slice upper bound",sl.loc);
				sl.setSemError();
			}
		}else{
			auto gse=new SubExp(rval,lval);
			gse.type=subtractionType(sl.r.type,sl.l.type);
			assert(!!gse.type);
			gse.setSemCompleted();
			if(auto mgse=gse.asIntegerConstant(true)){
				if(mgse.get()<0&&runs()){
					sc.error("slice lower bound exceeds slice upper bound",sl.loc);
					sl.setSemError();
				}
			}else static if(language==silq) if(!context.loweringOfAnalyzed&&factsOrdered(rval,lval,true,sc)&&createsSizes(sl,sc))
				sizeError(sc,format("slice lower bound `%s` exceeds slice upper bound `%s`%s",withoutBrackets(lval),withoutBrackets(rval),knownValuesIn(lval,rval)),sl.loc,sl);
			if(mlc&&mnum){
				if(mlc.get()>mnum.get()&&runs()){
					sc.error(format("slice lower bound for type `%s` exceeds length of %s",sl.e.type,mnum.get()),sl.l.loc);
					sl.setSemError();
				}
			}
			if(mrc&&mrc.get()<0){
				sc.error(format("slice upper bound for type `%s` cannot be negative",sl.e.type),sl.r.loc);
				sl.setSemError();
			}
		}
		if(mrc&&mnum&&mrc.get()>mnum.get()&&runs()){
			sc.error(format("slice upper bound for type `%s` exceeds length of %s",sl.e.type,mnum.get()),sl.r.loc);
			sl.setSemError();
		}
	}else if(tt){
		if(!mlc){
			sc.error(format("slice lower bound for type `%s` should be integer constant",cast(Expression)tt),sl.l.loc);
			sl.setSemError();
		}
		if(!mrc){
			sc.error(format("slice upper bound for type `%s` should be integer constant",cast(Expression)tt),sl.r.loc);
			sl.setSemError();
		}
		if(sl.isSemError())
			return sl;
		auto lc=mlc.get(), rc=mrc.get();
		if(lc<0){
			sc.error(format("slice lower bound for type `%s` cannot be negative",tt),sl.l.loc);
			sl.setSemError();
		}
		if(lc>rc){
			sc.error("slice lower bound exceeds slice upper bound",sl.loc);
			sl.setSemError();
		}
		if(rc>tt.length){
			sc.error(format("slice upper bound for type `%s` exceeds length of %s",tt,tt.length),sl.r.loc);
			sl.setSemError();
		}
		if(!sl.isSemError()){
			sl.type=tt[cast(size_t)lc..cast(size_t)rc];
		}
	}else if(isEmpty(sl.e.type)){
		static if(language==silq) if(sl.byRef){ // (a slice that a replacement moves out or writes back stays a component, as an index of an aggregate of type `⊥`, see `promoteQuantumReadAggregates`)
			sl.type=bottom;
			return sl;
		}
		return sl.e;
	}else{
		sc.error(format("type `%s` is not sliceable",sl.e.type),sl.loc);
		sl.setSemError();
	}
	static if(language==silq)
	if(!sl.byRef&&!context.constResult&&!sl.implicitDup){
		auto dep=getDependency(sl.e,sc);
		if(auto id=getIdFromDefLhs(sl))
			if(id.meaning)
				sc.pushUp(dep,dependencyDecl(id,sc)); // (as for an index)
		static bool pathConverts(Expression e){ // (e.g., `(t as T)[0..2]`, which is not borrowed: its value is copied or consumed, as before; an index is, after naming the converted value, see `prepareWithTransReplacements`)
			for(;;){
				if(auto tae=cast(TypeAnnotationExp)e){
					if(tae.annotationType!=TypeAnnotationType.annotation) return true;
					e=tae.e;
				}else if(auto i=cast(IndexExp)e) e=i.e;
				else if(auto s=cast(SliceExp)e) e=s.e;
				else return false;
			}
		}
		if(auto wsc=sc.typeofOperand?null:sc.getWithTransConsumption()){ // (the transformation of a `with` statement borrows a slice that it consumes, as an index, see `expressionSemanticImpl(IndexExp)` and `prepareWithTransReplacements`)
			Expression[] checks;
			auto bid=access is sl?getIdFromComponent(sl):!imprecise&&!pathConverts(sl)&&throughSliceChecks(sl,checks,sc)?getIdFromComponent(access):null; // (through slices, the slice that it accesses, as for an index)
			if(auto id=bid)
				if(id.meaning&&!sl.isSemError&&!pathConverts(sl.e)&&!sc.getWithTransTrial().copiesComponents(id)){
					auto name=freshName();
					wsc.nameIndex(access,name,access is sl?null:sl,checks);
					if(auto trial=sc.getWithTransTrial()) trial.borrow(name,sc,wsc,!dep.isTop);
					auto var=addVar(name,sl.type,sl.loc,sc);
					sc.addDependency(var,getDependency(sl,sc));
					sc.lastUses.definition(var,sl);
					auto tid=mk!Identifier(sl.loc,name);
					tid.meaning=var;
					tid.byRef=true;
					tid.type=tid.typeFromMeaning;
					tid.setSemCompleted();
					return tid;
				}
		}
		if(sl.moved){ // (see `moveSemantic`)
			sc.error("cannot move slice of aggregate",sl.loc);
			sl.setSemError();
		}else if(dep.isTop&&(sl.isSemError()||sl.e.isSemError()||sl.l.isSemError()||sl.r.isSemError())) sl.setSemForceError(); // (as for an index)
		else if(dep.isTop&&!(sl.type&&sl.type.isClassical())){ // (as for an index)
			sc.error("cannot consume components of quantum aggregate",sl.loc);
			if(auto id=getIdFromComponent(sl)) ComponentRegrouping.explainUnconsumed(id,sl.loc,sc);
			sc.note(format("did you mean to write `dup(%s)`?",imported!"ast.callfailure".stripParens(sl.loc).rep),sl.loc);
			sl.setSemError();
		}else sl.implicitDup=true;
	}
	static if(language==silq)
	if(component&&!sl.byRef&&context.constResult!=ConstResult.indexed&&!sl.isSemError()){
		if(auto baseId=getIdFromComponent(access))
			if(baseId.meaning&&baseId.constLookup&&!baseId.meaning.isPinned&&!baseId.meaning.isToplevelDeclaration()&&!baseId.typeofSuppressedCapture)
				sc.recordComponentConstBlock(baseId.meaning,baseId,access);
	}
	return sl;
}

Expression expressionSemanticImpl(TupleExp tpl,ExpSemContext context){
	foreach(i,ref exp;tpl.e){
		exp=expressionSemantic(exp,context);
		propErr(exp,tpl);
		static if(language==silq) if(!context.inType&&i+1<tpl.e.length) holdValue(exp,context.sc);
	}
	static if(language==silq) if(!context.inType) foreach(ref exp;tpl.e) exp=weakenHeld(exp,context);
	if(!tpl.isSemError()){
		tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
	}
	return tpl;
}

Expression expressionSemanticImpl(VectorExp vec,ExpSemContext context){
	auto sc=context.sc;
	Expression t=bottom; bool tok=true;
	EqualityContext here; // (the entries are at the same point, e.g., `!𝔹^k` for `[vector(k,false),vector(n,true)]` after `k:=n`, not `!𝔹[]`, see `combineTypes`)
	foreach(i,ref exp;vec.e){
		exp=expressionSemantic(exp,context);
		propErr(exp,vec);
		static if(language==silq) if(!context.inType&&i+1<vec.e.length) holdValue(exp,sc);
		auto nt = joinMembers(t, exp.type, &here);
		if(!nt&&tok){
			if(exp.type){
				Expression texp;
				foreach(j,oexp;vec.e[0..i]){
					if(oexp.type&&!joinTypes(oexp.type, exp.type)){
						texp=oexp;
						break;
					}
				}
				if(texp){
					sc.error(format("incompatible types `%s` and `%s` in vector literal",t,exp.type),texp.loc);
					sc.note("incompatible entry",exp.loc);
				}
			}
			vec.setSemError();
			tok=false;
		}else t=nt;
	}
	static if(language==silq) if(!context.inType&&tok){
		bool weakened=false;
		foreach(ref exp;vec.e){
			auto weak=weakenHeld(exp,context);
			if(weak is exp) continue;
			exp=weak;
			weakened=true;
		}
		if(weakened){
			Expression nt=bottom;
			foreach(exp;vec.e) if(nt) nt=exp.type?joinMembers(nt,exp.type,&here):null;
			if(nt) t=nt;
		}
	}
	if(vec.e.length && t){
		if(vec.e[0].type){
			if(isType(t)||isQNumeric(t)) vec.type=vectorTy(t, vec.e.length);
			else vec.setSemError(); // (error recovery: entries whose type is no type, see `unrealizable`, e.g., `[x]` after the failed annotation `x:=vector(2,0:!𝔹):w;` in a `with` body that redefines `w`)
		}
	}else{
		vec.type=vectorTy(bottom, 0);
	}
	return vec;
}

static if(language==silq){
private bool cancelSummands(ref Expression a,ref Expression b){ // (removes the summands that both bounds of a range have, which do not change its length, e.g., `m` and `1` for `n+1..m+2` and `m+n..k+m`)
	static void collect(Expression e,ref Expression[] terms,ref ℤ constant){
		if(auto ae=cast(AddExp)e){ collect(ae.e1,terms,constant); collect(ae.e2,terms,constant); }
		else if(auto c=e.asIntegerConstant(true)) constant+=c.get();
		else terms~=e;
	}
	Expression[][2] terms;
	ℤ[2] constants=[ℤ(0),ℤ(0)];
	collect(a,terms[0],constants[0]);
	collect(b,terms[1],constants[1]);
	auto common=constants[0]<constants[1]?constants[0]:constants[1];
	bool changed=common!=0;
	for(size_t i=0;i<terms[0].length;){
		size_t j=0;
		while(j<terms[1].length&&terms[1][j]!=terms[0][i]) j++;
		if(j==terms[1].length){ i++; continue; }
		terms[0]=terms[0][0..i]~terms[0][i+1..$];
		terms[1]=terms[1][0..j]~terms[1][j+1..$];
		changed=true;
	}
	if(!changed) return false;
	Expression sum(size_t k,Location loc){
		auto constant=constants[k]-common;
		Expression r=null;
		foreach(x;terms[k]) r=r?Arithmetic.analyzedOperation!AddExp(r,x,isSubtype(r.type,ℕt(true))&&isSubtype(x.type,ℕt(true))?ℕt(true):ℤt(true)):x;
		if(r&&constant==0) return r.eval();
		auto c=makeIntConstant(constant,ℕt(true));
		c.loc=loc;
		return r?Arithmetic.analyzedOperation!AddExp(r,c,isSubtype(r.type,ℕt(true))?ℕt(true):ℤt(true)).eval():c;
	}
	Expression[2] r=[sum(0,a.loc),sum(1,b.loc)];
	if(!Arithmetic.integral(r[0],false)||!Arithmetic.integral(r[1],false)) return false;
	a=r[0], b=r[1];
	return true;
}
private Expression endOfRange(ref Expression left,Expression right,Location loc,ExpSemContext context){ // (the end of the range from `left` to `right`, which are not analyzed, or its start if it ends before it starts, unless it is known that it does not, e.g., `if 4≤n then n else 4` for `4..n`)
	import ast.expression:conditionalTy;
	auto sc=context.sc;
	auto l=expressionSemantic(left.copy(),context.nestConst),r=expressionSemantic(right.copy(),context.nestConst);
	if(l.isSemCompleted()) l=l.eval(); // (e.g., the witness for the length of an array that a bound opens)
	if(r.isSemCompleted()) r=r.eval();
	if(!Arithmetic.integral(l)||!Arithmetic.integral(r)||!l.isDeterministic()||!r.isDeterministic()||factsOrdered(l,r,false,sc)||assumesOrderedRanges(sc)) return right;
	auto cancelled=cancelSummands(l,r);
	auto cond=expressionSemantic(mk!LeExp(loc,l,r),context.nestConst);
	if(!cond.isSemCompleted()||hasBinders(cond)) return right;
	noteOpenRange(sc);
	if(cancelled) left=l;
	return conditionalTy(cond,r,l);
}
private bool isOpenRange(Expression e){ return isEndOfRange(e)&&conditionValue((cast(IteExp)e).cond)<0; } // (where the known values and the facts do not decide whether the range ends before it starts)
private bool mentionsOpenRange(Expression e){
	foreach(x;e.subexpressions){
		if(isOpenRange(x)) return true;
		if(auto ut=cast(UnionTy)x) if(mentionsOpenRange(ut.cod)) return true;
	}
	return false;
}
private Expression withOrderedRanges(Expression e){ // (a type or a length `e` for ranges that do not end before they start, e.g., `!ℕ^(n sub 4)` for `!ℕ^((if 4≤n then n else 4) sub 4)`)
	import ast.type:mapChanged,unionTy;
	if(!conditionalTypes||!mentionsOpenRange(e)||e.subexpressions.any!(x=>cast(LambdaExp)x||cast(LetExp)x||cast(FunctionDef)x)) return e;
	if(auto vt=cast(VectorTy)e) return vectorTy(withOrderedRanges(vt.next),withOrderedRanges(vt.num));
	if(auto at=cast(ArrayTy)e) return arrayTy(withOrderedRanges(at.next));
	if(auto tt=cast(TupleTy)e) return mapChanged!withOrderedRanges(tt);
	if(auto ut=cast(UnionTy)e){
		auto cod=withOrderedRanges(ut.cod);
		return cod.hasFreeVar(ut.name)?unionTy(ut.name,ut.dom,cod):cod; // (e.g., `𝔹^3` for `⋃[n:!ℕ]. 𝔹^(if n≤3 then 3 else n)`)
	}
	Expression.CopyArgs args={preserveSemantic: true};
	args.mapExp=(Expression x,ref Expression.CopyArgs args)=>isOpenRange(x)?withOrderedRanges((cast(IteExp)x).then.s[0]):null;
	return e.copy(args).eval();
}
private bool assumesOrderedRanges(Scope sc){
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null) if(fd.orderedRanges) return true;
	return false;
}
private void noteOpenRange(Scope sc){ for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null) fd.openRanges=true; }
private bool orderedRangesNeeded=false; // (since the last statement, see `compareOrderedRanges`)
void compareOrderedRanges(Expression a,Expression b){ // (two different lengths, whose join is an array)
	if(!conditionalTypes||orderedRangesNeeded) return;
	auto oa=withOrderedRanges(a),ob=withOrderedRanges(b);
	if((oa !is a||ob !is b)&&oa==ob) orderedRangesNeeded=true;
}
void assumeOrderedRanges(Scope sc){ // (an error in a function with lengths that depend on whether a range ends before it starts, which may need the relation of the length to the bounds, e.g., `n-1` for `[x[i] for i in 1..n]`: the function is analyzed again, where these lengths assume that no range does, and the code aborts where one does; the errors of the current statement are then suppressed)
	if(refreshPending||definiteError||sc.handler.suppress) return;
	FunctionDef r=null; // (the outermost one: also for the variables that the functions in it capture)
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null){
		if(fd.orderedRanges) return;
		if(fd.openRanges&&fd.errorsBeforeAnalysis>=0&&sc.handler.errorsHere==fd.errorsBeforeAnalysis) r=fd;
	}
	if(!r) return;
	r.orderedRanges=true;
	refreshPending=r;
	sc.handler.suppress++;
}
private bool weakenedByRanges(Expression type){ // (whether the ends of ranges in `type` depend on the witnesses of unions in it: with the assumption that the ranges do not end before they start, it can be more precise, e.g., `𝔹^m` for `⋃[n:!ℕ]. 𝔹^(if n≤m then m else n)`)
	foreach(x;type.subexpressions) if(auto ut=cast(UnionTy)x) foreach(y;ut.cod.subexpressions) if(isEndOfRange(y)&&y.hasFreeVar(ut.name)) return true;
	return false;
}
private Expression coercedToOrdered(Expression e,Expression open,Expression ordered,ExpSemContext context){ // (`e` of type `open` as a value of type `ordered`, see `withOrderedRanges`)
	if(!explicitConversion(e,ordered,TypeAnnotationType.coercion,null)) return null;
	Expression.CopyArgs cargs={preserveMeanings: true};
	auto type=ordered.copy(cargs);
	markTypeCopy(type);
	foreach(x;type.subexpressions) x.loc=e.loc; // (for an error at run time)
	auto r=expressionSemantic(mk!TypeAnnotationExp(e.loc,e,type,TypeAnnotationType.coercion),context);
	if(r.isSemError()) return null;
	if(auto bs=cast(BlockScope)context.sc) foreach(x;open.subexpressions) if(isOpenRange(x)) bs.facts~=conditionFacts((cast(IteExp)x).cond,true); // (for the code after it, as for an assertion)
	return r;
}
private Expression orderedAs(Expression e,ExpSemContext context,scope bool delegate(Expression) converts){ // (where a value `e` only has the type that it needs, for which `converts` holds, if some range does not end before it starts: the value with this type, whose computation aborts otherwise, e.g., `[x[i] for i in 1..n]` as a value of type `!ℕ^(n sub 1)`, or else `null`)
	if(!conditionalTypes||context.inType||!e.type||e.type.isLeafType()||!e.isSemCompleted()||e.isSemError()) return null;
	auto type=rescope(e.type,context.sc),ordered=withOrderedRanges(type);
	return ordered !is type&&converts(ordered)?coercedToOrdered(e,type,ordered,context):null;
}
private IdMapSX!(FunctionDef,FunctionDef) orderedVersions; // (see `orderedVersion`; they are their own versions)
FunctionDef[] orderedFunctions; // (the versions, in the order of their analysis)
FunctionDef orderedVersion(FunctionDef fd,Scope sc){ // (the top-level function `fd`, whose type depends on whether ranges end before they start, analyzed again where none does, see `assumeOrderedRanges`, for uses at `sc`, or `null`)
	if(auto p=orderedVersions.getPtr(fd)) return *p;
	auto source=fd.erpStage==2&&fd.erpOrigBody_?fd.erpOrigBody_:fd.origBody_;
	if(!dependsOnRanges(fd)||!source||!cast(TopScope)fd.scope_||fd.isConstructor) return null;
	auto r=new FunctionDef(fd.name?fd.name.copy():null,fd.params.map!(p=>p.copy()).array,fd.isTuple,fd.rret?fd.rret.copy():null,source.copy());
	r.copyIntrinsicFieldsFrom(fd);
	r.orderedRanges=true;
	r.loc=fd.loc;
	r.scope_=fd.scope_;
	orderedVersions[fd]=orderedVersions[r]=r; // (also for its recursive calls)
	auto held=sc.handler.hold();
	scope(failure) sc.handler.drop(held,true);
	r=cast(FunctionDef)presemantic(r,r.scope_);
	if(r) r=functionDefSemantic(r,r.scope_);
	auto ok=r&&!r.isSemError();
	if(ok){
		sc.handler.release(held);
		orderedFunctions~=r;
	}else{
		sc.handler.drop(held,true);
		orderedVersions[fd]=null;
	}
	return ok?r:null;
}
private bool dependsOnRanges(FunctionDef fd){ return conditionalTypes&&fd.openRanges&&!fd.orderedRanges&&fd.ftype&&fd.sstate!=SemState.started; } // (its type may be more precise with the assumption, see `orderedVersion`)
private bool forReversal=false; // (analyzing the function of a call of `reverse`, or of a call in the left-hand side of a definition)
private bool losesRelations(FunctionDef fd){ return fd.ret&&(fd.weakenedByRanges||weakenedByRanges(fd.ret)); } // (its types are less precise without the assumption that no range ends before it starts, but its reversal needs to compute the lengths of its values)
private Expression orderedResult(Expression e,ExpSemContext context){ // (an analyzed call: where the function that contains it assumes that no range ends before it starts, the type of the result assumes it as well)
	if(context.inType||!e.isSemCompleted()||e.isSemError()||!e.type||e.type.isLeafType()) return e;
	auto type=rescope(e.type,context.sc),ordered=withOrderedRanges(type);
	if(ordered is type) return e;
	if(!assumesOrderedRanges(context.sc)){
		noteOpenRange(context.sc);
		return e;
	}
	auto r=coercedToOrdered(e,type,ordered,context);
	return r?r:e;
}
}
bool hasSimpleLength(ForAggregate aggr){ // (whether `vectorForLength` supports the analyzed range: not, e.g., for `(0..2..n)`, for a step of unknown sign or for `0..n/2`)
	auto range=aggr.isRange;
	if(range&&!range.hasIntegerBounds) return false;
	if(!range||!range.step||!range.leftExclusive&&range.rightExclusive&&(!range.step.type||isSubtype(range.step.type,ℕt(true)))) return true;
	auto step=range.step.asIntegerConstant(true);
	return step&&(step.get()==0||!range.leftExclusive&&range.rightExclusive||range.left.asIntegerConstant(true)&&range.right.asIntegerConstant(true));
}
private bool endsBeforeStart(Expression left,Expression right,Location loc,ExpSemContext context){ // (a range from `left` to `right`, which are not analyzed: by the known values of variables and the facts, a loop over it has no iterations, although the difference is not a natural number, e.g., `4..n` for `n:=3`)
	return guaranteedOrderedValues(right.copy(),left.copy(),true,loc,context.sc,context.inType);
}
static if(language==silq)
bool lengthMayFail(Expression length,Scope sc){ // (`length` contains the length of a vector comprehension over a range that may end before it starts, e.g., `n sub 4` for `[i for i in 4..n]`, which has a value only for `n≥4`, although the vector is empty otherwise)
	for(auto fd=sc.getFunction();fd;fd=fd.scope_?fd.scope_.getFunction():null)
		if(fd.fscope_&&fd.fscope_.uncheckedDifferences.length) foreach(x;length.subexpressions){
			auto d=differenceOperands(x);
			if(d[0]&&fd.fscope_.uncheckedDifferences.any!(u=>u[0]==d[0]&&u[1]==d[1])&&!factsOrdered(d[1],d[0],false,sc)) return true;
		}
	return false;
}
Expression vectorForLength(VectorForExp vfe,ExpSemContext context){
	auto sc=context.sc;
	Expression error(){
		vfe.setSemError();
		return null;
	}
	if(auto range=vfe.fe.aggr.isRange){
		Expression len;
		Expression none(){
			auto r=LiteralExp.makeInteger(0);
			r.loc=range.loc;
			return expressionSemantic(r,context.nestConst);
		}
		auto cleft=range.left.asIntegerConstant(true);
		auto cright=range.right.asIntegerConstant(true);
		import util.maybe:just;
		auto cstep=range.step?range.step.asIntegerConstant(true):just(ℤ(1));
		if(cleft&&cright&&cstep&&cstep.get()!=0){
			// constant range: compute the length directly, consistently with `for` loop iteration
			auto lz=cleft.get(),rz=cright.get(),sz=cstep.get();
			ℤ mz=range.leftExclusive==range.rightExclusive?floordiv(lz+rz,ℤ(2)):range.leftExclusive?rz:lz;
			auto adj=floormod(mz-lz,sz);
			if(range.leftExclusive&&adj==0) adj=sz;
			lz+=adj;
			ℤ count=0;
			if(sz>0){
				auto last=range.rightExclusive?rz-1:rz;
				if(last>=lz) count=(last-lz)/sz+1;
			}else{
				auto last=range.rightExclusive?rz+1:rz;
				if(last<=lz) count=(lz-last)/(-sz)+1;
			}
			len=LiteralExp.makeInteger(count);
			len.loc=range.loc;
			return expressionSemantic(len,context.nestConst);
		}
		auto left=range.left.copy();
		auto right=range.right.copy();
		foreach(e;only(left,right)) foreach(x;e.subexpressions) if(auto oe=cast(OpenExp)x) oe.declares=false; // (the bounds of the range declare the witnesses, e.g., of `w` for `[i for i in 0..w.length+1]` with `w:⋃[n:!ℕ]. 𝔹^(n+1)`)
		if(range.step){
			auto step=range.step.copy();
			auto sval=range.step.asIntegerConstant(true);
			if(sval&&sval.get()<0){
				step=LiteralExp.makeInteger(-sval.get());
				step.loc=range.step.loc;
				swap(left,right);
			}
			if(endsBeforeStart(left,right,range.loc,context)) return none();
			static if(language==silq) right=endOfRange(left,right,range.loc,context);
			auto diff=mk!NSubExp(range.loc,right,left);
			auto one=LiteralExp.makeInteger(1);
			one.loc=range.step.loc;
			auto sm1=mk!NSubExp(range.step.loc,step.copy(),one);
			auto num=mk!AddExp(range.loc,diff,sm1);
			len=new IDivExp(num,step);
			len.loc=range.loc;
		}else{
			auto one=LiteralExp.makeInteger(1);
			one.loc=range.loc;
			if(!range.rightExclusive){
				auto nright=mk!AddExp(range.right.loc,right,one.copy());
				right=nright;
			}
			if(range.leftExclusive){
				auto nleft=mk!AddExp(range.left.loc,left,one.copy());
				left=nleft;
			}
			if(endsBeforeStart(left,right,range.loc,context)) return none();
			static if(language==silq) right=endOfRange(left,right,range.loc,context);
			len=new NSubExp(right,left);
			len.loc=range.loc;
		}
		len=expressionSemantic(len,context.nestConst);
		if(len.isSemError()) return error();
		if(len.type&&!isSubtype(len.type,ℕt(true))){
			auto conv=mk!TypeAnnotationExp(len.loc,len,ℕt(true),TypeAnnotationType.coercion);
			len=expressionSemantic(conv,context.nestConst);
			if(len.isSemError()){
				sc.note("range does not determine a vector length of type `!ℕ`",range.loc);
				return error();
			}
		}
		static if(language==silq) if(auto fd=sc.getFunction()) foreach(x;len.subexpressions){
			auto d=differenceOperands(x);
			if(d[0]&&!factsOrdered(d[1],d[0],false,sc)) fd.fscope_.uncheckedDifferences~=d;
		}
		return len;
	}else if(auto cnt=vfe.fe.aggr.isContainer()){
		auto cntType=cnt.e.type;
		if(!cntType) return error();
		if(auto vt=cast(VectorTy)cntType)
			return vt.num;
		if(auto tt=cast(TupleTy)cntType){
			auto len=LiteralExp.makeInteger(tt.length);
			len.loc=cnt.loc;
			return expressionSemantic(len,context.nestConst);
		}
		if(cast(ArrayTy)cntType)
			return null; // array of unknown length
		sc.error(format("cannot iterate over value of type `%s` in vector comprehension",cntType),cnt.loc);
		return error();
	}else{
		sc.error("aggregate not yet supported in vector comprehension",vfe.fe.aggr.loc);
		return error();
	}
}

FunctionDef vectorForFunction(VectorForExp vfe,Expression elemTy,ExpSemContext context,Expression resultTy=null){ // (`resultTy`: a type for the elements of the result)
	auto sc=context.sc;
	Identifier pname;
	Expression[] stmts;
	if(vfe.fe.var&&!vfe.fe.pattern){
		pname=vfe.fe.var.copy();
	}else{
		pname=new Identifier(freshName());
		pname.loc=vfe.fe.pattern?vfe.fe.pattern.loc:vfe.loc;
		assert(!!vfe.fe.pattern);
		auto pnameUse=pname.copy();
		pnameUse.moved=true;
		auto pde=mk!DefineExp(vfe.fe.pattern.loc,vfe.fe.pattern.copy(),pnameUse);
		stmts~=pde;
	}
	auto param=mk!Parameter(pname.loc,false,pname,elemTy);
	auto bodyExp=vfe.fe.bdy.s[0].copy();
	if(resultTy) bodyExp=mk!TypeAnnotationExp(bodyExp.loc,bodyExp,resultTy,TypeAnnotationType.annotation);
	auto ret=mk!ReturnExp(bodyExp.loc,bodyExp);
	stmts~=ret;
	auto fbdy=mk!CompoundExp(vfe.fe.bdy.loc,stmts);
	auto fd=new FunctionDef(null,[param],false,null,fbdy);
	fd.annotation=pure_;
	fd.inferAnnotation=true;
	fd.loc=vfe.loc;
	fd.elementOf=vfe;
	auto le=mk!LambdaExp(vfe.loc,fd);
	auto lcontext=context.nestConsumed;
	lcontext.inConst=InConst.yes; // (the uses of the variables that the function captures end at the vector comprehension, which evaluates it, rather than at the function, whose value it does not keep: e.g., a `let` for the forgets after their last uses goes around the comprehension, see `LastUses.constUse`, as the function itself is not part of the program)
	auto fle=expressionSemantic(le,lcontext);
	propErr(fle,vfe);
	auto nle=cast(LambdaExp)fle;
	assert(nle||fle.isSemError(),text(fle));
	if(!nle) return null;
	return nle.fd;
}

Expression comprehensionLoops(VectorForExp vfe,ExpSemContext context){ // (the `let` expression that a vector comprehension with filters or with several `for`s stands for, e.g., `let{ r:=[]; for i in 0..n{ if i%2=0{ r~=[i]; } } } in r` for `[i for i in 0..n if i%2=0]`, also one whose length `vectorForLength` does not know, see `hasSimpleLength`)
	auto loc=vfe.loc;
	auto loop=vfe.fe.copy();
	if(!vfe.clauses&&!vfe.asLoops) loop.aggr=vfe.fe.aggr; // (already analyzed)
	renameBinders(loop,vfe.clauses,context.sc);
	auto block=VectorForExp.innermost(loop,vfe.clauses);
	foreach(x;VectorForExp.clauseStatements(loop,vfe.clauses)) if(auto fe=cast(ForExp)x) fe.comprehension=true;
	auto element=block.s[0];
	auto name=freshName();
	block.s=[mk!CatAssignExp(element.loc,mk!Identifier(loc,name),mk!VectorExp(element.loc,[element]))];
	auto init=mk!DefineExp(loc,mk!Identifier(loc,name),mk!VectorExp(loc,(Expression[]).init));
	auto le=mk!LetExp(loc,mk!CompoundExp(loc,[cast(Expression)init,loop]),mk!Identifier(loc,name));
	le.comprehension=vfe;
	return expressionSemantic(le,context);
}

private bool onlyReads(Expression e){ // (an expression that is not analyzed yet and that consumes no variables, e.g., `n+x.length`)
	if(auto be=cast(ABinaryExp)e) return !cast(CatExp)e&&onlyReads(be.e1)&&onlyReads(be.e2);
	if(auto ue=cast(AUnaryExp)e) return onlyReads(ue.e);
	if(auto fe=cast(FieldExp)e) return onlyReads(fe.e);
	if(auto idx=cast(IndexExp)e) return onlyReads(idx.e)&&onlyReads(idx.a);
	return cast(Identifier)e||cast(LiteralExp)e;
}
private bool inLength(Expression bound){ // (whether the length of a vector comprehension can mention a bound of its range, where the copies have the same value: not, e.g., `move(n)` or `measure(q)`)
	if(!bound.isDeterministic()) return false;
	foreach(id;bound.freeVars) if(id.meaning&&!id.constLookup&&!id.implicitDup) return false;
	return true;
}
Expression expressionSemanticImpl(VectorForExp vfe,ExpSemContext context){
	auto sc=context.sc;
	assert(!!vfe.fe);
	if(vfe.clauses||vfe.asLoops) return comprehensionLoops(vfe,context);
	static if(language==silq){
		static Expression[] bounds(ForAggregate aggr){
			auto range=aggr.isRange;
			return !range?[]:range.step?[range.left,range.step,range.right]:[range.left,range.right];
		}
		auto trial=!bounds(vfe.fe.aggr).all!onlyReads; // (the loops analyze the bounds in their own scope, see `comprehensionLoops`)
		ForAggregate aggregate;
		Scope.ScopeState state;
		if(trial){
			aggregate=vfe.fe.aggr.copy(Expression.CopyArgs());
			state=sc.getStateSnapshot(true);
		}
	}
	vfe.fe.aggr=forAggregateSemantic(vfe.fe.aggr,context,vfe.fe);
	propErr(vfe.fe,vfe);
	if(vfe.isSemError()){
		if(vfe.fe.bdy&&vfe.fe.bdy.s.length) vectorForFunction(vfe,bottom,context); // (error recovery: the body consumes what it moves, e.g., `a` for `[move(a)+i for i in [tqx(0)..2)]`, as for a `for` loop over an erroneous range, see `replaceErroneousContainer`)
		return vfe;
	}
	static if(language==silq) if(trial&&!(hasSimpleLength(vfe.fe.aggr)&&bounds(vfe.fe.aggr).all!inLength)){
		sc.restoreStateSnapshot(state,forWithTransTrial:true);
		vfe.fe.aggr=aggregate;
		return comprehensionLoops(vfe,context);
	}
	if(!hasSimpleLength(vfe.fe.aggr)) return comprehensionLoops(vfe,context);
	vfe.len=vectorForLength(vfe,context);
	static if(language==silq) if(trial) foreach(b;bounds(vfe.fe.aggr)){
		auto binds=b.subexpressions.any!(x=>!!cast(LetExp)x);
		foreach(id;b.freeVars) if(id.meaning&&(id.implicitDup||binds)) sc.pinLastUse(id.meaning);
	} // (the last uses are in copies, which the length can lose, e.g., `f(n)` in `(f(n)+2) sub f(n)`: the values stay available, as for the bounds of a slice)
	if(vfe.isSemError()) return vfe;
	auto elemTy=vfe.fe.aggr.elementType();
	if(!elemTy){
		if(auto cnt=vfe.fe.aggr.isContainer())
			sc.error(format("cannot iterate over value of type `%s` in vector comprehension",cnt.e.type),cnt.loc);
		else sc.error("cannot determine element type of vector comprehension aggregate",vfe.fe.aggr.loc);
		vfe.setSemError();
		return vfe;
	}
	vfe.fd=vectorForFunction(vfe,elemTy,context);
	if(vfe.isSemError()||!vfe.fd) return vfe;
	auto ft=cast(FunTy)typeForDecl(vfe.fd);
	if(!ft){
		vfe.setSemError();
		return vfe;
	}
	if(ft.captureAnnotation>CaptureAnnotation.const_){
		sc.error("body of vector comprehension cannot consume variables other than the element variable",vfe.fe.bdy.s[0].loc);
		vfe.setSemError();
		return vfe;
	}
	if(ft.cod.hasAnyFreeVar(ft.names)){ // (a supertype that does not mention the element variable, e.g., `!ℕ[]` for `!ℕ^i` in `[[j for j in 0..i] for i in 0..n]`)
		import ast.type:eliminateNames;
		if(auto type=eliminateNames(ft.cod,ft.names)) if(auto fd=vectorForFunction(vfe,elemTy,context,type)) if(auto nft=cast(FunTy)typeForDecl(fd)){
			vfe.fd=fd;
			ft=nft;
		}
		if(vfe.isSemError()) return vfe;
	}
	if(ft.cod.hasAnyFreeVar(ft.names)){
		sc.error("element type of vector comprehension cannot depend on the element variable",vfe.fe.bdy.s[0].loc);
		vfe.setSemError();
		return vfe;
	}
	Annotation restriction;
	if(!satisfyRestriction(sc,ft.annotation,restriction,vfe)){
		auto cause=sc.restrictionCause(restriction);
		auto action=ft.annotation==Annotation.none?"evaluate vector comprehension":format("evaluate `%s` vector comprehension",annotationToString(ft.annotation));
		sc.error(restrictionViolation(cause,restriction,"vector comprehension",action),vfe.loc);
		explainRestriction(sc,cause,restriction);
		explainAnnotation(sc,vfe.fd,"vector comprehension",restriction);
		vfe.setSemError();
		return vfe;
	}
	if(vfe.len) vfe.len=vfe.len.eval();
	vfe.type=vfe.len?vectorTy(ft.cod,vfe.len):arrayTy(ft.cod);
	static if(language==silq)
	if(astopt.removeLoops){
		vfe.lowered=getLowering(vfe,context);
		if(vfe.lowered) propErr(vfe.lowered,vfe);
	}
	return vfe;
}

Expression expressionSemanticImpl(TypeAnnotationExp tae,ExpSemContext context){
	auto sc=context.sc;
	static if(language==psi){ // (the last uses within `tae.e` are recorded with `tae`, as the annotation may determine the type of `tae.e`, e.g., for `sampleFrom`)
		auto econtext=context;
		econtext.inConst=InConst.yes;
		tae.e=expressionSemantic(tae.e,econtext);
	}else tae.e=expressionSemantic(tae.e,context);
	propErr(tae.e,tae);
	if(tae.e.type){
		if(auto r=resolveWildcards(tae.t,tae.e.type)){
			if(!tae.unresolvedT) tae.unresolvedT=tae.t; // preserve for adjoints
			tae.t=r;
		}
	}else if(tae.e.isSemError()){ // (error recovery: the wildcards are not determined, e.g., `_` in `(0,tqx) coerce _×!ℤstar[n]`)
		void markWildcards(Expression e){
			if(auto we=cast(WildcardExp)e) we.setSemError();
			else foreach(c;e.components) markWildcards(c);
		}
		markWildcards(tae.t);
	}
	tae.t = expressionSemantic(tae.t, context.nestType());
	if(sharedUnrealizable(tae.t)){ // (reported where the expression of that type is analyzed, see `sharedUnrealizable`)
		tae.setSemError();
		return tae;
	}
	tae.type = typeSemantic(tae.t, sc);
	static if(language==silq) if(tae.type&&!tae.t.isSemError()) sc.pinMentions(tae.type); // (the conversion reads the variables that the type mentions, after it evaluates the annotation)
	propErr(tae.t,tae);
	if(tae.isSemError())
		return tae;
	if(!tae.type) assert(tae.isSemError());
	static if(language==silq) if(tae.checksWidth&&!context.inType){
		if(tae.e.type==tae.type) return tae.e;
		auto converted=withWidth(tae.e,tae.type,context);
		if(converted !is tae.e) return converted;
	}
	switch(isBuiltInCall(cast(CallExp)tae.e)){
		static if(language==psi){
			case BuiltIn.sampleFrom: // (the type annotation determines the type of the result)
				tae.e.type=tae.type;
				break;
			case BuiltIn.readCSV:
				if(tae.type==arrayTy(arrayTy(ℝ(true))))
					tae.e.type=tae.type;
				break;
		}
		default: break;
	}
	static if(language==silq){
		if(tae.annotationType==TypeAnnotationType.conversion&&!isConstLookup(tae,context)){
			if(isNumericTy(tae.e.type)==NumericType.Bool&&!tae.e.type.isClassical()){
				if(auto toInt=isFixedIntTy(tae.type)){
					if(!isNonzero(toInt.bits,true)){
						sc.error(format("cannot convert from type `%s` to `%s`: the conversion consumes its operand, but the width is not statically known to be nonzero",tae.e.type,tae.type),tae.loc);
						sc.note("enclose the conversion with `dup` or use `coerce`",tae.loc);
						tae.setSemError();
						return tae;
					}
				}
			}
		}
	}
	static if(language==silq) if(tae.annotationType==TypeAnnotationType.coercion&&tae.type&&!tae.isSemError()){
		if(auto v=classicalIntConstant(tae.e))
			if(isNumericTy(tae.type)==NumericType.ℕt&&!fitToType(v.get,tae.type)&&!contradicted(sc))
				specificityErrorOrDefer(sc,format("coercion of `%s` to `%s` always fails",v.get,tae.type),tae.loc,tae);
	}
	auto stated=statedType(tae.e);
	static if(language==silq) if(!context.inType&&!explicitConversion(tae.e,tae.type,tae.annotationType,stated)){ // (an array whose length is known here, as for arguments, see `coerceArguments`, e.g., `y as uint[n]` after `n:=y.length`)
		auto vt=cast(VectorTy)tae.type;
		auto it=isFixedIntTy(tae.type);
		if(auto c=vt||it?coercedToLength(tae.e,vt?vt.num:it.bits,context):null){
			auto cstated=statedType(c);
			if(explicitConversion(c,tae.type,tae.annotationType,cstated)) tae.e=c, stated=cstated;
		}
	}
	static if(language==silq) if(!context.inType&&!explicitConversion(tae.e,tae.type,tae.annotationType,stated))
		if(auto e=orderedAs(tae.e,context,(Expression type)=>!!typeExplicitConversion(type,tae.type,tae.annotationType))) tae.e=e, stated=statedType(e);
	if(!explicitConversion(tae.e,tae.type,tae.annotationType,stated)){
		final switch(tae.annotationType){
			case TypeAnnotationType.annotation:
				sc.error(format("type is `%s`, not `%s`",tae.e.type,tae.type),tae.loc);
				if(explainChangedCaptures(tae.e,sc)){}
				else if(explainAnnotationMismatch(tae,sc)){}
				else if(explicitConversion(tae.e,tae.type,TypeAnnotationType.conversion,stated))
					sc.note(format("explicit conversion possible, use `%s as %s`",tae.e,tae.type),tae.loc);
				else if(explicitConversion(tae.e,tae.type,TypeAnnotationType.coercion,stated))
					sc.note(format("(unsafe type coercion possible)"),tae.loc);
				break;
			case TypeAnnotationType.conversion:
				sc.error(format("cannot convert from type `%s` to `%s`",tae.e.type,tae.type),tae.loc);
				if(!explainChangedCaptures(tae.e,sc)) explainNumericType(sc,tae.e,integralKind(tae.type));
				if(explicitConversion(tae.e,tae.type,TypeAnnotationType.coercion,stated))
					sc.note(format("(unsafe type coercion possible)"),tae.loc);
				break;
			case TypeAnnotationType.coercion:
				sc.error(format("cannot coerce type `%s` to `%s`",tae.e.type,tae.type),tae.loc);
				break;
			case TypeAnnotationType.punning:
				sc.error(format("punning type `%s` to `%s` not supported",tae.e.type,tae.type),tae.loc);
				break;
		}
		explainOpaqueTypeVariables(sc,tae.e.type,tae.type);
		explainConditions(sc,tae.loc,tae.e.type,tae.type);
		tae.setSemError();
	}
	return tae;
}
private Expression knownType(Expression type,Scope sc){ return conditionalTypes?withKnownConditions(rescope(type,sc)):type; } // (as at `sc`, for messages, see `ast.expression.conditionalType`)
void explainConditions(Scope sc,Location loc,Expression[] types...){ // (a condition that one of `types` depends on, if neither the known values nor the facts at `sc` decide it, see `ast.expression.conditionalType`)
	if(conditionalTypes) foreach(type;types) if(type&&type.isSemCompleted()) foreach(x;unfoldTypeVariables(rescope(type,sc)).subexpressions) if(auto ite=conditionalType(x)) if(conditionValue(ite.cond,sc)<0){
		sc.note(format("it is not known here whether `%s` holds",ite.cond),loc);
		return;
	}
}
void explainOpaqueTypeVariables(Scope sc,Expression[] types...){ // (the uses of type variables that do not look through them, see `typeVariableValueUnavailable` and `definitionValue`)
	SetX!Declaration done;
	foreach(type;types) if(type) foreach(id;type.freeIdentifiers){
		if(!id.meaning||id.meaning in done) continue;
		if(!id.opaqueTypeVariable){
			if(auto value=definitionValue(id.meaning,true,false)) if(!value.isDeterministic()){
				done.insert(id.meaning);
				sc.note(format("the value `%s` of `%s` is not deterministic",value,id.name),id.loc);
			}
			continue;
		}
		done.insert(id.meaning);
		auto value=typeVariableDependency(id.meaning);
		if(!value) continue;
		foreach(fv;value.freeIdentifiers){
			if(!fv.meaning||!unavailableAt(fv.meaning,id.scope_?id.scope_:sc)) continue;
			sc.note(format("the value `%s` of `%s` mentions `%s`, which is no longer available here",value,id.name,fv.name),id.loc);
			break;
		}
	}
}

Expression arithmeticType(bool preserveBool,bool preserveZstar=false)(Expression t1, Expression t2){
	if((isNumericTy(t1)||isEmpty(t1))&&(isNumericTy(t2)||isEmpty(t2))){
		auto r=joinTypes(t1,t2);
		if((isEmpty(t1)||isEmpty(t2))&&isSubtype(r,ℤt(false))) return bottom; // 1+(_:⊥) may become 1+(0:int[n])
		static if(!preserveBool){
			if(r==Bool(true)) return ℕt(true);
			if(r==Bool(false)) return ℕt(false);
		}
		return r;
	}
	auto int1 = isFixedIntTy(t1);
	auto int2 = isFixedIntTy(t2);
	if(int1 || int2){
		if(int1 && int1.isSigned && isSubtype(t2,ℤt(false))) return t2.isClassical()?t1:t1.getQuantum();
		if(int2 && int2.isSigned && isSubtype(t1,ℤt(false))) return t1.isClassical()?t2:t2.getQuantum();
		if(int1 && !int1.isSigned && isSubtype(t2,ℤt(false))) return t2.isClassical()?t1:t1.getQuantum();
		if(int2 && !int2.isSigned && isSubtype(t1,ℤt(false))) return t1.isClassical()?t2:t2.getQuantum();
		return joinTypes(t1,t2);
	}
	auto zmod1 = isℤmodTy(t1);
	auto zmod2 = isℤmodTy(t2);
	if(zmod1 || zmod2){
		if(zmod1 && isSubtype(t2,ℤt(false))){
			return getℤmodTy(zmod1.N,false,zmod1.isClassical&&t2.isClassical(),t1.loc,preludeTyScope(t1));
		}
		if(zmod2 && isSubtype(t1,ℤt(false))){
			return getℤmodTy(zmod2.N,false,t1.isClassical()&&zmod2.isClassical,t2.loc,preludeTyScope(t2));
		}
		if(auto r=joinTypes(t1,t2)){
			static if(!preserveZstar){
				if(auto zmod3=isℤmodTy(r)){
					return getℤmodTy(zmod3.N,false,r.isClassical,t2.loc,preludeTyScope(r));
				}
			}
			return r;
		}
	}
	return null;
}
Expression subtractionType(Expression t1, Expression t2){
	auto r=arithmeticType!false(t1,t2);
	if(!r) return null;
	return r==ℕt(true)?ℤt(true):r==ℕt(false)?ℤt(false):r;
}
Expression divisionType(Expression t1, Expression t2){
	auto r=arithmeticType!false(t1,t2);
	if(!r) return null;
	if(isFixedIntTy(r)) return null; // TODO: add a special operator for float and rat?
	if(isℤmodTy(r)){
		if(auto zmod2=isℤmodTy(t2)){
			if(zmod2.isStar){
				if(isℤmodTy(t1)){
					return zmod2.isClassical?t1:t1.getQuantum();
				}
				if(isSubtype(t1,ℤt(false))){
					return getℤmodTy(zmod2.N,false,t1.isClassical()&&zmod2.isClassical,t2.loc,preludeTyScope(t2));
				}
			}
		}
		return null;
	}
	return util.among(r,Bool(true),ℕt(true),ℤt(true))?ℚt(true):
		util.among(r,Bool(false),ℕt(false),ℤt(false))?ℚt(false):r;
}
Expression iDivType(Expression t1, Expression t2){
	auto r=arithmeticType!true(t1,t2);
	if(!r) return null;
	if((isEmpty(t1)||isEmpty(t2))&&!isFixedIntTy(r)) return bottom;
	auto isFixed1=isFixedIntTy(t1), num1=isNumericTy(t1);
	auto isFixed2=isFixedIntTy(t2), num2=isNumericTy(t2);
	if(isFixed1&&num2&&!isSubtype(t2,ℤt(false))) return null; // TODO: int/uint div ℚ/ℝ seems useful
	if(isFixed2&&num1&&!isSubtype(t1,ℤt(false))) return null; // TODO?
	auto isSigned1=isFixed1&&isFixed1.isSigned||num1&&!isSubtype(t1,ℕt(t1.isClassical()));
	auto isSigned2=isFixed2&&isFixed2.isSigned||num2&&!isSubtype(t2,ℕt(t2.isClassical()));
	if(isFixed2&&isSigned1&&!isSigned2) return null;
	if(isFixedIntTy(r)) return r;
	if(isFixed1||isFixed2) return null;
	if(!num1 || !num2) return null;
	if(num1 == NumericType.ℂ || num2 == NumericType.ℂ) return null;
	bool classical = t1.isClassical() && t2.isClassical();
	return numericTy(min(max(num1, num2), NumericType.ℤt), classical);
}
Expression nSubType(Expression t1, Expression t2){
	if(!isEmpty(t1)&&!isEmpty(t2)){
		if(isSubtype(t1,Bool(false))&&isSubtype(t2,ℕt(false)))
			return Bool(t1.isClassical()&&t2.isClassical());
	}
	auto r=arithmeticType!true(t1,t2);
	if(!r) return null;
	if(auto fi=isFixedIntTy(r)){
		if(!fi.isSigned) return r;
		return getFixedIntTy(fi.bits,false,fi.isClassical,r.loc,preludeTyScope(r));
	}
	if(isSubtype(r,ℕt(false))) return r;
	if(isSubtype(r,ℤt(false))) return ℕt(r.isClassical());
	return null;
}
Expression moduloType(Expression t1, Expression t2){
	if(!isEmpty(t1)&&!isEmpty(t2)){
		if(isSubtype(t1,Bool(false))&&isSubtype(t2,ℕt(true)))
			return Bool(t1.isClassical()&&t2.isClassical());
		if(isSubtype(t1,ℤt(true))&&isSubtype(t2,Bool(false)))
			return Bool(t1.isClassical()&&t2.isClassical());
	}
	auto r=arithmeticType!true(t1,t2);
	if(!r||isNumericTy(r)==NumericType.ℂ) return null; // (complex numbers have no order)
	auto isFixed1=isFixedIntTy(t1), isNumeric1=isNumericTy(t1);
	auto isFixed2=isFixedIntTy(t2), isNumeric2=isNumericTy(t2);
	auto isSigned1=isFixed1&&isFixed1.isSigned||isNumeric1&&!isSubtype(t1,ℕt(t1.isClassical()));
	auto isSigned2=isFixed2&&isFixed2.isSigned||isNumeric2&&!isSubtype(t2,ℕt(t2.isClassical()));
	if(isFixed1&&!isSigned1&&isSigned2) return null;
	if(isSubtype(t1,ℤt(true))&&isSubtype(t2,ℕt(false)))
		return t2;
	if(isℤmodTy(r)) return null;
	return r;
}
Expression powerType(Expression t1, Expression t2){
	bool classical=t1.isClassical()&&t2.isClassical();
	auto num1 = isNumericTy(t1);
	auto num2 = isNumericTy(t2);
	if(!(num1||isEmpty(t1))||!(num2||isEmpty(t2))){
		if(auto zmod1=isℤmodTy(t1)){
			if(zmod1.isStar&&zmod1.isClassical){
				if(num2==NumericType.Bool||util.among(num2,NumericType.ℕt,NumericType.ℤt)&&t2.isClassical()||isEmpty(t2)){ // (also `⊥`, e.g., the variable of a loop over an erroneous container, see `replaceErroneousContainer`)
					return t2.isClassical()?t1:t1.getQuantum();
				}
				if(auto fty=isFixedIntTy(t2)) {
					return fty.isClassical?t1:t1.getQuantum();
				}
			}
		}
		return null;
	}
	if(isEmpty(t1)||isEmpty(t2)) return bottom; // (e.g., `2^i` for the variable `i` of a loop over an erroneous range, see `replaceErroneousContainer`)
	if(num1 == NumericType.Bool && num2 && num2 <= NumericType.ℕt) return Bool(classical);
	if(num1 == NumericType.ℕt && num2 && num2 <= NumericType.ℕt) return ℕt(classical);
	if(num1 == NumericType.ℤt && num2 && num2 <= NumericType.ℕt) return ℤt(classical);
	if(num1 == NumericType.ℂ){
		if(num2 > NumericType.ℤt) return null;
		return ℂ(classical);
	}
	if(num2 == NumericType.ℂ) return null; // (as for a complex base, see `cpow`)
	if(num1 && num2 && num1 <= NumericType.ℚt && num2 <= NumericType.ℤt) return ℚt(classical);
	return ℝ(classical); // TODO: good?
}
Expression plusType(Expression t){
	if(isEmpty(t)) return t;
	if(isNumericTy(t)) return t;
	if(isFixedIntTy(t)) return t;
	if(isℤmodTy(t)) return t;
	return null;
}
Expression minusType(Expression t){
	if(isEmpty(t)) return t;
	if(auto num = isNumericTy(t)){
		return numericTy(max(num, NumericType.ℤt), t.isClassical());
	}
	if(isFixedIntTy(t)) return t;
	if(isℤmodTy(t)) return t;
	return null;
}
Expression bitNotType(Expression t){
	if(isEmpty(t)) return t;
	if(auto num = isNumericTy(t)){
		if(num > NumericType.ℤt) return null; // (only integers have bits, as for `bitwiseType`)
		// Bitwise complement uses the signed integer embedding even for 0 and 1.
		if(num == NumericType.Bool || num == NumericType.ℕt) num = NumericType.ℤt;
		return numericTy(num, t.isClassical());
	}
	if(isFixedIntTy(t)) return t;
	return null;
}
Expression notType(Expression t){
	if(isEmpty(t)) return t;
	auto num = isNumericTy(t);
	if(num == NumericType.Bool) return t;
	return null;
}

Expression logicType(Expression t1,Expression t2){
	auto num1 = isNumericTy(t1);
	auto num2 = isNumericTy(t2);
	if(!(num1 == NumericType.Bool || isEmpty(t1))) return null;
	if(!(num2 == NumericType.Bool || isEmpty(t2))) return null;
	return Bool(t1.isClassical() && t2.isClassical());
}

Expression bitwiseType(Expression t1,Expression t2){
	auto r=arithmeticType!true(t1,t2);
	if(!r || isEmpty(r)) return r;
	if(!isFixedIntTy(r)&&!isSubtype(r,ℤt(false))) // TODO?
	   return null;
	return r;
}

Expression bitAndType(Expression t1, Expression t2){
	auto num1 = isNumericTy(t1);
	auto num2 = isNumericTy(t2);
	auto isClassical = t1.isClassical() && t2.isClassical();
	if(num1 == NumericType.Bool && num2 && num2 <= NumericType.ℤt)
		return Bool(isClassical);
	if(num2 == NumericType.Bool && num1 && num1 <= NumericType.ℤt)
		return Bool(isClassical);
	auto r = bitwiseType(t1,t2);
	if(!r) return null;
	if(isNumericTy(r) && (num1 == NumericType.ℕt || num2 == NumericType.ℕt))
		return ℕt(r.isClassical());
	return r;
}

Expression cmpType(bool eqOnly=false)(Expression t1,Expression t2){
	t1=unfoldTypeVariables(t1),t2=unfoldTypeVariables(t2); // (the structure of the values of type variables, e.g., `!ℕ[]` for `A` after `A:=!ℕ[]`)
	if(isEmpty(t1)&&isEmpty(t2)) return bottom;
	if(isEmpty(t1)||isEmpty(t2)) t1=t2=joinTypes(t1,t2);
	// (the members of unions, which the comparison opens, see `OpenExp`)
	if(auto ut=cast(UnionTy)t1) return cmpType!eqOnly(ut.cod,t2);
	if(auto ut=cast(UnionTy)t2) return cmpType!eqOnly(t1,ut.cod);
	foreach(t;only(t1,t2)) if(auto ite=conditionalType(t)){ // (for each value of its condition)
		auto r=cmpType!eqOnly(underCondition(t1,ite.cond,true),underCondition(t2,ite.cond,true));
		auto c=r?cmpType!eqOnly(underCondition(t1,ite.cond,false),underCondition(t2,ite.cond,false)):null;
		return c?logicType(r,c):null;
	}
	static if(!eqOnly) if(isNumericTy(t1)==NumericType.ℂ||isNumericTy(t2)==NumericType.ℂ) return null; // (complex numbers have no order)
	if(isFixedIntTy(t1) || isFixedIntTy(t2)){
		if(!(joinTypes(t1,t2)||isNumericTy(t1)||isNumericTy(t2)))
			return null;
	}else if(isℤmodTy(t1) || isℤmodTy(t2)){
		if(!(joinTypes(t1,t2)||isNumericTy(t1)||isNumericTy(t2)))
			return null;
	}else{
		auto a1=cast(ArrayTy)t1,a2=cast(ArrayTy)t2;
		auto v1=cast(VectorTy)t1,v2=cast(VectorTy)t2;
		Expression n1=a1?a1.next:v1?v1.next:null,n2=a2?a2.next:v2?v2.next:null;
		if(n1&&n2){
			auto r=cmpType!eqOnly(n1,n2);
			if(r&&isEmpty(r)) return Bool(true); // (there are no elements to compare)
			return r;
		}
		auto tpl1=t1.isTupleTy();
		auto tpl2=t2.isTupleTy();
		if(tpl1&&tpl2){
			Expression r=Bool(true);
			// different tuple length has canonical
			// meaning (just like for arrays)
			// TODO: this may be confusing?
			// if(tpl1.length!=tpl2.length) return null;
			foreach(pair;componentPairs(tpl1,tpl2)){
				auto ct=cmpType!eqOnly(pair.a,pair.b);
				if(!ct) return null;
				r=logicType(r,ct);
				if(!r) return null;
			}
			return r;
		}
		if(tpl1&&n2){
			Expression r=Bool(true);
			foreach(run;tpl1.runs){
				auto ct=cmpType!eqOnly(run.type,n2);
				if(!ct) return null;
				r=logicType(r,ct);
				if(!r) return null;
			}
			return r;
		}
		if(n1&&tpl2){
			Expression r=Bool(true);
			foreach(run;tpl2.runs){
				auto ct=cmpType!eqOnly(n1,run.type);
				if(!ct) return null;
				r=logicType(r,ct);
				if(!r) return null;
			}
			return r;
		}
		auto num1 = isNumericTy(t1);
		auto num2 = isNumericTy(t2);
		if(!num1||!num2) return null;
	}
	return Bool(t1.isClassical()&&t2.isClassical());
}

private Expression handleUnary(alias determineType)(string name,Expression e,ref Expression e1,ExpSemContext context){
	e1=expressionSemantic(e1,context.nestConst);
	e1=openOperand(e1,context.nestConst);
	propErr(e1,e);
	if(e.isSemError())
		return e;
	e.type=determineType(operandType(e1.type)); // (the structure of the value of a type variable, e.g., `!ℤmod[5]` for `V` after `V:=!ℤmod[5]`)
	if(!e.type){
		context.sc.error(format("incompatible type `%s` for `%s`",e1.type,name),e.loc);
		e.setSemError();
	}
	e.setSemCompleted();
	return e;
}

Expression expressionSemanticImpl(UPlusExp ume,ExpSemContext context){
	return handleUnary!plusType("plus",ume,ume.e,context);
}

Expression expressionSemanticImpl(UMinusExp ume,ExpSemContext context){
	return handleUnary!minusType("minus",ume,ume.e,context);
}

Expression asPreludeType(Expression e,Scope sc){ // TODO: overloading?
	static if(language==silq){
		if(auto id=cast(Identifier)e)
			if(isPreludeSymbol(id) == "Z")
				return getPreludeSymbol("ℤ", id.loc, sc);
	}
	return null;
}

Expression expressionSemanticImpl(UNotExp une,ExpSemContext context){
	auto sc=context.sc;
	une.e=expressionSemantic(une.e,context.nestConst);
	if(auto ne=asPreludeType(une.e,sc)) une.e=ne;
	static if(language==silq) if(isType(une.e)||isQNumeric(une.e)){
		auto r=mk!ClassicalTy(une.loc,une.e);
		return expressionSemantic(r, context);
	}
	return handleUnary!notType("not",une,une.e,context);
}

Expression expressionSemanticImpl(UBitNotExp ubne,ExpSemContext context){
	return handleUnary!bitNotType("bitwise not",ubne,ubne.e,context);
}

Expression expressionSemanticImpl(ClassicalTy ce, ExpSemContext context){
	auto sc=context.sc;

	ce.inner = expressionSemantic(ce.inner, context.nestConst); // (as the operand of `UNotExp`, of which it is the analyzed form: a copy is analyzed as the original, e.g., `!uint[move(k)]` in a loop that the loop lowering copies)
	typeSemantic(ce.inner, sc, true);
	propErr(ce.inner, ce);

	ce.type = !isEmpty(ce.inner) && hasQuantumComponent(ce.inner) ? ctypeTy() : ce.inner.type;
	return ce;
}

Expression expressionSemanticImpl(ArrayTy ae, ExpSemContext context){
	auto sc=context.sc;

	ae.next = expressionSemantic(ae.next, context.nestAggregate(ae.next)); // (as the aggregate of `IndexExp`, of which it is the analyzed form, see `ClassicalTy`)
	typeSemantic(ae.next, sc, true);
	propErr(ae.next, ae);

	ae.type = ae.isSemError() ? typeTy() : typeOfArrayTy(ae.next);
	return ae;
}

Expression expressionSemanticImpl(VectorTy ve, ExpSemContext context){
	auto sc=context.sc;

	ve.next = expressionSemantic(ve.next, context.nestConst); // (as the base of the power operator, of which it is the analyzed form, see `ClassicalTy`)
	typeSemantic(ve.next, sc, true);
	ve.num = expressionSemantic(ve.num, context.nestConst());
	propErr(ve.next, ve);
	propErr(ve.num, ve);

	if(ve.num.type && !isSubtype(ve.num.type, ℕt(true))){
		sc.error(format("vector length should be of type `!ℕ`, not `%s`", ve.num.type), ve.num.loc);
		explainNumericType(sc,ve.num,NumericType.ℕt);
		ve.sstate = SemState.error;
	}

	if(ve.sstate != SemState.error) {
		ve.type = typeOfVectorTy(ve.next, ve.num);
	} else {
		ve.type = typeTy(); // ok?
	}
	return ve;
}

private Expression handleBinary(alias determineType)(string name,Expression e,ref Expression e1,ref Expression e2,ExpSemContext context){
	auto sc=context.sc;
	e1=expressionSemantic(e1,context.nestConst);
	propErr(e1,e);
	if(e.isSemError()){
		e2=expressionSemantic(e2,context.nestConst);
		return e;
	}
	if(name=="power"){
		auto ne1=e1;
		if(auto ne=asPreludeType(ne1,sc)) ne1=ne;
		if((isType(ne1)||isQNumeric(ne1))&&!isEmpty(ne1.type)){
			auto r=mk!VectorTy(e.loc,ne1, e2);
			return expressionSemantic(r, context);
		}
	}
	e1=openOperand(e1,context.nestConst);
	static if(language==silq) if(!context.inType) holdValue(e1,sc);
	e2 = expressionSemantic(e2, context.nestConst);
	e2=openOperand(e2,context.nestConst);
	static if(language==silq) if(!context.inType) e1=weakenHeld(e1,context.nestConst);
	propErr(e2, e);
	if(!e1.type || !e2.type) {
		assert(e.isSemError());
		return e;
	}
	e.type = determineType(operandType(e1.type), operandType(e2.type)); // (as for unary operators)
	if(cast(SubExp)e&&naturalDifference(e1,e2,e.type,sc)) e.type=ℕt(true);
	if(!e.type){
		sc.error(format("incompatible types `%s` and `%s` for %s",knownType(e1.type,sc),knownType(e2.type,sc),name),e.loc);
		explainIncompatibleOperands(sc,e1,e2,name);
		foreach(o;only(e1,e2)) explainConditions(sc,o.loc,o.type);
		if(name=="power"&&isNumericTy(e1.type)&&isNumericTy(e2.type)>NumericType.ℤt&&(isNumericTy(e1.type)==NumericType.ℂ||isNumericTy(e2.type)==NumericType.ℂ))
			sc.note(format("use `cpow(%s, %s)` or specialized functions for non-integer complex power",e1,e2),e.loc);
		e.setSemError();
	}
	return e;
}

Expression naturalValue(Expression e,Scope sc,bool reversed=false){ // (`e`, as a natural number if it is a difference that is one by the facts visible at `sc`, see `naturalDifference`; `reversed`: otherwise the run checks it, see `CallExp.reversed`)
	auto se=cast(SubExp)e;
	if(!se||!sc||!naturalDifference(se.e1,se.e2,se.type,sc)) return se&&reversed&&isSubtype(se.e1.type,ℕt(true))&&isSubtype(se.e2.type,ℕt(true))?Arithmetic.analyzedOperation!NSubExp(se.e1,se.e2,ℕt(true)):e;
	auto r=new SubExp(se.e1,se.e2);
	r.loc=e.loc;
	r.type=ℕt(true);
	r.setSemEvaluated();
	return r;
}
private bool naturalDifference(Expression e1,Expression e2,Expression type,Scope sc){ // (the difference of classical natural numbers that are ordered, a natural number as well, e.g., `n-1` in the `else` branch of `if n=0`, by the facts there, see `BlockScope.facts`, or by the laws of arithmetic, e.g., `(n+1)-1`)
	if(!type||type!=ℤt(true)||!isSubtype(e1.type,ℕt(true))||!isSubtype(e2.type,ℕt(true))) return false;
	return factsOrdered(e2,e1,false,sc)||contradicted(sc); // (any difference in code that does not run, e.g., `n-1` in the branch of `if n>0` after `n:=0`, also where only an iteration of the analysis of a loop knows that value)
}
private template binaryOperator(T,string name_,alias type_){ // (a binary operator: the kind of expression, how diagnostics call it, and the type of its result for the types of its operands)
	alias Exp=T;
	enum name=name_;
	alias type=type_;
}
alias binaryOperators=AliasSeq!(
	binaryOperator!(AddExp,"addition",arithmeticType!false),
	binaryOperator!(SubExp,"subtraction",subtractionType),
	binaryOperator!(NSubExp,"natural subtraction",nSubType),
	binaryOperator!(MulExp,"multiplication",arithmeticType!(true,true)),
	binaryOperator!(DivExp,"division",divisionType),
	binaryOperator!(IDivExp,"integer division",iDivType),
	binaryOperator!(ModExp,"modulo",moduloType),
	binaryOperator!(PowExp,"power",powerType),
	binaryOperator!(BitOrExp,"bitwise or",bitwiseType),
	binaryOperator!(BitXorExp,"bitwise xor",bitwiseType),
	binaryOperator!(BitAndExp,"bitwise and",bitAndType),
	binaryOperator!(OrExp,"disjunction",logicType),
	binaryOperator!(XorExp,"xor",logicType),
	binaryOperator!(AndExp,"conjunction",logicType),
	binaryOperator!(LtExp,"`<`",cmpType),
	binaryOperator!(LeExp,"`≤`",cmpType),
	binaryOperator!(GtExp,"`>`",cmpType),
	binaryOperator!(GeExp,"`≥`",cmpType),
	binaryOperator!(EqExp,"`=`",cmpType!true),
	binaryOperator!(NeqExp,"`≠`",cmpType!true)
);
static foreach(op;binaryOperators)
Expression expressionSemanticImpl(op.Exp e,ExpSemContext context){
	return handleBinary!(op.type)(op.name,e,e.e1,e.e2,context);
}

Expression handleLogic(string name,ALogicExp e,ref Expression e1,ref Expression e2,ExpSemContext context){
	auto sc=context.sc, inType=context.inType;
	e1=expressionSemantic(e1,context.nestConst);
	static if(language==silq){
		auto quantumControl=e1.type&&!e1.type.isClassical();
		auto restriction_=quantumControl?Annotation.mfree:Annotation.none;
	}else{
		enum quantumControl=false;
		enum restriction_=Annotation.none;
	}
	// initialize scopes, to allow captures to be inserted
	e.blscope_=new BlockScope(sc,restriction_,RestrictionCause(quantumControl?e:null));
	e.forgetScope=new BlockScope(sc,restriction_,RestrictionCause(quantumControl?e:null));
	static if(language==silq) if(!quantumControl&&e1.isSemCompleted()) e.blscope_.facts=conditionFacts(e1,!!cast(AndThenExp)e); // (where it evaluates the right operand, as in the branch of a conditional)
	e2=branchSemantic(e2,context.nestScope(e.blscope_,ConstResult.yes),quantumControl);
	static if(language==silq) e.blscope_.clearConsumed();
	propErr(e1,e);
	propErr(e2,e);
	if(!e.isSemError()){
		e.type = logicType(e1.type,e2.type);
		if(!e.type){
			if(e1.type&&e2.type)
				sc.error(format("incompatible types `%s` and `%s` for %s",e1.type,e2.type,name),e.loc);
			e.setSemError();
		}
	}
	if(sc.merge(quantumControl,e.blscope_,e.forgetScope)){
		sc.note(text("consumed in one branch of ",name), e.loc);
		e.setSemError();
	}
	if(inType){
		e.blscope_=null;
		e.forgetScope=null;
	}
	return e;
}

Expression expressionSemanticImpl(AndThenExp ae,ExpSemContext context){
	return handleLogic("shortcut conjunction",ae,ae.e1,ae.e2,context);
}
Expression expressionSemanticImpl(OrElseExp oe,ExpSemContext context){
	return handleLogic("shortcut disjunction",oe,oe.e1,oe.e2,context);
}

Expression concatType(Expression t1,Expression t2){
	if(isEmpty(t1)&&isEmpty(t2)) return bottom;
	if(isEmpty(t1)){
		if(cast(ArrayTy)t2) return t2;
		return bottom;
	}
	if(isEmpty(t2)){
		if(cast(ArrayTy)t1) return t1;
		return bottom;
	}
	if(t1==unit||t2==unit){
		auto ntype=t1==unit?t2:t1;
		if(cast(ArrayTy)ntype||cast(VectorTy)ntype||cast(TupleTy)ntype)
			return ntype;
	}else{
		auto vt1=cast(VectorTy)t1,vt2=cast(VectorTy)t2;
		if(vt1&&vt2&&vt1.next==vt2.next){ // (the same as the tuple of the element types, which would have to be constructed)
			auto add=new AddExp(vt1.num,vt2.num);
			add.type=ℕt(true);
			add.setSemCompleted();
			return vectorTy(vt1.next,add.eval()); // TODO: evaluation context
		}
		auto tt1=t1.isTupleTy(),tt2=t2.isTupleTy();
		if(tt1&&tt2&&tt1.length<=size_t.max-tt2.length) return tupleOfRuns(tt1.runs~tt2.runs);
		EqualityContext here; // (the operands are at the same point, e.g., `(!𝔹^k)^(m+m)` for `vector(m,vector(k,false))~vector(m,vector(n,true))` after `k:=n`, not `!𝔹[]^(m+m)`, see `combineTypes`)
		if(vt1&&vt2){
			if(auto netype=joinTypes(vt1.next,vt2.next,&here)){
				auto add=new AddExp(vt1.num,vt2.num);
				add.type=ℕt(true);
				add.setSemCompleted();
				return vectorTy(netype,add.eval()); // TODO: evaluation context
			}
		}
		if(vt1&&tt2){
			if(auto at=cast(ArrayTy)joinTypes(arrayTy(vt1.next),t2,&here)){
				auto add=new AddExp(vt1.num,LiteralExp.makeInteger(tt2.length));
				add.type=ℕt(true);
				add.setSemCompleted();
				return vectorTy(at.next,add.eval());
			}
		}
		if(tt1&&vt2){
			if(auto at=cast(ArrayTy)joinTypes(t1,arrayTy(vt2.next),&here)){
				auto add=new AddExp(LiteralExp.makeInteger(tt1.length),vt2.num);
				add.type=ℕt(true);
				add.setSemCompleted();
				return vectorTy(at.next,add.eval());
			}
		}
		if(auto at=cast(ArrayTy)joinTypes(t1,t2,&here))
			return at;
	}
	return null;
}

Expression expressionSemanticImpl(CatExp ce,ExpSemContext context){
	auto sc=context.sc;
	ce.e1=expressionSemantic(ce.e1,context);
	ce.e1=openOperand(ce.e1,context);
	static if(language==silq) if(!context.inType) holdValue(ce.e1,sc);
	ce.e2=expressionSemantic(ce.e2,context);
	ce.e2=openOperand(ce.e2,context);
	static if(language==silq) if(!context.inType) ce.e1=weakenHeld(ce.e1,context);
	propErr(ce.e1,ce);
	propErr(ce.e2,ce);
	if(ce.isSemError())
		return ce;
	ce.type=concatType(unfoldTypeVariables(ce.e1.type),unfoldTypeVariables(ce.e2.type)); // (as for other operators)
	if(!ce.type){
		sc.error(format("incompatible types `%s` and `%s` for ~",ce.e1.type,ce.e2.type),ce.loc);
		ce.setSemError();
	}
	return ce;
}

Expression resolveWildcards(Expression wildcards,Expression analyzed){
	// TODO: improve
	if(cast(WildcardExp)wildcards) return analyzed;
	if(isEmpty(analyzed)){ // (no value has the type: any type does, e.g., `⊥^1` for `_^1`, see the lowering of the definition of `(x,)~ys` from a value of type `⊥`)
		bool resolved=false;
		Expression.CopyArgs args;
		args.mapExp=(Expression e,ref Expression.CopyArgs args){
			if(!cast(WildcardExp)e) return null;
			resolved=true;
			return bottom;
		};
		auto r=wildcards.copy(args);
		return resolved?r:null;
	}
	if(auto ut=cast(UnionTy)analyzed) if(ut.name){ // (e.g., `!ℕ^k` for `_^k` and `⋃[n:!ℕ]. !ℕ^(n+1)`, but not `_^_`)
		auto bound=freshName();
		auto r=resolveWildcards(wildcards,ut.cod.substitute(ut.name,varTy(bound,ut.dom)));
		return r&&!r.subexpressions.any!((x){ auto id=cast(Identifier)x; return id&&id.id==bound; })?r:null;
	}
	if(auto pow=cast(PowExp)wildcards){
		Expression ne1=pow.e1, ne2=pow.e2;
		Expression elemTy=null;
		if(auto aty=cast(ArrayTy)analyzed){
			elemTy=aty.next;
		}else if(auto vty=cast(VectorTy)analyzed){
			elemTy=vty.next;
		}else if(auto tpl=analyzed.isTupleTy){
			import util.maybe:mfold;
			if(cast(WildcardExp)ne1){
				if(pow.e2.asIntegerConstant().mfold!(z=>z==tpl.length,()=>false)){
					return analyzed; // TODO: revisit
				}
			}
			EqualityContext here; // (the components are at the same point, see `combineTypes`)
			elemTy=combineComponents(tpl,bottom,false,&here);
		}else if(auto intTy=isFixedIntTy(analyzed)){
			elemTy=Bool(intTy.isClassical);
		}
		if(elemTy){
			if(auto r=resolveWildcards(ne1,elemTy))
				ne1=r;
		}
		Expression len=null;
		if(auto vty=cast(VectorTy)analyzed){
			len=vty.num;
		}else if(auto tpl=analyzed.isTupleTy){
			len=LiteralExp.makeInteger(tpl.length);
			len.loc=pow.e2.loc;
		}else if(auto intTy=isFixedIntTy(analyzed)){
			len=intTy.bits;
		}
		if(len){
			if(auto r=resolveWildcards(ne2,len))
				ne2=r;
		}
		if(ne1!is pow.e1 || ne2!is pow.e2){
			auto npow=mk!PowExp(pow.loc,ne1,ne2);
			return npow;
		}
	}
	if(auto idx=cast(IndexExp)wildcards){
		auto ne=idx.e,na=idx.a;
		if(idx.isArraySyntax){
			Expression elemTy=null;
			if(auto aty=cast(ArrayTy)analyzed)
				elemTy=aty.next;
			else if(auto vty=cast(VectorTy)analyzed) // (not as a tuple, whose components a vector of constant length lists, e.g., `𝔹^1000000000004`, as for `PowExp` above)
				elemTy=vty.next;
			else if(auto tpl=analyzed.isTupleTy){
				EqualityContext here; // (the components are at the same point, see `combineTypes`)
				elemTy=combineComponents(tpl,bottom,false,&here);
			}
			if(elemTy){
				if(auto r=resolveWildcards(ne,elemTy))
				   ne=r;
			}
		}
		if(auto tt=cast(TupleTy)analyzed){
			auto lit=LiteralExp.makeInteger(tt.length);
			lit.loc=na.loc;
			if(auto r=resolveWildcards(na,lit))
				na=r;
		}
		if(auto vt=cast(VectorTy)analyzed){
			if(auto r=resolveWildcards(na,vt.num))
				na=r;
		}
		if(auto zmod=isℤmodTy(analyzed)){
			if(auto r=resolveWildcards(na,zmod.N))
				na=r;
		}
		if(auto fty=isFixedIntTy(analyzed)){
			if(auto r=resolveWildcards(na,fty.bits))
				na=r;
		}
		if(ne!is idx.e || na!is idx.a){
			auto nidx=new IndexExp(ne,na);
			nidx.isArraySyntax=true;
			nidx.loc=idx.loc;
			return nidx;
		}
	}
	if(auto ne=cast(UNotExp)wildcards){
		Expression next=analyzed;
		if(auto q=next.getQuantum()) next=q;
		if(auto nee=resolveWildcards(ne.e,next)){
			auto nne=mk!UNotExp(ne.loc,nee);
			return nne;
		}
	}
	if(auto pe=cast(BinaryExp!(Tok!"×"))wildcards){
		auto types=cartesianTypes(pe);
		Expression[] resolved;
		if(auto tt=cast(TupleTy)analyzed){
			foreach(i;0..types.length){
				auto next=i<tt.length?resolveWildcards(types[i],tt[i]):null;
				if(!next) next=types[i];
				resolved~=next;
			}
		}
		if(auto vt=cast(VectorTy)analyzed){
			foreach(i;0..types.length){
				auto next=resolveWildcards(types[i],vt.next);
				if(!next) next=types[i];
				resolved~=next;
			}
		}
		if(auto at=cast(ArrayTy)analyzed){
			foreach(i;0..types.length){
				auto next=resolveWildcards(types[i],at.next);
				if(!next) next=types[i];
				resolved~=next;
			}
		}
		if(resolved.length==types.length && iota(types.length).any!(i=>types[i] !is resolved[i])){
			Expression rec(Expression e,ref size_t index){
				if(auto pe=cast(BinaryExp!(Tok!"×"))e){
					auto e1=rec(pe.e1,index);
					auto e2=rec(pe.e2,index);
					auto npe=mk!(BinaryExp!(Tok!"×"))(pe.loc,e1,e2);
					return npe;
				}
				return resolved[index++];
			}
			size_t index=0;
			auto r=rec(pe,index);
			assert(index==types.length);
			return r;
		}
	}
	return null;
}

Expression expressionSemanticImpl(WildcardExp we,ExpSemContext context){
	if(!we.isSemError()){
		context.sc.error("unable to determine type",we.loc);
		we.setSemError();
	}
	return we;
}

Expression expressionSemanticImpl(TypeofExp ty,ExpSemContext context){
	auto r=typeofOperandSemantic(ty,context);
	if(r !is ty){ // (as if the resulting type was written explicitly)
		auto sc=context.sc;
		static if(language==silq){ // (its variables are accessed here, so later splits update them)
			bool visible(Identifier id){ return id.meaning&&id.meaning.scope_&&!id.meaning.isToplevelDeclaration()&&sc.isNestedIn(id.meaning.scope_); }
			MapSX!(Id,Expression) subst;
			foreach(id;r.freeIdentifiers){
				if(id.id in subst||!visible(id)) continue;
				auto use=mk!Identifier(id.loc,id.id);
				use.scope_=sc;
				use.meaning=sc.getSplit(id.meaning);
				use.type=id.type;
				if(id.classical) if(auto q=cast(Identifier)id.getQuantum()) use.type=q.type; // (the type variable, not its classical version, which the substitution makes classical again where the type mentions it, see `Identifier.substituteImpl`, e.g., `a` for both in `!a × a`)
				use.constLookup=true;
				use.implicitDup=id.implicitDup;
				use.setSemCompleted();
				subst[id.id]=use;
			}
			if(subst.length){
				r=r.substitute(subst);
				foreach(id;r.freeIdentifiers)
					if(visible(id)&&!id.typeofSuppressedCapture) sc.recordAccess(id,id.meaning);
				sc.recordCapturers(r);
			}
		}
		sc.captureTypeDependencies(r);
	}
	return r;
}
private Expression typeofOperandSemantic(TypeofExp ty,ExpSemContext context){
	auto sc=context.sc;
	auto scopeState=sc.getStateSnapshot(true);
	scope(exit) sc.restoreStateSnapshot(scopeState);
	// block typechecker state
	for(auto csc=sc;csc;csc=csc.parentScope()) csc.typeofOperand++;
	scope(exit) for(auto csc=sc;csc;csc=csc.parentScope()) csc.typeofOperand--;
	sc.typeofConsumed.length=sc.typeofConsumed.length+1;
	scope(exit) sc.typeofConsumed.length=sc.typeofConsumed.length-1;
	auto ncontext=context;
	ncontext.inType=InType.no;
	bool typeOnlyId=context.inType&&!!cast(Identifier)ty.e; // partial solution
	ty.e=expressionSemantic(ty.e,typeOnlyId?ncontext.nestConst:ncontext.nestConsumed);
	//ty.e=expressionSemantic(ty.e,ncontext.nestConsumed); // TODO
	propErr(ty.e,ty);
	if(ty.isSemError())
		return ty;
	assert(ty.e.type);
	return ty.e.type;
}

private bool fullyAnalyzed(Expression e){
	if(!e.isSemCompleted()) return false;
	foreach(c;e.components) if(!fullyAnalyzed(c)) return false;
	return true;
}

Expression[] cartesianTypes(BinaryExp!(Tok!"×") pr){
	auto merge1 = !pr.e1.brackets ? cast(BinaryExp!(Tok!"×"))pr.e1 : null;
	auto t1 = merge1 ? cartesianTypes(merge1) : [pr.e1];
	auto merge2 = !pr.e2.brackets ? cast(BinaryExp!(Tok!"×"))pr.e2 : null;
	auto t2 = merge2 ? cartesianTypes(merge2) : [pr.e2];
	return t1 ~ t2;
}

Expression expressionSemanticImpl(BinaryExp!(Tok!"×") pr, ExpSemContext context){
	auto sc=context.sc;
	auto r=mk!TupleTy(pr.loc,cartesianTypes(pr));
	return expressionSemantic(r, context);
}

Expression expressionSemanticImpl(TupleTy ex, ExpSemContext context){
	foreach(ref run; ex.runs) {
		run.type = expressionSemantic(run.type, context.nestType());
		if(auto nty = typeSemantic(run.type, context.sc, true))
			run.type = nty;
		propErr(run.type, ex);
	}
	if(!ex.isSemError()) {
		ex.type = typeOfTupleTy(ex.runs.map!(run => run.type).array);
	}
	static if(language==silq) if(!context.inType&&!ex.isSemError()) context.sc.pinMentions(ex); // (the value of the type reads the variables that its components mention, also those that the parameter types and result types of function types among them mention, which their analysis as types does not pin, e.g., `n` and `m` in `(𝔹^(n+m)→!𝔹)×𝔹`, see `ProductTy`)
	return ex;
}

Expression expressionSemanticImpl(BinaryExp!(Tok!"→") ex,ExpSemContext context){
	Parameter[] getParam(Expression e){
		bool isConst = ex.isLifted;
		static if(language==silq){
			if(auto ce=cast(UnaryExp!(Tok!"const"))e){
				isConst = true;
				e = ce.e;
			} else if(auto ce=cast(UnaryExp!(Tok!"moved"))e){
				isConst = false;
				e = ce.e;
			}
		}
		auto p=mk!Parameter(e.loc,isConst, null, e);
		return [p];
	}
	Parameter[] getParamTuple(BinaryExp!(Tok!"×") pr){
		auto merge1 = !pr.e1.brackets ? cast(BinaryExp!(Tok!"×"))pr.e1 : null;
		auto p1 = merge1 ? getParamTuple(merge1) : getParam(pr.e1);
		auto merge2 = !pr.e2.brackets ? cast(BinaryExp!(Tok!"×"))pr.e2 : null;
		auto p2 = merge2 ? getParamTuple(merge2) : getParam(pr.e2);
		return p1 ~ p2;
	}

	bool isTuple;
	Parameter[] params;
	if(auto pr = cast(BinaryExp!(Tok!"×")) ex.e1) {
		isTuple = true;
		params = getParamTuple(pr);
	} else {
		isTuple = false;
		params = getParam(ex.e1);
	}

	auto r=mk!ProductTy(ex.loc,params, ex.e2, false, isTuple, ex.captureAnnotation, ex.annotation, false);
	return expressionSemantic(r, context);
}

Expression expressionSemanticImpl(ProductTy fa,ExpSemContext context){
	auto sc=context.sc;
	auto fsc=new RawProductScope(sc,fa.annotation,fa);
	scope(exit) fsc.forceClose();
	declareParameters(fa,fa.isSquare,fa.params,fsc); // parameter variables
	if(fa.isSemError()) return fa;
	fa.names = fa.params.map!(p => p.name ? p.getId : Id()).array; // TODO: get rid of this
	auto types=fa.params.map!(p=>p.vtype).array;
	assert(fa.isTuple||types.length==1);
	fa.dom=fa.isTuple?tupleTy(types):types[0];
	assert(fa.dom);
	fa.cod = expressionSemantic(fa.cod, ExpSemContext.forType(fsc));
	auto cod = typeSemantic(fa.cod, fsc);
	if(cod) fa.cod = cod;
	propErr(fa.cod, fa);
	auto captureAnnotation=fa.captureAnnotation;
	if(!captureAnnotation) captureAnnotation=CaptureAnnotation.const_;
	fa.type=typeOfProductTy(fa.isConst,fa.names,fa.dom,fa.cod,fa.isSquare,fa.isTuple,captureAnnotation,fa.annotation,fa.isClassical_);
	static if(language==silq) if(!context.inType&&!fa.isSemError()) sc.pinMentions(fa); // (the value of the type reads the variables that its parameter types and its result type mention)
	return fa;
}

Expression expressionSemanticImpl(UnionTy ut,ExpSemContext context){
	auto sc=context.sc;
	auto usc=new RawProductScope(sc,Annotation.none,ut);
	scope(exit) usc.forceClose();
	declareParameters(ut,true,ut.params,usc); // (`type` if it has no type, as for a square-bracket parameter)
	if(ut.isSemError()) return ut;
	auto dom=ut.params[0].vtype;
	if(dom&&!dom.isClassical()&&!isTypeTy(dom)){
		sc.error("domain of dependent union type must be classical",ut.params[0].loc);
		ut.setSemError();
		return ut;
	}
	ut.cod=expressionSemantic(ut.cod,ExpSemContext.forType(usc));
	auto cod=typeSemantic(ut.cod,usc);
	if(cod) ut.cod=cod;
	propErr(ut.cod,ut);
	if(ut.isSemError()) return ut;
	ut.type=typeOfUnionTy(ut.name,dom,ut.cod);
	static if(language==silq) if(!context.inType) sc.pinMentions(ut);
	return ut;
}

Expression expressionSemanticImpl(VariadicTy va,ExpSemContext context){
	auto sc=context.sc;
	auto next = expressionSemantic(va.next, context.nestType());
	va.next = next;
	if(auto tpl=cast(TupleTy)next.type){
		if(!tpl.runs.all!(run=>isType(run.type)||isQNumeric(run.type))){
			sc.error("argument to variadic type must be a tuple of types",va.loc);
			sc.note(format("type of argument is `%s`",next.type),va.next.loc);
			sc.note(format("a `%s` is not a type",tpl.runs.map!(run=>run.type).filter!(t=>!(isType(t)||isQNumeric(t)))),va.loc);
			va.setSemError();
			return va;
		}
	}else if(auto et=elementType(next.type)){
		if(!(isType(et)||isQNumeric(et))){
			sc.error("argument to variadic type must have element type that is a type",va.loc);
			sc.note(format("type of argument is `%s`",next.type),va.next.loc);
			sc.note(format("a `%s` is not a type",et),va.loc);
			va.setSemError();
			return va;
		}
	}else{
		if(next.type){ // (not for an erroneous argument without a type)
			sc.error("argument to variadic type must be a tuple, vector, or array",va.loc);
			sc.note(format("type of argument is `%s`",next.type),va.next.loc);
		}
		va.setSemError();
		return va;
	}
	va.type = typeOfVariadicTy(next, va.isClassical_);
	assert(!va.isClassical_ || va.type.isClassical);
	return va;
}

Expression expressionSemanticImpl(TypeTy e,ExpSemContext context){
	assert(false, "unanalyzed built-in type");
}

Expression expressionSemanticImpl(QNumericTy e,ExpSemContext context){
	assert(false, "unanalyzed built-in type");
}

Expression expressionSemanticImpl(BottomTy e,ExpSemContext context){
	assert(false, "unanalyzed built-in type");
}

Expression expressionSemanticImpl(NumericTy e,ExpSemContext context){
	assert(false, "unanalyzed built-in type");
}

Expression expressionSemanticImpl(StringTy e,ExpSemContext context){
	assert(false, "unanalyzed built-in type");
}

Expression expressionSemanticImpl(CommaExp ce,ExpSemContext context){
	context.sc.error("nested comma expressions are disallowed",ce.loc);
	ce.setSemError();
	return ce;
}

Expression expressionSemanticImplDefault(Expression expr,ExpSemContext context){
	auto sc=context.sc;
	bool ok=false;
	static if(language==silq){
		if(auto ce=cast(UnaryExp!(Tok!"const"))expr){
			sc.error("invalid `const` annotation (note that `const` goes before parameter names)", ce.loc);
			ok=true;
		}
		if(auto ce=cast(UnaryExp!(Tok!"moved"))expr){
			sc.error("invalid `moved` annotation (note that `moved` goes before parameter names)", ce.loc);
			ok=true;
		}
	}
	if(!ok){
		if(expr.kind=="expression"){
			sc.error("not supported as an expression",expr.loc);
			explainUnsupportedExpression(expr,sc);
		}else sc.error(expr.kind~" cannot appear within an expression",expr.loc);
	}
	expr.setSemError();
	return expr;
}

private Expression notLifted; // (for diagnostics) the last expression for which `nonLiftedError` reported that it must be `lifted`
private AssignExp assignment; // (for diagnostics) the assignment to a component whose value is being analyzed
private bool replacesComponent=false; // (its value consumes the component, see `explainAssignedComponent`)

void nonLiftedError(Expression expr,Scope sc,Dependency dep=Dependency.init){
	if(!discardedCallError(expr,discardedCall,sc)){ // e.g., `H(x);` instead of `x := H(x);`
		sc.error("quantum control expression must be `lifted`",expr.loc);
		notLifted=expr;
		if(dep.lostVar&&dep.lostAt) sc.note(format("it cannot be uncomputed after `%s` was consumed here",dep.lostVar.getName),dep.lostAt.loc);
	}
	expr.setSemForceError();
}

// whether `e` may depend on the quantum value of the variable `id`
// (occurrences inside classical subexpressions are ignored, as their values are fixed)
bool hasQuantumFreeIdentifier(Expression e,Id id){
	if(!e) return false;
	if(e.type&&e.type.isClassical()) return false;
	if(auto i=cast(Identifier)e) return i.id==id;
	if(cast(LambdaExp)e||cast(FunctionDef)e) return e.hasFreeIdentifier(id);
	foreach(c;e.components) if(hasQuantumFreeIdentifier(c,id)) return true;
	return false;
}

bool checkLifted(alias error=nonLiftedError)(Expression expr,ExpSemContext context){
	if(!expr.constLookup||expr.byRef) return true;
	if(expr.isLifted(context.sc)) return true;
	if(context.unliftedIndex) return true; // (error recovery: it may be an argument instead)
	if(context.loweringOfAnalyzed) return true; // (checked with the analyzed expression)
	if(context.sc.trackTemporary(expr)) return true;
	nonLiftedError(expr,context.sc,getDependency(expr,context.sc));
	return false;
}
bool isConstLookup(Expression expr,ExpSemContext context){
	if(context.constResult==ConstResult.called||context.constResult==ConstResult.indexed){
		auto type=expr.type;
		if(!type){
			if(auto id=cast(Identifier)expr)
				type=id.typeFromMeaning;
		}
		if(auto ft=cast(ProductTy)type){
			if(ft.captureAnnotation==CaptureAnnotation.moved||ft.captureAnnotation==CaptureAnnotation.once)
				return false;
		}
		return true;
	}
	return context.constResult!=ConstResult.no;
}
void setConstResult(Expression expr,ExpSemContext context){
	auto constResult=context.constResult;
	expr.constLookup=isConstLookup(expr,context);
	if(expr.constLookup) expr.implicitDup=false; // (that of a consuming use whose copy is only read, e.g., `x[1]` in `forget(z=x[1])` for the reversal of `z:=x[1]`)
	checkLifted(expr,context);
}

Expression expressionSemantic(Expression expr,ExpSemContext context){
	auto sc=context.sc;
	if(expr.isSemCompleted()||expr.isSemError()) return expr;
	assert(expr.sstate==SemState.initial||cast(Identifier)expr&&expr.sstate==SemState.started);
	auto constSave=sc.saveConst(); // TODO: make this faster?
	auto typeConstBlockSave=sc.saveTypeConstBlocks();
	expr=expr.dispatchExp!(expressionSemanticImpl,expressionSemanticImplDefault,true)(context);
	if(!expr.isSemError()&&expr.type)
		expr.type=rescope(expr.type,sc); // (so that comparisons apply the facts visible here, see `BlockScope.facts`)
	if(!expr.isSemError()&&expr.type)
		sc.filterTypeConstBlocks(typeConstBlockSave,expr.type);
	static if(language==silq){
		if(!expr.isSemError()){
			assert(!!expr.type,text(expr," ",expr.type));
			if(auto id=cast(Identifier)expr){
				auto consumesIdentifier=!id.constLookup&&!id.implicitDup&&id.meaning;
				if(context.inType&&consumesIdentifier){
					sc.error("cannot consume variables within types",expr.loc);
					expr.setSemError();
				}
				if(id.meaning){
					if(id.implicitDup) context.sc.trackTemporary(id); // TODO: ok?
					if(context.inType) context.sc.pinLastUse(id.meaning); // TODO: sufficient?
				}
			}else if(!cast(CallExp)expr){ // (already done in callSemantic)
				setConstResult(expr,context);
			}
			expr.setSemCompleted();
			checkSizes(expr,context);
		}else expr.constLookup=context.constResult!=ConstResult.no;
		if(expr.type&&!expr.isSemError()&&unrealizable(expr.type)&&!(context.projected&&cast(IndexExp)expr)) // (the type of an erroneous expression can be no type, e.g., a failed annotation with a variable that a `with` body redefines)
			reportUnrealizable(expr,sc);
	}else{
		if(expr&&!expr.isSemError()){
			assert(!!expr.type);
			expr.setSemCompleted();
			if(auto id=cast(Identifier)expr){ // (e.g., allows redefining variables that are moved on the right-hand side)
				if(id.implicitDup&&id.meaning&&id.scope_ is sc&&!context.inType)
					sc.recordImplicitDup(id);
			}else expr.constLookup=isConstLookup(expr,context);
		}
	}
	auto isStatementForget=cast(ForgetExp)expr&&(cast(ForgetExp)expr).isStatement;
	// const uses end at the enclosing non-const expression, which can forget variables after their last uses using `let`
	static if(language==silq) auto endsConst=!context.inConst&&!cast(LiteralExp)expr||(!expr.type||expr.type.isClassical())&&!isStatementForget;
	else auto endsConst=(!context.inConst||context.inType)&&!cast(LiteralExp)expr&&!isStatementForget; // (in PSI, all data is classical, but variables are still forgotten after their last uses)
	if(endsConst){
		if(!sc.resetConst(constSave,expr,false,context.inType))
			expr.setSemForceError();
	}
	static if(language==silq) if(conditionalTypes&&cast(CallExp)expr) return orderedResult(expr,context);
	return expr;
}


bool unavailableAt(Declaration decl,Scope sc){ // (a version of a local variable that is consumed, updated or out of scope at `sc`, e.g., the parameter `n` after `m:=move(n)`, which the value of a type variable can mention, see `typeVariableValueUnavailable`)
	auto vd=cast(VarDecl)decl;
	if(!vd||vd.isToplevelDeclaration()) return false;
	for(Scope c=sc;c;c=c.parentScope()){
		if(auto cur=c.rnsymtab.get(vd.getId,null)) return cast(DeadDecl)cur||cur.canonicalSource !is vd.canonicalSource;
		if(c is vd.scope_) return true;
	}
	return true;
}
static if(language==silq){
private bool eliminableFrom(Expression type,Declaration decl,scope bool delegate(Expression) accepts){ // (see `eliminateVariables`)
	auto weak=eliminateVariables(type,(Declaration d)=>d.canonicalSource is decl.canonicalSource);
	return weak&&(!accepts||accepts(weak));
}
/// `held` is a value that is held while later expressions are evaluated: the variables that its type mentions are blocked, unless the type can be weakened to eliminate them when they are consumed (see `weakenHeld`), e.g., `n` in `(x,move(n))` for `x:uint[n]`, but not for `x:𝔹^n` (the type-const blocks of its subexpressions stay, e.g., for `(vector(n,0:𝔹),move(n))`); a borrowed quantum variable blocks all of them, as it cannot be forgotten before they are consumed (see `tryUncomputeTypeDependents`), e.g., `x` in `(x,move(n))[0]`
Declaration[] holdValue(Expression held,Scope sc,scope bool delegate(Expression) accepts=null){
	if(held.isSemError()||!held.type) return [];
	auto hid=cast(Identifier)held;
	auto borrowed=hid&&hid.constLookup&&!held.type.isClassical();
	Declaration[] blocked;
	foreach(id;held.type.freeIdentifiers){
		auto decl=id.meaning;
		if(!cast(VarDecl)decl||decl.isConst||decl.isToplevelDeclaration()||blocked.canFind!(d=>d is decl)) continue;
		if(!borrowed&&eliminableFrom(held.type,decl,accepts)) continue;
		typeConstBlockDecl(decl,held,sc);
		blocked~=decl;
	}
	return blocked;
}
/// the value `held`, held while later expressions were evaluated, converted to a type that does not mention the variables that they consumed (see `holdValue`), e.g., `x:𝔹[]` in `(x,move(n))` for `x:𝔹^n`
Expression weakenHeld(Expression held,ExpSemContext context,scope bool delegate(Expression) accepts=null){
	auto sc=context.sc;
	if(held.isSemError()||!held.type) return held;
	bool consumed(Declaration decl){ // (a variable of an enclosing scope, not, e.g., one that the type of an instance of a generic function mentions, see `unavailableAt`)
		for(auto c=sc;c;c=c.parentScope()) if(c is decl.scope_) return unavailableAt(decl,sc);
		return false;
	}
	auto weak=eliminateVariables(held.type,&consumed);
	if(!weak||weak is held.type||accepts&&!accepts(weak)) return held; // (the others are not consumed, see `holdValue`)
	auto r=mk!TypeAnnotationExp(held.loc,held,weak,TypeAnnotationType.annotation);
	return expressionSemantic(r,context);
}
}
bool isBodyLocal(FunctionDef fd,Declaration decl){ // (a variable of the body of `fd`, which the type of `fd` cannot mention)
	auto bsc=fd.body_?fd.body_.blscope_:null;
	if(!bsc||cast(DatDecl)decl) return false;
	return decl.scope_&&decl.scope_.isNestedIn(bsc)&&decl.canonicalSource.scope_&&decl.canonicalSource.scope_.isNestedIn(bsc);
}

Location returnedDepending(FunctionDef fd,Declaration decl){ // (of the first returned value whose type mentions `decl`, e.g., `inc(0:t)` for `t:=uint[measure(H(0))+1]` before, otherwise of `fd`)
	Expression r=null;
	void rec(Expression e){
		if(r||!e||cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(auto ret=cast(ReturnExp)e){
			auto type=ret.e?ret.e.type:null;
			if(!type) if(auto le=cast(LambdaExp)ret.e) if(le.fd) type=le.fd.ftype; // (e.g., `return λ(x:!𝔹^n)⇒x;`, whose body is analyzed after the function)
			if(type&&type.freeIdentifiers.any!(id=>id.meaning&&id.meaning.canonicalSource is decl.canonicalSource)){
				r=ret.e;
				return;
			}
		}
		foreach(c;e.components) rec(c);
	}
	rec(fd.body_);
	return r?r.loc:fd.loc;
}

static if(language==silq) private void stopInferenceCycle(FunctionDef fd,ProductTy before){ // (the other functions of a cycle of dependencies of `fd` whose return types the analysis infers and contain the type `before` of `fd`, which would contain their own types as well, e.g., `g` for `def g()⇒h; def h()⇒g;`: their analyses would wait for the next type of `fd`, which stops, see `setFtype`)
	static bool reaches(FixedPointDeclaration from,FixedPointDeclaration to){ // (`to` depends on `from`, also through other dependents)
		SetX!FixedPointDeclaration seen;
		auto stack=[from];
		while(stack.length){
			auto d=stack[$-1];
			stack=stack[0..$-1];
			foreach(x;d.dependents){
				if(x is to) return true;
				if(x in seen) continue;
				seen.insert(x);
				stack~=x;
			}
		}
		return false;
	}
	auto types=only(before,before.getClassical(),before.getQuantum()).filter!(t=>!!t).array;
	SetX!FixedPointDeclaration seen;
	FixedPointDeclaration[] stack=[fd];
	while(stack.length){
		auto d=stack[$-1];
		stack=stack[0..$-1];
		foreach(x;d.dependents){
			if(x is fd||x in seen) continue;
			seen.insert(x);
			stack~=x;
			auto ufd=cast(FunctionDef)x;
			if(!ufd||!ufd.inferringReturnType||ufd.ftypeFinal||ufd.isSemError()||!ufd.ret||!types.any!(t=>mentionsType(ufd.ret,t))||!reaches(ufd,fd)) continue;
			if(ufd.scope_){
				ufd.scope_.error("unable to determine return type for function",ufd.loc);
				ufd.scope_.note("the return type would contain the type of the function itself",ufd.loc);
			}
			ufd.setSemError();
		}
	}
}
static if(language==silq) private bool mentionsType(Expression e,Expression t){ // (`t` is a component of `e`, at any depth, also of the domain or codomain of a function type, which lists no components)
	if(e==t) return true;
	if(auto pt=cast(ProductTy)e) return mentionsType(pt.dom,t)||mentionsType(pt.cod,t);
	foreach(c;e.components) if(c&&mentionsType(c,t)) return true;
	return false;
}
bool setFtype(FunctionDef fd,bool force){
	if(fd.ftype&&fd.ftypeFinal) return true;
	if(fd.isNested&&!force&&!fd.sealed)
		return false;
	if(!fd.isSemError()&&(!fd.fscope_||fd.params.any!(p=>!p.vtype)))
		return false;
	bool[] pc;
	Id[] pn;
	Expression[] pty;
	foreach(p;fd.params){
		if(!p.vtype){
			assert(fd.isSemError());
			return false;
		}
		pc~=p.isConst;
		pn~=p.scope_||!p.name?p.getId:Id(); // (not for a redefinition)
		pty~=p.vtype;
	}
	assert(fd.isTuple||pty.length==1);
	auto pt=fd.isTuple?tupleTy(pty):pty[0];
	auto ftypeBefore=fd.ftype;
	auto captureAnnotation=fd.getCaptureAnnotation();
	fd.ftype=productTy(pc,pn,pt,fd.ret?fd.ret:bottom,fd.isSquare,fd.isTuple,captureAnnotation,fd.annotation,!fd.context||fd.context.vtype==contextTy(true));
	static if(language==silq) foreach(previous;only(ftypeBefore,fd.lastFtype)) if(auto before=cast(ProductTy)previous) if(fd.ret&&!fd.isSemError()&&!isEmpty(before.cod)&&fd.ret!=before.cod&&only(before,before.getClassical(),before.getQuantum()).any!(t=>t&&mentionsType(fd.ret,t))){ // (the return type contains the type of the function as determined before, also before a reset of `ftype`, or its classical or quantum version, e.g., where `main` returns `x` after `const x:=dup(main);`: the inference would not end, as the types have no fixed point, and each repetition would double the type where the result contains it twice)
		if(fd.scope_){
			fd.scope_.error("unable to determine return type for function",fd.loc);
			fd.scope_.note("the return type would contain the type of the function itself",fd.loc);
		}
		fd.setSemError();
		stopInferenceCycle(fd,before);
	}
	static if(language==silq) fd.lastFtype=fd.ftype;
	fd.seal();
	static if(language==psi) 
	if(fd.retNames.length!=fd.numReturns)
		fd.retNames = new string[](fd.numReturns);
	if(ftypeBefore!=fd.ftype){
		//imported!"util.io".writeln("CALLING FTYPE CALLBACKS FOR: ",fd," ",fd.ftype," ",ftypeBefore," ",fd.ftypeCallbacks.length);
		foreach(callback;fd.ftypeCallbacks)
			callback(fd.ftype);
	}
	if(fd.ftypeFinal)
		fd.ftypeCallbacks=[];
	auto bdy=fd.body_,fsc=fd.fscope_;
	if(bdy&&bdy.blscope_&&fsc&&!fd.isSemError()){
		Declaration[] reported; // (one error for each variable, not for each of its occurrences)
		if(fd.ret) foreach(id;fd.ret.freeIdentifiers){
			if(!id.meaning) continue;
			if(cast(DatDecl)id.meaning) continue; // allow nested types to be returned from functions
			if(isBodyLocal(fd,id.meaning)){
				auto vd=cast(VarDecl)id.meaning;
				if(reported.canFind(id.meaning.canonicalSource)){}
				else if(vd&&vd.isTemporary){ // (e.g., the value of `measure(x) as !ℕ` for `t` after `t:=uint[measure(x) as !ℕ]`, see `lowerNondeterministicType`)
					fsc.error(format("return type `%s`%s depends on a value that the body computes", fd.ftype.cod, fd.name?format(" of function `%s`",fd.name):""), returnedDepending(fd,id.meaning));
					fsc.note(format("value of `%s` computed here",id),id.meaning.loc);
				}else{
					fsc.error(format("local variable `%s` appears in return type `%s`%s (maybe declare `%s` in the enclosing scope?)", id.name, fd.ftype.cod, fd.name?format(" of function `%s`",fd.name):"",id.name), returnedDepending(fd,id.meaning));
					fsc.note("variable declared here",id.meaning.loc);
				}
				reported~=id.meaning.canonicalSource;
				fd.setSemError();
			}
			if(fd.scope_&&fd.sstate==SemState.started) typeConstBlockDecl(id.meaning,fd,fd.scope_); // (released after the definition: later, the live function itself blocks the variables)
		}
	}
	return true;
}

bool subscribeToTypeUpdates(Declaration meaning,Scope sc,Location loc){
	if(!sc) return false;
	if(auto vd=cast(VarDecl)meaning){
		if(auto fd=cast(FunctionDef)vd.canonicalSource) // (e.g., the version of a local function merged after an `if`)
			return subscribeToTypeUpdates(fd,sc,loc);
		if(vd.definition) if(auto td=cast(ToplevelDefinition)vd.definition.toplevel){
			if(!td.typeFinal&&!td.isSemError()){
				FixedPointDeclaration dep=sc.getFunction();
				if(!dep) if(auto top=sc.getTopScope()) dep=top.analyzingDefinition;
				if(dep&&dep !is td){
					if(!td.dependents.canFind(dep)){
						td.dependents~=dep;
						dep.numUpdatesPending+=1;
					}
					if(auto cfd=cast(FunctionDef)dep){
						cfd.unsealed=true;
						if(cfd.evaluatingAnnotation) cfd.annotationDependsOnInference=true;
						markCallerTainted(sc,null);
					}
				}
			}
		}
		return true;
	}
	if(auto fd=cast(FunctionDef)meaning){
		if(!fd.ftypeFinal&&!(fd.isSemCompleted()&&fd.numUpdatesPending==0)){ // (a completed function without pending updates does not notify its dependents)
			auto cfd=sc.getFunction();
			if(!cfd&&fd.sstate==SemState.passive&&!fd.tainted&&fd.numUpdatesPending==0)
				return true;
			auto top=sc.getTopScope();
			if(!cfd&&top&&top.analyzingDefinition){
				auto td=top.analyzingDefinition;
				if(!fd.dependents.canFind(td)){
					fd.dependents~=td;
					td.numUpdatesPending+=1;
				}
				return true;
			}
			if(!cfd){
				sc.error("invalid forward reference",loc);
				if(fd&&!fd.rret)
					sc.note("possibly caused by missing return type annotation",fd.loc);
				return false;
			}else{
				if(cfd.scope_&&cfd.scope_.isNestedIn(fd.fscope_)) cfd=fd; // TODO: ok?
				//imported!"util.io".writeln("adding ",cfd," to ",fd);
				if(!fd.dependents.canFind(cfd)){ // TODO: make more efficient?
					fd.dependents~=cfd;
					cfd.numUpdatesPending+=1;
				}
				cfd.unsealed=true;
				if(cfd.evaluatingAnnotation) cfd.annotationDependsOnInference=true;
				markCallerTainted(sc,fd);
			}
		}
	}
	return true;
}


static if(language==silq){
private Expression typeAtDefinition(FunctionDef fd,Expression type,bool own=false){ // (`type`, of a value that a recursive call captures, in terms of the variables at the definition of `fd`, or a weaker one where it mentions other variables, or captures that the function changes; `own`: it is the type of a capture there)
	if(!own) type=sanitize(type,fd.fscope_);
	bool changed(Declaration d){ return d.name&&d.name.id in fd.changedCaptures; }
	MapSX!(Id,Expression) outer; // (captures that the function consumes, but does not change)
	foreach(id;type.freeIdentifiers){
		auto d=id.meaning;
		if(!d||!d.scope_||!d.scope_.isNestedIn(fd.fscope_)||changed(d)) continue;
		foreach(c;fd.capturedDecls) if(d.isDerivedFrom(c)){
			auto nid=mk!Identifier(id.loc,c.getId);
			nid.meaning=c;
			nid.scope_=fd.scope_;
			nid.type=nid.typeFromMeaning;
			nid.setSemCompleted();
			outer[id.id]=nid;
		}
	}
	if(outer.length) type=type.substitute(outer);
	return eliminateVariables(type,(Declaration d)=>changed(d)||d.scope_&&d.scope_.isNestedIn(fd.fscope_));
}
bool captureChanged(FunctionDef fd,Declaration capture,Identifier recapture,Identifier call){ // (`call`, `fd` in a recursive call, captures `recapture`, the current version of the variable `capture`, which `fd` consumes: if the function changed it, the values that it starts with have the types of both, and nothing else is known about them, see `FunctionDef.changedCaptures`; returns `false` if there is no such type)
	if(!capture.name||!cast(VarDecl)capture&&!cast(Parameter)capture) return false;
	auto name=capture.name.id;
	auto known=!!(name in fd.changedCaptures);
	if(!known&&recapture.meaning.isDerivedFrom(capture)) return true;
	auto before=known?fd.changedCaptures[name]:ChangedCapture(typeForDecl(capture),call,recapture.type);
	if(!before.type||!recapture.type||!before.type.isSemEvaluated()||!recapture.type.isSemEvaluated()) return false;
	fd.changedCaptures[name]=before; // (the type does not mention the captures that change)
	auto from=typeAtDefinition(fd,before.type,true),to=typeAtDefinition(fd,recapture.type);
	auto joined=from&&to?isSubtype(to,from)?from:joinTypes(from,to):null;
	if(!joined){
		if(!known) fd.changedCaptures.remove(name);
		return false;
	}
	joined=widenUnions(joined,from);
	auto after=ChangedCapture(joined,before.call,before.captured,before.weakened);
	if(joined!=before.type){
		after.call=call;
		after.captured=recapture.type;
		after.weakened=true;
	}
	fd.changedCaptures[name]=after;
	if(!known||after.weakened&&joined!=before.type) fd.captureTypesChanged=true;
	return true;
}
bool explainChangedCapture(Declaration decl,Scope sc){ // (`decl` has the value that a function starts with, of a capture that a recursive call captures with a changed value: why its type is weaker than where the function is defined, or why its value is not known, e.g., for its uncomputation)
	if(!decl) return false;
	auto vd=cast(VarDecl)decl.canonicalSource;
	if(!vd||!vd.splitFrom||!vd.loopExitSplit||!vd.name) return false;
	auto fsc=cast(FunctionScope)vd.scope_;
	auto c=fsc?fsc.fd.changedCaptures.getPtr(vd.name.id):null;
	if(!c||!c.call) return false;
	if(c.weakened&&c.captured) sc.note(format("capture `%s` has type `%s` when `%s` starts, as this recursive call captures it with type `%s`",vd.name,c.type,fsc.fd.name,c.captured),c.call.loc);
	else sc.note(format("the value of capture `%s` when `%s` starts is not known, as this recursive call captures a changed value",vd.name,fsc.fd.name),c.call.loc);
	return true;
}
bool explainChangedCaptures(Expression e,Scope sc){ // (of the variables of an expression whose type is not the expected one)
	bool r=false;
	if(e) foreach(id;e.freeIdentifiers) if(id.meaning) r|=explainChangedCapture(id.meaning,sc);
	return r;
}
private void startsWithChanged(FunctionDef fd,Declaration capture,Declaration version_){ // (`version_`: of `capture` at the start of `fd`)
	auto type=fd.startType(capture);
	auto vd=type?cast(VarDecl)version_:null;
	if(!vd||vd is capture) return;
	vd.vtype=type;
	vd.cutDerivation(); // (not the value at the definition of the function)
}
}else bool explainChangedCaptures(Expression e,Scope sc){ return false; }
void resetFunction(FunctionDef fd,FunctionDef cause)in{
	//imported!"util.io".writeln("RESETTING: ",fd," FROM ",cause);
	assert(!fd.isSemFinal());
}do{
	static if(language==silq) if(fd.readsReplacedComponent) fd.reanalyzedAfterComponentRead=true; // (with the captures of the earlier analysis, see `functionDefSemantic`)
	auto crepls=fd.scope_.allComponentReplacements();
	foreach(i,crepl;crepls){ // reset component replacements
		static assert(is(typeof(crepl):T*,T));
		crepl.constRead=null;
		if(!crepl.read) continue;
		if(auto id=getIdFromComponent(crepl.read)){
			if(id.scope_&&id.scope_.isNestedIn(fd.fscope_))
				crepl.read=null;
		}
	}
	if(fd.sealed) fd.unseal();
	assert(!!fd.origBody_);
	fd.body_=fd.origBody_.copy();
	auto newfscope_=new FunctionScope(fd.scope_,fd);
	fd.sstate=SemState.initial;
	fd.tainted=false; // tainted is per-analysis-pass; finalPassDone is sticky
	fd.deferredSpecificityCheck=false; // reset for re-analysis
	foreach(p;fd.params){
		p.splitInto=[];
		p.earlyForgotten=null;
		p.forgottenBeforeEarlyReturn=null;
		static if(language==silq) p.outOfScopeCause=null;
		assert(p.scope_ is fd.fscope_);
		p.scope_=null;
		newfscope_.insert(p);
	}
	Declaration[] ncapturedDecls;
	MapX!(Declaration,Identifier[]) ncaptures;
	foreach(capture;fd.capturedDecls){ // undo consumption of captures
		capture.splitInto=capture.splitInto.filter!(x=>!x.scope_.isNestedIn(fd.fscope_)).array;
		bool consumed=fd.isConsumedCapture(capture);
		static if(language==silq) if(consumed&&capture.name&&capture.name.id in fd.consumingCaptures&&capture.scope_)
			if(auto efd=fd.scope_.getFunction()) if(!capture.scope_.isNestedIn(efd.fscope_))
				consumed=false;
		static if(language==silq) if(capture.name&&capture.name.id in fd.changedCaptures&&fd.isConsumedCapture(capture)&&!fd.scope_.canInsert(capture.name.id)){ // (a classical variable that the earlier analysis did not consume before the function defined it again, see `Scope.checkCaptureRedefinition`: consumed from the start, as by a use there)
			auto use=mk!Identifier(fd.captures[capture][0].loc,capture.name.id);
			use.scope_=newfscope_;
			use.moved=true;
			auto fscope=fd.fscope_,captures=fd.captures,capturedDecls=fd.capturedDecls;
			fd.fscope_=newfscope_;
			fd.captures=ncaptures;
			fd.capturedDecls=ncapturedDecls;
			auto version_=newfscope_.lookup(use,false,false,Lookup.consuming,null);
			ncaptures=fd.captures;
			ncapturedDecls=fd.capturedDecls;
			fd.fscope_=fscope;
			fd.captures=captures;
			fd.capturedDecls=capturedDecls;
			if(version_&&!cast(DeadDecl)version_&&version_.scope_ is newfscope_){
				newfscope_.unconsume(version_);
				startsWithChanged(fd,capture,version_);
				use.meaning=version_;
				use.type=use.typeFromMeaning;
				use.constLookup=false;
				propErr(use.meaning,use);
				use.setSemCompleted();
				continue;
			}
		}
		if(consumed&&fd.scope_.canInsert(capture.name.id)){
			assert(capture.scope_ is fd.scope_); // TODO: ok?
			//imported!"util.io".writeln("INSERTING: ",capture);
			capture.scope_=null;
			fd.scope_.unconsume(capture);
			newfscope_.symtabInsert(capture);
		}
		auto loc=fd.captures[capture][0].loc;
		static if(language==silq) if(consumed) foreach(use;fd.captures[capture]) if(use.byRef||use.moved){ loc=use.loc; break; } // (where the function changes it, e.g., `s` in `s+=n;` after `if n==0 { return s; }`, which explains why it is not available after the function)
		auto id=mk!Identifier(loc,capture.getName);
		id.scope_=newfscope_;
		id.meaning=consumed?newfscope_.split(capture,id):capture;
		static if(language==silq) if(consumed) startsWithChanged(fd,capture,id.meaning);
		id.type=id.typeFromMeaning;
		id.constLookup=!consumed;
		propErr(id.meaning, id);
		id.setSemCompleted();
		propErr(id,fd);
		if(id.meaning){
			ncapturedDecls~=capture;
			ncaptures[capture]~=id;
		}
	}
	fd.fscope_=newfscope_;
	fd.captures=ncaptures;
	fd.capturedDecls=ncapturedDecls;
	fd.movedCaptures=[];
	static if(language==silq){ fd.componentCaptures=[]; fd.wholeAggregates=[]; } // (the analysis determines them again, see `captureComponent`)
	static if(language==silq) fd.numRecaptured=size_t.max;
	fd.context=null;
	fd.thisVar=null;
	evaluateAnnotationAgain(fd);
	prepareFunctionDef(fd,fd.scope_);
}
void resetFunctionDefsToUpdate()(FunctionDef fd){
	notifyDependents(fd);
}
void finalize()(FunctionDef fd){
	if(fd.isSemError()) return;
	//imported!"util.io".writeln("FINALIZING: ",fd," ",fd.ftype," ",fd.dependents.length," ",fd.numUpdatesPending);
	if(fd.ftypeFinal){
		fd.setSemCompleted();
		resetFunctionDefsToUpdate(fd);
	}else{
		fd.sstate=SemState.passive;
		if(fd.numUpdatesPending==0) resetFunctionDefsToUpdate(fd); // (it does not wait for other declarations, so its type does not change anymore)
		else finalizeClosure(fd);
	}
}
void finalizeClosure(FixedPointDeclaration start){ // (declarations that are analyzed and only wait for each other are final, e.g., recursive functions)
	static bool analyzed(FixedPointDeclaration d){
		if(d.typeFinal||d.isSemError()) return false;
		if(auto fd=cast(FunctionDef)d) return fd.sstate==SemState.passive||fd.sstate==SemState.completed;
		auto td=cast(ToplevelDefinition)d;
		return td&&td.sstate==SemState.passive&&!td.numActiveUpdates;
	}
	if(!analyzed(start)) return;
	FixedPointDeclaration[] set=[start];
	for(size_t i=0;i<set.length;i++)
		foreach(dep;set[i].dependents)
			if(analyzed(dep)&&!set.canFind(dep)) set~=dep;
	for(bool changed=true;changed;){
		changed=false;
		foreach_reverse(i,d;set){
			if(d.numUpdatesPending==set.count!(e=>e.dependents.canFind(d))) continue;
			set=set[0..i]~set[i+1..$]; // (it waits for a declaration outside of the set)
			changed=true;
		}
	}
	if(!set.canFind(start)) return;
	foreach(d;set){
		d.typeFinal=true;
		d.numUpdatesPending=0;
		d.dependents=d.dependents.filter!(dep=>!set.canFind(dep)).array;
	}
	foreach(d;set){
		if(auto fd=cast(FunctionDef)d) completeFunction(fd);
		else if(auto td=cast(ToplevelDefinition)d) completeToplevel(td);
	}
}
static if(language==psi)
void finalizeRetNames(FunctionDef fd){ // make the names of the return values distinct from each other and from the parameters (idempotent)
	foreach(ref n;fd.retNames){
		if(n is null) n="r";
		else n=n.stripRight('\'');
	}
	SetX!string vars;
	foreach(p;fd.params) vars[p.getName]=[];
	MapX!(string,int) counts1,counts2;
	foreach(n;fd.retNames)
		counts1[n] += 1;
	foreach(ref n;fd.retNames){
		if(counts1[n]>1){
			counts2[n] += 1;
			n~=lowNum(counts2[n]);
		}
		while(n in vars) n~="'";
		vars[n]=[];
	}
}
void notify(FunctionDef fd,FunctionDef ufd){
	if(fd.numUpdatesPending==0) return; // already finalized
	if(--fd.numUpdatesPending==0) completeFunction(fd);
	else if(fd.sstate==SemState.passive) finalizeClosure(fd);
}
void completeFunction(FunctionDef fd){ // (its type is final)
	if(fd.sstate==SemState.started||fd.evaluatingAnnotation) return; // semantic analysis is still active
	static if(language==silq) if(fd.erpStage==1&&fd.scope_&&!fd.isSemError()&&!fd.isSemFinal()){
		// early-return elimination, stage 2 (for functions that were tainted at the end of stage 1)
		fd.tainted=false;
		if(erpRewrite(fd)){
			fd.inferringReturnType=true;
			resetFunction(fd,fd);
			functionDefSemantic(fd,fd.scope_);
			return;
		}
	}
	fd.ftypeFinal=true;
	fd.inferringReturnType=false;
	fd.inferAnnotation=false;
	if(fd.sstate==SemState.passive&&annotationMismatch(fd)) return;
	static if(language==psi) finalizeRetNames(fd);
	if(fd.deferredSpecificityCheck&&!fd.finalPassDone&&fd.sstate==SemState.passive&&fd.scope_){ // (the checks deferred while the types were speculative)
		fd.tainted=false;
		fd.finalPassDone=true;
		fd.inferringReturnType=true;
		fd.deferredSpecificityCheck=false;
		resetFunction(fd,fd);
		functionDefSemantic(fd,fd.scope_);
		return;
	}
	finalize(fd);
}

FixedPointDeclaration[] reanalyzeInferringDependents(FunctionDef fd,FixedPointDeclaration[] dependents){ // (after the type of `fd` changed: its dependents whose types the analysis infers are analyzed again; returns those that wait for the next analysis of `fd`, see `holdDependents`)
	auto held=holdDependents(fd,dependents);
	FunctionDef[] reanalyzed; // (as in `reanalyzeDependents`)
	foreach(d;dependents){
		if(auto td=cast(ToplevelDefinition)d){
			reanalyzeToplevel(td,fd);
			continue;
		}
		auto ufd=cast(FunctionDef)d;
		if(!ufd) continue;
		if(ufd.isSemError()) continue;
		if(ufd is fd) continue;
		while(ufd&&ufd.isSemCompleted())
			ufd=enclosingFunction(ufd);
		if(ufd&&ufd.evaluatingAnnotation){ // (as in `reanalyzeDependents`)
			ufd.annotationScope=null;
			continue;
		}
		if(!ufd||ufd.sstate==SemState.started||ufd.isSemError()||(!ufd.inferringReturnType&&!ufd.inferAnnotation&&!ufd.tainted)) continue; // (as in `reanalyzeDependents`)
		if(reanalyzed.canFind(ufd)) continue;
		reanalyzed~=ufd;
		if(ufd.ftypeFinal){ // (all functions that only wait for each other are final before any of them is analyzed again, see `semantic`, e.g., `f` in `def main(){ return f(); }` for the elimination of the early returns of `f`, which can change its type)
			if(ufd.sstate==SemState.passive&&ufd.scope_) reanalyzePassiveFunction(ufd);
			continue;
		}
		assert(!!ufd.scope_);
		resetFunction(ufd,fd);
		//imported!"util.io".writeln("REANALYZING: ",ufd," ",ufd.ftype," BECAUSE OF ",fd," ",fd.ftype," ",dependents.length);
		auto nufd=functionDefSemantic(ufd,ufd.scope_);
		assert(nufd is ufd);
	}
	return held;
}
static if(language==silq)
private bool capturesRequireAnalysis(FunctionDef fd,size_t numBefore){ // (whether the function has to be analyzed again with the captures `fd.capturedDecls[numBefore..$]` from the start: not if it only reads classical variables, and its recursive calls know all of them. Otherwise, the body of a loop that is lowered would be analyzed 2ⁿ times in `n` nested loops)
	auto captures=fd.capturedDecls;
	if(captures.length==numBefore) return false;
	if(fd.numRecaptured<captures.length) return true;
	return captures[numBefore..$].any!((d){
		auto type=typeForDecl(d);
		return !type||!type.isClassical()||fd.isConsumedCapture(d);
	});
}
static if(language==silq)
private bool onlyReadsCaptures(FunctionDef fd,size_t numBefore){ // (whether the function is not recursive and only reads the variables `fd.capturedDecls[numBefore..$]`, among them quantum ones, which its analysis found: another analysis would not change its type, on which nothing depends yet. Otherwise, a function in `n` functions that read such variables would be analyzed 2ⁿ times)
	if(fd.capturedDecls.length==numBefore||fd.numRecaptured!=size_t.max||fd.dependents.length||fd.numUpdatesPending) return false;
	bool quantum=false;
	foreach(d;fd.capturedDecls[numBefore..$]){
		auto type=typeForDecl(d);
		if(!type||fd.isConsumedCapture(d)) return false;
		if(!type.isClassical()) quantum=true;
	}
	return quantum;
}
FunctionDef functionDefSemantic(FunctionDef fd,Scope sc){
	static if(language==silq){
		auto separate=!sc.getFunction();
		RefreshState state;
		if(separate){
			state=RefreshState.suspend();
			sc.handler.separate++;
		}
		scope(exit) if(separate){
			state.resume();
			sc.handler.separate--;
		}
	}
	static if(language==silq) for(;;){
		auto erroneousParameters=fd.params.map!(p=>p.isSemError()).array;
		auto typeConstBlocks=sc.saveTypeConstBlocks();
		auto errorsBefore=fd.errorsBeforeAnalysis;
		scope(exit) fd.errorsBeforeAnalysis=errorsBefore;
		try{
			auto r=functionDefSemanticImpl(fd,sc);
			restartForRefresh(sc);
			return r;
		}catch(RefreshRestart restart){ // (see `refreshAfterChange`)
			if(restart.fd !is fd) throw restart;
			sc.releaseTypeConstBlocks(typeConstBlocks,true); // (by the type that the interrupted analysis inferred, e.g., of `t` by `!𝔹^t !→ !ℕ`)
			if(fd.erpStage){ // (as for `ContinuationRestart`)
				if(fd.erpStage==2&&fd.erpOrigBody_) fd.origBody_=fd.erpOrigBody_; // (not rewritten where the analysis marked the function as erroneous)
				fd.erpStage=0;
				fd.keepLoops=false;
			}
			fd.errorsBeforeBody=-1;
			fd.sstate=SemState.started; // (the end of the analysis can have marked it as erroneous)
			foreach(i,p;fd.params) if(p.isSemError()&&!erroneousParameters[i]) p.sstate=SemState.completed; // (by an error that was not reported, e.g., that it is not consumed)
			if(fd.orderedRanges&&fd.openRanges){ // (see `assumeOrderedRanges`: the return type can be more precise now, e.g., `𝔹^m` instead of `⋃[n:!ℕ]. 𝔹^(if n≤m then m else n)`)
				fd.openRanges=fd.weakenedByRanges=fd.returnTypeNarrowed=false;
				fd.provedReturnType=null;
				if(!fd.rret) fd.ret=null;
				fd.ftype=null;
			}
			resetFunction(fd,fd);
		}
	}else return functionDefSemanticImpl(fd,sc);
}
private FunctionDef functionDefSemanticImpl(FunctionDef fd,Scope sc){
	//scope(exit) imported!"util.io".writeln("RETURNED: ",fd);
	if(fd.isSemCompleted()||fd.isSemError()) return fd;
	if(!fd.fscope_) fd=cast(FunctionDef)presemantic(fd,sc); // TODO: why does checking for fd.scope_ not work? (test3.slq)
	if(fd.isSemCompleted()||fd.body_&&fd.body_.isSemFinal()) return fd;
	if(fd.sstate==SemState.started) return fd; // only one active semantic analysis at one time
	if(!fd.isSemError()) fd.sstate=SemState.started;
	auto ftypeBefore=fd.ftype;
	auto numCapturesBefore=fd.capturedDecls.length;
	if(fd.annotationSource&&!fd.isSemError()) joinAnnotation(fd);
	fd.inferringReturnType|=!fd.ret;
	//imported!"util.io".writeln("STARTING: ",fd," ",fd.ftype," ",fd.ret," ",fd.rret," ",fd.inferringReturnType);
	if(!fd.ret){
		fd.ret=bottom;
		setFtype(fd,true);
	}
	if(fd.body_&&!fd.origBody_){ // (the copies of the original body that are analyzed copy it again: the original can share the literals, which the analysis of the body only annotates, and whose copies are fresh, e.g., the entries of a large table)
		Expression.CopyArgs oargs;
		oargs.mapExp=(Expression e,ref Expression.CopyArgs args)=>cast(LiteralExp)e&&!e.type?e:null;
		fd.origBody_=fd.body_.copy(oargs);
	}
	auto fsc=fd.fscope_;
	assert(!!fsc,text(fd));
	assert(fsc.allowsLinear());
	static if(language==silq) fsc.pendingBranchOrders=[];
	StmFlags bdyFlags;
	static if(language==silq) erpBeforeBody(fd); // early-return elimination, stage 1
	openParameters(fd,fsc);
	static if(language==silq) if(fd.returnTypeNarrowed) setFtype(fd,true); // (it needs the variables that the return type mentions, as for a declared one)
	static if(language==silq) auto narrowedBefore=fd.returnTypeNarrowed;
	if(fd.body_&&fd.body_.blscope_){
		static if(language==silq) auto lowersLoop=fd.lowersLoop;
		else enum lowersLoop=false;
		if(lowersLoop){ static if(language==silq){ knownParameters(fd); fd.body_.blscope_.facts=loopFunctionFacts(fd); } }
		else if(fd.elementOf) fd.body_.blscope_.facts=comprehensionFacts(fd);
		else if(Id.s!"silq-join" !in fd.attributes&&fd.scope_&&fd.scope_.getFunction()) fd.body_.blscope_.facts=closureFacts(fd);
		static if(language==silq) fd.body_.blscope_.facts~=parameterLengthFacts(fd);
	}
	static if(language==silq){
		fd.errorsBeforeBody=fd.errorsBeforeAnalysis=sc.handler.errorsHere; // (see `ast.looplowering.restartForContinuation` and `refreshAfterChange`)
		fd.annotationAssumed=false;
		CompoundExp bdy=null;
		try bdy=fd.body_?compoundExpSemantic(fd.body_,fsc,bdyFlags):null;
		catch(ContinuationRestart restart){ // (a loop needs the code after it as its continuation, which the early-return elimination provides: the function is analyzed again with it, see `ast.looplowering.continuationLoops`)
			if(restart.fd !is fd) throw restart;
			fd.errorsBeforeBody=-1;
			if(fd.erpStage==2){ // (the early-return elimination starts again with the original body, also for the conditionals around the loop)
				fd.origBody_=fd.erpOrigBody_;
				fd.erpStage=0;
			}
			resetFunction(fd,fd);
			return functionDefSemantic(fd,sc);
		}catch(AnnotationRestart restart){ // (the analysis weakened the annotation of the function after relying on the earlier one, see `restartForAnnotation`: the functions that depend on its type are analyzed again with the weaker one, then the function itself)
			if(restart.fd !is fd) throw restart;
			fd.errorsBeforeBody=-1;
			resetFunction(fd,fd);
			auto held=reanalyzeInferringDependents(fd,fd.dependents);
			auto r=functionDefSemantic(fd,sc);
			releaseDependents(held,fd);
			return r;
		}
		fd.errorsBeforeBody=-1;
	}else auto bdy=fd.body_?compoundExpSemantic(fd.body_,fsc,bdyFlags):null;
	fd.body_=bdy;
	fd.type=unit;
	if(bdy){
		propErr(bdy,fd);
		if(!definitelyReturns(bdy)){
			if(!fd.ret || fd.ret == unit || fd.inferringReturnType&&fd.ret==bottom){
				if(fd.inferringReturnType&&!fsc.valueReturned&&mayDivergeByError(bdy)) fsc.endByError=true; // (error recovery: e.g., for `def f(n:!ℕ){ while tqx(n) { n+=1; } }`, whose return type would be `⊥` for `while true`, see `returnTypeUnknown`)
				auto tpl=new TupleExp([]);
				tpl.loc=fd.loc;
				auto rete=mk!ReturnExp(fd.loc,tpl);
				fd.body_.s~=returnExpSemantic(rete,fd.body_.blscope_,bdyFlags);
			}else{
				if(!mayDivergeByError(bdy)) // (error recovery: e.g., after `if tqx(!a) { return x; }` for `a:⊥`, whose condition would not complete)
					sc.error("control flow might reach end of function (add return or assert(false) statement)",fd.loc);
				fd.setSemError();
			}
		}
	}
	if(!fd.ret){
		fd.ret=bottom;
		if(fd.rret) fd.unsealed=true;
	}
	fd.captureAnnotationReady=true;
	if(!setFtype(fd,true))
		fd.setSemError();
	static if(language==silq) fsc.clearConsumed();
	if(fd.ftype) foreach(id;fd.ftype.freeIdentifiers){
		if(!id.meaning){
			assert(id.isSemError()||isBuiltIn(id),text(id," ",id.sstate," ",fd.ftype," ",fd)); // (a special operator has no declaration, e.g., `__qabort` in a local function in the return type)
			continue;
		}
		typeConstBlockDecl(id.meaning,fd,sc);
	}
	if(bdy){
		if(fsc.merge(false,bdy.blscope_)||fsc.closeUnreachable(fd.scope_)) fd.setSemError();
	}else{
		fsc.forceClose();
	}
	static if(language==silq){ // (once the forgets in the branches are known)
		auto pendingBranchOrders=fsc.pendingBranchOrders;
		fsc.pendingBranchOrders=[];
		auto nerrors=sc.handler.errorsHere;
		foreach(p;pendingBranchOrders) imported!"ast.lastuse".checkBranchOrder(p.expand);
		if(sc.handler.errorsHere!=nerrors) fd.setSemError(); // (as for the errors of the analysis of the body: e.g., the final pass of the function does not report them again)
		restartForRefresh(sc);
		fd.errorsBeforeAnalysis=-1;
	}
	if(!fd.sealed) fd.seal();
	static if(language==silq){
		auto captureTypesChanged=fd.captureTypesChanged&&!fd.isSemError(); // (a recursive call captured a changed variable, or one of another type, see `captureChanged`)
		fd.captureTypesChanged=false;
		if(captureTypesChanged) fd.unsealed=true;
		auto readsCaptures=!captureTypesChanged&&!fd.isSemError()&&onlyReadsCaptures(fd,numCapturesBefore);
		auto narrowed=fd.returnTypeNarrowed&&!narrowedBefore&&!fd.isSemError();
		if(narrowed) fd.unsealed=true;
		else if(readsCaptures||fd.unsealed&&!captureTypesChanged&&!fd.isSemError()&&!fd.tainted&&fd.numRecaptured==size_t.max&&!fd.dependents.length&&!fd.numUpdatesPending&&!fd.capturedDecls[numCapturesBefore..$].any!(d=>fd.isConsumedCapture(d))) fd.unsealed=false; // (no analysis has used the type that it had before, nor does it depend on one that is not final; not a function that consumes captures, whose next analysis consumes them from the start)
	}else enum captureTypesChanged=false,narrowed=false;
	if(fd.unsealed||fd.numUpdatesPending!=0){
		fd.sealed=false;
		fd.unsealed=false;
		if(++fd.numInferenceRepetitions>astopt.inferenceLimit){ // TODO: make configurable
			sc.error("unable to determine return type for function",fd.loc);
			sc.note("you may need to manually annotate the return type, increase the `--inference-limit=...`, or write a different function",fd.loc);
			fd.setSemError();
		}
	}else{
		fd.ftypeFinal=true;
		fd.inferringReturnType=false;
		fd.inferAnnotation=false;
		fd.tainted=false;
		if(annotationMismatch(fd)) return fd;
	}
	static if(language==psi) finalizeRetNames(fd); // (the return values of nested functions are named even if `fd.ftypeFinal` is never set)
	auto dependents=fd.dependents;
	auto numCapturesAfter=fd.capturedDecls.length;
	static if(language==silq){
		// early-return elimination, stage 2: rewrite and analyze again, lowering loops
		bool erpSwitch(){
			if(!erpRewrite(fd)) return false;
			fd.inferringReturnType=true;
			resetFunction(fd,fd);
			return true;
		}
		if(fd.erpStage==1&&fd.ftypeFinal&&!fd.isSemFinal()&&!fd.tainted)
			if(erpSwitch()) return functionDefSemantic(fd,sc);
	}
	static if(language==silq) if(fd.captureReanalysis&&!fd.isSemFinal()){
		fd.captureReanalysis=false;
		resetFunction(fd,fd);
		return functionDefSemantic(fd,sc);
	}
	static if(language==silq) if(fd.readsReplacedComponent&&!fd.reanalyzedAfterComponentRead&&fd.ftypeFinal&&!fd.isSemFinal()){ // (whether it reads a replaced component or the aggregate that it captures depends on the captures, which its later code can add, e.g., `a` for `x:=a[0]; (a[1],a[2]):=(a[2],a[1]);` in a closure while `a[0]` is replaced: it is analyzed again with them, as a function whose type is inferred is, see `resetFunction`)
		resetFunction(fd,fd);
		return functionDefSemantic(fd,sc);
	}
	if(fd.ftypeFinal && !fd.finalPassDone && fd.deferredSpecificityCheck && !fd.isSemFinal() && !fd.tainted){
		fd.finalPassDone=true;
		fd.inferringReturnType=true;
		fd.deferredSpecificityCheck=false;
		resetFunction(fd,fd);
		return functionDefSemantic(fd,sc);
	}
	if(fd.ftypeFinal&&!captureTypesChanged) fd.setSemCompleted();
	static if(language==silq) auto capturesChanged=captureTypesChanged||!readsCaptures&&capturesRequireAnalysis(fd,numCapturesBefore);
	else auto capturesChanged=numCapturesAfter!=numCapturesBefore;
	if(!fd.isSemError()&&(fd.ftype!=ftypeBefore&&(ftypeBefore||dependents.length)||capturesChanged||narrowed)){
		//imported!"util.io".writeln("NOTIFYING: ",fd," ",ftypeBefore," ⇒ ",fd.ftype," ",numCapturesBefore," ⇒ ",numCapturesAfter);
		if(!fd.isSemFinal()) resetFunction(fd,fd);
		//imported!"util.io".writeln("end of ",fd," ftypeBefore: ",ftypeBefore," ftype: ",fd.ftype," equal: ",ftypeBefore==fd.ftype," to update: ",dependents);
		FixedPointDeclaration[] held=fd.ftype!=ftypeBefore?reanalyzeInferringDependents(fd,dependents):null;
		auto r=functionDefSemantic(fd,sc);
		releaseDependents(held,fd);
		return r;
	}
	static if(language==silq)
		if(fd.erpStage==1&&(!fd.tainted||fd.scope_&&fd.scope_.getFunction())) // (the captures of a nested function are only available now)
			if(erpSwitch()) return functionDefSemantic(fd,sc);
	finalize(fd);
	static if(language==silq){
		if(fd.sstate==SemState.passive){
			if(fd.numUpdatesPending==0) fd.tainted=false;
			if(fd.deferredSpecificityCheck && !fd.finalPassDone && !fd.isSemError() && fd.scope_ && !fd.tainted){
				fd.finalPassDone=true;
				fd.inferringReturnType=true;
				fd.deferredSpecificityCheck=false;
				resetFunction(fd,fd);
				return functionDefSemantic(fd,fd.scope_);
			}
			if(fd.erpStage==1&&!fd.tainted&&fd.scope_)
				if(erpSwitch()) return functionDefSemantic(fd,fd.scope_);
		}
	}
	return fd;
}

DatDecl datDeclSemantic(DatDecl dat,Scope sc){
	static if(language==silq) if(dat.isSemCompleted()) return dat;
	bool success=true;
	if(!dat.dscope_) presemantic(dat,sc);
	auto bdy=compoundDeclSemantic(dat.body_,dat.dscope_);
	assert(!!bdy);
	dat.body_=bdy;
	dat.type=unit;
	dat.setSemCompleted();
	return dat;
}

void determineType(ref Expression e,ExpSemContext context,void delegate(Expression) future,bool force,Location loc){
	if(e.type) return future(e.type);
	void handleFunctionDef(FunctionDef fd)in{
		assert(fd&&fd.scope_);
	}do{
		setFtype(fd,force);
		if(fd.ftype) return future(fd.ftype);
		if(!fd.ftypeFinal){
			fd.ftypeCallbacks~=future;
			markCallerTainted(context.sc,fd);
			//imported!"util.io".writeln("CALLBACK ADDED TO: ",fd," ",fd.ftype," ",fd.ftypeFinal," ",e.loc);
		}
	}
	if(auto le=cast(LambdaExp)e){
		assert(!!le.fd);
		if(!le.fd.scope_&&context.sc){
			le.fd.scope_=context.sc;
			le.fd=cast(FunctionDef)presemantic(le.fd,context.sc);
			assert(!!le.fd);
		}
		return handleFunctionDef(le.fd);
	}
	if(auto id=cast(Identifier)e)
		if(auto fd=cast(FunctionDef)id.meaning)
			if(fd.scope_)
				return handleFunctionDef(fd);
	if(!context.sc) return;
	e=expressionSemantic(e,context);
	return future(e.type);
}

static if(language==silq) private Expression withSizesOf(Expression type,Expression other){ // (`type`, a supertype of `other`, with the lengths of `other` for its arrays, e.g., `!ℕ^n` for `!ℕ[]` and `!𝔹^n`)
	auto vt=cast(VectorTy)type,ovt=cast(VectorTy)other;
	if(vt&&ovt) return vectorTy(withSizesOf(vt.next,ovt.next),vt.num);
	auto at=cast(ArrayTy)type;
	if(at&&ovt) return vectorTy(withSizesOf(at.next,ovt.next),ovt.num);
	auto oat=cast(ArrayTy)other;
	if(at&&oat) return arrayTy(withSizesOf(at.next,oat.next));
	auto tt=cast(TupleTy)type,ott=other.isTupleTy();
	if(!tt||!ott||tt.length!=ott.length) return type;
	return tupleTy(iota(tt.length).map!(i=>withSizesOf(tt[i],ott[i])).array);
}
static if(language==silq) bool usesOwnType(FunctionDef fd){ return fd.numUpdatesPending||fd.numRecaptured!=size_t.max||fd.dependents.canFind!(d=>d is fd); } // (e.g., a recursive function, whose calls depend on the return type found so far)
static if(language==silq) private bool isRecursive(FunctionDef fd){ // (as far as the analysis has found, also through other functions)
	if(fd.numRecaptured!=size_t.max) return true;
	FixedPointDeclaration[] reached=[fd];
	for(size_t i=0;i<reached.length;i++) foreach(d;reached[i].dependents){
		if(d is fd) return true;
		if(!reached.canFind!(x=>x is d)) reached~=d;
	}
	return false;
}
ReturnExp returnExpSemantic(ReturnExp ret,Scope sc,ref StmFlags flags){
	ret.scope_=sc;
	if(ret.isSemCompleted()) return ret;
	if(ret.sstate==SemState.started) return ret;
	flags|=StmFlags.classicalReturn;
	ret.sstate=SemState.started;
	ret.type=bottom();
	auto fd=sc.getFunction();
	if(!fd){
		sc.error("return statement must be within function",ret.loc);
		ret.setSemError();
		return ret;
	}
	static if(language==silq) erpBeforeReturn(ret,sc);
	auto context=expSemContext(sc,ConstResult.no,InType.no);
	static if(language==silq) bool quantumControlled=sc.quantumControlled||!!(flags&StmFlags.quantumReturn);
	static if(language==silq) auto typeConstBlockSave=sc.saveTypeConstBlocks();

	Expression visibleReturnType(Expression type){ // (without the local variables of the function, as far as possible)
		static if(language==silq){
			scope hidden=(Declaration d)=>isBodyLocal(fd,d)||unavailableAt(d,sc)||fd.lowersLoop&&fd.params.any!(p=>p is d&&!p.isConst);
			scope available=(Declaration d)=>!unavailableAt(d,sc);
			type=withKnownSizes(type,hidden,available); // (at the `return`: the body of the function of a loop runs for each iteration, so its scope does not know the values)
		}
		type=sanitize(type,fd.fscope_); // (the facts of the scope of the `return` do not hold for the other values that the function returns, see `BlockScope.facts`)
		static if(language==silq) if(type)
			if(auto visible=eliminateVariables(type,hidden,available,available)) // (the type of the function cannot mention its local variables, as for the merge of a block whose `const` locals a type mentions, nor parameters that the body consumes, which the values of type variables can mention, nor those that the call of the function of a loop moves, e.g., `m'` for `g:𝟙 → 𝔹^(n'+m')` that `do{ g:=λ(){ … }; n=3; }while c<3 { m+=1; }` leaves live, which would then be `const`)
				if(!quantumControlled||!visible.hasClassicalComponent()) type=visible; // (e.g., the length of an array is classical)
		static if(language==psi) if(type)
			if(auto visible=eliminateVariables(type,(Declaration d)=>isBodyLocal(fd,d))) type=visible;
		return type;
	}
	Expression withoutPartTypes(Expression type){
		type=weakenPartTypes(type,(Declaration d)=>isBodyLocal(fd,d)||fd.params.any!(p=>p is d.canonicalSource));
		return type?withNaturalSubtractions(type):null; // (as the facts of the body do not hold for the uses of the type of the function, e.g., for `def f(n:!ℕ){ assert(n>0); return vector(n-1,0); }`)
	}
	static if(language==silq){
		auto infersFromHere=fd.inferringReturnType&&fd.fscope_&&!fd.lowersLoop&&(fd.fscope_.returned.length||fd.ret&&isEmpty(fd.ret)); // (the return type only depends on the values that this analysis found)
		Declaration[] goneAtReturn;
		auto retBefore=fd.ret;
		Expression typeFound=null;
		auto numReturned=infersFromHere?fd.fscope_.returned.length:0;
		void noteReturned(Expression type,Expression visible){
			if(!infersFromHere||!type||isEmpty(type)) return;
			auto facts=new BlockScope(null);
			facts.parent=sc;
			facts.facts=sc.visibleFacts();
			facts.isReturnFacts=true;
			fd.fscope_.returned~=ReturnedValue(withScope(type,facts,(Identifier id)=>true),visible,facts,goneAtReturn);
		}
		bool coversReturned(Expression type){ // (`type` is a type of the values of all earlier `return`s, e.g., `!ℕ^n` for `!ℕ^0` in the branch of `if n=0`)
			if(!infersFromHere||!fd.fscope_.returned.length||usesOwnType(fd)) return false;
			foreach(id;type.freeIdentifiers) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&isBodyLocal(fd,id.meaning)) return false;
			return fd.fscope_.returned.all!((ref r){
				foreach(id;type.freeIdentifiers) if(id.meaning&&r.gone.canFind!(d=>d is id.meaning.canonicalSource)) return false;
				return isSubtype(r.type,rescope(type,r.facts));
			});
		}
	}
	static if(language==silq) bool coercesReturn(Expression type){ // (a value of type `type` in the code that the early-return elimination rewrote, whose type before was `fd.ret` by facts that the rewritten code does not keep, see `FunctionDef.provedReturnType`)
		return type&&!isEmpty(type)&&!isSubtype(type,rescope(fd.ret,sc))&&typeExplicitConversion(type,fd.ret,TypeAnnotationType.coercion);
	}
	bool widenReturnType(Expression type){
		void changeReturnType(Expression nret){
			if(nret==fd.ret) return;
			if(fd.sealed) fd.unseal();
			fd.ret=nret;
			fd.ftype=null;
			setFtype(fd,true);
		}
		static if(language==silq){
			auto replaces=typeFound&&typeFound!=type&&infersFromHere&&!usesOwnType(fd)&&fd.ret!=retBefore; // (the value has another type now, e.g., a local function whose return type the analysis infers)
			typeFound=type;
			if(replaces){
				fd.ret=retBefore;
				fd.fscope_.returned=fd.fscope_.returned[0..numReturned];
			}
			scope(exit) if(replaces&&fd.ret==retBefore){ fd.ftype=null; setFtype(fd,true); }
			bool narrow(Expression type,Expression value,Expression joined){ // (to a type that is more precise than `joined`, the join of the types, if there is one)
				if(!infersFromHere||!type) return false;
				foreach(c;only(type,joined?withSizesOf(joined,type):type.getQuantum(),joined?withSizesOf(joined,fd.ret):fd.ret.getQuantum())){ // (e.g., also `!ℕ^n` for `!𝔹^n` and `!ℕ^1`)
					if(!c||joined&&isSubtype(joined,c)||!isSubtype(value,rescope(c,sc))||!coversReturned(c)) continue;
					MapSX!(Id,Expression) atStart; // (the parameters instead of their versions at this `return`, e.g., after a loop with an earlier `return`)
					foreach(id;c.freeIdentifiers) if(id.meaning) if(auto p=cast(Parameter)id.meaning.canonicalSource) if(p !is id.meaning&&fd.params.canFind!(x=>x is p)) atStart[id.id]=factUse(p,id.loc,fd.fscope_);
					if(atStart.length) c=c.substitute(atStart).eval();
					c=withJoinedSizes(c,fd.fscope_.returned.map!(r=>r.type).array,fd.fscope_.returned.map!(r=>cast(Scope)r.facts).array);
					if(fd.fscope_.returned.any!((ref r)=>!existsWith(c,r.type,r.facts))) continue; // (e.g., `n sub 1` in the branch of `if n=0`)
					fd.returnTypeNarrowed=true;
					changeReturnType(c);
					return true;
				}
				return false;
			}
			if(fd.provedReturnType&&fd.provedReturnType==fd.ret&&coercesReturn(type)) return true; // (see below)
		}
		if(fd.ret&&isSubtype(type,rescope(fd.ret,sc))){ // (e.g., `𝔹^1` for `𝔹^(n+1)` in the branch of `if n=0`)
			static if(language==silq) if(infersFromHere&&!isEmpty(type)){
				auto visible=withoutPartTypes(visibleReturnType(type));
				scope(exit) noteReturned(type,visible);
				if(visible&&visible!=fd.ret&&isSubtype(visible,fd.ret)&&narrow(visible,type,fd.ret)) return true; // (e.g., after `!ℕ[]` for `!ℕ^0` and `!ℕ^1` in the branches of `if n=0` and `if n=1`)
			}
			if(fd.inferringReturnType&&!isEmpty(type)) changeReturnType(withJoinedSizes(fd.ret,[type],[sc])); // (as for the branches of a conditional)
			return true;
		}
		static if(language==silq) auto value=type;
		if(!fd.inferringReturnType){
			//imported!"util.io".writeln("NOT INFERRING: ",fd);
			return false;
		}
		type=visibleReturnType(type);
		static if(language==silq) if(type){
			foreach(id;type.freeIdentifiers){ // (e.g., `n` in `uint[n]` after `move(n)`, as the parameters that a declared return type mentions are `const`)
				if(!id.meaning||isBodyLocal(fd,id.meaning)||!unavailableAt(id.meaning,sc)) continue;
				if(!ret.isSemError()) sc.error(format("type `%s` of return value depends on `%s`, which is no longer available here",type,id.name),ret.e.loc);
				ret.setSemError();
				break;
			}
		}
		type=withoutPartTypes(type);
		if(!fd.ret){
			fd.ret=type;
			setFtype(fd,true);
			return true;
		}
		static if(language==silq) scope(exit) noteReturned(value,type);
		if(auto nret=joinTypes(fd.ret,type)){
			static if(language==silq) if(nret!=type&&narrow(type,value,nret)) return true;
			nret=widenUnions(nret,fd.ret);
			static if(language==silq) if(infersFromHere) foreach(ref r;fd.fscope_.returned){ // (e.g., `𝔹^n` in the branch of `if n=0`, which has the type `!𝔹^0`, but not `!𝔹[]`)
				if(!r.visible||isSubtype(r.type,rescope(nret,r.facts))) continue;
				if(auto wider=joinTypes(nret,r.visible)) nret=widenUnions(wider,nret);
			}
			//imported!"util.io".writeln("WIDENTYPE: ",fd," ",fd.ret," ",type," ",nret);
			changeReturnType(nret);
			return true;
		}
		static if(language==silq) if(narrow(type,value,null)) return true; // (e.g., `!uint[n]` for `!uint[3]` in the branch of `if n=3`)
		static if(language==silq) if(conditionalTypes&&infersFromHere&&!isRecursive(fd)){ // (a common type of the types that the values have at the `return`s, e.g., `!ℕ` for `if x{ return f(x); } return 5;` where `f(x)` has the type `if x then !𝔹 else 𝟙`)
			Expression known(Expression type,Scope at){
				auto r=visibleReturnType(unfoldTypeVariables(rescope(type,at)));
				return r?withoutPartTypes(r):null;
			}
			auto nret=known(value,sc);
			foreach(ref r;fd.fscope_.returned) if(nret) if(auto t=known(r.type,r.facts)) nret=joinTypes(nret,t);
			if(nret){
				changeReturnType(nret);
				return true;
			}
		}
		return false;
	}
	static if(language==silq) if(sc.allowsLinear) ComponentRegrouping.consumeVariables(ret.e,sc);
	if(fd.inferringReturnType){
		determineType(ret.e,context,(ty){
			if(ret.e.isSemError()) return; // (error recovery: its type may not be known, see below)
			static if(language==silq){
				if(ty.hasClassicalComponent()&&quantumControlled){
					if(auto qty=ty.getQuantum())
						if(!isQNumeric(qty)) ty=qty;
				}
			}
			//imported!"util.io".writeln("WIDENING: ",fd," ",fd.ftype," ",ty);
			widenReturnType(ty);
			//imported!"util.io".writeln("WIDENED: ",fd," ",fd.ftype);
		},false,ret.e.loc);
	}
	ret.e=expressionSemantic(ret.e,context);
	propErr(ret.e,ret);
	static if(language==silq){
		if(infersFromHere&&!ret.e.isSemError()){
			foreach(p;fd.params) if(p.name&&unavailableAt(p,sc)) goneAtReturn~=p;
			foreach(d;fd.capturedDecls) if(d.name&&!d.isToplevelDeclaration()&&fd.isConsumedCapture(d)) goneAtReturn~=d.canonicalSource;
			foreach(ref r;fd.fscope_.returned[numReturned..$]) r.gone=goneAtReturn;
		}
		if(fd.rret&&fd.ret&&!ret.e.isSemError()&&ret.e.type&&!isSubtype(ret.e.type,fd.ret)) if(auto e=orderedAs(ret.e,context,(Expression type)=>isSubtype(type,fd.ret))) ret.e=e;
		if(fd.provedReturnType&&fd.provedReturnType==fd.ret&&!ret.e.isSemError()&&coercesReturn(ret.e.type)){
			ret.e=expressionSemantic(mk!TypeAnnotationExp(ret.e.loc,ret.e,fd.ret,TypeAnnotationType.coercion),context);
			propErr(ret.e,ret);
		}
	}
	if(auto fsc=fd.fscope_){
		if(ret.e.isSemError()) fsc.erroneousReturn=true;
		else fsc.valueReturned=true;
	}
	if(cast(CommaExp)ret.e){
		sc.error("use parentheses for multiple return values",ret.e.loc);
		ret.setSemError();
	}
	static if(language==silq){
		auto convertTy=fd.ret?fd.ret:ret.e.type;
		if(quantumControlled){
			bool ok=true;
			if(convertTy&&!isEmpty(convertTy)&&convertTy.hasClassicalComponent()){ // (not for `⊥`, e.g., the type of a call of a function whose return type is not known yet, which is analyzed again with it, see `subscribeToTypeUpdates`)
				ok=false;
				if(auto qtype=convertTy.getQuantum()){
					if(isType(qtype)){
						auto nrete=mk!TypeAnnotationExp(ret.e.loc,ret.e,qtype,TypeAnnotationType.annotation);
						ret.e=nrete;
						ret.e=expressionSemantic(ret.e,context);
						ok=true;
					}
				}
				if(!ok){
					sc.error("cannot return quantum-controlled classical value",ret.e.loc);
					ret.setSemError();
				}
			}
			if(ok) subscribeToTypeUpdates(fd,sc,ret.loc);
		}
	}
	if(ret.isSemError()){
		static if(language==silq) if(sc.returnEndsBranch()||sc.returnInBodyBlocks()){ // (error recovery: it still closes the scope, see `Scope.close`, otherwise the merge closes the branch as one that aborts, whose consumptions can make variables unavailable after the conditional, e.g., `v0` for `v0:=dup(a); t:=measure(v0); if c { a:=X(a); return (a,tq); } u:=!v0;`, and the code after it sees the variables as after a `return` without errors, e.g., not `b` in `if c { return (x,tqx); b:=3; }`)
			sc.clearConsumed();
			sc.releaseTypeConstBlocks(typeConstBlockSave,true);
			sc.close(ret);
		}
		return ret;
	}
	static if(language==silq){
		sc.clearConsumed();
		sc.releaseTypeConstBlocks(typeConstBlockSave,true); // (the value is converted to the return type, which does not mention local variables, e.g., `measure[𝔹^n](x)`)
		erpBeforeClose(ret,sc);
	}
	static if(language==silq){
		auto readBefore=readElements;
		scope(exit) readElements=readBefore;
		readElements=[];
		if(fd.elementOf&&fd.elementOf.fe.aggr.isContainer){
			Id[] names;
			if(auto pattern=fd.elementOf.fe.pattern){
				import ast.substitute: defineLhsBoundVarsImpl;
				defineLhsBoundVarsImpl(pattern,(id){ names~=id.id; return 0; });
			}else if(fd.params.length&&fd.params[0].name) names=[fd.params[0].name.id];
			if(ret.e&&!consumingUse([ret.e],names)) readElements=names;
		}
	}
	if(sc.close(ret)){
		if(fd.elementOf&&fd.elementOf.fe.aggr.isContainer) sc.note(format("the vector comprehension %s, so each element has to consume `%s`",consumesVector(fd.elementOf.fe.aggr.loc),fd.elementOf.fe.pattern?fd.elementOf.fe.pattern.toString():fd.elementOf.fe.var.toString()),fd.elementOf.fe.aggr.loc);
		else sc.note("at function return",ret.loc);
		ret.setSemError();
		return ret;
	}
	static if(language==silq) fd.fscope_.returnAnalyzed=true;
	if(fd.ret){
		assert(!!ret.e.type);
		if(!widenReturnType(ret.e.type)&&!(fd.ret&&convertsStated(ret.e,fd.ret))){ // (also with the witnesses of unions from the type that the program states for the value, see `statedType`)
			sc.error(format("`%s` is incompatible with return type `%s`",ret.e.type,fd.ret),ret.e.loc);
			explainNumericType(sc,ret.e,integralKind(fd.ret));
			explainChangedCaptures(ret.e,sc);
			explainConditions(sc,ret.e.loc,ret.e.type,fd.ret);
			ret.setSemError();
			return ret;
		}
	}else{
		ret.setSemError();
		return ret;
	}
	ret.type=.bottom;
	Expression[] returns;
	if(auto tpl=cast(TupleExp)ret.e) returns=tpl.e;
	else returns = [ret.e];
	static string getName(Expression e){
		string candidate(Expression e,bool allowNum=false){
			if(auto le=cast(LetExp)e) if(auto fwd=le.isForward(true)) return candidate(fwd,allowNum); // (e.g., forgets after last uses)
			if(auto id=cast(Identifier)e) return id.name;
			if(auto fe=cast(FieldExp)e) return fe.f.name;
			if(auto ie=cast(IndexExp)e){
				auto idx=candidate(ie.a,true);
				if(!idx) idx="i";
				auto low=toLow(idx);
				if(!low) low="_"~idx;
				auto a=candidate(ie.e);
				if(!a) return null;
				return a~low;
			}
			if(allowNum){
				if(auto v = e.asIntegerConstant())
					return text(v.get());
			}
			return null;
		}
		auto r=candidate(e);
		if(util.among(r.stripRight('\''),"delta","sum","abs","log","lim","val","⊥","case","e","π","pi")) return null;
		return r;
	}
	static if(language==psi){
		if(returns.length==fd.retNames.length){
			foreach(i,e;returns)
				if(auto n=getName(e)) fd.retNames[i]=n;
		}else if(returns.length==1){
			if(auto name=getName(returns[0]))
				foreach(ref n;fd.retNames) n=name;
		}
	}
	static if(language==silq) erpRecordReturn(ret,sc);
	return ret;
}


Expression typeSemantic(Expression expr, Scope sc, bool allowQNumeric=false)in{assert(!!expr&&!!sc);}do{
	if(expr.isSemError()) return null;
	assert(expr.isSemCompleted());
	if(isType(expr)||(allowQNumeric&&isQNumeric(expr))){
		auto type=expr.eval();
		// PSI carries the concrete type into translation. An alias whose
		// dependencies are no longer in scope remains opaque.
		static if(language==psi) type=unfoldTypeVariables(type);
		return rescope(type,sc); // (see `BlockScope.facts`)
	}
	if(!isType(expr)&&!(allowQNumeric&&isQNumeric(expr))){
		if(!allowQNumeric&&isQNumeric(expr)){
			sc.error(format("quantum `%s` cannot be used as a type",expr),expr.loc);
			if(auto ce=expr.eval().getClassical())
				sc.note(format("did you mean to write `%s`?",ce),expr.loc);
		}else{
			auto id=cast(Identifier)expr;
			if(id&&id.meaning){
				auto decl=id.meaning;
				sc.error(format("%s `%s` is not a type",decl.kind,decl.name),id.loc);
				if(!explainNotAType(id,decl,sc)) sc.note("declared here",decl.loc);
			}else{
				sc.error(format("expression of type `%s` cannot be used as a type",expr.type),expr.loc);
				if(auto tpl=cast(TupleExp)expr){
					if(tpl.e.all!(e=>(isType(e)||isQNumeric(e)))){
						sc.note(format("did you mean to write `%s`?",new TupleTy(tpl.e)),expr.loc);
					}
				}
			}
		}
		expr.setSemForceError();
		return null;
	}else return unwrap(expr.eval());
}

private T reportingErrorsOf(T)(Declaration decl,lazy T analyze){ // TODO: get rid of this
	if(!decl.isToplevelDeclaration()) return analyze;
	auto handler=decl.scope_.handler;
	auto suppress=handler.suppress;
	handler.suppress=0;
	handler.separate++;
	scope(exit){
		handler.suppress=suppress;
		handler.separate--;
	}
	return analyze;
}

Expression typeForDecl(Declaration decl){
	if(auto dat=cast(DatDecl)decl){
		if(!dat.dtype&&dat.scope_&&dat.sstate!=SemState.started) dat=cast(DatDecl)reportingErrorsOf(dat,presemantic(dat,dat.scope_));
		if(!dat.dtype) return null;
		assert(cast(AggregateTy)dat.dtype);
		static if(language==silq){
			auto ttype=dat.isQuantum?qtypeTy:typeTy;
		}else auto ttype=typeTy;
		if(!dat.hasParams) return ttype;
		foreach(p;dat.params) if(!p.vtype) return unit; // TODO: ok?
		assert(dat.isTuple||dat.params.length==1);
		auto pt=dat.isTuple?tupleTy(dat.params.map!(p=>p.vtype).array):dat.params[0].vtype;
		return productTy(dat.params.map!(p=>p.isConst).array,dat.params.map!(p=>p.getId).array,pt,ttype,true,dat.isTuple,CaptureAnnotation.const_,pure_,true);
	}
	if(auto vd=cast(VarDecl)decl){
		return vd.vtype;
	}
	if(auto fd=cast(FunctionDef)decl){
		if(fd.declaringParameters) return null;
		if(!fd.ftype||!fd.ftypeFinal) setFtype(fd,true);
		if((!fd.ftype||!fd.ftypeFinal)&&fd.scope_&&fd.sstate!=SemState.started&&!fd.evaluatingAnnotation) fd=reportingErrorsOf(fd,functionDefSemantic(fd,fd.scope_)); // (not during the evaluation of its own return type annotation, for which its return type is still `⊥`, see `annotationSource`)
		assert(!!fd);
		return fd.ftype;
	}
	if(cast(DeadDecl)decl) return null;
	return unit; // TODO
}

bool returnsOnEveryPath(Expression e,bool orAborts=false){ // (rather than aborting on some path: the HQIR continues after a branch that returns in the other branch, without merging the versions there, see `ItePartialReturn`, but merges them after one that aborts; `orAborts`: or aborts by `assert(false)` on the other paths, or does not exit a loop there, e.g., `while true { if k { return x; } }`, after which the code generator continues the other branch as well: `--remove-loops` lowers its returns to a conditional `return` followed by `assert(false)`, see `erpLoopExplicit`, or returns the call of the function that it lowers the loop to)
	if(cast(ReturnExp)e) return true;
	static if(language==silq) if(auto ae=cast(AssertExp)e) if(ae.forReturn) return true; // (see `AssertExp.forReturn`)
	if(orAborts&&cast(AssertExp)e) return definitelyReturns(e);
	if(auto ce=cast(CompoundExp)e){
		foreach(s;ce.s) if(auto r=returnPaths(s,orAborts)) return r==2; // (the first statement that definitely returns decides)
		return false;
	}
	if(auto ite=cast(IteExp)e) return ite.othw&&returnsOnEveryPath(ite.then,orAborts)&&returnsOnEveryPath(ite.othw,orAborts);
	if(orAborts&&definitelyReturns(e)){ // (a loop whose first iteration returns or aborts, or that does not exit)
		if(cast(WhileExp)e) return true;
		if(auto re=cast(RepeatExp)e) return returnsOnEveryPath(re.bdy,orAborts);
		static if(language==silq) if(auto dw=cast(DoWhileExp)e) return !definitelyReturns(dw.bdy)||returnsOnEveryPath(dw.bdy,orAborts);
	}
	return false;
}
private int returnPaths(Expression e,bool orAborts){ // (0 unless `definitelyReturns(e)`, then 2 if `returnsOnEveryPath(e,orAborts)`, else 1; in one walk of the blocks and conditionals that are not analyzed yet: asking both at each level takes about n^2 steps for a chain of n `else if` branches)
	if(e.type||!cast(CompoundExp)e&&!cast(IteExp)e) return definitelyReturns(e)?1+returnsOnEveryPath(e,orAborts):0; // (its type decides, or it is not a block or a conditional)
	if(auto ce=cast(CompoundExp)e){
		foreach(s;ce.s) if(auto r=returnPaths(s,orAborts)) return r;
		return 0;
	}
	auto ite=cast(IteExp)e;
	if(!ite.othw) return 0;
	auto then=returnPaths(ite.then,orAborts);
	return then?min(then,returnPaths(ite.othw,orAborts)):0;
}
bool containsReturn(CompoundExp ce){ // (on some path)
	foreach(x;ce.subexpressions) if(cast(ReturnExp)x) return true;
	return false;
}
void decideNeverTaken(IteExp ite){ // (the branch that a literal condition never takes, as written, see `IteExp.neverTaken`: none where it is empty, which stays as it is, see `statementSemanticImpl(IteExp)`, also where a transformation puts code into it before the analysis, e.g., the code after the conditional, see `guard` in `ast.looplowering.erpLoopExplicit`)
	if(ite.neverTaken>=0) return;
	ite.neverTaken=writtenLiteral(ite.cond,true)?2:writtenLiteral(ite.cond,false)?1:0;
	auto never=ite.neverTaken==1?ite.then:ite.neverTaken==2?ite.othw:null;
	if(ite.neverTaken&&(!never||!never.s.length)) ite.neverTaken=0;
}
bool writtenLiteral(Expression e,bool value){ // (`true` or `false` as written, also before the analysis, e.g., in a copy)
	if(auto id=cast(Identifier)e) return id.id==(value?Id.s!"true":Id.s!"false");
	if(!cast(LiteralExp)e) return false;
	auto v=e.asIntegerConstant();
	return v&&(v.get()!=0)==value;
}
bool isFalseAssert(Expression e){ // (`assert(false)`, also before its analysis, e.g., in a copy)
	auto ae=cast(AssertExp)e;
	return ae&&writtenLiteral(ae.e,false);
}
CompoundExp continuedBranch(IteExp ite){ // (a branch whose sibling returns on every path, or returns on some paths and aborts on the others: the code after the conditional runs as part of it, see `ItePartialReturn`; if it returns on some paths, the code generator continues it on the others, see `continuesPartially`)
	foreach(i,b;[ite.then,ite.othw]){
		auto o=i?ite.then:ite.othw;
		if(definitelyReturns(b)&&returnsOnEveryPath(b,true)&&containsReturn(b)&&!definitelyReturns(o)) return o;
	}
	return null;
}
bool mayDivergeByError(Expression e){ // (whether `e` may not complete only because of an error, e.g., in a condition, after which its end may not be reachable)
	if(auto ce=cast(CompoundExp)e) return ce.s.any!mayDivergeByError;
	if(auto we=cast(WhileExp)e) return we.cond.isSemError(); // (e.g., `while tqx { …; return x; }`, which may not terminate, as `while true`)
	if(auto re=cast(RepeatExp)e) return (re.num.isSemError()||isPositive(re.num))&&(definitelyReturns(re.bdy)||mayDivergeByError(re.bdy)); // (e.g., `repeat tqx(2) { return 1; }`, which may run)
	if(auto fe=cast(ForExp)e){ // (e.g., `for i in [0..tqx(n)) { return 1; }`)
		bool erroneousRange=false;
		if(auto r=fe.aggr.isRange()) erroneousRange=r.left&&r.left.isSemError()||r.right&&r.right.isSemError()||r.step&&r.step.isSemError();
		else if(auto c=fe.aggr.isContainer()) erroneousRange=c.e.isSemError();
		return erroneousRange&&(definitelyReturns(fe.bdy)||mayDivergeByError(fe.bdy));
	}
	static if(language==silq) if(auto dw=cast(DoWhileExp)e) return dw.cond.isSemError()||mayDivergeByError(dw.bdy); // (its body runs)
	if(auto ite=cast(IteExp)e){
		if(ite.cond.isSemError()) return true;
		return only(ite.then,ite.othw).all!(b=>b&&(definitelyReturns(b)||mayDivergeByError(b)));
	}
	if(auto ce=cast(CallExp)e) return returnTypeUnknown(ce); // (e.g., `foo()` for `def foo()⇒tqx(foo());`, see `callSemantic`)
	if(auto de=cast(DefineExp)e) if(auto ce=cast(CallExp)de.e2) return mayDivergeByError(ce);
	return false;
}
bool definitelyReturns(Expression e){
	if(e.type) return isEmpty(e.type);
	return dispatchStm!(definitelyReturnsImpl,definitelyReturnsImplDefault)(e);
}
private bool definitelyReturnsImpl(ReturnExp ret){
	return true;
}
private bool definitelyReturnsImpl(AssertExp ae){
	static if(language==silq) if(!ae.e.type) return writtenLiteral(ae.e,false); // (also before its analysis, as written, e.g., in a copy, whose literals have no types, and where `false` reads as `0`: a re-analysis of a copy decides as the original does, e.g., about `continuedBranch`)
	return isFalse(ae.e);
}
private bool definitelyReturnsImpl(ObserveExp oe){
	return isFalse(oe.e);
}
private bool definitelyReturnsImpl(CompoundExp ce){
	return ce.s.any!(x=>definitelyReturns(x));
}
private bool definitelyReturnsImpl(IteExp ite){
	return ite.othw && definitelyReturns(ite.then) && definitelyReturns(ite.othw); // (before its analysis, an `if` statement may lack the `else` branch)
}
private bool definitelyReturnsImpl(ForExp fe){
	/+auto lle=cast(LiteralExp)fe.left;
	auto rle=cast(LiteralExp)fe.right;
	if(lle && rle && lle.isInteger() && rle.isInteger()){ // TODO: parse values correctly
		ℤ l=ℤ(lle.lit.str), r=ℤ(rle.lit.str);
		l+=cast(long)fe.leftExclusive;
		r-=cast(long)fe.rightExclusive;
		return l<=r && definitelyReturns(fe.bdy);
	}+/
	return false;
}
private bool definitelyReturnsImpl(WhileExp we){
	static if(language==silq) if(!we.cond.type) return writtenLiteral(we.cond,true); // (as for `assert(false)`, e.g., a copy of a branch that returns on some path finds the loop before an `assert(false)` after it, as the original does, see `returnsOnEveryPath`)
	return isTrue(we.cond);
}
private bool definitelyReturnsImpl(RepeatExp re){
	static if(language==silq) if(!re.num.type){ // (as for `while true`)
		auto le=cast(LiteralExp)re.num;
		if(!le) return false;
		auto v=le.asIntegerConstant();
		return v&&v.get()>0&&definitelyReturns(re.bdy);
	}
	return isPositive(re.num) && definitelyReturns(re.bdy);
}
static if(language==silq)
private bool definitelyReturnsImpl(DoWhileExp dw){
	return definitelyReturns(dw.bdy)||(dw.cond.type?isTrue(dw.cond):writtenLiteral(dw.cond,true)); // (as for `while true`)
}
private bool definitelyReturnsImpl(WithExp we){
	return definitelyReturns(we.trans)||definitelyReturns(we.bdy)||we.itrans&&we.itrans.type&&definitelyReturns(we.itrans); // (e.g., the write-back of a component of type `⊥` after `x[0]+=2^(j,)[2]`, see `lowerIndexReplacement`)
}
Expression withType(WithExp we){
	return definitelyReturnsImpl(we)?bottom:unit;
}
private bool definitelyReturnsImpl(T)(T e)
	if(isOneOf!(T,AliasSeq!(CallExp,TypeAnnotationExp,CObserveExp,ForgetExp,FunctionDef,DatDecl,CommaExp,DefineExp))||is(T:AAssignExp))
{
	return false;
}
private bool definitelyReturnsImplDefault(Expression e){
	return false;
}

ReturnExp mayReturn(Expression e){
	return dispatchStm!(mayReturnImpl,mayReturnImplDefault)(e);
}
private ReturnExp mayReturnImpl(ReturnExp ret){
	return ret;
}
private ReturnExp mayReturnImpl(CompoundExp ce){
	foreach(s;ce.s)
		if(auto ret=mayReturn(s))
			return ret;
	return null;
}
private ReturnExp mayReturnImpl(IteExp ite){
	if(auto ret=mayReturn(ite.then)) return ret;
	if(auto ret=mayReturn(ite.othw)) return ret;
	return null;
}
private ReturnExp mayReturnImpl(ForExp fe){
	return mayReturn(fe.bdy);
}
private ReturnExp mayReturnImpl(WhileExp we){
	return isFalse(we.cond)?null:mayReturn(we.bdy);
}
private ReturnExp mayReturnImpl(RepeatExp re){
	return isZero(re.num)?null:mayReturn(re.bdy);
}
static if(language==silq)
private ReturnExp mayReturnImpl(DoWhileExp dw){
	if(auto ret=mayReturn(dw.bdy)) return ret;
	return dw.reset?mayReturn(dw.reset):null;
}
static if(language==silq)
private ReturnExp mayReturnImpl(WithExp we){
	return mayReturn(we.bdy);
}
private ReturnExp mayReturnImpl(T)(T e)
	if(isOneOf!(T,AliasSeq!(CallExp,TypeAnnotationExp,AssertExp,ObserveExp,CObserveExp,ForgetExp,FunctionDef,DatDecl,CommaExp,DefineExp))||is(T:AAssignExp))
{
	return null;
}
private ReturnExp mayReturnImplDefault(Expression e){
	return null;
}

static if(language==psi){
// A backend may check the signature without constructing a symbolic measure.
// Return a negative arity after reporting an error to the supplied handler.
static if(__traits(hasMember,astopt,"sampleFromArity")){
	private alias sampleArity=astopt.sampleFromArity;
}else{
import sym.dexpr;
struct VarMapping{
	DNVar orig;
	DNVar tmp;
}
struct SampleFromInfo{
	bool error;
	VarMapping[] retVars;
	DNVar[] paramVars;
	DExpr newDist;
}

import distrib; // TODO: separate concerns properly, move the relevant parts back to analysis.d
SampleFromInfo analyzeSampleFrom(CallExp ce,ErrorHandler err,Distribution dist=null){ // TODO: support for non-real-valued distributions
	Expression[] args;
	if(auto tpl=cast(TupleExp)ce.arg) args=tpl.e;
	else args=[ce.arg];
	if(args.length==0){
		err.error("expected arguments to sampleFrom",ce.loc);
		return SampleFromInfo(true);
	}
	auto literal=args[0].asStringConstant();
	if(!literal){
		err.error("first argument to sampleFrom must be string literal",args[0].loc);
		return SampleFromInfo(true);
	}
	VarMapping[] retVars;
	DNVar[] paramVars;
	DExpr newDist;
	static struct Parsed{ DNVar[] retVars,paramVars; DExpr newDist; }
	static MapSX!(string,Parsed) cache; // (the same literals are analyzed repeatedly)
	if(auto parsed=cache.getPtr(literal.get())){
		foreach(orig;parsed.retVars)
			retVars~=VarMapping(orig,dist?dist.getTmpVar("__tmp"~orig.name):null);
		paramVars=parsed.paramVars;
		newDist=parsed.newDist;
	}else{
		import util.hashtable;
		HSet!(string,(a,b)=>a==b,a=>typeid(string).getHash(&a)) names;
		try{
			import sym.dparse;
			auto parser=DParser(literal.get());
			parser.skipWhitespace();
			parser.expect('(');
			for(bool seen=false;parser.cur()!=')';){
				parser.skipWhitespace();
				if(parser.cur()==';'){
					seen=true;
					parser.next();
					continue;
				}
				auto orig=cast(DNVar)parser.parseDVar();
				if(!orig) throw new Exception("TODO");
				if(orig.name in names){
					err.error(text("multiple variables of name \"",orig.name,"\""),args[0].loc);
					return SampleFromInfo(true);
				}
				if(!seen){
					auto tmp=dist?dist.getTmpVar("__tmp"~orig.name):null; // TODO: this is a hack
					retVars~=VarMapping(orig,tmp);
				}else paramVars~=orig;
				parser.skipWhitespace();
				if(!";)"[seen..$].canFind(parser.cur())) parser.expect(',');
			}
			parser.next();
			parser.skipWhitespace();
			if(parser.cur()=='⇒') parser.next();
			else{ parser.expect('='); parser.expect('>'); }
			parser.skipWhitespace();
			newDist=parser.parseDExpr();
		}catch(Exception e){
			err.error(e.msg,args[0].loc);
			return SampleFromInfo(true);
		}
		cache[literal.get()]=Parsed(retVars.map!(x=>x.orig).array,paramVars,newDist);
	}
	if(dist){
		foreach(var;retVars){
			if(!newDist.hasFreeVar(var.orig)){
				err.error(text("pdf must depend on variable ",var.orig.name,")"),args[0].loc);
				return SampleFromInfo(true);
			}
		}
		newDist=newDist.substituteAll(retVars.map!(x=>cast(DVar)x.orig).array,retVars.map!(x=>cast(DExpr)x.tmp).array);
	}
	if(args.length!=1+paramVars.length){
		err.error(text("expected ",paramVars.length," additional arguments to sampleFrom"),ce.loc);
		return SampleFromInfo(true);
	}
	return SampleFromInfo(false,retVars,paramVars,newDist);
}

private ptrdiff_t sampleArity(CallExp ce,ErrorHandler err){
	auto info=analyzeSampleFrom(ce,err);
	return info.error ? -1 : cast(ptrdiff_t)info.retVars.length;
}
}

void inferImpure(Scope sc,Expression cause){
	FunctionDef reason=null;
	sc.restriction(reason);
	if(reason&&reason.inferAnnotation&&reason.annotation>Annotation.none){
		if(reason.sealed) reason.unseal();
		reason.weakenAnnotation(Annotation.none,cause);
		reason.ftype=null;
		setFtype(reason,true);
	}
}

Expression handleSampleFrom(CallExp ce,Scope sc,InType inType){
	auto context=expSemContext(sc,ConstResult.yes,inType);
	if(inType){
		sc.error("cannot use sampleFrom directly within type",ce.loc);
		ce.setSemError();
		return ce;
	}
	inferImpure(sc,ce);
	auto arity=sampleArity(ce,sc.handler);
	if(arity<0){
		ce.setSemError();
	}else{
		 // TODO: this special casing is not very nice:
		ce.type=arity==1?ℝ(true):tupleTy((cast(Expression)ℝ(true)).repeat(cast(size_t)arity).array);
	}
	if(auto tpl=cast(TupleExp)ce.arg) if(tpl.e.length){
		foreach(ref arg;tpl.e[1..$]){
			arg=expressionSemantic(arg,context.nestConst);
			propErr(arg,ce.arg);
		}
	}
	propErr(ce.arg,ce);
	return ce;
}
}else static if(language==silq){

Expression handleQuery(CallExp ce,ExpSemContext context){
	auto sc=context.sc;
	Expression[] args;
	if(auto tpl=cast(TupleExp)ce.arg) args=tpl.e;
	else args=[ce.arg];
	if(args.length==0){
		sc.error("expected argument to __query",ce.loc);
		ce.setSemError();
		return ce;
	}
	auto literal=args[0].asStringConstant();
	if(!literal){
		sc.error("first argument to __query must be string literal",args[0].loc);
		ce.setSemError();
		return ce;
	}
	auto makeStrLit(string s){
		Token tok;
		tok.type=Tok!"``";
		tok.str=s;
		auto nlit=New!LiteralExp(tok);
		nlit.loc=ce.loc;
		nlit.type=stringTy(true);
		nlit.constLookup=true;
		nlit.setSemCompleted();
		return nlit;
	}
	switch(literal.get()){
		case "dep":
			if(args.length!=2||!cast(Identifier)args[1]){
				sc.error("expected single variable as argument to \"dep\" query", ce.loc);
				ce.setSemError();
				break;
			}else{
				auto id=cast(Identifier)args[1];
				assert(!!id);
				if(!id.meaning){
					DeadDecl[] failures;
					id.meaning=lookupMeaning(id,Lookup.probing,context.sc,false,&failures);
					if(id.meaning){
						propErr(id.meaning,id);
						id.type=id.typeFromMeaning;
						if(id.type) id.setSemCompleted();
						else id.setSemError();
					}else undefinedIdentifierError(id,failures,sc);
				}
				auto dep="{}";
				if(id.isSemCompleted){
					auto dependency=sc.getDependency(id);
					if(dependency.isTop) dep="⊤";
					else dep=dependency.dependencies.to!string;
				}
				return makeStrLit(dep);
			}
		case "type":
			if(args.length!=2){
				sc.error("expected single expression as argument to \"type\" query", ce.loc);
				ce.setSemError();
				break;
			}else{
				args[1]=expressionSemantic(args[1],context.nestConst);
				return makeStrLit(text(args[1].type));
			}
		case "conversion":
			if(args.length!=3){
				sc.error("expected two expressions as arguments to \"conversion\" query", ce.loc);
				ce.setSemError();
				break;
			}else{
				args[1]=typeSemantic(args[1], sc, true);
				args[2]=typeSemantic(args[2], sc, true);
				return makeStrLit(text(typeExplicitConversion!true(args[1], args[2], TypeAnnotationType.coercion)));
			}
		default:
			sc.error(format("unknown query \"%s\"",literal.get()),args[0].loc);
			ce.setSemError();
			break;
	}
	return ce;
}

}
