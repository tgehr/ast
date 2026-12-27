// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.reverse;
import astopt;

import std.conv,std.format,std.algorithm,std.range,std.exception;
import ast.lexer,ast.scope_,ast.expression,ast.type,ast.declaration,ast.semantic_,ast.error,util;
import ast.callfailure: explainArgumentCount;
import ast.conversion: typeExplicitConversion;
import util.tuple:Q=Tuple,q=tuple;
import util: SetX;

bool isEmptyTupleTy(Expression ty){
	return isSubtype(ty,unit)&&isSubtype(unit,ty); // TODO: improve?
}

Expression constantExp(size_t l){
	Token tok;
	tok.type=Tok!"0";
	tok.str=to!string(l);
	auto r=new LiteralExp(tok);
	r.type=l<=1?Bool(true):ℕt(true);
	r.setSemCompleted();
	return r;
}

static if(language==silq)
Identifier getDup(Location loc,Scope isc){
	return getPreludeSymbol("dup",loc,isc);
}

bool isClassicalExp(Expression e){
	static if(language==silq) return e.type&&e.subexpressions.all!(x=>!x.type||x.type.isClassical())&&e.isQfree()&&!e.consumes;
	else return true;
}

private bool isOnlyClassical(Expression type){ return type&&type.isClassical()&&!type.mayBeQuantum(); } // (not, e.g., `𝟙` or `𝔹^0`)
bool isForgettableCallLhs(CallExp ce){
	if(auto ft=cast(FunTy)ce.e.type){
		bool base=ft.isSquare==ce.isSquare&&ft.annotation>=Annotation.qfree&&(ft.nargs||isEmptyTuple(ce.arg));
		static if(language==silq) return base&&(ft.isConstForReverse.all||isClassicalExp(ce));
		else return base&&ft.isConstForReverse.all;
	}
	return false;
}

enum LowerDefineFlags{
	none=0,
	createFresh=1,
	reverseMode=2,
}

Expression knownLength(Expression e,bool ignoreType){ // TODO: version that returns bool
	Expression res;
	scope(exit) if(res) res.loc=e.loc;
	if(auto let=cast(LetExp)e) if(auto fwd=let.isForward(false)) return knownLength(fwd,ignoreType);
	if(auto vec=cast(VectorExp)e) return res=constantExp(vec.e.length);
	if(auto tpl=cast(TupleExp)e) return res=constantExp(tpl.e.length);
	if(auto cat=cast(CatExp)e){
		auto a=cat.e1.knownLength(ignoreType);
		auto b=cat.e2.knownLength(ignoreType);
		if(a&&b){
			if(auto x=a.asIntegerConstant()) if(auto y=b.asIntegerConstant()) return res=LiteralExp.makeInteger(x.get()+y.get()); // (e.g., such that the parts of a tuple in `(l,m)~[q]~r:=x` keep the types of its components)
			res=new AddExp(a,b);
			propErr(a,res);
			propErr(b,res);
			if(a.type&&b.type){
				res.type=arithmeticType!false(a.type,b.type);
				if(!res.type) res.setSemError();
			}
			if(res.type&&a.isSemCompleted()&&b.isSemCompleted())
				res.setSemCompleted();
			return res;
		}
	}
	if(auto tae=cast(TypeAnnotationExp)e){
		Expression knownLengthType(Expression t){
			if(auto une=cast(UNotExp)t)
				return knownLengthType(une.e);
			if(auto vec=cast(VectorTy)t)
				return vec.num;
			if(auto tt=t.isTupleTy())
				return res=constantExp(tt.length);
			if(auto pow=cast(PowExp)t)
				return pow.e2;
			if(auto ty=cast(TypeofExp)t){
				if(auto sl=cast(SliceExp)ty.e){
					res=new NSubExp(sl.r,sl.l);
					propErr(sl.r,res);
					propErr(sl.l,res);
					if(sl.r.type&&sl.l.type){
						res.type=nSubType(sl.r,sl.l);
						if(!res.type) res.setSemError();
					}
					if(res.type&&sl.r.isSemCompleted()&&sl.l.isSemCompleted())
						res.setSemCompleted();
					return res;
				}
			}
			return null;
		}
		if(auto l=knownLengthType(tae.t))
			return l;
		return knownLength(tae.e,ignoreType);
	}
	if(!ignoreType&&e.type){
		if(auto vec=cast(VectorTy)e.type)
			return vec.num;
		if(auto tt=e.type.isTupleTy())
			return res=constantExp(tt.length);
	}
	return null;
}

bool isEmptyTuple(Expression e){
	auto tpl=cast(TupleExp)e;
	return tpl&&tpl.length==0;
}

bool validDefLhs(LowerDefineFlags flags)(Expression olhs,Scope sc,bool unchecked,bool noImplicitDup){
	bool validDefEntry(Expression e){
		if(e.implicitDup){
			if(noImplicitDup){
				if(auto id=cast(Identifier)olhs)
					if(id.meaning&&id.meaning.isConst) // (a copy is analyzed again)
						return false;
			}else return false;
		}
		return cast(Identifier)e||cast(IndexExp)e||cast(SliceExp)e;
	}
	if(auto tpl=cast(TupleExp)olhs){
		if(noImplicitDup){
			static bool writesBack(Expression e){
				auto id=cast(Identifier)unwrap(e);
				return id&&id.meaning;
			}
			if(tpl.e.any!writesBack) return false;
		}
		return tpl.e.all!validDefEntry;
	}
	if(auto cat=cast(CatExp)olhs) return validDefEntry(unwrap(cat.e1))&&validDefEntry(unwrap(cat.e2))
		                              &&(knownLength(cat.e1,true)||knownLength(cat.e2,true));
	if(auto ce=cast(CallExp)olhs){
		static if(language==silq){
			if(isPrimitiveCall(ce))
				return false;
			if(isBuiltInCall(cast(CallExp)unwrap(ce.e)))
				return false;
		}
		auto f=ce.e, ft=cast(ProductTy)f.type;
		if(!ft) return false;
		if(ce.isSquare!=ft.isSquare) return false;
		static if(language==silq){
			if(ce.checkReverse&&!unchecked){
				auto r=reverseCallRewriter(ft,ce.loc);
				if(r.movedType.hasClassicalComponent()){
					return false;
				}
			}
		}
		// if(!equal(ft.isConst,ft.isConstForReverse)) return false; // TODO: can we completely rewrite away isConstForReverse?
		if((ft.nargs||isEmptyTuple(ce.arg))&&iota(ft.nargs).all!(i=>ft.isConstForReverse[i])){
			auto tpl=cast(TupleExp)ce.arg;
			auto tt=ft.dom.isTupleTy;
			return !tpl||tt&&tpl.length==tt.length;
		}
		if(iota(ft.nargs).all!(i=>!ft.isConstForReverse[i]))
			return validDefEntry(ce.arg);
		assert(ft.isTuple);
		auto tpl=cast(TupleExp)ce.arg;
		if(!tpl||ft.nargs!=tpl.length) return false;
		return iota(ft.nargs).all!(i=>ft.isConstForReverse[i]||validDefEntry(tpl.e[i]));
	}
	if(auto tae=cast(TypeAnnotationExp)olhs){
		if(tae.annotationType==TypeAnnotationType.coercion&&cast(CallExp)tae.e
		   &&validDefLhs!flags(tae.e,sc,unchecked,noImplicitDup))
			return true;
	}
	return validDefEntry(olhs);
}

static if(language==silq)
ReverseCallRewriter reverseCallRewriter(FunTy ft_,Location loc,bool[] constForReverse=null){
	auto r=ReverseCallRewriter(ft_,loc);
	r.constForReverse=constForReverse?constForReverse:ft_.isConstForReverse.array;
	with(r){
		constTuple=constIndices.walkLength!=1||movedIndices.empty&&ft.isTuple;
		movedTuple=movedIndices.walkLength!=1||constIndices.empty&&ft.isTuple;
		constType=constTuple?tupleTy(constIndices.map!(i=>ft.argTy(i)).array):ft.argTy(constIndices.front);
		movedType=movedTuple?tupleTy(movedIndices.map!(i=>ft.argTy(i)).array):ft.argTy(movedIndices.front);
		returnType=ft.cod;
		returnTuple=isEmptyTupleTy(returnType);
		return r;
	}
}

struct ReverseCallRewriter{
static if(language==silq):
	ProductTy ft;
	Location loc;
	bool constTuple,movedTuple,returnTuple;
	Expression constType,movedType,returnType;
	bool[] constForReverse; // (the parameters that the reversed function takes as inputs, see `ast.type.ProductTy.isConstForReverse`)
	@property constIndices()return scope{ return iota(ft.nargs).filter!(i=>constForReverse[i]); }
	@property movedIndices()return scope{ return iota(ft.nargs).filter!(i=>!constForReverse[i]); }
	@property bool constLast(){
		static bool constLastImpl(bool[] constForReverse){
			return constForReverse.length&&!constForReverse[0]&&constForReverse[$-1];
		}
		if(ft.isSquare){
			if(auto ft2=cast(FunTy)ft.cod){
				return constLastImpl(ft2.isConstForReverse.array);
			}else return false;
		}
		return constLastImpl(constForReverse);
	}
	@property bool innerNeeded(){
		return !(equal(ft.isConst,constForReverse)&&equal(constIndices,only(0))&&equal(movedIndices,only(1))&&ft.annotation==Annotation.mfree);
	}
	Q!(Expression,Expression) reorderArguments(TupleExp tpl)in{
		assert(ft.isTuple&&ft.nargs==tpl.length);
	}do{
		auto loc=tpl.loc;
		auto constArgs=constIndices.map!(i=>tpl.e[i]);
		auto movedArgs=movedIndices.map!(i=>tpl.e[i]);
		Expression constArg,movedArg;
		if(constTuple){
			constArg=new TupleExp(constArgs.array);
			constArg.loc=loc;
		}else constArg=constArgs.front;
		if(movedTuple){
			movedArg=new TupleExp(movedArgs.array);
			movedArg.loc=loc;
		}else movedArg=movedArgs.front;
		return q(constArg,movedArg);
	}
	Expression wrapInner(Expression f){
		auto loc=this.loc;
		auto names=only(freshName,freshName);
		auto params=makeParams(only(true,false),names,only(constType,movedType),loc);
		Expression unpackExp=null;
		Expression[] movedArgs;
		Expression[] constArgs;
		if(constTuple){
			constArgs=makeIndexLookups(names[0],iota(constIndices.walkLength),loc);
		}else{
			auto id=mk!Identifier(loc,names[0]);
			constArgs=[id];
		}
		if(movedTuple){
			auto unpackNames=movedIndices.map!((i)=>Id.intern("`arg_"~(ft.names[i]?ft.names[i].str:text(i))));
			auto unpackLhs=mk!TupleExp(loc,makeIdentifiers(unpackNames,loc));
			auto unpackRhs=mk!Identifier(loc,names[1]);
			if(!movedIndices.empty){ // TODO: get rid of this branch
				unpackExp=new BinaryExp!(Tok!":=")(unpackLhs,unpackRhs);
				unpackExp.loc=loc;
				movedArgs=makeIdentifiers(unpackNames,loc);
			}else{
				// TODO: remove this once classical move semantics is implemented
				unpackExp=new ForgetExp(unpackRhs,unpackLhs);
				unpackExp.loc=loc;
				movedArgs=[];
			}
		}else movedArgs=makeIdentifiers(only(names[1]),loc);
		auto nargs=new Expression[](ft.nargs);
		foreach(i,carg;zip(constIndices,constArgs)){
			assert(!nargs[i]);
			nargs[i]=carg;
		}
		foreach(i,marg;zip(movedIndices,movedArgs)){
			assert(!nargs[i]);
			nargs[i]=marg;
		}
		assert(nargs.all!(x=>!!x));
		Expression narg;
		bool isTuple=(constArgs.length!=0||movedTuple)&&(movedArgs.length!=0||constTuple);
		if(isTuple){
			narg=new TupleExp(nargs);
			narg.loc=loc;
		}else{
			assert(nargs.length==1);
			narg=nargs[0];
		}
		auto ce1=mk!CallExp(loc,f.copy,narg,ft.isSquare,false);
		Expression ret=mk!ReturnExp(loc,ce1);
		auto body_=mk!CompoundExp(loc,(unpackExp?[unpackExp]:[])~[ret]);
		auto le=makeLambda(params,true,false,ft.annotation,body_,loc);
		return le;
	}
	@property bool outerNeeded(bool simplify=true){
		return simplify&&(constTuple||returnTuple)||ft.isSquare||constLast;
	}
	Expression wrapOuter(Expression rev,bool simplify){
		if(!outerNeeded(simplify)) return rev;
		auto loc=this.loc;
		if(simplify&&(constTuple||returnTuple)){
			auto isConst=(bool[]).init;
			auto names=(Id[]).init;
			auto types=(Expression[]).init;
			void add(bool isConst_)(){
				static if(isConst_){
					alias isTuple=constTuple;
					alias type=constType;
					alias indices=constIndices;
				}else{
					alias isTuple=returnTuple;
					alias type=returnType;
				}
				if(isTuple){
					if(auto tpl=type.isTupleTy()){
						static if(isConst_){
							foreach(i,j;enumerate(indices)){
								isConst~=isConst_;
								names~=Id.intern("`arg_"~(ft.names[j]?ft.names[j].str:text(j)));
								types~=tpl[i];
							}
						}else{
							foreach(i;0..tpl.length){
								isConst~=isConst_;
								names~=freshName();
								types~=tpl[i];
							}
						}
						return;
					}
				}
				isConst~=isConst_;
				static if(isConst_){
					auto j=constIndices.front;
					names~=Id.intern("`arg_"~(ft.names[j]?ft.names[j].str:text(j)));
				}else names~=freshName();
				types~=type;
			}
			if(constLast){
				add!false();
				add!true();
			}else{
				add!true();
				add!false();
			}
			auto nparams=makeParams(isConst,names,types,loc);
			auto constArgs=makeIdentifiers(iota(isConst.length).filter!(i=>isConst[i]).map!(i=>names[i]),loc);
			auto constArg=constTuple?new TupleExp(constArgs):constArgs.front;
			constArg.loc=loc;
			auto movedArgs=makeIdentifiers(iota(isConst.length).filter!(i=>!isConst[i]).map!(i=>names[i]),loc);
			auto movedArg=returnTuple?new TupleExp(movedArgs):movedArgs.front;
			auto nnarg=new TupleExp([constArg,movedArg]);
			nnarg.loc=loc;
			auto ce2=mk!CallExp(loc,rev,nnarg,false,false);
			auto body2=makeLambdaBody(ce2,loc);
			bool isTuple=(constArgs.length!=0||returnTuple)&&(movedArgs.length!=0||constTuple);
			auto le2=makeLambda(nparams,isTuple,ft.isSquare,ft.annotation,body2,loc);
			return le2;
		}else{
			auto names=only(freshName,freshName);
			auto nparams=constLast ? makeParams(only(true,false).retro,names.retro,only(constType,returnType).retro,loc)
				: makeParams(only(true,false),names,only(constType,returnType),loc);
			auto nnargs=makeIdentifiers(names,loc);
			auto nnarg=mk!TupleExp(loc,nnargs);
			auto ce2=mk!CallExp(loc,rev,nnarg,false,false);
			auto body2=makeLambdaBody(ce2,loc);
			auto le2=makeLambda(nparams,true,ft.isSquare,ft.annotation,body2,loc);
			return le2;
		}
	}
}

Expression lowerDefine(LowerDefineFlags flags)(Expression olhs,Expression orhs,Location loc,Scope sc,bool unchecked,bool noImplicitDup,bool defer=false,Id[2][] old=null,NeedOld* needOld=null)in{
	assert(loc.line);
}do{
	if(auto le=cast(LetExp)olhs){
		if(auto fwd=le.isForward(false))
			return lowerDefine!flags(fwd,orhs,loc,sc,unchecked,noImplicitDup,defer);
		static if(language==silq&&(flags&LowerDefineFlags.reverseMode)) if(auto fwd=le.isForward(true)){ // (`let{ x:=e; forget(…); } in x`: recomputes the forgotten variables, then reverses `e`, see `resolveForgets`)
			Expression[] r;
			auto tpl=new TupleExp([]);
			tpl.type=unit;
			tpl.loc=loc;
			foreach_reverse(t;le.s.s[1..$]) foreach_reverse(u;uncomputed(t)) r~=lowerDefine!flags(u,tpl,loc,sc,unchecked,noImplicitDup,defer);
			r~=lowerDefine!flags(fwd,orhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
			auto res=mk!CompoundExp(loc,r);
			return res;
		}
	}
	if(auto le=cast(LetExp)orhs){
		if(auto fwd=le.isForward(false))
			return lowerDefine!flags(olhs,fwd,loc,sc,unchecked,noImplicitDup,defer);
	}
	enum createFresh=!!(flags&LowerDefineFlags.createFresh); // TODO: can we get rid of this?
	enum reverseMode=!!(flags&LowerDefineFlags.reverseMode);
	Expression res;
	scope(success) if(res){ res.loc=loc; }
	static if(createFresh) Expression nlhs;
	Expression lhs(){ // TODO: solve better
		static if(createFresh){
			if(nlhs) return nlhs;
			static if(language==silq) nlhs=reevaluationCopy(olhs); // (see `embeddedForgets`)
			else nlhs=olhs.copy();
			if(noImplicitDup){ // TODO: this is a hack
				void removeImplicitDup(Expression e,Expression o,bool inCall){ // (`o`: the original of `e`)
					if(cast(Identifier)e)
						if(!inCall||!o.type||!o.type.isClassical()) // (a classical argument of a reversed call is an input of the reversal, it is checked)
							e.implicitDup=false;
					if(auto tae=cast(TypeAnnotationExp)e){
						removeImplicitDup(tae.e,(cast(TypeAnnotationExp)o).e,inCall);
					}else if(auto tpl=cast(TupleExp)e){
						foreach(i,ne;tpl.e)
							removeImplicitDup(ne,(cast(TupleExp)o).e[i],inCall);
					}else if(auto let=cast(LetExp)e){
						if(auto fwd=let.isForward(false))
							if(auto ofwd=(cast(LetExp)o).isForward(false))
								removeImplicitDup(fwd,ofwd,inCall);
					}else if(auto ce=cast(CallExp)e){
						removeImplicitDup(ce.arg,(cast(CallExp)o).arg,true);
					}
				}
				removeImplicitDup(nlhs,olhs,false);
			}
			return nlhs;
		}else return olhs;
	}
	static if(createFresh) Expression nrhs;
	Expression rhs(){ // TODO: solve better
		static if(createFresh){
			if(!nrhs) nrhs=orhs.copy();
			return nrhs;
		}else return orhs;
	}
	Expression error(){
		res=new DefineExp(lhs,rhs);
		res.setSemError();
		return res;
	}
	static if(language==silq&&reverseMode) if(auto le=cast(LambdaExp)olhs){ // (uncomputes the copies of the quantum values that it captures, as for a local function)
		auto captureAnnotation=le.fd.ftype?le.fd.ftype.captureAnnotation:le.fd.getCaptureAnnotation();
		if(captureAnnotation==CaptureAnnotation.const_) return res=new ForgetExp(rhs,olhs.copy());
	}
	static if(reverseMode){
		if(!noImplicitDup&&cast(Identifier)olhs&&olhs.type&&olhs.type.isClassical()){
			lhs.implicitDup=true;
			lhs.byRef=false; // (a read, also of a copy of a use of a temporary by reference, which would consume it, e.g., `__tmp3` in `(c,d):=__tmp3` for `(xs,(c,d)):=f(xs,j)`)
			(cast(Identifier)lhs).moved=false; // (the classical value is checked, it remains available)
		}
	}
	static if(language==silq){
		if(auto le=cast(LetExp)olhs){
			if(!le.isForward(true)){
				static if(reverseMode) if(recomputable(le)) return res=new ForgetExp(rhs,lhs); // (e.g., for a conditional in it whose branches forget its locals)
				return res=lowerLetDefine(le,rhs,loc,sc,old,needOld);
			}
		}
	}
	static if(language==silq&&reverseMode) if(auto tae=cast(TypeAnnotationExp)olhs) if(tae.type&&tae.e.type&&!tae.type.isClassical()){ // (a classical value that becomes quantum, e.g., `n:uint[2]` for `n:!uint[2]`: the reversal has the classical value and forgets the quantum one)
		if(isOnlyClassical(tae.e.type)){
			auto value=cast(TypeAnnotationExp)lhs;
			foreach(x;value.e.subexpressions) if(auto id=cast(Identifier)x) if(!id.constLookup){
				id.implicitDup=true;
				id.byRef=false;
				id.moved=false;
			}
			return res=new ForgetExp(rhs,value);
		}
		auto tpl=cast(TupleExp)tae.e,tt=tae.type.isTupleTy();
		if(tpl&&tt&&tt.length==tpl.e.length&&iota(tpl.e.length).any!(i=>isOnlyClassical(tpl.e[i].type)&&!tt[i].isClassical())){ // (by component, e.g., `(n,x):uint[2]×𝔹`)
			auto ntpl=new TupleExp(iota(tpl.e.length).map!(delegate Expression(i){
				if(!tpl.e[i].type||tpl.e[i].type==tt[i]) return tpl.e[i];
				auto r=new TypeAnnotationExp(tpl.e[i],tt[i],TypeAnnotationType.annotation);
				r.type=tt[i];
				r.loc=tpl.e[i].loc;
				return r;
			}).array);
			ntpl.loc=tpl.loc;
			ntpl.type=tae.type;
			return res=lowerDefine!flags(ntpl,orhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
		}
	}
	static if(language==silq&&reverseMode) if(auto vec=cast(VectorExp)olhs) if(vec.type&&vec.e.any!(e=>isOnlyClassical(e.type))) if(auto next=vec.type.elementType) if(!next.isClassical()){ // (as above, e.g., `[n,x]` with `n:!𝔹` and `x:𝔹`)
		auto nvec=new VectorExp(vec.e.map!(delegate Expression(e){
			if(!isOnlyClassical(e.type)) return e;
			auto r=new TypeAnnotationExp(e,next,TypeAnnotationType.annotation);
			r.type=next;
			r.loc=e.loc;
			return r;
		}).array);
		nvec.loc=vec.loc;
		auto tuple=new TypeAnnotationExp(orhs,tupleTy(next.repeat(vec.e.length).array),TypeAnnotationType.coercion);
		tuple.type=tuple.t;
		tuple.loc=orhs.loc;
		auto ntpl=new TupleExp(nvec.e);
		ntpl.loc=vec.loc;
		ntpl.type=tuple.type;
		return res=lowerDefine!flags(ntpl,tuple,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
	}
	static if(language==silq&&reverseMode){
		auto bare=olhs;
		for(auto tae=cast(TypeAnnotationExp)bare;tae;tae=cast(TypeAnnotationExp)bare) bare=tae.e;
		bool lowered=cast(LetExp)bare||cast(IteExp)bare&&olhs.isSemCompleted(); // (a `let` expression, as above, or an analyzed conditional, also with type annotations: their blocks may forget variables that the reversal recomputes, see below)
	}else enum lowered=false;
	if(defer&&!cast(ForgetExp)olhs&&!lowered){
		static if(language==silq) return res=new DefineExp(reevaluationCopy(olhs),rhs); // (keeps implicit duplications of analyzed statements)
		else return res=new DefineExp(olhs.copy(),rhs); // (keeps implicit duplications of analyzed statements)
	}
	bool classicalReverse=false;
	static if(language==silq&&!(flags&LowerDefineFlags.reverseMode)) classicalReverse=isClassicalReverseCall(olhs,orhs);
	if(!classicalReverse&&validDefLhs!flags(olhs,sc,unchecked,noImplicitDup)){
		if(auto tpl=cast(TupleExp)olhs) if(!tpl.e.length&&(cast(CallExp)orhs||cast(ForgetExp)orhs)) return rhs;
		if(auto ce=cast(CallExp)lhs) ce.checkReverse&=!unchecked;
		static if(language==silq&&reverseMode) if(recomputesTransformation) if(auto ce=cast(CallExp)olhs) if(auto nce=cast(CallExp)lhs) if(auto ft=cast(FunTy)ce.e.type){ // (the recomputed classical values that the call consumes, which remain available)
			auto tpl=ft.isTuple?cast(TupleExp)unwrap(ce.arg):null,ntpl=tpl?cast(TupleExp)unwrap(nce.arg):null;
			void read(size_t i,Expression arg,ref Expression narg){
				if(ft.isConstForReverse[i]&&!ft.isConst[i]&&cast(Identifier)unwrap(arg)&&arg.type&&arg.type.isClassical()) narg=mk!CallExp(arg.loc,getDup(arg.loc,sc),narg,false,false);
			}
			if(ntpl&&tpl.length==ft.nargs&&ntpl.length==ft.nargs) foreach(i,ref narg;ntpl.e) read(i,tpl.e[i],narg);
			else if(!ft.isTuple&&ft.nargs==1) read(0,ce.arg,nce.arg);
		}
		return res=new DefineExp(lhs,rhs);
	}
	Expression forget(){ return res=new ForgetExp(rhs,lhs); }
	if(auto vec=cast(VectorExp)olhs){
		static if(language==silq){
			bool repeated(size_t i){
				auto id=cast(Identifier)unwrap(vec.e[i]);
				return id&&vec.e[0..i].any!((e){ auto oid=cast(Identifier)unwrap(e); return oid&&nameOf(oid)==nameOf(id); });
			}
			auto entries=createFresh&&iota(vec.e.length).any!repeated?vec.e:(cast(VectorExp)reevaluationCopy(vec)).e; // (analyzed entries are defined one by one, the last one first, see `validDefLhs`, e.g., for the inverse of `a:=[u,u]`, which moves `u` at its last use, and which the other entry checks)
			auto newLhs=new TupleExp(entries);
		}else auto newLhs=new TupleExp(vec.copy().e);
		newLhs.loc=olhs.loc;
		auto newRhs=orhs;
		if(auto aty=cast(ArrayTy)orhs.type){
			auto tty=tupleTy(aty.next.repeat(vec.e.length).array); // TODO: use vectorTy?
			newRhs=new TypeAnnotationExp(orhs,tty,TypeAnnotationType.coercion);
			newRhs.type=tty;
			newRhs.loc=orhs.loc;
		}
		return lowerDefine!flags(newLhs,newRhs,loc,sc,unchecked,noImplicitDup);
	}
	if(auto tpll=cast(TupleExp)olhs){
		auto tplr=mk!TupleExp(orhs.loc,iota(tpll.e.length).map!(delegate Expression(i)=>temporaryIdentifier(orhs.loc)).array);
		auto d1=lowerDefine!(flags&~LowerDefineFlags.createFresh)(tplr,rhs,loc,sc,unchecked,noImplicitDup);
		enforce(tpll.e.length==tplr.e.length);
		Expression[] es;
		foreach_reverse(i;0..tpll.e.length){
			es~=lowerDefine!flags(tpll.e[i],moveExp(tplr.e[i]),loc,sc,unchecked,noImplicitDup); // TODO: evaluation order of rhs okay?
		}
		if(es.any!(x=>!x)) return null;
		auto d2=mk!CompoundExp(loc,es);
		return res=new CompoundExp([d1,d2]);
	}
	if(cast(Identifier)olhs?isLiftedBuiltIn(olhs):isLiftedBuiltIn(lhs)){
		static if(createFresh){ // (`dup(e):=x` forgets `x` with the value of `e`, which the forget only reads, e.g., `forget(x=v[0])` for an implicit duplication of a component in a branch of a `with` transformation: a copy would remain)
			for(auto e=lhs;;){
				e.implicitDup=false;
				auto tae=cast(TypeAnnotationExp)e;
				if(!tae) break;
				e=tae.e;
			}
		}
		return forget();
	}
	static if(reverseMode) if(auto fe=cast(FieldExp)olhs) if(fe.type&&fe.type.isClassical()) return forget(); // (e.g., the reversal of `t:=f(x).length`, which checks the value)
	if(auto ce=cast(CallExp)olhs){
		if(isForgettableCallLhs(ce))
			return forget();
	}
	if(auto tae=cast(TypeAnnotationExp)olhs){
		if(auto ce=cast(CallExp)tae.e) if(tae.type&&ce.type&&!typeExplicitConversion(tae.type,ce.type,TypeAnnotationType.coercion)){ // (only the reversed call classicalizes: moved non-entry arguments are defined through temporaries)
			Expression[] unpacks;
			Expression entry(Expression arg){
				if(cast(Identifier)arg||cast(IndexExp)arg||cast(SliceExp)arg) return arg;
				auto tmp=mk!Identifier(arg.loc,freshName);
				auto use=tmp.copy();
				use.moved=true;
				unpacks~=lowerDefine!flags(arg,use,loc,sc,unchecked,noImplicitDup);
				return tmp;
			}
			Expression nce=ce;
			auto ft=cast(FunTy)ce.e.type, tpl=cast(TupleExp)ce.arg;
			if(ft&&ft.isSquare==ce.isSquare){
				Expression narg=ce.arg;
				if(!ft.isConstForReverse.any) narg=entry(ce.arg);
				else if(tpl&&!ft.isConstForReverse.all&&tpl.length==ft.nargs){
					narg=new TupleExp(iota(tpl.length).map!(i=>ft.isConstForReverse[i]?tpl.e[i]:entry(tpl.e[i])).array);
					narg.loc=tpl.loc;
				}
				if(unpacks.length){
					nce=new CallExp(ce.e,narg,ce.isSquare,ce.isClassical_);
					nce.loc=ce.loc;
				}
			}
			auto def=lowerDefine!flags(nce,orhs,loc,sc,unchecked,noImplicitDup);
			if(!unpacks.length) return def;
			return res=new CompoundExp([def]~unpacks);
		}
		static if(reverseMode){
			if(olhs.type){
				if(!orhs.type||orhs.type!=tae.e.type){
					auto newRhs=mk!TypeAnnotationExp(orhs.loc,rhs,tae.e.type,TypeAnnotationType.coercion);
					return lowerDefine!flags(tae.e,newRhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
				}else return lowerDefine!flags(tae.e,orhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
			}
		}
		Expression newRhs;
		if(tae.annotationType==TypeAnnotationType.coercion&&tae.e.type){
			newRhs=new TypeAnnotationExp(orhs,tae.e.type,tae.annotationType);
		}else{
			// TOOD: only do this if lhs is variable
			newRhs=new TypeAnnotationExp(orhs,tae.t,tae.annotationType);
		}
		newRhs.loc=orhs.loc;
		return lowerDefine!flags(tae.e,newRhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
	}
	if(auto ce=cast(CatExp)olhs){
		//scope(exit) imported!"util.io".writeln(olhs," := ",orhs," → ",res);
		auto l1=knownLength(ce.e1,false),l2=knownLength(ce.e2,false);
		if(!l1&&!l2){
			sc.error("concatenation of arrays of unknown length not supported as definition left-hand side",ce.loc);
			return error();
		}
		if(l1) l1=l1.copy();
		if(l2) l2=l2.copy();
		auto known1=knownLength(ce.e1,true),known2=knownLength(ce.e2,true);
		Expression[] stmts=[];
		auto ne1=ce.e1,ne2=ce.e2;
		auto ue1=unwrap(ne1),ue2=unwrap(ne2);
		auto valid1=cast(Identifier)ue1&&(noImplicitDup||!ue1.implicitDup),valid2=cast(Identifier)ue2&&(noImplicitDup||!ue2.implicitDup); // (consistent with `validDefLhs`)
		if(!valid1){
			auto tmpe1=mk!Identifier(ce.e1.loc,freshName);
			auto use1=tmpe1.copy();
			use1.moved=true;
			stmts~=lowerDefine!flags(ne1,use1,loc,sc,unchecked,noImplicitDup);
			ne1=tmpe1.copy();
			ne1.loc=ce.e1.loc;
		}
		if(!valid2){
			auto tmpe2=mk!Identifier(ce.e2.loc,freshName);
			auto use2=tmpe2.copy();
			use2.moved=true;
			stmts~=lowerDefine!flags(ne2,use2,loc,sc,unchecked,noImplicitDup);
			ne2=tmpe2.copy();
			ne2.loc=ce.e2.loc;
		}
		assert(l1||l2);
		if(!(known1&&valid1)&&l1){
			static if(reverseMode) ne1=unwrap(ne1); // TODO: ok?
			auto w1=mk!WildcardExp(ce.e1.loc);
			auto ty1=mk!PowExp(ce.e1.loc,w1,l1);
			auto tae1=new TypeAnnotationExp(ne1,ty1,TypeAnnotationType.coercion);
			tae1.fromElaboration=true;
			ne1=tae1;
			ne1.loc=ce.e1.loc;
		}
		if(!(known2&&valid2)&&l2){
			static if(reverseMode) ne2=unwrap(ne2); // TODO: ok?
			auto w2=mk!WildcardExp(ce.e2.loc);
			auto ty2=mk!PowExp(ce.e2.loc,w2,l2);
			auto tae2=new TypeAnnotationExp(ne2,ty2,TypeAnnotationType.coercion);
			tae2.fromElaboration=true;
			ne2=tae2;
			ne2.loc=ce.e2.loc;
		}
		auto nce=mk!CatExp(ce.loc,ne1,ne2);
		auto d=lowerDefine!flags(nce,orhs,loc,sc,unchecked,noImplicitDup);
		return res=new CompoundExp([d]~stmts);
	}
	if(auto fe=cast(ForgetExp)olhs){
		if(!fe.val){
			if(fe.var.type&&fe.var.type.isClassical()){
				return res=new CompoundExp([]); // TODO: this is a hack
			}
			sc.error("reversal of implicit forget not supported",fe.loc);
			return error();
		}
		auto tpl=cast(TupleExp)rhs;
		enforce(!tpl||tpl.length==0);
		auto val=fe.val;
		static if(language==silq) if(auto tae=fe.convertedValue?cast(TypeAnnotationExp)val:null) if(tae.type&&tae.e.type&&tae.type.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))){ // (the reversal does not have the witnesses that the type of the variable mentions, e.g., `n₍₀₎` for `(q,ks):=g(q,n); forget(ks=ls);` with `ks:!ℕ^(n₍₀₎+1)`: a value whose type is as precise keeps its type, as the coercion would lose the relation between the lengths, which the reversal of the definition of the variable needs)
			static Expression anyLength(Expression type){
				static bool local(Expression e){ return e.freeIdentifiers.any!(id=>!id.meaning||isUnionWitness(id.meaning)); }
				if(auto vt=cast(VectorTy)type) if(local(vt.num)) type=arrayTy(vt.next);
				return local(type)?null:type;
			}
			auto from=anyLength(tae.e.type),to=anyLength(tae.type);
			if(from&&to&&isSubtype(from,to)) val=tae.e;
		}
		static if(language==silq){
			auto dup=getDup(val.loc,sc);
			Expression nval=new CallExp(dup,reevaluationCopy(val),false,false);
		}else{
			Expression nval=val.copy();
		}
		nval.type=val.type;
		nval.loc=val.loc;
		bool opens=false; // (a value of a union type of which the type of the variable is a member, or which it contains: the definition opens it again, as the definition that the forget follows did, e.g., `w:=g(3,x)` with `g(3,x):⋃[n:!ℕ]. 𝔹^(n+1)`, for which the type of `w` is `𝔹^(n₍₀₎+1)`, with the witness of that opening; the reversal does not have that witness, so a coercion to that type, which it generalizes to `𝔹[]`, would lose the union, which the reversal of the definition packs again)
		static if(language==silq) opens=cast(UnionTy)nval.type&&fe.var.type&&(isSubtype(fe.var.type,nval.type)||isSubtype(nval.type,fe.var.type));
		if(nval.type!=fe.var.type&&!opens&&val is fe.val){
			nval=new TypeAnnotationExp(nval,fe.var.type,TypeAnnotationType.coercion);
			nval.type=fe.var.type;
			nval.loc=fe.val.loc;
		}
		Expression var=fe.var;
		static if(language==silq) if(opens||fe.var.type&&fe.var.type.isClassical()) if(auto id=cast(Identifier)fe.var) if(id.byRef){ // (the variable of an implicit forget refers to the declaration that it forgets, see `ast.lastuse`, which keeps its type: the definition defines the variable anew, from a value that it opens)
			auto nid=new Identifier(id.id);
			nid.loc=id.loc;
			var=nid;
		}
		auto def=lowerDefine!(flags&~LowerDefineFlags.reverseMode)(var,nval,loc,sc,unchecked,noImplicitDup,defer);
		static if(language==silq) if(opens) if(auto names=reopenedWitnessNames(fe.var.type,cast(UnionTy)nval.type)){ // (the definition declares the witnesses of its opening under the names of those of the definition that the forget follows, which the reversed code mentions, e.g., `n₍₀₎` in `w[n₍₀₎+1-1]`, the analyzed `w[w.length-1]`, see `ast.semantic_.lengthWithoutUse`)
			auto de=cast(DefineExp)def;
			if(!de) if(auto ce=cast(CompoundExp)def) foreach(st;ce.s) if(auto cde=cast(DefineExp)st) if(auto id=cast(Identifier)cde.e1) if(auto vid=cast(Identifier)fe.var) if(id.id==vid.id){ de=cde; break; }
			if(de&&!de.witnessNames.length) de.witnessNames=names;
		}
		auto arhs=rhs;
		if(orhs.type!=unit){
			arhs=new TypeAnnotationExp(arhs,unit,TypeAnnotationType.annotation);
			arhs.type=unit;
			arhs.loc=orhs.loc;
		}
		if(!tpl) return res=new CompoundExp([arhs,def]);
		return def;
	}
	static if(language==silq)
	if(string prim=isPrimitiveCall(olhs)) {
		auto oce=cast(CallExp)olhs;
		assert(!!oce);
		Expression newlhs, newrhs;
		switch(prim) {
			case null:
				break;
			case "dup":
				//dup(arg) := orhs
				//forget(orhs=arg);
				auto ce=cast(CallExp)lhs;
				assert(!!ce);
				return new ForgetExp(rhs, ce.arg);
			case "H", "X", "Y", "Z":
				//gate(arg) := orhs
				//arg := gate(orhs)
				newlhs=oce.arg;
				newrhs=new CallExp(oce.e, orhs, false, false);
				newrhs.loc=olhs.loc;
				break;
			case "P":
				//P(arg) := orhs
				//orhs; P(-arg)
				auto ce=cast(CallExp)lhs;
				assert(!!ce);
				auto negated=mk!UMinusExp(olhs.loc,ce.arg);
				auto reversed=mk!CallExp(olhs.loc,ce.e, negated, false, false);
				//return new CompoundExp([orhs, reversed]);
				return reversed;
			case "rZ":
				//rZ(arg[0], arg[1]) := orhs
				//orhs; rZ(-args[0], args[1])
				auto ce=cast(CallExp)lhs;
				assert(!!ce);
				auto argt = cast(TupleExp)ce.arg;
				if(!argt) {
					// TODO unpack?
					sc.error(format("cannot reverse primitive `%s`",prim),oce.e.loc);
					return error();
				}
				auto args = argt.e;
				assert(args.length==2);
				auto negated=mk!UMinusExp(olhs.loc,args[0]);
				auto reversed=new CallExp(ce.e, new TupleExp([negated, args[1]]), false, false);
				reversed.loc=olhs.loc;
				//return new CompoundExp([orhs, reversed]);
				return reversed;
			case "rX","rY":
				//rX(args[0], args[1]) := orhs
				//args[1] := rX(-args[0], orhs)
				auto argt = cast(TupleExp)oce.arg;
				if(!argt) {
					// TODO unpack?
					sc.error(format("cannot reverse primitive `%s`",prim),oce.e.loc);
					return error();
				}
				auto args = argt.e;
				assert(args.length==2);
				newlhs=args[1];
				auto negated=mk!UMinusExp(olhs.loc,args[0]);
				newrhs=new CallExp(oce.e, new TupleExp([negated, orhs]), false, false);
				newrhs.loc=olhs.loc;
				break; // DMD bug: does not detect if this is missing
			default:
				sc.error(format("cannot reverse primitive `%s`",prim),oce.e.loc);
				return error();
		}
		return lowerDefine!flags(newlhs,newrhs,loc,sc,unchecked,noImplicitDup);
	}
	static if(language==silq)
	if(auto ce=cast(CallExp)olhs){
		if(!ce.e.type){
			ce.e=expressionSemantic(ce.e,expSemContext(sc,ConstResult.yes,InType.no));
		}
		auto ft=cast(FunTy)ce.e.type;
		assert(!!ce);
		if(!ft) {
			if(ce.e.isSemError()){ // (error recovery: as for such a call on its own, e.g., `y` for `tqx(y)` in `id(tqx(y)):=1`, see `makeDeclaration`)
				void declareUndefined(Expression e){
					e=unwrap(e);
					if(auto id=cast(Identifier)e){
						if(!sc.lookup(id,false,true,Lookup.probing,null)&&sc.canInsert(id.id)) sc.insert(addVar(id.id,null,id.loc,sc));
					}else if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) declareUndefined(x);
					else if(auto ce2=cast(CallExp)e) declareUndefined(ce2.arg);
				}
				declareUndefined(ce.arg);
				return error();
			}
			sc.error("call to non-function not supported as definition left-hand side", ce.e.loc);
			return error();
		}
		bool needWrapper=false;
		if(ft.isSquare&&!ce.isSquare){
			if(auto ft2=cast(FunTy)ft.cod){
				ft=ft2;
				needWrapper=true;
			}else{
				sc.error("implicit function call not supported as definition left-hand side",ce.loc); // TODO?
				return error();
			}
		}
		if(!unchecked&&!needWrapper&&ft.annotation<Annotation.mfree){
			sc.error("reversed function must be `mfree`",ce.e.loc);
			explainAnnotation(sc,ce.e,Annotation.mfree);
			return error();
		}
		if(!unchecked&&!needWrapper&&!ft.isClassical){
			sc.error("quantum function call not supported as definition left-hand side",ce.loc); // TODO: support within reversed functions
			return error();
		}
		auto f=ce.e;
		auto r=reverseCallRewriter(ft,f.loc);
		if(!unchecked&&!needWrapper&&r.movedType.hasClassicalComponent()){
			sc.error("reversed function cannot have classical components in `moved` arguments", f.loc);
			return error();
		}
		Expression newlhs;
		Expression newarg;
		if(ft.isConstForReverse.all!(x=>x==ft.isConstForReverse[0])){
			if(!ft.isConstForReverse.any){
				if(cast(TupleExp)ce.arg){
					auto tmp=mk!Identifier(ce.arg.loc,freshName); // (with a location, which the definitions of the components from it use, e.g., of `if c then z else z` in `f(x,if c then z else z):=…`)
					newlhs=new CallExp(ce.e,tmp,ce.isSquare,ce.isClassical_);
					newlhs.loc=loc;
					auto def=lowerDefine!flags(newlhs,rhs,loc,sc,unchecked,noImplicitDup);
					auto argUnpack=lowerDefine!flags(ce.arg,tmp,loc,sc,unchecked,noImplicitDup);
					return res=new CompoundExp([def,argUnpack]);
				}else{
					newlhs=ce.arg;
					auto constArg=new TupleExp([]);
					constArg.loc=orhs.loc;
					newarg=new TupleExp([constArg,orhs]);
					newarg.loc=orhs.loc;
				}
			}else{
				newlhs=new TupleExp([]);
				newlhs.loc=ce.arg.loc;
				newarg=new TupleExp([ce.arg,orhs]);
				newarg.loc=ce.arg.loc.to(orhs.loc);
			}
		}else if(auto tpl=cast(TupleExp)ce.arg){
			assert(ft.isTuple);
			if(ft.nargs==tpl.length){
				auto constMovedArgs=r.reorderArguments(tpl); // note: this changes order of assertion failures. ok?
				newlhs=constMovedArgs[1];
				newarg=new TupleExp([constMovedArgs[0],orhs]);
				newarg.loc=constMovedArgs[0].loc.to(orhs.loc);
			}else{
				explainArgumentCount(ce,ft,tpl.length,sc);
				return error();
			}
		}else{
			sc.error("cannot match single tuple to function with mixed `const` and consumed parameters",ce.loc);
			return error();
		}
		auto checked=!unchecked;
		enum simplify=false, outerWanted=false;
		auto rev=getReverse(ce.e.loc,sc,Annotation.mfree,outerWanted);
		auto reversed=tryReverse(rev,ce.e,false,false,sc,checked,simplify);
		if(ce.e.isSemError()) return error();
		if(!reversed){
			auto ce2=mk!CallExp(ce.e.loc,rev,ce.e,false,false);
			ce2.checkReverse=checked;
			reversed=ce2;
		}
		auto newrhs=mk!CallExp(newarg.loc,reversed,newarg,ce.isSquare,ce.isClassical_);
		return lowerDefine!flags(newlhs,newrhs,loc,sc,unchecked,noImplicitDup);
	}
	static if(language==silq)
	if(auto vfe=cast(VectorForExp)olhs){
		static Expression dupVariableUses(Expression e,SetX!Id names,Scope sc){ // TODO: this is a hack
			Expression dupWrap(Expression e){
				auto ce=mk!CallExp(e.loc,getDup(e.loc,sc),e,false,false);
				return ce;
			}
			Expression rec(Expression e,out bool known){
				known=false;
				if(!e) return e;
				Expression recWrap(Expression e){
					bool k;
					auto r=rec(e,k);
					return k?dupWrap(r):r;
				}
				if(auto id=cast(Identifier)e){
					known=!!(id.id in names);
					return e;
				}
				if(cast(LiteralExp)e){
					known=true;
					return e;
				}
				if(auto tpl=cast(TupleExp)e){
					auto ks=new bool[](tpl.e.length);
					foreach(i,ref x;tpl.e) x=rec(x,ks[i]);
					if(tpl.e.length&&ks.all){ known=true; return e; }
					foreach(i,ref x;tpl.e) if(ks[i]) x=dupWrap(x);
					return e;
				}
				if(auto vec=cast(VectorExp)e){
					auto ks=new bool[](vec.e.length);
					foreach(i,ref x;vec.e) x=rec(x,ks[i]);
					if(vec.e.length&&ks.all){ known=true; return e; }
					foreach(i,ref x;vec.e) if(ks[i]) x=dupWrap(x);
					return e;
				}
				if(auto ce=cast(CallExp)e){
					ce.e=recWrap(ce.e);
					if(!ce.isSquare){
						if(auto tpl=cast(TupleExp)ce.arg){
							foreach(ref x;tpl.e) x=recWrap(x);
						}else ce.arg=recWrap(ce.arg);
					}
					return e;
				}
				if(auto tae=cast(TypeAnnotationExp)e){
					tae.e=rec(tae.e,known);
					return e;
				}
				if(auto idx=cast(IndexExp)e){
					bool ke,ka;
					idx.e=rec(idx.e,ke);
					idx.a=rec(idx.a,ka);
					known=ke&&ka;
					if(!known&&ke) idx.e=dupWrap(idx.e);
					return e;
				}
				if(auto sl=cast(SliceExp)e){
					bool ke;
					sl.e=rec(sl.e,ke);
					known=ke;
					return e;
				}
				if(auto ue=cast(AUnaryExp)e){
					ue.e=rec(ue.e,known);
					return e;
				}
				if(auto be=cast(ABinaryExp)e){
					bool k1,k2;
					be.e1=rec(be.e1,k1);
					be.e2=rec(be.e2,k2);
					known=k1&&k2;
					if(!known){
						if(k1) be.e1=dupWrap(be.e1);
						if(k2) be.e2=dupWrap(be.e2);
					}
					return e;
				}
				if(auto nvfe=cast(VectorForExp)e){
					bool shadowed=nvfe.fe.var&&nvfe.fe.var.id in names;
					if(nvfe.fe.pattern) nvfe.fe.pattern.freeVarsImpl((id){ if(id.id in names) shadowed=true; return 0; });
					if(auto nrange=nvfe.fe.aggr.isRange){
						nrange.left=recWrap(nrange.left);
						if(nrange.step) nrange.step=recWrap(nrange.step);
						nrange.right=recWrap(nrange.right);
					}else if(auto ncnt=nvfe.fe.aggr.isContainer())
						ncnt.e=recWrap(ncnt.e);
					if(!shadowed){
						bool kb;
						nvfe.fe.bdy.s[0]=rec(nvfe.fe.bdy.s[0],kb);
					}
					return e;
				}
				return e;
			}
			bool k;
			auto r=rec(e,k);
			return k?dupWrap(r):r;
		}
		if(auto range=vfe.fe.aggr.isRange){
			auto restId=mk!Identifier(orhs.loc,freshName());
			auto restDef=mk!DefineExp(loc,restId,rhs);
			auto xId=mk!Identifier(vfe.fe.bdy.s[0].loc,freshName());
			auto xTpl=new TupleExp([cast(Expression)xId]);
			xTpl.loc=xId.loc;
			auto peelLhs=mk!CatExp(xId.loc,xTpl,restId.copy());
			auto restUse=restId.copy();
			restUse.moved=true;
			auto peel=mk!DefineExp(xId.loc,peelLhs,restUse);
			auto bodyLhs=vfe.fe.bdy.s[0].copy();
			SetX!Id loopVarNames;
			if(vfe.fe.var) loopVarNames[vfe.fe.var.id]=[];
			if(vfe.fe.pattern) vfe.fe.pattern.freeVarsImpl((id){ loopVarNames[id.id]=[]; return 0; });
			bodyLhs=dupVariableUses(bodyLhs,loopVarNames,sc);
			auto xUse=xId.copy();
			xUse.moved=true;
			auto bodyDef=mk!DefineExp(bodyLhs.loc,bodyLhs,xUse);
			auto lbdy=new CompoundExp([cast(Expression)peel,bodyDef]);
			lbdy.loc=vfe.fe.bdy.loc;
			auto nrange=ForRange(range.leftExclusive,range.left.copy(),range.step?range.step.copy():null,range.rightExclusive,range.right.copy());
			auto nvar=vfe.fe.var?vfe.fe.var.copy():null;
			auto npat=vfe.fe.pattern?vfe.fe.pattern.copy():null;
			auto nfe=mk!ForExp(vfe.fe.loc,nvar,npat,ForAggregate(nrange),lbdy);
			auto unit=new TupleExp([]);
			unit.loc=loc;
			auto restFin=restId.copy();
			restFin.moved=true;
			auto fin=mk!DefineExp(loc,unit,restFin);
			return res=new CompoundExp([restDef,cast(Expression)nfe,fin]);
		}else if(auto cnt=vfe.fe.aggr.isContainer()){
			auto yid=mk!Identifier(orhs.loc,freshName());
			auto bodyLhs=vfe.fe.bdy.s[0].copy();
			auto yuse=yid.copy();
			yuse.loc=orhs.loc;
			yuse.moved=true;
			auto inner=mk!DefineExp(vfe.fe.bdy.s[0].loc,bodyLhs,yuse);
			Expression result;
			if(vfe.fe.pattern) result=vfe.fe.pattern.copy();
			else{
				assert(!!vfe.fe.var);
				result=vfe.fe.var.copy();
			}
			result.loc=vfe.fe.pattern?vfe.fe.pattern.loc:vfe.fe.var.loc;
			auto lstm=new CompoundExp([cast(Expression)inner]);
			lstm.loc=inner.loc;
			auto letExp=mk!LetExp(inner.loc,lstm,result);
			auto nbdy=new CompoundExp([cast(Expression)letExp]);
			nbdy.loc=vfe.fe.bdy.loc;
			auto nfe=mk!ForExp(vfe.fe.loc,yid,null,ForAggregate(ForContainer(rhs)),nbdy);
			auto nvfe=mk!VectorForExp(loc,nfe);
			return lowerDefine!flags(cnt.e,nvfe,loc,sc,unchecked,noImplicitDup);
		}else{
			sc.error("aggregate not supported in vector comprehension on definition left-hand side",vfe.fe.aggr.loc);
			return error();
		}
	}
	if(auto we=cast(WildcardExp)olhs){
		auto tmp=temporaryIdentifier(orhs.loc);
		auto de=mk!DefineExp(rhs.loc,tmp,rhs);
		auto fe=mk!ForgetExp(loc,tmp.copy(),null);
		return res=new CompoundExp([de,fe]);
	}
	if(auto ite=cast(IteExp)olhs){
		if(ite.then.s.length==1&&ite.othw&&ite.othw.s.length==1){
			auto tmp=temporaryIdentifier(orhs.loc);
			auto d1=lowerDefine!flags(tmp,orhs,orhs.loc,sc,unchecked,noImplicitDup);
			auto tpl=new TupleExp([]);
			tpl.type=unit;
			tpl.loc=ite.loc;
			Expression branch(CompoundExp b,bool noImplicitDup){
				auto d=lowerDefine!(flags|LowerDefineFlags.createFresh)(b.s[0],tmp,b.s[0].loc,sc,unchecked,noImplicitDup);
				static if(language==silq&&(flags&LowerDefineFlags.reverseMode)) if(b.blscope_){ // (recomputes the variables that the branch forgets at its end, then those that it forgets on entry, see `resolveForgets`)
					Expression[] r;
					foreach_reverse(u;uncomputationOf(b.exitUncomputation,b.blscope_.forgottenVars,b.loc)) r~=lowerDefine!flags(u,tpl,b.loc,sc,unchecked,noImplicitDup);
					r~=d;
					foreach_reverse(u;uncomputationOf(b.entryUncomputation,b.blscope_.forgottenVarsOnEntry,b.loc)) r~=lowerDefine!flags(u,tpl,b.loc,sc,unchecked,noImplicitDup);
					if(r.length>1){
						auto res=mk!CompoundExp(b.loc,mergeCompound(r));
						return res;
					}
				}
				return d;
			}
			auto nerrors=sc.handler.nerrors;
			auto dthen=branch(ite.then,noImplicitDup);
			auto dothw=branch(ite.othw,noImplicitDup);
			if(noImplicitDup&&sc.handler.nerrors==nerrors){ // (a branch cannot restore a variable that the other one does not restore: then both forget the copies of their implicit duplications instead, e.g., of `w` in `if c then w else e`)
				SetX!Id outer;
				foreach(id;ite.freeIdentifiers) outer.insert(nameOf(id));
				auto rthen=definedNames(dthen).filter!(n=>n in outer).array,rothw=definedNames(dothw).filter!(n=>n in outer).array;
				if(!rthen.all!(n=>rothw.canFind(n))||!rothw.all!(n=>rthen.canFind(n))){
					dthen=branch(ite.then,false);
					dothw=branch(ite.othw,false);
				}
			}
			static if(language==silq) auto cond=createFresh?reevaluationCopy(ite.cond):ite.cond;
			else auto cond=createFresh?ite.cond.copy():ite.cond;
			auto blthen=cast(CompoundExp)dthen;
			if(!blthen) blthen=new CompoundExp([dthen]);
			auto blothw=cast(CompoundExp)dothw;
			if(!blothw) blothw=new CompoundExp([dothw]);
			auto nite=mk!IteExp(ite.loc,cond,blthen,blothw);
			Expression[] hoisted;
			static if(language==silq&&(flags&LowerDefineFlags.reverseMode)) foreach_reverse(u;ite.uncomputation) hoisted~=lowerDefine!flags(u,tpl,ite.loc,sc,unchecked,noImplicitDup); // (the variables that both branches forget, see `resolveForgets`)
			return res=new CompoundExp([d1]~hoisted~[cast(Expression)nite]);
		}
	}
	sc.error("not supported as definition left-hand side",olhs.loc);
	return error();
}
// rev(x:=y;) ⇒ y:=x;
// rev(x:=H(y);) ⇒ H(y):=x; ⇒ y:=reverse(H)(x);
// rev(x:=dup(y);) ⇒ dup(y):=x; ⇒ ():=reverse(dup)(x,y) ⇒ ():=forget(x=dup(y));
// rev(x:=CNOT(a,b);) ⇒ CNOT(a,b):=x; ⇒ a:=reverse(CNOT)(x,b);

Expression lowerDefine(LowerDefineFlags flags)(DefineExp e,Scope sc,bool unchecked,bool noImplicitDup){
	if(e.isSemError()) return e;
	if(validDefLhs!flags(e.e1,sc,unchecked,noImplicitDup)){
		static if(language==silq&&!(flags&LowerDefineFlags.reverseMode)){
			if(!isClassicalReverseCall(e.e1,e.e2)) return null;
		}else return null;
	}
	return lowerDefine!flags(e.e1,e.e2,e.loc,sc,unchecked,noImplicitDup);
}

static if(language==silq)
bool isClassicalReverseCall(Expression lhs,Expression rhs){
	auto ce=cast(CallExp)lhs;
	if(!ce||ce.isSquare||!rhs||!rhs.type||!rhs.type.isClassical()) return false;
	if(!ce.e.type) return false;
	if(!ce.checkReverse) return false;
	if(auto tpl=cast(TupleExp)ce.arg) if(!tpl.length) return false;
	auto ft=cast(FunTy)ce.e.type;
	if(!ft||ft.isSquare||ft.annotation<Annotation.qfree||!ce.e.type.isClassical()) return false;
	if(!ft.isConstForReverse.any) return true;
	if(ft.isConstForReverse.all) return false;
	auto tpl=cast(TupleExp)ce.arg;
	if(!tpl||tpl.length!=ft.nargs) return false;
	foreach(i,arg;tpl.e)
		if(ft.isConstForReverse[i]&&!(arg.type&&arg.type.isClassical()))
			return false;
	return true;
}

static if(language==silq)
Expression lowerLetDefine(LetExp le,Expression orhs,Location loc,Scope sc,Id[2][] old=null,NeedOld* needOld=null,ABinaryExp update=null)in{ // (`update`: an update whose right-hand side is the `let` expression, e.g., `y⊕=(let{ a:=t; } in a⊕x)`, instead of a definition from `orhs`)
	assert(!le.isForward(true));
}do{
	enum unchecked=false,noImplicitDup=true;
	// let-pattern bodies are not analyzed; defer lowering of flipped defines to semantic analysis
	auto hoist=le.s.isSemCompleted(); // (the classical locals of an analyzed `let` are recomputed, as for a nested block, and the received values are checked against them)
	auto value=le.e;
	Expression[] tail;
	static if(language==silq){
		TypeAnnotationExp[] annotations;
		auto inner=le.e;
		for(auto tae=cast(TypeAnnotationExp)inner;tae;tae=cast(TypeAnnotationExp)inner){
			annotations~=tae;
			inner=tae.e;
		}
		if(auto fle=continuedLet(le)){ // (`let{ … } in let{ x:=e; forget(…); } in x`, also with a type annotation, e.g., for the result `s⊕0:𝔹`: its statements continue with those of the inner `let`, see `resolveForgets`)
			value=fle.e;
			foreach_reverse(tae;annotations){
				auto nv=mk!TypeAnnotationExp(tae.loc,value,tae.t.copy(),tae.annotationType);
				value=nv;
			}
			tail=fle.s.s;
		}
	}
	Id[] kept; // (the variables of the block that the result forgets, which the reversal of an update recomputes before it, see `resultForgets`)
	static if(language==silq) if(update) foreach(u;le.resultUncomputation) if(auto fe=cast(ForgetExp)u) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) kept~=nameOf(id);
	Expression mlhs=reevaluationCopy(value,null,kept),mrhs=orhs; // (see `embeddedForgets`)
	if(hoist) if(auto lt=cast(TupleExp)unwrap(value)) if(auto rt=cast(TupleExp)orhs) if(lt.length==rt.length){ // (without the classical variables of the enclosing block that it returns, e.g., `k` in `(y,k):=let { k+=1; … } in (z,k)`: the received version is the current one, which the reversal changes in place)
		Expression[] ls,rs;
		foreach(i;0..lt.length){
			auto li=cast(Identifier)lt.e[i],ri=cast(Identifier)rt.e[i];
			if(li&&ri&&li.type&&li.type.isClassical()&&nameOf(li)==nameOf(ri)&&!chain(le.s.s,tail).map!definedNames.joiner.canFind(nameOf(li))) continue;
			ls~=reevaluationCopy(lt.e[i]);
			rs~=rt.e[i];
		}
		if(ls.length&&ls.length<lt.length){
			Expression tuple(Expression[] es,Location l){
				if(es.length==1) return es[0];
				auto tpl=mk!TupleExp(l,es);
				return tpl;
			}
			mlhs=tuple(ls,value.loc);
			mrhs=tuple(rs,orhs.loc);
		}
	}
	Expression def,received=mrhs; // (the definition of the result, and the received value, which the renamings below leave alone)
	Expression[] pre;
	static if(language==silq) if(hoist&&mrhs is orhs&&!update){
		auto v=unwrap(value),nested=cast(LetExp)v;
		if(v.isSemCompleted()&&(cast(IteExp)v||nested&&!nested.isForward(true))){ // (an analyzed conditional or `let` expression, whose blocks may forget variables that its reversal recomputes, see `lowerDefine`)
			auto tmp=temporaryIdentifier(loc);
			auto bind=mk!DefineExp(loc,tmp,mrhs);
			pre=[bind];
			def=lowerDefine!(LowerDefineFlags.createFresh|LowerDefineFlags.reverseMode)(value,tmp.copy(),loc,sc,unchecked,noImplicitDup,true);
			received=null;
		}
	}
	if(!def){
		if(update) def=reevaluationCopy(update,(Expression x)=>x is le?mlhs:null); // (evaluated again, between the reversal of the block and the recomputation of its forgets, see below)
		else{
			def=new DefineExp(mlhs,mrhs);
			def.loc=loc;
		}
	}
	Id[] copied,excludedCopied; // (the classical variables of the enclosing block that the `let` expression changes and consumes: the reversal recomputes the changes on copies, as the enclosing block recomputes the versions before them)
	if(hoist){
		Id[] result,local;
		foreach(e;[value,update?update.e1:orhs]) foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) result~=nameOf(id); // (also a new version that the definition defines, e.g., `(y,k):=let { k+=1; … } in (z,0)`, which the enclosing block may recompute)
		foreach(s;mergeCompound(le.s.s~tail)){
			foreach(n;changedNames(s)) if(!copied.canFind(n)&&!local.canFind(n)&&!result.canFind(n)) copied~=n;
			local~=definedNames(s);
		}
		foreach(o;old) if(!copied.canFind(o[0])) copied~=o[0]; // (e.g., a variable of the enclosing block that it returns, see `NeedOld`)
	}
	Expression[] middle=[def];
	static if(language==silq){
		if(update) foreach(u;le.resultUncomputation) middle=reverseStatement(u,sc,unchecked,noImplicitDup,false,true)~middle;
		auto stmts=le.s.blscope_?uncomputationOf(le.s.entryUncomputation,le.s.blscope_.forgottenVarsOnEntry,le.s.loc)~le.s.s~tail:le.s.s~tail;
		if(le.s.blscope_) foreach(u;uncomputationOf(le.s.exitUncomputation,le.s.blscope_.forgottenVars,le.s.loc)){ // (the forgets after the result: the reversal recomputes their quantum variables before it uncomputes the result, as for the branches of a conditional, see `lowerDefine`)
			auto fe=cast(ForgetExp)u;
			if(fe&&forgottenVariables(fe).all!(v=>v.type&&v.type.isClassical())) stmts~=u;
			else middle=reverseStatement(u,sc,unchecked,noImplicitDup,false,true)~middle;
		}
	}else auto stmts=le.s.s;
	auto r=mk!CompoundExp(loc,reverseStatements(stmts,middle,sc,unchecked,noImplicitDup,hoist,true,hoist?middle.map!definedNames.joiner.array:null,null,copied,&excludedCopied,forgottenNames(le.s),needOld));
	static if(language==silq) if(hoist){
		renameLocals(le,r,received);
		if(copied.length){
			MapSX!(Id,Id) renames;
			Expression[] copies;
			foreach(n;copied){
				renames[n]=freshName();
				if(excludedCopied.canFind(n)) continue; // (its changes are reversed in place, but its current version is the one before them)
				auto src=old.find!(o=>o[0]==n);
				auto lhs=new Identifier(renames[n]),var=new Identifier(src.empty?n:src.front[1]);
				lhs.loc=var.loc=loc;
				auto rhs=mk!CallExp(loc,getDup(loc,sc),var,false,false);
				auto cpy=mk!DefineExp(loc,lhs,rhs);
				copies~=cpy;
			}
			walkIdentifiers(r,(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; },true,received);
			r.s=copies~r.s;
		}
	}
	r.s=pre~r.s;
	return r;
}

static if(language==silq)
Expression[] copiesOf(Expression r,Id[2][] old,Id[] excluded,Location loc,Scope sc){ // (renames the variables in `old` within the reversal `r` of a block to copies of their versions before it, except for the excluded ones, as in `lowerLetDefine`)
	MapSX!(Id,Id) renames;
	Expression[] copies;
	foreach(o;old){
		renames[o[0]]=freshName();
		if(excluded.canFind(o[0])) continue;
		auto lhs=new Identifier(renames[o[0]]),var=new Identifier(o[1]);
		lhs.loc=var.loc=loc;
		auto rhs=mk!CallExp(loc,getDup(loc,sc),var,false,false);
		auto cpy=mk!DefineExp(loc,lhs,rhs);
		copies~=cpy;
	}
	walkIdentifiers(r,(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; },true);
	return copies;
}

static if(language==silq)
void renameLocals(LetExp le,Expression r,Expression skip){ // (the reversal of a `let` expression is not scoped like it, e.g., two `let` expressions with locals of the same name)
	import ast.substitute: collectBoundNamesImpl;
	auto src=le.copy();
	SetX!Id bound,free;
	foreach(stmt;src.s.s) collectBoundNamesImpl(stmt,bound);
	src.freeVarsImpl((Identifier id){ free.insert(id.id); return 0; });
	MapSX!(Id,Id) renames;
	foreach(b;bound) if(b !in free) renames[b]=freshName();
	if(renames.length) walkIdentifiers(r,(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; },true,skip);
}

static if(language==silq)
Expression renamedLocals(Expression r,Id[] names){ // (the variables of its own of a recomputed statement whose names have versions that the recomputation of the block keeps, e.g., `v` for `if c { v:=1; … }` after `w:=move(v)`: later statements do not see them)
	MapSX!(Id,Id) renames;
	foreach(n;names) renames[n]=freshName();
	if(renames.length) walkIdentifiers(r,(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; },true);
	return r;
}

private bool copyAttr(Id name) {
	switch(name.str) {
		case "artificial":
		case "inline":
			return true;
		default:
			return false;
	}
}

static if(language==silq)
private Identifier[] consumingReads(Expression[] statements){ // (the reads of classical variables that consume them, where a nested statement that contains the read defines the variable again, e.g., `x` in `X(x)` for `if c { x:=X(x); }`: the reversal treats them as moves)
	Identifier[] r;
	static Id[] defined(Expression e){ // (the variables that a statement defines, but not those that only the inverses of its `with` transformations define, e.g., `m` for `with { k:=m; } do { k+=2; }`, which writes it back)
		if(!e||cast(FunctionDef)e||cast(LambdaExp)e) return null;
		if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return defined(ce.loweredFrom);
		if(auto we=cast(WithExp)e) return defined(we.trans)~defined(we.bdy);
		auto n=cast(DefineExp)e?definedNames(e):null;
		foreach(x;e.components) n~=defined(x);
		return n;
	}
	void reads(Expression e,Id[] names){
		void lhs(Expression e){ // (only the indices, not the variables that a definition or an update defines)
			e=unwrap(e);
			if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) lhs(x);
			else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) lhs(x);
			else if(auto cat=cast(CatExp)e){ lhs(cat.e1); lhs(cat.e2); }
			else if(auto idx=cast(IndexExp)e){ lhs(idx.e); reads(idx.a,names); }
			else if(auto sl=cast(SliceExp)e){ lhs(sl.e); reads(sl.l,names); reads(sl.r,names); }
		}
		if(!e||cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return reads(ce.loweredFrom,names); // (which the reversal reverses)
		if(auto id=cast(Identifier)e){
			if(!id.moved&&!id.constLookup&&!id.implicitDup&&cast(VarDecl)id.meaning&&id.type&&isOnlyClassical(id.type)&&!cast(FunTy)id.type&&names.canFind(nameOf(id))) r~=id;
		}else if(auto tae=cast(TypeAnnotationExp)e) reads(tae.e,names);
		else if(auto de=cast(DefineExp)e){ reads(de.e2,names); lhs(de.e1); }
		else if(auto ae=cast(AssignExp)e){ reads(ae.e2,names); lhs(ae.e1); }
		else if(isOpAssignExp(e)){ auto ae=cast(ABinaryExp)e; reads(ae.e2,names); lhs(ae.e1); }
		else if(auto fe=cast(ForgetExp)e) reads(fe.val,names);
		else{
			if(cast(IteExp)e||cast(ForExp)e||cast(WhileExp)e||cast(RepeatExp)e||cast(DoWhileExp)e||cast(WithExp)e) names=names~defined(e);
			if(auto we=cast(WithExp)e){
				auto back=we.itrans?definedNames(we.itrans):null;
				reads(we.trans,names.filter!(n=>!back.canFind(n)).array);
				reads(we.bdy,names);
			}
			else if(auto fe=cast(ForExp)e){
				foreach(h;headers(fe)) reads(h,names);
				reads(fe.bdy,names);
			}else foreach(x;e.components) reads(x,names);
		}
	}
	foreach(s;statements) reads(s,null);
	return r;
}
static if(language==silq)
struct ConsumingReads{ // (the reads of `consumingReads` are moves as long as it exists)
	private Identifier[] ids;
	@disable this(this);
	this(Expression[] statements){
		ids=consumingReads(statements);
		foreach(id;ids) id.moved=true;
	}
	~this(){ foreach(id;ids) id.moved=false; }
}

static if(language==silq)
private CompoundExp copiedResults(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, which returns copies of the classical variables that loops and assignments change, e.g., `r:=k; return (r,y);` for `while 2^k<n { k+=1; } …; return (k,y);`, or `null` if there are none: the reversal recomputes these variables and checks the values that it receives, as it cannot reverse the changes in place)
	if(!fd.origBody_||!fd.origBody_.s.length||!fd.body_) return null;
	Id[] changed;
	foreach(x;fd.body_.subexpressions) if(replacing(x)) changed~=changedNames(x);
	if(!changed.length) return null;
	auto r=flatSource(fd);
	if(!r.s.length||!cast(ReturnExp)r.s[$-1]) return null;
	auto ret=cast(ReturnExp)r.s[$-1];
	Expression[] copies;
	Expression copied(Expression e){
		if(auto tpl=cast(TupleExp)e) foreach(ref c;tpl.e) c=copied(c);
		auto id=cast(Identifier)e;
		if(!id||!changed.canFind(id.id)) return e;
		auto name=freshName();
		copies~=mk!DefineExp(id.loc,mk!Identifier(id.loc,name),id);
		return mk!Identifier(id.loc,name);
	}
	ret.e=copied(ret.e);
	if(!copies.length) return null;
	r.s=r.s[0..$-1]~copies~ret;
	return r;
}
static if(language==silq)
private CompoundExp flatSource(FunctionDef fd){ // (a copy of the source of the body of `fd`, without the nested blocks of statements that share its scope, e.g., those that the analysis of a function that contains `fd` makes of a definition `(q,k):=(X(q),k);`)
	import ast.looplowering:flattenStatementBlocks;
	auto r=fd.origBody_.copy();
	r.s=flattenStatementBlocks(r.s);
	return r;
}
static if(language==silq)
private Expression receivedResult(Expression e,Expression value,Location loc,Scope sc,bool unchecked,bool noImplicitDup){ // (the inverse of the result `e` of a function, which defines the classical variables in nested tuples, as those in a tuple of variables, e.g., for `return ((x,n),m);` and `return (x,n);`: they are checked if the reversal recomputes them)
	enum flags=LowerDefineFlags.createFresh|LowerDefineFlags.reverseMode;
	auto tpl=cast(TupleExp)e;
	if(!tpl||!tpl.e.any!(c=>cast(TupleExp)c&&(cast(TupleExp)c).length)) return lowerDefine!flags(e,value,loc,sc,unchecked,noImplicitDup);
	auto parts=mk!TupleExp(value.loc,iota(tpl.length).map!(delegate Expression(i)=>temporaryIdentifier(value.loc)).array);
	Expression[] r=[lowerDefine!(flags&~LowerDefineFlags.createFresh)(parts,value,loc,sc,unchecked,noImplicitDup)];
	foreach_reverse(i,c;tpl.e){
		auto id=cast(Identifier)c;
		if(id&&!id.implicitDup&&id.type&&id.type.isClassical()) r~=mk!DefineExp(loc,reevaluationCopy(c),moveExp(parts.e[i]).copy());
		else{
			auto part=moveExp(parts.e[i]),use=part.copy();
			use.type=part.type;
			r~=receivedResult(c,use,loc,sc,unchecked,noImplicitDup);
		}
	}
	if(r.any!(x=>!x)) return null;
	return mk!CompoundExp(loc,r);
}
static if(language==silq)
private void renameFree(Expression e,Id from,Id to){ // (the free occurrences of a variable in a source)
	if(!e) return;
	if(auto id=cast(Identifier)e){ if(id.id==from) id.id=to; return; }
	auto le=cast(LambdaExp)e;
	if(auto fd=le?le.fd:cast(FunctionDef)e){
		if(!fd.freeIdentifiers.any!(id=>id.id==from)) return;
		foreach(p;fd.params) renameFree(p.dtype,from,to);
		renameFree(fd.rret,from,to);
		renameFree(fd.body_,from,to);
		if(le) le.orig=fd.copy(); // (for copies)
		return;
	}
	if(auto fe=cast(ForExp)e){
		if(auto r=fe.aggr.isRange){ renameFree(r.left,from,to); renameFree(r.step,from,to); renameFree(r.right,from,to); }
		else if(auto c=fe.aggr.isContainer) renameFree(c.e,from,to);
		renameFree(fe.bdy,from,to);
		return;
	}
	foreach(c;e.components) renameFree(c,from,to);
}
static if(language==silq)
private CompoundExp copiedParameters(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, which changes copies of the classical parameters of array and union types that it opens, see `ast.semantic_.openParameters`, e.g., `ys:=xs; ys~=[1];` for `xs~=[1];`, or `null` if there are none: the reversal receives the parameters)
	if(!fd.origBody_||!fd.body_) return null;
	auto opened=fd.params.filter!(p=>p.name&&p.witnessNames.length&&!p.isConst&&p.vtype&&p.vtype.isClassical()).array;
	if(!opened.length) return null;
	auto r=flatSource(fd);
	Expression[] copies;
	foreach(p;opened){
		auto name=freshName();
		renameFree(r,p.name.id,name);
		copies~=mk!DefineExp(p.loc,mk!Identifier(p.loc,name),mk!Identifier(p.loc,p.name.id));
	}
	r.s=copies~r.s;
	return r;
}
static if(language==silq)
private CompoundExp separateClassicalVersions(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where the classical versions of variables that become quantum have other names, or `null` if there are none, e.g., `x':=1:!uint[2]; x:=x':uint[2]; x[0]:=H(x[0]);` for `x:=1:!uint[2]; x[0]:=H(x[0]);`: the reversal recomputes the classical versions of a variable, and it receives and forgets the quantum ones)
	import ast.looplowering:visitStm;
	if(!fd.origBody_||!fd.body_||!fd.fscope_) return null;
	alias Key=Q!(const(char)*,Id); // (an occurrence in the source)
	MapX!(Key,Expression) classicalAt; // (with its type)
	SetX!Key quantumAt;
	SetX!Key weakenedAt; // (the loops at whose start the variable becomes quantum)
	SetX!Id classical,quantum,excluded;
	static CompoundExp loopBody(Expression e){
		if(auto fe=cast(ForExp)e) return fe.bdy;
		if(auto we=cast(WhileExp)e) return we.bdy;
		if(auto re=cast(RepeatExp)e) return re.bdy;
		if(auto dw=cast(DoWhileExp)e) return dw.bdy;
		return null;
	}
	visitStm(fd.body_,(Expression x){
		if(auto bdy=loopBody(x)) if(auto bs=cast(BlockScope)bdy.blscope_) foreach(c;bs.entryConversions)
			if(c[0].name&&isOnlyClassical(c[1])&&!c[2].isClassical()) weakenedAt.insert(Key(x.loc.rep.ptr,c[0].name.id));
		auto id=cast(Identifier)x;
		if(!id||!id.type||!id.meaning||!cast(VarDecl)id.meaning||!id.meaning.scope_||!id.meaning.scope_.isNestedIn(fd.fscope_)) return;
		auto name=nameOf(id),key=Key(id.loc.rep.ptr,name);
		if(cast(FunTy)id.type||isTypeTy(id.type)||isQNumericTy(id.type)) excluded.insert(name);
		else if(isOnlyClassical(id.type)){ classicalAt[key]=id.type; classical.insert(name); }
		else{ quantumAt.insert(key); quantum.insert(name); }
	});
	visitStm(fd.origBody_,(Expression x){
		if(auto fe=cast(ForExp)x) if(fe.loopVar&&fe.loopVar.name) excluded.insert(fe.loopVar.name.id);
		if(auto le=cast(LambdaExp)x) foreach(id;le.fd.freeIdentifiers) excluded.insert(id.id);
		if(auto nfd=cast(FunctionDef)x) foreach(id;nfd.freeIdentifiers) excluded.insert(id.id);
	});
	static Identifier find(Expression e,Id name){ // (the variable called `name` in a pattern)
		if(auto id=cast(Identifier)e) return id.id==name?id:null;
		if(auto tae=cast(TypeAnnotationExp)e) return find(tae.e,name);
		if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) if(auto id=find(c,name)) return id;
		if(auto vec=cast(VectorExp)e) foreach(c;vec.e) if(auto id=find(c,name)) return id;
		if(auto ce=cast(CatExp)e){ if(auto id=find(ce.e1,name)) return id; return find(ce.e2,name); }
		return null;
	}
	static Identifier target(Expression s,Id name){ // (that a definition defines)
		auto de=cast(DefineExp)s;
		return de?find(de.e1,name):null;
	}
	Id[] names;
	foreach(name;classical) if(name in quantum&&name !in excluded) names~=name;
	SetX!Key definesAgain; // (the other statements that define a parameter again which earlier statements consume, e.g., `if c { k:=1; } else { k:=2; }` after `forget(k)`)
	foreach(s;mergeCompound(fd.body_.s)) if(!cast(DefineExp)s&&!cast(FunctionDef)s&&s.loc.rep.ptr){
		auto changes=changedNames(s);
		foreach(n;definedNames(s)) if(!changes.canFind(n)&&!readsBeforeDefining(s,n,true)) definesAgain.insert(Key(s.loc.rep.ptr,n));
	}
	bool redefines(Expression s,Id name){ return target(s,name)?!cast(LetExp)unwrap((cast(DefineExp)s).e2):s.loc.rep.ptr&&Key(s.loc.rep.ptr,name) in definesAgain; } // (not, e.g., `(xs,j):=let { j+=1; … } in (xs,j);`, which changes `j`)
	auto r=flatSource(fd);
	auto redefined=fd.params.filter!(p=>p.name&&isOnlyClassical(p.vtype)&&p.name.id !in excluded&&r.s.any!(s=>redefines(s,p.name.id))).map!(p=>p.name.id).array; // (parameters)
	if(!names.length&&!redefined.length) return null;
	names.sort!((a,b)=>a.str<b.str);
	bool changed=false,failed=false;
	static struct Version{ // (the current classical version of a variable, and the statements that mention it, with their occurrences of the variable, the first one the definition)
		size_t[] statements; // (indices)
		Identifier[][] occurrences;
		Expression type;
		bool parameter; // (its name stays: the quantum version gets another one)
	}
	static bool changes(Expression s,Id name){ // (the statement updates or redefines the variable, also within blocks)
		static bool updated(Expression e,Id name){
			if(auto idx=cast(IndexExp)e) return updated(idx.e,name);
			if(auto sl=cast(SliceExp)e) return updated(sl.e,name);
			if(auto tpl=cast(TupleExp)e) return tpl.e.any!(c=>updated(c,name));
			if(auto vec=cast(VectorExp)e) return vec.e.any!(c=>updated(c,name));
			if(auto ce=cast(CallExp)e) return updated(ce.arg,name);
			if(auto ce=cast(CatExp)e) return updated(ce.e1,name)||updated(ce.e2,name);
			return !!find(e,name);
		}
		bool r=false;
		visitStm(s,(Expression x){
			if(auto de=cast(DefineExp)x) r|=updated(de.e1,name);
			else if(auto ae=cast(AssignExp)x) r|=updated(ae.e1,name);
			else if(isOpAssignExp(x)) r|=updated((cast(ABinaryExp)x).e1,name);
		});
		return r;
	}
	static Identifier[] occurrencesOf(Expression s,Id name){
		Identifier[] r;
		visitStm(s,(Expression x){ if(auto id=cast(Identifier)x) if(id.id==name) r~=id; });
		return r;
	}
	Expression conversion(Id to,Id from,Expression type,Location loc){ // (`to:=from:τ` for the quantum type `τ` of the classical type `type`)
		auto ntype=type?type.getQuantum():null;
		static bool local(Expression e){ return e.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning)); }
		if(auto vt=cast(VectorTy)ntype) if(local(vt.num)) ntype=arrayTy(vt.next);
		if(!ntype||local(ntype)) return null;
		auto t=ntype.copy();
		foreach(x;t.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.name) id.id=nameOf(id);
		return mk!DefineExp(loc,mk!Identifier(loc,to),mk!TypeAnnotationExp(loc,mk!Identifier(loc,from),t,TypeAnnotationType.annotation));
	}
	void process(ref Expression[] statements,SetX!Id outer,MapSX!(Id,Version) versions){ // (`outer`: the variables of enclosing blocks, which their blocks handle)
		Expression[][] before=new Expression[][](statements.length); // (new statements)
		MapSX!(Id,Id) renamed; // (the quantum versions of parameters)
		MapX!(Id,Version[]) earlier; // (classical versions before the current one, which get other names as well, e.g., for `x:=[0,1]:!𝔹^2; (a,b):=x; x:=[b,a]; x[0]:=H(x[0]);`)
		void renameEarlier(Id name){
			foreach(v;earlier.get(name,null)){
				auto fresh=freshName();
				foreach(os;v.occurrences) foreach(id;os) id.id=fresh;
			}
			earlier.remove(name);
		}
		SetX!Id defined;
		foreach(name,_;versions) defined.insert(name);
		foreach(i,s;statements){
			foreach(name;names) if(name !in outer){
				auto def=target(s,name);
				if(name !in defined&&!def) continue;
				auto occurrences=occurrencesOf(s,name);
				if(!occurrences.length) continue;
				defined.insert(name);
				auto uses=occurrences.filter!(id=>id !is def).array;
				bool isQuantum(Identifier id){ return !!(Key(id.loc.rep.ptr,name) in quantumAt); }
				Expression classicalType(Identifier id){ return classicalAt.get(Key(id.loc.rep.ptr,name),null); }
				void define(){ // (a new version)
					if(auto v=versions.getPtr(name)) if(!v.parameter) earlier[name]~=*v;
					versions.remove(name);
					if(!isQuantum(def)) if(auto type=classicalType(def)) versions[name]=Version([i],[[def]],type,false);
				}
				if(auto n=renamed.getPtr(name)){
					auto nname=*n;
					foreach(id;uses) id.id=nname;
					if(!def) continue;
					if(isQuantum(def)||!classicalType(def)) def.id=nname;
					else{ renamed.remove(name); define(); }
					continue;
				}
				auto v=versions.getPtr(name);
				if(!v){ if(def) define(); continue; }
				if(!uses.any!isQuantum){
					v.statements~=i;
					v.occurrences~=uses;
					foreach(id;uses) if(auto type=classicalType(id)) v.type=type;
					if(!def) continue;
					if(!isQuantum(def)){ define(); continue; }
					auto fresh=freshName(); // (e.g., `x:=H(x);`)
					if(v.parameter){ def.id=fresh; renamed[name]=fresh; }
					else foreach(os;v.occurrences) foreach(id;os) id.id=fresh;
					renameEarlier(name);
					versions.remove(name);
					changed=true;
					continue;
				}
				bool becomesQuantum=uses.any!(id=>!!classicalType(id)); // (in this statement, e.g., in `for i in 0..2 { x[i]:=H(x[i]); }`, or else where the last one before it changed the variable, e.g., in `x[0]:=H(x[0]);` or `if q { x+=1; }`)
				visitStm(s,(Expression x){ if(loopBody(x)) becomesQuantum|=!!(Key(x.loc.rep.ptr,name) in weakenedAt); });
				size_t k=v.statements.length;
				if(!becomesQuantum) foreach_reverse(j,l;v.statements) if((j||v.parameter)&&changes(statements[l],name)){ k=j; break; }
				auto fresh=freshName(),at=k<v.statements.length?v.statements[k]:i;
				auto conv=v.parameter?conversion(fresh,name,v.type,statements[at].loc):conversion(name,fresh,v.type,statements[at].loc);
				if(!conv){ failed=true; return; }
				before[at]~=conv;
				if(v.parameter){
					foreach(os;v.occurrences[k..$]) foreach(id;os) id.id=fresh;
					foreach(id;uses) id.id=fresh;
					renamed[name]=fresh;
					if(def){ if(isQuantum(def)||!classicalType(def)) def.id=fresh; else{ renamed.remove(name); define(); } }
				}else{
					foreach(os;v.occurrences[0..k]) foreach(id;os) id.id=fresh;
					renameEarlier(name);
					versions.remove(name);
					if(def) define();
				}
				changed=true;
			}
			auto nouter=outer.dup;
			foreach(name;defined) nouter.insert(name);
			void block(CompoundExp b){ if(b) process(b.s,nouter,MapSX!(Id,Version).init); }
			if(auto ite=cast(IteExp)s){ block(ite.then); block(ite.othw); }
			else if(auto bdy=loopBody(s)) block(bdy);
			else if(auto we=cast(WithExp)s){ block(we.trans); block(we.bdy); }
			else if(auto ce=cast(CompoundExp)s) block(ce);
			if(failed) return;
		}
		Expression[] result;
		foreach(i,s;statements) result~=before[i]~s;
		statements=result;
	}
	MapSX!(Id,Version) parameters;
	foreach(p;fd.params) if(p.name&&isOnlyClassical(p.vtype)) parameters[p.name.id]=Version([],[],p.vtype,true);
	process(r.s,SetX!Id.init,parameters);
	if(failed) return null;
	foreach(name;redefined){ // (the later versions of a parameter that the function consumes and defines again, e.g., `x` for `(a,b):=x; x:=[b,a];`: the reversal receives the parameter)
		auto i=r.s.countUntil!(s=>redefines(s,name));
		if(i<0) continue;
		auto fresh=freshName();
		if(auto id=target(r.s[i],name)) id.id=fresh;
		else foreach(id;occurrencesOf(r.s[i],name)) id.id=fresh;
		foreach(s;r.s[i+1..$]) foreach(id;occurrencesOf(s,name)) id.id=fresh;
		changed=true;
	}
	return changed?r:null;
}
private bool hasLoop(Expression e){ // (also in the functions that it defines)
	foreach(x;e.subexpressions){
		if(isLoopStatement(x))
			return true;
		auto fd=cast(FunctionDef)x;
		if(auto le=cast(LambdaExp)x) fd=le.fd;
		if(fd&&(fd.origBody_||fd.body_)&&hasLoop(fd.origBody_?fd.origBody_:fd.body_)) return true;
	}
	return false;
}

static if(language==silq)
Id[] reopenedWitnessNames(Expression vtype,UnionTy ut){ // (the names of the witnesses of the opening of a value of the union type `ut` that gave a variable its type `vtype`, layer by layer, e.g., `n₍₀₎` for `𝔹^(n₍₀₎+1)` and `⋃[n:!ℕ]. 𝔹^(n+1)`; null if they are not all witnesses of unions)
	Id[] names;
	Expression cur=ut;
	while(auto u=cast(UnionTy)cur){
		UnionTy relabeled;
		auto w=unionWitness(vtype,u,relabeled);
		auto id=cast(Identifier)w;
		if(!id||!id.meaning||!isUnionWitness(id.meaning)||!relabeled) return null;
		names~=id.meaning.getId;
		cur=relabeled.name?relabeled.cod.substitute(relabeled.name,w):relabeled.cod;
	}
	return names;
}
static if(language==silq)
private void eliminateLocalWitnesses(Expression e,Scope sc){ // (the types in the reversed statements of a function that mention witnesses of unions that the function opens, e.g., `𝔹^n₍₀₎` for the reversal of `[]:=ys` after `ys:=ys:𝔹[]`: the reversal runs before the definitions that declare them, so they become the types that do not mention them, e.g., `𝔹[]`, as for `eliminateVariables`; `sc`: the scope of the function, where the witnesses of enclosing functions are available)
	bool local(Identifier id){
		if(!id.name.canFind("₍")) return false; // (see `isUnionWitness`: the copies of the types do not keep the meanings)
		auto probe=mk!Identifier(id.loc,id.id);
		return !sc.lookup(probe,false,true,Lookup.probing,null);
	}
	bool mentions(Expression t){
		foreach(id;t.freeIdentifiers) if(local(id)) return true;
		return false;
	}
	Expression eliminate(Expression t){ // (on the copies of the types, which the analysis of the reversed function evaluates)
		if(!mentions(t)) return t;
		Expression r=null;
		if(auto vt=cast(VectorTy)t){
			if(auto next=eliminate(vt.next)) r=mentions(vt.num)?new ArrayTy(next):new VectorTy(next,vt.num);
		}else if(auto at=cast(ArrayTy)t){
			if(auto next=eliminate(at.next)) r=new ArrayTy(next);
		}else if(auto tt=cast(TupleTy)t){
			ComponentRun[] runs;
			foreach(run;tt.runs){
				auto w=eliminate(run.type);
				if(!w) return null;
				runs~=ComponentRun(w,run.count);
			}
			r=new TupleTy(runs,tt.length);
		}else if(auto ct=cast(ClassicalTy)t){
			if(auto inner=eliminate(ct.inner)) r=new ClassicalTy(inner);
		}
		if(r) r.loc=t.loc;
		return r;
	}
	void visit(Expression x){
		if(!x) return;
		if(auto tae=cast(TypeAnnotationExp)x) if(tae.t) if(auto t=eliminate(tae.t)) if(t !is tae.t){
			tae.t=t;
			tae.type=null;
		}
		foreach(c;x.components) visit(c);
	}
	visit(e);
}
static if(language==silq){
private Q!(Declaration,Expression)[] consumedCaptures(FunctionDef fd){ // (with the types that they have when the function starts)
	import ast.semantic_:typeForDecl;
	Q!(Declaration,Expression)[] r;
	if(!fd.fscope_) return r;
	foreach(c;fd.capturedDecls) if(c.name&&!c.isToplevelDeclaration()&&!c.isSplitFrom(fd)&&fd.isConsumedCapture(c)){
		auto type=fd.startType(c);
		r~=q(c,type?type:typeForDecl(c));
	}
	return r;
}
private struct LiftedFunctions{ // (local functions that consume variables that they capture, e.g., as they change them, as functions that take these variables as parameters, whose reversals return the quantum ones and recompute the classical ones, e.g., `def f(n:!ℕ,x:𝔹){ x:=H(x); if n==0 { return x; } return f(n-1,x); }` for `def f(n:!ℕ){ x:=H(x); if n==0 { return x; } return f(n-1); }`, with `f(3,x)` for `f(3)`)
	MapX!(const(char)*,FunctionDef) analyzed; // (by location, also of lambda expressions)
	bool found; // (whether there are such functions)
	bool failed; // (one of them is not only called)
	static Expression parameterType(Expression type){ // (as the program can state it, or `null`)
		static bool local(Expression e){ return e.freeIdentifiers.any!(id=>!id.meaning||isUnionWitness(id.meaning)); }
		if(!type) return null;
		if(auto vt=cast(VectorTy)type) if(local(vt.num)) type=arrayTy(vt.next);
		if(local(type)) return null;
		auto t=type.copy();
		foreach(x;t.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.name) id.id=nameOf(id);
		return t;
	}
	static bool addParameters(FunctionDef fd,Q!(Declaration,Expression)[] captures){
		if(fd.isSquare) return false;
		auto types=captures.map!(c=>parameterType(c[1])).array;
		if(types.any!(t=>!t)) return false;
		foreach(i,c;captures) fd.params~=mk!Parameter(fd.loc,false,mk!Identifier(fd.loc,c[0].name.id),types[i]);
		fd.isTuple=true;
		return true;
	}
	static bool addArguments(CallExp ce,size_t nargs,bool isTuple,Id[] names){
		if(ce.isSquare) return false;
		auto arg=unwrap(ce.arg);
		auto tpl=isTuple?cast(TupleExp)arg:null;
		if(isTuple&&(!tpl||tpl.e.length!=nargs)) return false;
		auto args=(tpl?tpl.e:[ce.arg])~names.map!(delegate Expression(n){ auto id=mk!Identifier(ce.loc,n); return id; }).array;
		auto loc=ce.arg.loc;
		ce.arg=new TupleExp(args);
		ce.arg.loc=loc;
		return true;
	}
	struct Lifted{ size_t nargs; bool isTuple; Id[] names; } // (the arguments that the calls get, by the names of the variables there)
	MapSX!(Id,Lifted) active;
	void calls(Expression e){ // (of the lifted functions in the source `e`)
		if(!e||failed) return;
		if(auto ce=cast(CallExp)e) if(auto id=cast(Identifier)unwrap(ce.e)) if(auto l=active.getPtr(id.id)){
			calls(ce.arg);
			if(!addArguments(ce,l.nargs,l.isTuple,l.names)) failed=true;
			return;
		}
		if(auto ce=cast(CallExp)e) if(auto le=cast(LambdaExp)unwrap(ce.e)) if(auto captures=lifted(le)){ // (e.g., `(λ()⇒H(x))()`)
			calls(ce.arg);
			auto nargs=le.fd.params.length,isTuple=le.fd.isTuple;
			if(!addParameters(le.fd,captures)||!addArguments(ce,nargs,isTuple,captures.map!(c=>c[0].name.id).array)) failed=true;
			calls(le);
			found=true;
			return;
		}
		if(auto id=cast(Identifier)e){
			if(id.id in active) failed=true;
			return;
		}
		auto fd=cast(FunctionDef)e;
		if(auto le=cast(LambdaExp)e) fd=le.fd;
		if(fd){
			foreach(p;fd.params) calls(p.dtype);
			calls(fd.rret);
			calls(fd.body_);
			if(auto le=cast(LambdaExp)e) le.orig=fd.copy(); // (for copies)
			return;
		}
		if(auto ce=cast(CompoundExp)e){ block(ce); return; }
		if(auto fe=cast(ForExp)e){
			if(auto r=fe.aggr.isRange){ calls(r.left); calls(r.step); calls(r.right); }
			else if(auto c=fe.aggr.isContainer) calls(c.e);
			calls(fe.bdy);
			return;
		}
		foreach(c;e.components) calls(c);
	}
	bool named(LambdaExp le){ // (one that becomes a local function, whose classical results may have to be recomputed, see `classicalSlice`)
		auto fd=le.loc.rep.ptr?analyzed.get(le.loc.rep.ptr,null):null;
		return fd&&(lifted(le)||fd.ftype&&!fd.isSquare&&!fd.ftype.cod.isClassical()&&classicalPaths(fd.ftype.cod).length);
	}
	Expression[] withDefinitions(Expression[] statements){ // (with definitions of functions for such lambda expressions, e.g., `def g()⇒…; x:=g();` for `x:=(λ()⇒…)();`)
		Expression[] r;
		foreach(s;statements){
			if(auto de=cast(DefineExp)s){
				if(auto le=cast(LambdaExp)de.e2) if(cast(Identifier)de.e1&&named(le)){
					r~=definition(de);
					found=true;
					continue;
				}
				if(auto ce=cast(CallExp)de.e2) if(auto le=cast(LambdaExp)unwrap(ce.e)) if(named(le)){
					auto id=mk!Identifier(le.loc,freshName());
					r~=definition(mk!DefineExp(le.loc,id,le));
					ce.e=mk!Identifier(le.loc,id.id);
					found=true;
				}
			}
			r~=s;
		}
		return r;
	}
	Q!(Declaration,Expression)[] lifted(Expression e){ // (the captures that become parameters of a function or a lambda expression in the source, or `null`)
		auto fd=e.loc.rep.ptr?analyzed.get(e.loc.rep.ptr,null):null;
		auto captures=fd&&Id.s!"silq-join" !in fd.attributes?consumedCaptures(fd):null;
		return captures.any!(c=>!cast(VarDecl)c[0])?null:captures;
	}
	static FunctionDef definition(DefineExp de){ // (`def f()⇒…;` for `f:=λ()⇒…;`)
		auto id=cast(Identifier)de.e1;
		auto le=id?cast(LambdaExp)de.e2:null;
		if(!le) return null;
		auto r=new FunctionDef(mk!Identifier(id.loc,id.id),le.fd.params,le.fd.isTuple,le.fd.rret,le.fd.body_);
		r.copyIntrinsicFieldsFrom(le.fd);
		r.loc=le.loc;
		return r;
	}
	void block(CompoundExp ce){
		auto outer=active.dup;
		scope(exit) active=outer;
		Expression[] r;
		foreach(s;withDefinitions(ce.s)){
			auto fd=cast(FunctionDef)s;
			auto captures=fd?lifted(fd):null;
			auto nargs=fd?fd.params.length:0,isTuple=fd&&fd.isTuple;
			if(!captures.length||!addParameters(fd,captures)){
				calls(s);
				r~=s;
				continue;
			}
			found=true;
			Id[] names; // (of the values that the function captures here, for the calls after its definition)
			foreach(c;captures){
				names~=freshName();
				r~=mk!DefineExp(fd.loc,mk!Identifier(fd.loc,names[$-1]),mk!Identifier(fd.loc,c[0].name.id));
			}
			active[fd.name.id]=Lifted(nargs,isTuple,captures.map!(c=>c[0].name.id).array);
			calls(fd);
			active[fd.name.id]=Lifted(nargs,isTuple,names);
			r~=fd;
		}
		ce.s=r;
	}
	static CompoundExp source(FunctionDef fd,bool own){ // (of the body of the analyzed function `fd` with these functions, or `null` if there are none or this is not supported; `own`: with a copy of `fd` itself that takes the classical variables that it consumes, which the body calls)
		if(!fd.origBody_||!fd.body_) return null;
		LiftedFunctions l;
		auto r=(fd.erpOrigBody_?fd.erpOrigBody_:fd.origBody_).copy(); // (before the elimination of early returns)
		if(own){
			auto captures=consumedCaptures(fd);
			if(!captures.length||captures.any!(c=>!cast(VarDecl)c[0]||!c[1]||!c[1].isClassical())||fd.isSquare||fd.params.any!(p=>!p.name)) return null;
			auto copy_=new FunctionDef(mk!Identifier(fd.loc,freshName()),fd.params.map!(p=>p.copy()).array,fd.isTuple,fd.rret?fd.rret.copy():null,r);
			copy_.copyIntrinsicFieldsFrom(fd);
			copy_.loc=fd.loc;
			if(!addParameters(copy_,captures)) return null;
			auto names=captures.map!(c=>c[0].name.id).array;
			if(fd.name) l.active[fd.name.id]=Lifted(fd.params.length,fd.isTuple,names);
			l.calls(r);
			if(l.failed) return null;
			void rename(Expression e){ // (its recursive calls)
				if(!e) return;
				if(auto id=cast(Identifier)e){ if(fd.name&&id.id==fd.name.id) id.id=copy_.name.id; return; }
				auto nfd=cast(FunctionDef)e;
				if(auto le=cast(LambdaExp)e) nfd=le.fd;
				if(nfd){ foreach(p;nfd.params) rename(p.dtype); rename(nfd.rret); rename(nfd.body_); return; }
				if(auto fe=cast(ForExp)e){
					if(auto range=fe.aggr.isRange){ rename(range.left); rename(range.step); rename(range.right); }
					else if(auto c=fe.aggr.isContainer) rename(c.e);
				}
				foreach(c;e.components) rename(c);
			}
			rename(r);
			Expression arg=new TupleExp((fd.params.map!(p=>p.name.id).array~names).map!(delegate Expression(n){ auto id=mk!Identifier(fd.loc,n); return id; }).array);
			arg.loc=fd.loc;
			auto call=mk!CallExp(fd.loc,mk!Identifier(fd.loc,copy_.name.id),arg,false,false);
			auto ret=mk!ReturnExp(fd.loc,call);
			auto body_=new CompoundExp([cast(Expression)copy_,ret]);
			body_.loc=fd.loc;
			return body_;
		}
		visitAnalyzed(fd.body_,(Expression x){
			auto le=cast(LambdaExp)x;
			if(auto nfd=le?le.fd:cast(FunctionDef)x) if(x.loc.rep.ptr&&x.loc.rep.ptr !in l.analyzed) l.analyzed[x.loc.rep.ptr]=nfd;
		});
		l.block(r);
		return l.found&&!l.failed?r:null;
	}
}
private void visitAnalyzed(Expression e,scope void delegate(Expression) dg){ // (also in the functions that it defines and in the loops that lowered loops replace)
	if(!e) return;
	dg(e);
	auto fd=cast(FunctionDef)e;
	if(auto le=cast(LambdaExp)e) fd=le.fd;
	if(fd) return visitAnalyzed(fd.body_,dg);
	if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) visitAnalyzed(ce.loweredFrom,dg);
	foreach(c;e.components) visitAnalyzed(c,dg);
}
private void visitFunctions(CompoundExp source,scope void delegate(FunctionDef) dg,scope void delegate(LambdaExp) after){ // (the definitions of functions in a source, those in the body of a function after the function, and the lambda expressions after their bodies)
	void rec(Expression e){
		if(!e) return;
		if(auto fd=cast(FunctionDef)e){
			dg(fd);
			return rec(fd.body_);
		}
		if(auto le=cast(LambdaExp)e){
			rec(le.fd.body_);
			return after(le);
		}
		if(auto fe=cast(ForExp)e) return rec(fe.bdy);
		foreach(c;e.components) rec(c);
	}
	rec(source);
}
private struct ComponentVariables{ // (the variables that hold tuples with classical and quantum components, as variables for the components, e.g., `(t₀,t₁):=(q,n+1); (p,k):=(t₀,t₁);` for `t:=(q,n+1); (p,k):=t;`: the reversal recomputes the classical components and receives the quantum ones)
	static struct Shape{
		Shape*[] components;
		Id name; // (without components)
	}
	MapX!(const(char)*,FunctionDef) analyzed; // (by location, also of lambda expressions)
	alias Shapes=MapSX!(Id,Shape*);
	IdMapSX!(FunctionDef,Shapes) variables; // (`null` for variables that are not replaced)
	IdMapSX!(FunctionDef,SetX!Id) declared;
	MapX!(const(char)*,DefineExp) definitions; // (the analyzed definitions by such tuples, by location)
	SetX!(const(char)*) forgets; // (the forgets of such tuples, by location)
	bool found,failed;
	static bool mixed(Expression type){ return type&&!cast(FunTy)type&&!type.isClassical()&&openedTuple(type)&&classicalPaths(type).length; }
	static Shape* shapeOf(Expression type){
		auto r=new Shape;
		if(mixed(type)){
			auto tt=openedTuple(type);
			foreach(i;0..tt.length) r.components~=shapeOf(tt[i]);
		}else r.name=freshName();
		return r;
	}
	static bool matches(Shape* shape,Expression type){
		if(!mixed(type)) return !shape.components.length;
		auto tt=openedTuple(type);
		return shape.components.length==tt.length&&iota(tt.length).all!(i=>matches(shape.components[i],tt[i]));
	}
	private static Expression[] components(Expression e){ // (of a tuple or vector expression)
		if(auto tpl=cast(TupleExp)e) return tpl.e;
		if(auto vec=cast(VectorExp)e) return vec.e;
		return null;
	}
	void collect(FunctionDef fd){
		Identifier[] whole; // (the variables that a statement forgets with a value whose components it does not state, e.g., `t` for `forget(t=f(x))`)
		void forgotten(Expression var,Expression val){
			static bool stated(Expression val,Expression type){
				if(!mixed(type)) return true;
				auto vs=components(val);
				auto tt=openedTuple(type);
				return vs.length==tt.length&&iota(tt.length).all!(i=>stated(vs[i],tt[i]));
			}
			if(auto id=cast(Identifier)var){ if(mixed(id.type)&&!stated(val,id.type)) whole~=id; return; }
			auto ns=components(var),vs=components(val);
			if(ns.length&&ns.length==vs.length) foreach(i,n;ns) forgotten(n,vs[i]);
			else foreach(x;var.subexpressions) if(auto id=cast(Identifier)x) if(mixed(id.type)) whole~=id;
		}
		void variable(Declaration m,Id name,Expression type){
			while(m.splitFrom) m=m.splitFrom;
			auto f=m.scope_?m.scope_.getFunction():null;
			if(!f||!type) return;
			declared.require(f,SetX!Id.init).insert(name);
			auto own=&variables.require(f,Shapes.init);
			auto p=own.getPtr(name);
			if(!p) (*own)[name]=mixed(type)&&!isUnionWitness(m)&&!m.isConst?shapeOf(type):null;
			else if(*p&&!matches(*p,type)) *p=null;
		}
		foreach(p;fd.params) if(p.name) variable(p,p.name.id,p.vtype);
		visitAnalyzed(fd.body_,(Expression x){
			auto le=cast(LambdaExp)x;
			if(auto nfd=le?le.fd:cast(FunctionDef)x){
				if(x.loc.rep.ptr&&x.loc.rep.ptr !in analyzed) analyzed[x.loc.rep.ptr]=nfd;
				foreach(p;nfd.params) if(p.name) variable(p,p.name.id,p.vtype);
			}
			if(auto id=cast(Identifier)x) if(auto vd=cast(VarDecl)id.meaning) variable(vd,nameOf(id),id.type);
			if(auto de=cast(DefineExp)x) if(de.loc.rep.ptr&&!de.isSwap&&mixed(de.e2.type)&&de.loc.rep.ptr !in definitions) definitions[de.loc.rep.ptr]=de;
			if(auto fe=cast(ForgetExp)x) if(fe.val){
				auto tae=fe.convertedValue?cast(TypeAnnotationExp)fe.val:null;
				forgotten(fe.var,tae?tae.e:fe.val);
				if(fe.loc.rep.ptr&&mixed(fe.var.type)) forgets.insert(fe.loc.rep.ptr);
			}
		});
		void parameters(FunctionDef f){ // (not those that the function only takes apart, e.g., `t` for `(x,k):=t;`)
			auto own=variables.getPtr(f);
			if(own) foreach(p;f.params) if(p.name&&p.name.id in *own&&(*own)[p.name.id]){
				size_t uses=0;
				bool opened=false;
				visitAnalyzed(f.body_,(Expression x){
					if(auto id=cast(Identifier)x) if(nameOf(id)==p.name.id) uses++;
					if(auto de=cast(DefineExp)x) if(auto id=cast(Identifier)unwrap(de.e2)) if(nameOf(id)==p.name.id) opened|=takesApart(de.e1,p.vtype);
				});
				if(uses==1&&opened) (*own)[p.name.id]=null;
			}
		}
		parameters(fd);
		foreach(_,f;analyzed) parameters(f);
		foreach(id;whole) if(auto m=id.meaning){
			while(m.splitFrom) m=m.splitFrom;
			auto f=m.scope_?m.scope_.getFunction():null;
			if(auto own=variables.getPtr(f)) if(nameOf(id) in *own) (*own)[nameOf(id)]=null;
		}
	}
	static bool takesApart(Expression pattern,Expression type){ // (a definition of variables for all components)
		if(!mixed(type)) return !!cast(Identifier)pattern;
		auto tpl=cast(TupleExp)pattern;
		auto tt=openedTuple(type);
		return tpl&&tpl.length==tt.length&&iota(tt.length).all!(i=>takesApart(tpl.e[i],tt[i]));
	}
	static Expression value(Shape* shape,Location loc){
		if(!shape.components.length) return mk!Identifier(loc,shape.name);
		return mk!TupleExp(loc,shape.components.map!(c=>value(c,loc)).array);
	}
	Shape* component(Expression e,Shapes env){ // (e.g., of `t[1]`)
		if(auto id=cast(Identifier)e) return env.get(id.id,null);
		auto idx=cast(IndexExp)e;
		auto shape=idx?component(idx.e,env):null;
		if(!shape||!shape.components.length) return null;
		auto i=idx.a.asIntegerConstant();
		return i&&0<=i.get()&&i.get()<shape.components.length?shape.components[cast(size_t)i.get().toLong()]:null;
	}
	Expression copied(Expression e,Shapes env){
		Expression.CopyArgs cargs;
		cargs.mapExp=(Expression x,ref Expression.CopyArgs args)=>replaced(x,env);
		return e.copy(cargs);
	}
	Expression replaced(Expression x,Shapes env){
		if(cast(Identifier)x||cast(IndexExp)x){
			auto shape=component(x,env);
			if(!shape) return null;
			found=true;
			return value(shape,x.loc);
		}
		if(auto fe=cast(FieldExp)x) if(fe.f.name=="length") if(auto shape=component(fe.e,env)) if(shape.components.length){
			auto r=LiteralExp.makeInteger(shape.components.length);
			r.loc=x.loc;
			return r;
		}
		if(auto le=cast(LambdaExp)x){
			auto r=new LambdaExp(definition(le.fd,le.loc,env));
			r.loc=le.loc;
			return r;
		}
		if(auto nfd=cast(FunctionDef)x) return definition(nfd,nfd.loc,env);
		if(auto fe=cast(ForgetExp)x) if(fe.val){ // (component by component, e.g., `forget(t₀=q); forget(t₁=n+1);` for `forget(t=(q,n+1));`)
			Expression[] parts;
			bool separated=fe.loc.rep.ptr&&fe.loc.rep.ptr in forgets&&components(fe.var).length&&components(fe.var).length==components(fe.val).length;
			auto each=separated;
			void forget(Expression var,Expression val){ auto r=mk!ForgetExp(fe.loc,var,copied(val,env)); r.written=fe.written; parts~=r; }
			void component(Shape* shape,Expression val){
				if(!shape.components.length) return forget(mk!Identifier(fe.var.loc,shape.name),val);
				auto vs=components(val);
				if(vs.length!=shape.components.length){ failed=true; return; }
				foreach(i,c;shape.components) component(c,vs[i]);
			}
			void rec(Expression var,Expression val){
				if(auto id=cast(Identifier)var) if(auto shape=env.get(id.id,null)){ separated=true; return component(shape,val); }
				auto ns=components(var),vs=components(val);
				if(ns.length&&ns.length==vs.length&&(each||var.subexpressions.any!(y=>cast(Identifier)y&&env.get((cast(Identifier)y).id,null)))) foreach(i,n;ns) rec(n,vs[i]);
				else forget(copied(var,env),val);
			}
			rec(fe.var,fe.val);
			if(!separated) return null;
			found=true;
			return mk!CompoundExp(fe.loc,parts);
		}
		if(auto de=cast(DefineExp)x) if(auto ade=de.loc.rep.ptr?definitions.get(de.loc.rep.ptr,null):null) return defined(copied(de.e1,env),copied(de.e2,env),ade.e2,de.loc);
		return null;
	}
	Expression defined(Expression lhs,Expression rhs,Expression analyzed,Location loc){ // (component by component, e.g., `(a,b,c):=(x,y,z);` for `((a,b),c):=((x,y),z);`, and `if c { x:=e; } else { x:=f; }` for `x:=if c then e else f;`; `analyzed`: the analyzed value, or `null`)
		if(auto ite=cast(IteExp)rhs) if(auto aite=cast(IteExp)analyzed) if(ite.othw&&aite.othw&&ite.then.s.length==1&&ite.othw.s.length==1&&aite.cond.type&&aite.cond.type.isClassical()){
			CompoundExp branch(CompoundExp b,CompoundExp ab){ return mk!CompoundExp(b.loc,[defined(lhs.copy(),b.s[0],ab.s.length==1?ab.s[0]:null,b.s[0].loc)]); }
			found=true;
			return mk!IteExp(ite.loc,ite.cond,branch(ite.then,aite.then),branch(ite.othw,aite.othw));
		}
		Expression[] hoisted; // (the calls whose results are arguments, e.g., `(t₀,t₁):=g(x); y:=f((t₀,t₁));` for `y:=f(g(x));`)
		void hoist(ref Expression arg,Expression analyzed){
			if(!mixed(analyzed.type)||!cast(CallExp)unwrap(arg)) return;
			auto shape=shapeOf(analyzed.type);
			hoisted~=defined(value(shape,arg.loc),arg,analyzed,arg.loc);
			arg=value(shape,arg.loc);
		}
		if(auto ce=cast(CallExp)rhs) if(auto ace=analyzed?SeparatedResults.callOf(analyzed):null) if(auto ft=ce.isSquare?null:cast(FunTy)ace.e.type){
			auto tpl=cast(TupleExp)ce.arg,atpl=cast(TupleExp)unwrap(ace.arg);
			if(!ft.isTuple){ if(!ft.isConst[0]) hoist(ce.arg,ace.arg); }
			else if(tpl&&atpl&&tpl.length==ft.nargs&&atpl.length==ft.nargs) foreach(i,ref arg;tpl.e) if(!ft.isConst[i]) hoist(arg,atpl.e[i]);
		}
		Expression[] redefined; // (of classical arguments, e.g., `(q,m):=f(q,k); k:=m;` for `(q,k):=f(q,k);`)
		if(cast(CallExp)rhs&&analyzed&&mixed(analyzed.type)){
			Expression renamed(Expression l,Expression type){
				if(auto id=cast(Identifier)l) if(type.isClassical()&&rhs.freeIdentifiers.any!(x=>x.id==id.id)){
					auto n=freshName();
					redefined~=mk!DefineExp(loc,l,mk!Identifier(l.loc,n));
					return mk!Identifier(l.loc,n);
				}
				auto tpl=cast(TupleExp)l;
				auto tt=tpl?openedTuple(type):null;
				if(!tt||tt.length!=tpl.length) return l;
				return mk!TupleExp(l.loc,iota(tpl.length).map!(i=>renamed(tpl.e[i],tt[i])).array);
			}
			lhs=renamed(lhs,analyzed.type);
		}
		if(hoisted.length||redefined.length) found=true;
		bool nested=false; // (tuples as components)
		Expression[] ls,rs,pre;
		void flat(Expression l,Expression r,bool outermost){
			auto lt=cast(TupleExp)l;
			auto rc=components(r);
			if(lt&&rc.length&&lt.length==rc.length){
				if(!outermost) nested=true;
				foreach(i;0..lt.length) flat(lt.e[i],rc[i],false);
				return;
			}
			if(lt&&!outermost&&lt.length) nested=true;
			ls~=l;
			rs~=r;
		}
		flat(lhs,rhs,true);
		if(!nested||ls.length<2){
			auto r=mk!DefineExp(loc,lhs,rhs);
			if(!hoisted.length&&!redefined.length) return r;
			return mk!CompoundExp(loc,hoisted~[cast(Expression)r]~redefined);
		}
		found=true;
		if(ls.any!(l=>cast(TupleExp)l&&(cast(TupleExp)l).length)){ // (e.g., `(t₀,t₁):=g(x); t₂:=z; (a,b,c):=(t₀,t₁,t₂);` for `((a,b),c):=(g(x),z);`)
			Expression[] nls,nrs;
			foreach(i,l;ls){
				Expression pattern(Expression l){
					if(auto tpl=cast(TupleExp)l) return mk!TupleExp(l.loc,tpl.e.map!pattern.array);
					auto n=freshName();
					nls~=l;
					nrs~=mk!Identifier(l.loc,n);
					return mk!Identifier(l.loc,n);
				}
				auto p=pattern(l);
				pre~=mk!DefineExp(rs[i].loc,p,rs[i]);
			}
			ls=nls, rs=nrs;
		}
		auto r=mk!DefineExp(loc,mk!TupleExp(lhs.loc,ls),mk!TupleExp(rhs.loc,rs));
		if(!pre.length) return r;
		return mk!CompoundExp(loc,pre~[cast(Expression)r]);
	}
	FunctionDef definition(FunctionDef fd,Location loc,Shapes env){
		auto afd=loc.rep.ptr?analyzed.get(loc.rep.ptr,null):null;
		if(!afd){ failed=true; return fd.copy(); }
		Parameter[] params;
		foreach(p;fd.params){
			auto np=p.copy();
			if(np.dtype) np.dtype=copied(p.dtype,env);
			params~=np;
		}
		auto r=new FunctionDef(fd.name?fd.name.copy():null,params,fd.isTuple,fd.rret?copied(fd.rret,env):null,body_(fd.body_,afd,env));
		r.copyIntrinsicFieldsFrom(fd);
		r.loc=fd.loc;
		return r;
	}
	CompoundExp body_(CompoundExp source,FunctionDef afd,Shapes env){
		Shapes inner;
		auto own=declared.get(afd,SetX!Id.init);
		foreach(n,s;env) if(n !in own) inner[n]=s;
		foreach(n,s;variables.get(afd,Shapes.init)) if(s) inner[n]=s;
		Expression[] first;
		foreach(p;afd.params) if(p.name) if(auto s=inner.get(p.name.id,null)) first~=mk!DefineExp(p.loc,value(s,p.loc),mk!Identifier(p.loc,p.name.id));
		auto r=cast(CompoundExp)copied(source,inner);
		r.s=first~r.s;
		return r;
	}
	static CompoundExp source(FunctionDef fd){ // (of the body of the analyzed function `fd`, or `null` if there are no such variables)
		import ast.looplowering:flattenStatementBlocks;
		if(!fd.origBody_||!fd.body_) return null;
		ComponentVariables r;
		r.collect(fd);
		if(!r.definitions.length&&!r.variables.byValue.any!(vs=>vs.byValue.any!(s=>!!s))) return null;
		auto src=r.body_(flatSource(fd),fd,Shapes.init);
		src.s=flattenStatementBlocks(src.s);
		return r.found&&!r.failed?src:null;
	}
}
private SeparatedResults* separating; // (see `callProjection`)
private struct SeparatedResults{ // (the classical results of the calls of local functions that also return quantum values, which other local functions compute from the classical arguments, e.g., `k':=g'(l); (q,k''):=g(q,l); forget(k''=k'); k:=k';` for `(q,k):=g(q,l);` with `def g'(l:!ℕ)⇒l+1;` for `def g(q:𝔹,l:!ℕ){ …; return (q,l+1); }`, see `classicalSlice` for functions at the top level: the reversal of the call receives these results, and it recomputes them without the quantum values)
	FunctionDef fd;
	MapX!(const(char)*,FunctionDef) analyzed; // (the local functions, by location)
	MapX!(const(char)*,CallExp) calls; // (the analyzed calls of such functions, by the location of the definition that binds the results)
	IdMapX!(FunctionDef,Id) names; // (of the functions that compute the classical results)
	FunctionDef[] work;
	SetX!FunctionDef failed;
	IdMapX!(FunctionDef,FunctionDef) slices;
	Q!(FunctionDef,CompoundExp)[] places; // (of the definitions of functions in the slices)
	private static SetX!Id received; // (the variables for the results that such calls bind)
	static bool mixed(FunctionDef fd){ // (a local function that returns classical and quantum values)
		if(!fd||!fd.name||fd.isSquare||fd.isToplevelDeclaration()||!fd.ftype||!fd.body_||fd.isSemError()) return false;
		auto cod=fd.ftype.cod;
		return !cod.isClassical()&&classicalPaths(cod).length&&fd.ftype.annotation>=Annotation.mfree&&fd.ftype.captureAnnotation<=CaptureAnnotation.const_;
	}
	static FunctionDef callee(CallExp ce){
		auto id=ce&&!ce.isSquare?cast(Identifier)unwrap(ce.e):null;
		auto fd=id&&id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null; // (also in blocks that have their own versions of a function, e.g., as a branch forgets it)
		return mixed(fd)?fd:null;
	}
	static CallExp callOf(Expression e){ // (also of a closure that the call consumes, e.g., `let { t:=g(q); forget(g); } in t`)
		e=unwrap(e);
		if(auto le=cast(LetExp)e) if(auto id=cast(Identifier)unwrap(le.e)) foreach(s;le.s.s) if(auto de=cast(DefineExp)s) if(auto did=cast(Identifier)de.e1) if(did.id==id.id) return callOf(de.e2);
		return cast(CallExp)e;
	}
	Id sliceName(FunctionDef g){
		if(g in failed) return Id.init;
		if(g in names) return names[g];
		names[g]=freshName();
		work~=g;
		return names[g];
	}
	void collect(){
		visitAnalyzed(fd.body_,(Expression x){
			if(auto nfd=cast(FunctionDef)x) if(nfd.loc.rep.ptr&&nfd.loc.rep.ptr !in analyzed) analyzed[nfd.loc.rep.ptr]=nfd;
			auto de=cast(DefineExp)x;
			auto ce=de&&de.loc.rep.ptr?callOf(de.e2):null;
			auto g=callee(ce);
			if(!g||g !is fd&&!isLocal(g)&&capturesLocal(g)) return; // (TODO: a function of an enclosing function that captures variables of that function)
			bool done(Expression e){
				e=unwrap(e);
				if(auto tpl=cast(TupleExp)e) return tpl.e.all!done;
				auto id=cast(Identifier)e;
				return !id||!id.type||!id.type.isClassical()||id.id in received;
			}
			if(done(de.e1)&&!(cast(Identifier)unwrap(de.e1)&&!de.e1.type.isClassical())) return;
			if(de.loc.rep.ptr !in calls) calls[de.loc.rep.ptr]=ce;
		});
	}
	bool isLocal(FunctionDef g){ return fd.fscope_&&g.scope_&&g.scope_.isNestedIn(fd.fscope_); }
	static bool capturesLocal(FunctionDef g){ return g.capturedDecls.any!(d=>d&&d !is g&&!d.isToplevelDeclaration()); }
	static CompoundExp named(FunctionDef fd){ // (the source of the body of the analyzed function `fd` whose local functions with such calls return their classical results by name, without early returns, or `null` if they do)
		if(!fd.origBody_||!fd.body_) return null;
		SeparatedResults r;
		r.fd=fd;
		r.collect();
		if(!r.calls.length) return null;
		bool found=false;
		auto source=fd.origBody_.copy();
		visitFunctions(source,(FunctionDef nfd){
			auto g=nfd.loc.rep.ptr?r.analyzed.get(nfd.loc.rep.ptr,null):null;
			if(!g||!mixed(g)) return;
			if(auto nbody=withoutEarlyReturns(g,null,true)){
				nfd.body_=nbody;
				found=true;
			}
		},(LambdaExp le){ le.orig=le.fd.copy(); }); // (for copies)
		return found?source:null;
	}
	FunctionDef slice(FunctionDef g){ // (not analyzed)
		auto ss=mergeCompound(g.body_.s);
		auto ret=ss.length?cast(ReturnExp)ss[$-1]:null;
		if(!ret||ss[0..$-1].any!(s=>!!mayReturn(s))||hasNestedBlock(g.body_.s)) return null;
		return sliceDefinition(g,g.ftype.cod,ret,names[g]);
	}
	Expression[] separated(DefineExp de,CallExp ace,FunctionDef g){ // (`ace`: the analyzed call, or `null` if this is not supported)
		auto ce=cast(CallExp)unwrap(de.e2);
		if(!ce) return null;
		auto loc=de.loc;
		Expression variable(Id n){ return mk!Identifier(loc,n); }
		Expression define(Expression l,Expression r){ return mk!DefineExp(loc,l,r); }
		Expression[] r,args;
		auto tpl=cast(TupleExp)unwrap(ce.arg),atpl=cast(TupleExp)unwrap(ace.arg);
		if(g.isTuple&&(!tpl||!atpl||tpl.length!=g.params.length||atpl.length!=tpl.length)) return null;
		foreach(input;classicalInputs(g)){
			auto a=atPath(g.isTuple?tpl.e[input[0]]:ce.arg,input[1]),aa=atPath(g.isTuple?atpl.e[input[0]]:ace.arg,input[1]);
			if(!a||!aa||aa.subexpressions.any!(x=>x.type&&!x.type.isClassical())) return null; // (see `callProjection`)
			if(a.subexpressions.any!(x=>!!cast(CallExp)x)){ // (evaluated once)
				auto n=freshName();
				r~=define(variable(n),a);
				auto id=variable(n);
				if(input[1].length) (cast(TupleExp)unwrap(atPath(g.isTuple?tpl.e[input[0]]:ce.arg,input[1][0..$-1]))).e[input[1][$-1]]=id;
				else if(g.isTuple) tpl.e[input[0]]=id;
				else ce.arg=id;
				a=id;
			}
			args~=a.copy();
		}
		Expression[] computed;
		Expression[] bind(Expression type,Expression p,ref Expression value,Expression result){ // (the statements for `p:=result`; `p`: the pattern of the definition or a part of it, or `null` for one whose value `value` becomes; `null` if this is not supported)
			auto tt=openedTuple(type);
			auto pt=p?cast(TupleExp)p:null;
			if(!tt||(pt?pt.length!=tt.length:p&&!cast(Identifier)p)) return null;
			Expression[] ps,vs,checks,nested,definitions;
			foreach(i;0..tt.length){
				auto c=pt?pt.e[i]:null;
				Expression v=null;
				if(tt[i].isClassical()){
					auto k=freshName(),n=freshName();
					received.insert(n);
					computed~=variable(k);
					checks~=mk!ForgetExp(loc,variable(n),variable(k));
					if(c) definitions~=define(c,variable(k));
					v=variable(k);
					ps~=variable(n);
				}else if(classicalPaths(tt[i]).length){ // (which the analysis would define from a temporary)
					auto n=freshName();
					auto r=bind(tt[i],c,v,variable(n));
					if(!r) return null;
					nested~=r;
					ps~=variable(n);
				}else if(c) ps~=c;
				else{
					auto n=freshName();
					v=variable(n);
					ps~=variable(n);
				}
				vs~=v;
			}
			if(!pt){
				value=mk!TupleExp(loc,vs);
				if(p) definitions~=define(p,value);
			}
			auto r=mk!DefineExp(loc,mk!TupleExp(loc,ps),result);
			return [cast(Expression)r]~checks~nested~definitions;
		}
		Expression value;
		auto bound=bind(g.ftype.cod,de.e1,value,de.e2);
		if(!bound) return null;
		return r~define(tupleIfMany(computed,loc),mk!CallExp(loc,variable(names[g]),tupleIfMany(args,loc),false,false))~bound;
	}
	void rewrite(Expression e){ // (the source `e`)
		if(!e) return;
		if(auto ce=cast(CompoundExp)e){
			Expression[] r;
			foreach(s;ce.s){
				rewrite(s);
				if(auto nfd=cast(FunctionDef)s) if(auto g=nfd.loc.rep.ptr?analyzed.get(nfd.loc.rep.ptr,null):null) if(auto l=slices.get(g,null)) r~=l;
				auto de=cast(DefineExp)s;
				auto ace=de&&de.loc.rep.ptr?calls.get(de.loc.rep.ptr,null):null;
				auto g=callee(ace);
				if(g&&g in slices) if(auto n=separated(de,ace,g)){ r~=n; continue; }
				r~=s;
			}
			ce.s=r;
			return;
		}
		if(auto nfd=cast(FunctionDef)e) return rewrite(nfd.body_);
		if(auto le=cast(LambdaExp)e){
			rewrite(le.fd.body_);
			le.orig=le.fd.copy(); // (for copies)
			return;
		}
		if(auto fe=cast(ForExp)e) return rewrite(fe.bdy);
		if(auto we=cast(WithExp)e) return rewrite(we.bdy); // (the reversal keeps the transformation)
		foreach(c;e.components) rewrite(c);
	}
	static CompoundExp source(FunctionDef fd){ // (of the body of the analyzed function `fd` with these functions, or `null` if there are no such calls or this is not supported)
		if(!fd.origBody_||!fd.body_) return null;
		SeparatedResults r;
		r.fd=fd;
		r.collect();
		if(!r.calls.length) return null;
		auto outer=separating;
		separating=&r;
		scope(exit) separating=outer;
		for(;;){
			r.names.clear(); r.work=null; r.slices.clear(); r.places=null;
			foreach(_,ce;r.calls) r.sliceName(callee(ce));
			bool ok=true;
			while(ok&&r.work.length){
				auto g=r.work[0];
				r.work=r.work[1..$];
				if(auto l=r.slice(g)) r.slices[g]=l;
				else{ r.failed.insert(g); ok=false; }
			}
			if(ok) break;
		}
		if(!r.slices.length) return null;
		foreach(p;r.places) if(auto l=r.slices.get(p[0],null)) p[1].s~=l.copy();
		auto src=flatSource(fd);
		r.rewrite(src);
		Expression[] first; // (of the function itself or of functions outside of it)
		foreach(g,l;r.slices) if(!r.isLocal(g)) first~=l;
		src.s=first~src.s;
		return src;
	}
}
}
static if(language==silq)
private Expression[] returningStatements(Expression[] s){ // (with the statements of nested blocks that return, e.g., of a lowered loop, whose function contains the code after the loop)
	import ast.looplowering:containsReturn;
	Expression[] r;
	foreach(e;s){
		auto ce=cast(CompoundExp)e;
		if(ce&&containsReturn(ce)) r~=returningStatements(ce.s);
		else r~=e;
	}
	return r;
}
static if(language==silq)
private CompoundExp withoutEarlyReturns(FunctionDef fd,CompoundExp body_=null,bool named=false){ // (`named`: also if there are no other ones, but the function returns classical and quantum values that are not the components of a tuple expression, e.g., `(r,s):=g(q); return (r,s);` for `return g(q);`; the source `body_` of the body of the analyzed function `fd` with a single `return` at its end, or `null` if it has no other ones or they are within loops, e.g., `if n==0 { r:=q; } else { …; r:=e; } return r;` for `if n==0 { return q; } …; return e;`)
	import ast.looplowering:containsReturn,visitStm;
	if(!body_) body_=fd.origBody_;
	if(!body_) return null;
	auto stms=body_.s;
	if(!stms.length) return null;
	auto types=fd.ftype&&!fd.ftype.cod.isClassical()&&classicalPaths(fd.ftype.cod).length?openedTuple(fd.ftype.cod):null; // (of the components of the results)
	if(!stms[0..$-1].any!containsReturn&&(cast(ReturnExp)stms[$-1]||!containsReturn(stms[$-1]))){
		auto ret=cast(ReturnExp)stms[$-1];
		if(!named||!types||!ret||cast(TupleExp)ret.e) return null; // TODO: nested tuples
	}
	Id[] results; // (one for each component if all of them return tuples, as classical and quantum components are reversed in different ways)
	size_t length=size_t.max;
	visitStm(body_,(Expression x){
		auto ret=cast(ReturnExp)x;
		if(!ret) return;
		auto tpl=cast(TupleExp)ret.e;
		auto n=tpl&&tpl.length?tpl.length:types&&!tpl?types.length:0;
		length=length==size_t.max||length==n?n:0;
	});
	bool tuple=length&&length!=size_t.max;
	foreach(i;0..tuple?length:1) results~=freshName();
	size_t copies=0; // (of the code after conditionals whose branches both may continue)
	static bool returns(Expression[] stms){ // (on all paths)
		return stms.any!((s){
			if(auto ce=cast(CompoundExp)s) return returns(ce.s);
			if(auto ite=cast(IteExp)s) return ite.othw&&returns(ite.then.s)&&returns(ite.othw.s);
			return !!cast(ReturnExp)s;
		});
	}
	Expression[] define(Expression e,Location loc){
		if(tuple&&!cast(TupleExp)e) return [mk!DefineExp(loc,mk!TupleExp(loc,results.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array),e)]; // (e.g., a call)
		if(tuple) return iota(length).map!(delegate Expression(i)=>mk!DefineExp(loc,mk!Identifier(loc,results[i]),(cast(TupleExp)e).e[i])).array;
		if(fd.rret) e=mk!TypeAnnotationExp(loc,e,fd.rret.copy(),TypeAnnotationType.annotation);
		return [mk!DefineExp(loc,mk!Identifier(loc,results[0]),e)];
	}
	MapX!(const(char)*,IteExp) analyzed; // (the conditionals of the analyzed body by their locations, `null` if there are several)
	if(fd.body_) visitStm(fd.body_,(Expression x){ if(auto ite=cast(IteExp)x){ auto l=ite.loc.rep.ptr; analyzed[l]=l in analyzed?null:ite; } });
	Expression[] dropped(IteExp ite,bool then,Expression[] rest){ // (forgets of the variables that the end of a branch drops and that the code after the conditional defines again)
		auto source=analyzed.get(ite.loc.rep.ptr,null);
		auto branch=source?then?source.then:source.othw:null;
		if(!branch||!branch.blscope_) return null;
		Expression[] r;
		SetX!Id defined;
		void targets(Expression e){
			e=unwrap(e);
			if(auto id=cast(Identifier)e) defined.insert(id.id);
			else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) targets(c);
			else if(auto vec=cast(VectorExp)e) foreach(c;vec.e) targets(c);
			else if(auto ce=cast(CatExp)e){ targets(ce.e1); targets(ce.e2); }
		}
		foreach(s;rest) visitStm(s,(Expression x){
			if(auto de=cast(DefineExp)x) targets(de.e1);
			else if(auto nfd=cast(FunctionDef)x) if(nfd.name) defined.insert(nfd.name.id);
		});
		Id[] names;
		foreach(d;chain(branch.blscope_.forgottenVarsOnEntry,branch.blscope_.forgottenVars)) if(d.name&&d.name.id in defined) names~=d.name.id;
		static bool forgets(Expression[] ss,Id n){ // (without a value)
			bool r=false;
			foreach(s;ss) visitStm(s,(Expression x){ if(auto fe=cast(ForgetExp)x) if(!fe.val) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) r|=nameOf(id)==n; });
			return r;
		}
		auto block=then?ite.then:ite.othw;
		if(block) foreach(s;flatten(branch.s)) foreach(n;chain(definedNames(s),changedNames(s))) if(n in defined&&forgets(branch.s,n)&&!forgets(block.s,n)&&!names.canFind(n)) names~=n; // (a variable of the branch that the analysis forgets after its last use)
		foreach(n;names) r~=mk!ForgetExp(ite.loc,mk!Identifier(ite.loc,n),null);
		return r;
	}
	bool rec(ref Expression[] stms){ // (such that the statements define the results instead)
		foreach(i,s;stms){
			if(!containsReturn(s)) continue;
			auto rest=stms[i+1..$];
			if(auto ret=cast(ReturnExp)s){
				stms=stms[0..i]~define(ret.e,ret.loc);
				return true;
			}
			if(auto ce=cast(CompoundExp)s){
				stms=stms[0..i]~ce.s~rest;
				return rec(stms);
			}
			auto ite=cast(IteExp)s;
			if(!ite) return false;
			auto then=ite.then.s,othw=ite.othw?ite.othw.s:[];
			bool ends=returns(othw);
			if(!returns(then)){
				if(!ends&&++copies>16) return false;
				then=then~dropped(ite,true,rest)~(ends?rest:rest.map!(x=>x.copy()).array);
			}
			if(!ends) othw=othw~dropped(ite,false,rest)~rest;
			if(!rec(then)||!rec(othw)) return false;
			auto block(Expression[] s,Location loc){ return mk!CompoundExp(loc,s); }
			stms=stms[0..i]~mk!IteExp(ite.loc,ite.cond,block(then,ite.then.loc),block(othw,ite.othw?ite.othw.loc:ite.loc));
			return true;
		}
		if(tuple) return false;
		auto unit=mk!TupleExp(fd.loc,(Expression[]).init);
		stms=stms~define(unit,fd.loc);
		return true;
	}
	auto r=body_.copy();
	auto rstms=r.s;
	if(!rec(rstms)) return null;
	Expression result=mk!Identifier(fd.loc,results[0]);
	if(tuple) result=mk!TupleExp(fd.loc,results.map!(delegate Expression(n)=>mk!Identifier(fd.loc,n)).array);
	r.s=rstms~mk!ReturnExp(fd.loc,result);
	return r;
}

static if(language==silq)
bool[] constForReversedCall(FunTy type,FunTy callType){ // (the parameters of a function of type `type` that a reversed call takes as inputs that knows it as a function of type `callType`, e.g., also `x` of `def f[a:*](xs:a^2,x:!a)` for `f[𝔹]`, while the type of the function leaves it open, as `!a` can be `𝟙`)
	auto r=type.isConstForReverse.array;
	if(type.nargs==callType.nargs) foreach(i,ref c;r) if(!c) c=type.argTy(i).isClassical()&&callType.isConstForReverse[i];
	return r;
}
static if(language==silq)
FunctionDef reverseFunction(FunctionDef fd,bool[] constForReverse=null)in{ // (`constForReverse`: the parameters that the reversed function takes as inputs, see `constForReversedCall`)
	assert(fd.scope_&&fd.ftype&&fd.ftype.captureAnnotation<=CaptureAnnotation.const_&&fd.ftype.annotation>=Annotation.mfree);
}do{
	enum flags=LowerDefineFlags.createFresh|LowerDefineFlags.reverseMode;
	enum unchecked=true; // TODO: ok?
	enum noImplicitDup=false;
	if(constForReverse&&equal(constForReverse,fd.ftype.isConstForReverse)) constForReverse=null;
	if(!constForReverse&&fd.reversed) return fd.reversed;
	if(constForReverse) foreach(r;fd.reversedFor) if(equal(r.reversedInputs,constForReverse)) return r;
	auto sc=fd.scope_, ft=fd.ftype;
	auto asc=sc;
	static if(language==silq){ // (the function is defined before a `return` of its scope, which hides the classical variables from outside from the code after it, see `Scope.hiddenAfterReturn`, while the run reverses it later, e.g., `s` in `def g(φ:𝔹)mfree{ if s==2 { φ:=X(φ); } return φ; } φ:=reverse(g)(φ); return measure(φ);` in a branch next to one that aborts: its captures are visible to the analysis of the reversed body, but no other hidden variables, e.g., not the version of `s` that the code after a conditional continues from a branch that consumes `s` and aborts, while the other branch defines `g` with its own version of `s`, see `ast.semantic_.continueAbortingBranches`)
		foreach(meaning;fd.capturedDecls) if(meaning) meaning.revealedAfterReturn=true;
		scope(exit) foreach(meaning;fd.capturedDecls) if(meaning) meaning.revealedAfterReturn=false;
	}
	Q!(Declaration,Identifier)[] renamedCaptures; // (the captures that the insertion renames where keepName cannot restore their names, with their earlier renames: the analysis of the reversed body refers to them, then they get their names back, see below)
	void keepName(Scope scope_,Declaration decl,Identifier prev){ // (the context of the closure holds its captures by their names, which the reversed function keeps: the insertion renames a capture whose name a variable of an enclosing scope has, e.g., the version of `s` of a branch whose sibling consumes `s` and aborts, which the code after the conditional continues as another version of `s`, see `ast.semantic_.continueAbortingBranches`)
		static if(language==silq) if(auto pname=prev?prev:decl.name) if(decl.rename&&decl.rename.id!=pname.id&&decl.scope_ is scope_&&(!prev||scope_.rnsymtab.get(prev.id,null))) renamedCaptures~=q(decl,prev); // (the name is taken, e.g., by the consumed version that the call of `reverse` leaves, `g` for `reverse(g)` after `g:=k coerce 𝔹 →mfree 𝔹;` in the `else` branch of a conditional whose aborting branch consumes `g`)
		if(!prev||!decl.rename||decl.rename.id==prev.id||decl.scope_ !is scope_||scope_.rnsymtab.get(prev.id,null)) return;
		scope_.symtabRemove(decl);
		decl.rename=prev;
		scope_.symtabInsert(decl);
	}
	foreach(meaning;fd.capturedDecls){ // TODO: this is a bit hacky
		if(meaning&&meaning.scope_&&meaning.scope_.canInsert(meaning.name.id)){
			auto scope_=meaning.scope_,prev=meaning.rename;
			meaning.scope_=null;
			meaning.rename=null;
			scope_.clearConsumed(); // TODO: get rid of this
			if(!scope_.insert(meaning,true))
				fd.setSemError();
			else keepName(scope_,meaning,prev);
		}
	}
	void resurrect(Declaration decl){ // TODO: this is a bit hacky
		if(!decl||!decl.name||!decl.name.id) return;
		auto scope_=decl.scope_;
		if(!scope_||!scope_.canInsert(decl.name.id)) return;
		auto prev=decl.rename;
		decl.scope_=null;
		decl.rename=null;
		scope_.clearConsumed(); // TODO: get rid of this
		if(!scope_.insert(decl,true))
			fd.setSemError();
		else keepName(scope_,decl,prev);
	}
	resurrect(fd);
	for(auto c=sc;c;c=c.parentScope())
		if(auto fsc=cast(FunctionScope)c)
			resurrect(fsc.fd);
	static if(language==silq){ // (the variables that `typeof` operands in the function mention, e.g., `b` in `λ(x:typeof(X(b)))qfree⇒x` after the call consumed it: the analysis of the copies of the function looks them up again; unlike the captures, the code that runs afterwards may read them under their current names, so they are not renamed)
		Q!(Declaration,Declaration)[] revealed;
		foreach(meaning;fd.typeofMentions) if(meaning.scope_&&meaning.name) revealed~=q(meaning,meaning.scope_.reveal(meaning));
		foreach(meaning;fd.capturedDecls) if(meaning&&meaning.scope_&&meaning.name&&!meaning.scope_.canInsert(meaning.name.id)) revealed~=q(meaning,meaning.scope_.reveal(meaning,true)); // (a capture whose name a later version of its variable took in its scope, which the insertion above does not replace, e.g., `t` after `t[0]+=1;` in the body of a loop after the definition of the function: the analysis of the copies of the function finds the capture, as the analysis of the function did, not the later version, whose type differs, e.g., `𝔹^t[0]`)
		scope(exit) foreach_reverse(r;revealed) if(r[0].scope_) r[0].scope_.unreveal(r[0],r[1]);
	}
	auto r=reverseCallRewriter(fd.ftype,fd.loc,constForReverse);
	auto bfd=fd;
	void analyzeAgain(CompoundExp source){ // (reverses `source` instead of the body of `fd` if it is analyzed without errors)
		auto src=new FunctionDef(null,fd.params.map!(p=>p.copy()).array,fd.isTuple,fd.rret?fd.rret.copy():null,source);
		src.copyIntrinsicFieldsFrom(fd);
		static if(language==silq) src.reversalSource=true;
		else src.keepLoops=true;
		src.loc=fd.loc;
		src.scope_=sc;
		src=cast(FunctionDef)presemantic(src,sc);
		if(src) src=functionDefSemantic(src,sc);
		if(src&&(src.isSemCompleted()||src.sstate==SemState.passive)) bfd=src;
		foreach(meaning;fd.capturedDecls) resurrect(meaning); // (the analysis of `src` consumes the captures that it moves, as the definition of `fd` did)
	}
	static if(language==silq){
		import ast.looplowering:containsReturn,hasReturningLoop;
		auto returnsInLoop=fd.body_&&fd.origBody_&&hasReturningLoop(fd.origBody_); // (early returns become those of recursive functions, whose reversals are supported)
	}else enum returnsInLoop=false;
	static if(language==silq){
		for(int i=0;i<8;i++) if(auto source=LiftedFunctions.source(bfd,!i)){ // (first the function itself, then the functions in it, also those that capture lifted ones)
			auto before=bfd;
			{
				sc.handler.suppress++;
				scope(exit) sc.handler.suppress--;
				analyzeAgain(source);
			}
			if(bfd is before) break;
		}else if(i) break;
		foreach(c;consumedCaptures(bfd)) if(c[1]&&c[1].isClassical()&&fd.body_){ // (the reversal would start from the value that the function captures, not from the changed one)
			sc.error(format("reversal of function that changes the captured variable `%s` not supported yet",c[0].name),fd.loc);
			enforce(0,text("errors while reversing function"));
		}
	}
	if(returnsInLoop||astopt.removeLoops&&bfd.body_&&bfd.origBody_&&hasLoop(bfd.origBody_)) analyzeAgain(bfd.origBody_.copy());
	static if(language==silq) if(returnsInLoop&&bfd !is fd) bfd.body_.s=returningStatements(bfd.body_.s);
	static if(language==silq) if(auto source=withoutEarlyReturns(bfd,returnsInLoop&&bfd !is fd&&hasReturningLoop(bfd.origBody_)?bfd.body_:null)){ // (also those before or after a lowered loop with returns, or in branches with such loops)
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) foreach(prepare;classicalResultPreparations) if(auto source=prepare(bfd)){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=copiedParameters(bfd)){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=copiedResults(bfd)){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=separateClassicalVersions(bfd)){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	// enforce(!argTypes.any!(t=>t.hasClassicalComponent()),"reversed function cannot have classical components in consumed arguments"); // lack of classical components may not be statically known at the point of function definition due to generic parameters
	auto fbody_=bfd.body_;
	if(!fbody_){
		if(isPrimitive(fd)){
			if(fd.name){
				auto id=mk!Identifier(fd.loc,fd.name.id);
				id.meaning=fd;
				id.type=fd.ftype;
				id.sstate=SemState.completed;
				auto ids=fd.params.map!(delegate Expression(p){
					auto id=new Identifier(p.name.id);
					id.constLookup=p.isConst;
					id.meaning=p;
					id.type=p.vtype;
					id.sstate=SemState.completed;
					id.loc=p.loc;
					return id;
				}).array;
				Expression arg;
				if(fd.isTuple){
					arg=new TupleExp(ids);
					arg.loc=fd.loc;
					arg.type=tupleTy(ids.map!(id=>id.type).array);
					arg.sstate=SemState.completed;
				}else{
					assert(ids.length==1);
					arg=ids[0];
				}
				auto ce=mk!CallExp(fd.loc,id,arg,fd.isSquare,false);
				ce.type=fd.ftype.tryApply(arg,fd.isSquare);
				ce.sstate=SemState.completed;
				auto ret=mk!ReturnExp(fd.loc,ce);
				ret.type=bottom;
				ret.sstate=SemState.completed;
				auto cmp=new CompoundExp([ret]);
				cmp.loc=fd.loc;
				cmp.type=bottom;
				fbody_=cmp;
			}else{
				sc.error("cannot reverse nested function",fd.loc);
				enforce(0,text("errors while reversing function"));
			}
		}else{
			sc.error("cannot reverse function without body",fd.loc);
			enforce(0,text("errors while reversing function"));
		}
	}

	bool simplify=r.innerNeeded;
	ReturnExp getRet(CompoundExp bdy){
		if(!bdy||!bdy.s.length) return null;
		if(auto ret=cast(ReturnExp)bdy.s[$-1]) return ret;
		if(auto ce=cast(CompoundExp)bdy.s[$-1]) return getRet(ce);
		return null;
	}
	auto ret=getRet(fbody_);
	auto retLoc=fd.loc;
	static if(language==silq) if(fbody_.s.length&&fbody_.s[0..$-1].any!containsReturn){
		ret=null;
		foreach(x;fbody_.subexpressions) if(cast(ReturnExp)x){ retLoc=x.loc; break; }
	}
	if(!ret){
		sc.error("reversing early returns not supported yet",retLoc);
		enforce(0,text("errors while reversing function"));
	}
	static if(language==silq){
		PreparedStatements prepared;
		scope(exit) prepared.restore();
		prepared.process(fbody_);
		resolveForgets(fbody_);
	}
	static if(language==silq){
		auto consuming=ConsumingReads(fbody_.s);
		auto previous=enclosingInPlace;
		enclosingInPlace=false;
		scope(exit) enclosingInPlace=previous;
	}
	Id cpname,rpname;
	bool retDefReplaced=false;
	if(auto id=cast(Identifier)ret.e){
		if(!id.implicitDup&&validDefLhs!flags(id,sc,unchecked,noImplicitDup)){
			auto name=(id.meaning&&id.meaning.name?id.meaning.name:id).id;
			if(!r.constIndices.any!(i=>fd.params[i].name&&fd.params[i].name.id==name)){
				retDefReplaced=true;
				rpname=name;
			}
		}
	}
	if(!retDefReplaced) rpname=freshName();
	Expression dom, cod;
	bool isTuple;
	bool[] isConst;
	Id[] pnames;
	Expression constUnpack=null;
	bool separate=false; // (the type of the returned value mentions parameters, e.g., `𝔹^n` for `def prepare(n:!ℕ)mfree:𝔹^n`, see `FunctionDef.separateInputs`)
	foreach(id;r.returnType.freeIdentifiers){
		if(!id.meaning){
			static if(language==silq) if(r.constIndices.any!(i=>fd.params[i].name&&fd.params[i].name.id==id.id)){
				separate=true;
				continue;
			}
			sc.error("reversing functions whose domain depends on codomain not supported yet",fd.loc);
			enforce(0,text("errors while reversing function"));
		}
	}
	if(separate){
		cod=r.movedType;
		isTuple=true;
		foreach(i;r.constIndices){
			if(!fd.params[i].name) fd.params[i].name=new Identifier(freshName());
			isConst~=true;
			pnames~=fd.params[i].name.id;
		}
		isConst~=false;
		pnames~=rpname;
	}else if(simplify&&r.constIndices.empty){
		dom=r.returnType;
		cod=r.movedType;
		isTuple=false;
		isConst=[false];
		pnames=[rpname];
	}else if(simplify&&isEmptyTupleTy(r.returnType)){
		dom=r.constType;
		cod=r.movedType;
		isTuple=r.constTuple;
		isConst=r.constIndices.map!(_=>true).array;
		pnames=r.constIndices.map!(i=>fd.params[i].name.id).array;
	}else{
		dom=tupleTy(r.constLast?[r.returnType,r.constType]:[r.constType,r.returnType]);
		cod=r.movedType;
		isTuple=true;
		isConst=r.constLast?[false,true]:[true,false];
		auto cids=r.constIndices.map!((i){
			auto name=fd.params[i].name.name;
			Expression id=mk!Identifier(fd.params[i].loc,name);
			return id;
		}).array;
		assert(r.constTuple||cids.length==1);
		if(r.constTuple){
			cpname=freshName();
			auto clhs=new TupleExp(cids);
			auto cloc=cids.length?cids[0].loc.to(cids[$-1].loc):fd.loc;
			clhs.loc=cloc;
			auto crhs=mk!Identifier(cloc,cpname);
			constUnpack=new DefineExp(clhs,crhs);
			// TODO: unpacked variables will not be const declarations, maybe conflicts with implicit dup?
		}else{
			assert(cids.length==1);
			auto id=cast(Identifier)cids[0];
			assert(!!id);
			cpname=id.id;
		}
		pnames=r.constLast?[rpname,cpname]:[cpname,rpname];
	}
	assert(pnames.length==isConst.length);
	auto params=iota(pnames.length).map!((i){
		auto pname=mk!Identifier(fd.loc,pnames[i]);
		Expression type;
		if(separate){
			Expression.CopyArgs cargs={preserveMeanings: true};
			type=(i+1<pnames.length?r.ft.argTy(r.constIndices.array[i]):r.returnType).copy(cargs);
		}else if(!isTuple){
			assert(i==0);
			type=dom;
		}else{
			auto tt=dom.isTupleTy;
			assert(!!tt&&tt.length==pnames.length);
			type=tt[i];
		}
		auto param=mk!Parameter(pname.loc,isConst[i],pname,type);
		return param;
	}).array;
	Expression retRhs;
	if(simplify&&isEmptyTupleTy(r.returnType)) retRhs=new TupleExp([]);
	else retRhs=new Identifier(rpname);
	retRhs.loc=ret.loc;
	retRhs.type=r.returnType;
	retRhs.loc=ret.loc;
	auto body_=new CompoundExp([]);
	body_.loc=fbody_.loc;
	auto result=new FunctionDef(null,params,isTuple,cod,body_);
	foreach(name, val; fd.attributes) {
		if(copyAttr(name)) result.attributes[name] = val;
	}
	result.isSquare=fd.isSquare;
	result.annotation=fd.annotation;
	result.scope_=sc;
	static if(language==silq) result.separateInputs=separate;
	result=cast(FunctionDef)presemantic(result,sc);
	assert(!!result);
	static if(language==silq){ // (the names that the code of the function binds to its own parameters and variables and to nothing else: the analysis of the reversed function does not look them up outside of it, e.g., `φ` in `return (λ()⇒φ)();` with a `moved` parameter `φ`, which the reversed function does not define before the lambda, while a variable of an enclosing scope of the same name is visible there)
		SetX!Id outer;
		foreach(p;fd.params) if(p.name) result.reversedOwnIds.insert(p.name.id);
		foreach(x;fbody_.subexpressions) if(auto id=cast(Identifier)x) if(auto m=id.meaning) if(m.name&&m.scope_){
			if(bfd.fscope_&&m.scope_.isNestedIn(bfd.fscope_)) result.reversedOwnIds.insert(m.name.id);
			else outer.insert(m.name.id);
		}
		foreach(c;fd.capturedDecls) if(c&&c.name) outer.insert(c.name.id);
		foreach(m;fd.typeofMentions) if(m.name) outer.insert(m.name.id);
		foreach(n;outer) result.reversedOwnIds.remove(n);
	}
	if(fd.annotation>=Annotation.qfree && r.movedIndices.empty){
		Expression argExp;
		if(isEmptyTupleTy(r.constType)) argExp=new TupleExp([]);
		else if(cpname){ // TODO: would probably be better to not create the temporary at all in this case
			argExp=new Identifier(cpname);
		}else{
			argExp=isTuple?new TupleExp(fd.params.map!(p=>cast(Expression)p.name.copy()).array):fd.params[0].name.copy();
		}
		Expression call=null;
		argExp.loc=fd.loc; // TODO: use precise parameter locations
		argExp.type=r.constType;
		auto nfd=fd.copy();
		auto fun=mk!LambdaExp(fd.loc,nfd);
		call=new CallExp(fun,argExp,fd.isSquare,false);
		call.loc=fd.loc;
		auto fe=New!ForgetExp(retRhs,call);
		fe.loc=fd.loc;
		body_.s=[fe];
	}else{
		bool retDefNecessary=!(isEmptyTupleTy(r.returnType)&&cast(TupleExp)ret.e||retDefReplaced);
		static if(language==silq) auto retForgets=uncomputationOf(ret.uncomputation,ret.forgottenVars,ret.loc); // (forgotten after the return value)
		else Expression[] retForgets=[];
		static if(language==silq) auto retDef=retDefNecessary?receivedResult(ret.e,retRhs,ret.loc,result.fscope_,unchecked,noImplicitDup):null;
		else auto retDef=retDefNecessary?lowerDefine!flags(ret.e,retRhs,ret.loc,result.fscope_,unchecked,noImplicitDup):null;
		auto movedNames=r.movedIndices.map!(i=>fd.params[i].name.name).array;
		Expression[] movedTypes;
		if(r.movedTuple){
			auto tt=r.movedType.isTupleTy();
			assert(!!tt);
			movedTypes=iota(tt.length).map!(i=>tt[i]).array;
		}else movedTypes=[r.movedType];
		auto makeMoved(size_t i){
			Expression r;
			if(isEmptyTupleTy(movedTypes[i])) r=new TupleExp([]); // TODO: use last-use analysis instead
			else r=new Identifier(movedNames[i]);
			r.loc=ret.loc;
			r.type=movedTypes[i];
			return r;
		}
		auto argExp=r.movedTuple?new TupleExp(iota(movedTypes.length).map!makeMoved.array):makeMoved(0);
		argExp.loc=fd.loc; // TODO: use precise parameter locations
		argExp=new TypeAnnotationExp(argExp,cod,TypeAnnotationType.coercion);
		argExp.loc=fd.loc; // TODO: use precise parameter locations
		Expression argRet=mk!ReturnExp(argExp.loc,argExp);
		auto given=(retDef?definedNames(retDef):[])~(retDefReplaced?[rpname]:[]);
		auto received=r.constIndices.filter!(i=>!!fd.params[i].name).map!(i=>fd.params[i].name.id).array; // (parameters of the reversed function as well)
		Id[] copied,excludedCopied; // (classical parameters that the function changes or returns: the reversal recomputes them on copies, as the variables of an enclosing block in `lowerLetDefine`)
		CompoundExp reversal(Expression[] stmts){ // (`null` if it is not supported)
		copied=excludedCopied=null;
		static if(language==silq) foreach(i;r.constIndices) if(auto p=fd.params[i].name) if(!fd.params[i].isConst){
			if(stmts.any!(s=>!changedNames(s).canFind(p.id)&&s.subexpressions.any!(x=>cast(DefineExp)x&&definedNames(x).canFind(p.id)&&!changedNames(x).canFind(p.id)&&!movedIntoItself(x,p.id)))) continue; // (another variable of the same name, unlike, e.g., `m` in `if c { l:=m; …; m:=l; }` or in `if c { (y,m):=(H(y),m); }`)
			if(given.canFind(p.id)||stmts.any!(s=>changedNames(s).canFind(p.id))) copied~=p.id;
		}
		auto nerrors=sc.handler.nerrors;
		Id[] dropped; // (the classical variables of the function that it does not return: the reversal does not receive their values, see `unused`)
		static if(language==silq) foreach(n;stmts.map!classicalEscapingNames.joiner){
			if(given.canFind(n)||dropped.canFind(n)||fd.params.any!(p=>p.name&&p.name.id==n)) continue;
			auto available=true;
			foreach(s;stmts) available=availableAfter(s,n,available);
			if(available) dropped~=n;
		}
		auto rev=mk!CompoundExp(fbody_.loc,reverseStatements(stmts~retForgets,retDef?[retDef]:[],bfd.fscope_,unchecked,noImplicitDup,true,false,given,received.filter!(n=>!copied.canFind(n)).array,copied,&excludedCopied,null,null,false,dropped));
		if(sc.handler.nerrors==nerrors) foreach(n;excludedCopied) if(!given.canFind(n)){ // (its changes are reversed in place, but the reversal does not receive the version at the end, e.g., if the classical part of a `with` statement reads a variable that the reversal changes in place, see `projection`)
			auto changing=mergeCompound(stmts).map!uncomputed.joiner.filter!(s=>changedNames(s).canFind(n)&&classifyStatement(s)!=ComputationClass.classical).array; // (as in `reverseStatements`)
			auto s=changing.find!(s=>!projection(s,bfd.fscope_));
			if(s.empty) s=changing;
			sc.error(format("reversal of change of classical parameter `%s` that is not returned not supported yet",n),s.empty?fd.loc:s.front.loc);
			return null;
		}
		return sc.handler.nerrors!=nerrors?null:rev;
		}
		CompoundExp rev;
		static if(language==silq){
			ExpandedWiths withs;
			withs.statements(fbody_.s[0..$-1]);
			withs.restore();
			if(withs.found){
				auto flags_=retDef?definedIdentifiers(retDef).map!(id=>q(id,id.implicitDup,id.byRef,id.moved)).array:null; // (`reverseStatements` changes them)
				CompoundExp attempt(Expression[] stmts){
					foreach(f;flags_) f[0].implicitDup=f[1],f[0].byRef=f[2],f[0].moved=f[3];
					sc.handler.suppress++;
					scope(exit) sc.handler.suppress--;
					auto errors=sc.handler.nsuppressed;
					auto r=reversal(stmts);
					return sc.handler.nsuppressed==errors?r:null;
				}
				rev=attempt(fbody_.s[0..$-1]);
				if(!rev){
					auto stmts=withs.statements(fbody_.s[0..$-1]);
					scope(exit) withs.restore();
					rev=attempt(stmts);
				}
				if(!rev) foreach(f;flags_) f[0].implicitDup=f[1],f[0].byRef=f[2],f[0].moved=f[3];
			}
		}
		if(!rev) rev=reversal(fbody_.s[0..$-1]); // (it reports the errors)
		if(!rev) enforce(0,text("errors while reversing function")); // (the reversal of a statement is not supported: the analysis of the reversed function would only report the uses of what it then does not define, e.g., `v` for `y:=(λ()⇒move(v))();`)
		static if(language==silq) eliminateLocalWitnesses(rev,sc);
		static if(language==silq) auto copies=copiesOf(rev,copied.map!(n=>cast(Id[2])[n,n]).array,excludedCopied,fd.loc,result.fscope_); // (an excluded one is reversed in place from the version that the reversal receives)
		else Expression[] copies=[];
		body_.s=mergeCompound((constUnpack?[constUnpack]:[])~copies~rev.s)~[argRet];
		static if(language==silq) sinkClosureForgets(body_.s);
	}
	static if(__traits(hasMember,astopt,"dumpReverse")) if(astopt.dumpReverse){
		import util.io:stderr;
		stderr.writeln(fd);
		stderr.writeln("-reverse→");
		stderr.writeln(result);
	}
	static if(language==silq) result.reverses=fd;
	result=functionDefSemantic(result,sc);
	static if(language==silq) result.reverses=null;
	static if(language==silq) foreach(rc;renamedCaptures){ // (the reversed function and the code of the function that the run continues refer to them by these names, under which the contexts of the closures hold them: they leave the symbol tables again, as when the run reverses the function, the version under the earlier name had left its scope)
		auto decl=rc[0],scope_=decl.scope_;
		if(!scope_||scope_.rnsymtab.get(decl.getId,null) !is decl) continue;
		scope_.symtabRemove(decl);
		decl.rename=rc[1];
	}
	if(result.sstate==SemState.passive) result.setSemCompleted(); // TODO: ok?
	enforce(result.isSemCompleted(),text("semantic errors while reversing function"));
	if(constForReverse){
		result.reversedInputs=constForReverse;
		fd.reversedFor~=result;
		return result;
	}
	if(equal(fd.ftype.isConst,only(true,false))) result.reversed=fd; // TODO: fix condition
	fd.reversed=result;
	return result;
}

static if(language==silq)
bool reportMissingInReversal(Identifier id,Scope sc){ // (reports that the reversal of a function needs a value that it does not receive and cannot recompute, e.g., `k` for `def f(t:𝔹×!ℕ)mfree{ (x,k):=t; return (x,k+1); }`; `false` if `id` is not used in a reversal)
	FunctionDef fd=null;
	for(auto f=sc.getFunction();f&&!fd;f=f.scope_?f.scope_.getFunction():null) fd=f.reverses;
	if(!fd) return false;
	Identifier use=null; // (in the function)
	visitAnalyzed(fd.body_,(Expression x){ if(auto xid=cast(Identifier)x) if(!use&&nameOf(xid)==id.id&&xid.type) use=xid; });
	auto classical=!use||use.type.isClassical();
	auto what=classical?"cannot recompute classical":"uses quantum";
	auto temporary=id.isTemporary||id.name.startsWith("__");
	auto variable=temporary?"value":format("variable `%s`",id.name);
	sc.error(format("reversal of %s %s %s%s",fd.name?format("function `%s`",fd.name.name):"function",what,variable,classical?"":" where it is not available"),id.loc);
	auto decl=use&&!temporary?use.meaning:null;
	while(decl&&decl.splitFrom) decl=decl.splitFrom;
	if(decl&&decl.name&&decl.name.loc.line&&decl.name.loc.rep !is id.loc.rep) sc.note("declared here",decl.name.loc);
	return true;
}

enum ComputationClass{
	bottom,
	classical,
	quantum,
	mixed,
	unsupported
}

ComputationClass join(ComputationClass a,ComputationClass b){
	with(ComputationClass){
		if(a==bottom) return b;
		if(b==bottom) return a;
		if(a==unsupported) return a;
		if(b==unsupported) return b;
		if(a==b) return a;
		return mixed;
	}
}

ComputationClass classifyExpression(Expression e){
	with(ComputationClass){
		if(isClassicalExp(e)) return classical;
		if(e.type.hasClassicalComponent()) return mixed;
		return quantum;
	}
}

static if(language==silq){
private bool isAbortingCall(Expression e){ return cast(CallExp)e&&divergesWithoutReturn(e)&&withoutQuantum(e); } // (a statement that calls a function whose return type is `⊥`, without quantum arguments)
private bool withoutQuantum(Expression e){ // (no quantum values, closures or `return` statements)
	return e.subexpressions.all!(x=>(!x.type||x.type.isClassical())&&!cast(LambdaExp)x&&!cast(FunctionDef)x&&!cast(ReturnExp)x);
}
private Expression replacing(Expression e){ // (the loop or the assignment without quantum values that a statement is, whose changes of classical variables cannot be reversed in place, or `null`, e.g., `while 2^k<n { k+=1; }` or `k=0`)
	if(!cast(WhileExp)e&&!cast(DoWhileExp)e&&!cast(AssignExp)e) return null;
	if(auto dw=cast(DoWhileExp)e) if(dw.reset&&!dw.implicitReset) return null;
	return withoutQuantum(e)?e:null;
}
private string unsupportedReversal(Expression e){
	if(cast(WhileExp)e) return "reversal of while loops not supported yet";
	if(cast(DoWhileExp)e) return "reversal of do-while loops not supported yet";
	return "reversal of functions containing assignments not supported yet";
}
}
static if(language==silq){
private final class IterationCount: DefineExp{ // (the definition of the number of iterations of a loop, see `countedLoop`, which is only analyzed as a part of the reversal)
	this(Expression e1,Expression e2){ super(e1,e2); }
	override DefineExp copyImpl(CopyArgs args){ return new DefineExp(e1.copy(args),e2.copy(args)); }
}
private Expression[] countedLoop(Expression s,Scope sc,scope bool delegate(Id) readLater){ // (for a `while` or `do`-`while` loop with quantum operations, the number of its iterations and a `repeat` loop, e.g., `k:=let { j:=dup(i); k:=0; while j<n { j+=1; k+=1; } } in k; repeat k { y[i]:=H(y[i]); i+=1; }` for `while i<n { y[i]:=H(y[i]); i+=1; }`, or only the statement if there is no such loop; `readLater`: variables that later statements read)
	Expression loop=s;
	while(cast(CompoundExp)loop&&(cast(CompoundExp)loop).loweredFrom) loop=(cast(CompoundExp)loop).loweredFrom;
	auto we=cast(WhileExp)loop;
	auto dw=cast(DoWhileExp)loop;
	if(!we&&!dw||classifyStatement(loop)==ComputationClass.classical||loop.subexpressions.any!(x=>!!cast(ReturnExp)x)) return [s];
	if(dw&&(dw.reset&&!dw.implicitReset||definedNames(dw).any!readLater)) return [s]; // (the variables of the body of a `repeat` loop are not available after it)
	auto loc=loop.loc,part=projection(loop,sc),changed=changedNames(loop);
	if(!part&&!changed.length){ // (e.g., `do { y:=X(y); } while false;`)
		auto none=mk!CompoundExp(loc,(Expression[]).init);
		if(we) part=mk!WhileExp(loc,we.cond.copy(),none);
		else part=mk!DoWhileExp(loc,none,dw.cond.copy(),null);
	}
	if(!part) return [s];
	SetX!Id mentioned;
	walkIdentifiers(part,(Identifier id){ mentioned.insert(id.id); });
	auto own=declaredWithin(loop),within=definedWithin(loop);
	MapSX!(Id,Id) renames; // (the loop runs on copies of the variables that it changes)
	Expression[] stms;
	Identifier at(Id n,Expression type=null){
		auto id=mk!Identifier(loc,n);
		id.type=type;
		return id;
	}
	foreach(x;loop.subexpressions) if(auto id=cast(Identifier)x){
		auto n=nameOf(id);
		if(n in renames||n !in mentioned||!id.type||!id.type.isClassical()||!cast(VarDecl)id.meaning||isVersionOf(id.meaning,own)) continue;
		if(!changed.canFind(n)&&!within.canFind(n)&&!usesUp(n,[loop])) continue;
		renames[n]=freshName();
		stms~=mk!DefineExp(loc,at(renames[n]),mk!CallExp(loc,getDup(loc,sc),at(n),false,false));
	}
	foreach(n;definedWithin(part)) if(n !in renames) renames[n]=freshName();
	walkIdentifiers(part,(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; },true);
	auto natural=ℕt(true),count=freshName(),iterations=freshName(),zero=constantExp(0),one=constantExp(1);
	zero.loc=one.loc=loc;
	stms~=mk!DefineExp(loc,at(count),mk!TypeAnnotationExp(loc,zero,natural,TypeAnnotationType.annotation));
	auto increment=mk!AddAssignExp(loc,at(count),one);
	if(auto pwe=cast(WhileExp)part) pwe.bdy.s~=increment;
	else (cast(DoWhileExp)part).bdy.s~=increment;
	stms~=part;
	auto let=mk!LetExp(loc,mk!CompoundExp(loc,stms),at(count));
	let.type=natural;
	auto def=mk!IterationCount(loc,at(iterations,natural),let);
	auto re=mk!RepeatExp(loc,at(iterations,natural),we?we.bdy:dw.bdy);
	def.type=unit;
	re.type=loop.type;
	return [def,re];
}
}
ComputationClass classifyStatement(Expression e){
	with(ComputationClass){
		static if(language==silq) if(cast(IterationCount)e) return classical;
		static if(language==silq) if(isAbortingCall(e)) return classical; // (recomputed as `assert(false)`, see `recomputation`)
		if(auto ce=cast(CallExp)e) return ComputationClass.quantum; // ok?
		if(auto ce=cast(CompoundExp)e){
			static if(language==silq) if(ce.loweredFrom) return classifyStatement(ce.loweredFrom);
			assert(0);
		}
		if(auto ite=cast(IteExp)e){
			if(!ite.cond.type.isClassical()) return ComputationClass.quantum;
			//return chain(ite.then.s,ite.othw?ite.othw.s:[]).map!classifyStatement.reduce!join(classical); // ???
			auto r=bottom;
			foreach(s;chain(ite.then.s,ite.othw?ite.othw.s:[])){
				static if(language==silq) if(auto fe=cast(ForgetExp)s) if(!fe.val&&fe.var.type&&fe.var.type.isClassical()) continue; // (a forget of classical variables, e.g., of a variable that a branch defines for itself, `v` in `if c { w:=move(v); v:=w+1; } else { w:=move(v); }`: the recomputation renames it, see `recomputation`)
				r=join(r,classifyStatement(s));
			}
			return r==bottom?classical:r; // (e.g., `if t>1 { }`, as for `classicalUpToForgets`)
		}
		if(auto we=cast(WithExp)e){
			//return join(classifyExpression(we.trans,we.bdy));
			static if(language==silq) if(withoutQuantum(we)) return classical; // (e.g., an update or a swap of components of a classical vector, which is recomputed like `t+=c`, see `changedNames` and `recomputation`)
			return ComputationClass.quantum; // ok?
		}
		if(auto ret=cast(ReturnExp)e){
			if(ret.e.type.isClassical()) return classical;
			if(!ret.e.type.hasClassicalComponent()) return quantum;
			return mixed;
		}
		if(auto fd=cast(FunctionDef)e){
			if(fd.ftype.isClassical()) return classical;
			return mixed;
		}
		// TODO: DatDecl?
		if(auto ce=cast(CommaExp)e) assert(0);
		if(auto de=cast(DefineExp)e){
			assert(!!de.e2.type);
			if(auto tpl=cast(TupleExp)unwrap(de.e2))
				if(tpl.length==0) // TODO: this is a hack, support properly
					return ComputationClass.quantum;
			if(auto tpl=cast(TupleExp)unwrap(de.e1))
				if(tpl.length==0) // TODO: this is a hack, support properly
					return ComputationClass.quantum;
			static if(language==silq) if(isClassicalMove(de)) return classical; // (recomputed, see `recomputation`)
			return classifyExpression(de.e2);
		}
		static if(language==silq) if(replacing(e)) return classical;
		if(auto ae=cast(AssignExp)e) return unsupported;
		if(isOpAssignExp(e)){
			auto be=cast(ABinaryExp)e;
			assert(!!be);
			assert(!!be.e2.type);
			static if(language==silq) if(be.e1.type&&be.e1.type.isClassical()) return classical; // (recomputed, see `changedNames`)
			if(be.e2.type.isClassical()) return unsupported;
			if(!be.e2.type.hasClassicalComponent())
				return isInvertibleOpAssignExp(e)?quantum:unsupported;
			return mixed;
		}
		auto classifyBody(CompoundExp e){
			static if(language==silq)
				if(e.blscope_&&e.blscope_.forgottenVars.any!(d=>d.isLinear())) return unsupported;
			bool anyQuantum=false;
			bool anyMixed=false;
			bool anyUnsupported=false;
			foreach(c;e.s.map!classifyStatement){
				final switch(c){
					case bottom: assert(0);
					case classical: break;
					case quantum: anyQuantum=true; break;
					case mixed: anyMixed=true; break;
					case unsupported: anyUnsupported=true; break;
				}
			}
			if(anyUnsupported) return unsupported;
			if(anyMixed) return mixed;
			if(anyQuantum) return quantum;
			return classical;
		}
		if(auto fe=cast(ForExp)e) return classifyBody(fe.bdy);
		if(auto we=cast(WhileExp)e) return unsupported;
		static if(language==silq) if(auto dw=cast(DoWhileExp)e) return unsupported;
		if(auto re=cast(RepeatExp)e) return classifyBody(re.bdy);
		if(auto oe=cast(ObserveExp)e) enforce(0);
		if(auto oe=cast(CObserveExp)e) enforce(0);
		if(auto ae=cast(AssertExp)e){
			assert(!!ae.e.type);
			if(ae.e.type.isClassical()) return classical;
			if(!ae.e.type.hasClassicalComponent) return quantum;
			enforce(0);
		}
		if(auto fe=cast(ForgetExp)e) return quantum;
	}
	enforce(0,text("unsupported: ",e));
	assert(0);
}
Expression[] mergeCompound(Expression[] s){
	Expression[] r;
	foreach(e;s){
		if(auto ce=cast(CompoundExp)e){
			static if(language==silq) if(ce.loweredFrom){ // (a lowered loop is reversed as the loop)
				mergeCompound([ce.loweredFrom]);
				r~=ce;
				continue;
			}
			assert(!ce.blscope_);
			r~=mergeCompound(ce.s);
			continue;
		}
		if(auto ce=cast(CommaExp)e){
			r~=mergeCompound([ce.e1]);
			r~=mergeCompound([ce.e2]);
			continue;
		}
		if(auto ite=cast(IteExp)e){
			assert(!!ite.then);
			ite.then.s=mergeCompound(ite.then.s);
			if(ite.othw) ite.othw.s=mergeCompound(ite.othw.s);
		}
		if(auto fe=cast(ForExp)e) fe.bdy.s=mergeCompound(fe.bdy.s);
		if(auto we=cast(WhileExp)e) we.bdy.s=mergeCompound(we.bdy.s);
		if(auto re=cast(RepeatExp)e) re.bdy.s=mergeCompound(re.bdy.s);
		static if(language==silq) if(auto dw=cast(DoWhileExp)e){
			dw.bdy.s=mergeCompound(dw.bdy.s);
			if(dw.reset) dw.reset.s=mergeCompound(dw.reset.s);
		}
		r~=e;
	}
	return r;
}

static if(language==silq)
bool isClassicalMove(Expression e){ // (a classical definition that moves classical variables, e.g., at their last use, also into a new version of a moved variable, e.g., `v:=v coerce !uint[2]`, whose recomputation keeps the version before it for the reversals of earlier statements, see `oldVersions`)
	auto de=cast(DefineExp)e;
	if(!de||de.isSwap||!de.e2.type) return false;
	return de.e2.subexpressions.all!(x=>!x.type||x.type.isClassical())&&de.e2.isQfree()&&de.e2.consumes;
}

Identifier[] definedIdentifiers(Expression e){ // (the variables that a definition introduces)
	Identifier[] r;
	void rec(Expression e){
		e=unwrap(e);
		if(auto id=cast(Identifier)e){
			if(!id.implicitDup) r~=id;
		}else if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) rec(x);
		else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) rec(x);
		else if(auto ce=cast(CatExp)e){ rec(ce.e1); rec(ce.e2); }
	}
	if(auto de=cast(DefineExp)e) rec(de.e1);
	else if(auto ce=cast(CompoundExp)e) foreach(s;ce.s) r~=definedIdentifiers(s);
	return r;
}
Id nameOf(Identifier id){ return (id.meaning&&id.meaning.name?id.meaning.name:id).id; }
static if(language==silq)
bool consumesBeforeDefining(Expression s,Id name,bool* survives=null){ // (on each path on which a statement defines a variable called `name`, it first forgets or moves the version before it, e.g., for `with { … } do { forget(v); with { … } do { v:=2; } }`; `survives`: whether that version is available after it on some path, e.g., for `if c { forget(v); v:=2; }`)
	bool ok=true;
	bool rec(Expression e,bool alive){ // (`alive`: the version before the statement)
		if(!ok) return alive;
		if(cast(FunctionDef)e||cast(LambdaExp)e) return alive&&!closureConsumes(e,name);
		if(auto fe=cast(ForgetExp)e){
			foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(nameOf(id)==name) alive=false;
			return alive;
		}
		if(auto id=cast(Identifier)e) return alive&&!(nameOf(id)==name&&(id.moved||!id.constLookup&&!id.implicitDup));
		if(auto de=cast(DefineExp)e){
			alive=rec(de.e2,alive);
			if(definedNames(de).canFind(name)){
				if(alive) ok=false;
				return false;
			}
			return alive;
		}
		if(auto ite=cast(IteExp)e){
			alive=rec(ite.cond,alive);
			auto a=rec(ite.then,alive),b=ite.othw?rec(ite.othw,alive):alive;
			return mergedPaths(ite,a,b,a||b);
		}
		if(cast(ForExp)e||cast(RepeatExp)e||cast(WhileExp)e){ // (the body may not run)
			foreach(c;e.components) rec(c,alive);
			return alive;
		}
		if(auto dw=cast(DoWhileExp)e) return rec(dw.cond,rec(dw.bdy,alive));
		if(auto ce=cast(CompoundExp)e) if(ce.blscope_){ // (also the forgets that the analysis adds, e.g., of `v` on entry to the `else` branch of `if c { w:=move(v); }`)
			bool forgets(Declaration[] ds){ return ds.any!(d=>d.name&&d.name.id==name); }
			if(forgets(ce.blscope_.forgottenVarsOnEntry)) alive=false;
			foreach(c;ce.s) alive=rec(c,alive);
			if(forgets(ce.blscope_.forgottenVars)) alive=false;
			return alive;
		}
		foreach(c;e.components) alive=rec(c,alive);
		return alive;
	}
	auto alive=rec(s,true);
	if(survives) *survives=alive;
	return ok;
}
Id[] capturedNames(Expression e,scope bool delegate(Declaration) isOwn=null){ // (the variables from outside that a local function or a lambda reads, other than those that `isOwn` accepts, e.g., `n` for `def g(z:𝔹){ if n==1 { z:=X(z); } return z; }`)
	static if(language==silq){
		auto fd=cast(FunctionDef)e;
		if(auto le=cast(LambdaExp)e) fd=le.fd;
		if(!fd) return null;
		if(fd.fscope_&&fd.isSemCompleted()) return fd.capturedDecls.filter!(d=>d.name&&!(isOwn&&isOwn(d))).map!(d=>d.name.id).array;
		import ast.substitute:functionDefFreeVarsImpl;
		Id[] r;
		functionDefFreeVarsImpl(fd,(Identifier id){ if(!(isOwn&&id.meaning&&isOwn(id.meaning))) r~=nameOf(id); return 0; });
		return r;
	}else return null;
}
bool mentionsVariable(Expression e,Id name,scope bool delegate(Declaration) isOwn=null){ // (whether an expression or a statement mentions a variable called `name`, also as a capture of a closure, other than one that `isOwn` accepts)
	foreach(x;e.subexpressions){
		if(auto id=cast(Identifier)x){
			if(nameOf(id)==name&&!(isOwn&&id.meaning&&isOwn(id.meaning))) return true;
		}else if(capturedNames(x,isOwn).canFind(name)) return true;
	}
	return false;
}
static if(language==silq)
bool definesForItself(Expression s,Id name){ // (whether no version of a variable called `name` that a statement defines is available after it, e.g., for `w:=move(v); if c { v:=w+1; … }`, but not for `if c { forget(v); v:=1; }`, after which the new version is available if `c` holds)
	auto own=declaredWithin(s);
	bool isOwn(Identifier id){ return id.meaning&&isVersionOf(id.meaning,own); }
	static struct State{ bool available,own; } // (the variable is available, and it may be a version that the statement defines)
	State merge(State a,State b){ auto available=a.available&&b.available; return State(available,available&&(a.own||b.own)); }
	State rec(Expression e,State st){ // (also for lowered statements, whose copies it renames, e.g., not `t` for the lowering of `for i in 0..2 { t+=c; }` with `--remove-loops`, which defines `t` again)
		if(cast(FunctionDef)e||cast(LambdaExp)e) return closureConsumes(e,name)?State(false,false):st;
		if(auto fe=cast(ForgetExp)e){
			if(fe.val) st=rec(fe.val,st);
			if(forgottenVariables(fe).any!(v=>cast(Identifier)unwrap(v)&&nameOf(cast(Identifier)unwrap(v))==name)) return State(false,false);
			return st;
		}
		if(auto id=cast(Identifier)e) return id.moved&&nameOf(id)==name?State(false,false):st;
		if(auto de=cast(DefineExp)e){
			st=rec(de.e2,st);
			return definedNames(de).canFind(name)?State(true,true):st;
		}
		if(auto ite=cast(IteExp)e){
			st=rec(ite.cond,st);
			auto then=rec(ite.then,st),othw=ite.othw?rec(ite.othw,st):st;
			return mergedPaths(ite,then,othw,merge(then,othw));
		}
		if(cast(ForExp)e||cast(RepeatExp)e||cast(WhileExp)e){ // (the body may not run)
			auto r=st;
			foreach(c;e.components) r=rec(c,r);
			return merge(st,r);
		}
		if(auto dw=cast(DoWhileExp)e) return rec(dw.cond,rec(dw.bdy,st));
		foreach(c;e.components) st=rec(c,st);
		return st;
	}
	auto before=mentionsVariable(s,name,(Declaration d)=>isVersionOf(d,own)); // (it mentions the version before it, which is then available before it)
	return !rec(s,State(before,false)).own;
}
static if(language==silq)
bool readsBeforeDefining(Expression s,Id name,bool forgets=false){ // (whether a statement reads the version before it of a variable called `name` before it defines the variable, other than to forget it unless `forgets`, e.g., `j` for `(xs,j):=let{ j-=1; … } in (xs,j);`, but not `w` for `w:=dup(u); if c { w+=u; forget(w); }`)
	bool reads=false;
	bool rec(Expression e,bool defined){ // (returns whether the statement has defined the variable after `e`)
		if(cast(FunctionDef)e||cast(LambdaExp)e) if(!defined&&capturedNames(e).canFind(name)) reads=true;
		if(reads||cast(FunctionDef)e||cast(LambdaExp)e) return defined;
		if(auto fe=cast(ForgetExp)e) if(!forgets) return fe.val?rec(fe.val,defined):defined;
		if(auto id=cast(Identifier)e){
			if(!defined&&nameOf(id)==name) reads=true;
			return defined;
		}
		if(auto de=cast(DefineExp)e){
			defined=rec(de.e2,defined);
			auto targets=definedIdentifiers(de);
			foreach(x;de.e1.subexpressions) if(auto id=cast(Identifier)x) if(!targets.canFind!(t=>t is id)&&!defined&&nameOf(id)==name) reads=true;
			return defined||targets.any!(id=>nameOf(id)==name);
		}
		if(auto ite=cast(IteExp)e){
			defined=rec(ite.cond,defined);
			auto then=rec(ite.then,defined),othw=ite.othw?rec(ite.othw,defined):defined;
			return mergedPaths(ite,then,othw,then&&othw);
		}
		if(cast(ForExp)e||cast(RepeatExp)e||cast(WhileExp)e){ // (the body may not run)
			foreach(c;e.components) rec(c,defined);
			return defined;
		}
		if(auto dw=cast(DoWhileExp)e) return rec(dw.cond,rec(dw.bdy,defined));
		foreach(c;e.components) defined=rec(c,defined);
		return defined;
	}
	rec(s,false);
	return reads;
}
static if(language==silq)
bool definedInBlocks(CompoundExp b,Id name){ // (whether a block defines a variable called `name` only in nested blocks whose reversals receive the versions that it defines, e.g., not in a loop, in a `let` expression or in a transformation, see `reverseStatement`)
	bool rec(Expression e){
		if(auto ce=cast(CompoundExp)e) return ce.loweredFrom?rec(ce.loweredFrom):ce.s.all!rec;
		if(auto ite=cast(IteExp)e) return !definedWithin(ite.cond).canFind(name)&&rec(ite.then)&&(!ite.othw||rec(ite.othw));
		if(auto we=cast(WithExp)e) return !definedWithin(we.trans).canFind(name)&&rec(we.bdy);
		if(auto de=cast(DefineExp)e) return !definedWithin(de.e2).canFind(name);
		return !definedWithin(e).canFind(name);
	}
	return rec(b);
}
static if(language==silq)
bool closureConsumes(Expression e,Id name){ // (whether a closure consumes a variable called `name` from outside by capturing it, e.g., `t` for `λ(){ return move(t); }`, see `Scope.addCapture`; also a copy that is not analyzed, e.g., in the classical part of a statement, see `projection`, as its code shows)
	auto fd=cast(FunctionDef)e;
	if(auto le=cast(LambdaExp)e) fd=le.fd;
	if(!fd) return false;
	if(fd.fscope_&&fd.isSemCompleted()) return fd.movedCaptures.any!(d=>d.name&&d.name.id==name)||fd.capturedDecls.any!(d=>d.name&&d.name.id==name&&fd.isConsumedCapture(d)); // (also a classical capture, which `movedCaptures` does not list, e.g., `t` for `λ(){ return move(t); }`)
	if(closureUpdates(e).any!(id=>id.id==name)) return true;
	import ast.substitute:functionDefFreeVarsImpl;
	bool moved=false; // (a copy of an analyzed definition, whose code moves the capture as an identifier, e.g., `move(t)` in `def g()⇒move(t)`, see `moveSemantic`)
	functionDefFreeVarsImpl(fd,(Identifier id){ if(id.moved&&id.id==name) moved=true; return 0; });
	return moved;
}
static if(language==silq)
private bool consumesVariable(Expression e,Id name){ // (whether an expression forgets or moves a variable called `name`, e.g., `w:=move(v)` in the classical part of `if c { w:=move(v); v:=w+1; xs[v]:=X(xs[v]); } else { w:=move(v); }`)
	if(auto ite=cast(IteExp)e) if(auto reaching=branchReachingEnd(ite)) return consumesVariable(ite.cond,name)||consumesVariable(reaching,name); // (not in a branch that aborts)
	if(auto fe=cast(ForgetExp)e) if(forgottenVariables(fe).any!(v=>cast(Identifier)unwrap(v)&&nameOf(cast(Identifier)unwrap(v))==name)) return true;
	if(auto id=cast(Identifier)e) if(id.moved&&nameOf(id)==name) return true;
	return closureConsumes(e,name)||e.components.any!(x=>consumesVariable(x,name));
}
private bool consumesOuterVersion(Expression e,Id name){ // (as `consumesVariable`, but not where it only forgets or moves a version of its own, e.g., not `v` for `with { … } do { v:=u*2; w:=move(v); }`)
	bool rec(Expression e,ref bool own){
		if(cast(FunctionDef)e||cast(LambdaExp)e){
			static if(language==silq) return !own&&closureConsumes(e,name);
			else return false;
		}
		if(auto fe=cast(ForgetExp)e) if(!own&&forgottenVariables(fe).any!(v=>cast(Identifier)unwrap(v)&&nameOf(cast(Identifier)unwrap(v))==name)) return true;
		if(auto id=cast(Identifier)e) return !own&&id.moved&&nameOf(id)==name;
		if(auto de=cast(DefineExp)e){
			if(rec(de.e2,own)) return true;
			if(definedNames(de).canFind(name)) own=true;
			return false;
		}
		if(auto ite=cast(IteExp)e){
			if(rec(ite.cond,own)) return true;
			bool inThen=own,inOthw=own;
			if(rec(ite.then,inThen)||ite.othw&&rec(ite.othw,inOthw)) return true;
			static if(language==silq) own=mergedPaths(ite,inThen,inOthw,inThen&&inOthw);
			else own=inThen&&inOthw;
			return false;
		}
		foreach(x;e.components) if(rec(x,own)) return true;
		return false;
	}
	bool own=false;
	return rec(e,own);
}
static if(language==silq)
bool readsBefore(Expression s,Id name){ // (whether a statement reads the version before it of a variable called `name` other than to forget it, e.g., not for `v` in `with { … } do { with { … } do { forget(v); } v:=2; }`)
	auto own=declaredWithin(s);
	bool rec(Expression e){
		if(auto fe=cast(ForgetExp)e) return fe.val&&rec(fe.val);
		if(auto id=cast(Identifier)e) return nameOf(id)==name&&!(id.meaning&&isVersionOf(id.meaning,own));
		if(capturedNames(e,(Declaration d)=>isVersionOf(d,own)).canFind(name)) return true;
		return e.components.any!rec;
	}
	return rec(s);
}
bool readsOther(Expression s,Id name){ // (whether a statement mentions a variable called `name` other than one of its own, e.g., not for `v` in `with { … } do { v:=j+3; w:=move(v); }`, also after an update, e.g., `with { … } do { v:=3; v+=u; w:=move(v); }`)
	auto own=declaredWithin(s);
	return mentionsVariable(s,name,(Declaration d)=>isVersionOf(d,own));
}
bool readsBesidesMove(Expression s,Id name){ // (as `readsOther`, but not where the statement moves the variable into its own new version, e.g., not for `v` in `(w,v):=(2,v)`, but for `(w,v):=(v*2,v)`, see `movedIntoItself`)
	SetX!Declaration own;
	Identifier[] moved;
	void pairs(Expression l,Expression r){
		l=unwrap(l);
		r=unwrap(r);
		if(auto lid=cast(Identifier)l){
			auto rid=cast(Identifier)r;
			if(rid&&nameOf(lid)==name&&nameOf(rid)==name&&(rid.moved||!rid.constLookup&&!rid.implicitDup)) moved~=rid;
			return;
		}
		auto lt=cast(TupleExp)l,rt=cast(TupleExp)r;
		if(lt&&rt&&lt.length==rt.length) foreach(i;0..lt.length) pairs(lt.e[i],rt.e[i]);
	}
	foreach(x;s.subexpressions) if(auto de=cast(DefineExp)x){
		foreach(id;definedIdentifiers(de)) if(id.meaning) own.insert(id.meaning);
		if(!de.isSwap) pairs(de.e1,de.e2);
	}
	foreach(x;s.subexpressions){
		if(auto id=cast(Identifier)x){
			if(nameOf(id)==name&&!(id.meaning&&id.meaning in own)&&!moved.any!(m=>m is id)) return true;
		}else if(capturedNames(x,(Declaration d)=>!!(d in own)).canFind(name)) return true;
	}
	return false;
}
Id[] forgottenNames(CompoundExp ce){ // (the variables that a block forgets at its end)
	Id[] r;
	static if(language==silq) if(ce.blscope_) foreach(d;ce.blscope_.forgottenVars) if(d.name) r~=d.name.id;
	return r;
}
Id[] definedNames(Expression e){
	bool available(CompoundExp b,Id n){ // (e.g., not `v` for `v:=u+1; w:=dup(v); forget(v);`)
		static if(language==silq) return availableAfter(b,n);
		else return true;
	}
	if(auto we=cast(WithExp)e){ // (the variables that the body defines, other than those of the transformation, which the inverse restores)
		auto trans=definedNames(we.trans);
		static if(language==silq) if(we.isIndices) return definedNames(we.bdy).filter!(n=>!trans.canFind(n)&&available(we.bdy,n)&&!writtenBack(we,n)).array; // (not the temporaries of the replacement of a component)
		return definedNames(we.bdy).filter!(n=>!trans.canFind(n)&&available(we.bdy,n)).array;
	}
	if(auto ite=cast(IteExp)e){ // (the variables that both branches define)
		static if(language==silq) if(auto reaching=branchReachingEnd(ite)) return definedNames(reaching).filter!(n=>available(reaching,n)).array; // (those of the other branch if one aborts, as no run reaches the code after the conditional from it)
		auto othw=ite.othw?definedNames(ite.othw):[];
		return definedNames(ite.then).filter!(n=>othw.canFind(n)&&available(ite.then,n)&&available(ite.othw,n)).array;
	}
	static if(language==silq) if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return definedNames(ce.loweredFrom);
	if(auto ce=cast(CompoundExp)e){ // (not lazily: `joiner` evaluates the elements of `map` more than once, which is exponential for nested blocks, e.g., chains of `else if`)
		Id[] r;
		foreach(s;ce.s) r~=definedNames(s);
		static if(language==silq) if(!ce.blscope_) r=r.filter!(n=>available(ce,n)).array; // (not those that it forgets at its end, e.g., `i` for the recomputation `{ if n<9 { i:=0; while i<n { …; i+=1; } } else { assert(false); } forget(i); }`, see `reverseStatements`)
		return r;
	}
	static if(language==silq) if(auto dw=cast(DoWhileExp)e) return definedNames(dw.bdy).filter!(n=>available(dw.bdy,n)&&!readsBeforeDefining(dw.bdy,n,true)).array; // (new variables, which are available after the loop; otherwise, it changes them, as other loops, see `changedNames`)
	return definedIdentifiers(e).map!nameOf.array;
}
static if(language==silq)
Id[] declaredWitnesses(Expression e){ // (the witnesses of unions that the definitions of a statement declare for the statements after it, which the analysis uses for lengths, e.g., `n₍₀₎` for `b:=[0,1]:!ℕ[];`, as `b.length` is `n₍₀₎`)
	if(auto de=cast(DefineExp)e) return de.witnesses.map!(w=>w.getId).array;
	if(auto ae=cast(AssignExp)e) return ae.witnesses.map!(w=>w.getId).array;
	if(auto we=cast(WithExp)e) return declaredWitnesses(we.bdy);
	if(auto ite=cast(IteExp)e) if(auto reaching=branchReachingEnd(ite)) return declaredWitnesses(reaching);
	Id[] r;
	if(auto ce=cast(CompoundExp)e) if(!ce.loweredFrom) foreach(s;ce.s) r~=declaredWitnesses(s);
	return r;
}
static if(language==silq)
Id[] definedFunctions(Expression e){ // (the local functions that a statement defines for the statements after it, e.g., `g` for `with { … } do { def g(k:!ℕ)⇒k+n; … }`, but not those of a transformation, which its inverse forgets)
	if(auto fd=cast(FunctionDef)e) return fd.name?[fd.name.id]:null;
	if(auto we=cast(WithExp)e) return definedFunctions(we.bdy);
	if(auto ite=cast(IteExp)e) if(auto reaching=branchReachingEnd(ite)) return definedFunctions(reaching); // (see `definedNames`)
	Id[] r;
	if(auto ce=cast(CompoundExp)e) if(!ce.loweredFrom) foreach(s;ce.s) r~=definedFunctions(s);
	return r;
}
static if(language==silq){
Identifier[] escapingIdentifiers(Expression e){ // (as for `definedNames`, also the variables that the body of a `with` statement defines)
	if(auto we=cast(WithExp)e) return we.isIndices?escapingIdentifiers(we.bdy).filter!(id=>!writtenBack(we,nameOf(id))).array:escapingIdentifiers(we.bdy);
	if(auto ite=cast(IteExp)e){
		if(auto reaching=branchReachingEnd(ite)) return escapingIdentifiers(reaching);
		auto othw=ite.othw?escapingIdentifiers(ite.othw):[];
		return escapingIdentifiers(ite.then).filter!(id=>othw.any!(jd=>nameOf(jd)==nameOf(id))).array;
	}
	if(auto ce=cast(CompoundExp)e){
		if(ce.loweredFrom) return escapingIdentifiers(ce.loweredFrom);
		Identifier[] r;
		foreach(s;ce.s) r~=escapingIdentifiers(s);
		return r;
	}
	if(auto dw=cast(DoWhileExp)e) return escapingIdentifiers(dw.bdy).filter!(id=>!readsBeforeDefining(dw.bdy,nameOf(id),true)).array;
	return definedIdentifiers(e);
}
}
static if(language==silq)
private bool writtenBack(Expression e,Id n){ // (whether the variable is a temporary of the replacement of a component, which the write-back consumes, e.g., `__tmp` for `x[1]:=X(x[1])`, also in nested blocks; `availableAfter` does not see it)
	foreach(x;e.subexpressions) if(auto we=cast(WithExp)x) if(we.isIndices&&we.itrans)
		foreach(s;we.itrans.s) if(auto de=cast(DefineExp)s) if(auto id=cast(Identifier)unwrap(de.e2)) if(nameOf(id)==n) return true;
	return false;
}
bool availableAfter(Expression e,Id n,bool avail=true){ // (whether a classical variable is available after a statement, e.g., not after `with { … } do { forget(v); if c { v:=1; } }`)
	if(cast(FunctionDef)e||cast(LambdaExp)e){
		static if(language==silq) return avail&&!closureConsumes(e,n);
		else return avail;
	}
	if(auto ce=cast(CompoundExp)e){
		static if(language==silq) if(ce.loweredFrom){
			bool forgotten; // (after the loop, e.g., at the last use of the variable)
			foreach(s;flatten(ce.s)){
				if(auto fe=cast(ForgetExp)s) forgotten|=!availableAfter(fe,n);
				else if(cast(DefineExp)s&&definedNames(s).canFind(n)) forgotten=false;
			}
			return !forgotten&&availableAfter(ce.loweredFrom,n,avail);
		}
		foreach(s;ce.s) avail=availableAfter(s,n,avail);
		return avail;
	}
	if(auto ite=cast(IteExp)e){
		avail=availableAfter(ite.cond,n,avail);
		static if(language==silq) if(auto reaching=branchReachingEnd(ite)) return availableAfter(reaching,n,avail);
		auto then=availableAfter(ite.then,n,avail);
		return then&&(ite.othw?availableAfter(ite.othw,n,avail):avail);
	}
	if(auto we=cast(WithExp)e) return availableAfter(we.bdy,n,availableAfter(we.trans,n,avail));
	if(auto fe=cast(ForExp)e) return avail&&availableAfter(fe.bdy,n,avail); // (an iteration starts with the versions after the previous one; the variables of the body of its own are not available after the loop)
	if(auto re=cast(RepeatExp)e) return avail&&availableAfter(re.bdy,n,avail);
	static if(language==silq){
		if(auto we=cast(WhileExp)e) return avail&&availableAfter(we.bdy,n,availableAfter(we.cond,n,avail));
		if(auto dw=cast(DoWhileExp)e) return availableAfter(dw.cond,n,availableAfter(dw.bdy,n,avail));
	}
	if(auto fe=cast(ForgetExp)e){
		if(fe.val) avail=availableAfter(fe.val,n,avail);
		return avail&&!forgottenVariables(fe).any!(v=>cast(Identifier)unwrap(v)&&nameOf(cast(Identifier)unwrap(v))==n);
	}
	if(auto de=cast(DefineExp)e) return availableAfter(de.e2,n,avail)||definedNames(de).canFind(n);
	foreach(x;e.subexpressions){
		if(auto id=cast(Identifier)x) if(id.moved&&nameOf(id)==n) return false;
		static if(language==silq) if(closureConsumes(x,n)) return false;
	}
	return avail;
}
static if(language==silq){
Id[] classicalEscapingNames(Expression e){ return escapingIdentifiers(e).filter!(id=>id.type&&id.type.isClassical()).map!nameOf.array; }
static if(language==silq) bool singleValued(Expression t){ // (a type with a single value, e.g., `𝔹^0`, the type of an empty slice of a quantum aggregate, or `𝟙`: a variable of such a type carries no information)
	while(auto ct=cast(ClassicalTy)t) t=ct.inner;
	if(!t) return false;
	if(auto vt=cast(VectorTy)t) if(auto n=vt.num.asIntegerConstant(true)) return n.get()==0;
	if(auto tt=t.isTupleTy()) return tt.runs.all!(run=>singleValued(run.type));
	return false;
}
}

Expression[] transStatements(WithExp we){ // (also those of nested blocks, e.g., `a:=t` for the component `t` that an enclosing `with` statement borrows in `with { a:=v[0]; } do { … }`)
	Expression[] r;
	void rec(Expression[] ss){
		foreach(s;ss){
			auto ce=cast(CompoundExp)s;
			static if(language==silq) if(ce&&ce.loweredFrom) ce=null;
			if(ce) rec(ce.s);
			else r~=s;
		}
	}
	rec(we.trans.s);
	return r;
}

Id classicalBase(Expression e){ // (the classical variable of a component, e.g., `a` for `a[i][j]`, or of a slice, e.g., `a` for `a[l..r]`)
	e=unwrap(e);
	if(auto sl=cast(SliceExp)e) e=unwrap(sl.e);
	while(auto idx=cast(IndexExp)e) e=unwrap(idx.e);
	auto id=cast(Identifier)e;
	return id&&id.type&&id.type.isClassical()?nameOf(id):Id();
}

Id[] changedNames(Expression e){ // (the classical variables that a statement changes, e.g., `t+=c` or `(y,t):=let { t+=c; … } in (z,t)`, other than the ones that it defines)
	auto c=changes(e);
	static if(language==silq) return c[0].filter!(n=>!c[1].canFind(n)||availableAfter(e,n)||c[2].canFind(n)).array;
	else return c[0];
}
Id[] lossyChanges(Expression e){ // (the classical variables that a statement consumes and defines again, e.g., `v` in `with { w:=1; } do { forget(v); v:=w+1; }`: the recomputation keeps their forgets and moves, see `recomputation`, so the reversal cannot recompute their versions before it from the versions after it; not if they are not available after it, e.g., for `if c { forget(v); v:=2; } else { forget(v); }`, where the reversals of its branches recompute the definitions, see `redefined` in `reverseStatements`, unless it also changes the versions before it in place, e.g., for `if c { forget(v); v:=2; } else { v+=1; xs[v%4]:=X(xs[v%4]); }`, whose reversal would revert the update from the version before it)
	auto c=changes(e);
	static if(language==silq) return c[1].filter!(n=>availableAfter(e,n)||c[2].canFind(n)).array;
	else return c[1];
}
private bool movedIntoItself(Expression s,Id n){ // (whether a statement defines `n` only by moving the version before it into the new version, e.g., `k:=k` or `(k,w):=(k,1)`, also in the body of a `with` statement: the new version is the one before it, which the reversal moves back)
	bool identity(Expression l,Expression r){
		l=unwrap(l);
		for(;;){ // (as `unwrap`, but not through a conversion or a coercion that changes the value or the type, e.g., `v:=v coerce !uint[2]` or `v:=v as !ℤ` for `v:!ℕ`, whose new version is not the one before it)
			if(auto tae=cast(TypeAnnotationExp)r){
				if(!tae.e.type||!tae.type||tae.e.type!=tae.type) return false;
				r=tae.e;
			}else if(auto let=cast(LetExp)r){
				auto fwd=let.isForward(false);
				if(!fwd) break;
				r=fwd;
			}else break;
		}
		if(auto lid=cast(Identifier)l){
			auto rid=cast(Identifier)r;
			return nameOf(lid)==n&&rid&&(rid.moved||!rid.constLookup&&!rid.implicitDup)&&nameOf(rid)==n;
		}
		auto lt=cast(TupleExp)l,rt=cast(TupleExp)r;
		return lt&&rt&&lt.length==rt.length&&iota(lt.length).any!(i=>identity(lt.e[i],rt.e[i]));
	}
	bool any=false;
	foreach(x;s.subexpressions) if(auto de=cast(DefineExp)x) if(definedNames(de).canFind(n)){
		if(de.isSwap||!identity(de.e1,de.e2)) return false;
		any=true;
	}
	return any;
}
static if(language==silq)
private bool restoresInPlace(Expression s,Id n){ // (whether the reversal of a statement without copies, see `enclosingInPlace`, gives back the version of a classical variable from outside before it: the statement only updates it with exact inverses and moves its versions by definitions, whose reversals move them back, e.g., `m` for `(n,m):=(m,n)`, `if c { m:=X(m); }` or `for i in 0..k { a:=m; m:=n; n:=a; }`)
	static bool moves(Expression e,Id n){ return e.subexpressions.any!((x){ auto id=cast(Identifier)x; return id&&nameOf(id)==n&&(id.moved||!id.constLookup&&!id.implicitDup); }); }
	static bool unchanged(Expression e,Id n){ return !moves(e,n)&&!consumesVariable(e,n)&&!definedNames(e).canFind(n)&&!changes(e)[0].canFind(n); }
	static bool rec(Expression e,Id n,ref bool avail){ // (`avail`: whether the variable is available, or its value was moved into other variables)
		bool nested(CompoundExp b){ // (a block that leaves it as it was)
			auto r=avail;
			return !b||rec(b,n,r)&&r==avail;
		}
		if(auto ce=cast(CompoundExp)e){
			if(ce.loweredFrom) return rec(ce.loweredFrom,n,avail);
			foreach(x;ce.s) if(!rec(x,n,avail)) return false;
			return !forgottenNames(ce).canFind(n);
		}
		if(auto ite=cast(IteExp)e) return unchanged(ite.cond,n)&&nested(ite.then)&&nested(ite.othw);
		if(auto fe=cast(ForExp)e) return headers(fe).all!(h=>unchanged(h,n))&&nested(fe.bdy);
		if(auto re=cast(RepeatExp)e) return unchanged(re.num,n)&&nested(re.bdy);
		if(auto be=cast(ABinaryExp)e) if(isOpAssignExp(be)&&cast(Identifier)unwrap(be.e1)&&nameOf(cast(Identifier)unwrap(be.e1))==n) return avail&&hasExactInverse(be);
		if(auto de=cast(DefineExp)e){
			auto moved=moves(de.e2,n),defined=definedNames(de).canFind(n);
			if(!moved&&!defined) return unchanged(de,n);
			if(moved?!avail:avail) return false;
			if(de.e2.subexpressions.any!(x=>cast(LetExp)x||cast(LambdaExp)x)) return false; // (whose reversal recomputes values from copies)
			avail=defined;
			return true;
		}
		return unchanged(e,n);
	}
	auto avail=true;
	return rec(s,n,avail)&&avail;
}
static if(language==silq)
private bool assigns(Expression s,Id n){ // (whether an assignment or a loop whose changes cannot be reversed in place changes a classical variable, or a component of it)
	return s.subexpressions.any!((x){
		if(replacing(x)&&changedNames(x).canFind(n)) return true;
		auto we=cast(WithExp)x;
		return we&&we.isIndices&&we !is s&&lossyChanges(we).canFind(n);
	});
}
private Id[][3] changes(Expression e,Id[]* consumedOut=null,Id[] consumedBefore=null){ // (`consumedOut`: the variables of enclosing blocks that it forgets or moves; `consumedBefore`: those that earlier statements of enclosing blocks consume, e.g., for the body of a `with` statement; the third list: the variables whose versions before it it changes in place, see `lossyChanges`)
	Id[] r,local,consumed=consumedBefore.dup,lossy,inPlace,redefs; // (`redefs`: the variables that definitions define again after their consumption, see `again`)
	void change(Id n){
		r~=n;
		if(!consumed.canFind(n)) inPlace~=n;
	}
	void dropLocal(Expression s,Id[] before,size_t mark,size_t rmark,size_t lmark){ // (definitions again in a nested statement with quantum operations of variables that an earlier statement consumes, which do not survive the nested statement, e.g., `v` for `if c { v:=1; xs[v]:=X(xs[v]); }` after `forget(v)`, or in the body of such a loop: the enclosing statement only consumes the version before them, as for `redefined` in `reverseStatements`)
		if(!s.subexpressions.any!(x=>x.type&&!x.type.isClassical())) return;
		foreach(n;redefs[mark..$].dup) if(before.canFind(n)&&!availableAfter(s,n,false)){
			auto i=r[rmark..$].countUntil(n),k=lossy[lmark..$].countUntil(n);
			if(i>=0) r=r[0..rmark+i]~r[rmark+i+1..$];
			if(k>=0) lossy=lossy[0..lmark+k]~lossy[lmark+k+1..$];
		}
	}
	void rec(Expression e){
		if(cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(cast(LetExp)e) return; // (it consumes the variables that it changes, and its reversal recomputes them from copies, see `lowerLetDefine`)
		static if(language==silq) if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return rec(ce.loweredFrom);
		if(auto we=cast(WithExp)e){ // (the inverse restores what the transformation changes)
			Id[] consumedInBody;
			auto defined=definedNames(we.bdy).filter!(n=>!movedIntoItself(we.bdy,n)&&availableAfter(we.bdy,n)).array,inBody=changes(we.bdy,&consumedInBody,consumed); // (not a variable that the body only moves into its own new version, whose changes in the body count, e.g., `v` for `v+=1; (w,v):=(2,v);`, nor one that it forgets, which it changes, e.g., `k` for `(xs,k):=let{ k-=1; … } in (xs,k); k+=2;` at the last use of `k`)
			auto own=definedNames(we).filter!(n=>!movedIntoItself(we.bdy,n)&&!inBody[0].canFind(n)&&!inBody[1].canFind(n)&&!consumed.canFind(n)).array; // (new variables, as for a definition, e.g., `v` for `with { … } do { v:=u+1; }` before `w:=move(v); v:=2;`, whose move does not consume a variable of an enclosing block)
			static if(language==silq) if(classifyStatement(we)!=ComputationClass.classical){ // (the reversal of the body recomputes the definitions, see `projection`)
				inBody[0]=inBody[0].filter!(n=>!inBody[1].canFind(n)).array;
				inBody[1]=[];
			}
			foreach(n;chain(inBody[0],defined)){
				auto des=transStatements(we).map!(x=>cast(DefineExp)x).filter!(de=>de&&definedNames(de).canFind(n));
				if(!des.empty){ foreach(de;des) if(auto b=classicalBase(de.e2)) change(b); } // (the inverse writes back the component that the body changes or defines again, e.g., for `a[i]+=c` or a swap)
				else if(!defined.canFind(n)||inBody[1].canFind(n)){
					r~=n;
					if(inBody[2].canFind(n)&&!consumed.canFind(n)) inPlace~=n;
				}
			}
			foreach(n;inBody[1]){
				auto des=transStatements(we).map!(x=>cast(DefineExp)x).filter!(de=>de&&definedNames(de).canFind(n));
				static if(language==silq) auto assigned=!des.empty&&assigns(we.bdy,n);
				else enum assigned=false;
				if(!assigned) lossy~=n;
				else foreach(de;des) if(auto b=classicalBase(de.e2)) lossy~=b; // (the inverse writes back the component, e.g., `a` for `a[2]=a[1]`)
			}
			foreach(n;consumedInBody) if(!local.canFind(n)&&!consumed.canFind(n)) consumed~=n; // (e.g., `v` for `with { … } do { w:=move(v); }` before `v:=w+1;`, which defines it again)
			local~=own;
			return;
		}
		static if(language==silq){
			bool outer(Identifier id){ return id.type&&id.type.isClassical()&&!local.canFind(nameOf(id)); }
			if(auto fe=cast(ForgetExp)e) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(outer(id)) consumed~=nameOf(id);
			if(auto id=cast(Identifier)e) if(id.moved&&outer(id)) consumed~=nameOf(id);
		}
		if(auto ae=isOpAssignExp(e)) if(auto b=classicalBase(ae.e1)) change(b);
		void assigned(Expression x){ // (also, e.g., both variables of `(a,b)=(b,a)`)
			x=unwrap(x);
			if(auto tpl=cast(TupleExp)x) foreach(y;tpl.e) assigned(y);
			else if(auto vec=cast(VectorExp)x) foreach(y;vec.e) assigned(y);
			else if(auto b=classicalBase(x)) change(b);
		}
		static if(language==silq) auto amark=r.length;
		if(auto ae=cast(AssignExp)e) assigned(ae.e1); // (as an update: a recomputation repeats it, e.g., of a local of a branch, and the reversal of one of a variable of an enclosing block is not supported, see `reverseStatement`, not dropped as a statement without effect, see `dead` in `reverseStatements`)
		static if(language==silq) if(cast(AssignExp)e&&replacing(e)) lossy~=r[amark..$].dup; // (the reversal cannot recompute the versions before it from the ones after it)
		if(auto de=cast(DefineExp)e){
			rec(de.e2); // (first, for the variables that it consumes, e.g., `v:=f(move(v))`)
			Id[] redefined; // (a new version of a variable that a `let` expression on the right-hand side consumes, e.g., `(y,k):=let { k+=1; … } in (z,k)`, which the reversals of later statements would not see if it is not recomputed; the reversal of a call checks the version that it receives)
			if(cast(LetExp)unwrap(de.e2)&&classifyStatement(de)!=ComputationClass.classical) foreach(id;definedIdentifiers(de)) if(id.type&&id.type.isClassical()){
				auto n=nameOf(id);
				foreach(x;de.e2.subexpressions) if(auto y=cast(Identifier)x) if(nameOf(y)==n){ redefined~=n; break; }
			}
			Id[] again; // (variables that it consumes before, see `lossyChanges`)
			static if(language==silq) foreach(id;definedIdentifiers(de)) if(id.type&&id.type.isClassical()){
				auto n=nameOf(id);
				if(consumed.canFind(n)&&!redefined.canFind(n)&&!movedIntoItself(de,n)) again~=n;
			}
			foreach(n;redefined) change(n);
			r~=again;
			lossy~=again;
			redefs~=again;
			local~=definedNames(de).filter!(n=>!redefined.canFind(n)&&!again.canFind(n)&&!movedIntoItself(de,n)).array; // (not a variable that it moves into its own new version, whose earlier changes count, e.g., `v` for `v+=1; (w,v):=(2,v);`)
			void lhs(Expression x){ // (components of the left-hand side, e.g., of a swap `(a[0],a[1]):=(a[1],a[0])`)
				x=unwrap(x);
				if(auto tpl=cast(TupleExp)x) foreach(y;tpl.e) lhs(y);
				else if(cast(IndexExp)x||cast(SliceExp)x) if(auto b=classicalBase(x)) change(b);
			}
			lhs(de.e1);
			rec(de.e1);
			return;
		}
		if(auto ite=cast(IteExp)e){ // (a branch changes the versions before it in place also where the other branch consumes them, e.g., `v` for `if c { forget(v); v:=2; } else { v+=1; }`)
			rec(ite.cond);
			static if(language==silq) if(auto reaching=branchReachingEnd(ite)) return rec(reaching); // (the changes of a branch that aborts do not reach the code after the conditional)
			auto before=consumed.dup;
			auto mark=redefs.length,rmark=r.length,lmark=lossy.length;
			static if(language==silq) auto imark=inPlace.length;
			rec(ite.then);
			if(ite.othw){
				auto inThen=consumed;
				consumed=before;
				rec(ite.othw);
				foreach(n;inThen) if(!consumed.canFind(n)) consumed~=n;
			}
			static if(language==silq) dropLocal(ite,before,mark,rmark,lmark);
			static if(language==silq) if(ite.cond.type&&!ite.cond.type.isClassical()) foreach(n;r[min(rmark,$)..$].dup) if(!availableAfter(ite,n)){ // (as if the branches moved the version before it, see `branchVersions`)
				Id[] without(Id[] names,size_t start){ return names[0..min(start,$)]~names[min(start,$)..$].filter!(m=>m!=n).array; }
				r=without(r,rmark);
				lossy=without(lossy,lmark);
				inPlace=without(inPlace,imark);
				if(!consumed.canFind(n)) consumed~=n;
			}
			return;
		}
		static if(language==silq) if(cast(ForExp)e||cast(RepeatExp)e||cast(WhileExp)e||cast(DoWhileExp)e){
			auto before=consumed.dup;
			auto mark=redefs.length,rmark=r.length,lmark=lossy.length;
			if(auto dw=cast(DoWhileExp)e){ rec(dw.bdy); rec(dw.cond); }
			else foreach(x;e.components) rec(x);
			dropLocal(e,before,mark,rmark,lmark);
			if(replacing(e)) lossy~=r[min(rmark,$)..$].dup; // (as for an assignment)
			return;
		}
		foreach(x;e.components) rec(x);
	}
	rec(e);
	if(consumedOut) *consumedOut=consumed;
	Id[] result(Id[] names){
		Id[] res;
		foreach(n;names) if(!local.canFind(n)&&!res.canFind(n)) res~=n;
		return res;
	}
	return [result(r),result(lossy),result(inPlace)];
}

static if(language==silq)
private Id[] branchVersions(IteExp ite,CompoundExp branch=null){ // (the classical variables that a branch of a conditional with a quantum condition changes and that are not available after it, e.g., `k` for `if q{ k+=1; y:=rotX(k,y); }`: the reversal of the branch changes copies of them; see also `PreparedStatements`)
	if(!ite.cond.type||ite.cond.type.isClassical()) return null;
	Id[] r;
	foreach(b;branch?[branch]:[ite.then,ite.othw]) if(b) foreach(n;changes(b)[0]) if(!r.canFind(n)&&!availableAfter(ite,n)) r~=n;
	return r;
}
Id[] writtenBack(WithExp we){ // (the classical variables into which the inverse writes back what the body changes or defines again, e.g., `k` for `with { c:=k; } do { c+=1; }`: a recomputation keeps their moves, see `recomputation`)
	Id[] r;
	auto updated=chain(changedNames(we.bdy),definedNames(we.bdy)).array;
	foreach(x;transStatements(we)) if(auto de=cast(DefineExp)x) if(definedNames(de).any!(n=>updated.canFind(n))) if(auto b=classicalBase(de.e2)) r~=b;
	return r;
}

bool readsBesidesUpdates(Expression e,Id name){ // (whether a statement reads a variable other than to update it, e.g., in `t+=c`, in a swap of components or in `a[i]+=c`)
	bool rec(Expression e,bool target=false){ // (`target`: the left-hand side of an update or a definition)
		e=unwrap(e);
		if(auto id=cast(Identifier)e) return !target&&nameOf(id)==name;
		if(target){
			if(auto idx=cast(IndexExp)e) return rec(idx.e,true)||rec(idx.a);
			if(auto sl=cast(SliceExp)e) return rec(sl.e,true)||rec(sl.l)||rec(sl.r);
			if(auto tpl=cast(TupleExp)e) return tpl.e.any!(x=>rec(x,true));
		}
		if(auto ae=isOpAssignExp(e)) return rec(ae.e1,true)||rec(ae.e2);
		if(auto de=cast(DefineExp)e) return rec(de.e1,true)||rec(de.e2);
		if(auto fe=cast(ForgetExp)e) if(!fe.val) return false; // (its reversal does not need the value)
		if(auto we=cast(WithExp)e){
			auto updated=chain(changedNames(we.bdy),definedNames(we.bdy)).array;
			foreach(x;transStatements(we)){
				auto de=cast(DefineExp)x;
				if(de&&definedNames(de).any!(n=>updated.canFind(n))){ if(rec(de.e2,true)) return true; } // (a component that the inverse writes back, see `changedNames`)
				else if(rec(x)) return true;
			}
			return rec(we.bdy);
		}
		if(capturedNames(e).canFind(name)) return true;
		foreach(x;e.components) if(rec(x)) return true;
		return false;
	}
	return rec(e);
}
bool onlyClassical(Expression s,bool aborting=false){ // (no quantum values, closures or calls other than to `dup`; `aborting`: also calls that abort, see `isAbortingCall`)
	static if(language==silq) if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) return onlyClassical(ce.loweredFrom,aborting); // (not the function of the lowered loop)
	bool valid(Expression x){
		if(x.type&&!x.type.isClassical()||cast(LambdaExp)x||cast(FunctionDef)x) return false;
		static if(language==silq) if(aborting&&isAbortingCall(x)) return true;
		if(auto ce=cast(CallExp)x) if(!ce.isSquare){
			Expression f=ce.e;
			if(auto sq=cast(CallExp)f) if(sq.isSquare) f=sq.e;
			auto id=cast(Identifier)f;
			if(!id||isPreludeSymbol(id)!="dup") return false;
		}
		return true;
	}
	return valid(s)&&s.components.all!(x=>onlyClassical(x,aborting));
}
bool revertsInPlace(Expression s,Id name){ // (whether the reversal of a statement after which a classical variable is not available may revert a change of it in place: not if each change is without effect, see `dead` in `reverseStatements`, i.e., classical and of only that variable, in a block that does not leave it available, where no later statement mentions it other than such changes, e.g., not for `u` in `if c { u+=k; k+=1; u*=2; }` at the last use of `u`, but for `v` in `if c { v+=k; xs[v%4]:=X(xs[v%4]); }` at the last use of `v`, whose reversal needs the version after the update, or in a loop)
	bool mentions(Expression e){ bool r=false; walkIdentifiers(e.copy(),(Identifier id){ if(id.id==name) r=true; }); return r; } // (as in `reverseStatements`)
	bool statement(Expression t){ // (that changes it, whose reversal is not left out)
		if(auto ce=cast(CompoundExp)t){
			static if(language==silq) if(ce.loweredFrom) return statement(ce.loweredFrom);
			static if(language==silq) auto stmts=ce.blscope_?uncomputationOf(ce.entryUncomputation,ce.blscope_.forgottenVarsOnEntry,ce.loc)~ce.s~uncomputationOf(ce.exitUncomputation,ce.blscope_.forgottenVars,ce.loc):ce.s; // (as `reverseStatement`)
			else auto stmts=ce.s;
			stmts=mergeCompound(stmts);
			static if(language==silq) stmts=stmts.map!uncomputed.joiner.array;
			bool live=availableAfter(ce,name)&&!forgottenNames(ce).canFind(name); // (also whether a later statement that is not without effect mentions it)
			foreach_reverse(x;stmts){
				if(auto fe=cast(ForgetExp)x) if(!fe.val&&fe.var.type&&fe.var.type.isClassical()) continue;
				if(!mentions(x)) continue;
				auto names=chain(definedNames(x),changedNames(x)).array;
				if(names.canFind(name)){
					if(!live&&onlyClassical(x)&&names.all!(n=>n==name)) continue;
					if(statement(x)) return true;
				}
				live=true;
			}
			return false;
		}
		if(auto ite=cast(IteExp)t) return statement(ite.then)||ite.othw&&statement(ite.othw);
		static if(language==silq) if(auto we=cast(WithExp)t) return transStatements(we).any!(x=>mentions(x))||statement(we.bdy); // (the inverse mentions what the transformation mentions)
		return true; // (e.g., an update or a loop, an iteration of which starts with the versions after the previous one)
	}
	return statement(s);
}

static if(language==silq)
Expression withoutUpdates(Expression e,Id[] names){ // (a reversed statement without its updates of the classical variables in `names`, also in nested blocks, see `ignored` in `reverseStatements`)
	bool isUpdate(Expression s){
		auto ae=cast(AAssignExp)s;
		auto id=ae?cast(Identifier)unwrap(ae.e1):null;
		return id&&names.canFind(nameOf(id));
	}
	CompoundExp block(CompoundExp ce){
		if(!ce) return ce;
		ce.s=ce.s.filter!(s=>!isUpdate(s)).map!(s=>withoutUpdates(s,names)).array;
		return ce;
	}
	if(isUpdate(e)){
		auto r=new CompoundExp([]);
		r.loc=e.loc;
		return r;
	}
	if(auto ce=cast(CompoundExp)e) return block(ce);
	if(auto ite=cast(IteExp)e){ ite.then=block(ite.then); ite.othw=block(ite.othw); }
	else if(auto fe=cast(ForExp)e) fe.bdy=block(fe.bdy);
	else if(auto re=cast(RepeatExp)e) re.bdy=block(re.bdy);
	else if(auto we=cast(WhileExp)e) we.bdy=block(we.bdy);
	else if(auto dw=cast(DoWhileExp)e) dw.bdy=block(dw.bdy);
	else if(auto we=cast(WithExp)e) we.bdy=block(we.bdy);
	return e;
}

private SetX!Declaration declaredWithin(Expression s){ // (the variables that a statement or expression declares, also the new versions of updates, e.g., of `v` for `v+=1`, and those in the inverses of `with` statements, which are not components, e.g., the version of `t` that `v[0]:=t` writes back for `with { a:=v[0]; } do { a+=1; }`)
	SetX!Declaration r;
	void rec(Expression e){
		foreach(x;e.subexpressions){
			if(auto de=cast(DefineExp)x) foreach(id;definedIdentifiers(de)) if(id.meaning) r.insert(id.meaning);
			if(auto fe=cast(ForExp)x) if(fe.loopVar) r.insert(fe.loopVar);
			static if(language==silq) if(auto we=cast(WithExp)x) if(we.itrans) rec(we.itrans);
			static if(language==silq) if(auto ae=cast(AAssignExp)x) foreach(repl;ae.replacements) if(repl.new_) r.insert(repl.new_); // (not splits of the versions before them)
		}
	}
	rec(s);
	return r;
}
private bool isVersionOf(Declaration d,SetX!Declaration decls){ return d.derivedSequence.any!(o=>o in decls); } // (also in a nested block, e.g., of `s` in the branches of `let{ s:=1:𝔹; } in (if q then dup(s) else x)`)
bool recomputable(LetExp le){ // (whether the reversal can uncompute a value that an analyzed `let` expression defines by evaluating it again: it only calls `qfree` functions and only reads the variables of enclosing blocks)
	if(!le.isSemCompleted()||!hasOnlyQfreeCalls(le)) return false;
	auto local=declaredWithin(le);
	bool isLocal(Declaration d){ return isVersionOf(d,local); }
	foreach(x;le.subexpressions){
		if(cast(FunctionDef)x||cast(LambdaExp)x||cast(ReturnExp)x) return false;
		if(auto id=cast(Identifier)x){
			if(id.meaning&&!id.meaning.isToplevelDeclaration()&&!isLocal(id.meaning)&&!id.constLookup&&!id.implicitDup) return false;
		}else if(auto ce=cast(CompoundExp)x){
			if(ce.blscope_) foreach(d;chain(ce.blscope_.forgottenVarsOnEntry,ce.blscope_.forgottenVars)) if(!isLocal(d)) return false;
		}
	}
	return true;
}
bool usesUp(Id name,Expression[] statements){ // (whether the statements consume, forget or redefine a variable called `name`)
	bool rec(Expression e){
		if(auto we=cast(WithExp)e) return rec(we.bdy)&&!(we.itrans&&definedNames(we.itrans).canFind(name)); // (the inverse restores what the transformation or the body consumes, also in a loop)
		static if(language==silq) if(auto ite=cast(IteExp)e) if(auto reaching=branchReachingEnd(ite)) return rec(ite.cond)||rec(reaching);
		if(auto id=cast(Identifier)e)
			if(id.meaning&&id.meaning.name&&id.meaning.name.id==name&&!id.constLookup&&!id.implicitDup)
				return true;
		if(cast(DefineExp)e&&definedNames(e).canFind(name)) return true;
		foreach(x;e.components) if(rec(x)) return true;
		return false;
	}
	return statements.any!rec;
}

Expression[] headers(Expression s){ // (the condition of an `if` statement, the bounds of a `for` loop or the number of iterations of a `repeat` loop, which the reversal evaluates first)
	static if(language==silq) if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) return headers(ce.loweredFrom);
	if(auto ite=cast(IteExp)s) return [ite.cond];
	if(auto fe=cast(ForExp)s){
		if(auto rng=fe.aggr.isRange()) return [rng.left]~(rng.step?[rng.step]:[])~[rng.right];
		if(auto cnt=fe.aggr.isContainer()) return [cnt.e];
	}
	if(auto re=cast(RepeatExp)s) return [re.num];
	return [];
}

static if(language==silq)
Id[] definedWithin(Expression e){ // (the variables that a statement defines, also within nested blocks, e.g., the locals and the variable of a loop)
	Id[] r;
	foreach(x;e.subexpressions){
		static if(language==silq) if(auto ce=cast(CompoundExp)x) if(ce.loweredFrom) r~=definedWithin(ce.loweredFrom); // (the function of a lowered loop defines the locals of the loop)
		if(auto de=cast(DefineExp)x) r~=definedNames(de);
		else if(auto fe=cast(ForExp)x){
			if(fe.var) r~=nameOf(fe.var);
			if(fe.pattern) foreach(y;fe.pattern.subexpressions) if(auto id=cast(Identifier)y) r~=nameOf(id);
		}
	}
	return r;
}

Expression recomputation(Expression s,Scope sc,Id[] inner=null,Id[] later=null){
	static if(language==silq) if(cast(IterationCount)s) return s.copy();
	return recomputationImpl(s,sc,inner,later);
}
static if(language==silq) private bool onlyTypes(Expression arguments){ // (the square-bracket arguments of a call that the analysis inferred, e.g., `!𝔹` for `w:=n;` where `n` has type `!𝔹` in the statement, but `!ℕ` in its copy: the analysis infers them again)
	auto tpl=cast(TupleExp)unwrap(arguments);
	bool closedType(Expression e){ return isType(e)&&!e.freeIdentifiers.any!(id=>true); }
	return tpl?tpl.e.all!closedType:closedType(arguments);
}
private Expression recomputationImpl(Expression s,Scope sc,Id[] inner,Id[] later){ // (the copy of a classical statement that the reversal of a block recomputes; `inner`: the variables of `with` statements, also of enclosing ones, e.g., the components that they move out and write back; `later`: the variables that later statements of the block define)
	Expression.CopyArgs cargs;
	static if(language==silq){
		auto own=declaredWithin(s);
		bool isOwn(Identifier id){ return id.meaning&&isVersionOf(id.meaning,own); }
		MapSX!(Id,Id) renames; // (variables that it defines again only for itself, e.g., `v` for `with { … } do { w:=move(v); if c { v:=w+1; … } }`: the copy reads the version before it, as for the other variables that it moves or forgets, and renames its own versions)
		bool renamed(Id n){ return !!renames.getPtr(n); }
		bool updatesBefore(Id n){ return s.subexpressions.any!(x=>cast(AAssignExp)x&&(cast(AAssignExp)x).replacements.any!(r=>r.previous&&r.previous.name&&r.previous.name.id==n&&!isVersionOf(r.previous,own))); } // (an update of the version before it, which the copy would not keep, e.g., `t` for `with { u:=2; } do { t+=u; w:=move(t); t:=w*2; … }`: the copy consumes it, as the statement does)
		bool carried(Id n){ // (a variable that a loop of the statement carries from one iteration to the next, e.g., `v` for `for i in 0..2 { v:=move(v); }`: the reads in the body see the version before the loop as well as the own versions, which the copy cannot rename apart)
			foreach(x;s.subexpressions){
				CompoundExp bdy=null;
				if(auto fe=cast(ForExp)x) bdy=fe.bdy;
				else if(auto re=cast(RepeatExp)x) bdy=re.bdy;
				else if(auto we=cast(WhileExp)x) bdy=we.bdy;
				else if(auto dw=cast(DoWhileExp)x) bdy=dw.bdy;
				if(!bdy||!definedWithin(bdy).canFind(n)) continue;
				auto inBody=declaredWithin(bdy);
				if(bdy.subexpressions.any!((y){ auto id=cast(Identifier)y; return id&&nameOf(id)==n&&id.meaning&&!isVersionOf(id.meaning,inBody); })) return true;
			}
			return false;
		}
		bool mixed(Id n){ // (a variable that only one branch of a conditional of the statement defines, after which it is available: the reads after it see the version before it as well as an own version, e.g., `v` for `if c { (w,v):=(1,v); } v+=1;`, which the copy cannot rename apart)
			foreach(x;s.subexpressions) if(auto ite=cast(IteExp)x){
				auto then=definedWithin(ite.then).canFind(n),othw=ite.othw&&definedWithin(ite.othw).canFind(n);
				if(then!=othw&&availableAfter(ite.then,n)&&(!ite.othw||availableAfter(ite.othw,n))) return true;
			}
			return false;
		}
		foreach(n;definedWithin(s)) if(!renamed(n)&&!later.canFind(n)&&!inner.canFind(n)&&definesForItself(s,n)&&!updatesBefore(n)&&!carried(n)&&!mixed(n)&&!movedIntoItself(s,n)) renames[n]=freshName(); // (not a variable that it only moves into its own new versions, which are the version before it, e.g., `v` for `(w,v):=(1,v); v+=1; forget(v);`, whose reversal changes it back in place)
		auto local=definedWithin(s).filter!(n=>!renamed(n)).array~later; // (a forget or a move of one of them may precede a definition of the same name, e.g., `with { … } do { forget(v); v:=w+1; }`)
		bool selfMoved(Id n){ return movedIntoItself(s,n)&&!later.canFind(n)&&!s.subexpressions.any!(x=>cast(AAssignExp)x&&(cast(AAssignExp)x).replacements.any!(r=>r.previous&&r.previous.name&&r.previous.name.id==n)); } // (a variable that it only moves into its own new versions, without changing it: its moves read it, as for a variable of an enclosing block, e.g., `v` for `with { … } do { (v,):=(v,); w:=move(v); }`)
		bool ownMoved(Id n){ return local.canFind(n)&&!selfMoved(n); }
		Id[] keptCaptures(FunctionDef fd){ // (classical variables that a closure of the statement consumes by moving them, whose versions the copy keeps, as for the moves of the statement, see below)
			Id[] r;
			if(!fd||!fd.fscope_||!fd.isSemCompleted()) return r;
			foreach(d;fd.capturedDecls){
				if(!d.name||!fd.isConsumedCapture(d)) continue;
				auto n=d.name.id,type=typeForDecl(d);
				if(type&&type.isClassical()&&!ownMoved(n)&&(renamed(n)||!inner.canFind(n))) r~=n;
			}
			return r;
		}
		void readCaptures(FunctionDef copy,Id[] names){ // (the copy of the closure reads them instead of moving them)
			import ast.substitute:functionDefFreeVarsImpl;
			functionDefFreeVarsImpl(copy,(Identifier y){ if(y.moved&&names.canFind(y.id)) y.moved=false; return 0; });
		}
	}
	static if(language==silq){
		SetX!(const(void)*) byReference; // (the variables that assignments read by reference, which would consume them, e.g., `__tmp0` in `(a[0],a[2])=__tmp0` from the lowering of `(a[0],a[2])=(a[2],a[0])`)
		foreach(x;s.subexpressions) if(auto ae=cast(AssignExp)x) foreach(y;ae.e2.subexpressions) if(auto id=cast(Identifier)y) if(id.byRef&&id.type&&id.type.isClassical()) byReference.insert(cast(const(void)*)y);
	}
	static if(language==silq){
		SetX!(const(void)*) aborting; // (the statements that abort by calling a function)
		if(isAbortingCall(s)) aborting.insert(cast(const(void)*)s);
		foreach(x;s.subexpressions) if(auto ce=cast(CompoundExp)x) foreach(t;ce.s) if(isAbortingCall(t)) aborting.insert(cast(const(void)*)t);
	}
	static if(language==silq) cargs.reinferArguments=(Expression arguments)=>onlyTypes(arguments);
	static if(language==silq) cargs.mapExp=(Expression x,ref Expression.CopyArgs args){ // (reads the variables that it moves or forgets, such that the reversed statements see the same versions)
		if(auto assignment=updatedAs.get(x,null)) return assignment.copy(args);
		if(cast(const(void)*)x in aborting){ // (as a copy that is not analyzed does not show that the call aborts)
			auto no=LiteralExp.makeBoolean(false);
			no.loc=x.loc;
			return cast(Expression)mk!AssertExp(x.loc,no);
		}
		if(auto fd=cast(FunctionDef)x){
			auto r=cast(FunctionDef)x.copy();
			if(auto names=keptCaptures(fd)) readCaptures(r,names);
			return cast(Expression)r;
		}
		if(auto le=cast(LambdaExp)x) if(auto names=keptCaptures(le.fd)){
			auto source=cast(FunctionDef)le.fd.copy(); // (from the analyzed definition, whose code moves the captures as identifiers, see `moveSemantic`, as for the copies that are analyzed again elsewhere, see `LambdaExp.copyImpl`)
			readCaptures(source,names);
			auto r=new LambdaExp(source);
			r.loc=le.loc;
			return cast(Expression)r;
		}
		if(auto fe=cast(ForgetExp)x){
			bool kept(Expression v){ // (e.g., at the last use of a variable of the block in a loop in the body of a `with` statement, which the reversal of an earlier statement reads)
				auto id=cast(Identifier)unwrap(v);
				return id&&id.type&&id.type.isClassical()&&(!local.canFind(nameOf(id))||movedIntoItself(s,nameOf(id))&&!later.canFind(nameOf(id)))&&(renamed(nameOf(id))?!isOwn(id):!inner.canFind(nameOf(id))); // (also one that the statement only moves into its own new versions, e.g., `v` for `(v,w):=(v,0)`, which is not one of its own)
			}
			auto vars=forgottenVariables(fe);
			if(vars.all!kept){
				auto r=new CompoundExp([]);
				r.loc=fe.loc;
				return cast(Expression)r;
			}
			if(!fe.val&&vars.any!kept){ // (together with variables of its own, e.g., `forget((w,v))` at the end of `with { … } do { (v,w):=(v,0); }`)
				auto rest=vars.filter!(v=>!kept(v)).map!(v=>v.copy(args)).array;
				Expression var=rest[0];
				if(rest.length>1){
					auto tpl=mk!TupleExp(fe.var.loc,rest);
					var=tpl;
				}
				auto r=mk!ForgetExp(fe.loc,var,null);
				return cast(Expression)r;
			}
		}
		if(auto we=cast(WithExp)x){
			inner~=chain(definedNames(we.trans),definedNames(we.bdy).filter!(n=>!movedIntoItself(we.bdy,n))).array; // (not a variable of an enclosing block that the body only moves into its own new versions)
			auto outer=inner;
			inner~=writtenBack(we);
			auto trans=we.trans.copy(args);
			inner=outer;
			auto r=new WithExp(trans,we.bdy.copy(args),we.isIndices);
			if(we.itrans&&we.isIndices){
				r.itrans=we.itrans.copy(args); // (as for the reversal, see `reverseStatement`)
				foreach(x;we.trans.subexpressions) if(auto id=cast(Identifier)x) if(isOwn(id)) if(auto p=renames.getPtr(nameOf(id))) walkIdentifiers(r.itrans,(Identifier y){ if(y.id==nameOf(id)) y.id=*p; }); // (the inverse writes back the components to the versions that the transformation reads, e.g., `a` for `(a[0],a[1]):=(a[1],a[0])` after `a:=(1,2)` in a branch)
			}
			r.loc=we.loc;
			return cast(Expression)r;
		}
		if(auto id=cast(Identifier)x){
			if(isOwn(id)) if(auto p=renames.getPtr(nameOf(id))){
				auto r=id.copy();
				r.id=*p;
				return cast(Expression)r;
			}
			if((id.moved||cast(const(void)*)x in byReference)&&!ownMoved(nameOf(id))&&(renamed(nameOf(id))||!inner.canFind(nameOf(id)))){
				auto r=id.copy();
				r.moved=r.byRef=false;
				return cast(Expression)r;
			}
		}
		if(auto de=cast(DefineExp)x) if(isClassicalMove(de)&&!definedNames(de).any!selfMoved&&!de.e2.subexpressions.any!((y){ auto id=cast(Identifier)y; return id&&(ownMoved(nameOf(id))||(renamed(nameOf(id))?isOwn(id):inner.canFind(nameOf(id)))); })){
			auto rhs=mk!CallExp(de.e2.loc,getDup(de.e2.loc,sc),de.e2.copy(args),false,false);
			auto r=mk!DefineExp(de.loc,de.e1.copy(args),rhs);
			auto cpy=de.copyImpl(args); // (declares the same witnesses, e.g., `n₍₀₎` for `b:=[n,1]:!ℕ[];`)
			r.witnessNames=cpy.witnessNames;
			r.openedArray=cpy.openedArray;
			r.openedUnion=cpy.openedUnion;
			return cast(Expression)r;
		}
		return null;
	};
	return s.copy(cargs);
}

static if(language==silq)
private bool checksAssertion(Expression s){ // (an assertion, also within a nested statement)
	foreach(x;s.subexpressions) if(cast(AssertExp)x) return true;
	return false;
}
private bool withoutEffect(Expression e){ // (a part that neither defines nor changes values, e.g., an `if` statement whose branches are empty)
	if(auto ce=cast(CompoundExp)e) return ce.s.all!withoutEffect;
	if(auto ite=cast(IteExp)e) return withoutEffect(ite.then)&&(!ite.othw||withoutEffect(ite.othw));
	if(auto fe=cast(ForExp)e) return withoutEffect(fe.bdy);
	if(auto re=cast(RepeatExp)e) return withoutEffect(re.bdy);
	return false;
}
static if(language==silq)
private bool takesValue(Expression s,Id n){ // (a definition or an assignment whose right-hand side consumes a classical variable at its last use, e.g., `__tmp5` in `(c,d):=__tmp5` from the lowering of `(xs,(c,d)):=f(xs,j)`, which reads it by reference, or `e` in `(c,d):=e`; `availableAfter` keeps a classical variable that is only read: the classical part reads it with a `dup`, and forgets it there, as otherwise it would outlive the block, e.g., if the other branch of a conditional aborts, after which the reversal of the block defines it again)
	Expression rhs=null;
	if(auto de=cast(DefineExp)s){
		if(definedNames(de).canFind(n)) return false; // (e.g., `v` for `v:=v`, which moves it into its own new version)
		rhs=de.e2;
	}else if(auto ae=cast(AAssignExp)s){
		if(changedNames(ae).canFind(n)) return false;
		rhs=ae.e2;
	}
	if(!rhs) return false;
	foreach(x;rhs.subexpressions) if(auto id=cast(Identifier)x) if(!id.implicitDup&&!id.constLookup&&nameOf(id)==n) return true;
	return false;
}
static if(language==silq)
private CompoundExp classicalPart(CompoundExp b,Scope sc,Id[] drop,Id[] vars,Expression result=null,Id[] skip=null,Id[] after=null){ // (the classical part of a block, which the reversal recomputes, see `projection`; `result`: an expression after the block that reads its variables; `after`: the variables that statements after the block define again, see `later`)
	bool readsDropped(Expression e){ return drop.any!(n=>mentionsVariable(e,n)); }
	auto ss=mergeCompound(b.s);
	auto parts=new Expression[](ss.length);
	auto omitted=new bool[](ss.length); // (statements without classical parts that define or change values, which the classical part then must not read, see `unused`)
	Id[] defined; // (the variables of the block that the classical part defines and keeps: it forgets them where the block does, unlike the variables that the block forgets otherwise, as `recomputation` does)
	CompoundExp forgetting(Id[] names,Location loc){
		Expression[] forgets;
		foreach(n;names){
			auto var=mk!Identifier(loc,n);
			auto f=mk!ForgetExp(loc,var,null);
			forgets~=f;
		}
		auto ce=mk!CompoundExp(loc,forgets);
		return ce;
	}
	auto later=new Id[][](ss.length); // (the variables that later statements define again, whose forgets and moves the classical part keeps, see `recomputation`: those that their parts define or that are available after them or that classical statements define, as for `redefined` in `reverseStatements`, but not those that statements which it leaves out define for themselves, e.g., `v` in `if c { v:=w+1; }`)
	auto skipped=new bool[](ss.length); // (see `projection`)
	Id[] defs=after.dup;
	foreach_reverse(j,s;ss){
		later[j]=defs;
		if(auto fe=cast(ForgetExp)s) if(!fe.val) continue;
		if(separating) if(auto nfd=cast(FunctionDef)s){ // (a function that computes with quantum values is only called in the parts that are left out, other than for its classical results, see `SeparatedResults`)
			auto ce=mk!CompoundExp(s.loc,(Expression[]).init);
			if(nfd.ftype&&nfd.ftype.cod.isClassical()&&nfd.params.all!(p=>p.vtype&&p.vtype.isClassical())) ce.s~=recomputation(s,sc,vars,later[j]);
			separating.places~=q(nfd,ce);
			parts[j]=ce;
			continue;
		}
		auto changes=changedNames(s);
		auto changesDropped=changes.any!(n=>drop.canFind(n));
		skipped[j]=skip.length&&!changes.length&&definedNames(s).length&&definedNames(s).all!(n=>skip.canFind(n));
		if(!skipped[j]&&(!changesDropped||!changes.all!(n=>drop.canFind(n))||definedNames(s).length)){
			auto received=skip.length&&!cast(DefineExp)s?skip.filter!(n=>definedNames(s).canFind(n)).array:null; // (also in nested blocks, e.g., `r` for `if c { r:=n; } else { n+=1; r:=n; }`)
			if(classifyStatement(s)==ComputationClass.classical&&!changesDropped&&!received.length){
				if(readsDropped(s)) omitted[j]=true;
				else parts[j]=recomputation(s,sc,vars,later[j]);
			}else if(auto p=projection(s,sc,drop,vars,received,later[j])) parts[j]=p;
			else if(changes.length||cast(DefineExp)s&&definedIdentifiers(s).any!(id=>id.type&&id.type.isClassical())) omitted[j]=true; // (the values that it changes or defines would not be recomputed, e.g., `b` for `(a,b):=(x,m);` without the changes of `m`)
			if(parts[j]&&withoutEffect(parts[j])) parts[j]=null; // (e.g., `if u==3 { }` for `if u==3 { x[2]:=X(x[2]); }`, which then does not need `u`)
			if(parts[j]){ // (variables of nested blocks with the names of variables from outside that the block consumes before, e.g., `m` for `forget(m); repeat 2 { n*=2; m:=n+2; }`: with other names, the classical part need not forget those from outside, see `later`)
				auto escaping=definedNames(parts[j]);
				Id[] locals;
				foreach(n;definedWithin(parts[j])) if(!locals.canFind(n)&&!escaping.canFind(n)&&!readsOther(s,n)&&ss[0..j].any!(t=>consumesOuterVersion(t,n))) locals~=n;
				if(locals.length) parts[j]=renamedLocals(parts[j],locals);
			}
			if(divergesWithoutReturn(s)&&!(parts[j]&&divergesWithoutReturn(parts[j]))){ // (it aborts as well, e.g., for a call of a function whose return type is `⊥`, or for `if c { assert(false); } else { x:=H(x); assert(false); }`)
				auto no=LiteralExp.makeBoolean(false);
				no.loc=s.loc;
				Expression abort=mk!AssertExp(s.loc,no);
				if(parts[j]){
					auto ce=new CompoundExp([parts[j],abort]);
					ce.loc=s.loc;
					abort=ce;
				}
				parts[j]=abort;
				omitted[j]=false;
			}
		}
		defs~=chain(parts[j]?definedWithin(parts[j]):null,classicalEscapingNames(s).filter!(n=>availableAfter(s,n)||classifyStatement(s)==ComputationClass.classical)).array;
	}
	foreach(j,s;ss){
		if(auto fe=cast(ForgetExp)s){ // (also of a variable that a later statement defines again, e.g., `forget(v); v:=2;`)
			Id[] names;
			foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(id.type&&id.type.isClassical()&&!drop.canFind(nameOf(id))&&(later[j].canFind(nameOf(id))||defined.canFind(nameOf(id)))) names~=nameOf(id);
			if(names.length) parts[j]=forgetting(names,fe.loc);
			defined=defined.filter!(n=>!names.canFind(n)).array;
			continue;
		}
		Id[] consumed;
		foreach(n;chain(defined,later[j])) if(!consumed.canFind(n)&&!drop.canFind(n)&&(!availableAfter(s,n)||takesValue(s,n))&&(!parts[j]||availableAfter(parts[j],n))) consumed~=n; // (e.g., `v` for `if c { … } else { w:=move(v); }`, also if the classical part leaves the statement out or skips it, e.g., `v` for `w:=move(v)` if the reversal receives `w`, also a variable of an enclosing block that a later statement defines again, e.g., `v:=w+1`)
		if(parts[j]){
			defined=defined.filter!(n=>availableAfter(parts[j],n)).array;
			foreach(n;definedNames(parts[j])) if(!defined.canFind(n)&&!readsBeforeDefining(b,n)) defined~=n; // (not a variable of an enclosing block that the block defines again, e.g., `j` for `(xs,j):=let{ j-=1; … } in (xs,j);`, whose version after the classical part the reversal of the block reads)
		}
		if(consumed.length){
			auto f=forgetting(consumed,s.loc);
			if(parts[j]){
				auto ce=new CompoundExp([parts[j],f]);
				ce.loc=s.loc;
				parts[j]=ce;
			}else parts[j]=f;
			defined=defined.filter!(n=>!consumed.canFind(n)).array;
		}
	}
	bool unused(size_t j){ // (local variables that it defines or changes, which no later part reads other than to forget them, e.g., a definition that reads a dropped variable)
		auto names=chain(definedNames(ss[j]),changedNames(ss[j])).array;
		if(!names.length||!names.all!(n=>ss[0..j+1].any!(t=>definedNames(t).canFind(n)))) return false;
		names~=declaredWitnesses(ss[j]);
		Id[] mentions(Expression e){ Id[] m; walkIdentifiers(e.copy(),(Identifier id){ m~=id.id; }); return m; }
		bool noop(Expression e){ auto fe=cast(ForgetExp)e; return fe&&!fe.val; }
		return !chain(parts[j+1..$].filter!(t=>t&&!noop(t)),only(result).filter!(e=>!!e)).any!(t=>mentions(t).any!(n=>names.canFind(n)));
	}
	foreach(j;0..ss.length) if(omitted[j]&&!unused(j)) return null;
	auto res=mk!CompoundExp(b.loc,parts.filter!(p=>!!p).array);
	return res;
}
static if(language==silq)
Expression projection(Expression s,Scope sc,Id[] drop=null,Id[] inner=null,Id[] skip=null,Id[] after=null){ // (the classical part of an `if` statement, a loop, a `with` statement, a `let` expression or a call that is reversed, which the reversal recomputes; without the changes of the variables in `drop`, which it then must not read; `inner`: see `recomputation`)
	if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) return projection(ce.loweredFrom,sc,drop,inner,skip,after);
	bool readsDropped(Expression e){ return drop.any!(n=>mentionsVariable(e,n)); }
	CompoundExp part(CompoundExp b,Expression result=null,Id[] more=null){ return classicalPart(b,sc,drop,inner~more,result,skip,result?null:after); } // (the forgets of variables that later statements define again, e.g., `v` for `with { … } do { forget(v); … }` before `v:=2;` in a branch, see `later`)
	bool carriedLost(CompoundExp b,CompoundExp p){ return definedWithin(b).any!(n=>readsBeforeDefining(b,n,true)&&availableAfter(b,n)&&consumesVariable(p,n)&&!availableAfter(p,n)); } // (the classical part of the body of a loop forgets a version that the body defines again for the next iteration, but leaves out the definition, e.g., `v` for `for i in 0..2 { k+=1; forget(v); v:=i+k; }` without the changes of `k`)
	Expression res;
	if(headers(s).any!readsDropped) return null;
	if(auto ite=cast(IteExp)s){
		if(!ite.cond.type) return null;
		if(!ite.cond.type.isClassical()){ // (only a branch that aborts on every path changes classical variables of enclosing blocks under quantum control, and it aborts the conditional whatever the condition, as both branches run: the classical part is the one of the first such branch, which aborts as well, e.g., `{ k+=1; assert(false); }` for `if x { k+=1; assert(false); }`)
			if(classicalEscapingNames(ite).length) return null;
			auto aborting=only(ite.then,ite.othw).find!(b=>b&&definitelyReturns(b));
			if(aborting.empty) return null;
			auto bdy=part(aborting.front);
			if(!bdy||!definitelyReturns(bdy)) return null;
			res=bdy;
		}else{
			CompoundExp branch(CompoundExp b){ // (it may read the variables in `drop` that only the other branch changes, e.g., `k` for `if c { k+=1; } else { u+=k; }`)
				auto changes=changedNames(b);
				return classicalPart(b,sc,drop.filter!(n=>changes.canFind(n)||usesUp(n,b.s)).array,inner,null,skip,after);
			}
			auto then=branch(ite.then),othw=ite.othw?branch(ite.othw):null;
			if(!then||ite.othw&&!othw) return null;
			res=new IteExp(ite.cond.copy(),then,othw);
		}
	}else if(auto fe=cast(ForExp)s){
		auto bdy=part(fe.bdy);
		if(!bdy||carriedLost(fe.bdy,bdy)) return null;
		res=new ForExp(fe.var?fe.var.copy():null,fe.pattern?fe.pattern.copy():null,fe.aggr.copy(Expression.CopyArgs.init),bdy);
	}else if(auto re=cast(RepeatExp)s){
		auto bdy=part(re.bdy);
		if(!bdy||carriedLost(re.bdy,bdy)) return null;
		res=new RepeatExp(re.num.copy(),bdy);
	}else if(auto we=cast(WhileExp)s){
		auto bdy=part(we.bdy);
		if(!bdy||readsDropped(we.cond)||carriedLost(we.bdy,bdy)) return null;
		res=new WhileExp(we.cond.copy(),bdy);
	}else if(auto dw=cast(DoWhileExp)s){
		if(dw.reset&&!dw.implicitReset) return null;
		auto bdy=part(dw.bdy,dw.cond);
		if(!bdy||readsDropped(dw.cond)||carriedLost(dw.bdy,bdy)) return null;
		res=new DoWhileExp(bdy,dw.cond.copy(),null);
	}else if(auto we=cast(WithExp)s){ // (the classical parts of the transformation and the body, e.g., `with { } do { k*=2; }` for `with { a:=xs[j]; } do { k*=2; a:=H(a); }`)
		auto changes=changedNames(we.bdy);
		if(changedNames(we).any!(n=>drop.canFind(n)&&!changes.canFind(n))) return null; // (a classical component that the inverse writes back)
		auto more=chain(definedNames(we.trans),definedNames(we.bdy).filter!(n=>!movedIntoItself(we.bdy,n))).array; // (not a variable of an enclosing block that the body only moves into its own new versions, as in `recomputation`, e.g., `w` for `(w,):=(w,); v:=move(w);`, which the reversal of the body then still sees)
		auto trans=part(we.trans,we.bdy,more~writtenBack(we)),bdy=part(we.bdy,null,more);
		if(!trans||!bdy) return null;
		auto r=new WithExp(trans,bdy);
		if(we.isIndices&&trans.s.length){ // (a classical component that it moves out and writes back)
			if(trans.s.length!=transStatements(we).length) return null;
			r.isIndices=true;
			if(we.itrans) r.itrans=we.itrans.copy();
		}
		res=r;
	}else if(auto de=cast(DefineExp)s){ // (the classical results of a `let` expression, e.g., `k:=let { k+=1; } in k` for `(y,k):=let { k+=1; z:=X(x); } in (z,k)`)
		if(auto ce=cast(CallExp)unwrap(de.e2)){ // (or of a call, see `callProjection`)
			res=callProjection(de,ce,sc,drop,inner);
			if(!res) return null;
			res.loc=s.loc;
			return res;
		}
		if(auto tpl=cast(TupleExp)unwrap(de.e2)){ // (or of a tuple, e.g., `k:=n+1` for `(k,y):=(n+1,H(y))`)
			if(!cast(TupleExp)unwrap(de.e1)) return null; // (e.g., `ys:=()` for a quantum array)
			Expression[] lhs,rhs;
			bool pair(Expression l,Expression r){
				auto lt=cast(TupleExp)unwrap(l),rt=cast(TupleExp)unwrap(r);
				if(lt&&rt&&lt.length==rt.length) return zip(lt.e,rt.e).all!(x=>pair(x[0],x[1]));
				if(!definedIdentifiers(new DefineExp(l,r)).any!(id=>id.type&&id.type.isClassical()&&!singleValued(id.type))) return true;
				if(!cast(Identifier)unwrap(l)||r.subexpressions.any!(x=>x.type&&!x.type.isClassical())) return false;
				lhs~=unwrap(l).copy();
				rhs~=recomputation(r,sc,inner);
				return true;
			}
			if(!pair(de.e1,tpl)||!lhs.length||rhs.any!readsDropped) return null;
			res=new DefineExp(tupleIfMany(lhs,de.e1.loc),tupleIfMany(rhs,de.e2.loc));
			res.loc=s.loc;
			return res;
		}
		auto le=cast(LetExp)unwrap(de.e2);
		if(!le) return null;
		Expression[] lhs,rhs;
		void pair(Expression l,Expression r){
			l=unwrap(l), r=unwrap(r);
			auto lt=cast(TupleExp)l,rt=cast(TupleExp)r;
			if(lt&&rt&&lt.length==rt.length){
				foreach(i;0..lt.length) pair(lt.e[i],rt.e[i]);
				return;
			}
			bool classical(Expression e){
				if(!e.type||!e.type.isClassical()) return false;
				foreach(x;e.subexpressions) if(x.type&&!x.type.isClassical()) return false;
				return true;
			}
			if(auto id=cast(Identifier)l) if(id.type&&id.type.isClassical()&&classical(r)){
				lhs~=id.copy();
				rhs~=r.copy();
			}
		}
		pair(de.e1,le.e);
		if(!lhs.length||readsDropped(le.e)) return null;
		auto bdy=part(le.s,le.e);
		if(!bdy) return null;
		Id[] outer,local; // (variables of the enclosing block that the `let` expression changes, other than the results: the recomputation changes copies, as the reversal of the `let` expression copies the versions before it, see `lowerLetDefine`)
		auto results=definedIdentifiers(de).map!nameOf.array;
		foreach(t;mergeCompound(le.s.s)){
			foreach(n;changedNames(t)) if(!local.canFind(n)&&!results.canFind(n)&&!outer.canFind(n)) outer~=n;
			local~=definedNames(t);
		}
		if(outer.length){
			MapSX!(Id,Id) renames;
			Expression[] copies;
			foreach(n;outer){
				renames[n]=freshName();
				auto cid=new Identifier(renames[n]),var=new Identifier(n);
				cid.loc=var.loc=le.loc;
				auto dup=mk!CallExp(le.loc,getDup(le.loc,sc),var,false,false);
				auto cpy=mk!DefineExp(le.loc,cid,dup);
				copies~=cpy;
			}
			void rename(Identifier id){ if(!id.meaning) if(auto p=renames.getPtr(id.id)) id.id=*p; }
			walkIdentifiers(bdy,&rename,true);
			foreach(r;rhs) walkIdentifiers(r,&rename,true);
			bdy.s=copies~bdy.s;
		}
		Expression tuple(Expression[] es){
			if(es.length==1) return es[0];
			auto tpl=mk!TupleExp(de.loc,es);
			return tpl;
		}
		auto nle=mk!LetExp(le.loc,bdy,tuple(rhs));
		res=new DefineExp(tuple(lhs),nle);
	}else return null;
	res.loc=s.loc;
	static if(language==silq){
		bool forgetsLater(Expression x){ // (it forgets a variable that later statements define again, e.g., `v` for `with { … } do { forget(v); xs[u]:=X(xs[u]); }` before `v:=2;` in a branch, see `classicalPart`)
			auto fe=cast(ForgetExp)x;
			return fe&&forgottenVariables(fe).any!((v){ auto id=cast(Identifier)unwrap(v); return id&&after.canFind(nameOf(id)); });
		}
		if(after.length&&res.subexpressions.any!forgetsLater) return res;
		if(definedFunctions(res).length||declaredWitnesses(s).length) return res;
	}
	return definedNames(res).length||changedNames(s).length?res:null;
}

static if(language==silq){
private ITupleTy openedTuple(Expression type){ // (the tuple type of the values of a type, also of a union, e.g., `𝔹×!ℕ^n` for `⋃[n:!ℕ]. 𝔹×!ℕ^n`, or `null`)
	while(auto ut=cast(UnionTy)type) type=ut.cod;
	return type.isTupleTy();
}
private size_t[][] classicalPaths(Expression type){ // (the classical components of values of type `type` that are not parts of larger classical components, e.g., `[[1]]` for `𝔹^4 × !ℕ`)
	if(type.isClassical()) return [[]];
	size_t[][] r;
	size_t i=0; // (of the first component of the run)
	if(auto tt=openedTuple(type)) foreach(run;tt.runs){
		if(auto paths=classicalPaths(run.type)) foreach(j;0..run.count) foreach(p;paths) r~=[i+j]~p;
		i+=run.count;
	}
	return r;
}
private Expression atPath(Expression e,size_t[] path){ // (the component of a tuple expression, see `classicalPaths`)
	foreach(i;path){
		auto tpl=cast(TupleExp)unwrap(e);
		if(!tpl||i>=tpl.length) return null;
		e=tpl.e[i];
	}
	return e;
}
private Expression tupleIfMany(Expression[] es,Location loc){ // (not analyzed, unlike `tupleOf`)
	if(es.length==1) return es[0];
	auto tpl=mk!TupleExp(loc,es);
	return tpl;
}
private bool hasNestedBlock(Expression[] s){ // (blocks with scopes of their own, which `mergeCompound` does not merge, e.g., the rest of a body that returns early in a quantum branch, which the analysis continues in a block: such a body has no classical slice, as it returns early)
	foreach(e;s){
		if(auto ce=cast(CompoundExp)e){
			if(ce.loweredFrom) continue;
			if(ce.blscope_||hasNestedBlock(ce.s)) return true;
		}else if(auto ce=cast(CommaExp)e){
			if(hasNestedBlock([ce.e1,ce.e2])) return true;
		}else if(auto ite=cast(IteExp)e){
			if(ite.then&&hasNestedBlock(ite.then.s)||ite.othw&&hasNestedBlock(ite.othw.s)) return true;
		}
	}
	return false;
}
private Q!(size_t,size_t[])[] classicalInputs(FunctionDef fd){ // (the parameters of the slice of a function: its classical parameters and the classical components of its `moved` ones, by the index of the parameter and as in `classicalPaths`)
	Q!(size_t,size_t[])[] r;
	foreach(i,p;fd.params) if(p.vtype){
		if(p.vtype.isClassical()) r~=q(i,(size_t[]).init);
		else if(!p.isConst&&!cast(UnionTy)p.vtype) foreach(path;classicalPaths(p.vtype)) r~=q(i,path);
	}
	return r;
}
private enum classicalResultPreparations=[&ComponentVariables.source,&SeparatedResults.named,&ComponentVariables.source,&SeparatedResults.source]; // (of a function whose reversal recomputes classical results of calls: sources of its body in terms of simpler statements, each made from the analyzed function with the one before)
private FunctionDef sliceDefinition(FunctionDef fd,Expression cod,ReturnExp ret,Id name,scope void delegate(FunctionDef) use=null){ // (a function called `name` that computes the classical components of the value of type `cod` that the analyzed function `fd` returns at its end, or `null`, see `classicalSlice`; not analyzed; `use`: called before the calls in the body are considered)
	Expression[] results;
	foreach(p;classicalPaths(cod)){
		auto r=atPath(ret.e,p);
		if(!r) return null;
		results~=r;
	}
	if(!results.length) return null;
	Parameter[] params;
	auto rest=mergeCompound(fd.body_.s); // (without the definitions of the components of parameters)
	foreach(input;classicalInputs(fd)){
		auto p=fd.params[input[0]];
		if(!p.dtype||!p.name) return null;
		if(!input[1].length){
			auto np=mk!Parameter(p.loc,p.isConst,p.name.copy(),p.dtype.copy());
			params~=np;
			continue;
		}
		Identifier component=null; // (e.g., `k` for `(x,k):=t;`)
		foreach(s;mergeCompound(fd.body_.s)) if(auto de=cast(DefineExp)s) if(auto id=cast(Identifier)unwrap(de.e2)) if(id.meaning&&(id.meaning is p||id.meaning.isSplitFrom(p))){
			auto l=atPath(de.e1,input[1]);
			component=l?cast(Identifier)unwrap(l):null;
			rest=rest.filter!(t=>t !is s).array;
			break;
		}
		auto type=component?LiftedFunctions.parameterType(component.type):null;
		if(!type) return null;
		auto np=mk!Parameter(p.loc,false,mk!Identifier(component.loc,nameOf(component)),type);
		params~=np;
	}
	auto id=new Identifier(name);
	id.loc=fd.name?fd.name.loc:fd.loc;
	auto body_=new CompoundExp([]);
	body_.loc=fd.body_.loc;
	auto slice=new FunctionDef(id,params,params.length!=1,null,body_);
	slice.annotation=pure_;
	slice.inferAnnotation=true;
	slice.keepLoops=true; // (as `fd`)
	slice.loc=fd.loc;
	if(use) use(slice);
	auto consuming=ConsumingReads(fd.body_.s); // (e.g., for `for i in 0..2 { l:=k; k:=l+1; }`, which changes `k`)
	auto block=new CompoundExp(rest);
	block.loc=fd.body_.loc;
	auto part=classicalPart(block,fd.fscope_,[],[],tupleIfMany(results,ret.e.loc));
	if(!part) return null;
	auto nret=mk!ReturnExp(ret.loc,tupleIfMany(results.map!(r=>recomputation(r,fd.fscope_)).array,ret.e.loc));
	body_.s=part.s~[cast(Expression)nret];
	return slice;
}
/// a function that computes the classical components of the result of `fd` (see `classicalPaths`) from its classical parameters, without the quantum computations, e.g., `k+1` for `def g(xs:𝔹^4,const k:!ℕ)mfree{ xs[k]:=H(xs[k]); return (xs,k+1); }`; with it, the reversal of a call recomputes the classical results that the reversed call receives (see `callProjection`); `null` if the classical part of `fd` cannot be separated, e.g., if it reads a quantum parameter or returns early
FunctionDef classicalSlice(FunctionDef fd){
	if(fd.classicalSlice) return fd.classicalSlice is fd?null:fd.classicalSlice;
	fd.classicalSlice=fd;
	auto sc=fd.scope_;
	if(!sc||!fd.isToplevelDeclaration()||fd.isSquare||!fd.ftype||!fd.body_||fd.isSemError()) return null;
	auto handler=sc.handler;
	handler.suppress++; // (the slice may not be valid, e.g., if its body reads a quantum parameter)
	scope(exit) handler.suppress--;
	auto bfd=fd;
	bool analyzeAgain(CompoundExp source){ // (as for `reverseFunction`)
		auto src=new FunctionDef(null,fd.params.map!(p=>p.copy()).array,fd.isTuple,fd.rret?fd.rret.copy():null,source);
		src.copyIntrinsicFieldsFrom(fd);
		src.reversalSource=true;
		src.loc=fd.loc;
		src.scope_=sc;
		src=cast(FunctionDef)presemantic(src,sc);
		if(src) src=functionDefSemantic(src,sc);
		if(!src||!src.isSemCompleted()&&src.sstate!=SemState.passive) return false;
		bfd=src;
		return true;
	}
	auto source=astopt.removeLoops&&fd.origBody_&&hasLoop(fd.origBody_)?fd.origBody_.copy():null;
	if(auto explicit=withoutEarlyReturns(fd,null,true)) source=explicit;
	if(source&&!analyzeAgain(source)) return null;
	if(auto lifted=LiftedFunctions.source(bfd,false)) analyzeAgain(lifted);
	foreach(prepare;classicalResultPreparations) if(auto prepared=prepare(bfd)) analyzeAgain(prepared);
	if(hasNestedBlock(bfd.body_.s)) return null;
	auto ss=mergeCompound(bfd.body_.s);
	auto ret=ss.length?cast(ReturnExp)ss[$-1]:null;
	if(!ret||ss[0..$-1].any!(s=>!!mayReturn(s))) return null;
	auto slice=sliceDefinition(bfd,fd.ftype.cod,ret,freshName(),(FunctionDef slice){ fd.classicalSlice=slice; }); // (for recursive calls)
	if(!slice){ fd.classicalSlice=fd; return null; }
	slice=cast(FunctionDef)presemantic(slice,sc);
	if(slice) slice=functionDefSemantic(slice,sc);
	if(!slice||!slice.isSemCompleted()&&slice.sstate!=SemState.passive){ fd.classicalSlice=fd; return null; }
	if(slice.sstate==SemState.passive) slice.setSemCompleted(); // (as in `reverseFunction`, e.g., for a call in a transformation in a function that is being analyzed)
	return slice;
}
private Expression callProjection(DefineExp de,CallExp ce,Scope sc,Id[] drop,Id[] inner){ // (the classical results of a call, which the classical slice of the function recomputes, e.g., `c:=s(j)` for `(xs,c):=g(xs,j)`, see `classicalSlice`)
	auto id=cast(Identifier)unwrap(ce.e);
	auto fd=id&&id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null;
	if(!fd||ce.isSquare||!ce.type||ce.type.isClassical()) return null;
	Id name=separating&&SeparatedResults.mixed(fd)?separating.sliceName(fd):Id.init;
	if(!name){
		auto slice=classicalSlice(fd);
		if(!slice) return null;
		name=slice.name.id;
	}
	Id[] results;
	bool pattern(Expression e){
		e=unwrap(e);
		if(auto tpl=cast(TupleExp)e) return tpl.e.all!pattern;
		auto id=cast(Identifier)e;
		if(id) results~=nameOf(id);
		return !!id;
	}
	Expression[] lhs;
	foreach(p;classicalPaths(fd.ftype.cod)){
		auto l=atPath(de.e1,p);
		if(!l||!pattern(l)) return null;
		lhs~=l.copy();
	}
	Expression[] args;
	auto tpl=cast(TupleExp)ce.arg;
	foreach(input;classicalInputs(fd)){
		auto a=!fd.isTuple?ce.arg:tpl&&tpl.length==fd.params.length?tpl.e[input[0]]:null;
		if(a) a=atPath(a,input[1]);
		if(!a||a.subexpressions.any!(x=>x.type&&!x.type.isClassical())) return null; // (the reversal does not see the quantum values before the call, e.g., `xs.length`)
		if(chain(drop,separating?null:results).any!(n=>mentionsVariable(a,n))) return null; // (e.g., a result that redefines a classical argument that the call consumes, whose reversal is not supported, while a slice only computes forward)
		args~=recomputation(a,sc,inner);
	}
	auto fid=mk!Identifier(ce.e.loc,name);
	auto call=mk!CallExp(ce.loc,fid,tupleIfMany(args,ce.arg.loc),false,false);
	return new DefineExp(tupleIfMany(lhs,de.e1.loc),call);
}
}

bool hasExactInverse(ABinaryExp be){ // (classical updates that the reversal of a function reverts in place, e.g., `t+=c` or `t*=2`, but neither `t*=c`, which loses the value for `c=0`, nor updates of floating-point numbers)
	auto num=isNumericTy(be.e1.type);
	if(num==NumericType.ℝ||num==NumericType.ℂ) return false;
	if(auto id=cast(Identifier)unwrap(be.e1)) if(mentionsVariable(be.e2,nameOf(id))) return false; // (the inverse would read the version after the update, e.g., `t+=h(t)`)
	if(cast(AddAssignExp)be||cast(SubAssignExp)be||cast(BitXorAssignExp)be||cast(XorAssignExp)be) return true;
	if(!cast(MulAssignExp)be&&!cast(DivAssignExp)be||num!=NumericType.ℕt&&num!=NumericType.ℤt&&num!=NumericType.ℚt) return false; // (e.g., `t*=2` loses the highest bit of `t:!uint[4]`)
	auto val=be.e2.asIntegerConstant(true);
	return val&&val.get()!=0;
}

static if(language==silq)
private Expression withoutAppended(ABinaryExp be){ // (`xs=xs[0..xs.length sub n] coerce τ` for an append `xs~=e` of `n` elements to a classical array, or `null`, e.g., for `xs~=xs`, whose inverse would read the version after the append)
	auto id=cast(CatAssignExp)be?cast(Identifier)unwrap(be.e1):null;
	if(!id||!id.type||!id.type.isClassical()) return null;
	auto name=nameOf(id),loc=be.loc;
	if(mentionsVariable(be.e2,name)) return null;
	auto at=cast(ArrayTy)id.type;
	auto vt=cast(VectorTy)id.type;
	auto type=closed(id.type)?id.type:at?arrayTy(at.next):vt?arrayTy(vt.next):null; // (the variables that it mentions can have other values)
	if(!type||!closed(type)) return null;
	auto known=knownLength(be.e2,false);
	if(known&&!closed(known)) known=null;
	Expression length(Expression e){ return mk!FieldExp(loc,e,mk!Identifier(loc,"length")); }
	auto num=known?known.copy():length(reevaluationCopy(be.e2));
	auto slice=mk!SliceExp(loc,mk!Identifier(loc,name),constantExp(0),mk!NSubExp(loc,length(mk!Identifier(loc,name)),num));
	return mk!AssignExp(loc,mk!Identifier(loc,name),mk!TypeAnnotationExp(loc,slice,type.copy(),TypeAnnotationType.coercion));
}

struct NeedOld{ // (the variables of enclosing blocks whose versions before a statement its reversal would need, e.g., for `u:=dup(k); k+=u;` or for a conditional that changes a variable of its condition: an enclosing block may provide copies of them, see `reversal` in `reverseStatements`)
	Id[] vars;
	Q!(Id[],Location,string)[] errors; // (deferred errors, e.g., of reversals of `if` statements and loops that change a variable of their condition or range)
}

static if(language==silq){
private Expression narrowing(Id n,Expression ty,Location loc){ // (`n=n coerce ty`: the reversals of earlier statements expect the type before a statement whose merge widens it, e.g., `!ℕ` for `j` in `if c { j-=1; }`)
	auto lhs=new Identifier(n),var=new Identifier(n);
	lhs.loc=var.loc=loc;
	auto cv=mk!TypeAnnotationExp(loc,var,ty.copy(),TypeAnnotationType.coercion);
	auto r=mk!AssignExp(loc,lhs,cv);
	return r;
}
private bool closed(Expression ty){ foreach(id;freeIdentifiers(ty)) return false; return true; }
private Declaration mergedVersion(CompoundExp[] blocks,Id n){ // (the version after an `if` statement or a loop, which merges those of the branches or iterations)
	foreach(b;blocks) if(b&&b.blscope_){
		foreach(d;b.blscope_.splitVars) if(d.getId==n&&d.mergedInto) return d.mergedInto;
		foreach(d;b.blscope_.mergedVars) if(d.getId==n&&d.mergedInto) return d.mergedInto;
	}
	return null;
}
private Expression typeBefore(CompoundExp[] blocks,Id n){ // (of the version before an `if` statement or a loop, which the branches or iterations split)
	foreach(b;blocks) if(b&&b.blscope_) foreach(d;b.blscope_.splitVars) if(d.getId==n&&d.splitFrom) return typeForDecl(d.splitFrom);
	return null;
}
Expression[] branchNarrowings(IteExp ite,CompoundExp b,Id[] names,Id[] given){ // (to the types of the versions that a branch merges, at the start of its reversal)
	Expression[] r;
	Expression forgottenType(CompoundExp c,Id n){ // (of the version that a branch forgets, also at its last use before later statements, e.g., in the body of a `with` statement)
		if(!c) return null;
		foreach_reverse(s;flatten(c.s)){ // (also the forgets that the analysis adds to statements, e.g., `[k-=1, forget(k)]`)
			if(auto fe=cast(ForgetExp)s){
				if(fe.val) continue;
				foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(nameOf(id)==n) return id.type;
			}else if(auto we=cast(WithExp)s){ if(auto ty=forgottenType(we.bdy,n)) return ty; }
			else if(auto ite=cast(IteExp)s){ // (both branches of a nested conditional forget it, e.g., `k` for `if j==0 { k+=j; }` at its last use)
				Expression branch(CompoundExp c){ // (a branch that does not change it forgets the version before the conditional at the merge, e.g., the empty `else` above)
					if(auto ty=forgottenType(c,n)) return ty;
					return !c||!changedNames(c).canFind(n)?typeBefore([ite.then,ite.othw],n):null;
				}
				auto t=branch(ite.then),o=branch(ite.othw);
				if(t&&o) if(auto ty=joinTypes(t,o)) return ty;
			}
			if(definedNames(s).canFind(n)) break;
		}
		return null;
	}
	if(b.blscope_) foreach(n;names){
		auto m=mergedVersion([ite.then,ite.othw],n);
		if(!m){ // (both branches forget it, but the reversal receives the version after the classical part of the statement, which merges them, see `projected`, e.g., `j` for `if j==0 { j+=1; xs[j]:=H(xs[j]); } else { j-=2; }` at the last use of `j`)
			if(!given.canFind(n)) continue;
			if(definedWithin(b).canFind(n)) continue; // (not where the branch defines it again, also in the body of a `with` statement, whose reversal recomputes the new versions: the classical part of the statement, whose versions nothing reads, need not recompute them, and then the reversal of the branch receives the version before the statement, e.g., `v` for `if c { with { … } do { xs[u]:=X(xs[u]); forget(v); v:=0; } } else { v+=1; }` at the last use of `v`)
			auto ty=forgottenType(b,n),other=forgottenType(b is ite.then?ite.othw:ite.then,n);
			if(!other&&!(b is ite.then?ite.othw:ite.then)) other=typeBefore([ite.then,ite.othw],n);
			if(!ty||!other) continue;
			auto merged=joinTypes(ty,other);
			if(merged&&closed(ty)&&ty!=merged) r~=narrowing(n,ty,b.loc);
			continue;
		}
		auto from=m.mergedFrom.find!(d=>d.scope_&&d.scope_.isNestedIn(b.blscope_));
		auto ty=from.empty?typeBefore([ite.then,ite.othw],n):typeForDecl(from.front),merged=typeForDecl(m);
		if(ty&&merged&&closed(ty)&&ty!=merged) r~=narrowing(n,ty,b.loc);
	}
	return r;
}
Expression[] statementNarrowings(Expression s,Id[] names){ // (to the types before a loop or an `if` statement without `else`, after its reversal)
	if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) s=ce.loweredFrom;
	CompoundExp b;
	if(auto ite=cast(IteExp)s){ if(!ite.othw) b=ite.then; }
	else if(auto fe=cast(ForExp)s) b=fe.bdy;
	else if(auto re=cast(RepeatExp)s) b=re.bdy;
	Expression[] r;
	if(b) foreach(n;names){
		auto before=typeBefore([b],n),m=mergedVersion([b],n);
		auto after=m?typeForDecl(m):null;
		if(before&&after&&closed(before)&&before!=after) r~=narrowing(n,before,s.loc);
	}
	return r;
}
}

static if(language==silq)
bool readsOld(Expression s){ // (statements whose reversals can read copies of the versions of variables before them, see `NeedOld`)
	if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) return readsOld(ce.loweredFrom);
	if(cast(IteExp)s||cast(RepeatExp)s) return true;
	if(auto fe=cast(ForExp)s) return !!fe.aggr.isRange();
	auto de=cast(DefineExp)s;
	return de&&cast(LetExp)unwrap(de.e2);
}

static if(language==silq){
Identifier[] identifiersOf(Declaration[] decls,Location loc){ // (of the quantum variables in `decls`, e.g., that a block forgets at its end)
	Identifier[] r;
	foreach(d;decls){
		if(!d.isLinear()||!d.name) continue;
		auto id=mk!Identifier(loc,d.name.id);
		id.meaning=d;
		id.type=typeForDecl(d);
		if(!id.type) continue;
		id.constLookup=false;
		id.setSemCompleted();
		r~=id;
	}
	return r;
}
ForgetExp makeForget(Expression var,Expression val,Location loc){
	auto fe=mk!ForgetExp(loc,var,val);
	fe.type=unit;
	fe.setSemCompleted();
	return fe;
}
}
Expression[] forgottenVariables(ForgetExp fe){
	if(auto tpl=cast(TupleExp)unwrap(fe.var)) return tpl.e;
	return [fe.var];
}
static if(language==silq){
Expression[] uncomputed(Expression s){ // (with explicit forgets for the quantum variables that a forget without value forgets, see `resolveForgets`)
	if(auto fe=cast(ForgetExp)s) if(fe.uncomputation.length){
		if(!fe.outerUncomputation.length) return fe.uncomputation;
		auto recomputed=recomputedBefore(fe); // (recomputed before the enclosing statement)
		Expression[] r;
		foreach(u;fe.uncomputation){
			auto ufe=cast(ForgetExp)u;
			auto vars=forgottenVariables(ufe).filter!(v=>!(cast(Identifier)unwrap(v)&&recomputed.canFind(nameOf(cast(Identifier)unwrap(v))))).array;
			if(vars.length) r~=vars.length<forgottenVariables(ufe).length?makeForget(tupleOf(vars,ufe.loc),ufe.val,ufe.loc):ufe;
		}
		if(!r.length) r=[makeForget(tupleOf([],fe.loc),null,fe.loc)]; // (of nothing, which the reversal ignores)
		return r;
	}
	Expression[] after; // (forgets after the statement, which the reversal recomputes before the reversed statement)
	if(auto we=cast(WithExp)s) after~=we.uncomputation; // (the reversal of the statement derives the inverse of the transformation again)
	if(auto ite=cast(IteExp)s) after~=ite.uncomputation;
	foreach(fe;embeddedForgets(s)) if(fe.outerUncomputation.length&&fe.outerStatement is s){ after~=fe.outerUncomputation; break; }
	return [s]~after;
}
private Id[] recomputedBefore(ForgetExp fe){ // (the variables that a forget within a part of a statement that the reversal evaluates again forgets and that the reversal recomputes before the statement, see `embeddedForgets`, or before an enclosing conditional)
	Id[] r;
	foreach(u;fe.outerUncomputation) foreach(v;forgottenVariables(cast(ForgetExp)u)) if(auto id=cast(Identifier)unwrap(v)) r~=nameOf(id);
	return r~fe.outerHoisted;
}
private void reevaluatedParts(Expression e,ref Expression[] parts){ // (of the right-hand side of a definition: the parts that its reversal evaluates again, e.g., the `const` arguments of a reversed call, see `lowerDefine`)
	e=unwrap(e);
	if(cast(Identifier)e||cast(LiteralExp)e) return;
	if(auto tpl=cast(TupleExp)e){ foreach(x;tpl.e) reevaluatedParts(x,parts); return; }
	if(auto vec=cast(VectorExp)e){ foreach(x;vec.e) reevaluatedParts(x,parts); return; }
	if(auto le=cast(LetExp)e){ // (its statements are reversed as statements, see `lowerLetDefine`)
		if(auto fwd=le.isForward(true)) reevaluatedParts(fwd,parts);
		else reevaluatedParts(le.e,parts);
		return;
	}
	if(auto ite=cast(IteExp)e){
		parts~=ite.cond;
		foreach(b;[ite.then,ite.othw]) if(b&&b.s.length==1) reevaluatedParts(b.s[0],parts);
		return;
	}
	if(auto ce=cast(CallExp)e){
		if(auto prim=isPrimitiveCall(ce)){
			if(util.among(prim,"H","X","Y","Z")) reevaluatedParts(ce.arg,parts);
			else parts~=ce.arg;
			return;
		}
		if(auto ft=cast(FunTy)ce.e.type) if(!ft.isSquare&&ft.isConstForReverse.length){
			auto tpl=cast(TupleExp)unwrap(ce.arg);
			if(tpl&&tpl.length==ft.isConstForReverse.length){
				foreach(i,a;tpl.e){
					if(ft.isConstForReverse[i]) parts~=a;
					else reevaluatedParts(a,parts);
				}
				return;
			}
			if(ft.isConstForReverse.all) parts~=ce.arg;
			else if(!ft.isConstForReverse.any) reevaluatedParts(ce.arg,parts);
			else parts~=ce.arg;
			return;
		}
	}
	parts~=e; // (e.g., `a⊕b`, which the reversal forgets with that value)
}
static if(language==silq)
LetExp blockUpdate(Expression e){ // (the `let` expression on the right-hand side of an update whose reversal reverses its block around the update, as for a definition, see `lowerLetDefine`: the evaluation of a copy would read variables that the update consumes, e.g., `t` in `y⊕=(let{ a:=t; } in a⊕x);`)
	if(!cast(BitXorAssignExp)e&&!cast(XorAssignExp)e) return null;
	auto le=cast(LetExp)unwrap((cast(ABinaryExp)e).e2);
	if(!le||le.isForward(true)||!le.s.isSemCompleted()) return null;
	bool consumes=false;
	le.freeVarsImpl((Identifier id){ if(id.moved||!id.constLookup&&!id.implicitDup&&id.type&&!id.type.isClassical()) consumes=true; return 0; });
	return consumes?le:null;
}
ForgetExp[] embeddedForgets(Expression s){ // (the forgets without value within the parts of a statement that its reversal evaluates again, e.g., in a `let` expression on the right-hand side of `x⊕=…`: for the variables of enclosing blocks that they forget, the reversal evaluates the parts without forgetting them, see `reevaluationCopy`, and recomputes them before)
	Expression[] parts;
	if(auto be=isOpAssignExp(s)){
		LetExp le=null;
		static if(language==silq) le=blockUpdate(s);
		if(le){ parts=[be.e1]; reevaluatedParts(le,parts); } // (the reversal of its block recomputes the forgets of the block, see `lowerLetDefine`)
		else parts=[be.e1,be.e2];
	}
	else if(auto ae=cast(AssertExp)s) parts=[ae.e];
	else if(auto fe=cast(ForgetExp)s){ if(fe.val) parts=[fe.val]; }
	else if(auto ite=cast(IteExp)s) parts=[ite.cond];
	else if(auto de=cast(DefineExp)s){ if(!de.isSwap) reevaluatedParts(de.e2,parts); }
	ForgetExp[] r;
	foreach(p;parts) foreach(x;p.subexpressions) if(auto fe=cast(ForgetExp)x) if(!fe.val) r~=fe;
	return r;
}
Expression reevaluationCopy(Expression e,Expression delegate(Expression) replacement=null,Id[] kept=null){ // (of a part of a statement that the reversal evaluates again, without the forgets of the variables that it recomputes before the statement, see `embeddedForgets`, and of `kept`; `replacement`: of subexpressions)
	Expression.CopyArgs cargs;
	cargs.reinferArguments=(Expression arguments)=>onlyTypes(arguments);
	cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
		if(replacement) if(auto r=replacement(x)) return r;
		auto fe=cast(ForgetExp)x;
		if(!fe||fe.val) return null;
		auto recomputed=(fe.outerUncomputation.length?recomputedBefore(fe):[])~kept;
		bool isRecomputed(Expression v){ return cast(Identifier)unwrap(v)&&recomputed.canFind(nameOf(cast(Identifier)unwrap(v))); }
		if(!fe.outerUncomputation.length&&!forgottenVariables(fe).any!isRecomputed) return null;
		auto vars=forgottenVariables(fe).filter!(v=>!isRecomputed(v)).map!(v=>v.copy(args)).array;
		Expression var;
		if(vars.length==1) var=vars[0];
		else{
			var=new TupleExp(vars); // (of nothing if none remains)
			var.loc=fe.var.loc;
		}
		auto r=mk!ForgetExp(fe.loc,var,null);
		r.erpId=fe.erpId;
		return cast(Expression)r;
	};
	return e.copy(cargs);
}
static if(language==silq)
LetExp continuedLet(LetExp le){ // (a forward `let` expression with statements as the result, also with type annotations, whose statements continue those of `le`, see `lowerLetDefine`)
	auto inner=le.e;
	for(auto tae=cast(TypeAnnotationExp)inner;tae;tae=cast(TypeAnnotationExp)inner) inner=tae.e;
	auto fle=cast(LetExp)inner;
	return fle&&fle.isForward(true)&&fle.s.s.length>1?fle:null;
}
static if(language==silq)
Identifier[] resultForgets(LetExp le){ // (the quantum variables of the block of a `let` expression that the part of its result that the reversal of an update evaluates again forgets, e.g., at their last uses, and does not change otherwise, e.g., `a` for `y⊕=(let{ a:=t; } in (let{ b:=dup(a); } in b))`: the reversal recomputes them before the update, see `lowerLetDefine`)
	auto cle=continuedLet(le);
	Id[] local,changed;
	foreach(s;chain(le.s.s,cle?cle.s.s:[])) local~=definedNames(s);
	Identifier[] r;
	void add(Identifier id){ if(id.type&&!id.type.isClassical()&&local.canFind(nameOf(id))&&!r.any!(o=>nameOf(o)==nameOf(id))) r~=id; }
	foreach(x;(cle?cle.e:le.e).subexpressions){
		if(auto fe=cast(ForgetExp)x){ if(!fe.val) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) add(id); }
		else if(auto ce=cast(CompoundExp)x){ if(ce.blscope_) foreach(id;identifiersOf(ce.blscope_.forgottenVarsOnEntry~ce.blscope_.forgottenVars,ce.loc)) add(id); }
		else if(cast(DefineExp)x) changed~=definedNames(x);
		else if(auto be=isOpAssignExp(x)) if(auto id=cast(Identifier)unwrap(be.e1)) changed~=nameOf(id);
	}
	return r.filter!(id=>!changed.canFind(nameOf(id))).array;
}
Identifier[] outerForgets(WithExp we){ // (the quantum variables of enclosing blocks that the inverse of the transformation forgets, e.g., at their last uses, also in nested blocks)
	if(!we.itrans) return [];
	Id[] local,read;
	foreach(x;we.trans.subexpressions){
		if(cast(DefineExp)x) local~=definedNames(x);
		else if(auto fd=cast(FunctionDef)x){ if(fd.name) local~=fd.name.id; } // (e.g., `p` for `with { def p()⇒dup(q); r:=p(); } do { … }`, which the inverse forgets)
		if(auto id=cast(Identifier)x) read~=nameOf(id);
	}
	foreach(x;we.itrans.subexpressions) if(cast(DefineExp)x) foreach(n;definedNames(x)) if(!read.canFind(n)||local.canFind(n)) local~=n; // (not a variable of an enclosing block that the transformation consumes and the inverse restores, e.g., `t` for `with { s:=t; } do { … }`, which the inverse forgets at its last use)
	Identifier[] r;
	void add(Identifier id){ if(id.type&&!id.type.isClassical()&&!local.canFind(nameOf(id))&&!r.any!(o=>nameOf(o)==nameOf(id))) r~=id; }
	Identifier[] defining,selfMoved; // (`selfMoved`: moved into their own new versions, which the inverse restores, not forgotten)
	foreach(x;we.itrans.subexpressions){
		if(auto de=cast(DefineExp)x){
			defining~=definedIdentifiers(x);
			foreach(y;de.e1.subexpressions) if(auto id=cast(Identifier)y) defining~=id; // (also the arguments that a reversed call defines, e.g., `x` for `flip(x):=t`, the inverse of `with { t:=flip(x); } do { … }`)
			auto dn=definedNames(de);
			foreach(y;de.e2.subexpressions) if(auto id=cast(Identifier)y) if(dn.canFind(nameOf(id))) selfMoved~=id; // (e.g., `φ` in `φ~t:=φ`, the inverse of `with { φ~=[x]; } do { … }`)
		}else if(auto ae=cast(AAssignExp)x) foreach(y;ae.e1.subexpressions) if(auto id=cast(Identifier)y) selfMoved~=id; // (updated in place, e.g., `φ` in `φ~←[x]` in the inverse of a `with` statement whose transformation has such a `with` statement)
	}
	foreach(x;we.itrans.subexpressions){
		if(auto fe=cast(ForgetExp)x){ if(!fe.val) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) add(id); }
		else if(auto ce=cast(CompoundExp)x){ if(ce.blscope_) foreach(id;identifiersOf(ce.blscope_.forgottenVarsOnEntry~ce.blscope_.forgottenVars,ce.loc)) add(id); }
		else if(auto id=cast(Identifier)x) if(cast(VarDecl)id.meaning&&!id.constLookup&&!id.implicitDup&&!defining.any!(d=>d is id)&&!selfMoved.any!(d=>d is id)) add(id); // (also one that it consumes at its last use, e.g., `t` in the value of `forget(w=let{ s:=t; } in s⊕1)` for `with { w:=let{ s:=t; } in s⊕1; } do { … }`)
	}
	return r;
}
Expression[] uncomputationOf(Expression[] uncomputation,Declaration[] decls,Location loc){ // (`uncomputation`, unless the block was not resolved: then, a forget that the reversal rejects)
	if(uncomputation.length) return uncomputation;
	auto ids=identifiersOf(decls,loc);
	if(!ids.length) return [];
	return [makeForget(tupleOf(cast(Expression[])ids,loc),null,loc)];
}
Expression tupleOf(Expression[] es,Location loc){
	if(es.length==1) return es[0];
	auto tpl=mk!TupleExp(loc,es);
	if(es.all!(e=>!!e.type)){
		tpl.type=tupleTy(es.map!(e=>e.type).array);
		tpl.setSemCompleted();
	}else tpl.setSemForceError();
	return tpl;
}

private Expression[] flatten(Expression[] s){ // (as `mergeCompound`, without changing nested blocks)
	Expression[] r;
	foreach(e;s){
		if(auto ce=cast(CompoundExp)e) if(!ce.blscope_&&!ce.loweredFrom){ r~=flatten(ce.s); continue; }
		if(auto ce=cast(CommaExp)e){ r~=flatten([ce.e1,ce.e2]); continue; }
		r~=e;
	}
	return r;
}
private Expression[] components(Expression[] s){ // (with the definitions of the components of tuple definitions, for the slices, see `componentDefinitions`)
	Expression[] r;
	foreach(e;s){
		if(auto de=cast(DefineExp)e) if(auto components=componentDefinitions(de)){ r~=components; continue; }
		r~=e;
	}
	return r;
}
private Expression[] componentDefinitions(DefineExp de){ // (of a definition of variables by a tuple of values that do not mention them, e.g., `t₂:=y` in `(t₁,t₂):=(x⊕1,y)`, whose recomputation does not need `x`; otherwise `null`)
	if(de.isSwap||!de.isSemCompleted()) return null;
	auto lt=cast(TupleExp)unwrap(de.e1),rt=cast(TupleExp)unwrap(de.e2);
	if(!lt||!rt||lt.length!=rt.length||lt.length<2) return null;
	auto ids=lt.e.map!(x=>cast(Identifier)unwrap(x)).array;
	if(ids.any!(id=>!id||!id.meaning)) return null;
	foreach(x;rt.e) if(ids.any!(id=>mentions(x,nameOf(id)))) return null;
	Expression[] r;
	foreach(i;0..lt.length){
		auto c=mk!DefineExp(de.loc,lt.e[i],rt.e[i]);
		c.type=unit;
		c.setSemCompleted();
		r~=c;
	}
	return r;
}
private struct ForgetFrame{ // (statements that precede a forget in the function whose reversal recomputes its variables, see `resolveForgets`)
	Expression[] statements; // (in the block of the forget, or before the statement that contains that block)
	ForgetFrame* parent;
	Expression loop; // (whose body the block is: also its earlier iterations precede the forget)
	Expression[] earlier; // (the parts of the statement before the part of the forget: their changes are between the statements and the forget, e.g., the forget of `f` in `f(c)` for the forget of `h` in `(t,u):=(f(c),h(c));` after `def h(const z:𝔹)qfree⇒z&f(c);`)
}
private struct Slice{ // (of the statements before a forget, which recompute the value of a variable, see `ForgetResolution.value`)
	Id[] needed; // (variables whose versions after the current statement the recomputation needs)
	Id[] changed; // (variables that change between the current statement and the forget)
	Expression[] replay; // (the statements that the recomputation evaluates again, on copies of the variables that they write, last first)
}
private struct StatementNames{
	Id[] reads; // (of the versions of variables before the statement)
	Id[] defines; // (for later statements)
	Id[] writes; // (the variables whose versions it changes: that it defines, updates, consumes or forgets)
}
private bool mentions(Expression e,Id name){
	bool r=false;
	walkIdentifiers(e,(Identifier id){ if(nameOf(id)==name) r=true; });
	return r;
}
static if(language==silq){
private bool isClosureValue(Expression e){ // (a lambda or a local function, e.g., the value of the forget that reverses `def g(const z:𝔹)qfree⇒z&t;`)
	e=unwrap(e);
	if(cast(LambdaExp)e) return true;
	auto le=cast(LetExp)e;
	if(!le||!le.s||!le.s.s.length) return false;
	auto id=cast(Identifier)unwrap(le.e);
	return id&&le.s.s.all!(s=>!!cast(FunctionDef)s)&&le.s.s.any!((s){ auto fd=cast(FunctionDef)s; return fd.name&&fd.name.id==id.id; });
}
private void sinkClosureForgets(ref Expression[] ss){ // (a closure that each branch of a conditional defines again and that a forget after the conditional consumes is forgotten at the end of each branch instead, with the temporaries that the forget reads, as the merge cannot promote it to quantum under a quantum condition, e.g., `g` of `def g(const z:𝔹)qfree⇒z&t;` before `if c { s:=g(c); y⊕=c; }`, which the reversal recomputes in both branches, after the reversal of `y⊕=c` in the first one)
	foreach(s;ss) if(auto ite=cast(IteExp)s){
		sinkClosureForgets(ite.then.s);
		if(ite.othw) sinkClosureForgets(ite.othw.s);
	}
	static Id[] definedIn(Expression[] b){ // (at the top level of a branch, also within its blocks without scopes)
		Id[] r;
		foreach(s;b){
			if(auto ce=cast(CompoundExp)s) if(!ce.blscope_) r~=definedIn(ce.s);
			if(auto de=cast(DefineExp)s) if(auto id=cast(Identifier)unwrap(de.e1)) r~=nameOf(id);
		}
		return r;
	}
	for(size_t i=0;i<ss.length;i++){
		auto ite=cast(IteExp)ss[i];
		if(!ite||!ite.othw) continue;
		auto inOthw=definedIn(ite.othw.s);
		foreach(g;definedIn(ite.then.s)){
			if(!inOthw.canFind(g)) continue;
			size_t j=i+1; // (the first statement after the conditional that mentions `g`)
			while(j<ss.length&&!mentions(ss[j],g)) j++;
			if(j==ss.length) continue;
			auto fe=cast(ForgetExp)ss[j];
			auto fid=fe?cast(Identifier)unwrap(fe.var):null;
			if(!fid||nameOf(fid)!=g||!fe.val||!isClosureValue(fe.val)) continue;
			Id[] temporaries; // (defined by the statements before the forget, which only define temporaries that the statements after it forget)
			bool ok=true;
			foreach(t;ss[i+1..j]){
				auto de=cast(DefineExp)t;
				auto id=de?cast(Identifier)unwrap(de.e1):null;
				if(!id){ ok=false; break; }
				temporaries~=nameOf(id);
			}
			if(!ok) continue;
			size_t k=j+1;
			for(;temporaries.length&&k<ss.length;k++){ // (forgets of them, or reversed calls that consume them, e.g., `dup(y):=t;`)
				Identifier[] vars;
				if(auto tfe=cast(ForgetExp)ss[k]) vars=forgottenVariables(tfe).map!(v=>cast(Identifier)unwrap(v)).array;
				else if(auto de=cast(DefineExp)ss[k]) if(cast(CallExp)unwrap(de.e1)) if(auto id=cast(Identifier)unwrap(de.e2)) vars=[id];
				if(!vars.length||vars.any!(v=>!v||!temporaries.canFind(nameOf(v)))) break;
				temporaries=temporaries.filter!(t=>!vars.any!(v=>nameOf(v)==t)).array;
			}
			if(temporaries.length) continue;
			auto segment=ss[i+1..k];
			Expression.CopyArgs args;
			ite.then.s~=segment.map!(x=>x.copy(args)).array;
			ite.othw.s~=segment.map!(x=>x.copy(args)).array;
			ss=ss[0..i+1]~ss[k..$];
			break;
		}
	}
}
}
private struct ForgetResolution{ // (the reversal of a function recomputes the quantum variables that it forgets with values that it computes from the variables that are available there, see `ForgetExp.uncomputation`)
	IdMapSX!(Expression,StatementNames) cache;
	StatementNames names(Expression s){
		if(auto r=cache.getPtr(s)) return *r;
		StatementNames r;
		void add(ref Id[] a,Id n){ if(n!=Id()&&!a.canFind(n)) a~=n; }
		if(auto fd=cast(FunctionDef)s){ // (a local function, whose value has copies of the values that it captures)
			if(fd.name) r.defines=r.writes=[fd.name.id];
			foreach(d;fd.capturedDecls) if(d.name&&!d.isToplevelDeclaration()) add(r.reads,d.name.id);
			return cache[s]=r;
		}
		static if(language==silq){
			SetX!Expression aborting; // (the parts of branches that abort on every path next to branches that do not: they change nothing for the code after the statement, e.g., not `x` for `if c { (x,y):=(y,x); assert(false); } else { t:=dup(y); }`)
			foreach(x;s.subexpressions) if(auto ite=cast(IteExp)x) if(auto reaching=branchReachingEnd(ite)) foreach(y;(reaching is ite.then?ite.othw:ite.then).subexpressions) aborting.insert(y);
			bool changes(Expression x){ return x !in aborting; }
		}else bool changes(Expression x){ return true; }
		auto local=declaredWithin(s);
		bool isLocal(Declaration d){ return isVersionOf(d,local); }
		void base(Expression e){
			e=unwrap(e);
			if(auto sl=cast(SliceExp)e) e=unwrap(sl.e);
			while(auto idx=cast(IndexExp)e) e=unwrap(idx.e);
			if(auto id=cast(Identifier)e) if(!id.meaning||!isLocal(id.meaning)) add(r.writes,nameOf(id));
		}
		void lhs(Expression e){ // (components of the left-hand side of a definition, e.g., of a swap `(a[0],a[1]):=(a[1],a[0])`, or slices)
			e=unwrap(e);
			if(auto tpl=cast(TupleExp)e) foreach(y;tpl.e) lhs(y);
			else if(auto vec=cast(VectorExp)e) foreach(y;vec.e) lhs(y);
			else if(auto ce=cast(CatExp)e){ lhs(ce.e1); lhs(ce.e2); }
			else if(cast(IndexExp)e||cast(SliceExp)e) base(e);
		}
		Identifier[] restored; // (moves by the transformations of `with` statements of variables that their inverses restore, where the bodies do not change what the transformations define, e.g., `t` for `with { s:=t; } do { x⊕=s; }`: the statement does not change them, unless the inverse forgets them, see `outerForgets`)
		foreach(x;s.subexpressions) if(auto we=cast(WithExp)x) if(we.itrans){
			auto defs=definedWithin(we.trans);
			if(names(we.bdy).writes.any!(m=>defs.canFind(m))) continue;
			Id[] back;
			foreach(y;we.itrans.subexpressions) if(cast(DefineExp)y) back~=definedNames(y);
			auto forgotten=outerForgets(we).map!(id=>nameOf(id)).array;
			foreach(y;we.trans.subexpressions) if(auto id=cast(Identifier)y) if(back.canFind(nameOf(id))&&!forgotten.canFind(nameOf(id))&&!defs.canFind(nameOf(id))) restored~=id;
		}
		foreach(x;s.subexpressions){
			if(auto id=cast(Identifier)x){
				if(!id.meaning||id.meaning.isToplevelDeclaration()||isLocal(id.meaning)) continue;
				add(r.reads,nameOf(id));
				if((!id.constLookup&&!id.implicitDup||id.byRef)&&!restored.any!(o=>o is id)&&changes(id)) add(r.writes,nameOf(id));
			}else if(!changes(x)) continue;
			else if(auto de=cast(DefineExp)x) lhs(de.e1);
			else if(auto ae=isOpAssignExp(x)) base(ae.e1);
			else if(auto ce=cast(CompoundExp)x){
				if(ce.blscope_) foreach(d;chain(ce.blscope_.forgottenVarsOnEntry,ce.blscope_.forgottenVars)) if(d.name&&!isLocal(d)) add(r.writes,d.name.id);
			}else if(auto we=cast(WithExp)x) foreach(id;outerForgets(we)) if(!id.meaning||!isLocal(id.meaning)) add(r.writes,nameOf(id));
		}
		r.defines=definedNames(s);
		foreach(n;r.defines) add(r.writes,n);
		return cache[s]=r;
	}
	static bool replayable(Expression s){ // (whether the recomputation can evaluate a statement again, on copies of the variables that it writes)
		if(auto fd=cast(FunctionDef)s) return fd.name&&fd.ftype&&fd.ftype.captureAnnotation<=CaptureAnnotation.const_;
		if(!hasOnlyQfreeCalls(s)) return false;
		foreach(x;s.subexpressions) if(cast(ReturnExp)x||cast(FunctionDef)x||cast(DoWhileExp)x) return false;
		return true;
	}
	MapSX!(Id,Id) current; // (during `value`: the copies of the needed versions of variables that the recomputation defines)
	Id[] bound; // (during `value`: the variables of the enclosing loops that the recomputation evaluates again)
	Expression renamedCopy(Expression e,Id[] renamed){
		MapSX!(Id,Id) renames;
		foreach(m;renamed){
			if(m !in current) current[m]=freshName();
			renames[m]=current[m];
		}
		auto c=e.copy();
		walkIdentifiers(c,(Identifier id){ if(auto p=renames.getPtr(id.id)) id.id=*p; },true);
		return c;
	}
	void add(ref Id[] a,Id[] names){ foreach(n;names) if(!a.canFind(n)) a~=n; }
	bool sliceStatements(Expression[] ss,ref Slice sl){ // (adds the statements that write the needed variables to the recomputation, last first; `false` if it cannot evaluate one of them again)
		foreach_reverse(s;ss) if(!sliceStatement(s,sl)) return false;
		return true;
	}
	bool sliceStatement(Expression s,ref Slice sl){
		auto n=names(s);
		if(n.writes.any!(w=>sl.needed.canFind(w))){
			bool failed=false;
			if(auto p=project(s,sl,failed)) sl.replay~=p;
			else if(failed||!replayable(s)) return false;
			else{
				auto renamed=n.defines~n.reads.filter!(m=>(n.writes.canFind(m)||sl.changed.canFind(m))&&!n.defines.canFind(m)&&!bound.canFind(m)).array;
				if(auto fd=cast(FunctionDef)s){
					auto id=mk!Identifier(fd.name.loc,fd.name.id);
					auto de=mk!DefineExp(fd.loc,id,functionValue(fd));
					sl.replay~=renamedCopy(de,renamed);
				}else{
					auto c=renamedCopy(s,renamed);
					static if(language==silq) if(auto de=cast(DefineExp)c){ // (a component that a `with` transformation borrows, e.g., `t:=x[0]` of the lowering of a component replacement, for a forget in its body: the recomputation reads a copy, as it does not write it back)
						auto rhs=unwrap(de.e2);
						if((cast(IndexExp)rhs||cast(SliceExp)rhs)&&rhs.byRef){
							rhs.byRef=false;
							rhs.setConstLookup(true);
						}
					}
					sl.replay~=c;
				}
				auto fresh=n.defines.filter!(m=>!n.reads.canFind(m)).array;
				foreach(m;fresh) current.remove(m);
				sl.needed=sl.needed.filter!(m=>!fresh.canFind(m)).array;
				add(sl.needed,renamed.filter!(m=>!fresh.canFind(m)).array);
			}
		}
		add(sl.changed,n.writes.filter!(w=>!bound.canFind(w)).array);
		return true;
	}
	Id[] headerNames(Expression[] headers,Id[] changed){ // (the variables that the condition of an `if` statement or the bounds of a loop read and that change after them)
		Id[] r;
		foreach(h;headers) foreach(x;h.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&changed.canFind(nameOf(id))) add(r,[nameOf(id)]);
		return r;
	}
	Expression project(Expression s,ref Slice sl,ref bool failed){ // (the parts of an `if` statement or a loop that write the needed variables, or `null` for other statements)
		CompoundExp body_(Expression[] replay,Location loc){
			auto r=mk!CompoundExp(loc,replay.retro.array);
			return r;
		}
		auto changed=chain(sl.changed,names(s).writes).array; // (also by the statement, e.g., in the other branch or in later iterations)
		auto end=current.dup; // (the names of the copies after the statement)
		void enter(ref Slice bs,ref MapSX!(Id,Id) inner,Id[] before,ref MapSX!(Id,Id) outer,Location loc){ // (statements at the start of a branch or an iteration that defines a variable again, whose copy before it is needed under another name, or only by the other branch, e.g., `forget(t)` in `t:=dup(w); if x { forget(t); t:=0; }` for the value of `a` after `a:=dup(w); if x { a=0; }`)
			foreach(m;before) if(auto o=outer.getPtr(m)){
				if(!bs.needed.canFind(m)){
					if(auto p=end.getPtr(m)) if(*p==*o) bs.replay~=mk!ForgetExp(loc,mk!Identifier(loc,*o),null);
				}else if(auto p=inner.getPtr(m)) if(*p!=*o) bs.replay~=mk!DefineExp(loc,mk!Identifier(loc,*p),mk!Identifier(loc,*o));
			}
		}
		if(auto ite=cast(IteExp)s){
			Id[] before;
			CompoundExp[2] blocks=[ite.then,ite.othw],branches;
			Slice[2] slices;
			MapSX!(Id,Id)[2] inner; // (the names at the start of each branch)
			foreach(i,b;blocks){
				current=end.dup;
				if(b&&divergesWithoutReturn(b)) continue;
				slices[i]=Slice(sl.needed.dup,chain(sl.changed,b?forgottenNames(b):null).array,null);
				if(b&&!sliceStatements(components(flatten(b.s)),slices[i])){ failed=true; return null; }
				inner[i]=current.dup;
				add(before,slices[i].needed);
			}
			MapSX!(Id,Id) start;
			foreach(m;before) foreach(i;0..2) if(slices[i].needed.canFind(m)) if(auto p=inner[i].getPtr(m)){ // (the copy after the statement, if a path does not change it)
				auto e=end.getPtr(m);
				if(m !in start||e&&*e==*p) start[m]=*p;
			}
			foreach(i,b;blocks) if(b){
				if(divergesWithoutReturn(b)){ // (no run reaches the forget through it, so its recomputation aborts, e.g., for the forget of `u` after `if c { assert(false); } else { u:=dup(x); }`)
					auto no=LiteralExp.makeBoolean(false);
					no.loc=b.loc;
					branches[i]=body_([cast(Expression)mk!AssertExp(b.loc,no)],b.loc);
					continue;
				}
				enter(slices[i],inner[i],before,start,b.loc);
				branches[i]=body_(slices[i].replay,b.loc);
			}
			current=start;
			auto cond=headerNames([ite.cond],changed);
			auto res=mk!IteExp(ite.loc,renamedCopy(ite.cond,cond),branches[0],branches[1]);
			sl.needed=before;
			add(sl.needed,cond);
			return res;
		}
		CompoundExp bdy;
		Slice carriedSlice;
		auto outerBound=bound;
		scope(exit) bound=outerBound;
		if(auto fe=cast(ForExp)s){
			bdy=fe.bdy;
			if(fe.var) bound=chain(outerBound,only(nameOf(fe.var))).array;
		}else if(auto re=cast(RepeatExp)s) bdy=re.bdy;
		else return null;
		auto carried=sl.needed.dup; // (the variables that the recomputation needs at the end of each iteration)
		for(;;){ // (until the ones that it needs at the start of an iteration are among them)
			current=end.dup;
			foreach(m;carried) if(m !in current) current[m]=freshName();
			auto outer=current.dup;
			auto bs=Slice(carried.dup,changed.dup,null);
			if(!sliceStatements(components(flatten(bdy.s)),bs)){ failed=true; return null; }
			if(bs.needed.all!(m=>carried.canFind(m))){
				auto inner=current.dup;
				end=outer; // (also of the variables that only the iterations need)
				enter(bs,inner,carried,outer,bdy.loc);
				current=outer;
				carriedSlice=bs;
				break;
			}
			add(carried,bs.needed);
		}
		auto nbdy=body_(carriedSlice.replay,bdy.loc);
		Expression res;
		Id[] header;
		if(auto fe=cast(ForExp)s){
			header=headerNames(headers(fe),changed);
			auto aggr=fe.aggr.copy(Expression.CopyArgs.init);
			auto r=new ForExp(fe.var?fe.var.copy():null,fe.pattern?fe.pattern.copy():null,aggr,nbdy);
			MapSX!(Id,Id) renames;
			foreach(m;header){
				if(m !in current) current[m]=freshName();
				renames[m]=current[m];
			}
			walkIdentifiers(r,(Identifier id){ if(auto p=renames.getPtr(id.id)) id.id=*p; },true,nbdy);
			res=r;
		}else if(auto re=cast(RepeatExp)s){
			header=headerNames([re.num],changed);
			res=new RepeatExp(renamedCopy(re.num,header),nbdy);
		}
		res.loc=s.loc;
		sl.needed=carried;
		add(sl.needed,header);
		return res;
	}
	Expression value(Identifier var,ForgetFrame* frame,Id[] changed){ // (of `var` at the forget, from the variables that are available there, or `null`; `changed`: variables that change between the statements of `frame` and the forget)
		auto name=nameOf(var);
		current.clear();
		bound=[];
		auto result=freshName();
		current[name]=result;
		auto sl=Slice([name],changed.dup,null);
		for(auto f=frame;f;f=f.parent){
			foreach_reverse(i,s;f.statements){
				if(!sliceStatement(s,sl)) return null;
				if(sl.needed.length) continue;
				if(sl.replay.length==1&&names(s).reads.all!(m=>!sl.changed.canFind(m)||m==name)) if(auto fd=cast(FunctionDef)s) return functionValue(fd); // (a local function whose captures are available)
				if(sl.replay.length==1) if(auto de=cast(DefineExp)s) if(!de.isSwap&&cast(Identifier)unwrap(de.e1)&&de.e2.type&&names(s).reads.all!(m=>!sl.changed.canFind(m)||m==name)){ // (its definition, which only reads variables that are available)
					Expression direct=de.e2;
					if(auto ce=cast(CallExp)direct) if(!ce.isSquare){ // (e.g., `forget(t=x)` for `t:=dup(x)`)
						Expression fun=ce.e;
						if(auto sq=cast(CallExp)fun) if(sq.isSquare) fun=sq.e;
						if(auto id=cast(Identifier)fun) if(isPreludeSymbol(id)=="dup") direct=ce.arg;
					}
					return direct;
				}
				auto bdy=mk!CompoundExp(var.loc,sl.replay.retro.array);
				auto res=mk!Identifier(var.loc,result);
				auto le=mk!LetExp(var.loc,bdy,res);
				le.type=var.type;
				le.analyzed=true;
				return le;
			}
			if(f.loop){ // (the earlier iterations change the variables that the loop writes)
				auto n=names(f.loop);
				if(n.writes.any!(w=>sl.needed.canFind(w))) return null;
				add(sl.changed,n.writes);
			}
			foreach(p;f.earlier){
				auto writes=names(p).writes;
				if(writes.any!(w=>sl.needed.canFind(w))) return null;
				add(sl.changed,writes);
			}
		}
		return null; // (e.g., a version of a parameter that the function consumes)
	}
	Expression[] site(Expression[] vars,ForgetFrame* frame,Id[] changed,Location loc){ // (the explicit forgets of the quantum variables, dependent ones first, and a forget of the others)
		Identifier[] quantum;
		Expression[] rest;
		foreach(v;vars){
			auto id=cast(Identifier)unwrap(v);
			if(id&&id.meaning&&id.type&&!id.type.isClassical()) quantum~=id;
			else rest~=v;
		}
		Expression[] r;
		auto gone=changed.dup;
		while(quantum.length){
			auto values=quantum.map!(v=>value(v,frame,gone)).array;
			size_t k=0;
			foreach(i;0..quantum.length) if(!iota(quantum.length).any!(j=>j!=i&&values[j]&&mentions(values[j],nameOf(quantum[i])))){ k=i; break; }
			if(values[k]) r~=makeForget(quantum[k],values[k],loc);
			else rest~=quantum[k];
			gone~=nameOf(quantum[k]);
			quantum=quantum[0..k]~quantum[k+1..$];
		}
		if(rest.length) r=[cast(Expression)makeForget(tupleOf(rest,loc),null,loc)]~r;
		return r;
	}
	ForgetFrame* block(CompoundExp b,ForgetFrame* parent,Expression loop){ // (returns the frame at its end)
		Expression[] onEntry; // (the variables that it forgets on entry, which change before its statements, e.g., `t` for `forget(s)` in `else { forget(s); }` after `t:=dup(x); s:=dup(t);` if the `then` branch forgets `t`)
		if(b.blscope_){
			auto ids=identifiersOf(b.blscope_.forgottenVarsOnEntry,b.loc);
			if(ids.length) b.entryUncomputation=site(cast(Expression[])ids,new ForgetFrame([],parent,loop),[],b.loc);
			onEntry=cast(Expression[])ids;
		}
		auto end=statements(flatten(b.s),parent,loop,onEntry);
		if(b.blscope_){
			auto ids=identifiersOf(b.blscope_.forgottenVars,b.loc);
			if(ids.length) b.exitUncomputation=site(cast(Expression[])ids,end,[],b.loc);
		}
		return end;
	}
	Expression statement; // (during `statements`: the innermost statement that contains the current expression)
	ForgetFrame* statements(Expression[] stmts,ForgetFrame* parent,Expression loop,Expression[] onEntry=null){ // (returns the frame at their end)
		auto outer=statement;
		scope(exit) statement=outer;
		Expression[] before; // (the statements before the current one, with the definitions of the components of tuple definitions, see `components`)
		foreach(i,s;stmts){
			auto f=new ForgetFrame(before,parent,loop,onEntry);
			before~=components([s]);
			if(auto fe=cast(ForgetExp)s){
				if(!fe.val) fe.uncomputation=site(forgottenVariables(fe),f,[],fe.loc);
				else embedded(s,f);
				continue;
			}
			if(auto ret=cast(ReturnExp)s){
				auto ids=identifiersOf(ret.forgottenVars,ret.loc);
				if(ids.length) ret.uncomputation=site(cast(Expression[])ids,f,names(ret.e).writes,ret.loc); // (after the return value, which may consume variables)
			}
			statement=s;
			expression(s,f);
			embedded(s,f);
		}
		return new ForgetFrame(before,parent,loop,onEntry);
	}
	void embedded(Expression s,ForgetFrame* f){ // (the forgets of variables of enclosing blocks within the parts of a statement that the reversal evaluates again, after the statement, see `embeddedForgets`)
		auto forgets=embeddedForgets(s);
		if(!forgets.length) return;
		auto local=declaredWithin(s);
		Expression[] outer;
		foreach(fe;forgets) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(id.meaning&&!isVersionOf(id.meaning,local)&&id.type&&!id.type.isClassical()&&!outer.any!(o=>nameOf(cast(Identifier)o)==nameOf(id))) outer~=id;
		if(!outer.length) return;
		auto values=site(outer,f,names(s).writes.filter!(w=>!outer.any!(o=>nameOf(cast(Identifier)o)==w)).array,s.loc).filter!(u=>!!(cast(ForgetExp)u).val).array;
		if(!values.length) return;
		foreach(fe;forgets){ // (the outermost statement, e.g., a definition whose reversal evaluates again a `let` expression with statements that forget them)
			fe.outerUncomputation=values;
			fe.outerStatement=s;
			fe.outerHoisted=null;
		}
	}
	void hoist(IteExp ite,ForgetFrame* f){ // (the quantum variables that both branches of an `if` statement or expression with a quantum condition forget, also within nested statements and expressions, e.g., in both branches of a classical `if` statement, and that it does not change otherwise, are recomputed before its reversal, as their definitions under the condition may not be supported, e.g., of closures)
		if(!ite.othw||!ite.cond.type||ite.cond.type.isClassical()) return;
		static struct Site{ Expression[]* uncomputation; Location loc; ForgetExp embedded; } // (where the reversal of a branch recomputes variables that it forgets; `embedded`: a forget within a part that the reversal evaluates again, see `embeddedForgets`)
		Site[] sites;
		Id[] other=names(ite.cond).writes.dup; // (the variables that the branches change other than by forgetting them)
		Identifier[] forgottenIn(CompoundExp b){
			Identifier[] r;
			void forgotten(Identifier id){ if(id.meaning&&id.type&&!id.type.isClassical()&&!r.any!(o=>nameOf(o)==nameOf(id))) r~=id; }
			void base(Expression e){
				e=unwrap(e);
				if(auto sl=cast(SliceExp)e) e=unwrap(sl.e);
				while(auto idx=cast(IndexExp)e) e=unwrap(idx.e);
				if(auto id=cast(Identifier)e) add(other,[nameOf(id)]);
			}
			void lhs(Expression e){
				e=unwrap(e);
				if(auto tpl=cast(TupleExp)e) foreach(y;tpl.e) lhs(y);
				else if(auto vec=cast(VectorExp)e) foreach(y;vec.e) lhs(y);
				else if(auto ce=cast(CatExp)e){ lhs(ce.e1); lhs(ce.e2); }
				else if(cast(IndexExp)e||cast(SliceExp)e) base(e);
			}
			void visit(Expression e){
				if(auto ce=cast(CompoundExp)e){
					if(ce.loweredFrom) return visit(ce.loweredFrom);
					if(ce.blscope_){
						foreach(id;identifiersOf(ce.blscope_.forgottenVarsOnEntry~ce.blscope_.forgottenVars,ce.loc)) forgotten(id);
						sites~=[Site(&ce.entryUncomputation,ce.loc),Site(&ce.exitUncomputation,ce.loc)];
					}
					foreach(x;ce.s) visit(x);
					return;
				}
				if(auto fe=cast(ForgetExp)e) if(!fe.val){
					foreach(v;forgottenVariables(fe)){
						if(auto id=cast(Identifier)unwrap(v)) forgotten(id);
						else visit(v);
					}
					sites~=Site(&fe.uncomputation,fe.loc);
					if(fe.outerUncomputation.length) sites~=Site(&fe.outerUncomputation,fe.loc,fe);
					return;
				}
				if(auto we=cast(WithExp)e){
					add(other,names(we.trans).writes);
					foreach(id;outerForgets(we)) forgotten(id);
					sites~=Site(&we.uncomputation,we.loc);
					visit(we.bdy);
					return;
				}
				if(auto fd=cast(FunctionDef)e){
					if(fd.name) add(other,[fd.name.id]);
					foreach(_,ids;fd.captures) foreach(c;ids) visit(c);
					return;
				}
				if(auto id=cast(Identifier)e){
					if(id.meaning&&!id.meaning.isToplevelDeclaration()&&(!id.constLookup&&!id.implicitDup||id.byRef)) add(other,[nameOf(id)]);
					return;
				}
				if(auto nite=cast(IteExp)e){
					sites~=Site(&nite.uncomputation,nite.loc); // (hoisted out of a nested conditional)
					visit(nite.cond);
					visit(nite.then);
					if(nite.othw) visit(nite.othw);
					return;
				}
				if(auto de=cast(DefineExp)e){
					add(other,definedNames(de));
					lhs(de.e1);
				}
				if(auto ae=isOpAssignExp(e)) base(ae.e1);
				if(auto fe=cast(ForExp)e) if(fe.loopVar&&fe.loopVar.name) add(other,[fe.loopVar.name.id]);
				foreach(x;e.components) visit(x);
			}
			visit(b);
			return r;
		}
		auto inThen=forgottenIn(ite.then),inOthw=forgottenIn(ite.othw);
		Expression[] candidates;
		foreach(id;inThen) if(inOthw.any!(o=>nameOf(o)==nameOf(id))&&!other.canFind(nameOf(id))) candidates~=id;
		if(!candidates.length) return;
		auto changed=names(statement?statement:ite).writes.filter!(w=>!candidates.any!(c=>nameOf(cast(Identifier)c)==w)).array; // (also by the statement that contains an `if` expression)
		auto values=site(candidates,f,changed,ite.loc).filter!(u=>!!(cast(ForgetExp)u).val).array;
		Id hoistedName(Expression u){ return nameOf(cast(Identifier)unwrap((cast(ForgetExp)u).var)); }
		for(bool again=true;again;){ // (not one whose recomputation reads another one that the branches recompute themselves, e.g., `s` for `t:=dup(x); s:=dup(t); if c { forget(s); forget(t); x:=X(x); } else { forget(s); forget(t); }`, as the statement changes `x`)
			again=false;
			auto names_=values.map!hoistedName.array;
			foreach(i,u;values) if(candidates.any!(c=>!names_.canFind(nameOf(cast(Identifier)c))&&mentions((cast(ForgetExp)u).val,nameOf(cast(Identifier)c)))){
				values=values[0..i]~values[i+1..$];
				again=true;
				break;
			}
		}
		if(!values.length) return;
		auto hoisted=values.map!hoistedName.array;
		Id[] exclude(ref Expression[] uncomputation,Location loc){ // (the branches do not recompute them; returns the ones that it removes)
			Id[] removed;
			if(!uncomputation.length) return removed;
			Expression[] r;
			foreach(u;uncomputation){
				auto fe=cast(ForgetExp)u;
				Expression[] vars;
				foreach(v;forgottenVariables(fe)){
					auto id=cast(Identifier)unwrap(v);
					if(id&&hoisted.canFind(nameOf(id))) removed~=nameOf(id);
					else vars~=v;
				}
				if(vars.length) r~=vars.length<forgottenVariables(fe).length?makeForget(tupleOf(vars,fe.loc),fe.val,fe.loc):fe;
			}
			if(!r.length) r=[makeForget(tupleOf([],loc),null,loc)]; // (of nothing, which the reversal ignores)
			uncomputation=r;
			return removed;
		}
		foreach(site_;sites){
			auto removed=exclude(*site_.uncomputation,site_.loc);
			if(site_.embedded) add(site_.embedded.outerHoisted,removed); // (the reversal still evaluates the part again without forgetting them, see `recomputedBefore`)
		}
		ite.uncomputation=values;
	}
	void expression(Expression e,ForgetFrame* f){ // (`f`: the frame of the statement that contains `e`)
		if(cast(FunctionDef)e||cast(LambdaExp)e||cast(DoWhileExp)e) return; // (reversed separately, or not at all)
		if(auto ce=cast(CompoundExp)e){
			if(ce.loweredFrom) return expression(ce.loweredFrom,f);
			block(ce,f,null);
			return;
		}
		if(auto le=cast(LetExp)e){
			if(le.isForward(true)&&le.s.s.length>1){ // (`let{ x:=e; forget(…); } in x`, see `lowerDefine`)
				expression(le.s.s[0],f);
				foreach(j;1..le.s.s.length) if(auto fe=cast(ForgetExp)le.s.s[j]) if(!fe.val) fe.uncomputation=site(forgottenVariables(fe),new ForgetFrame(le.s.s[0..j],f,null),[],fe.loc);
				return;
			}
			auto end=block(le.s,f,null);
			static if(language==silq) if(blockUpdate(statement) is le){
				auto ids=resultForgets(le);
				auto cle=continuedLet(le);
				if(ids.length) le.resultUncomputation=site(cast(Expression[])ids,cle?new ForgetFrame(cle.s.s,end,null):end,[],le.loc);
			}
			expression(le.e,end);
			return;
		}
		ForgetFrame* after(Expression[] earlier){ return earlier.length?new ForgetFrame([],f,null,earlier):f; }
		if(auto ite=cast(IteExp)e){
			expression(ite.cond,f);
			auto g=after([ite.cond]);
			block(ite.then,g,null);
			if(ite.othw) block(ite.othw,g,null);
			hoist(ite,f);
			return;
		}
		if(auto fe=cast(ForExp)e){ block(fe.bdy,f,fe); return; }
		if(auto we=cast(WhileExp)e){ block(we.bdy,f,we); return; }
		if(auto re=cast(RepeatExp)e){ block(re.bdy,f,re); return; }
		if(auto we=cast(WithExp)e){
			block(we.bdy,block(we.trans,f,null),null);
			auto outer=outerForgets(we);
			if(outer.length) we.uncomputation=site(cast(Expression[])outer,f,chain(names(we.trans).writes,names(we.bdy).writes).array,we.loc); // (after the statement)
			return;
		}
		bool ordered=!cast(DefineExp)e&&!cast(AssignExp)e&&!isOpAssignExp(e); // (the left-hand side of a definition or an update is written after the right-hand side)
		Expression[] earlier;
		foreach(x;e.components){
			expression(x,after(earlier));
			if(ordered) earlier~=x;
		}
	}
}
void resolveForgets(CompoundExp body_){ // (see `ForgetExp.uncomputation`)
	ForgetResolution r;
	r.statements(flatten(body_.s),null,null);
}
}else static if(language==psi){
Expression reevaluationCopy(Expression e,Expression delegate(Expression) replacement=null){ // (PSI has no implicit uncomputations to discard when it evaluates a copy; `replacement`: of subexpressions)
	Expression.CopyArgs cargs;
	if(replacement) cargs.mapExp=(Expression x,ref Expression.CopyArgs args)=>replacement(x);
	return e.copy(cargs);
}
}
static if(language==silq) private CompoundExp branchReachingEnd(IteExp ite){ // (the only branch from which runs reach the code after the conditional, as the other one aborts on every path)
	if(!ite.othw) return null;
	if(divergesWithoutReturn(ite.then)&&!divergesWithoutReturn(ite.othw)) return ite.othw;
	if(divergesWithoutReturn(ite.othw)&&!divergesWithoutReturn(ite.then)) return ite.then;
	return null;
}
static if(language==silq) private T mergedPaths(T)(IteExp ite,T then,T othw,T merged){ // (the state after a conditional from those after its branches and the one after both, if no branch aborts on every path)
	auto reaching=branchReachingEnd(ite);
	return !reaching?merged:reaching is ite.then?then:othw;
}
static if(language==silq) private bool divergesWithoutReturn(Expression s){ // (on every path, e.g., by `assert(false)`, by a call of a function whose return type is `⊥`, or as a conditional whose branches abort; not by a `return`, which the reversal does not support before the end of the function)
	return definitelyReturns(s)&&!s.subexpressions.any!(x=>!!cast(ReturnExp)x); // (also before its analysis, e.g., `if n<2 { j:=dup(n); } else { assert(false); }` for the classical part of a conditional, see `projection`)
}
private enum headerChangeError="reversal of `if` statement or loop that changes a variable of its condition or range not supported yet";
static if(language==silq) private IdMapX!(Expression,AssignExp) updatedAs; // (the assignments `w=(w-c) coerce τ` that `ExpandedWiths` replaces by `w-=c`, whose recomputations keep the type)
static if(language==silq)
private Id[] forgottenUnchecked(Expression s){ // (the classical variables of which a statement forgets a version without its value, also at the end of a nested block: its reversal does not restore them)
	Id[] r;
	foreach(x;s.subexpressions){
		if(auto fe=cast(ForgetExp)x) if(!fe.val) foreach(v;forgottenVariables(fe)) if(v.type&&v.type.isClassical()) if(auto id=cast(Identifier)unwrap(v)) r~=nameOf(id);
		if(auto ce=cast(CompoundExp)x) if(ce.blscope_) foreach(d;ce.blscope_.forgottenVars) if(d.name&&!d.isLinear()) r~=d.name.id;
	}
	return r;
}
static if(language==silq)
private struct PreparedStatements{ // (replaces the loops over the components of quantum arrays by loops that copy the components by their indices, e.g., `for x in xs { … }`, whose analysis takes `x` out of a copy of `xs`, by `for i in 0..n { x:=dup(xs[i]); … }`: the reversal can then compute the values of the components that the iterations forget)
	bool found; // (whether there are such statements)
	private Q!(CompoundExp,Expression[])[] blocks; // (the nested blocks with their own statements)
	void process(CompoundExp e){
		nested(e);
		if(!found) blocks=null;
	}
	private void nested(Expression e){
		if(!e||cast(FunctionDef)e||cast(LambdaExp)e) return;
		auto ce=cast(CompoundExp)e;
		if(!ce){
			foreach(x;e.components) nested(x);
			if(auto ite=cast(IteExp)e) drops(ite);
			return;
		}
		blocks~=q(ce,ce.s); // (all of them, as `mergeCompound` moves the statements of nested blocks)
		if(ce.loweredFrom) return nested(ce.loweredFrom);
		foreach(x;ce.s) nested(x);
		auto s=flatten(ce.s);
		bool changed=false;
		for(size_t i=0;i<s.length;i++) if(auto lowered=cast(CompoundExp)s[i]) if(lowered.loweredFrom){ // (its forgets of variables whose last uses are in the loop come after it, as for a loop that is not lowered, e.g., of `n` for `for i in 0..3 { n+=3; }`)
			bool last(Expression x){
				auto fe=cast(ForgetExp)x;
				return fe&&!fe.val&&forgottenVariables(fe).all!((v){ auto id=cast(Identifier)unwrap(v); return id&&mentionsVariable(lowered.loweredFrom,nameOf(id)); });
			}
			auto statements=flatten(lowered.s),forgets=statements.filter!last.array;
			if(!forgets.length) continue;
			lowered.s=statements.filter!(x=>!last(x)).array;
			s=s[0..i+1]~forgets~s[i+1..$];
			i+=forgets.length;
			changed=true;
		}
		for(size_t i=0;i<s.length;i++) if(auto r=indexed(s,i)){
			s=r;
			changed=true;
			i=size_t.max;
		}
		for(size_t i=0;i<s.length;i++) if(auto ae=cast(AssignExp)s[i]) if(auto r=assigned(ae)){
			s=s[0..i]~r~s[i+1..$];
			changed=true;
			i+=r.length-1;
		}
		if(!changed) return;
		found=true;
		ce.s=s;
	}
	void restore(){
		foreach_reverse(b;blocks) b[0].s=b[1];
		blocks=null;
	}
	private void drops(IteExp ite){ // (explicit forgets of the classical variables that the branches of a conditional with a quantum condition define or change and that its end drops, see `branchVersions`)
		if(!ite.cond.type||ite.cond.type.isClassical()) return;
		auto names=only(ite.then,ite.othw).filter!(b=>!!b).map!(b=>changes(b)[0]~classicalEscapingNames(b)).joiner.array;
		if(names.length) foreach(b;only(ite.then,ite.othw)) if(b&&b.blscope_){
			Expression[] forgets;
			foreach(d;chain(b.blscope_.forgottenVarsOnEntry,b.blscope_.forgottenVars)) if(d.name&&names.canFind(d.name.id)&&availableAfter(b,d.name.id)){
				auto id=mk!Identifier(b.loc,d.name.id);
				id.meaning=d;
				id.type=typeForDecl(d);
				if(!id.type||!id.type.isClassical()) continue;
				id.setSemCompleted();
				forgets~=makeForget(id,null,b.loc);
			}
			if(!forgets.length) continue;
			found=true;
			b.s~=forgets;
		}
	}
	private static Expression[] assigned(AssignExp ae){ // (an assignment to quantum variables as a definition after forgets of the versions that it replaces, e.g., `forget(a); a:=0;` for `a=0`, or `t:=a⊕1; forget(a); a:=move(t);` for `a=a⊕1`, or `null`: the reversal recomputes these versions)
		if(ae.isSemError()||!ae.e2.type||ae.witnesses.length) return null;
		Identifier[] vars;
		static bool variables(Expression e,ref Identifier[] vars){
			if(auto id=cast(Identifier)e){ vars~=id; return id.meaning&&id.type; }
			if(auto tpl=cast(TupleExp)e) return tpl.e.all!(x=>variables(x,vars));
			return false;
		}
		if(!variables(ae.e1,vars)||ae.e2.type.isClassical()&&vars.all!(v=>v.type.isClassical())) return null;
		bool consumed(Identifier v){ return ae.e2.subexpressions.any!(x=>cast(Identifier)x&&nameOf(cast(Identifier)x)==nameOf(v)&&!(cast(Identifier)x).constLookup&&!(cast(Identifier)x).implicitDup); }
		static Identifier variable(Id name,Declaration meaning,Expression type,Location loc){ // (that a definition defines or a statement consumes)
			auto id=new Identifier(name);
			id.meaning=meaning;
			id.constLookup=false;
			return analyzed(id,type,loc);
		}
		Expression[] forgets;
		foreach(v;vars) if(!consumed(v)){
			forgets~=makeForget(variable(nameOf(v),v.meaning,v.type,v.loc),null,ae.loc);
		}
		Expression renamed(Expression e){ // (the new versions)
			if(auto tpl=cast(TupleExp)e){
				auto r=new TupleExp(tpl.e.map!renamed.array);
				return analyzed(r,r.e.all!(x=>!!x.type)?tupleTy(r.e.map!(x=>x.type).array):null,tpl.loc);
			}
			auto id=cast(Identifier)e;
			auto repl=ae.replacements.find!(r=>r.new_&&r.new_.name&&r.new_.name.id==nameOf(id));
			auto meaning=repl.length?repl[0].new_:null;
			return variable(nameOf(id),meaning,meaning?typeForDecl(meaning):null,id.loc);
		}
		auto lhs=renamed(ae.e1);
		if(!lhs.type) return null;
		if(!forgets.length||!ae.e2.subexpressions.any!(x=>cast(Identifier)x&&vars.any!(v=>nameOf(v)==nameOf(cast(Identifier)x)))) return forgets~analyzed(new DefineExp(lhs,ae.e2),unit,ae.loc);
		auto name=freshName();
		auto decl=new VarDecl(new Identifier(name));
		decl.vtype=ae.e2.type;
		decl.loc=ae.loc;
		Expression temporary(){ return variable(name,decl,ae.e2.type,ae.loc); }
		return cast(Expression)analyzed(new DefineExp(temporary(),ae.e2),unit,ae.loc)~forgets~analyzed(new DefineExp(lhs,temporary()),unit,ae.loc);
	}
	private static ForExp loopOf(Expression e){
		if(auto ce=cast(CompoundExp)e) return ce.loweredFrom?loopOf(ce.loweredFrom):null;
		return cast(ForExp)e;
	}
	private static bool isVariable(Expression e,Id name){
		auto id=cast(Identifier)unwrap(e);
		return id&&nameOf(id)==name;
	}
	private static T analyzed(T)(T e,Expression type,Location loc){
		e.type=type;
		e.loc=loc;
		e.setSemCompleted();
		return e;
	}
	private Expression[] indexed(Expression[] s,size_t i){ // (`s` with the loop `s[i]` replaced, or `null`)
		auto loop=loopOf(s[i]);
		if(!loop||loop.container==Id()||!loop.var||!loop.loopVar||loop.isSemError()) return null;
		auto container=loop.container;
		auto uses=iota(s.length).filter!(j=>j!=i&&mentionsVariable(s[j],container)).array;
		if(!uses.length||uses[0]>=i||uses[$-1]<=i||uses[1..$-1].any!(j=>j>=i)) return null;
		auto first=cast(DefineExp)s[uses[0]],last=cast(DefineExp)s[uses[$-1]]; // (`t:=xs;` and `():=t;`)
		if(!first||!last||!isVariable(first.e1,container)||!isVariable(last.e2,container)) return null;
		auto unit_=cast(TupleExp)unwrap(last.e1);
		if(!unit_||unit_.length) return null;
		foreach(j;uses[1..$-1]) if(!cast(DefineExp)s[j]||classifyStatement(s[j])!=ComputationClass.classical) return null; // (`n:=t.length;`)
		auto value=first.e2,type=value.type;
		Expression element=null;
		if(auto vt=cast(VectorTy)type) element=vt.next;
		if(auto at=cast(ArrayTy)type) element=at.next;
		if(!element||element.hasClassicalComponent()) return null;
		bool consumed=false; // (the loop consumes variables)
		foreach(x;value.subexpressions){
			if(cast(LetExp)x||cast(LambdaExp)x) return null;
			auto id=cast(Identifier)x;
			consumed|=id&&id.moved||cast(IndexExp)x&&(cast(IndexExp)x).moved||cast(SliceExp)x&&(cast(SliceExp)x).moved;
			consumed|=id&&id.meaning&&!id.meaning.isToplevelDeclaration()&&!id.constLookup&&!id.implicitDup;
		}
		if(!hasOnlyQfreeCalls(value)) return null;
		ForgetResolution resolution;
		if(!consumed&&resolution.names(loop.bdy).writes.any!(n=>n!=container&&mentionsVariable(value,n))) return null;
		// the component that an iteration takes, e.g., `(u coerce 𝔹^1)~t:=move(t); (x,):=move(u);`
		auto bdy=flatten(loop.bdy.s);
		if(!bdy.length) return null;
		auto split=cast(DefineExp)bdy[0];
		auto cat=split?cast(CatExp)unwrap(split.e1):null;
		if(!cat||!isVariable(cat.e2,container)||!isVariable(split.e2,container)) return null;
		size_t skipped=1;
		static Identifier single(Expression e){ // (`x` for `(x,)`)
			e=unwrap(e);
			if(auto tpl=cast(TupleExp)e) return tpl.length==1?cast(Identifier)unwrap(tpl.e[0]):null;
			if(auto vec=cast(VectorExp)e) return vec.e.length==1?cast(Identifier)unwrap(vec.e[0]):null;
			return null;
		}
		auto var=single(cat.e1);
		if(!var){
			auto temporary=cast(Identifier)unwrap(cat.e1),definition=bdy.length>1?cast(DefineExp)bdy[1]:null;
			if(!temporary||!definition||!isVariable(definition.e2,nameOf(temporary))) return null;
			var=single(definition.e1);
			if(!var||bdy[2..$].any!(x=>mentionsVariable(x,nameOf(temporary)))) return null;
			skipped=2;
		}
		auto rest=bdy[skipped..$].filter!(x=>!(cast(DefineExp)x&&isVariable((cast(DefineExp)x).e1,container)&&isVariable((cast(DefineExp)x).e2,container))).array; // (without `t:=t;`)
		if(rest.any!(x=>mentionsVariable(x,container))) return null;
		if(consumed){ // (then the iterations can also consume the components, unless they forget them)
			bool forgotten=loop.bdy.blscope_&&loop.bdy.blscope_.forgottenVars.any!(d=>d.name&&d.name.id==nameOf(var));
			foreach(x;loop.bdy.subexpressions) if(auto fe=cast(ForgetExp)x) forgotten|=!fe.val&&mentionsVariable(fe.var,nameOf(var));
			if(!forgotten) return null;
		}
		// a variable, a component or a slice is accessed directly, the value of another expression is kept until the end of the loop
		static bool isPlace(Expression e){
			e=unwrap(e);
			if(auto idx=cast(IndexExp)e) return isPlace(idx.e);
			if(auto sl=cast(SliceExp)e) return isPlace(sl.e);
			return !!cast(Identifier)e;
		}
		auto ce=cast(CallExp)unwrap(value);
		auto callee=ce&&!ce.isSquare?cast(CallExp)unwrap(ce.e):null;
		import ast.semantic_:isPreludeSymbol;
		if(callee&&callee.isSquare&&cast(Identifier)callee.e&&isPreludeSymbol(cast(Identifier)callee.e)=="dup") value=ce.arg;
		auto direct=!consumed&&isPlace(value);
		Expression.CopyArgs cargs={preserveSemantic: true};
		Expression array(){
			auto r=direct?unwrap(value).copy(cargs):first.e1.copy(cargs);
			r.implicitDup=false;
			r.constLookup=true;
			return r;
		}
		auto index=new Identifier(loop.var.id);
		index.meaning=loop.loopVar;
		index.scope_=loop.fescope_;
		index.constLookup=true;
		auto component=analyzed(new IndexExp(array(),analyzed(index,loop.loopVar.vtype,loop.var.loc)),element,var.loc);
		component.implicitDup=true;
		auto definition=analyzed(new DefineExp(var,component),unit,var.loc);
		auto nbdy=analyzed(new CompoundExp(definition~rest),loop.bdy.type,loop.bdy.loc);
		nbdy.blscope_=loop.bdy.blscope_;
		auto aggr=loop.aggr;
		size_t[] lengths; // (the definition and the forgets of the length of an array, which the reversed loop evaluates itself, as the array is available there)
		if(!cast(VectorTy)type||(cast(VectorTy)type).num.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))) if(auto range=aggr.isRange) if(auto length=cast(Identifier)range.right){
			lengths=iota(s.length).filter!(j=>j!=i&&mentionsVariable(s[j],nameOf(length))).array;
			if(!lengths.length||lengths[0]>i||!cast(DefineExp)s[lengths[0]]||!isVariable((cast(DefineExp)s[lengths[0]]).e1,nameOf(length))||lengths[1..$].any!(j=>!cast(ForgetExp)s[j])||mentionsVariable(nbdy,nameOf(length))) return null;
			auto field=new Identifier("length");
			field.loc=length.loc;
			auto value_=analyzed(new FieldExp(array(),field),ℕt(true),length.loc);
			value_.constLookup=true;
			aggr=ForAggregate(ForRange(range.leftExclusive,range.left,range.step,range.rightExclusive,value_));
		}
		auto nloop=analyzed(new ForExp(loop.var,null,aggr,nbdy),loop.type,loop.loc);
		nloop.loopVar=loop.loopVar;
		nloop.fescope_=loop.fescope_;
		Expression[] r;
		foreach(j,x;s){
			if(j==i) r~=nloop;
			else if(lengths.canFind(j)) continue;
			else if(j==uses[0]){ if(!direct) r~=x; }
			else if(j==uses[$-1]){
				if(!direct) r~=analyzed(new ForgetExp(unwrap(last.e2).copy(cargs),consumed?null:value.copy(cargs)),unit,last.loc); // (see `resolveForgets`)
			}else if(direct&&uses.canFind(j)){ // (the length of the array)
				auto args=cargs;
				args.mapExp=(Expression y,ref Expression.CopyArgs _)=>cast(Identifier)y&&isVariable(y,container)?array():null;
				auto de=cast(DefineExp)x;
				r~=analyzed(new DefineExp(de.e1,de.e2.copy(args)),de.type,de.loc);
			}else r~=x;
		}
		return r;
	}
}
static if(language==silq)
private struct ExpandedWiths{ // (replaces `with` statements whose bodies define or change classical variables by the statements that they stand for, also in nested blocks: the enclosing blocks do not see all of these changes, see `changes`, and the reversal of a block may need to recompute the versions after them, see `unsupported` in `reverseStatements`, e.g., for `with { w:=dup(v); if w { y:=X(y); } } do { (a,b):=x; x:=[b,a]; }` in a function that returns `x`)
	Q!(CompoundExp,Expression[])[] blocks; // (the nested blocks with their own statements)
	bool found; // (whether there are such statements)
	private SetX!Id mentioned; // (the classical variables that the statements so far mention)
	private SetX!(const(void)*) separated; // (the definitions that `separateResults` adds)
	private bool inIndices; // (in the body of the replacement of a component)
	static bool expanding; // (reversing the replaced statements)
	Expression[] statements(Expression[] s){
		expanding=true;
		Expression[] r;
		foreach(e;s){
			auto we=cast(WithExp)e;
			auto indices=inIndices;
			inIndices=we&&we.isIndices;
			nested(we?we.bdy:e); // (first, as the changes of nested `with` statements then count for their enclosing ones)
			inIndices=indices;
			scope(exit) foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(id.type&&id.type.isClassical()) mentioned.insert(nameOf(id));
			if(we&&we.isIndices){ // (the definitions after a call in the body of the replacement of a component follow the statement, e.g., `n:=n';` for `(y[0],n):=f(y[0],n);`)
				auto ss=mergeCompound(we.bdy.s),k=ss.length;
				while(k&&(cast(const(void)*)ss[k-1] in separated||cast(ForgetExp)ss[k-1]&&!(cast(ForgetExp)ss[k-1]).val&&(cast(ForgetExp)ss[k-1]).var.type&&(cast(ForgetExp)ss[k-1]).var.type.isClassical())) k--;
				if(ss[k..$].any!(t=>!!(cast(const(void)*)t in separated))){
					we.bdy.s=ss[0..k]; // (`nested` has recorded its own statements)
					r~=e~ss[k..$];
					continue;
				}
			}
			if(we&&!we.isIndices&&we.itrans&&!we.isSemError()&&(classicalEscapingNames(we.bdy).length||changes(we.bdy)[0..2].any!(l=>l.length))){
				found=true;
				foreach(ce;only(we.trans,we.bdy,we.itrans)) r~=statements(ce.blscope_?uncomputationOf(ce.entryUncomputation,ce.blscope_.forgottenVarsOnEntry,ce.loc)~ce.s~uncomputationOf(ce.exitUncomputation,ce.blscope_.forgottenVars,ce.loc):ce.s);
				continue;
			}
			if(auto ss=separateResults(e)){
				found=true;
				r~=ss;
				continue;
			}
			if(auto ss=withoutLet(e)){
				found=true;
				r~=ss;
				continue;
			}
			r~=reversible(e);
		}
		return r;
	}
	private Expression[] withoutLet(Expression e){ // (the block of a `let` expression and its result as statements, e.g., `n+=1; z:=X(y); (y,n):=(z,n);` for `(y,n):=let{ n+=1; z:=X(y); } in (z,n);`, or `null` for statements that do not define or change classical variables that way)
		auto de=cast(DefineExp)e;
		auto le=de&&!de.isSwap&&!de.isSemError()?cast(LetExp)unwrap(de.e2):null;
		if(!le||le.isForward(true)||!le.s.isSemCompleted()||classifyStatement(de)==ComputationClass.classical) return null;
		if(!changedNames(de).length&&!classicalEscapingNames(de).length) return null;
		auto def=mk!DefineExp(de.loc,de.e1,le.e);
		def.type=de.type;
		def.setSemCompleted();
		Expression[] result=[def];
		auto ce=le.s;
		if(!ce.blscope_) return ce.s~statements(result);
		return uncomputationOf(ce.entryUncomputation,ce.blscope_.forgottenVarsOnEntry,ce.loc)~ce.s~statements(result)~uncomputationOf(ce.exitUncomputation,ce.blscope_.forgottenVars,ce.loc);
	}
	private Expression[] separateResults(Expression e){ // (`(y,n'):=f(y,n); n:=n';` for a call `(y,n):=f(y,n);` that defines a classical variable again, whose reversal needs both versions, or `null` for other statements)
		auto de=cast(DefineExp)e;
		if(!de||de.isSwap||de.isSemError()||!cast(CallExp)unwrap(de.e2)||classifyStatement(de)==ComputationClass.classical) return null;
		foreach(x;de.e2.subexpressions) if(auto id=cast(Identifier)x) if(id.type&&id.type.isClassical()) mentioned.insert(nameOf(id));
		auto again=definedIdentifiers(de).filter!(id=>id.type&&id.type.isClassical()&&id.meaning&&nameOf(id) in mentioned).array;
		if(!again.length) return null;
		MapX!(Id,Expression) results;
		Expression[] definitions;
		foreach(id;again){
			auto name=freshName(),type=id.type;
			auto decl=new VarDecl(new Identifier(name));
			decl.loc=decl.name.loc=id.loc;
			decl.vtype=type;
			decl.scope_=id.meaning.scope_;
			decl.setSemCompleted();
			Identifier use(bool moved){
				auto r=mk!Identifier(id.loc,name);
				r.meaning=decl;
				r.scope_=id.scope_;
				r.type=type;
				r.moved=moved;
				r.setSemCompleted();
				return r;
			}
			results[nameOf(id)]=use(false);
			auto def=mk!DefineExp(de.loc,id,use(true));
			def.type=unit;
			def.setSemCompleted();
			definitions~=def;
			separated.insert(cast(const(void)*)definitions[$-1]);
		}
		Expression.CopyArgs cargs={preserveSemantic: true};
		cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
			auto id=cast(Identifier)x;
			return id&&again.canFind!(a=>a is id)?results[nameOf(id)]:null;
		};
		auto call=mk!DefineExp(de.loc,de.e1.copy(cargs),de.e2);
		call.type=de.type;
		call.setSemCompleted();
		return [cast(Expression)call]~definitions;
	}
	private static Expression reversible(Expression e){ // (the inverse of `w:=dup(v);` is `dup(v):=w;`, that of `w+=c;` is `w=(w-c) coerce τ;`: as `forget(w=dup(v));` and `w-=c;`, whose reversals are supported)
		if(auto ae=cast(AssignExp)e) if(auto tae=cast(TypeAnnotationExp)ae.e2) if(auto var=cast(Identifier)unwrap(ae.e1)) if(tae.annotationType==TypeAnnotationType.coercion&&var.type&&var.type.isClassical()){
			auto be=cast(ABinaryExp)unwrap(tae.e);
			auto operand=be?cast(Identifier)unwrap(be.e1):null;
			if(!operand||nameOf(operand)!=nameOf(var)) return e;
			ABinaryExp update=null;
			if(cast(AddExp)be) update=new AddAssignExp(ae.e1,be.e2);
			else if(cast(SubExp)be) update=new SubAssignExp(ae.e1,be.e2);
			else if(cast(MulExp)be) update=new MulAssignExp(ae.e1,be.e2);
			else if(cast(DivExp)be) update=new DivAssignExp(ae.e1,be.e2);
			if(!update||!hasExactInverse(update)) return e;
			update.loc=e.loc;
			update.type=unit;
			update.setSemCompleted();
			updatedAs[update]=ae;
			return update;
		}
		auto de=cast(DefineExp)e;
		auto ce=de?cast(CallExp)unwrap(de.e1):null,var=de?cast(Identifier)unwrap(de.e2):null;
		import ast.semantic_:isPreludeSymbol;
		auto sq=ce?cast(CallExp)ce.e:null,callee=sq&&sq.isSquare?cast(Identifier)sq.e:null;
		if(!var||!callee||ce.isSquare||isPreludeSymbol(callee)!="dup"||!ce.type||!isOnlyClassical(ce.type)||!var.type||!isOnlyClassical(var.type)) return e;
		auto r=mk!ForgetExp(e.loc,var,ce);
		r.type=unit;
		r.setSemCompleted();
		return r;
	}
	private void nested(Expression e){
		if(cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(auto ce=cast(CompoundExp)e){
			blocks~=q(ce,ce.s); // (all of them, as `mergeCompound` moves the statements of nested blocks)
			ce.s=statements(ce.s);
			if(ce.loweredFrom) nested(ce.loweredFrom);
			return;
		}
		foreach(x;e.components) nested(x);
	}
	void restore(){
		foreach_reverse(b;blocks) b[0].s=b[1];
		blocks=null;
		mentioned=typeof(mentioned).init;
		updatedAs.clear();
		expanding=false;
	}
}
static if(language==silq)
private Expression[] separatedComponents(Expression s){ // (`a:=n+1; z:=dup(x);` for `(a,z):=(n+1,dup(x));`: the definitions of the classical components, which the reversal recomputes, separately from those of the others)
	auto de=cast(DefineExp)s;
	if(!de||de.isSwap||!de.isSemCompleted()||!cast(TupleExp)unwrap(de.e1)||!cast(TupleExp)unwrap(de.e2)) return [s];
	static bool classicalValue(Expression e){ return !e.subexpressions.any!(x=>x.type&&!x.type.isClassical()); }
	Expression[] clhs,crhs,lhs,rhs;
	bool kept=false; // (classical variables that it only moves into their own new versions, e.g., `j` for `(x,j):=(H(x),j);`)
	bool pair(Expression l,Expression r){
		auto lt=cast(TupleExp)unwrap(l),rt=cast(TupleExp)unwrap(r);
		if(lt&&rt&&lt.length==rt.length&&r.type==rt.type) return zip(lt.e,rt.e).all!(x=>pair(x[0],x[1]));
		if(auto id=cast(Identifier)unwrap(l)) if(r.type&&r.type.isClassical()&&!singleValued(r.type)&&movedIntoItself(new DefineExp(l,r),nameOf(id))) return kept=true;
		if(cast(Identifier)unwrap(l)&&classicalValue(r)&&!(r.type&&singleValued(r.type))){
			clhs~=l;
			crhs~=r;
			return true;
		}
		lhs~=l;
		rhs~=r;
		return !definedIdentifiers(new DefineExp(l,r)).any!(id=>id.type&&id.type.isClassical()&&!singleValued(id.type));
	}
	if(!pair(de.e1,de.e2)||!clhs.length&&!kept||!lhs.length) return [s];
	Expression define(Expression[] l,Expression[] r){
		auto res=mk!DefineExp(de.loc,tupleOf(l,de.e1.loc),tupleOf(r,de.e2.loc));
		res.type=de.type;
		res.setSemCompleted();
		return res;
	}
	if(!clhs.length) return [define(lhs,rhs)];
	auto classical=define(clhs,crhs),others=define(lhs,rhs);
	static bool affects(Expression a,Expression b){ // (`b` reads a variable that `a` defines or consumes)
		return definedNames(a).any!(n=>mentionsVariable(b,n))||a.subexpressions.any!((x){ auto id=cast(Identifier)x; return id&&(id.moved||!id.constLookup&&!id.implicitDup)&&mentionsVariable(b,nameOf(id)); });
	}
	if(!affects(classical,others)) return [classical,others];
	if(!affects(others,classical)) return [others,classical];
	return [s];
}
static if(language==silq) private bool recomputesTransformation=false; // (the inverse of a transformation computes its classical variables again, see `reverseTransformation`)
static if(language==silq) private bool enclosingInPlace=false; // (within statements that `reverseStatements` reverses without `hoistClassical`)
Expression[] reverseStatements(Expression[] statements,Expression[] middle,Scope sc,bool unchecked,bool noImplicitDup,bool hoistClassical=false,bool defer=false,Id[] given=null,Id[] alive=null,Id[] copied=null,Id[]* excludedCopied=null,Id[] forgotten=null,NeedOld* needOld=null,bool merged=false,Id[] unreceived=null){ // (`unreceived`: classical variables of a function that are available at its end, but whose values the reversal does not receive; `merged`: a branch of a conditional or the body of a loop, or a block in one, whose reversal starts from the versions after the merge with the other paths)
	statements=mergeCompound(statements);
	static if(language==silq) statements=statements.map!uncomputed.joiner.map!separatedComponents.joiner.array;
	static if(language==silq) foreach(i,s;statements) if(divergesWithoutReturn(s)){ // (the reversal of the block aborts first)
		auto withBlocks=cast(AssertExp)s||cast(IteExp)s||cast(CompoundExp)s||cast(WithExp)s||cast(ForExp)s||cast(WhileExp)s||cast(DoWhileExp)s||cast(RepeatExp)s; // (statements with blocks abort in the reversals of their blocks)
		Expression abort(){
			auto no=LiteralExp.makeBoolean(false);
			no.loc=s.loc;
			return mk!AssertExp(s.loc,no);
		}
		if(merged){ // (no run reaches the versions after the statements before it, which their reversals would need, e.g., `x` for `x:=X(x); assert(false);` in a branch of a conditional whose other branch forgets `x`)
			if(withBlocks&&statements[0..i].map!definedNames.joiner.any!((n){ bool r=false; walkIdentifiers(s.copy(),(Identifier id){ if(id.id==n) r=true; }); return r; })) withBlocks=false; // (without the definitions that it reads, e.g., `k` for `k:=n; x:=X(x); if k<5 { fail(); } else { assert(false); }`)
			statements=statements[i..i+1]~statements[i+1..$].filter!(t=>!!cast(ReturnExp)t).array; // (the statements after it do not run either: their reversals, which would come first, are dropped, e.g., `y-=v` for `v:=(2 coerce ⊥); y+=v;`, whose definition of `v` the reversal replaces; not a `return`, whose reversal receives the values of the function)
			if(!withBlocks) statements[0]=abort(); // (e.g., a call of a function whose return type is `⊥`, whose reversal would not abort)
		}else if(!withBlocks){ // (the code after the block, which does not run either, needs the versions that the reversals of the statements define, e.g., the parameters of a reversed function)
			if(cast(CallExp)s) statements[i]=abort(); // (as above)
			else statements=statements[0..i+1]~abort()~statements[i+1..$]; // (its reversal defines the versions that it consumes, e.g., the component that `with { t:=(x[k] coerce ⊥); } do { … }` borrows, which the inverse puts back)
		}
		break;
	}
	static if(language==silq) if(hoistClassical){
		Expression[] counted;
		foreach(i,s;statements) counted~=countedLoop(s,sc,(Id n){
			bool r=given.canFind(n);
			foreach(t;chain(statements[i+1..$],middle)){
				auto fe=cast(ForgetExp)t;
				if(!r&&!(fe&&!fe.val&&fe.var.type&&fe.var.type.isClassical())) walkIdentifiers(t,(Identifier id){ if(nameOf(id)==n) r=true; }); // (not the forgets that the analysis adds after the loop)
			}
			return r;
		});
		statements=counted;
	}
	if(hoistClassical){ // (`given`: the variables whose values the reversal receives, e.g., the classical results of a function; `alive`: the variables that the reversal of an enclosing block recomputes; `copied`: the variables of an enclosing block whose changes are recomputed on copies, see `lowerLetDefine`)
		auto defined=middle.map!definedNames.joiner.array; // (received after the recomputation, which they are checked against)
		static if(language==silq) auto functions=statements.map!definedFunctions.array;
		static if(language==silq) Id[] givenAfter(size_t i){ return given.filter!(n=>!usesUp(n,statements[i+1..$].filter!(t=>!movedIntoItself(t,n)).array)&&!functions[i+1..$].any!(f=>f.canFind(n))).array; } // (not a definition that moves the variable into its own new version, which keeps the received version, see `movedIntoItself`)
		else Id[] givenAfter(size_t i){ return given.filter!(n=>!usesUp(n,statements[i+1..$])).array; }
		bool reads(Expression e,Id name){ return mentionsVariable(e,name); }
		auto changed=statements.map!changedNames.array;
		static if(language==silq){
			auto lossy=new Id[][](statements.length); // (the changes that the reversal cannot undo in place, see `lossyChanges`)
			auto outer=chain(alive,copied).array; // (the variables of enclosing blocks that the reversal of the block sees)
			auto redefined=new Id[][](statements.length); // (classical variables of the block or of enclosing blocks that a statement defines again after they are forgotten or moved, e.g., `v` in `forget(v); v:=2;`: the recomputation keeps the earlier versions for the reversals of earlier statements, see `recomputation`, and forgets them right before the statement, which changes them)
			auto classicalDefined=statements.map!classicalEscapingNames.array;
			bool ofBlock(size_t j,Id n){ // (a variable that an earlier statement of the block defines, not one of an enclosing block that it only moves into its own new version, e.g., `v` for `(w,v):=(1,v)` in the body of a `with` statement in a loop, whose reversal recomputes the iterations on copies of the versions before them, see `NeedOld`; nor one whose kept version a statement between them forgets without leaving a new one, e.g., `v` for `with { … } do { v:=1; w:=move(v); }` after `forget(v)`, see `redefined`)
				foreach_reverse(h;0..j){
					if(redefined[h].canFind(n)) return availableAfter(statements[h],n);
					if(classicalDefined[h].canFind(n)&&availableAfter(statements[h],n)&&!movedIntoItself(statements[h],n)) return true;
				}
				return false;
			}
			bool ofEnclosing(size_t j,Id n){ // (a variable of an enclosing block that an earlier statement of the block consumes, where the reversal of that block does not recompute its classical variables, e.g., `x` for `x:=[b,a];` in `with { …; if c { (a,b):=x; x:=[b,a]; } } do { … }`)
				if(!enclosingInPlace) return false;
				foreach_reverse(h;0..j){
					if(definedNames(statements[h]).canFind(n)) return false;
					if(usesUp(n,statements[h..h+1])) return true;
				}
				return false;
			}
			auto unsupported=new Id[][](statements.length); // (classical variables that the body of a `with` statement with quantum operations defines again after an earlier statement forgets or moves them, see `reversal`)
			auto readAgain=new Id[][](statements.length); // (classical variables that a statement reads, consumes and defines again only for itself, e.g., `v` for `if c { w:=move(v); v:=w+1; xs[v]:=X(xs[v]); } else { w:=move(v); }`, after which `v` is not available: the recomputation of its classical part keeps the move, see `recomputation`, but its reversal reads the version before it, see `reversal`)
			foreach(j,s;statements){
				lossy[j]=lossyChanges(s);
				if(auto we=cast(WithExp)s) if(classifyStatement(s)!=ComputationClass.classical){ // (the reversal of the body recomputes the definitions, see `projection`: the recomputation of the block would not see the versions after it, also of a variable that an earlier statement forgets or moves, or that it reads before it forgets or moves it itself)
					auto again=changes(we.bdy)[1].filter!(n=>!writtenBack(we.bdy,n)).array;
					readAgain[j]=again.filter!(n=>!availableAfter(s,n)&&readsBefore(s,n)).array;
					auto singles=escapingIdentifiers(s).filter!(id=>id.type&&singleValued(id.type)).map!nameOf.array; // (variables that carry no information, which the reversal defines anew, e.g., the temporary of the replacement of an empty slice of a quantum aggregate, `__tmp` for `x[m..m]:=flip(x[m..m])`, whose body defines it again, with type `𝔹^0`)
					foreach(n;chain(again,classicalDefined[j])) if(!singles.canFind(n)&&availableAfter(s,n)&&!lossy[j].canFind(n)&&!unsupported[j].canFind(n)&&!movedIntoItself(s,n)){
						bool survives;
						auto self=consumesBeforeDefining(we.bdy,n,&survives),consumed=again.canFind(n)||self,local=ofBlock(j,n);
						if(self&&!survives&&local&&!readsBefore(s,n)&&definedInBlocks(we.bdy,n)) lossy[j]~=n; // (it only forgets the version before it of a variable of the block, on each path, which is lost, as for other statements, e.g., `v` for `v:=j+1; with { … } do { with { … } do { forget(v); } v:=2; … }`: the reversal of the body receives the new version, see `reversal`)
						else if(consumed||local||outer.canFind(n)) unsupported[j]~=n;
					}
					foreach(n;again) if(!availableAfter(s,n)&&!unsupported[j].canFind(n)&&assigns(we.bdy,n)) // (its recomputation changes the variable, whose version before the statement the reversals of earlier statements read, e.g., `v` for `q:=dup(v); with { … } do { v=3; … }` at the last use of `v`)
						if(outer.canFind(n)||readsBefore(s,n)||statements[0..j].any!(t=>reads(t,n))) unsupported[j]~=n;
					continue;
				}
				auto again=changes(s)[1]; // (the recomputation keeps their forgets and moves, see `recomputation`)
				readAgain[j]=again.filter!(n=>!availableAfter(s,n)&&readsBefore(s,n)).array;
				Id[] consumedItself; // (the statement forgets or moves the version before it itself, e.g., `v` for `with { … } do { forget(v); with { … } do { v:=2; } }`: no forget before the recomputation)
				foreach(n;classicalDefined[j]) if(!changed[j].canFind(n)&&!again.canFind(n)&&!redefined[j].canFind(n)&&!consumedItself.canFind(n)&&!movedIntoItself(s,n)&&(outer.canFind(n)||ofBlock(j,n)||ofEnclosing(j,n))){
					if(consumesBeforeDefining(s,n)) consumedItself~=n; // (also where its new version is not available after it, e.g., `v` for `with { … } do { forget(v); with { … } do { v:=j+3; forget(v); } }`, which loses the version before it)
					else if(availableAfter(s,n)||classifyStatement(s)==ComputationClass.classical) redefined[j]~=n; // (for a statement that the reversal reverses in place, only where its new version is available after it, e.g., not for `if c { v:=1; xs[v]:=X(xs[v]); } else { v:=2; }` after `forget(v)` if no later statement reads `v`, whose reversal defines `v` in the branches; but the recomputation of a classical statement forgets the kept version first also where its new version is not available after it, e.g., for `with { r:=2; } do { v:=t*2; }` in a branch after `w:=move(v)`)
				}
				foreach(n;chain(redefined[j],consumedItself)){
					if(!changed[j].canFind(n)) changed[j]~=n;
					if(!lossy[j].canFind(n)) lossy[j]~=n;
				}
			}
			bool availableAtEnd(Id n){
				auto avail=true;
				foreach(t;statements) avail=availableAfter(t,n,avail);
				return avail&&!forgotten.canFind(n);
			}
			auto before=outer.filter!(n=>!copied.canFind(n)&&!given.canFind(n)&&(lossy.joiner.canFind(n)||statements.any!(t=>changes(t)[1].canFind(n)))&&!availableAtEnd(n)).array; // (variables of enclosing blocks that a statement of the block changes such that the reversal cannot recompute their versions before it, see `lossyChanges`, also where the statement does not leave them available, e.g., `v` for `if c { forget(v); v:=2; }` after `v+=1; xs[v]:=X(xs[v]);` in the body of a `with` statement, and that are not available after the block, other than those whose versions after it the reversal receives, e.g., `v` for `forget(v); v:=2;` in a branch of a conditional whose other branch updates `v`: the reversal of the block receives their versions before it and recomputes all of their changes, e.g., `v` for `v+=1; xs[v]:=X(xs[v]); forget(v); v:=2; forget(v);` in the body of a `with` statement)
		}
		auto headerChanges=new Id[][](statements.length); // (the variables of the condition or bounds of an `if` statement or a loop that it changes: the reversal reads copies of the versions before it)
		foreach(i,s;statements) foreach(h;headers(s)) foreach(x;h.subexpressions) if(auto id=cast(Identifier)x) if(changed[i].canFind(nameOf(id))&&!headerChanges[i].canFind(nameOf(id))) headerChanges[i]~=nameOf(id);
		auto local=chain(copied,statements.map!(s=>definedNames(s).filter!(n=>!movedIntoItself(s,n))).joiner).array; // (not a variable of an enclosing block that a statement only moves into its own new version, see `movedIntoItself`)
		MapX!(Id,size_t) innerFrom; // (the variables of the block as `local`, but without new versions of variables of an enclosing block, e.g., one that a `let` expression returns, see `NeedOld`; from the statement that defines them on, before which they are those of an enclosing block, e.g., `v` for `if v%4==3 { … forget(v); } else { forget(v); } v:=dup(j);` in the body of a loop, whose version before the loop an enclosing block may provide)
		foreach(n;copied) innerFrom[n]=0;
		foreach(j,s;statements) foreach(n;definedNames(s)) if(!changed[j].canFind(n)&&!(n in innerFrom)&&!movedIntoItself(s,n)) innerFrom[n]=j;
		bool innerAt(size_t i,Id n){ return n in innerFrom&&innerFrom[n]<=i; }
		auto undoFirst=new bool[](statements.length); // (updates of variables of an enclosing block that no later statement mentions, e.g., in a branch: they are reversed first, such that the recomputed statements see the versions before them)
		bool noop(Expression e){ auto fe=cast(ForgetExp)e; return fe&&!fe.val&&fe.var.type&&fe.var.type.isClassical(); } // (its reversal does nothing, see `lowerDefine`)
		bool classicalUpToForgets(Expression s){ // (also, e.g., an `if` statement whose branch forgets a classical variable at its last use)
			if(noop(s)) return true;
			static if(language==silq) if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) return classicalUpToForgets(ce.loweredFrom);
			if(auto ite=cast(IteExp)s) return ite.cond.type&&ite.cond.type.isClassical()&&chain(ite.then.s,ite.othw?ite.othw.s:[]).all!(t=>classicalUpToForgets(t));
			if(auto fe=cast(ForExp)s) return fe.bdy.s.all!(t=>classicalUpToForgets(t));
			if(auto re=cast(RepeatExp)s) return re.bdy.s.all!(t=>classicalUpToForgets(t));
			return classifyStatement(s)==ComputationClass.classical;
		}
		auto dead=new bool[](statements.length); // (classical statements whose values no later statement uses, e.g., the definition of a local that is forgotten right after it, or a swap of the components of a local vector at its end: the reversal neither recomputes nor reverses them)
		Id[] mentions(Expression e){ Id[] r; walkIdentifiers(e.copy(),(Identifier id){ r~=id.id; }); return r; } // (as the reversal mentions them, e.g., a type variable that the analysis substitutes into an annotation, or a capture of a local function)
		auto mentionsOf=statements.map!mentions.array,mentionedAfter=middle.map!mentions.joiner.array;
		bool forgetsIn(Expression s,Id n){ // (e.g., an `if` statement whose branch forgets it at its last use)
			auto ite=cast(IteExp)s;
			if(!ite) return false;
			foreach(b;[ite.then,ite.othw]) if(b&&(forgottenNames(b).canFind(n)||b.s.any!(t=>noop(t)&&reads(t,n)||forgetsIn(t,n)))) return true;
			return false;
		}
		foreach_reverse(i,s;statements){
			auto names=chain(definedNames(s),changed[i]).array;
			if(noop(s)||!onlyClassical(s)) continue;
			static if(language==silq) if(!names.length){ dead[i]=!cast(ForgetExp)s&&!checksAssertion(s); continue; } // (e.g., `with { u:=1; } do { w:=move(v); }`, which forgets its variables itself: its recomputation may read variables of earlier statements that are not recomputed; not an assertion, which the reversal checks as well, and whose facts the reversals of later statements may need, e.g., `assert(k<2)` before `if x[3] { x[k]:=X(x[k]); }`)
			if(!names.length) continue;
			bool isLocal(Id n){ return copied.canFind(n)||statements[0..i+1].any!(t=>definedNames(t).canFind(n)&&!movedIntoItself(t,n)); } // (not a variable of an enclosing block that a statement only moves into its own new version, e.g., `v` for `(w,v):=(1,v); v+=w;` before `forget(v)`, whose changes the reversal reverts)
			bool usedUp(Id n){ return usesUp(n,statements[i+1..$])||forgotten.canFind(n)||forgetsIn(s,n)||!availableAfter(s,n); } // (otherwise, it may be used after the block; also one that the statement forgets itself, e.g., at its last use in the body of a `with` statement)
			static if(language==silq) bool unseen(Id n){ return outer.canFind(n)?!availableAtEnd(n):!given.canFind(n)&&!local.canFind(n); } // (a variable of an enclosing block that the block does not leave available: the reversal of the block keeps the version before it, e.g., `v` for `with { … } do { for i in 0..2 { v+=1; forget(v); v:=i; } }` in the body of a `with` statement after which no statement reads `v`; also one whose version before the block the reversal of the block does not see, see `lostBy`, e.g., `v1` for `if c { v1+=1; }` after `for i in 0..2 { forget(v1); v1:=j; v2+=j; }` in the body of a classical `with` statement that the reversal recomputes and also reverts)
			else bool unseen(Id n){ return false; }
			if(!names.all!(n=>(isLocal(n)||unseen(n))&&usedUp(n)&&!given.canFind(n)&&!defined.canFind(n)&&!mentionedAfter.canFind(n))) continue;
			static if(language==silq) auto witnesses=declaredWitnesses(s);
			else enum Id[] witnesses=[];
			dead[i]=iota(i+1,statements.length).all!(j=>dead[j]||noop(statements[j])||!names.any!(n=>availableAfter(s,n)&&mentionsOf[j].canFind(n))&&!witnesses.any!(w=>mentionsOf[j].canFind(w))); // (not the mentions of a version that a later statement defines again, e.g., `v` for `if c { v+=1; forget(v); v:=2; } else { forget(v); }` before `v:=3; xs[v]:=X(xs[v]);`)
		}
		static if(language==silq) foreach(i,s;statements) if(cast(FunctionDef)s&&functions[i].any!(n=>given.canFind(n))) dead[i]=true; // (the reversal of the enclosing block has recomputed its definition)
		static if(language==silq){
			auto unused=new Id[][](statements.length); // (the classical variables that a statement with blocks defines and whose values neither the code after it nor the reversal needs, e.g., `i` for `if n<9 { i:=0; while i<n { …; i+=1; } } else { assert(false); }`, which the block drops at its end: the reversals of the blocks of the statement treat them as variables that the blocks forget)
			foreach(i,s;statements) if(!dead[i]&&!cast(DefineExp)s) foreach(id;escapingIdentifiers(s)){
				if(!id.type||!id.type.isClassical()) continue;
				auto n=nameOf(id);
				if(unused[i].canFind(n)||given.canFind(n)||defined.canFind(n)||outer.canFind(n)||mentionedAfter.canFind(n)||changed[i].canFind(n)||movedIntoItself(s,n)||!availableAfter(s,n)||availableAtEnd(n)&&!unreceived.canFind(n)) continue;
				if(iota(i+1,statements.length).all!(j=>dead[j]||noop(statements[j])||!mentionsOf[j].canFind(n))) unused[i]~=n;
			}
		}
		Id[] invariants; // (classical definitions that only read variables that no statement of the block changes, e.g., `v:=n+c`, can be recomputed first, such that statements that are reversed first may read them, see `early`)
		auto changedAll=changed.joiner.array;
		foreach(i,s;statements){
			auto names=definedNames(s);
			if(dead[i]||!names.length||changed[i].length||classifyStatement(s)!=ComputationClass.classical) continue;
			if(names.any!(n=>changedAll.canFind(n)||given.canFind(n)||defined.canFind(n)||copied.canFind(n)||statements.count!(t=>definedNames(t).canFind(n))>1)) continue;
			Id[] mentioned;
			foreach(x;s.subexpressions) foreach(n;cast(Identifier)x?[nameOf(cast(Identifier)x)]:capturedNames(x)) if(!names.canFind(n)) mentioned~=n;
			if(mentioned.any!(n=>changedAll.canFind(n)||defined.canFind(n)||local.canFind(n)&&!invariants.canFind(n))) continue;
			invariants~=names;
		}
		foreach_reverse(i,s;statements){
			if(dead[i]||!classicalUpToForgets(s)||definedNames(s).length||!changed[i].length||headerChanges[i].length) continue;
			static if(language==silq) if(lossy[i].length||changed[i].any!(n=>before.canFind(n))) continue; // (the reversal does not have the versions before it, or does not have the ones after it, see `before`)
			Id[] mentioned;
			foreach(x;s.subexpressions) mentioned~=cast(Identifier)x?[nameOf(cast(Identifier)x)]:capturedNames(x);
			auto read=mentioned.filter!(n=>!changed[i].canFind(n)).array;
			if(mentioned.any!(n=>local.canFind(n)&&!invariants.canFind(n))||changed[i].any!(n=>middle.any!(t=>reads(t,n)))||read.any!(n=>defined.canFind(n))) continue;
			static if(language==silq) if(read.any!(n=>before.canFind(n)&&iota(i).any!(h=>changed[h].canFind(n)))) continue; // (the reversal has the version before the block, not the one that an earlier statement defines, e.g., `v2` for `if c { for i in 0..1 { v3+=v2*2; } }` after `for i in 0..1 { forget(v2); v2:=dup(j); }`)
			undoFirst[i]=iota(i+1,statements.length).all!(j=>undoFirst[j]||dead[j]||noop(statements[j])||!changed[i].any!(n=>reads(statements[j],n))&&!changed[j].any!(n=>read.canFind(n)));
		}
		auto early=new bool[](statements.length); // (the invariant definitions that the statements which are reversed first read, also indirectly)
		foreach_reverse(i,s;statements){
			auto names=definedNames(s);
			if(names.length&&names.all!(n=>invariants.canFind(n))) early[i]=iota(i+1,statements.length).any!(j=>(undoFirst[j]||early[j])&&names.any!(n=>reads(statements[j],n)));
		}
		auto changedAfter=new Id[][](statements.length);
		foreach_reverse(i;1..statements.length) changedAfter[i-1]=changedAfter[i]~(undoFirst[i]||dead[i]?[]:changed[i]);
		auto recomputed=new bool[](statements.length);
		auto projections=new Expression[](statements.length); // (classical variables that a reversed `if` statement or loop defines for later statements or changes are recomputed as well)
		auto projectionChanges=new Id[][](statements.length);
		auto blockedAt=new Id[][](statements.length); // (variables of an enclosing block that a statement which is not recomputed reads before a later statement changes them, see `NeedOld`)
		Id[] excluded; // (variables that a reversed statement which is not recomputed changes, e.g., a loop with quantum statements: the statements that define them are reversed as well)
		bool needed(Id n){ return given.canFind(n)||copied.canFind(n)||middle.any!(t=>readsBesidesUpdates(t,n))||iota(statements.length).any!(j=>!dead[j]&&readsBesidesUpdates(statements[j],n)); } // (otherwise, its values do not matter, e.g., a vector whose components are updated but not read; but the reversal of an update of a copy reads the version after it, e.g., of `k` for `(y,j):=let { repeat 2 { k+=j; j*=2; } } in (x,j);`, which would fail on the version before it)
		Id[] inPlace(size_t i){ return recomputed[i]?[]:changed[i].filter!(n=>(!projections[i]||!projectionChanges[i].canFind(n))&&(availableAfter(statements[i],n)||revertsInPlace(statements[i],n))).array; } // (the changes that the reversal of a statement reverts in place, also those that its projection leaves out, e.g., `v` for `if c { v+=1; w+=1; }` in the body of a `with` statement whose reversal receives `v` and recomputes `w`; not those of a variable that it forgets itself if they are without effect, e.g., `u` for `if c { u+=k; k+=1; }` at the last use of `u`, which has no version after it: the reversal of the statement sees the version before it, see `unseen`)
		for(;;){
			auto hoisted=copied.dup;
			foreach(i,s;statements){
				auto after=givenAfter(i);
				bool movedBack(Id n){ return movedIntoItself(s,n)&&!changedAfter[i].canFind(n)&&!usesUp(n,statements[i+1..$].filter!(t=>!movedIntoItself(t,n)&&!noop(t)).array); } // (a variable that the reversal changes in place, see `excluded`, and that it moves into its own new version, if no later statement changes or uses it up, other than by a forget whose reversal does nothing: the recomputation moves the version after it, which the reversal of the block starts with, into itself before the reversal changes it, e.g., `v` for `v+=dup(j); (w,v):=(j*2,v);` in a branch)
				static if(language==silq) bool recomputable(Id n){ return hoisted.canFind(n)||before.canFind(n)||lossy[i].canFind(n)&&outer.canFind(n)&&!given.canFind(n); } // (also a variable of an enclosing block whose version before the block the reversal of the block receives, see `before`, which saves it where a statement defines it again, see `oldVersions`, as for a variable of an enclosing block that the statement defines again, e.g., `v` for `with { … } do { v:=j*2; v+=1; }` after `forget(v)` in a branch, if the block leaves it available)
				else bool recomputable(Id n){ return hoisted.canFind(n); }
				bool valid(Id[] names,Id[] changes){
					if(!changes.all!recomputable) return false; // (e.g., the reversal of a nested block reverses the changes of variables that an enclosing block defines)
					static if(language==silq) bool keptBefore(Id n){ return outer.canFind(n)&&!given.canFind(n)&&iota(i).all!(h=>!changed[h].canFind(n))&&iota(i+1,statements.length).all!(k=>!changed[k].canFind(n)||redefined[k].canFind(n)); } // (a variable of an enclosing block whose version before the block the reversal sees and that later statements only define again, whose recomputations keep that version, see `redefined`, e.g., `v` for `w:=move(v);` before `v:=w+1;` in a branch)
					else bool keptBefore(Id n){ return false; }
					if(changedAfter[i].any!(n=>!recomputable(n)&&!keptBefore(n)&&(names.canFind(n)?movedIntoItself(s,n)&&readsBesidesMove(s,n):readsOther(s,n)))) return false; // (the recomputation would see the version after the change, also of a variable that it moves into its own new version and reads otherwise, e.g., `v` for `(w,v):=(v*2,v);` before `v+=1;` in a branch)
					return !chain(names,changes).any!(n=>excluded.canFind(n)&&!movedBack(n)||after.canFind(n)&&!defined.canFind(n)&&!movedIntoItself(s,n)); // (the reversed definition checks the received value, unless the new version is the one before it)
				}
				auto names=definedNames(s);
				recomputed[i]=!dead[i]&&classifyStatement(s)==ComputationClass.classical&&valid(names,changed[i]);
				projections[i]=null;
				static if(language==silq) if(!recomputed[i]&&!dead[i]){
					auto drop=changed[i].filter!(n=>!recomputable(n)||after.canFind(n)&&!defined.canFind(n)).array; // (variables whose current versions the reversal changes in place, e.g., a variable of an enclosing block that a `let` expression returns, in a loop that also changes one that it consumes)
					Expression withoutUnused(Expression p){
						if(!p) return null;
						Id[] names; // (once each, also a variable that the statement defines again, e.g., the variable of a lowered loop)
						foreach(n;definedNames(p)) if((unused[i].canFind(n)||!availableAfter(s,n)&&!changed[i].canFind(n)&&!outer.canFind(n))&&!names.canFind(n)) names~=n; // (also a variable that the statement consumes, but of which the recomputation keeps a version, e.g., the variable of a lowered loop at its last use)
						if(!names.length) return p;
						auto r=new CompoundExp([p]);
						r.loc=s.loc;
						foreach(n;names) r.s~=mk!ForgetExp(s.loc,mk!Identifier(s.loc,n),null);
						return r;
					}
					bool readLater(Id[] names){ return iota(i+1,statements.length).any!(k=>!dead[k]&&!noop(statements[k])&&names.any!(n=>reads(statements[k],n))); }
					auto p=replacing(s)?null:projection(s,sc,drop);
					auto witnesses=declaredWitnesses(s);
					if(p&&!definedNames(p).length&&!changedNames(s).length&&!readLater(functions[i]~witnesses)) p=null; // (only the definitions of local functions that no later statement mentions)
					p=withoutUnused(p);
					void consider(Expression p){
						auto pnames=definedNames(p),pchanges=changed[i].filter!(n=>!drop.canFind(n)).array; // (all of the others, see `projection`)
						auto receives=cast(DefineExp)s&&cast(CallExp)unwrap((cast(DefineExp)s).e2); // (the reversed call receives the classical results, see `callProjection`)
						static if(language==silq) if(cast(WithExp)s&&classifyStatement(s)!=ComputationClass.classical&&lossy[i].length) receives=true; // (the reversal of the body receives the new versions of the variables that it forgets and defines again, see `aliveFor`, also where no later statement that the reversal keeps reads them)
						if((pchanges.length||receives||readLater(pnames~definedFunctions(p)~witnesses))&&valid(pnames,pchanges)){ // (not for later statements whose values no statement uses, see `dead`, e.g., `w:=v+3` after `with { … } do { v:=j*2; for i in 0..2 { forget(v); v:=u+i; } xs[j]:=X(xs[j]); }`, whose reversal would then receive `v`, nor for forgets without values, e.g., `forget(t)` after `with { … } do { t:=move(v); xs[w]:=X(xs[w]); v:=1; }`)
							projections[i]=p;
							projectionChanges[i]=pchanges;
						}
					}
					if(p) consider(p);
					static if(language==silq) if(p&&!projections[i]){ // (without the definitions of variables whose values the reversal receives, which the reversed statement checks, e.g., `w` for `with { … } do { v:=dup(u); w:=u*2; xs[v]:=X(xs[v]); }` that the reversal of an enclosing block recomputes: the classical part reads the received values)
						auto skip=definedNames(p).filter!(n=>after.canFind(n)&&!defined.canFind(n)).array;
						if(skip.length) if(auto q=withoutUnused(projection(s,sc,drop,null,skip))) consider(q);
					}
					if(!projections[i]&&(p||classifyStatement(s)==ComputationClass.classical||drop.length&&projection(s,sc))){ // (also in earlier iterations, e.g., before the variables that the statement changes are excluded; also a statement that has a classical part only with the changes of the variables in `drop`)
						foreach(n;changedAfter[i]) if(!hoisted.canFind(n)&&!innerAt(i,n)&&reads(s,n)&&!blockedAt[i].canFind(n)) blockedAt[i]~=n;
						if(chain(names,changed[i].filter!(n=>!drop.canFind(n))).any!(n=>!after.canFind(n)&&iota(i+1,statements.length).any!(j=>!dead[j]&&reads(statements[j],n)))) // (definitions and changes that the reversals of later statements read, which it computes from the versions before it of the variables that it changes, e.g., `w` and `v` for `with { … } do { w:=v*2; v+=3; }` in a branch, or `u` and `k` for `for i in 0..2 { u+=k; k+=1; }` in a `let` expression that returns `k`)
							foreach(n;drop) if(!innerAt(i,n)&&reads(s,n)&&!blockedAt[i].canFind(n)) blockedAt[i]~=n;
					}
				}
				if(recomputed[i]) hoisted~=names.filter!(n=>!movedIntoItself(s,n)||hoisted.canFind(n)).array; // (not a variable that it only moves into its own new version, whose version the recomputation does not compute, e.g., `v` for `(w,v):=(2,v);` before `v+=1;` in a branch, whose reversal changes `v` back in place)
				else if(projections[i]) hoisted~=definedNames(projections[i]);
			}
			auto more=iota(statements.length).filter!(i=>!dead[i]).map!inPlace.joiner.filter!(n=>hoisted.canFind(n)&&!excluded.canFind(n)&&needed(n)).array;
			static if(language==silq) foreach(i;0..statements.length) if(!recomputed[i]&&!projections[i]&&!dead[i]&&changed[i].any!(n=>copied.canFind(n)&&more.canFind(n))) // (the reversal would not have the versions of the copy after the statement, see `excludedCopied` in `lowerLetDefine`)
				foreach(n;changed[i]) if(!hoisted.canFind(n)&&!innerAt(i,n)&&!blockedAt[i].canFind(n)) blockedAt[i]~=n;
			if(!more.length){
				if(excludedCopied) *excludedCopied=excluded.filter!(n=>copied.canFind(n)).array;
				if(needOld) foreach(n;blockedAt.joiner) if(!needOld.vars.canFind(n)) needOld.vars~=n;
				break;
			}
			excluded~=more;
		}
		Id[] checked=copied.filter!(n=>!excluded.canFind(n)&&given.canFind(n)).array; // (also a copy that no statement changes, e.g., of a classical parameter that a function returns, see `reverseFunction`)
		foreach(i,s;statements){
			auto names=recomputed[i]?chain(definedNames(s),changed[i]).array:projections[i]?chain(definedNames(projections[i]),projectionChanges[i]).array:[];
			checked~=names.filter!(n=>givenAfter(i).canFind(n)).array;
		}
		foreach(e;middle) foreach(id;definedIdentifiers(e)) if(checked.canFind(nameOf(id))){
			id.implicitDup=true;
			id.byRef=false; // (a read, as in `lowerDefine`)
			id.moved=false; // (the classical value is checked, it remains available, as in `lowerDefine`, e.g., `m` of `(x,move(m)):=…` in the reversal of `return (x,move(m));`)
		}
		auto undone=new bool[](statements.length); // (the reversal of an earlier statement reads the version before the change, also that of an update that is reversed itself)
		for(bool more=true;more;){
			more=false;
			foreach(i;0..statements.length) if(recomputed[i]&&!undone[i]&&changed[i].any!(n=>iota(i).any!(j=>!dead[j]&&(!recomputed[j]||undone[j])&&reads(statements[j],n))))
				undone[i]=more=true;
			static if(language==silq) foreach(i;0..statements.length) if(recomputed[i]&&!undone[i]&&(lossy[i].any!(n=>outer.canFind(n))||changed[i].any!(n=>before.canFind(n)))) undone[i]=more=true; // (the reversal of the block ends with the versions before it, which the enclosing block may read)
		}
		static if(language==silq) bool readEarlier(size_t i,Id n){ // (the version before the statement, for the reversal of an earlier statement)
			return iota(i).any!(h=>!dead[h]&&!undoFirst[h]&&(!recomputed[h]||undone[h])&&reads(statements[h],n));
		}
		static if(language==silq) bool neededBefore(size_t i,Id n){ // (the version before the statement, e.g., for the reversal of an earlier statement, or for an enclosing block)
			return outer.canFind(n)||readEarlier(i,n);
		}
		auto hoistedAll=chain(copied,iota(statements.length).map!(i=>recomputed[i]?definedNames(statements[i]):projections[i]?definedNames(projections[i]):[]).joiner).array;
		bool hoistedBefore(size_t k,Id n){ return copied.canFind(n)||iota(k).any!(h=>(recomputed[h]?definedNames(statements[h]):projections[h]?definedNames(projections[h]):[]).canFind(n)); } // (as `hoistedAll`, but only the versions before a statement, e.g., not `v` for `if v%4==3 { forget(v); } else { v+=1; xs[j]:=X(xs[j]); } v:=4;` in a branch, whose reversal needs the version before the conditional)
		auto saves=new Id[][](statements.length); // (the fresh names of the copies, see `headerChanges`)
		static if(language==silq) foreach(i;0..statements.length) if(projections[i]||recomputed[i]&&undone[i]) foreach(h;headers(statements[i])) foreach(x;h.subexpressions) if(auto id=cast(Identifier)x) if(!headerChanges[i].canFind(nameOf(id))&&consumesVariable(projections[i]?projections[i]:statements[i],nameOf(id))) headerChanges[i]~=nameOf(id); // (also the variables of the condition or range that its recomputation consumes, e.g., `v` for `if v%4==2 { for i in 0..3 { forget(v); v:=i; } } else { w+=2; }`, whose reversal evaluates the condition again)
		static if(language==silq) foreach(i;0..statements.length) if(headerChanges[i].length&&(projections[i]||recomputed[i]&&undone[i])&&headerChanges[i].all!(n=>hoistedAll.canFind(n)||before.canFind(n))) saves[i]=headerChanges[i].map!(n=>freshName()).array;
		auto savedValues=new Expression[][](statements.length); // (for a statement that the reversal reverses in place without recomputing its classical part, the right-hand sides of the definitions before it of the variables of its condition or range that only read variables that no statement of the block changes or defines: the copies evaluate them, e.g., `v` for `v:=j+j; if v%4==0 { v+=u; xs[j%4]:=X(xs[j%4]); }` in the body of a `with` statement whose reversal receives `v`)
		static if(language==silq) foreach(i;0..statements.length) if(headerChanges[i].length&&!saves[i].length&&!recomputed[i]&&!projections[i]){
			Expression[] values;
			foreach(n;headerChanges[i]){
				auto h=iota(i).retro.find!(k=>definedNames(statements[k]).canFind(n)||changed[k].canFind(n));
				if(h.empty) break;
				auto de=cast(DefineExp)statements[h.front];
				if(!de||!cast(Identifier)unwrap(de.e1)||changed[h.front].length||classifyStatement(de)!=ComputationClass.classical||de.e2.consumes) break;
				if(de.e2.subexpressions.any!(x=>cast(Identifier)x&&(changedAll.canFind(nameOf(cast(Identifier)x))||local.canFind(nameOf(cast(Identifier)x))&&!invariants.canFind(nameOf(cast(Identifier)x))))) break;
				values~=de.e2;
			}
			if(values.length==headerChanges[i].length){
				saves[i]=headerChanges[i].map!(n=>freshName()).array;
				savedValues[i]=values;
			}
		}
		auto aliveAt=new Id[][](statements.length); // (the variables whose current versions the reversal of a statement sees as recomputed values)
		foreach(n;copied) if(!alive.canFind(n)) alive~=n; // (once, also a variable that the block copies and whose version before it the reversal sees, e.g., `v` for the branch `with { … } do { xs[0]:=X(xs[0]); forget(v); v:=1; w+=2; }` of a conditional whose other branch defines `w` again: otherwise, the reversal of a statement preserves its version twice, see `preserved`)
		foreach(i,s;statements){
			aliveAt[i]=alive;
			auto names=definedNames(s);
			alive=alive.filter!(n=>!names.canFind(n)).array;
			static if(language==silq) if(recomputed[i]&&!early[i]||projections[i]) alive=alive.filter!(n=>!redefined[i].canFind(n)||availableAfter(s,n)).array; // (the recomputation forgets the kept version before the statement, which leaves no new one, e.g., `v` for `with { … } do { v:=1; w:=move(v); }` after `forget(v)`, see `redefined`)
			if(recomputed[i]) alive~=names;
			else if(projections[i]){
				alive~=definedNames(projections[i]);
				static if(language==silq) alive~=aliveAt[i].filter!(n=>names.canFind(n)&&!alive.canFind(n)&&(movedIntoItself(s,n)||projectionChanges[i].canFind(n))&&availableAfter(projections[i],n)).array; // (also a variable that the statement changes and moves into its own new version, e.g., `n` for `with { … } do { n+=1; (z,n):=(t,n); }`, or in a branch, see `definedNames`)
			}else static if(language==silq) alive~=aliveAt[i].filter!(n=>names.canFind(n)&&movedIntoItself(s,n)&&!changed[i].canFind(n)).array; // (the new version of a variable that a statement which the reversal reverses in place moves into itself is the recomputed one, e.g., `v` for `(v,):=(v,)`, which the recomputation of a later definition after `forget(v)` forgets first, see `redefined`)
		}
		static if(language==silq){
			auto shadowed=new Id[][](statements.length); // (kept versions of earlier variables with the names of variables of its own of a statement, which the statement does not see: its recomputation renames its variables, see `renamedLocals`, and the reversal of a conditional or a `with` statement saves the kept versions, see `redefined`)
			foreach(i,s;statements){
				auto escaping=definedNames(s);
				auto projected=projections[i]?definedWithin(projections[i]):null; // (not the variables that only the reversal of the statement defines, e.g., `y` for `for i in 0..2 { y:=X(y); j+=1; }`, whose projection only changes `j`)
				foreach(n;definedWithin(s)) if((aliveAt[i].canFind(n)||(recomputed[i]||projected.canFind(n))&&given.canFind(n)&&!defined.canFind(n)&&!givenAfter(i).canFind(n))&&!escaping.canFind(n)&&!redefined[i].canFind(n)&&!shadowed[i].canFind(n)){ // (also, for a recomputation, the versions from later statements that the reversal receives before it, e.g., `v` for `if c { v:=1; … }` in the body of a `with` statement that defines `v` after it, but not those that it receives afterwards, see `middle`)
					auto avail=outer.canFind(n);
					foreach(t;statements[0..i]) avail=availableAfter(t,n,avail);
					if(!avail||!readsOther(s,n)) shadowed[i]~=n; // (also if the statement does not mention the version before it, which it then does not see, e.g., `v` for `if c { v:=w+1; }` in a branch after `w:=move(v)`, as the version is available only to the reversal)
				}
			}
			bool isLoop(Expression e){
				if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return isLoop(ce.loweredFrom);
				return cast(ForExp)e||cast(RepeatExp)e||cast(WhileExp)e;
			}
			Id[] savedFor(size_t i){
				if(isLoop(statements[i])) return shadowed[i];
				if(auto we=cast(WithExp)statements[i]) return shadowed[i].filter!(n=>definedWithin(we.trans).canFind(n)).array;
				auto ite=cast(IteExp)statements[i];
				return ite&&ite.cond.type&&!ite.cond.type.isClassical()?shadowed[i]:null; // (also if only one of the branches defines it)
			}
			auto saving=iota(statements.length).map!savedFor.array; // (for a loop, the reversal saves them around its reversal, e.g., `v` for `for i in 0..2 { v:=i+j; … }` after `forget(v)`; also for the transformation of a `with` statement and for a conditional with a quantum condition)
			auto copies=new Expression[](statements.length);
			bool lostBy(size_t i,Id n){ // (the recomputation of a statement forgets or moves the version before it, e.g., `v` for `with { … } do { k+=1; for i in 0..2 { forget(v); v:=i; } }`, but not for `with { … } do { k+=1; forget(v); v:=2; }`, whose recomputation renames its own versions, see `recomputation`)
				if(!recomputed[i]) return false;
				if(!copies[i]) copies[i]=recomputation(statements[i],sc);
				return consumesVariable(copies[i],n)&&!availableAfter(copies[i],n);
			}
			auto preserved=new Id[2][][](statements.length); // (copies of the versions before a statement whose reversal does not read copies, see `readsOld`, that its projection forgets or moves and defines again only for itself, which do not count as changes, see `changedNames`, but which the reversals of earlier statements read: the reversal of the statement receives them, e.g., `v` for `with { … } do { xs[0]:=X(xs[0]); k+=1; forget(v); v:=2; }` after `xs[v]:=X(xs[v]);`, see `before`)
			foreach(i;0..statements.length){
				if(projections[i]&&!readsOld(statements[i])){
					auto pc=chain(projectionChanges[i],definedNames(projections[i])).array;
					preserved[i]=aliveAt[i].filter!(n=>!pc.canFind(n)&&!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&consumesVariable(projections[i],n)&&(neededBefore(i,n)||readsBefore(statements[i],n))).map!(n=>cast(Id[2])[n,freshName()]).array; // (also the versions that the reversal of the statement reads, which the projection replaces with its own or forgets, e.g., `v` for `with { … } do { for i in 0..2 { forget(v); v:=i; } k+=1; xs[0]:=X(xs[0]); forget(v); }` after `xs[v]:=X(xs[v]);`, see `classicalPart`, or for `with { … } do { if v%4==0 { forget(v); } else { w+=3; forget(v); v:=j; xs[v%4]:=X(xs[v%4]); } }`, whose reversal reads `v` in the condition)
				}else if(recomputed[i]&&!(undone[i]&&readsOld(statements[i]))) preserved[i]=aliveAt[i].filter!(n=>!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&lostBy(i,n)&&(readEarlier(i,n)||undone[i]&&!lossy[i].length&&readsBefore(statements[i],n))).map!(n=>cast(Id[2])[n,freshName()]).array; // (also the versions that the recomputation of a statement loses, see `lostBy`, if the reversals of earlier statements or of the statement read them, unless the reversal of the statement reads copies of them, see `readsOld`, e.g., `v` for `with { … } do { k+=1; for i in 0..2 { forget(v); v:=i; } }` after `xs[v+k]:=X(xs[v+k]);`, or after `xs[v]:=X(xs[v]);`, where the reversal only recomputes the statement, also in a conditional; not the reversal of a statement with lossy changes, which gives back the versions before it that the recomputation saves, see `oldVersions`)
			}
			bool consumedByProjection(size_t i,Id n){ return projections[i]&&!readsOld(statements[i])&&!changed[i].canFind(n)&&consumesOuterVersion(projections[i],n)&&!availableAfter(projections[i],n); } // (the classical part of the statement, which the reversal recomputes first, forgets the version before it and leaves none, e.g., `v` for `with { … } do { with { … } do { for i in 0..2 { k+=1; forget(v); v:=i; } } xs[0]:=X(xs[0]); }` after which no statement reads `v`)
			Id[] aliveFor(size_t i){ // (the reversal of a `with` statement with quantum operations receives the versions after it of the variables that it forgets or moves and defines again itself, whose versions before it are lost, see `unsupported`; not the versions that the recomputation of the statement loses, unless it receives copies of them, see `preserved`)
				auto we=cast(WithExp)statements[i];
				return aliveAt[i].filter!(n=>!saving[i].canFind(n)&&!(we&&classifyStatement(we)!=ComputationClass.classical&&lossy[i].canFind(n))&&!((lostBy(i,n)||consumedByProjection(i,n))&&!preserved[i].canFind!(o=>o[0]==n))).array;
			}
		}else Id[] aliveFor(size_t i){ return aliveAt[i]; }
		auto oldVersions=new Id[2][][](statements.length); // (copies of the versions before a statement whose classical part is recomputed, for its reversal, see `NeedOld`)
		static if(language==silq) auto consumedOld=new Id[2][][](statements.length); // (copies of the versions before a statement that its reversal consumes, see `reversal`)
		Id[][] consumedBy=new Id[][](statements.length); // (variables in `oldVersions` that do not exist after the recomputed statement, e.g., `v` for `with { … } do { forget(v); if c { v:=1; … } }`, also where it only changes them and forgets them at their last uses, e.g., `v` for `with { … } do { t:=dup(u); v+=1; (w,v):=(j*2,v); }` after `forget(t)`, as its recomputation keeps the forgets of its own variables, see `recomputation`)
		static if(language==silq){
			auto lostAt=new Id[][](statements.length+1); // (local classical variables that a statement, or the end of the block, forgets without their values, and which the reversal of the block does not recompute, e.g., as a later statement changes what their definitions read: the reversal of the block does not restore them, so the reversals of earlier statements cannot read them, see `reversed`, e.g., `v1` for `if c { for i in 0..3 { v2+=1; forget(v1); v1:=2; } }` after `v1:=(v2+j)%4;` in the body of a `with` statement, or `v5` for `v5:=dup(v2); v2+=v5*2;` in a branch)
			Id[] lostReported;
			foreach(j,s;statements) if(!recomputed[j]&&!dead[j]) foreach(n;mentionsOf[j]) if(innerAt(j,n)&&innerFrom[n]<j&&!lostAt[j].canFind(n)&&!availableAfter(s,n)&&!given.canFind(n)&&!hoistedBefore(j,n)&&forgottenUnchecked(s).canFind(n)&&!(projections[j]&&chain(projectionChanges[j],definedNames(projections[j])).canFind(n))) lostAt[j]~=n; // (with a projection, those that it does not recompute, e.g., `v2` for `if c { k+=2; v2+=dup(u); v1+=dup(v0); }` at the last uses of `v1` and `v2`, whose projection only changes `v1`, as `v2:=k+v0` is not recomputed)
			foreach(n;forgotten) if(n in innerFrom&&classicalDefined[innerFrom[n]].canFind(n)&&!given.canFind(n)&&!hoistedAll.canFind(n)&&!lostAt[$-1].canFind(n)) lostAt[$-1]~=n;
		}
		enum redefinitionError="reversal of redefinitions of classical variables not supported yet";
		Expression reversal(size_t i){
			static if(language==silq) if(cast(IterationCount)statements[i]){ // (the versions before the loop are not available, unless an enclosing block recomputes them, see `NeedOld`)
				auto vars=blockedAt.joiner.array;
				auto error=unsupportedReversal((cast(LetExp)(cast(IterationCount)statements[i]).e2).s.s[$-1]);
				if(needOld&&vars.length) needOld.errors~=q(vars,statements[i].loc,error);
				else sc.error(error,statements[i].loc);
				auto r=mk!ErrorExp(statements[i].loc);
				r.setSemError();
				return r;
			}
			static if(language==silq) if(auto fe=cast(ForgetExp)statements[i]) if(fe.val) if(auto id=cast(Identifier)unwrap(fe.var)){
				if(id.type&&id.type.isClassical()&&(aliveAt[i].canFind(nameOf(id))||givenAfter(i).canFind(nameOf(id)))){ // (the forgotten value is recomputed or received, it is checked)
					auto var=id.copy();
					var.moved=false;
					Expression nval=mk!CallExp(fe.val.loc,getDup(fe.val.loc,sc),fe.val.copy(),false,false);
					if(fe.val.type!=fe.var.type){
						nval=new TypeAnnotationExp(nval,fe.var.type,TypeAnnotationType.coercion);
						nval.loc=fe.val.loc;
					}
					auto r=mk!ForgetExp(fe.loc,nval,var);
					return r;
				}
			}
			static if(language==silq) if(auto be=cast(ABinaryExp)statements[i]) if(isOpAssignExp(be)) if(auto id=cast(Identifier)unwrap(be.e1)) if(id.type&&id.type.isClassical()&&!hasExactInverse(be)){ // (e.g., `t*=c`, which loses the value for `c=0`)
				auto n=nameOf(id);
				if(recomputed[i]&&undone[i]){ // (the version before it, which the recomputation saves, replaces the one after it, see `oldVersions`)
					oldVersions[i]=[cast(Id[2])[n,freshName()]];
					auto r=new CompoundExp([]);
					r.loc=be.loc;
					return r;
				}
				if(needOld&&!innerAt(i,n)&&!(enclosingInPlace&&withoutAppended(be))){ // (an enclosing block may recompute it from the version before it, see `NeedOld`)
					if(defer){ if(!needOld.vars.canFind(n)) needOld.vars~=n; } // (otherwise, it is reverted in place, see below)
					else{
						needOld.errors~=q(chain(only(n),blockedAt.joiner.filter!(m=>m!=n)).array,be.loc,"reversal of assignments not supported yet");
						auto r=statements[i].copy();
						r.setSemError();
						return r;
					}
				}
			}
			static if(language==silq) if(unsupported[i].length){
				if(needOld) needOld.errors~=q(chain(unsupported[i],blockedAt.joiner.filter!(m=>!unsupported[i].canFind(m))).array,statements[i].loc,redefinitionError);
				else sc.error(redefinitionError,statements[i].loc);
				auto r=statements[i].copy();
				r.setSemError();
				return r;
			}
			static if(language==silq) if(recomputed[i]&&undone[i]&&readsOld(statements[i])){
				auto lost=aliveAt[i].filter!(n=>!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&lostBy(i,n)&&readEarlier(i,n)).array; // (the reversal of an earlier statement reads the version that the recomputation of a conditional loses, e.g., `v` for `if c { … } else { with { … } do { k+=1; for i in 0..2 { forget(v); v:=i; } forget(v); } }` after `xs[v+k]:=X(xs[v+k]);`: as for lossy changes, the versions before it, which the recomputation saves, replace the ones after it)
				if(lost.length){
					auto names=chain(changed[i],lost).array;
					oldVersions[i]=names.map!(n=>cast(Id[2])[n,freshName()]).array;
					auto copy=recomputation(statements[i],sc);
					consumedBy[i]=names.filter!(n=>!availableAfter(copy,n,!(redefined[i].canFind(n)&&aliveAt[i].canFind(n)&&!early[i]))).array;
					auto r=new CompoundExp([]);
					r.loc=statements[i].loc;
					return r;
				}
			}
			static if(language==silq) if(!recomputed[i]&&!projections[i]){
				auto lost=changed[i].filter!(n=>before.canFind(n)).array; // (the reversal of the block receives the versions before it, see `before`, but the reversal of the statement would change them in place)
				if(lost.length){
					if(needOld) needOld.errors~=q(chain(lost,blockedAt.joiner.filter!(m=>!lost.canFind(m))).array,statements[i].loc,redefinitionError);
					else sc.error(redefinitionError,statements[i].loc);
					auto r=mk!ErrorExp(statements[i].loc);
					r.setSemError();
					return r;
				}
			}
			static if(language==silq) if(projections[i]){
				auto kept=readsOld(statements[i])?[]:readAgain[i].filter!(n=>consumesVariable(projections[i],n)).array; // (the recomputation of the classical part consumes the version that the reversal reads, see `readAgain`, unless the reversal reads a copy of it, e.g., of `v` for `if v { y:=X(y); } else { v:=X(v); n+=1; }`)
				if(kept.length){
					if(needOld) needOld.errors~=q(chain(kept,blockedAt.joiner.filter!(m=>!kept.canFind(m))).array,statements[i].loc,redefinitionError);
					else sc.error(redefinitionError,statements[i].loc);
					auto r=mk!ErrorExp(statements[i].loc); // (not an empty block, which `mergeCompound` drops, nor a copy of the statement, whose analysis would define its variables again)
					r.setSemError();
					return r;
				}
			}
			static if(language==silq) if(lossy[i].length){ // (e.g., `v:=2` after `forget(v)`, or `with { w:=1; } do { forget(v); v:=w+1; }`)
				if(recomputed[i]&&undone[i]){ // (the versions before it of the variables that it changes, which the recomputation saves, replace the ones after it, see `oldVersions`)
					oldVersions[i]=changed[i].map!(n=>cast(Id[2])[n,freshName()]).array;
					auto copy=recomputation(statements[i],sc);
					consumedBy[i]=changed[i].filter!(n=>!availableAfter(copy,n,!(redefined[i].canFind(n)&&aliveAt[i].canFind(n)&&!early[i]))).array; // (the kept version of a variable that it defines again is forgotten before it, see `redefined`, e.g., `v` for `forget(v); with { … } do { v:=w+1; … forget(v); }`, whose recomputation renames its own versions, see `recomputation`)
					auto r=new CompoundExp([]);
					r.loc=statements[i].loc;
					return r;
				}
				bool takenBefore(Id n){ // (a definition consumes the version before it, which the reversal of that definition defines again, e.g., `x` for `(a,b):=x; x:=[b,a];`, see `ofEnclosing`)
					foreach_reverse(h;0..i) if(usesUp(n,statements[h..h+1])){
						auto de=cast(DefineExp)statements[h];
						return de&&!recomputed[h]&&!definedNames(de).canFind(n);
					}
					return false;
				}
				if(!(projections[i]&&readsOld(statements[i]))&&lossy[i].any!(n=>neededBefore(i,n)&&!(redefined[i].canFind(n)&&ofEnclosing(i,n)&&!outer.canFind(n)&&takenBefore(n))&&!(enclosingInPlace&&!recomputed[i]&&!projections[i]&&!outer.canFind(n)&&restoresInPlace(statements[i],n)))){ // (otherwise, its reversal recomputes them on copies, see below)
					auto vars=lossy[i].filter!(n=>!innerAt(i,n)).array;
					foreach(n;blockedAt.joiner) if(!vars.canFind(n)) vars~=n; // (also if only earlier statements need versions before the block, e.g., `n` for `while … { n+=1; } forget(n); n:=3; (n,m):=(m,n);` in the body of a loop)
					if(needOld&&vars.length) needOld.errors~=q(vars,statements[i].loc,redefinitionError); // (an enclosing block may recompute them from the versions before it, see `NeedOld`)
					else sc.error(redefinitionError,statements[i].loc);
					auto r=statements[i].copy();
					r.setSemError();
					return r;
				}
			}
			static if(language==silq) if(!recomputed[i]&&!projections[i]&&replacing(statements[i])){
				auto lost=enclosingInPlace?changed[i].filter!(n=>!innerAt(i,n)).array:null; // (the reversals of the enclosing blocks may need the versions before it, e.g., of `y` for `with { if c { y=y+1; } } do { … }`)
				Expression r;
				if(lost.length){
					if(needOld) needOld.errors~=q(chain(lost,blockedAt.joiner.filter!(m=>!lost.canFind(m))).array,statements[i].loc,unsupportedReversal(statements[i]));
					else sc.error(unsupportedReversal(statements[i]),statements[i].loc);
					r=mk!ErrorExp(statements[i].loc);
					r.setSemError();
				}else{ // (nothing reads them, see above)
					r=new CompoundExp([]);
					r.loc=statements[i].loc;
				}
				return r;
			}
			static if(language==silq) if(auto be=cast(ABinaryExp)statements[i]) if(isOpAssignExp(be)) if(auto id=cast(Identifier)unwrap(be.e1)){
				auto n=nameOf(id);
				if(id.type&&id.type.isClassical()&&(defer||hasExactInverse(be))&&(iota(i).any!(j=>readsBesidesUpdates(statements[j],n))||!copied.canFind(n)&&!statements[0..i].any!(t=>definedNames(t).canFind(n)))){ // (`t=(t-c) coerce !ℕ` for `t+=c`: the reversals of earlier statements see the type from before the update, also those in enclosing blocks)
					if(auto r=revertedUpdate(be,id.type)) return r;
				}
			}
			auto projected=projections[i]?chain(definedNames(projections[i]),projectionChanges[i].filter!(n=>availableAfter(projections[i],n)&&!availableAfter(statements[i],n))).array:undone[i]?definedNames(statements[i]):[]; // (checked by the reversed statement; also the versions after the classical part of the variables that it keeps although the statement forgets them, which the reversed statement changes back, e.g., `k` for `if c { … } else { (xs,k):=let{ k-=1; … } in (xs,k); k+=2; }` at the last use of `k`, see `readsBeforeDefining`)
			static if(language==silq) if(undone[i]){
				if(!copies[i]) copies[i]=recomputation(statements[i],sc);
				projected~=changed[i].filter!(n=>availableAfter(copies[i],n)&&!availableAfter(statements[i],n)).array; // (as for a projection, e.g., `w` for `with { … } do { (s,w):=(dup(n),w); w+=t+s; }` at the last use of `w`)
			}
			static if(language==silq){
				bool changedInPlaceAfter(Id n){ // (only by later statements whose reversals change it back in place, or that move it into its own new version, e.g., `v7` for `with { … } do { v1+=2; v7:=v1+1; }`, which the reversal does not recompute, before `v7+=1`)
					auto js=iota(i+1,statements.length).filter!(j=>!dead[j]&&inPlace(j).canFind(n)).array;
					return js.length&&!usesUp(n,iota(i+1,statements.length).filter!(j=>!js.canFind(j)&&!movedIntoItself(statements[j],n)).map!(j=>statements[j]).array);
				}
				projected~=projections[i]?definedFunctions(projections[i]):undone[i]?functions[i]:null;
				if(!projections[i]&&!recomputed[i]) projected~=definedNames(statements[i]).filter!(n=>excluded.canFind(n)||changedInPlaceAfter(n)).array; // (the reversal of a later statement that changes it in place gives back the version after it, e.g., `v` for `with { … } do { v:=u*2; xs[u]:=X(xs[u]); }` before `v+=j`, see `excluded`)
			}
			static if(language==silq) Id[] receivedAfter(size_t i){ // (not a variable that the statement neither changes nor leaves available if it has no classical part, which an enclosing block would recompute: the reversal of the block receives the version before it, e.g., `v` for `with { … } do { for i in 0..1 { forget(v); v:=i; } xs[0]:=X(xs[0]); v+=j; }` in a branch of a conditional whose other branch updates `v`)
				bool leftOut(){ return classifyStatement(statements[i])!=ComputationClass.classical&&!projection(statements[i],sc); }
				return givenAfter(i).filter!(n=>changed[i].canFind(n)||availableAfter(statements[i],n)||!leftOut()).array;
			}
			else Id[] receivedAfter(size_t i){ return givenAfter(i); }
			NeedOld need;
			auto nerrors=sc.handler.nerrors;
			static if(language==silq) auto drops=unused[i];
			else enum Id[] drops=null;
			static if(language==silq){
				bool replaceable=recomputed[i]&&undone[i]&&onlyClassical(statements[i],true),failed; // (`failed`: the reversal is not supported, e.g., for the nested loop in `if n<9 { i:=0; while i<2 { i+=1; } n+=1; } else { assert(false); }`, but the versions before the statement can replace the ones after it, see below)
				auto errors=sc.handler.nsuppressed;
				if(replaceable) sc.handler.suppress++;
			}
			auto r=reverseStatement(statements[i],sc,unchecked,noImplicitDup,hoistClassical,defer,receivedAfter(i)~projected,aliveFor(i),null,&need,merged,drops);
			static if(language==silq) if(replaceable){
				sc.handler.suppress--;
				failed=sc.handler.nsuppressed!=errors;
				sc.handler.nsuppressed=errors;
			}
			static if(language==silq) Id[] old,lost;
			static if(language==silq) Id[] lostRead(Expression r){ // (versions before it that its classical part loses, but which its reversal reads, e.g., `v` for `with { … } do { for i in 0..2 { forget(v); v:=w+i; w+=v; } forget(v); }`, or for `if c { with { … } do { k+=1; for i in 0..2 { forget(v); v:=k+i; } forget(v); } } else { with { … } do { for i in 0..2 { forget(v); v:=dup(u); } xs[v]:=X(xs[v]); } }`)
				bool lostByPart(Id n){ return projections[i]?consumesVariable(projections[i],n)&&!availableAfter(projections[i],n):lostBy(i,n); }
				return aliveAt[i].filter!(n=>!old.canFind(n)&&!shadowed[i].canFind(n)&&lostByPart(n)&&!preserved[i].canFind!(o=>o[0]==n)&&readsBeforeDefining(r,n,true)).array;
			}
			static if(language==silq) if(replaceable&&(failed||need.vars.length||need.errors.length||lostRead(r).length)&&sc.handler.nerrors==nerrors){ // (a classical statement whose reversal needs more than the recomputation keeps: the versions before it, which the recomputation saves, replace the ones after it, as for lossy changes)
				oldVersions[i]=changed[i].map!(n=>cast(Id[2])[n,freshName()]).array;
				auto copy=recomputation(statements[i],sc);
				consumedBy[i]=changed[i].filter!(n=>!availableAfter(copy,n,!(redefined[i].canFind(n)&&aliveAt[i].canFind(n)&&!early[i]))).array;
				auto e=new CompoundExp([]);
				e.loc=statements[i].loc;
				return e;
			}
			static if(language==silq) if(projections[i]&&!readsOld(statements[i])&&sc.handler.nerrors==nerrors){ // (the reversal of the statement receives copies of them, see `preserved`, e.g., `v` for `with { … } do { with { … } do { for i in 0..2 { forget(v); v:=2; } v:=w+1; } xs[v]:=X(xs[v]); }`, whose reversal then reports the limitation for redefinitions instead of reading a version that it does not have)
				auto more=lostRead(r);
				if(more.length){
					preserved[i]~=more.map!(n=>cast(Id[2])[n,freshName()]).array;
					need=NeedOld.init;
					r=reverseStatement(statements[i],sc,unchecked,noImplicitDup,hoistClassical,defer,receivedAfter(i)~projected,aliveFor(i),null,&need,merged,drops);
				}
			}
			static if(language==silq) if(!recomputed[i]&&!projections[i]&&sc.handler.nerrors==nerrors){ // (its reversal consumes versions before it that the reversals of earlier statements read, e.g., `b` for `with { … } do { with { … } do { for i in 0..3 { forget(a); a:=i+1; forget(b); b:=i*2; } } xs[a]:=X(xs[a]); }` after `xs[b]:=X(xs[b]);`: the recomputation saves copies of them, which replace them after the reversal, as for `oldVersions`)
				consumedOld[i]=aliveAt[i].filter!(n=>!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&readEarlier(i,n)&&consumesVariable(r,n)&&!availableAfter(r,n)).map!(n=>cast(Id[2])[n,freshName()]).array;
			}
			static if(language==silq) if((projections[i]||recomputed[i]&&undone[i])&&readsOld(statements[i])){ // (also a recomputed statement that is reversed in place, e.g., a loop that a conditional in it changes, for earlier statements that read the versions before it)
				auto defines=definedNames(projections[i]?projections[i]:statements[i]).filter!(n=>aliveAt[i].canFind(n)); // (not new variables, which have no version before it, e.g., `r` for `if c { y:=X(y); n+=1; n+=1; r:=n; } else { r:=n; }`)
				auto pc=chain(projections[i]?projectionChanges[i]:changed[i],defines).array;
				if(chain(need.vars,need.errors.map!(e=>e[0]).joiner).any!(n=>pc.canFind(n))||lossy[i].length||projections[i]&&changed[i].any!(n=>consumesVariable(projections[i],n)&&neededBefore(i,n))) foreach(n;pc) if(!old.canFind(n)) old~=n; // (all of them, as the reversal of the statement may need more once it recomputes some, e.g., an update that it would otherwise reverse first; also for changes that it cannot reverse in place, see `lossyChanges`, and where the projection forgets a version before it that it changes on another path and that an enclosing block or the reversal of an earlier statement reads, e.g., `v` for `if v%4==0 { with { … } do { for i in 0..2 { forget(v); v:=i; } w+=j; xs[0]:=X(xs[0]); } } else { v+=2; }` after `xs[v%4]:=X(xs[v%4]);`, where `changes` does not count the definitions again in the body of the `with` statement)
				static if(language==silq) if(projections[i]) foreach(n;aliveAt[i]) if(!old.canFind(n)&&!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&consumesVariable(projections[i],n)&&(neededBefore(i,n)||readsBefore(statements[i],n))) old~=n; // (also the versions before it that the projection forgets or moves, if it defines them again only for itself, which do not count as changes, see `changedNames`, where the reversals of earlier statements or of the statement read them, e.g., `v` for `if c { xs[0]:=X(xs[0]); k+=1; } else { forget(v); v:=2; }` after `xs[v]:=X(xs[v]);`, or for `if v%4==0 { forget(v); xs[0]:=X(xs[0]); } else { with { … } do { w+=3; forget(v); v:=j; xs[v%4]:=X(xs[v%4]); } }`, whose reversal reads `v` in the condition)
				lost=lostRead(r);
				old~=lost;
				if(old.length&&sc.handler.nerrors==nerrors) for(;;){ // (versions before the statement that the projection changes: the reversal of the statement recomputes them on copies)
					oldVersions[i]=old.map!(n=>cast(Id[2])[n,freshName()]).array;
					if(projections[i]) consumedBy[i]=old.filter!(n=>!availableAfter(projections[i],n)).array; // (e.g., `w` for `if c { … } else { with { … } do { forget(w); w:=2; … } }`, after which it is available only if `c` holds)
					else consumedBy[i]=lost;
					need=NeedOld.init;
					r=reverseStatement(statements[i],sc,unchecked,noImplicitDup,hoistClassical,defer,receivedAfter(i)~projected,aliveFor(i),oldVersions[i],&need,merged,drops);
					auto more=lostRead(r);
					if(!more.length) break;
					lost~=more;
					old~=more;
				}
			}
			if(needOld) foreach(n;need.vars) if(!innerAt(i,n)&&!needOld.vars.canFind(n)) needOld.vars~=n;
			foreach(e;need.errors){ // (deferred if an enclosing block may resolve it, also through the other needs of this block)
				auto vars=e[0].filter!(n=>!innerAt(i,n)).array;
				if(needOld) foreach(n;blockedAt.joiner) if(!vars.canFind(n)) vars~=n;
				if(needOld&&vars.length) needOld.errors~=q(vars,e[1],e[2]);
				else sc.error(e[2],e[1]);
			}
			static if(language==silq){
				auto ignored=inPlace(i).filter!(n=>hoistedAll.canFind(n)&&!excluded.canFind(n)&&!needed(n)).array; // (the recomputed versions are not the ones after the statement, but their values do not matter: reverting their updates would only fail, e.g., for `v1` in `if c { v1+=v0; v0+=5; } forget(v1);` in the body of a `with` statement whose reversal receives `v0`, where `v1-v0` can be negative)
				if(ignored.length) r=withoutUpdates(r,ignored);
			}
			return r;
		}
		static if(language==silq) Location[] lostErrors; // (of statements that read lost versions, before the reversals of earlier statements, which may need versions that an enclosing block can provide)
		Expression reversed(size_t i){ // (with the copies of the variables of the condition or range, see `headerChanges`)
			if(headerChanges[i].length&&!saves[i].length){
				auto loc=headers(statements[i])[0].loc;
				Id[] missing; // (variables of enclosing blocks whose versions before the block may allow the reversal to recompute the classical part of the statement, also those that other statements of the block need)
				foreach(n;chain(headerChanges[i],changed[i],changedAfter[i].filter!(n=>reads(statements[i],n)))) if(!hoistedBefore(i,n)&&!innerAt(i,n)&&!missing.canFind(n)) missing~=n;
				foreach(k,b;blockedAt) foreach(n;b) if(!hoistedBefore(k,n)&&!innerAt(k,n)&&!missing.canFind(n)) missing~=n;
				if(needOld&&missing.length) needOld.errors~=q(missing,loc,headerChangeError); // (the reversal of an enclosing block may resolve it)
				else sc.error(headerChangeError,loc);
				auto r=statements[i].copy();
				r.setSemError();
				return r;
			}
			auto r=reversal(i);
			if(saves[i].length) foreach(h;headers(r)) walkIdentifiers(h,(Identifier id){ if(!id.meaning) foreach(j,n;headerChanges[i]) if(id.id==n) id.id=saves[i][j]; });
			static if(language==silq) if(auto lost=iota(i,statements.length+1).map!(j=>lostAt[j]).joiner.filter!(n=>innerFrom[n]<=i&&readsBeforeDefining(r,n,true)).array){ // (the reversal of the statement reads a version that no reversal restores, also one that the statement loses itself, e.g., `v1` for `if c { v0+=dup(v1); v1+=v0+1; }` at the last use of `v1`)
				if(lost.any!(n=>!lostReported.canFind(n))){ // (the last statement that reads it, otherwise the reversal of a later statement reports it)
					auto vars=blockedAt.joiner.array; // (an enclosing block may resolve it with copies of the versions before the block, see `NeedOld`)
					foreach(n;lost) if(!recomputed[innerFrom[n]]) foreach(m;changed[innerFrom[n]]) if(!innerAt(innerFrom[n],m)&&!vars.canFind(m)) vars~=m; // (the reversal does not recompute the statement that defines it, as it changes variables of enclosing blocks, e.g., `w` for `if c { w:=dup(n); } else { w:=n; n:=w+1; }`)
					if(needOld) foreach(e;needOld.errors) vars~=e[0]; // (also those that the reversal of a later statement needs, which then recomputes it, e.g., for `i:=0` before `while i<3 { a:=n; n:=a+1; i+=1; }` in a branch)
					if(needOld&&vars.length) needOld.errors~=q(vars,statements[i].loc,redefinitionError);
					else if(needOld) lostErrors~=statements[i].loc;
					else sc.error(redefinitionError,statements[i].loc);
				}
				lostReported~=lost;
				auto e=mk!ErrorExp(statements[i].loc);
				e.setSemError();
				return e;
			}
			return r;
		}
		Expression[] narrowed(size_t i){ // (with conversions to the types before the statement, see `narrowing`)
			auto r=[reversed(i)];
			static if(language==silq) if(!oldVersions[i].length) r~=statementNarrowings(statements[i],changed[i].filter!(n=>local.canFind(n)||outer.canFind(n)).array); // (not of a variable of an enclosing block whose version before the block its reversal does not see, e.g., `v3` for `for i in 0..3 { forget(v3); v3:=i+v1; v2+=1; }` after `v3:=1;` in the body of a `with` statement that the reversal recomputes and reverts, after which `v3` is not available, see `lostBy`: no reversal reads that version)
			return r;
		}
		Expression[] undoneFirst=iota(statements.length).retro.filter!(i=>undoFirst[i]).map!narrowed.joiner.array;
		Expression[] quantumStatements;
		static if(language==silq) SetX!Id dropped; // (versions that the recomputations of later statements keep, which the reversal of a statement defines again for its own variables, e.g., `v` for `with { … } do { v:=u+1; xs[v]:=X(xs[v]); forget(v); }` before `v:=2;`: the reversals of earlier statements do not see them)
		static if(language==silq) Expression[] restored(size_t i){ // (the copies of the versions before the statement, see `preserved`)
			Expression[] r;
			foreach(o;preserved[i]){
				auto loc=statements[i].loc;
				if(projections[i]&&availableAfter(projections[i],o[0])){ // (the projection keeps a version of its own, e.g., `v` for `with { … } do { for i in 0..2 { forget(v); v:=i; } k+=1; xs[0]:=X(xs[0]); forget(v); }` after `xs[v]:=X(xs[v]);`, see `classicalPart`)
					auto var=mk!Identifier(loc,o[0]);
					auto fe=mk!ForgetExp(loc,var,null);
					r~=fe;
				}
				auto lhs=new Identifier(o[0]),rhs=new Identifier(o[1]);
				lhs.loc=rhs.loc=loc;
				auto de=mk!DefineExp(loc,lhs,rhs);
				r~=de;
			}
			return r;
		}
		foreach_reverse(i;0..statements.length){
			static if(language==silq) if(recomputed[i]&&!undone[i]) quantumStatements~=restored(i); // (for the reversals of earlier statements)
			if(recomputed[i]&&!undone[i]||undoFirst[i]||dead[i]) continue;
			static if(language==silq){
				auto after=i+1<statements.length?aliveAt[i+1]:alive;
				foreach(n;definedWithin(statements[i])) if(!(n in dropped)&&!after.canFind(n)&&iota(i+1,statements.length).any!(k=>recomputed[k]&&!undone[k]&&definedNames(statements[k]).canFind(n)&&!movedIntoItself(statements[k],n))){
					dropped.insert(n);
					auto var=mk!Identifier(statements[i].loc,n);
					auto fe=mk!ForgetExp(statements[i].loc,var,null);
					quantumStatements~=fe;
				}
			}
			static if(language==silq){
				auto saved=saving[i].map!(n=>freshName()).array;
				foreach(k,n;saving[i]){
					auto loc=statements[i].loc;
					auto lhs=new Identifier(saved[k]),var=new Identifier(n),fvar=new Identifier(n);
					lhs.loc=var.loc=fvar.loc=loc;
					auto rhs=mk!CallExp(loc,getDup(loc,sc),var,false,false);
					auto cpy=mk!DefineExp(loc,lhs,rhs);
					auto fe=mk!ForgetExp(loc,fvar,null);
					quantumStatements~=[cast(Expression)cpy,fe];
				}
			}
			auto rev=narrowed(i); // (before the copies: its reversal may need more of them, see `lostRead`)
			static if(language==silq) quantumStatements~=restored(i);
			quantumStatements~=rev;
			static if(language==silq) foreach(o;oldVersions[i]){ // (the version before the statement replaces the one after it)
				auto loc=statements[i].loc;
				auto var=new Identifier(o[0]),lhs=new Identifier(o[0]),rhs=new Identifier(o[1]);
				var.loc=lhs.loc=rhs.loc=loc;
				auto fe=mk!ForgetExp(loc,var,null);
				auto de=mk!DefineExp(loc,lhs,rhs);
				if(!consumedBy[i].canFind(o[0])) quantumStatements~=fe;
				quantumStatements~=de;
			}
			static if(language==silq) foreach(o;consumedOld[i]){
				auto lhs=new Identifier(o[0]),rhs=new Identifier(o[1]);
				lhs.loc=rhs.loc=statements[i].loc;
				auto de=mk!DefineExp(statements[i].loc,lhs,rhs);
				quantumStatements~=de;
			}
			static if(language==silq) foreach(k,n;saving[i]){
				auto loc=statements[i].loc;
				auto lhs=new Identifier(n),rhs=new Identifier(saved[k]);
				lhs.loc=rhs.loc=loc;
				auto de=mk!DefineExp(loc,lhs,rhs);
				quantumStatements~=de;
			}
		}
		Expression[] classicalStatements;
		foreach(i;0..statements.length){
			static if(language==silq) foreach(o;chain(oldVersions[i],preserved[i],consumedOld[i])){
				auto loc=statements[i].loc;
				auto lhs=new Identifier(o[1]),var=new Identifier(o[0]);
				lhs.loc=var.loc=loc;
				auto rhs=mk!CallExp(loc,getDup(loc,sc),var,false,false);
				auto cpy=mk!DefineExp(loc,lhs,rhs);
				classicalStatements~=cpy;
			}
			static if(language==silq) foreach(j,n;saves[i]){
				auto lhs=new Identifier(n),var=new Identifier(headerChanges[i][j]);
				lhs.loc=var.loc=headers(statements[i])[0].loc;
				auto rhs=mk!CallExp(var.loc,getDup(var.loc,sc),savedValues[i].length?reevaluationCopy(savedValues[i][j]):var,false,false);
				auto cpy=mk!DefineExp(var.loc,lhs,rhs);
				classicalStatements~=cpy;
			}
			static if(language==silq) if(recomputed[i]&&!early[i]||projections[i]) foreach(n;redefined[i]) if(aliveAt[i].canFind(n)){ // (the version that the recomputation keeps, see `redefined`)
				auto var=mk!Identifier(statements[i].loc,n);
				auto fe=mk!ForgetExp(statements[i].loc,var,null);
				classicalStatements~=fe;
			}
			static if(language==silq){
				auto received=functions[i].filter!(n=>given.canFind(n)); // (local functions whose definitions the reversal of the enclosing block has recomputed, e.g., `g` for `if b { def g(k:!ℕ)⇒k+n; n=g(n); } else { …; assert(false); }`)
				if(recomputed[i]&&!early[i]) classicalStatements~=renamedLocals(recomputation(statements[i],sc),chain(shadowed[i],received).array);
				else if(projections[i]) classicalStatements~=renamedLocals(projections[i],chain(shadowed[i],received).array);
			}else{
				if(recomputed[i]&&!early[i]) classicalStatements~=recomputation(statements[i],sc);
				else if(projections[i]) classicalStatements~=projections[i];
			}
		}
		static if(language==silq) if(lostErrors.length){
			auto vars=chain(blockedAt.joiner,needOld.errors.map!(e=>e[0]).joiner).array;
			foreach(loc;lostErrors){
				if(vars.length) needOld.errors~=q(vars,loc,redefinitionError);
				else sc.error(redefinitionError,loc);
			}
		}
		auto earlyStatements=iota(statements.length).filter!(i=>early[i]).map!(i=>recomputation(statements[i],sc)).array;
		return earlyStatements~undoneFirst~classicalStatements~middle~quantumStatements;
	}
	Expression reversed(Expression s){
		static if(language==silq) if(auto hs=headers(s)){ // (the reversal would read the version after the change, e.g., for `with { x:=0; if x==0 { x+=1; } } do { … }`)
			auto changed=changedNames(s);
			if(changed.length) foreach(h;hs) if(changed.any!(n=>mentionsVariable(h,n))){
				sc.error(headerChangeError,h.loc);
				auto r=s.copy();
				r.setSemError();
				return r;
			}
		}
		static if(language==silq) auto received=classicalEscapingNames(s).filter!(n=>availableAfter(s,n)).array; // (the inverse of a transformation receives the values after it of the classical variables that it defines in nested blocks: their reversals must not recompute the first versions instead, e.g., for `if c { i:=0; i+=1; } else { i:=2; }`)
		else enum Id[] received=null;
		return reverseStatement(s,sc,unchecked,noImplicitDup,false,defer,received,null,null,null,merged);
	}
	static if(language==silq){
		auto previous=enclosingInPlace;
		enclosingInPlace=true;
		scope(exit) enclosingInPlace=previous;
	}
	return chain(middle,statements.retro.map!reversed).array;
}

static if(language==silq)
private bool consumesArgument(Expression s,scope bool delegate(Id) defined){ // (whether calls of a statement consume a classical variable that it defines before them or that `defined` accepts, whose value the reversed calls need, e.g., `n` for `(y,m):=f(y,n)`)
	Id[] own;
	bool r=false;
	void rec(Expression x){
		if(auto ce=cast(CompoundExp)x) if(ce.loweredFrom) return rec(ce.loweredFrom);
		if(auto de=cast(DefineExp)x){
			rec(de.e2);
			own~=definedNames(de);
			return;
		}
		foreach(c;x.components) rec(c);
		auto ce=cast(CallExp)x;
		if(!ce||ce.isSquare||isPrimitiveCall(ce)) return;
		auto ft=cast(FunTy)ce.e.type;
		if(!ft||ft.isSquare) return;
		auto tpl=ft.isTuple?cast(TupleExp)unwrap(ce.arg):null;
		auto args=tpl?tpl.e:ft.isTuple?[]:[ce.arg];
		if(args.length!=ft.isConst.length||args.length!=ft.isConstForReverse.length) return;
		foreach(i,a;args) if(ft.isConstForReverse[i]&&!ft.isConst[i]) if(auto id=cast(Identifier)unwrap(a)) if(id.type&&id.type.isClassical()&&!id.constLookup&&!id.implicitDup) if(own.canFind(nameOf(id))||defined(nameOf(id))) r=true;
	}
	rec(s);
	return r;
}
static if(language==silq)
Expression[] reverseTransformation(WithExp we,Scope sc,bool unchecked,bool noImplicitDup,scope bool delegate(Id) fromOutside,Id[] locals){ // (the inverse of the transformation of a `with` statement; where the changes of its classical variables cannot be reversed in place, e.g., for `if x==0 { x+=1; }`, it recomputes them, as a reversed function does; `fromOutside`: the variables declared before the statement; `locals`: the classical ones of the transformation that are available after it)
	static if(language==silq){
		PreparedStatements prepared;
		scope(exit) prepared.restore();
		prepared.process(we.trans);
		if(prepared.found) resolveForgets(we.trans);
		ExpandedWiths withs;
		Expression[] expanded(){
			auto consuming=ConsumingReads(we.trans.s);
			return withs.statements(we.trans.s);
		}
		expanded();
		withs.restore();
		if(withs.found){
			auto r=reverseTransformationImpl(we,we.trans.s,sc,unchecked,noImplicitDup,fromOutside,locals,true);
			if(r) return r[0];
			auto stms=expanded();
			scope(exit) withs.restore();
			r=reverseTransformationImpl(we,stms,sc,unchecked,noImplicitDup,fromOutside,locals,true);
			if(r) return r[0];
		}
	}
	return reverseTransformationImpl(we,we.trans.s,sc,unchecked,noImplicitDup,fromOutside,locals,false)[0];
}
static if(language==silq)
private void freshWitnesses(ref Expression[] statements){ // (the definitions that the inverse of a transformation repeats declare other witnesses of unions than the transformation, which are still in scope, e.g., `n₍₀₎` for `b:=[0,1]:!ℕ[];`)
	import ast.looplowering:renameVariables;
	import ast.semantic_:freshWitnessName;
	MapSX!(Id,Id) names;
	foreach(s;statements) foreach(x;s.subexpressions){
		Id[] declared;
		if(auto de=cast(DefineExp)x) declared=de.witnessNames;
		else if(auto ae=cast(AssignExp)x) declared=ae.witnessNames;
		else if(auto oe=cast(OpenExp)x) declared=oe.witnessNames;
		else if(auto ite=cast(IteExp)x) declared=ite.mergeWitnessNames;
		foreach(w;declared) if(w !in names) names[w]=freshWitnessName(w);
	}
	if(names.length) foreach(ref s;statements) s=renameVariables(s,names);
}
static if(language==silq)
private Expression[][] reverseTransformationImpl(WithExp we,Expression[] stms,Scope sc,bool unchecked,bool noImplicitDup,scope bool delegate(Id) fromOutside,Id[] locals,bool attempt){ // (`attempt`: no result instead of errors)
	auto consuming=ConsumingReads(stms);
	Expression[] inverse(bool recompute,Expression[] checks=null,Id[] forgotten=null){
		auto previous=enclosingInPlace;
		scope(exit) enclosingInPlace=previous;
		if(recompute) enclosingInPlace=false;
		static if(language==silq){
			auto recomputes=recomputesTransformation;
			recomputesTransformation=recompute;
			scope(exit) recomputesTransformation=recomputes;
		}
		return reverseStatements(stms,checks,sc,unchecked,noImplicitDup,recompute,false,null,null,null,null,forgotten);
	}
	bool succeeds(ref Expression[] r,bool recompute,Expression[] checks=null,Id[] forgotten=null){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		auto errors=sc.handler.nsuppressed;
		r=inverse(recompute,checks,forgotten);
		return sc.handler.nsuppressed==errors;
	}
	bool loses(size_t i){ // (the last version of a classical variable that earlier statements define or change, e.g., `forget(n);` after `n+=1;`, also at the ends of nested blocks, e.g., for `if c { forget(n); } else { forget(n); }`)
		bool earlier(Id n){ return stms[0..i].any!(s=>definedNames(s).canFind(n)||changedNames(s).canFind(n)); }
		if(auto fe=cast(ForgetExp)stms[i]) return !fe.val&&fe.var.subexpressions.any!(x=>cast(Identifier)x&&(cast(Identifier)x).type&&(cast(Identifier)x).type.isClassical()&&earlier(nameOf(cast(Identifier)x)));
		static if(language==silq){
			foreach(x;stms[i].subexpressions) if(auto ite=cast(IteExp)x) if(branchVersions(ite).any!earlier) return true;
			return forgottenUnchecked(stms[i]).any!(n=>!availableAfter(stms[i],n)&&earlier(n))||consumesArgument(stms[i],&earlier);
		}
		else return false;
	}
	Expression[] r;
	if(!iota(stms.length).any!loses&&succeeds(r,false)) return [r];
	auto inBody=changedNames(we.bdy)~definedWithin(we.bdy);
	bool recomputable(Expression s){ // (from the versions before the `with` statement, which are only available if neither the transformation nor the body changes them, e.g., not for `a:=n; n:=a+1;`, nor for `x:=n;` before `do { n+=1; }`)
		auto classical=classicalEscapingNames(s);
		if(chain(definedNames(s).filter!(n=>classical.canFind(n)),changedNames(s)).any!fromOutside) return false;
		return !s.subexpressions.any!((x){
			auto id=cast(Identifier)x;
			return id&&id.type&&id.type.isClassical()&&inBody.canFind(nameOf(id))&&fromOutside(nameOf(id));
		});
	}
	if(!stms.all!recomputable) return attempt?null:[inverse(false)]; // (it reports the errors)
	Id[] unused; // (the variables that the body does not mention: their values after it are not needed, e.g., `i` for `if n<9 { i:=0; while i<n { …; i+=1; } } else { assert(false); }`)
	static if(language==silq){
		SetX!Id mentioned;
		walkIdentifiers(we.bdy.copy(),(Identifier id){ mentioned.insert(id.id); });
		unused=locals.filter!(n=>n !in mentioned).array;
	}
	Id[][] attempts=[[]];
	if(unused.length) attempts~=unused;
	foreach(forgotten;attempts) if(succeeds(r,true,null,forgotten)){
		int recomputes(Expression[] r,Id n){ // (-1 if it reads the version after the body, 1 if it computes the variable again, 0 otherwise, e.g., for a variable of the body of a `do`-`while` loop)
			foreach(s;r){
				if(readsBeforeDefining(s,n,true)) return -1;
				if(definedNames(s).canFind(n)) return 1;
			}
			return 0;
		}
		auto names=locals.sort!((a,b)=>a.str<b.str).filter!(n=>recomputes(r,n)>=0).array;
		auto loc=we.trans.loc;
		Expression[] saves,checks;
		foreach(n;names){ // (of the versions after the body, which are the recomputed ones unless the body changes them)
			if(!inBody.canFind(n)||!recomputes(r,n)){
				saves~=mk!ForgetExp(loc,mk!Identifier(loc,n),null);
				continue;
			}
			auto saved=freshName(),var=mk!Identifier(loc,n);
			var.moved=true;
			saves~=mk!DefineExp(loc,mk!Identifier(loc,saved),var);
			checks~=mk!ForgetExp(loc,mk!Identifier(loc,saved),mk!Identifier(loc,n));
		}
		if(!checks.length||succeeds(r,true,checks,forgotten)&&names.all!(n=>recomputes(r,n)>=0)){
			static if(language==silq){
				freshWitnesses(r);
				auto inTrans=stms.map!classicalEscapingNames.joiner.array,definedInBody=definedWithin(we.bdy);
				Id[] leftover; // (variables that the transformation consumes itself, but that the inverse computes again)
				foreach(s;r) foreach(n;definedNames(s)) if(inTrans.canFind(n)&&!locals.canFind(n)&&!fromOutside(n)&&!definedInBody.canFind(n)&&!leftover.canFind(n)) leftover~=n;
				foreach(n;leftover){
					auto available=false;
					foreach(s;r) available=availableAfter(s,n,available);
					if(available) r~=mk!ForgetExp(loc,mk!Identifier(loc,n),null);
				}
			}
			return [saves~r];
		}
	}
	return attempt?null:[inverse(false)]; // (it reports the errors)
}

Expression stripElaborationCoercions(Expression e){ // re-derive pattern coercions against current types in the adjoint
	if(auto tae=cast(TypeAnnotationExp)e){
		auto inner=stripElaborationCoercions(tae.e);
		if(tae.fromElaboration){
			inner.loc=tae.loc;
			return inner;
		}
		if(tae.unresolvedT){ // re-resolve wildcards against current types
			tae.t=tae.unresolvedT.copy();
			tae.unresolvedT=null;
		}
		tae.e=inner;
		return tae;
	}
	if(auto ce=cast(CatExp)e){
		ce.e1=stripElaborationCoercions(ce.e1);
		ce.e2=stripElaborationCoercions(ce.e2);
	}
	if(auto te=cast(TupleExp)e) foreach(ref x;te.e) x=stripElaborationCoercions(x);
	if(auto ve=cast(VectorExp)e) foreach(ref x;ve.e) x=stripElaborationCoercions(x);
	return e;
}

LetExp functionValue(FunctionDef fd,bool analyzedLambdas=false){ // (the value that a function definition defines, `let { def fresh(…)…; } in fresh`; `analyzedLambdas`: see `Expression.CopyArgs.analyzedLambdas`)
	auto fresh=freshName();
	Expression.CopyArgs cargs={rename: new Expression.CopyArgs.Rename(fd, fresh) };
	static if(language==silq){
		cargs.analyzedLambdas=analyzedLambdas;
		cargs.mapExp=(Expression x,ref Expression.CopyArgs args){ // (its implicit copies stay copies, also where the captured variable, e.g., the unpacked parameter `xs` of a reversed function, is a local variable, which the last use in the function would move otherwise)
			auto id=cast(Identifier)x;
			if(!id||!id.implicitDup||!id.type||id.type.isClassical()||!fd.scope_) return null;
			auto r=id.copy();
			r.implicitDup=false;
			return cast(Expression)mk!CallExp(id.loc,getDup(id.loc,fd.scope_),r,false,false);
		};
	}
	auto nfd=fd.copy(cargs);
	if(nfd.body_&&!nfd.params.any!(p=>p.name&&p.name.id==fd.name.id)){ // (the recursive references that the renaming misses: those of a definition that is not analyzed yet, and those within lambdas, which are copied from their original definitions)
		foreach(id;nfd.body_.freeIdentifiers) if(id.id==fd.name.id) id.id=fresh;
		import ast.substitute:updateLambdaDefinitions;
		updateLambdaDefinitions(nfd.body_);
	}
	auto nname=mk!Identifier(fd.name.loc,fresh);
	nfd.name=nname;
	auto stm=new CompoundExp([cast(Expression)nfd]);
	stm.loc=fd.loc;
	auto res=mk!Identifier(fd.loc,fresh);
	auto r=mk!LetExp(fd.loc,stm,res);
	return r;
}

Expression keptReads(Expression e){ // (a copy of the right-hand side of an update, which the reversal evaluates again, that does not consume classical variables, as the reversals of earlier statements may still change them, e.g., `n` for `(n,m):=(m,n); m+=f(n);` at the last use of `n`)
	static if(language==silq){
		Expression.CopyArgs cargs;
		cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
			auto id=cast(Identifier)x;
			if(!id||!id.moved||!id.type||!id.type.isClassical()) return null;
			auto r=id.copy();
			r.moved=false;
			return cast(Expression)r;
		};
		return e.copy(cargs);
	}else return e.copy();
}

Expression revertedUpdate(ABinaryExp be,Expression type){ // (`t=(t-c) coerce τ` for `t+=c`, or `null` for updates by `xor`; `type`: the type before the update)
	Expression val=null;
	if(cast(AddAssignExp)be) val=new SubExp(be.e1.copy(),keptReads(be.e2));
	else if(cast(SubAssignExp)be) val=new AddExp(be.e1.copy(),keptReads(be.e2));
	else if(cast(MulAssignExp)be) val=new DivExp(be.e1.copy(),keptReads(be.e2));
	else if(cast(DivAssignExp)be) val=new MulExp(be.e1.copy(),keptReads(be.e2));
	if(!val) return null;
	val.loc=be.loc;
	return mk!AssignExp(be.loc,be.e1.copy(),mk!TypeAnnotationExp(be.loc,val,type,TypeAnnotationType.coercion));
}

static if(language==silq)
private void keepOuterVersions(CompoundExp b,Id[] names,Scope sc){ // (the reversal `b` of a branch under quantum control forgets or defines classical variables from outside again, e.g., `v` around the reversal of a statement that has a variable of its own with this name: it does so with copies, as they would not be available after the conditional otherwise)
	import ast.looplowering:visitStm;
	Id[2][] old;
	foreach(n;names){
		bool changed=false;
		void target(Expression e){
			e=unwrap(e);
			if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) target(c);
			else if(auto vec=cast(VectorExp)e) foreach(c;vec.e) target(c);
			else if(auto ce=cast(CatExp)e){ target(ce.e1); target(ce.e2); }
			else if(auto idx=cast(IndexExp)e) target(idx.e);
			else if(auto sl=cast(SliceExp)e) target(sl.e);
			else if(auto id=cast(Identifier)e) if(!id.meaning&&id.id==n) changed=true;
		}
		visitStm(b,(Expression x){
			if(auto fe=cast(ForgetExp)x) foreach(v;forgottenVariables(fe)) target(v);
			else if(auto de=cast(DefineExp)x) target(de.e1);
			else if(auto ae=cast(AssignExp)x) target(ae.e1);
			else if(auto be=isOpAssignExp(x)) target(be.e1);
			else if(auto id=cast(Identifier)x) if(id.moved&&!id.meaning&&id.id==n) changed=true;
		});
		if(changed) old~=[n,n];
	}
	if(old.length) b.s=copiesOf(b,old,null,b.loc,sc)~b.s;
}

static if(language==silq)
private Expression checkedValues(Expression e,Id[] alive){ // (the right-hand side `e` of a definition, which reads the classical variables that the reversal recomputes, as for `m:=n;`: it checks the values that it receives for them, e.g., for `n` in `t:=(x,n);`)
	static Expression inner(Expression e){ return cast(TypeAnnotationExp)e?inner((cast(TypeAnnotationExp)e).e):e; }
	bool checked(Expression e){
		e=inner(e);
		if(auto tpl=cast(TupleExp)e) return tpl.e.any!checked;
		auto id=cast(Identifier)e;
		return id&&id.type&&id.type.isClassical()&&!id.implicitDup&&alive.canFind(nameOf(id));
	}
	Expression[] tuples(Expression e){ // (the value itself or the arguments of a call for parameters that also have quantum components, whose values the reversed call returns, e.g., `(x,n)` in `t:=f((x,n));`)
		e=inner(e);
		auto ce=cast(CallExp)e;
		if(!ce) return cast(TupleExp)e?[e]:null;
		auto ft=ce.isSquare?null:cast(FunTy)ce.e.type;
		auto tpl=ft&&ft.isTuple?cast(TupleExp)inner(ce.arg):null;
		if(!ft||(ft.isTuple?!tpl||tpl.length!=ft.nargs:ft.nargs!=1)) return null;
		return iota(ft.nargs).filter!(i=>!ft.isConstForReverse[i]).map!(i=>inner(tpl?tpl.e[i]:ce.arg)).filter!(a=>!!cast(TupleExp)a).array;
	}
	if(!tuples(e).any!checked) return e;
	Expression.CopyArgs cargs={preserveSemantic: true};
	auto r=e.copy(cargs);
	void read(Expression e){
		e=inner(e);
		if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) read(c);
		else if(checked(e)) e.implicitDup=true;
	}
	foreach(t;tuples(r)) read(t);
	return r;
}
Expression reverseStatement(Expression e,Scope sc,bool unchecked,bool noImplicitDup,bool hoistClassical=false,bool defer=false,Id[] given=null,Id[] alive=null,Id[2][] old=null,NeedOld* needOld=null,bool merged=false,Id[] unused=null){ // (`unused`: variables that the statement defines and that the code after it does not use, see `unused` in `reverseStatements`; `old`: the copies of the versions of variables before the statement, on copies of which its reversal recomputes them; `needOld`: the variables whose versions before the statement its reversal would need, see `NeedOld`)
	enum flags=LowerDefineFlags.createFresh|LowerDefineFlags.reverseMode;
	if(!e) return e;
	Expression error(){
		auto res=e.copy();
		res.setSemError();
		return res;
	}
	static if(language==silq) if(!cast(FunctionDef)e) foreach(x;e.subexpressions) if(auto le=cast(LambdaExp)x){ // (as for a local function, see below, e.g., `y:=(λ()⇒move(v))();`)
		auto captureAnnotation=le.fd.ftype?le.fd.ftype.captureAnnotation:le.fd.getCaptureAnnotation();
		if(captureAnnotation>CaptureAnnotation.const_){
			sc.error("reversal of `moved` quantum variable capturing not supported yet",le.loc);
			return error();
		}
	}
	if(auto ce=cast(CallExp)e){
		if(string prim=isPrimitiveCall(ce)){
			switch(prim) {
				case null:
				default:
					break;
				case "print","dump":
					return e.copy();
			}
		}
		auto te=new TupleExp([]);
		te.type=unit;
		te.loc=ce.loc;
		static if(language==silq){
			if(auto id=cast(Identifier)unwrap(ce.e)){
				if(isBuiltIn(id)){
					switch(id.name){
						case "__show","__query":
							return lowerDefine!flags(te,te,ce.loc,sc,unchecked,noImplicitDup,defer);
						default:
							break;
					}
				}
			}
		}
		return lowerDefine!flags(ce,te,ce.loc,sc,unchecked,noImplicitDup,defer);
	}
	if(auto ce=cast(CompoundExp)e){
		static if(language==silq) if(ce.loweredFrom) return reverseStatement(ce.loweredFrom,sc,unchecked,noImplicitDup,hoistClassical,defer,null,null,old,needOld,merged,unused);
		auto hoist=hoistClassical||ce.blscope_&&!ce.isSemError(); // (classical locals of a nested block are recomputed in its reversal)
		Id[] excludedOld;
		static if(language==silq) auto stmts=ce.blscope_?uncomputationOf(ce.entryUncomputation,ce.blscope_.forgottenVarsOnEntry,ce.loc)~ce.s~uncomputationOf(ce.exitUncomputation,ce.blscope_.forgottenVars,ce.loc):ce.s; // (the reversal recomputes the quantum variables that it forgets, see `resolveForgets`)
		else auto stmts=ce.s;
		auto res=new CompoundExp(reverseStatements(stmts,[],sc,unchecked,noImplicitDup,hoist,defer,given.filter!(n=>!old.canFind!(o=>o[0]==n)).array,alive,old.map!(o=>o[0]).array,&excludedOld,forgottenNames(ce)~unused,needOld,merged)); // (it recomputes the variables in `old` on copies, also those whose versions after it the reversal received)
		res.loc=ce.loc;
		static if(language==silq) if(old.length){
			foreach(o;old) if(o[0]==o[1]&&excludedOld.canFind(o[0])){ // (the reversal would start from the version after the changes, which does not exist, see `branchVersions`)
				sc.error(format("reversal of change of classical variable `%s` that is not available afterwards not supported yet",o[0]),ce.loc);
				return error();
			}
			bool mentioned(Id n){
				bool r=false;
				foreach(s;res.s) walkIdentifiers(s,(Identifier id){ if(!id.meaning&&id.id==n) r=true; },true);
				return r;
			}
			auto needed=old.filter!(o=>o[0]!=o[1]||mentioned(o[0])).array; // (the version before the statement may not be available, e.g., for the inverse of `if q{ m+=1; y:=X(y); }`, which does not need it)
			res.s=copiesOf(res,needed,excludedOld,ce.loc,sc)~res.s;
		}
		foreach(s;res.s) propErr(s,res);
		return res;
	}
	if(auto ite=cast(IteExp)e){
		static if(language==silq) Id[2][] versions(CompoundExp branch){
			if(!branch) return old;
			return old~branchVersions(ite,branch).filter!(n=>!old.canFind!(o=>o[0]==n)).map!(n=>cast(Id[2])[n,n]).array;
		}else Id[2][] versions(CompoundExp branch){ return old; }
		auto then=cast(CompoundExp)reverseStatement(ite.then,sc,unchecked,noImplicitDup,hoistClassical,defer,given,alive,versions(ite.then),needOld,true,unused);
		assert(!!then);
		auto othw=cast(CompoundExp)reverseStatement(ite.othw,sc,unchecked,noImplicitDup,hoistClassical,defer,given,alive,versions(ite.othw),needOld,true,unused);
		assert(!!othw==!!ite.othw);
		static if(language==silq) if(ite.cond.type&&!ite.cond.type.isClassical()) foreach(b;only(then,othw)) if(b) keepOuterVersions(b,alive.filter!(n=>!given.canFind(n)).array,sc);
		static if(language==silq){ // (the reversal of a branch starts from the version that the merge widens, see `narrowing`)
			auto names=changedNames(ite).filter!(n=>!old.canFind!(o=>o[0]==n)).array; // (not of the variables whose versions before the statement the reversals of the branches recompute on copies, which they read instead, see `copiesOf`)
			then.s=branchNarrowings(ite,ite.then,names,given)~then.s;
			if(othw) othw.s=branchNarrowings(ite,ite.othw,names,given)~othw.s;
		}
		auto cond=reevaluationCopy(ite.cond);
		if(old.length) walkIdentifiers(cond,(Identifier id){ if(!id.meaning) foreach(o;old) if(id.id==o[0]) id.id=o[1]; }); // (the condition reads the versions before the statement)
		auto res=mk!IteExp(ite.loc,cond,then,othw);
		propErr(then,res);
		if(othw) propErr(othw,res);
		return res;
	}
	if(auto we=cast(WithExp)e){
		Expression.CopyArgs cargs;
		Id[] keep; // (the variables that the transformation defines or that its inverse restores)
		static if(language==silq){
			foreach(x;we.trans.subexpressions) if(cast(DefineExp)x) keep~=definedNames(x);
			if(we.itrans) keep~=definedNames(we.itrans);
		}
		static if(language==silq) cargs.mapExp=(Expression x,ref Expression.CopyArgs args){ // (a lowered loop is copied as the loop, which is lowered again)
			if(auto ce=cast(CompoundExp)x){
				if(ce.loweredFrom) return ce.loweredFrom.copy(args);
				bool outerForget(Expression t){ // (e.g., at the last use of a variable of the enclosing block: the reversals of earlier statements may still read it)
					auto fe=cast(ForgetExp)t;
					if(!fe||fe.val||!fe.var.type||!fe.var.type.isClassical()) return false;
					foreach(y;fe.var.subexpressions) if(auto id=cast(Identifier)y) if(keep.canFind(nameOf(id))) return false;
					return true;
				}
				if(ce.s.any!outerForget){
					auto r=mk!CompoundExp(ce.loc,ce.s.filter!(t=>!outerForget(t)).map!(t=>t.copy(args)).array);
					return cast(Expression)r;
				}
			}
			if(auto id=cast(Identifier)x) if(id.moved&&!keep.canFind(nameOf(id))){ // (as above)
				auto r=id.copy();
				r.moved=false;
				return cast(Expression)r;
			}
			return null;
		};
		auto trans=we.trans.copy(cargs);
		static if(language==silq) if(we.isIndices&&we.trans.s.all!(s=>cast(DefineExp)s&&(cast(DefineExp)s).e1.type&&(cast(DefineExp)s).e1.type.isClassical())) noImplicitDup=true; // (the reversal of the replacement of a classical component changes it back in place, it does not check a recomputed value, e.g., for `x[1]:=X(x[1])` in `with { y:=X(y); } do { x[1]:=X(x[1]); }`)
		auto bdy=cast(CompoundExp)reverseStatement(we.bdy,sc,unchecked,noImplicitDup,hoistClassical,defer,given,alive,null,needOld,merged,unused);
		assert(!!bdy);
		static if(language==silq){ // (the classical variables of its own that the body defines, but whose recomputations the reversal of the body keeps: it forgets them at its end, as the body does not have a scope of its own, e.g., `v` for `with { … } do { v:=w+1; xs[w%4]:=X(xs[w%4]); u:=move(v); }`, also if the body leaves them available, but the reversal does not receive them, e.g., `v` for `with { … } do { xs[2]:=X(xs[2]); v:=u*2; }` before `t:=v+j;`, whose value no statement uses, such that the reversal of an earlier statement may define `v` again; not versions of earlier ones, nor ones whose versions before it the reversal of the enclosing block recomputes, which the reversal of the body restores, e.g., `v` for `w:=move(v); with { … } do { v:=u+1; … forget(v); }`)
			Id[] leftover;
			Expression[] restored; // (the definitions of the transformations of nested `with` statements, whose inverses restore their variables, which `availableAfter` does not see: they count only where the body does not leave them available)
			foreach(x;we.bdy.subexpressions) if(auto iwe=cast(WithExp)x){
				foreach(y;iwe.trans.subexpressions) if(cast(DefineExp)y) restored~=y;
				if(iwe.itrans) foreach(y;iwe.itrans.subexpressions) if(cast(DefineExp)y) restored~=y;
			}
			foreach(x;we.bdy.subexpressions) if(auto de=cast(DefineExp)x) foreach(id;definedIdentifiers(de)){
				auto n=nameOf(id);
				if(id.type&&id.type.isClassical()&&!leftover.canFind(n)&&!keep.canFind(n)&&(!restored.any!(y=>y is x)||!availableAfter(we.bdy,n))&&!readsBeforeDefining(we.bdy,n,true)&&!alive.canFind(n)&&availableAfter(bdy,n,false)&&!writtenBack(we.bdy,n)) leftover~=n;
			}
			if(leftover.length){
				Expression[] forgets;
				foreach(n;leftover){
					auto var=mk!Identifier(we.loc,n);
					auto fe=mk!ForgetExp(we.loc,var,null);
					forgets~=fe;
				}
				auto nbdy=mk!CompoundExp(bdy.loc,bdy.s~forgets);
				bdy=nbdy;
			}
		}
		auto res=new WithExp(trans,bdy);
		res.isIndices=we.isIndices;
		if(we.itrans&&we.isIndices) res.itrans=we.itrans.copy(cargs); // (otherwise, the inverse of the copied transformation is derived again, for the context of the reversal)
		res.loc=we.loc;
		propErr(trans,res);
		propErr(bdy,res);
		return res;
	}
	if(auto ret=cast(ReturnExp)e){
		sc.error("reversing early returns not supported yet",ret.loc);
		return error();
	}
	if(auto fd=cast(FunctionDef)e){
		if(defer){ // TODO
			sc.error("cannot reverse function definition within `let` pattern",fd.loc);
			return error();
		}
		auto captureAnnotation=fd.ftype?fd.ftype.captureAnnotation:fd.getCaptureAnnotation();
		if(captureAnnotation>CaptureAnnotation.const_){
			sc.error("reversal of `moved` quantum variable capturing not supported yet",fd.loc);
			return error();
		}
		assert(!!fd.name);
		auto gid=mk!Identifier(fd.loc,fd.name.name);
		if(captureAnnotation!=CaptureAnnotation.const_){ // (no quantum captures, nothing to uncompute)
			auto res=mk!ForgetExp(fd.loc,gid,null);
			return res;
		}
		auto res=new ForgetExp(gid,functionValue(fd));
		res.isStatement=true;
		res.loc=fd.loc;
		return res;
	}
	// TODO: DatDecl?
	if(auto ce=cast(CommaExp)e) assert(0);
	if(auto de=cast(DefineExp)e){
		if(de.isSwap) return de.copy(); // TODO: ok?
		static if(language==silq) if(!defer) if(auto le=cast(LambdaExp)unwrap(de.e2)) if(auto id=cast(Identifier)unwrap(de.e1)){
			auto captureAnnotation=le.fd.ftype?le.fd.ftype.captureAnnotation:le.fd.getCaptureAnnotation();
			if(captureAnnotation==CaptureAnnotation.none){ // (no quantum captures, nothing to uncompute)
				auto nid=mk!Identifier(id.loc,nameOf(id));
				auto res=mk!ForgetExp(de.loc,nid,null);
				return res;
			}
		}
		Expression nrhs=stripElaborationCoercions(de.e1.copy()); // re-derive pattern coercions against current types
		if(de.e1.type!=de.e2.type){
			nrhs=new TypeAnnotationExp(nrhs,de.e2.type,TypeAnnotationType.coercion);
			nrhs.loc=de.e1.loc;
			nrhs.type=de.e2.type;
		}
		static if(language==silq) return lowerDefine!flags(noImplicitDup?de.e2:checkedValues(de.e2,alive),nrhs,de.loc,sc,unchecked,noImplicitDup,defer,old,needOld);
		else return lowerDefine!flags(de.e2,nrhs,de.loc,sc,unchecked,noImplicitDup,defer,old,needOld);
	}
	if(auto ae=cast(AssignExp)e){
		static if(language==silq) sc.error(unsupportedReversal(ae),ae.loc);
		else sc.error("reversal of functions containing assignments not supported yet",ae.loc);
		return error();
	}
	if(isOpAssignExp(e)){
		auto be=cast(ABinaryExp)e;
		assert(!!be);
		if(!defer){ // no type information is available for unanalyzed statements
			assert(!!be.e2.type);
			if(be.e1.type.isClassical()){ // (reverted in place, as in the reversal of a `let` expression, see `reversal` in `reverseStatements`)
				if(!hasExactInverse(be)){
					static if(language==silq) if(auto r=withoutAppended(be)) return r;
					sc.error("reversal of assignments not supported yet",be.loc);
					return error();
				}
			}else if(!isInvertibleOpAssignExp(be)){
				if(be.e2.type.hasClassicalComponent()){
					sc.error("reversal of assignments not supported yet",be.loc);
					return error();
				}
				sc.error("reversal of implicit forgets not supported yet",be.loc);
				return error();
			}
			static if(language==silq) if(ExpandedWiths.expanding) if(auto id=cast(Identifier)unwrap(be.e1)) if(id.type.isClassical()) if(auto r=revertedUpdate(be,id.type)) return r; // (the statements before it can read a new version, whose type the update would change, e.g., `n` for `with { … } do { (z,n):=let{ n+=1; t:=X(y); } in (t,n); }`)
		}
		if(auto ae=cast(AddAssignExp)e){
			auto res=mk!SubAssignExp(ae.loc,ae.e1.copy(),keptReads(ae.e2));
			return res;
		}
		if(auto ae=cast(SubAssignExp)e){
			auto res=mk!AddAssignExp(ae.loc,ae.e1.copy(),keptReads(ae.e2));
			return res;
		}
		if(auto me=cast(MulAssignExp)e){
			auto r=mk!DivAssignExp(me.loc,me.e1.copy(),keptReads(me.e2));
			return r;
		}
		if(auto de=cast(DivAssignExp)e){
			auto r=mk!MulAssignExp(de.loc,de.e1.copy(),keptReads(de.e2));
			return r;
		}
		if(auto ae=cast(CatAssignExp)e){
			if(!cast(Identifier)ae.e1){
				sc.error("reversal of concatenation to non-identifier not supported yet",ae.loc);
				return error();
			}
			if(defer&&!ae.e2.knownLength(true)){ // TODO
				sc.error("cannot reverse `~=` of unknown length within `let` pattern",ae.loc);
				return error();
			}
			auto nlhs=mk!CatExp(ae.loc,ae.e1.copy(),ae.e2);
			nlhs.type=ae.e1.type;
			auto nrhs=ae.e1;
			return lowerDefine!flags(nlhs,nrhs,ae.loc,sc,unchecked,noImplicitDup,defer);
		}
		static if(language==silq) if(auto le=blockUpdate(e)) return lowerLetDefine(le,null,be.loc,sc,old,needOld,be);
		if(auto ae=cast(BitXorAssignExp)e) return reevaluationCopy(ae);
		if(auto ae=cast(XorAssignExp)e) return reevaluationCopy(ae);
		sc.error("reversal not supported yet",e.loc);
		return error();
	}
	static if(language==silq) Expression iterationsFromOld(Expression loop,CompoundExp lbdy,Identifier var,ForRange rng,Expression num){ // (each reversed iteration recomputes the versions before it from the versions before the loop, on copies, as its reversal reads them, see `NeedOld`)
		void renameOld(Expression x){ walkIdentifiers(x,(Identifier id){ if(!id.meaning) foreach(o;old) if(id.id==o[0]) id.id=o[1]; },true); }
		auto p=projection(loop,sc,changedNames(loop).filter!(n=>!old.canFind!(o=>o[0]==n)).array);
		auto pbdy=cast(ForExp)p?(cast(ForExp)p).bdy:cast(RepeatExp)p?(cast(RepeatExp)p).bdy:null;
		if(!pbdy) return null;
		auto iold=old.map!(o=>cast(Id[2])[o[0],freshName()]).array;
		auto bdy=cast(CompoundExp)reverseStatement(lbdy,sc,unchecked,noImplicitDup,hoistClassical,defer,null,null,iold,needOld,true);
		assert(!!bdy);
		Expression[] s;
		foreach(k,o;old){
			auto lhs=new Identifier(iold[k][1]),src=new Identifier(o[1]);
			lhs.loc=src.loc=loop.loc;
			auto rhs=mk!CallExp(loop.loc,getDup(loop.loc,sc),src,false,false);
			auto cpy=mk!DefineExp(loop.loc,lhs,rhs);
			s~=cpy;
		}
		walkIdentifiers(pbdy,(Identifier id){ if(!id.meaning) foreach(o;iold) if(id.id==o[0]) id.id=o[1]; },true);
		if(var&&var.name=="_") var=null;
		auto it=new Identifier(var?var.id:freshName());
		it.loc=var?var.loc:loop.loc;
		auto cur=mk!Identifier(it.loc,it.id);
		Expression first; // (the iterations before the current one)
		if(rng){
			auto nvar=mk!Identifier(it.loc,freshName());
			if(var) walkIdentifiers(pbdy,(Identifier id){ if(!id.meaning&&id.id==var.id) id.id=nvar.id; },true);
			auto left=rng.left.copy(),step=rng.step?rng.step.copy():null;
			renameOld(left);
			if(step) renameOld(step);
			first=new ForExp(nvar,null,ForAggregate(ForRange(rng.leftExclusive,left,step,true,cur)),pbdy);
		}else first=new RepeatExp(cur,pbdy);
		first.loc=loop.loc;
		s~=first;
		auto nbdy=mk!CompoundExp(bdy.loc,s~bdy.s);
		ForRange range;
		if(rng) range=rng.copyReversed();
		else{
			auto zero=constantExp(0);
			zero.loc=num.loc;
			range=ForRange(false,zero,null,true,num.copy()).copyReversed();
		}
		range.componentsImpl((Expression x){ renameOld(x); return 0; });
		auto res=mk!ForExp(loop.loc,it,null,ForAggregate(range),nbdy);
		propErr(bdy,res);
		return res;
	}
	if(auto fe=cast(ForExp)e){
		auto aggrRev=fe.aggr.copyReversed();
		if(!aggrRev){
			sc.error("reversal of aggregate not supported yet",fe.aggr.loc);
			return error();
		}
		static if(language==silq) if(old.length&&!fe.pattern) if(auto r=iterationsFromOld(fe,fe.bdy,fe.var,fe.aggr.isRange(),null)) return r;
		auto bdy=cast(CompoundExp)reverseStatement(fe.bdy,sc,unchecked,noImplicitDup,hoistClassical,defer,null,null,null,needOld,true);
		assert(!!bdy);
		auto res=mk!ForExp(fe.loc,fe.var?fe.var.copy():null,fe.pattern?fe.pattern.copy():null,aggrRev,bdy);
		propErr(bdy,res);
		return res;
	}
	if(auto we=cast(WhileExp)e){
		static if(language==silq) sc.error(unsupportedReversal(we),we.loc);
		else sc.error("reversal of while loops not supported yet",we.loc);
		return error();
	}
	static if(language==silq) if(auto dw=cast(DoWhileExp)e){
		sc.error(unsupportedReversal(dw),dw.loc);
		return error();
	}
	if(auto re=cast(RepeatExp)e){
		static if(language==silq) if(old.length) if(auto r=iterationsFromOld(re,re.bdy,null,ForRange.init,re.num)) return r;
		auto bdy=cast(CompoundExp)reverseStatement(re.bdy,sc,unchecked,noImplicitDup,hoistClassical,defer,null,null,null,needOld,true);
		assert(!!bdy);
		auto res=mk!RepeatExp(re.loc,re.num.copy(),bdy);
		propErr(bdy,re);
		return res;
	}
	if(auto oe=cast(ObserveExp)e) enforce(0);
	if(auto oe=cast(CObserveExp)e) enforce(0);
	if(auto ae=cast(AssertExp)e) return reevaluationCopy(ae);
	if(auto fe=cast(ForgetExp)e){
		auto tpl=new TupleExp([]);
		tpl.type=unit;
		tpl.loc=fe.loc;
		return lowerDefine!flags(fe,tpl,fe.loc,sc,unchecked,noImplicitDup,defer);
	}
	sc.error("reversal unsupported",e.loc);
	return error();
}

