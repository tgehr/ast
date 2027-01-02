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
	static if(language==silq){
		if(!e.type||!(e.isQfree()||isRun(e))||e.consumes) return false;
		if(e.subexpressions.all!(x=>!x.type||x.type.isClassical())) return true;
		Expression[] aggregates; // (whose classical components it reads)
		foreach(x;e.subexpressions) for(auto y=x;availableClassicalComponent(x);){
			if(auto idx=cast(IndexExp)y) y=idx.e;
			else if(auto sl=cast(SliceExp)y) y=sl.e;
			else if(auto fe=cast(FieldExp)y) y=fe.e;
			else break;
			aggregates~=y;
		}
		if(aggregates.length&&e.subexpressions.all!(x=>!x.type||x.type.isClassical()||aggregates.canFind!(y=>y is x))) return true;
		return e.type.isClassical()&&e.subexpressions.all!((x){ // (a `qfree` expression with a classical value only reads the classical parts of quantum values, e.g., the length of `f(x)` for `size(f(x))` with `const x:𝔹[]`)
			if(cast(LetExp)x||cast(VectorForExp)x||cast(FunctionDef)x||cast(LambdaExp)x&&!x.type.isClassical()) return false;
			auto id=cast(Identifier)x;
			if(!id||!id.type||id.type.isClassical()) return true;
			return id.meaning&&(id.constLookup||id.implicitDup)&&(cast(FunctionDef)id.meaning||isAvailable(id));
		});
	}
	else return true;
}
static if(language==silq) private bool isAvailable(Identifier id){ // (a quantum variable that is available wherever the function runs: a `const` parameter or a capture)
	auto source=id.meaning.canonicalSource;
	if(auto p=cast(Parameter)source) if(p.isConst) return true;
	return id.scope_&&source.scope_&&cast(VarDecl)source&&id.scope_.getFunction() !is source.scope_.getFunction();
}
static if(language==silq) private bool availableClassicalComponent(Expression e){ // (of a quantum value that is available wherever the function runs, also at the start of its reversal, e.g., `t[1]` for `const t:𝔹×!ℕ`)
	auto fe=cast(FieldExp)e; // (e.g., `x.length` for `const x:𝔹[]`)
	if(!cast(IndexExp)e&&!cast(SliceExp)e&&!fe||!e.type||!e.type.isClassical()) return false;
	auto id=fe&&cast(Identifier)unwrap(fe.e)?cast(Identifier)unwrap(fe.e):getIdFromComponent(fe?fe.e:e);
	return id&&id.meaning&&isAvailable(id);
}
static if(language==silq) private bool isRun(Expression e){ // (a call of a function that `SeparatedResults.ran` makes, which uncomputes the quantum results of the function that it runs, also their phases)
	auto ce=cast(CallExp)unwrap(e);
	auto id=ce&&!ce.isSquare?cast(Identifier)unwrap(ce.e):null;
	auto fd=id&&id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null;
	return fd&&Id.s!"silq-run" in fd.attributes;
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

static if(language==silq){
private Expression[] componentIndices(Expression e){ // (the indices of a component or a slice, the outermost one first)
	e=unwrap(e);
	if(auto sl=cast(SliceExp)e) return componentIndices(sl.e)~sl;
	if(auto idx=cast(IndexExp)e) return componentIndices(idx.e)~idx.a;
	return null;
}
Expression readsChangedPart(Expression e,CompoundExp[] blocks){ // (a length of an array or another classical part of a quantum value that the classical expression `e` reads, e.g., `xs[0].length`, if the blocks may change it, e.g., with `xs[0]:=xs[0]~[0:𝔹];`, or `null`; the code after the blocks cannot evaluate `e` again)
	import ast.semantic_:getIdFromComponent;
	if(!e||!e.type||!e.type.isClassical()||!e.isSemCompleted()) return null;
	auto statements=blocks.filter!(b=>!!b).map!(b=>cast(Expression)b).array;
	static bool quantum(Identifier id){ return id&&id.type&&!id.type.isClassical()&&id.meaning&&cast(VarDecl)id.meaning&&!id.meaning.isToplevelDeclaration(); }
	static bool mayOverlap(Expression[] a,Expression[] b){ // (components with different constant indices are different)
		foreach(k;0..min(a.length,b.length)){
			if(cast(SliceExp)a[k]||cast(SliceExp)b[k]) continue;
			auto x=a[k].asIntegerConstant(true),y=b[k].asIntegerConstant(true);
			if(x&&y&&x.get()!=y.get()) return false;
		}
		return true;
	}
	static bool differ(Identifier before,Expression after,Expression[] statements){ // (whether the types show that a value of the type `after`, which the statements define, can have other sizes or classical components than `before`)
		if(!before.type||!after||after.hasClassicalComponent()) return true;
		if(before.type==after) return false;
		bool isBefore(Expression e){
			auto id=cast(Identifier)unwrap(e);
			return id&&id.meaning&&before.meaning&&id.meaning.canonicalSource is before.meaning.canonicalSource;
		}
		foreach(s;statements) foreach(x;s.subexpressions){ // (the value before, opened, e.g., as `𝔹^n₍₀₎` for `xs[0]:=g(xs[0])` with `xs:𝔹[][]` and `g[n:!ℕ](x:𝔹^n):𝔹^n`)
			if(auto oe=cast(OpenExp)x) if(oe.witnesses.length&&oe.type&&oe.type==after&&isBefore(oe.e)) return false;
			if(auto de=cast(DefineExp)x) if(de.witnesses.length&&de.e1.type&&de.e1.type==after&&isBefore(de.e2)) return false;
		}
		return true;
	}
	bool changed(Identifier id,Expression[] read,bool length){ // (`length`: only the length of the component is read)
		auto name=nameOf(id);
		if(usesUp(name,statements)){
			bool defined=false;
			foreach(s;statements) foreach(x;s.subexpressions) if(auto de=cast(DefineExp)x) foreach(d;definedIdentifiers(de)) if(nameOf(d)==name){
				defined=true;
				if(differ(id,d.type,statements)) return true;
			}
			if(!defined) return true;
		}
		foreach(s;statements) foreach(x;s.subexpressions){
			if(auto de=cast(DefineExp)x) if(de.isSwap&&id.type.hasClassicalComponent()) foreach(r;de.replacements) if(r.previous&&r.previous.name&&r.previous.name.id==name) return true;
			auto we=cast(WithExp)x;
			if(!we||!we.isIndices||!we.itrans) continue;
			foreach(y;we.trans.subexpressions) if(auto de=cast(DefineExp)y){ // (`t:=xs[0];` for the component that the statement replaces)
				auto component=getIdFromComponent(de.e2);
				if(!component||nameOf(component)!=name) continue;
				auto replaced=componentIndices(de.e2);
				if(length&&replaced.length>read.length||!mayOverlap(read,replaced)) continue;
				foreach(t;definedIdentifiers(de)) if(usesUp(nameOf(t),[cast(Expression)we.bdy])){
					Expression after=null; // (the type of the value that is written back)
					foreach(z;we.itrans.subexpressions) if(auto back=cast(DefineExp)z) if(auto value=cast(Identifier)unwrap(back.e2)) if(nameOf(value)==nameOf(t)) after=value.type;
					if(differ(t,after,[cast(Expression)we.bdy])) return true;
				}
			}
		}
		return false;
	}
	Expression rec(Expression e){
		if(cast(FunctionDef)e||cast(LambdaExp)e){
			foreach(id;e.freeIdentifiers) if(quantum(id)&&changed(id,[],false)) return id;
			return null;
		}
		auto x=unwrap(e);
		auto fe=cast(FieldExp)x;
		auto length=fe&&fe.f.name=="length";
		auto value=length?fe.e:x;
		auto id=cast(Identifier)unwrap(value);
		if(!id) id=getIdFromComponent(value);
		if(quantum(id)){
			auto read=componentIndices(value);
			if(changed(id,read,length)) return length?x:value;
			foreach(i;read){
				if(auto sl=cast(SliceExp)i){ foreach(b;only(sl.l,sl.r)) if(auto r=rec(b)) return r; }
				else if(auto r=rec(i)) return r;
			}
			return null;
		}
		foreach(c;x.components) if(auto r=rec(c)) return r;
		return null;
	}
	return rec(e);
}
private Expression knownValue(Expression e){ // (of a classical expression that reads a quantum value, in terms of classical variables, e.g., `n₍₀₎=2` for `size(x)=2` with `x:𝔹^n₍₀₎`, or `null`)
	if(!e.type||!e.type.isClassical()||!e.isSemCompleted()||isClassicalExp(e)) return null;
	auto value=e.eval();
	if(withinTransformation&&value.freeIdentifiers.any!(id=>id.meaning&&lostWitness(id.meaning))) return null;
	return value !is e&&value.type&&isSubtype(value.type,e.type)&&isClassicalExp(value)?value:null;
}
private Expression reevaluatedHeader(Expression e,CompoundExp[] blocks,string what,Scope sc){ // (the condition of an `if` statement or a bound of a loop, `what`, for the reversal, which evaluates it after the blocks; `null` after an error)
	if(auto part=readsChangedPart(e,blocks)){
		if(auto value=knownValue(e)) return value.copy();
		auto length=cast(FieldExp)part;
		sc.error(format("%s cannot evaluate %s again, as the statement changes %s`%s`",reversedCode,what,length?"":"the sizes or the classical components of ",part),e.loc);
		return null;
	}
	return reevaluationCopy(e);
}
private bool infersWitnesses=false; // (the reversal under construction infers the square-bracket arguments of calls that mention witnesses which the function declares again, see `localWitness`)
private bool localWitness(Declaration d){ // (of a value that the code of a function opens, which its reversal opens elsewhere; not one of a `const` parameter, which the reversed function has as well)
	if(!isUnionWitness(d)) return false;
	auto fd=d.scope_?d.scope_.getFunction():null;
	return !fd||!fd.params.any!(p=>p.isConst&&p.witnesses.any!(w=>w is d));
}
private Id[] lostWitnesses; // (those that nested blocks of the transformation of a `with` statement declare, e.g., the body of a loop, and that its inverse does not have)
private Id[] nestedBlockWitnesses(Expression e,bool nested=false){
	if(auto ce=cast(CompoundExp)e){
		if(ce.loweredFrom) return nestedBlockWitnesses(ce.loweredFrom,nested); // (the inverse reverses the loop)
		return ce.s.map!(s=>nestedBlockWitnesses(s,nested)).joiner.array;
	}
	Id[] r;
	if(nested) declaredWitnesses(e,(Id w){ r~=w; });
	auto we=cast(WithExp)e;
	foreach(c;e.components) if(cast(CompoundExp)c) r~=nestedBlockWitnesses(c,nested||!we||!we.isIndices&&c is we.bdy); // (the transformation of a `with` statement is not a block of its own, as the reversal runs it again, nor is the body where the statement replaces a component)
	return r;
}
private bool infersSizes=false; // (the reversal of a function under construction infers all sizes again that the analysis inferred, also those that it knows, see `reverseFunction`)
private @property bool hasOtherSizes(){ return infersSizes||withinTransformation&&resizedByBody; }
private bool lostWitness(Declaration d,bool opened=false){ // (`opened`: by an argument of a call that is reversed)
	if(withinTransformation) return isUnionWitness(d)&&lostWitnesses.canFind(d.getId);
	return (opened||infersWitnesses)&&localWitness(d)||lostWitnesses.length&&isUnionWitness(d)&&lostWitnesses.canFind(d.getId);
}
private bool mentionsLostWitness(Expression type){
	return type&&type.freeIdentifiers.any!(id=>id.meaning&&lostWitness(id.meaning));
}
private bool unknownWidths(Expression type){ // (of registers in values of the type, or lengths of vectors)
	if(auto it=isFixedIntTy(type)) return !it.bits.asIntegerConstant(true);
	if(auto vt=cast(VectorTy)type) return !vt.num.asIntegerConstant(true)||unknownWidths(vt.next);
	if(auto tt=type.isTupleTy()) return iota(tt.length).any!(i=>unknownWidths(tt[i]));
	return false;
}
private bool opensArguments(CallExp ce){ // (the square-bracket arguments that the analysis inferred mention witnesses of values that the arguments open, e.g., `n₍₀₎` in `g[n₍₀₎](p[0],y)` for `p:𝔹[][]`: a reversed call infers them again)
	auto sq=cast(CallExp)ce.e;
	return sq&&sq.isSquare&&!ce.isSquare&&(ce.argumentsFirst||ce.inferredArguments)&&(hasOtherSizes||sq.arg.freeIdentifiers.any!(id=>id.meaning&&lostWitness(id.meaning,ce.argumentsFirst)));
}
private bool infersAgain(Expression arguments){ // (see `CallExp.inferredArguments`)
	return hasOtherSizes||onlyTypes(arguments)||arguments.freeIdentifiers.any!(id=>id.meaning&&lostWitness(id.meaning));
}
}
bool validDefLhs(LowerDefineFlags flags)(Expression olhs,Scope sc,bool unchecked,bool noImplicitDup){
	bool validDefEntry(Expression e){
		static if(language==silq) if(cast(Identifier)e&&(cast(Identifier)e).copied) return false;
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
			if(opensArguments(ce)) return false;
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
		static if(language==silq&&flags&LowerDefineFlags.reverseMode) bool definesClassical(size_t i){ return isOnlyClassical(tpl.e[i].type)&&!ft.argTy(i).isClassical(); } // (a classical value for a quantum parameter: the reversal has the value and forgets the argument, e.g., `a:!𝔹` in `f(a,1,y)` for `f:𝔹×!𝔹×𝔹 !→mfree 𝔹`)
		else enum definesClassical=(size_t i)=>false;
		return iota(ft.nargs).all!(i=>ft.isConstForReverse[i]||validDefEntry(tpl.e[i])&&!definesClassical(i));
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
	bool weakened=false; // (`returnType` is a supertype of the type of the result)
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
		return weakened||!(equal(ft.isConst,constForReverse)&&equal(constIndices,only(0))&&equal(movedIndices,only(1))&&ft.annotation==Annotation.mfree);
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
		Expression ce1=mk!CallExp(loc,f.copy,narg,ft.isSquare,false);
		if(weakened) ce1=mk!TypeAnnotationExp(loc,ce1,returnType.copy(),TypeAnnotationType.annotation);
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
			static if(language==silq&&reverseMode){
				void readInputs(Expression e,Expression o){ // (the reversal does not consume the classical variables that nested calls in the arguments of a reversed call consume, as the reversals of earlier statements may still change them, e.g., `k` in `(y,l):=f(y,g(k));` after `k=k%2;`)
					if(auto tpl=cast(TupleExp)e){
						foreach(i,ne;tpl.e) readInputs(ne,(cast(TupleExp)o).e[i]);
						return;
					}
					if(cast(Identifier)unwrap(e)||!o.type||!o.type.isClassical()) return;
					foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) id.moved=false;
				}
				void reversedCalls(Expression e,Expression o){
					if(auto tae=cast(TypeAnnotationExp)e) reversedCalls(tae.e,(cast(TypeAnnotationExp)o).e);
					else if(auto tpl=cast(TupleExp)e){ foreach(i,ne;tpl.e) reversedCalls(ne,(cast(TupleExp)o).e[i]); }
					else if(auto ce=cast(CallExp)e){
						readInputs(ce.arg,(cast(CallExp)o).arg);
						reversedCalls(ce.arg,(cast(CallExp)o).arg);
					}
				}
				reversedCalls(nlhs,olhs);
			}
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
		if(captureAnnotation>CaptureAnnotation.const_&&!withinTransformation) if(auto r=lowerClosureDefine(le.fd,rhs,loc,sc)) return res=r;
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
				return res=lowerLetDefine(le,rhs,loc,sc,old,needOld,null,unchecked,noImplicitDup);
			}
		}
	}
	static if(language==silq&&reverseMode) if(auto tae=cast(TypeAnnotationExp)olhs) if(tae.type&&tae.e.type&&!tae.type.isClassical()){ // (a classical value that becomes quantum, e.g., `n:uint[2]` for `n:!uint[2]`: the reversal has the classical value and forgets the quantum one)
		if(isOnlyClassical(tae.e.type)){
			auto value=cast(TypeAnnotationExp)lhs;
			foreach(x;value.e.subexpressions) if(auto id=cast(Identifier)x) if(!id.constLookup||id.moved){ // (a read, also for `a:=b:𝔹;` at the last use of `b`)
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
	static if(language==silq&&reverseMode) if(auto tae=cast(TypeAnnotationExp)olhs) if(tae.type&&tae.e.type&&!tae.type.isClassical()&&!cast(UnionTy)tae.e.type&&!cast(ArrayTy)tae.e.type){ // (a value that gets a union or an array type, e.g., for `x:=g(x):⋃[n:!ℕ]. uint[n];`)
		auto ce=cast(CallExp)tae.e;
		if(ce&&opensArguments(ce)&&(cast(UnionTy)tae.type||cast(ArrayTy)tae.type)) return res=lowerDefine!flags(ce,orhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld); // (the reversed call opens the value)
		if(mentionsLostWitness(tae.e.type)||hasOtherSizes&&(cast(UnionTy)tae.type||cast(ArrayTy)tae.type)) return res=lowerDefine!flags(tae.e,orhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld); // (the reversed code does not know its sizes)
		if(cast(UnionTy)tae.type&&!typeExplicitConversion(tae.type,tae.e.type,TypeAnnotationType.coercion)){ // (the run checks the widths of the value)
			auto value=mk!TypeAnnotationExp(orhs.loc,rhs,tae.e.type,TypeAnnotationType.coercion);
			value.checksWidth=true;
			return res=lowerDefine!flags(tae.e,value,loc,sc,unchecked,noImplicitDup,defer,old,needOld);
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
		bool lowered=cast(LetExp)bare||cast(IteExp)bare&&olhs.isSemCompleted()||defer&&olhs.isSemCompleted()&&consumesLet(bare); // (a `let` expression, as above, or an analyzed conditional, also with type annotations or as an argument: their blocks may forget variables that the reversal recomputes, see below)
	}else enum lowered=false;
	if(defer&&!cast(ForgetExp)olhs&&!lowered){
		static if(language==silq){
			auto deferred=withPatternLengths(reevaluationCopy(olhs),olhs); // (keeps implicit duplications of analyzed statements)
			if(auto ce=cast(CallExp)deferred) ce.checkReverse&=!unchecked;
			return res=new DefineExp(deferred,rhs);
		}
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
			auto forgets=vec.subexpressions.any!(x=>cast(ForgetExp)x&&!(cast(ForgetExp)x).val||cast(CompoundExp)x&&((cast(CompoundExp)x).entryUncomputation.length||(cast(CompoundExp)x).exitUncomputation.length)); // (e.g., for `a:=[u==1,v]` at the last use of `u`, see `resolveForgets`)
			auto closures=reverseMode&&vec.e.any!(e=>!!cast(LambdaExp)unwrap(e)); // (their captures are known only for the analyzed ones)
			auto entries=createFresh&&(forgets||closures||iota(vec.e.length).any!repeated)?vec.e:(cast(VectorExp)reevaluationCopy(vec)).e; // (analyzed entries are defined one by one, the last one first, see `validDefLhs`, e.g., for the inverse of `a:=[u,u]`, which moves `u` at its last use, and which the other entry checks)
			void addTypes(Expression copy_,Expression analyzed){
				auto ct=cast(TupleExp)unwrap(copy_),at=cast(TupleExp)unwrap(analyzed);
				if(ct&&at&&ct.length==at.length){
					foreach(k;0..ct.length) addTypes(ct.e[k],at.e[k]);
					return;
				}
				if(auto ce=cast(CallExp)unwrap(copy_)) if(!ce.e.type) if(auto ace=SeparatedResults.callOf(analyzed)) ce.e.type=ace.e.type;
			}
			if(entries !is vec.e) foreach(i,e;entries) addTypes(e,vec.e[i]); // (the function may not be available at `sc`, e.g., an entry of a vector of closures)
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
				static if(language==silq) if(cast(UnionTy)tae.e.type&&!typeExplicitConversion(tae.type,tae.e.type,TypeAnnotationType.coercion))
					return lowerDefine!flags(tae.e,orhs,loc,sc,unchecked,noImplicitDup,defer,old,needOld); // (the variable gets the type of the annotation, e.g., `𝔹[]^3` instead of `⋃[n:!ℕ]. (𝔹^n)^3`)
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
		static if(language==silq&&reverseMode){ // (one known length determines the other one: the reversal does not have the witnesses that the analyzed code declares, e.g., for `r` in `r:=r~[q];` in a loop)
			static bool local(Expression l){ return l&&l.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning)); }
			if(l2&&!local(l2)&&local(l1)) l1=null;
			else if(l1&&!local(l1)&&local(l2)) l2=null;
			if(l1&&l2&&hasOtherSizes){ // (e.g., `x:=[0:𝔹]~x;`: the length of the other part determines the one of `x`)
				static bool moves(Expression e){ // (a part that is not computed from classical values only)
					foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(!id.constLookup&&!id.implicitDup) return true;
					return false;
				}
				if(moves(ce.e2)&&!moves(ce.e1)) l2=null;
				else if(moves(ce.e1)&&!moves(ce.e2)) l1=null;
			}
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
			stmts=lowerDefine!flags(ne2,use2,loc,sc,unchecked,noImplicitDup)~stmts; // (first, as for tuples, e.g., for `vector(n,x)~[x]`, whose first part reads `x`)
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
			static if(language==silq) reportForget(fe,sc);
			else sc.error("reversal of implicit forget not supported",fe.loc);
			return error();
		}
		auto tpl=cast(TupleExp)rhs;
		enforce(!tpl||tpl.length==0);
		auto val=fe.val;
		static if(language==silq) if(fe.unconverted) val=fe.unconverted;
		static if(language==silq) if(auto tae=fe.convertedValue&&!fe.unconverted?cast(TypeAnnotationExp)val:null) if(tae.type&&tae.e.type&&tae.type.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))){ // (the reversal does not have the witnesses that the type of the variable mentions, e.g., `n₍₀₎` for `(q,ks):=g(q,n); forget(ks=ls);` with `ks:!ℕ^(n₍₀₎+1)`: a value whose type is as precise keeps its type, as the coercion would lose the relation between the lengths, which the reversal of the definition of the variable needs)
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
		static if(language==silq) bool ofKnownLength=fe.var.type&&fe.var.type.freeIdentifiers.any!(id=>id.meaning in PreparedStatements.knownLengths);
		else enum ofKnownLength=false;
		if((nval.type!=fe.var.type||ofKnownLength)&&!opens&&val is fe.val){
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
		if(opensArguments(ce)){
			auto nce=mk!CallExp(ce.loc,(cast(CallExp)ce.e).e,ce.arg,false,ce.isClassical_);
			nce.checkReverse=ce.checkReverse;
			ce=nce;
		}else static if(reverseMode) if(ce.type&&!ce.type.isClassical()&&unknownWidths(ce.type)&&!(cast(TypeAnnotationExp)orhs&&(cast(TypeAnnotationExp)orhs).checksWidth)){ // (the value can have a union type here, e.g., a component that the definition replaced)
			auto sq=cast(CallExp)ce.e;
			if(sq&&sq.isSquare&&ce.type.freeIdentifiers.all!(id=>id.meaning&&id.meaning.isToplevelDeclaration()||sq.arg.freeIdentifiers.any!(x=>x.id==id.id))){
				auto value=mk!TypeAnnotationExp(orhs.loc,orhs,ce.type,TypeAnnotationType.coercion);
				value.checksWidth=true;
				value.type=ce.type;
				orhs=value;
			}
		}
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
		static if(reverseMode) newrhs.reversed=true;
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
		if(vfe.clauses) foreach(x;VectorForExp.clauseStatements(vfe.fe,vfe.clauses)) if(auto fe=cast(ForExp)x) if(!fe.aggr.isRange){
			sc.error("vector comprehension on definition left-hand side with further clauses can only iterate over ranges",fe.aggr.loc);
			return error();
		}
		if(auto range=vfe.fe.aggr.isRange){
			auto restId=mk!Identifier(orhs.loc,freshName());
			auto restDef=mk!DefineExp(loc,restId,rhs);
			auto nfe=vfe.fe.copy();
			renameBinders(nfe,vfe.clauses,sc);
			auto block=VectorForExp.innermost(nfe,vfe.clauses);
			auto xId=mk!Identifier(block.s[0].loc,freshName());
			auto xTpl=new TupleExp([cast(Expression)xId]);
			xTpl.loc=xId.loc;
			auto peelLhs=mk!CatExp(xId.loc,xTpl,restId.copy());
			auto restUse=restId.copy();
			restUse.moved=true;
			auto peel=mk!DefineExp(xId.loc,peelLhs,restUse);
			auto bodyLhs=block.s[0];
			SetX!Id loopVarNames;
			foreach(x;VectorForExp.clauseStatements(nfe,vfe.clauses)) if(auto fe=cast(ForExp)x){
				if(fe.var) loopVarNames.insert(fe.var.id);
				if(fe.pattern) fe.pattern.freeVarsImpl((id){ loopVarNames.insert(id.id); return 0; });
			}
			bodyLhs=dupVariableUses(bodyLhs,loopVarNames,sc);
			auto xUse=xId.copy();
			xUse.moved=true;
			auto bodyDef=mk!DefineExp(bodyLhs.loc,bodyLhs,xUse);
			block.s=[cast(Expression)peel,bodyDef];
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
			auto nerrors=sc.handler.errorsHere;
			auto dthen=branch(ite.then,noImplicitDup);
			auto dothw=branch(ite.othw,noImplicitDup);
			if(noImplicitDup&&sc.handler.errorsHere==nerrors){ // (a branch cannot restore a variable that the other one does not restore: then both forget the copies of their implicit duplications instead, e.g., of `w` in `if c then w else e`)
				SetX!Id outer;
				foreach(id;ite.freeIdentifiers) outer.insert(nameOf(id));
				auto rthen=definedNames(dthen).filter!(n=>n in outer).array,rothw=definedNames(dothw).filter!(n=>n in outer).array;
				if(!rthen.all!(n=>rothw.canFind(n))||!rothw.all!(n=>rthen.canFind(n))){
					dthen=branch(ite.then,false);
					dothw=branch(ite.othw,false);
				}
			}
			static if(language==silq&&(flags&LowerDefineFlags.reverseMode)){ // (a classical value that one branch only checks, as it is known, is known in the other one as well, e.g., `n` in `if c then (x,n) else (H(x),n)`)
				SetX!Id classical;
				foreach(x;ite.subexpressions) if(auto id=cast(Identifier)x) if(id.type&&id.type.isClassical()) classical.insert(nameOf(id));
				auto nthen=definedNames(dthen),nothw=definedNames(dothw);
				foreach(i,d;[dthen,dothw]) foreach(id;definedIdentifiers(d,true)) if(nameOf(id) in classical&&!(i?nthen:nothw).canFind(nameOf(id))){
					id.implicitDup=true;
					id.byRef=false; // (a read, as for a variable)
					id.moved=false;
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

static if(language==silq) private string reversedCode="reversal"; // (as the messages name it, e.g., "reversal of function `f`")
static if(language==silq)
private void reportForget(ForgetExp fe,Scope sc){ // (reports that the reversal cannot recompute the quantum variables that a forget without a value forgets)
	if(reversedCode=="reversal"){ // (in the program, e.g., `forget(x):=();`)
		sc.error(format("reversal of `forget(%s)` needs a value: `forget(%s=…):=();`",fe.var,fe.var),fe.loc);
		return;
	}
	foreach(v;forgottenVariables(fe)){
		if(v.type&&v.type.isClassical()) continue;
		auto id=cast(Identifier)unwrap(v);
		auto name=id?nameOf(id):Id.init;
		auto temporary=!id||id.isTemporary||name.str.startsWith("__");
		sc.error(format("%s cannot recompute quantum %s, which is forgotten here%s",reversedCode,temporary?"value":format("variable `%s`",name),temporary?"":format(" (perhaps state its value, `forget(%s=…)`)",name)),fe.loc);
		auto failure=fe.failures.find!(f=>f[0]==name);
		if(!failure.empty&&failure.front[1].length&&failure.front[2].line){ sc.note(failure.front[1],failure.front[2]); continue; }
		auto decl=id&&!temporary?id.meaning:null;
		while(decl&&decl.splitFrom) decl=decl.splitFrom;
		if(decl&&decl.name&&decl.name.loc.line&&decl.name.loc.rep !is fe.loc.rep) sc.note("declared here",decl.name.loc);
	}
}
static if(language==silq) private bool withinTransformation=false; // (within the transformation of a `with` statement, whose inverse is also compiled)
static if(language==silq)
private Expression lowerClosureDefine(FunctionDef fd,Expression value,Location loc,Scope sc){ // (the reversal of a function that returns a closure takes it apart, e.g., `x:=__captures[𝔹,φ](f);` for `f:=λ(z:𝔹)⇒(x,z);`, where `φ` is the type of `f`; the values that the closure only copies are uncomputed, e.g., `y` for `λ()⇒(x,dup(y))`, and its classical ones are checked; `null` if a type is not known)
	import ast.semantic_:contextDecls,typeForDecl,cmpType;
	Expression[] targets,types,forgets;
	Expression identifier(Id name){ auto id=mk!Identifier(loc,name); return id; }
	if(!fd.ftype) return null;
	foreach(d;contextDecls(fd)){
		auto type=typeForDecl(d);
		if(!type) return null;
		types~=type;
		auto comp=cast(ComponentCaptureDecl)d;
		if(!comp&&!type.isClassical()&&fd.isConsumedCapture(d)){ targets~=identifier(d.name.id); continue; }
		auto name=freshName();
		targets~=identifier(name);
		if(!type.isClassical()||cmpType!true(type,type)) forgets~=mk!ForgetExp(loc,identifier(name),comp?comp.access.copy():identifier(d.name.id));
	}
	if(!targets.length) return null;
	Expression tuple(Expression[] es){
		if(es.length==1) return es[0];
		auto r=mk!TupleExp(loc,es);
		return r;
	}
	Expression result=types.length==1?types[0]:tupleTy(types);
	auto args=mk!TupleExp(loc,[result.copy(),fd.ftype.copy()]);
	auto fun=mk!CallExp(loc,getPreludeSymbol("__captures",loc,sc),args,true,false);
	auto call=mk!CallExp(fd.loc,fun,value,false,false); // (the location tells the simulator which function creates the closure)
	auto def=mk!DefineExp(loc,tuple(targets),call);
	auto r=mk!CompoundExp(loc,[cast(Expression)def]~forgets);
	return r;
}
static if(language==silq)
private LambdaExp[] closureValues(Expression e){ // (the lambda expressions that an expression has as its value or as components of it)
	e=unwrap(e);
	if(auto le=cast(LambdaExp)e) return [le];
	if(auto tpl=cast(TupleExp)e) return tpl.e.map!closureValues.joiner.array;
	if(auto vec=cast(VectorExp)e) return vec.e.map!closureValues.joiner.array;
	if(auto ce=cast(CatExp)e) return closureValues(ce.e1)~closureValues(ce.e2);
	if(auto ite=cast(IteExp)e) return only(ite.then,ite.othw).filter!(b=>b&&b.s.length==1).map!(b=>closureValues(b.s[0])).joiner.array;
	if(auto le=cast(LetExp)e) return closureValues(le.e);
	return null;
}
static if(language==silq)
private Expression withPatternLengths(Expression copy,Expression analyzed){ // (`copy`: a copy of `analyzed` that becomes a pattern, without the types of its variables: concatenations state the lengths of their parts, e.g., `(a coerce _^2)~(b coerce _^3)` for `a~b`, as `lowerDefine` does for analyzed ones)
	if(auto tae=cast(TypeAnnotationExp)copy){
		if(auto o=cast(TypeAnnotationExp)analyzed) tae.e=withPatternLengths(tae.e,o.e);
		return copy;
	}
	void components(Expression[] cs,Expression[] os){ if(cs.length==os.length) foreach(i,ref c;cs) c=withPatternLengths(c,os[i]); }
	if(auto tpl=cast(TupleExp)copy){
		if(auto o=cast(TupleExp)analyzed) components(tpl.e,o.e);
		return copy;
	}
	if(auto vec=cast(VectorExp)copy){
		if(auto o=cast(VectorExp)analyzed) components(vec.e,o.e);
		return copy;
	}
	if(auto le=cast(LetExp)copy){
		if(auto o=cast(LetExp)analyzed) le.e=withPatternLengths(le.e,o.e);
		return copy;
	}
	if(auto ce=cast(CallExp)copy){ // (a reversed call)
		if(auto o=cast(CallExp)analyzed) if(!ce.isSquare&&!o.isSquare) ce.arg=withPatternLengths(ce.arg,o.arg);
		return copy;
	}
	auto ce=cast(CatExp)copy,o=cast(CatExp)analyzed;
	if(!ce||!o) return copy;
	ce.e1=withPatternLengths(ce.e1,o.e1);
	ce.e2=withPatternLengths(ce.e2,o.e2);
	if(knownLength(ce.e1,true)||knownLength(ce.e2,true)) return copy;
	Expression stated(Expression part,Expression opart){
		auto l=knownLength(opart,false);
		if(!l) return part;
		auto r=mk!TypeAnnotationExp(part.loc,part,mk!PowExp(part.loc,mk!WildcardExp(part.loc),l.copy()),TypeAnnotationType.coercion);
		r.fromElaboration=true;
		return r;
	}
	ce.e1=stated(ce.e1,o.e1);
	ce.e2=stated(ce.e2,o.e2);
	return copy;
}
static if(language==silq)
private bool readsComponents(Expression e){ // (a component of the tuple or vector `e` only reads quantum variables, e.g., `a&b` in `(a&b,H(c))`, or reads one that another component consumes, e.g., `a` in `(CNOT(a,b),a)`: the reversal forgets its value, or defines the variable first)
	auto tpl=cast(TupleExp)e,vec=cast(VectorExp)e;
	if(!tpl&&!vec) return false;
	auto cs=(tpl?tpl.e:vec.e).map!((c){ // (without the forgets after it, e.g., `c⊕q` for `let { t:=c⊕q; forget(c); } in t`, see `resolveForgets`)
		auto le=cast(LetExp)unwrap(c);
		auto fwd=le?le.isForward(true):null;
		return fwd?fwd:c;
	}).array;
	if(cs.length<2) return false;
	auto reads=new SetX!Id[](cs.length),consumes=new SetX!Id[](cs.length);
	foreach(i,c;cs) foreach(id;c.freeIdentifiers){
		if(!id.type||id.type.isClassical()) continue;
		if(id.constLookup||id.implicitDup) reads[i].insert(nameOf(id));
		else consumes[i].insert(nameOf(id));
	}
	foreach(i,c;cs){
		if(cast(Identifier)unwrap(c)) continue;
		if(reads[i].length&&!consumes[i].length) return true;
		foreach(n;reads[i]) foreach(j;0..cs.length) if(i!=j&&n in consumes[j]) return true;
	}
	return false;
}
static if(language==silq)
Expression lowerLetDefine(LetExp le,Expression orhs,Location loc,Scope sc,Id[2][] old=null,NeedOld* needOld=null,ABinaryExp update=null,bool unchecked=false,bool noImplicitDup=true)in{ // (`update`: an update whose right-hand side is the `let` expression, e.g., `y⊕=(let{ a:=t; } in a⊕x)`, instead of a definition from `orhs`)
	assert(!le.isForward(true));
}do{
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
	static if(language==silq) if(hoist&&!update) mlhs=withPatternLengths(mlhs,value);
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
		auto reads=v.isSemCompleted()&&readsComponents(v);
		if(v.isSemCompleted()&&(cast(IteExp)v||nested&&!nested.isForward(true)||reads)){ // (an analyzed conditional or `let` expression, whose blocks may forget variables that its reversal recomputes, see `lowerDefine`)
			auto tmp=temporaryIdentifier(loc);
			auto bind=mk!DefineExp(loc,tmp,mrhs);
			pre=[bind];
			def=lowerDefine!(LowerDefineFlags.createFresh|LowerDefineFlags.reverseMode)(value,tmp.copy(),loc,sc,unchecked,noImplicitDup,!reads);
			received=null;
		}
	}
	if(!def){
		if(update) def=reevaluationCopy(update,(Expression x)=>x is le?mlhs:null); // (evaluated again, between the reversal of the block and the recomputation of its forgets, see below)
		else{
			static if(language==silq) if(auto ce=cast(CallExp)mlhs) ce.checkReverse&=!unchecked;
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
	Id[] outer; // (the classical variables of the enclosing blocks that the block reads: the reversal checks the values that it receives for them, see `checkedValues`)
	static if(language==silq) if(hoist&&!noImplicitDup){
		auto local=declaredWithin(le);
		foreach(x;le.subexpressions) if(auto id=cast(Identifier)x)
			if(id.type&&id.type.isClassical()&&id.meaning&&cast(VarDecl)id.meaning&&!id.meaning.isToplevelDeclaration()&&!isVersionOf(id.meaning,local)&&!copied.canFind(nameOf(id))&&!outer.canFind(nameOf(id))) outer~=nameOf(id);
	}
	auto r=mk!CompoundExp(loc,reverseStatements(stmts,middle,sc,unchecked,noImplicitDup,hoist,noImplicitDup||!hoist/+(let-pattern bodies are not analyzed: the analysis lowers the flipped definitions)+/,hoist?middle.map!definedNames.joiner.array:null,outer,copied,&excludedCopied,forgottenNames(le.s),needOld));
	static if(language==silq) if(hoist){
		renameLocals(le,r,received);
		if(copied.length){
			MapSX!(Id,Id) renames;
			Expression[] copies;
			foreach(n;copied){
				renames[n]=freshName();
				if(excludedCopied.canFind(n)) continue; // (its changes are reversed in place, but its current version is the one before them)
				auto src=old.find!(o=>o[0]==n);
				if(src.empty&&needOld&&!needOld.vars.canFind(n)) needOld.vars~=n; // (the version before the statement)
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
private Identifier[] consumingReads(Expression[] statements,bool ofFunction=false){ // (the reads of classical variables that consume them, where a nested statement that contains the read defines the variable again, e.g., `x` in `X(x)` for `if c { x:=X(x); }`: the reversal treats them as moves)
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
		void block(CompoundExp b){ // (not of a variable that an earlier statement of the block defines, if no later one defines it again, e.g., `l` for `if c { (y,l):=h(y,k); for i in 0..g(l) { … } }`, or `n` for `for i in 0..2 { n:=0; t:=n:𝔹; t⊕=x; }`)
			if(!b) return;
			auto ss=flatten(b.s);
			foreach(j,s;ss){
				bool defines(Expression x,Id n){ return defined(x).canFind(n); }
				reads(s,names.filter!(n=>!ss[0..j].any!(x=>defines(x,n))||ss[j..$].any!(x=>defines(x,n))).array);
			}
		}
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
				block(fe.bdy);
			}else if(auto we=cast(WhileExp)e){
				reads(we.cond,names);
				block(we.bdy);
			}else if(auto re=cast(RepeatExp)e){
				reads(re.num,names);
				block(re.bdy);
			}else if(auto ite=ofFunction?cast(IteExp)e:null){
				reads(ite.cond,names);
				block(ite.then);
				block(ite.othw);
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
	this(Expression[] statements,bool ofFunction=false){
		ids=consumingReads(statements,ofFunction);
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
private CompoundExp withoutUnreachable(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, whose branches and loops end after statements that fail whenever they run, e.g., `if c { r:=(0:uint[2],)[1]; assert(false); }` for `if c { r:=(0:uint[2],)[1]; repeat 2 { if d { return r; } } return r; }`, or `null` if they have no code after such statements)
	if(!fd.origBody_||!fd.body_) return null;
	SetX!(const(char)*) failing; // (by location)
	visitAnalyzed(fd.body_,(Expression x){
		if(auto ce=cast(CompoundExp)x) foreach(s;ce.s)
			if(s.loc.rep.ptr&&s.type&&isEmpty(s.type)&&!s.subexpressions.any!(y=>cast(ReturnExp)y||cast(AssertExp)y)) failing.insert(s.loc.rep.ptr);
	});
	if(!failing.length) return null;
	auto r=flatSource(fd);
	bool found=false;
	void delegate(Expression) statement;
	void block(CompoundExp b){
		if(!b) return;
		foreach(i,s;b.s) if(s.loc.rep.ptr in failing&&!cast(CompoundExp)s){
			if(i+1==b.s.length) return;
			auto no=LiteralExp.makeBoolean(false);
			no.loc=s.loc;
			b.s=b.s[0..i+1]~mk!AssertExp(s.loc,no);
			found=true;
			return;
		}
		foreach(s;b.s) statement(s);
	}
	statement=(Expression s){
		if(auto ce=cast(CompoundExp)s) block(ce);
		else if(auto ite=cast(IteExp)s){ block(ite.then); block(ite.othw); }
		else if(auto fe=cast(ForExp)s) block(fe.bdy);
		else if(auto we=cast(WhileExp)s) block(we.bdy);
		else if(auto re=cast(RepeatExp)s) block(re.bdy);
		else if(auto we=cast(WithExp)s) block(we.bdy);
	};
	foreach(s;r.s) statement(s); // (the function keeps its result)
	return found?r:null;
}
static if(language==silq)
private CompoundExp withoutAbortingBranches(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where the code of the branches of conditionals whose other branch aborts follows the conditionals, e.g., `if n>5 { assert(false); } m:=n+1;` for `if n>5 { assert(false); } else { m:=n+1; }`, or `null` if there are no such conditionals: the reversal of the block can then recompute what the branch defines)
	if(!fd.origBody_||!fd.body_) return null;
	MapX!(const(char)*,bool) reaching; // (by location, whether the first branch reaches the code after the conditional)
	visitAnalyzed(fd.body_,(Expression x){
		if(auto ite=cast(IteExp)x) if(ite.loc.rep.ptr&&ite.cond.type&&ite.cond.type.isClassical())
			if(auto b=branchReachingEnd(ite)) if(b.s.length) reaching[ite.loc.rep.ptr]=b is ite.then;
	});
	if(!reaching.length) return null;
	bool found=false;
	Expression[] statement(Expression s){
		void block(CompoundExp b){ if(b) b.s=b.s.map!statement.array.joiner.array; }
		if(auto ce=cast(CompoundExp)s) block(ce);
		else if(auto fe=cast(ForExp)s) block(fe.bdy);
		else if(auto we=cast(WhileExp)s) block(we.bdy);
		else if(auto re=cast(RepeatExp)s) block(re.bdy);
		else if(auto dw=cast(DoWhileExp)s) block(dw.bdy);
		else if(auto we=cast(WithExp)s) block(we.bdy);
		else if(auto ite=cast(IteExp)s){
			block(ite.then);
			block(ite.othw);
			if(!ite.othw||ite.loc.rep.ptr !in reaching) return [s];
			found=true;
			auto first=reaching[ite.loc.rep.ptr];
			auto cond=first?mk!UNotExp(ite.cond.loc,ite.cond):ite.cond;
			return mk!IteExp(ite.loc,cond,first?ite.othw:ite.then,mk!CompoundExp(ite.loc,cast(Expression[])[]))~(first?ite.then:ite.othw).s;
		}
		return [s];
	}
	auto r=flatSource(fd);
	r.s=r.s.map!statement.array.joiner.array;
	return found?r:null;
}
static if(language==silq)
private CompoundExp withCountedLengths(FunctionDef fd,bool stated=false){ // (`stated`: also of the quantum vectors whose lengths the analysis does not know, whose types the source then states in terms of these variables, e.g., `if k=0{ y~=[0:𝔹]; l+=1; } y:=y coerce 𝔹^l;`) (the source of the body of the analyzed function `fd`, where classical variables hold the lengths of the local quantum arrays whose lengths it reads, e.g., `x:=[0:𝔹]; l:=1; for i in 0..k { x~=[0]; l+=1; } q:=rotX(l,q);` for `x:=[0:𝔹]; for i in 0..k { x~=[0]; } q:=rotX(x.length,q);`, or `null` if there are none whose lengths it can compute: the reversal recomputes them where the arrays are not available)
	import ast.looplowering:visitStm;
	if(!fd.origBody_||!fd.body_) return null;
	static Identifier read(Expression e){ // (`x` for `x.length`)
		auto fe=cast(FieldExp)e;
		return fe&&fe.f.id==Id.s!"length"?cast(Identifier)unwrap(fe.e):null;
	}
	MapX!(Id,Id) counters;
	SetX!Id parameters;
	foreach(p;fd.params) if(p.name) parameters.insert(p.name.id);
	visitStm(fd.origBody_,(Expression x){ if(auto id=read(x)) if(id.id !in counters&&id.id !in parameters) counters[id.id]=freshName(); });
	static bool mentionsWitness(Expression e){ return e.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning)); }
	static bool ofUnknownLength(Expression type){
		if(!type||type.isClassical()) return false;
		if(cast(ArrayTy)type) return true;
		if(auto vt=cast(VectorTy)type) return mentionsWitness(vt.num);
		auto ut=cast(UnionTy)type;
		while(cast(UnionTy)type) type=(cast(UnionTy)type).cod;
		return ut&&cast(VectorTy)type;
	}
	static Expression itemType(Expression type){
		if(auto at=cast(ArrayTy)type) return at.next;
		SetX!Id bound;
		for(auto ut=cast(UnionTy)type;ut;ut=cast(UnionTy)type){
			if(ut.name) bound.insert(ut.name);
			type=ut.cod;
		}
		auto vt=cast(VectorTy)type;
		return vt&&!vt.next.freeVars.any!(id=>!!(id.id in bound))?vt.next:null;
	}
	static Expression sourceOf(Expression num){
		auto r=num.copy();
		foreach(x;r.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.name) id.id=nameOf(id);
		return r;
	}
	MapX!(Id,Expression) received; // (the lengths of parameters that the function changes)
	MapX!(Id,Expression) elements; // (the types of the elements)
	Expression returnedItem=null; // (as well, if the function returns a vector)
	if(stated){
		SetX!Id own,written; // (not the temporaries of the analysis)
		walkIdentifiers(fd.origBody_,(Identifier id){ written.insert(id.id); },true);
		foreach(n;definedWithin(fd.body_)) if(n in written) own.insert(n);
		foreach(d;declaredWithin(fd.body_)) if(d.name&&d.name.id in written) own.insert(d.name.id);
		visitStm(fd.body_,(Expression x){
			if(auto ret=cast(ReturnExp)x) if(ret.e&&ret.e.type&&!ret.e.type.isClassical()) if(auto next=itemType(ret.e.type)) returnedItem=sourceOf(next);
			auto id=cast(Identifier)x;
			if(!id||!ofUnknownLength(id.type)||nameOf(id) !in own) return;
			if(nameOf(id) !in elements) if(auto next=itemType(id.type)) elements[nameOf(id)]=sourceOf(next);
			if(nameOf(id) in counters) return;
			if(nameOf(id) in parameters){
				auto p=fd.params.find!(p=>p.name&&p.name.id==nameOf(id)).front;
				auto vt=cast(VectorTy)p.vtype;
				if(p.isConst||!vt||mentionsWitness(vt.num)) return;
				received[nameOf(id)]=vt.num;
			}
			counters[nameOf(id)]=freshName();
		});
	}
	if(!counters.length) return null;
	alias At=Q!(const(char)*,Id,int); // (a statement, a variable that it defines or changes, and how)
	static int kind(Expression s){ return cast(DefineExp)s?0:cast(AssignExp)s?1:cast(CatAssignExp)s?2:-1; }
	MapX!(At,Expression) lengths; // (of the value that it defines or appends)
	SetX!Id unknown;
	Expression value=null; // (the right-hand side of the current definition)
	Expression ofType(Expression type){
		auto vt=cast(VectorTy)type;
		if(!vt) return null;
		if(stated&&value) foreach(x;value.subexpressions) if(auto y=cast(Identifier)x) if(nameOf(y) in counters) if(auto t=cast(VectorTy)y.type) if(t.num==vt.num) return mk!Identifier(x.loc,counters[nameOf(y)]); // (e.g., for `y:=f(y);`)
		if(!mentionsWitness(vt.num)) return sourceOf(vt.num);
		if(!stated||!value) return null;
		Q!(Declaration,Expression)[] values; // (of the witnesses, from the lengths of the vectors in the right-hand side, e.g., `l` for `n₍₁₎` in `z:=f[n₍₁₎](y);`)
		foreach(id;vt.num.freeIdentifiers) if(id.meaning&&isUnionWitness(id.meaning)&&!values.any!(v=>v[0] is id.meaning)){
			import ast.semantic_:linearSolution;
			Expression solution=null;
			foreach(x;value.subexpressions){
				auto oe=cast(OpenExp)x;
				auto operand=oe?unwrap(oe.e):x;
				auto y=cast(Identifier)operand;
				auto t=y&&nameOf(y) in counters?cast(VectorTy)x.type:null;
				if(!t||!t.num.freeIdentifiers.any!(o=>o.meaning is id.meaning)) continue;
				auto counter=mk!Identifier(x.loc,counters[nameOf(y)]);
				counter.type=ℕt(true);
				counter.setSemCompleted();
				solution=linearSolution(t.num,id.id,counter);
				if(solution) break;
			}
			if(!solution) return null;
			values~=q(id.meaning,sourceOf(solution));
		}
		Expression.CopyArgs args;
		args.mapExp=(Expression x,ref Expression.CopyArgs _){
			auto id=cast(Identifier)x;
			if(id) foreach(v;values) if(v[0] is id.meaning) return v[1].copy();
			return id&&id.meaning&&id.meaning.name?mk!Identifier(id.loc,nameOf(id)):null;
		};
		return vt.num.copy(args);
	}
	Expression lengthOf(Expression e){ // (of an analyzed value)
		e=unwrap(e);
		if(auto vec=cast(VectorExp)e) return LiteralExp.makeInteger(vec.e.length);
		if(auto ce=cast(CatExp)e){
			auto l=lengthOf(ce.e1),r=l?lengthOf(ce.e2):null;
			return r?mk!AddExp(e.loc,l,r):null;
		}
		if(auto id=cast(Identifier)e) if(nameOf(id) in counters) if(id.type&&!id.type.isClassical()) return mk!Identifier(e.loc,counters[nameOf(id)]);
		if(auto ce=cast(CallExp)e) if(auto f=cast(Identifier)ce.e) if(isPreludeSymbol(f)=="dup") return lengthOf(ce.arg);
		if(auto r=ofType(e.type)) return r;
		auto id=cast(Identifier)e;
		return id&&id.type&&id.type.isClassical()&&cast(ArrayTy)id.type?mk!FieldExp(e.loc,mk!Identifier(e.loc,nameOf(id)),mk!Identifier(e.loc,"length")):null;
	}
	void define(Expression s,Expression l,Expression r){
		l=unwrap(l);
		if(auto tpl=cast(TupleExp)l){
			auto rt=r?cast(TupleExp)unwrap(r):null;
			foreach(i,x;tpl.e) define(s,x,rt&&rt.length==tpl.length?rt.e[i]:null);
			return;
		}
		auto id=cast(Identifier)l;
		if(!id||!id.type||nameOf(id) !in counters||cast(DefineExp)s&&movedIntoItself(s,nameOf(id))) return;
		auto length=r?lengthOf(r):null;
		if(!length) length=ofType(id.type);
		if(!length||!s.loc.rep.ptr) unknown.insert(nameOf(id));
		else lengths[At(s.loc.rep.ptr,nameOf(id),kind(s))]=length;
	}
	SetX!Id quantum;
	for(;;){ // (until the lengths of the other variables are known)
		lengths=typeof(lengths).init;
		unknown=SetX!Id.init;
		visitStm(fd.body_,(Expression x){
			if(auto id=cast(Identifier)x) if(id.type&&!id.type.isClassical()) quantum.insert(nameOf(id));
			if(auto de=cast(DefineExp)x){ value=de.e2; return define(de,de.e1,de.e2); }
			if(kind(x)>0){ value=(cast(AAssignExp)x).e2; define(x,(cast(AAssignExp)x).e1,value); }
		});
		size_t known=counters.length;
		MapX!(Id,Id) rest;
		foreach(n,c;counters) if(n in quantum&&n !in unknown) rest[n]=c;
		counters=rest;
		if(counters.length==known) break;
	}
	if(!counters.length) return null;
	bool failed=false;
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression x,ref Expression.CopyArgs _){
		auto id=read(x);
		return id&&id.id in counters?mk!Identifier(x.loc,counters[id.id]):null;
	};
	void targets(Expression e,scope void delegate(Id) dg){
		e=unwrap(e);
		if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) targets(x,dg);
		else if(auto id=cast(Identifier)e) if(id.id in counters) dg(id.id);
	}
	Expression[] delegate(Expression[],ref SetX!Id,scope bool delegate(Id)) statements;
	SetX!Id changed; // (the variables whose lengths the statement can change)
	Expression state(Id n,Location loc){ // (`y:=y coerce 𝔹^l`)
		auto type=mk!PowExp(loc,mk!WildcardExp(loc),mk!Identifier(loc,counters[n]));
		return mk!DefineExp(loc,mk!Identifier(loc,n),mk!TypeAnnotationExp(loc,mk!Identifier(loc,n),type,TypeAnnotationType.coercion));
	}
	Expression[] states(Location loc,ref SetX!Id names,ref SetX!Id defined,scope bool delegate(Id) later){
		Expression[] r;
		if(stated) foreach(n,_;counters) if(n in names&&n in defined&&later(n)) r~=state(n,loc);
		return r;
	}
	Expression arrayOf(Location loc,Id n,Expression element){
		auto type=mk!IndexExp(loc,element.copy(),mk!TupleExp(loc,(Expression[]).init));
		type.isArraySyntax=true;
		return mk!DefineExp(loc,mk!Identifier(loc,n),mk!TypeAnnotationExp(loc,mk!Identifier(loc,n),type,TypeAnnotationType.annotation));
	}
	Expression[] arrays(Location loc,ref SetX!Id names,ref SetX!Id defined){ // (`y:=y:𝔹[]`, whose reversal states the type before it)
		Expression[] r;
		if(stated) foreach(n,_;counters) if(n in names&&n in defined&&n in elements) r~=arrayOf(loc,n,elements[n]);
		return r;
	}
	Expression[] statement(Expression s,ref SetX!Id defined,scope bool delegate(Id) later){ // (`later`: whether the code after it mentions a variable)
		auto changedBefore=changed;
		changed=typeof(changed).init;
		scope(exit) foreach(n;changedBefore) changed.insert(n);
		CompoundExp block(CompoundExp b,ref SetX!Id defined){
			if(b) b.s=statements(b.s,defined,later);
			return b;
		}
		CompoundExp inner(CompoundExp b){ // (whose definitions are not available after it)
			SetX!Id mentioned; // (by the next iteration)
			if(stated) walkIdentifiers(b,(Identifier id){ mentioned.insert(id.id); },true);
			auto own=defined.dup;
			b.s=statements(b.s,own,(Id n)=>n in mentioned||later(n));
			b.s=states(b.loc,changed,defined,(Id n)=>!!(n in mentioned))~b.s;
			return b;
		}
		if(auto ce=cast(CompoundExp)s) return [block(ce,defined)];
		if(stated) if(auto ret=cast(ReturnExp)s){ // (the reversal receives arrays, whose types it states first, e.g., for `y:=y:𝔹[]; return y;` or for `r:=f(y); r:=r:𝔹[]; return r;`)
			SetX!Id results;
			void result(Expression e){
				if(auto id=cast(Identifier)e) results.insert(id.id);
				else if(auto tpl=cast(TupleExp)e) foreach(c;tpl.e) result(c);
			}
			result(ret.e);
			bool reads=false;
			walkIdentifiers(ret.e,(Identifier id){ reads|=id.id in counters&&id.id in defined; },true);
			if(!reads||results.length||cast(TupleExp)ret.e||!returnedItem) return arrays(s.loc,results,defined)~s;
			auto name=freshName();
			auto store=mk!DefineExp(s.loc,mk!Identifier(s.loc,name),ret.e);
			auto r=mk!ReturnExp(s.loc,mk!Identifier(s.loc,name));
			r.expected=ret.expected;
			return [store,arrayOf(s.loc,name,returnedItem),r];
		}
		Expression[] loop(CompoundExp b){ // (its reversal ends with arrays, whose types the reversals of the statements before it need)
			auto before=defined.dup;
			inner(b);
			return arrays(s.loc,changed,before)~s~states(s.loc,changed,defined,later);
		}
		if(auto fe=cast(ForExp)s)return loop(fe.bdy);
		if(auto we=cast(WhileExp)s)return loop(we.bdy);
		if(auto re=cast(RepeatExp)s)return loop(re.bdy);
		if(auto dw=cast(DoWhileExp)s)return loop(dw.bdy);
		if(auto we=cast(WithExp)s){
			auto own=defined.dup;
			block(we.trans,own);
			auto before=own.dup;
			block(we.bdy,own);
			foreach(n;own) if(n !in before) defined.insert(n);
			return [s];
		}
		if(auto ite=cast(IteExp)s){
			auto then=defined.dup,othw=defined.dup;
			block(ite.then,then);
			block(ite.othw,othw);
			defined=divergesWithoutReturn(ite.then)?othw:ite.othw&&divergesWithoutReturn(ite.othw)?then:SetX!Id.init;
			if(!defined.length) foreach(n;then) if(n in othw) defined.insert(n);
			return s~states(s.loc,changed,defined,later);
		}
		auto de=cast(DefineExp)s;
		auto ae=cast(AAssignExp)s;
		if(kind(s)<0) return [s];
		Expression[] r=[s];
		Q!(Id,Expression)[] updates;
		targets(de?de.e1:ae.e1,(Id n){
			auto k=At(s.loc.rep.ptr,n,kind(s));
			auto length=k in lengths?lengths[k].copy():null;
			if(!length||ae&&n !in defined){ failed=true; return; }
			auto id=cast(Identifier)length;
			if(stated&&n in defined&&!cast(CatAssignExp)ae&&id&&id.id==counters[n]) return; // (the length stays the same, e.g., for `y:=f(y);`)
			updates~=q(n,length);
		});
		if(updates.length>1) foreach(ref u;updates){ // (all of them are in terms of the old lengths, e.g., for `(x,y):=(y,x);`)
			auto name=freshName();
			r~=mk!DefineExp(s.loc,mk!Identifier(s.loc,name),u[1]);
			u[1]=mk!Identifier(s.loc,name);
		}
		foreach(u;updates){
			auto n=u[0],length=u[1];
			auto c=mk!Identifier(s.loc,counters[n]);
			auto sum=cast(AddExp)length,summand=sum?cast(Identifier)sum.e1:null;
			if(stated&&n in defined&&!cast(CatAssignExp)ae&&summand&&summand.id==counters[n]) r~=mk!AddAssignExp(s.loc,c,sum.e2);
			else r~=cast(CatAssignExp)ae?mk!AddAssignExp(s.loc,c,length):n in defined?mk!AssignExp(s.loc,c,length):mk!DefineExp(s.loc,c,length);
			defined.insert(n);
			changed.insert(n);
		}
		if(stated) r~=states(s.loc,changed,defined,later);
		return r;
	}
	statements=(Expression[] ss,ref SetX!Id defined,scope bool delegate(Id) later){
		Expression[] r;
		MapX!(Id,size_t) last; // (the last statement that mentions a variable)
		if(stated) foreach(i,s;ss) walkIdentifiers(s,(Identifier id){ last[id.id]=i; },true);
		foreach(i,s;ss) r~=statement(s,defined,(Id n)=>n in last&&last[n]>i||later(n));
		return r;
	};
	auto r=flatSource(fd).copy(cargs);
	SetX!Id defined;
	Expression[] start;
	foreach(n,length;received) if(n in counters){
		start~=mk!DefineExp(fd.loc,mk!Identifier(fd.loc,counters[n]),sourceOf(length));
		defined.insert(n);
	}
	r.s=start~statements(r.s,defined,(Id n)=>false);
	return failed?null:r;
}
static if(language==silq)
private CompoundExp withoutFunctionAliases(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where the only other name of a local function that consumes its captures is replaced by that of the function, e.g., `def g()⇒X(a); b:=g();` for `def g()⇒X(a); h:=g; b:=h();`, or `null` if there are none: the reversal of a call needs the code of the function, see `LiftedFunctions`)
	import ast.looplowering:visitStm;
	if(!fd.origBody_||!fd.body_) return null;
	MapX!(Id,Id) functions; // (by the other names)
	visitStm(fd.body_,(Expression x){
		auto de=cast(DefineExp)x;
		auto l=de?cast(Identifier)unwrap(de.e1):null,r=de?cast(Identifier)unwrap(de.e2):null;
		if(l&&r&&r.meaning&&cast(FunctionDef)r.meaning.canonicalSource&&!r.meaning.canonicalSource.isToplevelDeclaration()&&InlinedFunctions.consuming(r.type)) functions[nameOf(l)]=nameOf(r);
	});
	foreach(n,g;functions.dup){
		size_t definitions=0;
		foreach(x;fd.origBody_.subexpressions){
			if(auto nfd=cast(FunctionDef)x) if(nfd.name&&(nfd.name.id==n||nfd.name.id==g)) definitions++;
			if((cast(DefineExp)x||cast(AAssignExp)x)&&(changesInSource(x,n)||changesInSource(x,g))) definitions++;
		}
		if(definitions!=2) functions.remove(n); // (those of the function and of the other name)
	}
	if(!functions.length) return null;
	bool found=false;
	Expression[] statements(Expression[] ss){
		Expression[] r;
		foreach(s;ss){
			auto de=cast(DefineExp)s;
			auto l=de?cast(Identifier)unwrap(de.e1):null,e=de?cast(Identifier)unwrap(de.e2):null;
			if(l&&e&&functions.get(l.id,Id())==e.id&&e.id!=Id()){ found=true; continue; }
			if(auto ce=cast(CompoundExp)s) ce.s=statements(ce.s);
			else if(auto ite=cast(IteExp)s){ ite.then.s=statements(ite.then.s); if(ite.othw) ite.othw.s=statements(ite.othw.s); }
			else if(auto fe=cast(ForExp)s) fe.bdy.s=statements(fe.bdy.s);
			else if(auto we=cast(WhileExp)s) we.bdy.s=statements(we.bdy.s);
			else if(auto re=cast(RepeatExp)s) re.bdy.s=statements(re.bdy.s);
			else if(auto we=cast(WithExp)s){ we.trans.s=statements(we.trans.s); we.bdy.s=statements(we.bdy.s); }
			r~=s;
		}
		return r;
	}
	auto r=flatSource(fd);
	r.s=statements(r.s);
	if(!found) return null;
	foreach(n,g;functions) foreach(s;r.s) renameFree(s,n,g);
	return r;
}
static if(language==silq)
private CompoundExp withFunctionVariables(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, with variables for the local functions whose names are defined again, e.g., `def g'(x:𝔹)⇒X(x); g:=g'; … g=λ(x:𝔹)⇒H(x);` for `def g(x:𝔹)⇒X(x); … g=λ(x:𝔹)⇒H(x);`, or `null` if there are none)
	import ast.looplowering:visitStm;
	if(!fd.origBody_) return null;
	SetX!Id functions,again;
	void define(Expression e){
		e=unwrap(e);
		if(auto id=cast(Identifier)e) again.insert(id.id);
		else if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) define(x);
		else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) define(x);
	}
	visitStm(fd.origBody_,(Expression x){
		if(auto nfd=cast(FunctionDef)x){
			if(!nfd.name) return;
			if(nfd.name.id in functions) again.insert(nfd.name.id);
			functions.insert(nfd.name.id);
		}else if(auto de=cast(DefineExp)x) define(de.e1);
		else if(auto ae=cast(AssignExp)x) define(ae.e1);
	});
	SetX!Id names;
	foreach(n;functions) if(n in again) names.insert(n);
	if(!names.length) return null;
	auto r=flatSource(fd);
	void block(CompoundExp b){
		Expression[] s;
		foreach(x;b.s){
			auto nfd=cast(FunctionDef)x;
			s~=x;
			if(!nfd||!nfd.name||nfd.name.id !in names) continue;
			auto name=nfd.name.id,fresh=freshName();
			renameFree(nfd,name,fresh); // (its calls of itself)
			nfd.name=mk!Identifier(nfd.name.loc,fresh);
			s~=mk!DefineExp(nfd.loc,mk!Identifier(nfd.loc,name),mk!Identifier(nfd.loc,fresh));
		}
		b.s=s;
	}
	CompoundExp[] blocks;
	visitStm(r,(Expression x){ if(auto ce=cast(CompoundExp)x) blocks~=ce; });
	foreach(b;blocks) block(b);
	return r;
}
static if(language==silq)
private CompoundExp withClassicalCalls(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where the calls that return classical values have no quantum arguments, e.g., `n:=(λ()qfree⇒g(vector(2,0:𝔹),k))();` for `n:=g(x,k);` with `x:𝔹^2`: the result cannot depend on the quantum values, and the reversal computes it where `x` is not available)
	import ast.looplowering:visitStm;
	import ast.semantic_:consumes;
	if(!fd.origBody_||!fd.body_) return null;
	static Expression zero(Expression type,Expression arg,Location loc){ // (`arg`: a value of the type, if its length is known)
		if(auto vt=cast(VectorTy)type){
			auto next=zero(vt.next,null,loc);
			return next?mk!CallExp(loc,mk!Identifier(loc,Id.s!"vector"),mk!TupleExp(loc,[vt.num.copy(),next]),false,false):null;
		}
		if(auto at=cast(ArrayTy)type){
			auto next=arg&&cast(Identifier)arg?zero(at.next,null,loc):null;
			return next?mk!CallExp(loc,mk!Identifier(loc,Id.s!"vector"),mk!TupleExp(loc,[cast(Expression)mk!FieldExp(loc,arg.copy(),mk!Identifier(loc,Id.s!"length")),next]),false,false):null;
		}
		if(auto tpl=type.isTupleTy()){
			Expression[] r;
			foreach(i;0..tpl.length){
				r~=zero(tpl[i],null,loc);
				if(!r[$-1]) return null;
			}
			return mk!TupleExp(loc,r);
		}
		if(isNumericTy(type)==NumericType.none&&!isFixedIntTy(type)) return null;
		return mk!TypeAnnotationExp(loc,LiteralExp.makeInteger(0),type.copy(),TypeAnnotationType.annotation);
	}
	alias Key=Q!(const(char)*,size_t); // (by location)
	static Key key(Expression e){ return Key(e.loc.rep.ptr,e.loc.rep.length); }
	MapX!(Key,CallExp) calls;
	static bool local(Expression type){ return type.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning)); }
	visitAnalyzed(fd.body_,(Expression x){
		auto ce=cast(CallExp)x;
		auto ft=ce&&!ce.isSquare&&ce.loc.rep.ptr?cast(FunTy)ce.e.type:null;
		if(!ft||ft.annotation<Annotation.mfree||!ft.dom||ft.dom.isClassical()||local(ft.dom)||!ce.type||!isOnlyClassical(ce.type)||isUnit(ce.type)||isEmpty(ce.type)||isTypeTy(ce.type)) return;
		if(!ce.arg.type||ce.arg.type.isClassical()||ce.arg.consumes()) return; // (the result depends on classical arguments; or the call uncomputes the argument)
		calls[key(ce)]=ce;
	});
	if(!calls.length) return null;
	auto r=flatSource(fd);
	bool found=false;
	visitStm(r,(Expression x){
		auto ce=cast(CallExp)x;
		auto call=ce&&!ce.isSquare&&ce.loc.rep.ptr?calls.get(key(ce),null):null;
		if(!call) return;
		auto ft=cast(FunTy)call.e.type;
		auto tpl=ft.isTuple?cast(TupleExp)ce.arg:null,ctpl=cast(TupleExp)call.arg;
		if(ft.isTuple&&(!tpl||tpl.e.length!=ft.nargs)) return;
		auto args=tpl?tpl.e.dup:[ce.arg];
		foreach(i,ref a;args){
			auto type=tpl?ft.argTy(i):ft.dom;
			if(type.isClassical()) continue;
			auto value=tpl?ctpl&&ctpl.e.length==args.length?ctpl.e[i]:null:call.arg;
			auto actual=value?value.type:null; // (e.g., `𝔹^2` for the parameter type `𝔹[]`)
			if(!actual) return;
			if(actual.isClassical()) continue; // (the result can depend on it)
			if(hasClassicalComponent(actual)) return;
			a=zero(!cast(UnionTy)actual&&!local(actual)?actual:type,a,a.loc);
			if(!a) return;
		}
		Expression arg=tpl?mk!TupleExp(ce.arg.loc,args):args[0];
		auto value=mk!CallExp(ce.loc,ce.e.copy(),arg,false,false);
		auto fun=new FunctionDef(null,[],true,null,mk!CompoundExp(ce.loc,[cast(Expression)mk!ReturnExp(ce.loc,value)]));
		fun.loc=ce.loc;
		fun.annotation=min(ft.annotation,Annotation.qfree);
		ce.e=mk!LambdaExp(ce.loc,fun);
		ce.arg=mk!TupleExp(ce.loc,cast(Expression[])[]);
		found=true;
	});
	return found?r:null;
}
static if(language==silq)
private CompoundExp withSeparateAssignments(FunctionDef fd,bool all=false){ // (the source of the body of the analyzed function `fd`, which assigns quantum and classical variables separately, e.g., `(t,u):=(X(dup(x)),k+1); y=t; k=u;` for `(y,k)=(X(dup(x)),k+1);`, or `all` variables)
	import ast.semantic_:typeForDecl;
	import ast.looplowering:visitStm,assignsSeparately,separateAssignments;
	if(!fd.origBody_||!fd.body_) return null;
	SetX!(const(char)*) mixed; // (by location)
	visitAnalyzed(fd.body_,(Expression x){ if(auto ae=cast(AssignExp)x) if(ae.loc.rep.ptr&&(all?cast(TupleExp)unwrap(ae.e1)&&ae.replacements.length>1:assignsSeparately(ae))) mixed.insert(ae.loc.rep.ptr); });
	SetX!Id cleared; // (the variables that assignments make classical)
	SetX!(const(char)*) updates;
	static bool changes(AAssignExp ae,bool toClassical){
		return ae.replacements.any!((r){
			auto previous=r.previous?typeForDecl(r.previous):null,next=r.new_?typeForDecl(r.new_):null;
			return previous&&next&&(toClassical?!previous.isClassical()&&next.isClassical():previous.isClassical()&&!next.isClassical());
		});
	}
	visitAnalyzed(fd.body_,(Expression x){
		if(auto ae=cast(AssignExp)x) if(changes(ae,true)) foreach(r;ae.replacements) if(r.new_&&r.new_.name) cleared.insert(r.new_.name.id);
	});
	if(cleared.length) visitAnalyzed(fd.body_,(Expression x){
		if(!isOpAssignExp(x)) return;
		auto ae=cast(AAssignExp)x;
		auto id=cast(Identifier)unwrap(ae.e1);
		if(id&&ae.loc.rep.ptr&&nameOf(id) in cleared&&changes(ae,false)) updates.insert(ae.loc.rep.ptr);
	});
	if(!mixed.length&&!updates.length&&!all) return null;
	Expression[] definitions(DefineExp de){ // (e.g., `x[0]:=H(x[0]); y[1]:=X(y[1]);` for `(x[0],y[1]):=(H(x[0]),X(y[1]));`, or `null` if they depend on each other)
		auto ls=cast(TupleExp)unwrap(de.e1),rs=cast(TupleExp)unwrap(de.e2);
		if(!ls||!rs||ls.e.length!=rs.e.length||ls.e.all!(l=>!!cast(Identifier)unwrap(l))) return null;
		static Id root(Expression e){
			for(;;){
				e=unwrap(e);
				if(auto idx=cast(IndexExp)e) e=idx.e;
				else if(auto sl=cast(SliceExp)e) e=sl.e;
				else break;
			}
			auto id=cast(Identifier)e;
			return id?id.id:Id();
		}
		auto roots=ls.e.map!root.array;
		Id[] variables;
		foreach(i,n;roots){
			if(n==Id()) return null;
			if(!variables.canFind(n)) variables~=n;
			foreach(j;0..roots.length) if(roots[j]!=n) foreach(e;only(ls.e[j],rs.e[j])){
				bool mentioned=false;
				walkIdentifiers(e,(Identifier id){ mentioned|=id.id==n; });
				if(mentioned) return null;
			}
		}
		if(variables.length<2) return null;
		return variables.map!((n){ // (with the components of the same variable in one definition)
			Expression[] l,r;
			foreach(i,m;roots) if(m==n){ l~=ls.e[i]; r~=rs.e[i]; }
			return cast(Expression)(l.length==1?mk!DefineExp(de.loc,l[0],r[0]):mk!DefineExp(de.loc,mk!TupleExp(de.loc,l),mk!TupleExp(de.loc,r)));
		}).array;
	}
	auto r=flatSource(fd);
	bool found=false;
	CompoundExp[] blocks;
	visitStm(r,(Expression x){ if(auto ce=cast(CompoundExp)x) blocks~=ce; });
	foreach(b;blocks){
		Expression[] s;
		foreach(x;b.s){
			auto ae=cast(AssignExp)x;
			auto tpl=ae&&ae.loc.rep.ptr in mixed?cast(TupleExp)unwrap(ae.e1):null;
			if(auto de=all?cast(DefineExp)x:null) if(auto ds=definitions(de)){
				found=true;
				s~=ds;
				continue;
			}
			auto update=!ae&&isOpAssignExp(x)&&x.loc.rep.ptr in updates?cast(AAssignExp)x:null;
			if(auto value=update?SingleAssignments.updated(update,update.e1.copy()):null){
				found=true;
				s~=mk!AssignExp(x.loc,update.e1,value);
				continue;
			}
			if(!tpl){ s~=x; continue; }
			found=true;
			s~=separateAssignments(ae,tpl.e,ae.e2);
		}
		b.s=s;
	}
	return found?r:null;
}
static if(language==silq)
private CompoundExp withoutDoWhile(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, with `while` loops for `do`-`while` loops, whose variables are those of an iteration, e.g., `c:=true; while c { t:=dup(x); if t { y:=X(y); } i+=1; c=i<3; }` for `do { t:=dup(x); if t { y:=X(y); } i+=1; } while i<3;`, or, where the code after the loop reads them, `t:=dup(x); i+=1; while i<3 { forget(t); t:=dup(x); i+=1; }`, or with definitions after the loop for quantum variables, see `exitValues`; `null` if there are none)
	import ast.looplowering:containsReturn;
	static bool supported(Expression e){
		auto dw=cast(DoWhileExp)e;
		return dw&&(!dw.reset||dw.implicitReset)&&!containsReturn(dw.bdy);
	}
	if(!fd.origBody_||!fd.body_||!fd.origBody_.subexpressions.any!supported) return null;
	static void mentions(Expression e,ref SetX!Id r){
		if(!e) return;
		if(auto id=cast(Identifier)e){ r.insert(id.id); return; }
		auto le=cast(LambdaExp)e;
		if(auto nfd=le?le.fd:cast(FunctionDef)e){ foreach(id;nfd.freeIdentifiers) r.insert(id.id); return; }
		if(auto fe=cast(ForExp)e){
			if(auto range=fe.aggr.isRange){ mentions(range.left,r); mentions(range.step,r); mentions(range.right,r); }
			else if(auto c=fe.aggr.isContainer) mentions(c.e,r);
			return mentions(fe.bdy,r);
		}
		if(auto vfe=cast(VectorForExp)e) return mentions(vfe.fe,r);
		foreach(c;e.components) mentions(c,r);
	}
	MapX!(const(char)*,DoWhileExp) analyzed; // (by location)
	visitAnalyzed(fd.body_,(Expression x){ if(auto dw=cast(DoWhileExp)x) if(dw.loc.rep.ptr&&dw.loc.rep.ptr !in analyzed) analyzed[dw.loc.rep.ptr]=dw; }); // (the first one is the loop of the source, not a slice of a lowered loop)
	static bool insertBefore(CompoundExp b,const(char)* at,Expression s){ // (before the statement at this location, also in the blocks whose definitions the code after them sees)
		foreach(i,x;b.s){
			if(x.loc.rep.ptr is at){ b.s=b.s[0..i]~s~b.s[i..$]; return true; }
			auto we=cast(WithExp)x;
			auto dw=cast(DoWhileExp)x;
			auto inner=we?we.bdy:dw?dw.bdy:cast(CompoundExp)x;
			if(inner&&insertBefore(inner,at,s)) return true;
		}
		return false;
	}
	Id[] unavailableAfter(DoWhileExp dw){ // (the variables of the body that its end does not have, e.g., `t` for `do { t:=dup(x); u:=X(t); … } while …;`)
		auto adw=dw.loc.rep.ptr?analyzed.get(dw.loc.rep.ptr,null):null;
		if(!adw||!adw.exitScope) return null;
		SetX!Id available;
		foreach(d;adw.exitScope.mergedVars) if(d.name) available.insert(d.name.id);
		foreach(x;adw.bdy.subexpressions) if(auto nfd=cast(FunctionDef)x) if(nfd.name) available.insert(nfd.name.id);
		return definedWithin(adw.bdy).filter!(n=>n !in available).array;
	}
	static FunctionDef functionOf(Expression value,Id name,CompoundExp b){ // (a copy of the definition of the local function `name` in the source `b`, if `value` is just this function, e.g., `let{ g:=let{ def h(…)…; } in h; } in g`)
		value=unwrap(value);
		while(auto le=cast(LetExp)value){
			if(le.s.s.length!=1||!cast(Identifier)unwrap(le.e)) return null;
			if(cast(FunctionDef)le.s.s[0]){
				foreach(x;b.subexpressions) if(auto nfd=cast(FunctionDef)x) if(nfd.name&&nfd.name.id==name) return nfd.copy();
				return null;
			}
			auto de=cast(DefineExp)le.s.s[0];
			if(!de) return null;
			value=unwrap(de.e2);
		}
		return null;
	}
	Q!(Id,Expression)[] exitValues(DoWhileExp dw,Id[] own,SetX!Id later){ // (values of the quantum variables `own` of the body that the code after the loop reads, computed again from the variables that are available there, in an order in which they can be defined, e.g., `X(dup(x))` for `u` in `do { x:=H(x); u:=X(dup(x)); i+=1; } while i<3; y⊕=u;`, where the types of a `while` loop would not relate `u` to `x`; adds copies of classical variables that they need to the source `dw` of the loop)
		auto adw=dw.loc.rep.ptr?analyzed.get(dw.loc.rep.ptr,null):null;
		if(!adw||!adw.exitScope) return null;
		auto statements=flatten(adw.bdy.s);
		Q!(Id,Expression,SetX!Id)[] values; // (with the variables that they read)
		Id[] names;
		foreach(n;own) if(n in later&&!names.canFind(n)) names~=n; // (once each, also if both branches of a conditional define them)
		for(size_t i=0;i<names.length;i++) foreach(d;adw.exitScope.mergedVars) if(d.mergedInto&&d.mergedInto.name&&d.mergedInto.name.id==names[i]){
			auto type=typeForDecl(d.mergedInto);
			if(!type||type.isClassical()||type.freeIdentifiers.any!(x=>!x.meaning||!x.meaning.isToplevelDeclaration())) continue;
			Q!(Id,Expression)[] copies;
			auto value=valueAfter(names[i],type,statements,dw.loc,(Expression s,Id v,Expression type){
				if(!s.loc.rep.ptr||cast(FunTy)type) return Id();
				auto name=freshName();
				copies~=q(name,cast(Expression)mk!DefineExp(s.loc,mk!Identifier(s.loc,name),mk!Identifier(s.loc,v)));
				return name;
			});
			if(!value) continue;
			if(auto nfd=copies.length?null:functionOf(value,names[i],dw.bdy)) value=nfd;
			else{
				auto ncopy=dw.bdy.copy();
				value=reevaluationCopy(value);
				if(!copies.all!(c=>insertBefore(ncopy,c[1].loc.rep.ptr,c[1]))) continue;
				dw.bdy=ncopy;
			}
			SetX!Id read;
			mentions(value,read);
			foreach(n;own) if(n in read&&!names.canFind(n)) names~=n; // (it needs their values after the loop)
			values~=q(names[i],value,read);
			break;
		}
		Q!(Id,Expression)[] r;
		while(values.length){
			size_t k=0;
			foreach(i,ref v;values) if(!values.any!(o=>o[0]!=v[0]&&o[0] in v[2])){ k=i; break; } // (after those that it reads)
			r~=q(values[k][0],values[k][1]);
			values=values[0..k]~values[k+1..$];
		}
		return r;
	}
	static Id[] definedBy(Expression[] statements){ // (the variables that are available after them)
		Id[] r;
		foreach(s;statements){
			if(auto de=cast(DefineExp)s) r~=definedNames(de);
			else if(auto ce=cast(CompoundExp)s) r~=definedBy(ce.s);
			else if(auto we=cast(WithExp)s) r~=definedBy(we.bdy.s);
			else if(auto ite=cast(IteExp)s) r~=definedBy(ite.then.s)~(ite.othw?definedBy(ite.othw.s):null);
			else if(auto nfd=cast(FunctionDef)s){ if(nfd.name) r~=nfd.name.id; }
		}
		return r;
	}
	Expression[] block(Expression[] statements,SetX!Id outer,SetX!Id before){ // (`outer`: what the code after them mentions; `before`: the variables that are defined before them)
		auto later=new SetX!Id[](statements.length+1);
		later[$-1]=outer;
		foreach_reverse(i,s;statements){
			later[i]=later[i+1].dup;
			mentions(s,later[i]);
		}
		Expression[] r;
		auto defined=before.dup;
		foreach(i,s;statements){
			SetX!Id none; // (the variables that the body of a loop defines are not available after it)
			void nested(CompoundExp b,SetX!Id outer){ if(b) b.s=block(b.s,outer,defined); }
			if(auto ce=cast(CompoundExp)s) nested(ce,later[i+1]);
			else if(auto ite=cast(IteExp)s){ nested(ite.then,later[i+1]); nested(ite.othw,later[i+1]); }
			else if(auto fe=cast(ForExp)s) nested(fe.bdy,none);
			else if(auto we=cast(WhileExp)s) nested(we.bdy,none);
			else if(auto re=cast(RepeatExp)s) nested(re.bdy,none);
			else if(auto we=cast(WithExp)s){ nested(we.trans,later[i]); nested(we.bdy,later[i+1]); }
			else if(auto dw=cast(DoWhileExp)s){
				auto inner=later[i+1].dup;
				mentions(dw.cond,inner);
				nested(dw.bdy,inner);
				if(supported(dw)){
					auto loc=dw.loc,unavailable=unavailableAfter(dw);
					Id[] ownVariables(){ return definedBy(dw.bdy.s).filter!(n=>n !in defined&&!unavailable.canFind(n)).array; }
					auto values=exitValues(dw,ownVariables,later[i+1]);
					auto own=ownVariables; // (with the copies)
					auto read=later[i+1].dup;
					foreach(v;values) mentions(v[1],read);
					bool computed(Id n){ return values.any!(v=>v[0]==n); }
					scope(success) foreach(v;values) r~=cast(FunctionDef)v[1]?v[1]:mk!DefineExp(loc,mk!Identifier(loc,v[0]),v[1]);
					if(!own.any!(n=>n in read&&!computed(n))){
						auto name=freshName(),yes=LiteralExp.makeBoolean(true);
						yes.loc=loc;
						Expression variable(){ return mk!Identifier(loc,name); }
						dw.bdy.s~=mk!AssignExp(loc,variable(),dw.cond);
						r~=[cast(Expression)mk!DefineExp(loc,variable(),yes),mk!WhileExp(loc,variable(),dw.bdy)];
					}else{
						auto first=dw.bdy.copy();
						Expression[] forgets;
						SetX!Id seen;
						foreach(n;own) if(n !in seen){
							seen.insert(n);
							if(!computed(n)) forgets~=mk!ForgetExp(loc,mk!Identifier(loc,n),null);
						}
						Expression[] last(){ return values.map!(v=>cast(Expression)mk!ForgetExp(loc,mk!Identifier(loc,v[0]),null)).array; } // (at the end of an iteration)
						dw.bdy.s=forgets~dw.bdy.s~last;
						r~=first.s~last~mk!WhileExp(loc,dw.cond,dw.bdy);
					}
					foreach(n;own) defined.insert(n);
					continue;
				}
			}
			r~=s;
			foreach(n;definedBy([s])) defined.insert(n);
		}
		return r;
	}
	auto r=flatSource(fd);
	SetX!Id outer,before;
	foreach(p;fd.params) if(p.name) before.insert(p.name.id);
	r.s=block(r.s,outer,before);
	return r;
}
static if(language==silq)
private CompoundExp withClosureLengths(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where variables hold the lengths that lambda expressions within statements read, e.g., `l:=ks.length; q:=(λ(x:𝔹)mfree⇒rotX(l,x))(q);` for `q:=(λ(x:𝔹)mfree⇒rotX(ks.length,x))(q);`, or `null` if there are none: the analyzed function captures the length, not the array, so the reversal would not notice that the statement reads the version of `ks` before a later update, e.g., `ks~=[k];`)
	if(!fd.origBody_||!fd.body_) return null;
	SetX!(const(char)*) closures; // (the lambda expressions that capture lengths, by location)
	visitAnalyzed(fd.body_,(Expression x){
		auto le=cast(LambdaExp)x;
		if(le&&le.loc.rep.ptr&&le.fd.capturedDecls.any!(d=>d&&d.name&&d.name.name.canFind("₍"))) closures.insert(le.loc.rep.ptr);
	});
	if(!closures.length) return null;
	auto r=flatSource(fd);
	bool found=false;
	Expression[] lengths(LambdaExp le){ // (their definitions)
		SetX!Id own;
		void define(FunctionDef f){ foreach(p;f.params) if(p.name) own.insert(p.name.id); }
		define(le.fd);
		visitAnalyzed(le.fd.body_,(Expression x){
			if(auto de=cast(DefineExp)x) foreach(n;definedNames(de)) own.insert(n);
			if(auto fe=cast(ForExp)x) if(fe.var) own.insert(fe.var.id);
			if(auto nle=cast(LambdaExp)x) define(nle.fd);
			if(auto nfd=cast(FunctionDef)x){ define(nfd); if(nfd.name) own.insert(nfd.name.id); }
		});
		Expression[] definitions;
		MapX!(Id,Id) names; // (of the variables that hold the lengths, by the names of the arrays)
		Expression.CopyArgs cargs;
		cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
			if(auto nle=cast(LambdaExp)x) return mk!LambdaExp(nle.loc,cast(FunctionDef)nle.fd.copy(args));
			auto field=cast(FieldExp)x;
			auto id=field&&field.f.id==Id.s!"length"?cast(Identifier)unwrap(field.e):null;
			if(!id||id.id in own) return cast(Expression)null;
			if(id.id !in names){
				names[id.id]=freshName();
				definitions~=mk!DefineExp(x.loc,mk!Identifier(x.loc,names[id.id]),mk!FieldExp(x.loc,mk!Identifier(id.loc,id.id),mk!Identifier(field.f.loc,"length")));
			}
			return mk!Identifier(x.loc,names[id.id]);
		};
		le.orig=cast(FunctionDef)le.fd.copy(cargs);
		le.fd=le.orig.copy();
		return definitions;
	}
	void block(CompoundExp ce){
		Expression[] statements;
		void rec(Expression e){
			if(!e) return;
			if(auto nce=cast(CompoundExp)e) return block(nce);
			if(auto nfd=cast(FunctionDef)e) return block(nfd.body_);
			if(auto le=cast(LambdaExp)e){
				if(le.loc.rep.ptr&&le.loc.rep.ptr in closures) if(auto l=lengths(le)){
					statements~=l;
					found=true;
				}
				return;
			}
			if(auto fe=cast(ForExp)e){
				if(auto range=fe.aggr.isRange){ rec(range.left); rec(range.step); rec(range.right); }
				return block(fe.bdy);
			}
			foreach(c;e.components) rec(c);
		}
		foreach(s;ce.s){
			auto de=cast(DefineExp)s;
			if(!de||!cast(LambdaExp)de.e2) rec(s); // (not a definition of a variable with a function as its value, which the reversal computes again at the same place)
			statements~=s;
		}
		ce.s=statements;
	}
	block(r);
	return found?r:null;
}
static if(language==silq){
private CompoundExp withIterationCounts(FunctionDef fd,bool all=false){ // (the source of the body of the analyzed function `fd`, with `for` loops for `repeat` loops and variables that count the iterations of `while` loops, e.g., `c:=-1; while i<n { c+=1; s:=X(dup(t)); forget(t); t:=s; i+=1; }`, where the bodies forget quantum variables of the enclosing blocks: the reversal computes them with the earlier iterations, see `ForgetResolution.project`; or `null` if there are no such loops; `all`: also for the other loops with quantum variables, e.g., whose bodies forget the values of conditions implicitly)
	if(!fd.origBody_||!fd.body_) return null;
	SetX!(const(char)*) loops; // (by location)
	foreach(x;fd.body_.subexpressions){
		CompoundExp bdy=null;
		if(auto re=cast(RepeatExp)x) bdy=re.bdy;
		if(auto we=cast(WhileExp)x) bdy=we.bdy;
		if(!bdy||!x.loc.rep.ptr||cast(WhileExp)x&&iterationCount(cast(WhileExp)x)!=Id()) continue;
		if(all){
			if(bdy.subexpressions.any!(y=>cast(Identifier)y&&y.type&&!y.type.isClassical())) loops.insert(x.loc.rep.ptr);
			continue;
		}
		auto local=declaredWithin(bdy);
		bool outer(Expression v){
			auto id=cast(Identifier)unwrap(v);
			return id&&id.meaning&&id.type&&!id.type.isClassical()&&!isVersionOf(id.meaning,local);
		}
		bool forgets=false;
		foreach(y;bdy.subexpressions){
			if(auto fe=cast(ForgetExp)y) forgets|=!fe.val&&forgottenVariables(fe).any!outer;
			else if(auto we=cast(WithExp)y) forgets|=outerForgets(we).any!(id=>outer(id));
			else if(auto ce=cast(CompoundExp)y) forgets|=ce.blscope_&&identifiersOf(ce.blscope_.forgottenVarsOnEntry~ce.blscope_.forgottenVars,ce.loc).any!(id=>outer(id));
			if(forgets) break;
		}
		if(forgets) loops.insert(x.loc.rep.ptr);
	}
	if(!loops.length) return null;
	auto r=flatSource(fd);
	CompoundExp[] blocks=[r];
	foreach(x;r.subexpressions) if(auto ce=cast(CompoundExp)x) if(!blocks.any!(b=>b is ce)) blocks~=ce;
	Expression number(int n,Location loc){
		auto lit=LiteralExp.makeInteger(n);
		lit.loc=loc;
		return lit;
	}
	bool changed=false;
	foreach(b;blocks){
		Expression[] nstatements;
		foreach(s;b.s){
			if(s.loc.rep.ptr&&s.loc.rep.ptr in loops){
				if(auto re=cast(RepeatExp)s){
					nstatements~=mk!ForExp(s.loc,mk!Identifier(s.loc,freshName()),null,ForAggregate(ForRange(false,number(0,s.loc),null,true,re.num)),re.bdy);
					changed=true;
					continue;
				}
				if(auto we=cast(WhileExp)s){
					auto loc=Location(we.loc.rep[0..0],we.loc.line),name=freshName(); // (see `iterationCount`)
					nstatements~=mk!DefineExp(loc,mk!Identifier(loc,name),mk!UMinusExp(loc,number(1,loc)));
					we.bdy.s=[cast(Expression)mk!AddAssignExp(loc,mk!Identifier(loc,name),number(1,loc))]~we.bdy.s;
					changed=true;
				}
			}
			nstatements~=s;
		}
		b.s=nstatements;
	}
	return changed?r:null;
}
private Id iterationCount(WhileExp we){ // (the variable that counts the earlier iterations of an analyzed loop, see `withIterationCounts`, or `Id()`)
	foreach(s;flatten(we.bdy.s)){
		Expression target=null;
		if(auto de=cast(DefineExp)s) target=de.e1;
		else if(auto ae=cast(AAssignExp)s) target=ae.e1;
		auto id=target?cast(Identifier)unwrap(target):null;
		if(id&&id.loc.rep.ptr&&id.loc.rep.ptr is we.loc.rep.ptr&&!id.loc.rep.length) return nameOf(id);
	}
	return Id();
}
}
static if(language==silq)
private bool changesInSource(Expression e,Id n){ // (whether a source defines or changes a variable called `n`)
	bool target(Expression l){
		l=unwrap(l);
		if(auto tpl=cast(TupleExp)l) return tpl.e.any!(x=>target(x));
		if(auto vec=cast(VectorExp)l) return vec.e.any!(x=>target(x));
		if(auto ce=cast(CatExp)l) return target(ce.e1)||target(ce.e2);
		if(auto idx=cast(IndexExp)l) return target(idx.e);
		if(auto sl=cast(SliceExp)l) return target(sl.e);
		auto id=cast(Identifier)l;
		return id&&id.id==n;
	}
	return e.subexpressions.any!(x=>cast(DefineExp)x&&target((cast(DefineExp)x).e1)||cast(AAssignExp)x&&target((cast(AAssignExp)x).e1));
}
static if(language==silq)
private CompoundExp copiedVariables(FunctionDef fd,bool parameters){ // (the source of the body of the analyzed function `fd`, which changes copies of the variables of `for` loops, e.g., `j:=i; x[j]:=X(x[j]); j+=1;` for `x[i]:=X(x[i]); i+=1;`, as the reversal of a loop starts with the values before the changes, and of the classical parameters of array and union types that it opens, see `ast.semantic_.openParameters`, e.g., `ys:=xs; ys~=[1];` for `xs~=[1];`, as the reversal receives the parameters, or, if `parameters`, of all classical parameters that it changes or whose components it takes, e.g., `l:=k; for i in 0..n { (y[i],l):=f(y[i],l); }` for `for i in 0..n { (y[i],k):=f(y[i],k); }`; `null` if there are none)
	if(!fd.origBody_||!fd.body_) return null;
	bool takesComponents(Parameter p){ return fd.body_.subexpressions.any!((x){ auto we=cast(WithExp)x; return we&&we.isIndices&&we.trans.subexpressions.any!((y){ auto id=cast(Identifier)y; return id&&id.meaning&&id.meaning.canonicalSource is p; }); }); } // (e.g., of `k` for `with { c:=k[0]; } do { … }`, which puts the component back)
	bool changed(Parameter p){ return p.name&&!p.isConst&&p.vtype&&p.vtype.isClassical()&&(parameters?changesInSource(fd.origBody_,p.name.id)||takesComponents(p):p.witnessNames.length!=0); }
	if(!fd.params.any!changed&&!fd.origBody_.subexpressions.any!(x=>cast(ForExp)x&&(cast(ForExp)x).var&&changesInSource((cast(ForExp)x).bdy,(cast(ForExp)x).var.id))) return null;
	auto r=flatSource(fd);
	Expression[] copies;
	Expression copy_(Identifier var,Location loc,CompoundExp source){
		auto name=freshName();
		renameFree(source,var.id,name);
		return mk!DefineExp(loc,mk!Identifier(loc,name),mk!Identifier(loc,var.id));
	}
	foreach(p;fd.params) if(changed(p)) copies~=copy_(p.name,p.loc,r);
	r.s=copies~r.s;
	ForExp[] loops;
	foreach(x;r.subexpressions) if(auto fe=cast(ForExp)x) if(fe.var&&changesInSource(fe.bdy,fe.var.id)) loops~=fe;
	foreach(fe;loops) fe.bdy.s=[copy_(fe.var,fe.var.loc,fe.bdy)]~fe.bdy.s;
	return r;
}
static if(language==silq)
private struct SingleAssignments{ // (the source of the body of an analyzed function where the classical versions of a variable have names of their own, e.g., `j:=k+1; (y,l):=f(y,j);` for `k+=1; (y,k):=f(y,k);`, other than those at the start and at the end of the iterations of a loop, which it only changes last, e.g., `l:=k; for i in 0..n { m:=l+i; y:=rotX(m,y); l=m; }` for `for i in 0..n { k+=i; y:=rotX(k,y); }`: the reversal can recompute all of them before it reverses the quantum operations)
	alias Env=MapX!(Id,Id); // (the names of the current versions)
	private SetX!Id names; // (the variables)
	private SetX!(const(char)*) quantumConditions; // (the conditionals with quantum conditions, by location)
	private MapX!(const(char)*,bool) reaching; // (the conditionals where only one branch reaches the code after it, by location, and whether it is the first one)
	private bool failed; // (some statement is not supported)
	private alias At=Q!(const(char)*,Id);
	private MapX!(At,Expression) mergedTypes; // (by the locations of conditionals and loops: the types of the quantum closures that they merge, also where some of the versions are classical, as they capture no quantum variables)
	private static CompoundExp loopBody(Expression e){
		if(auto fe=cast(ForExp)e) return fe.bdy;
		if(auto we=cast(WhileExp)e) return we.bdy;
		if(auto re=cast(RepeatExp)e) return re.bdy;
		if(auto dw=cast(DoWhileExp)e) return dw.bdy;
		return null;
	}
	private Expression version_(Id n,Id value,Expression s){ // (the version `value` of the variable `n`, with the type after the statement `s`)
		Expression r=mk!Identifier(s.loc,value);
		auto type=s.loc.rep.ptr?mergedTypes.get(At(s.loc.rep.ptr,n),null):null;
		return type&&!type.freeIdentifiers.any!(id=>!!(nameOf(id) in names))?mk!TypeAnnotationExp(s.loc,r,type.copy(),TypeAnnotationType.annotation):r;
	}
	private Expression defineVersion(Id m,Id n,Id value,Expression s){ return mk!DefineExp(s.loc,mk!Identifier(s.loc,m),version_(n,value,s)); }
	private static bool copyable(Expression type){ // (of the variables: classical values, or closures that can be duplicated and forgotten, whose versions can be classical or quantum)
		if(auto ft=cast(FunTy)type) return ft.captureAnnotation<=CaptureAnnotation.const_;
		return isOnlyClassical(type)&&!isTypeTy(type)&&!isQNumericTy(type);
	}
	static CompoundExp source(FunctionDef fd){ // (or `null` if there are no such variables, or if it is not supported)
		if(!fd.origBody_||!fd.body_||!fd.fscope_) return null;
		SingleAssignments sa;
		SetX!Id excluded;
		void merged(Expression at,Declaration d){
			auto type=d&&d.name?cast(FunTy)typeForDecl(d):null;
			if(type&&!isOnlyClassical(type)&&at.loc.rep.ptr) sa.mergedTypes[At(at.loc.rep.ptr,d.name.id)]=type;
		}
		visitAnalyzed(fd.body_,(Expression x){
			if(auto bdy=loopBody(x)) if(bdy.blscope_) foreach(d;bdy.blscope_.splitVars) merged(x,d);
			if(auto ite=cast(IteExp)x) foreach(b;only(ite.then,ite.othw)) if(b&&b.blscope_) foreach(d;b.blscope_.mergedVars) merged(x,d.mergedInto);
			auto le=cast(LambdaExp)x;
			if(auto nfd=le?le.fd:cast(FunctionDef)x) foreach(c;consumedCaptures(nfd)) excluded.insert(c[0].name.id);
			if(auto ite=cast(IteExp)x) if(auto loc=x.loc.rep.ptr){
				if(ite.cond.type&&!ite.cond.type.isClassical()) sa.quantumConditions.insert(loc);
				if(auto b=branchReachingEnd(ite)) sa.reaching[loc]=b is ite.then;
			}
			auto id=cast(Identifier)x;
			if(!id||!id.type||!id.meaning||!id.meaning.scope_||id.meaning.scope_.getFunction() !is fd) return;
			if(!copyable(id.type)||cast(FunctionDef)id.meaning) excluded.insert(nameOf(id));
		});
		auto r=flatSource(fd);
		if(r.s.length&&chain(r.s[0..$-1],only(r.s[$-1]).filter!(s=>!cast(ReturnExp)s)).any!(s=>s.subexpressions.any!(x=>!!cast(ReturnExp)x))) return null; // (early returns)
		MapX!(Id,size_t) count; // (of the statements that define or change the variables)
		foreach(p;fd.params) if(p.name){
			count[p.name.id]=1;
			if(!p.vtype||!copyable(p.vtype)) excluded.insert(p.name.id);
		}
		foreach(x;r.subexpressions){
			auto de=cast(DefineExp)x;
			auto ae=cast(AAssignExp)x;
			if(de||ae) foreach(id;targets(de?de.e1:ae.e1)) count[id.id]=count.get(id.id,0)+(de?1:2);
			if(auto fe=cast(ForExp)x) if(fe.var) count[fe.var.id]=count.get(fe.var.id,0)+1;
		}
		foreach(n,k;count) if(k>1&&n !in excluded) sa.names.insert(n);
		if(!sa.names.length) return null;
		Env env;
		foreach(p;fd.params) if(p.name&&p.name.id in sa.names) env[p.name.id]=p.name.id;
		r.s=sa.statements(r.s,env,(Id n)=>false);
		return sa.failed?null:r;
	}
	private static Identifier[] targets(Expression lhs){ // (the variables that a definition defines or that an assignment or an update changes, also those of components)
		lhs=unwrap(lhs);
		if(auto tpl=cast(TupleExp)lhs) return tpl.e.map!targets.joiner.array;
		if(auto vec=cast(VectorExp)lhs) return vec.e.map!targets.joiner.array;
		if(auto ce=cast(CatExp)lhs) return targets(ce.e1)~targets(ce.e2);
		if(auto idx=cast(IndexExp)lhs) return targets(idx.e);
		if(auto sl=cast(SliceExp)lhs) return targets(sl.e);
		auto id=cast(Identifier)lhs;
		return id?[id]:null;
	}
	private static Expression define(Id n,Id value,Location loc){ return mk!DefineExp(loc,mk!Identifier(loc,n),mk!Identifier(loc,value)); }
	private void mentions(Expression e,ref SetX!Id r){ // (the variables that a source mentions)
		if(!e) return;
		if(auto id=cast(Identifier)e){ if(id.id in names) r.insert(id.id); return; }
		auto le=cast(LambdaExp)e;
		if(auto fd=le?le.fd:cast(FunctionDef)e){ foreach(id;fd.freeIdentifiers) if(id.id in names) r.insert(id.id); return; }
		if(auto fe=cast(ForExp)e){
			if(auto range=fe.aggr.isRange){ mentions(range.left,r); mentions(range.step,r); mentions(range.right,r); }
			else if(auto c=fe.aggr.isContainer) mentions(c.e,r);
			return mentions(fe.bdy,r);
		}
		if(auto vfe=cast(VectorForExp)e) return mentions(vfe.fe,r);
		foreach(c;e.components) mentions(c,r);
	}
	private void reads(Expression e,ref Env env){ // (an expression reads the current versions)
		if(!e) return;
		if(auto id=cast(Identifier)e){ id.id=env.get(id.id,id.id); return; }
		if(auto le=cast(LambdaExp)e) return captures(le,le.fd,env);
		if(auto le=cast(LetExp)e){ // (its block consumes the variables that it changes)
			auto inner=env.dup;
			SetX!Id last;
			mentions(le.e,last);
			le.s.s=statements(le.s.s,inner,(Id n)=>!!(n in last));
			return reads(le.e,inner);
		}
		if(auto ite=cast(IteExp)e){
			reads(ite.cond,env);
			foreach(b;only(ite.then,ite.othw)) if(b) foreach(x;b.s) reads(x,env);
			return;
		}
		auto vfe=cast(VectorForExp)e;
		if(auto fe=vfe?vfe.fe:cast(ForExp)e){ // (the latter for a further clause of a vector comprehension)
			ranges(fe,env);
			auto inner=env.dup;
			foreach(id;chain(only(fe.var).filter!(id=>!!id),fe.pattern?targets(fe.pattern):null)) inner.remove(id.id);
			foreach(x;fe.bdy.s) reads(x,inner);
			return;
		}
		if(auto ce=cast(CallExp)e) if(auto f=cast(Identifier)ce.e) if(f.id==Id.s!"move") if(targets(ce.arg).any!(id=>!!(id.id in env))) f.id=Id.s!"dup"; // (also of a component; the reversal reads the versions in another order)
		foreach(c;e.components) reads(c,env);
	}
	private void captures(Expression e,FunctionDef fd,ref Env env){
		SetX!Id free;
		mentions(fd,free);
		foreach(n;free){
			auto m=env.get(n,n);
			if(m!=n) renameFree(e,n,m);
		}
	}
	private void ranges(ForExp fe,ref Env env){
		if(auto range=fe.aggr.isRange){ reads(range.left,env); reads(range.step,env); reads(range.right,env); }
		else if(auto c=fe.aggr.isContainer) reads(c.e,env);
	}
	private void indices(Expression e,ref Env env){ // (of the left-hand side of an assignment or an update)
		e=unwrap(e);
		if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) indices(x,env);
		else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) indices(x,env);
		else if(auto ce=cast(CatExp)e){ indices(ce.e1,env); indices(ce.e2,env); }
		else if(auto idx=cast(IndexExp)e){ indices(idx.e,env); reads(idx.a,env); }
		else if(auto sl=cast(SliceExp)e){ indices(sl.e,env); reads(sl.l,env); reads(sl.r,env); }
	}
	private Expression changed(Expression target,Expression update,ref Env env){ // (`m:=let { c:=n; c[i]=e; } in c;` for an update `n[i]=e` of the component `target`, with analyzed reads)
		auto base=targets(target)[0],loc=update.loc,n=base.id,copy_=freshName(),m=freshName();
		auto statements=[define(copy_,env.get(n,n),loc),update];
		base.id=copy_;
		env[n]=m;
		return mk!DefineExp(loc,mk!Identifier(loc,m),mk!LetExp(loc,mk!CompoundExp(loc,statements),mk!Identifier(loc,copy_)));
	}
	private void pattern(ref Expression lhs,ref Env before,ref Env env,ref Expression[] after){ // (of a definition; `after`: the changes of components that follow it)
		if(auto id=cast(Identifier)lhs){
			if(id.id !in names) return;
			auto m=freshName();
			env[id.id]=m;
			id.id=m;
		}else if(auto tae=cast(TypeAnnotationExp)lhs){
			reads(tae.t,before);
			pattern(tae.e,before,env,after);
		}else if(auto tpl=cast(TupleExp)lhs) foreach(ref x;tpl.e) pattern(x,before,env,after);
		else if(auto vec=cast(VectorExp)lhs) foreach(ref x;vec.e) pattern(x,before,env,after);
		else if(auto ce=cast(CatExp)lhs){ pattern(ce.e1,before,env,after); pattern(ce.e2,before,env,after); }
		else if(cast(IndexExp)lhs||cast(SliceExp)lhs){
			indices(lhs,before);
			auto base=targets(lhs);
			if(!base.length||base[0].id !in names) return;
			auto name=freshName(),component=lhs;
			lhs=mk!Identifier(component.loc,name);
			after~=changed(component,mk!AssignExp(component.loc,component,mk!Identifier(component.loc,name)),env);
		}else reads(lhs,before); // (e.g., a reversed call)
	}
	static Expression updated(ABinaryExp be,Expression value){ // (`value+e` for an update `x+=e`)
		import std.meta:AliasSeq;
		alias operators=AliasSeq!(AddExp,SubExp,NSubExp,MulExp,DivExp,IDivExp,ModExp,PowExp,CatExp,BitOrExp,BitXorExp,BitAndExp,AndExp,OrExp,XorExp);
		alias updates=AliasSeq!(AddAssignExp,SubAssignExp,NSubAssignExp,MulAssignExp,DivAssignExp,IDivAssignExp,ModAssignExp,PowAssignExp,CatAssignExp,BitOrAssignExp,BitXorAssignExp,BitAndAssignExp,AndAssignExp,OrAssignExp,XorAssignExp);
		static foreach(i,U;updates) if(cast(U)be) return mk!(operators[i])(be.loc,value,be.e2);
		return null;
	}
	private Expression[] statements(Expression[] s,ref Env env,scope bool delegate(Id) later){ // (`later`: whether the code after them mentions a variable)
		auto mentioned=new SetX!Id[](s.length);
		MapX!(Id,size_t) last; // (the number of the last statement that mentions a variable)
		foreach(i,x;s){
			mentions(x,mentioned[i]);
			foreach(n;mentioned[i]) last[n]=i+1;
		}
		Expression[] r;
		foreach(i,x;s) if(!failed) r~=statement(x,env,(Id n)=>last.get(n,0)>i+1||later(n));
		return r;
	}
	private Expression[] loop(Expression s,CompoundExp bdy,Expression cond,ref Env env,scope bool delegate(Id) later){ // (`cond`: of a `while` loop)
		SetX!Id mentioned,assigned;
		mentions(s,mentioned);
		foreach(x;bdy.subexpressions){
			auto de=cast(DefineExp)x;
			auto ae=cast(AAssignExp)x;
			if(de||ae) foreach(id;targets(de?de.e1:ae.e1)) if(id.id in names) assigned.insert(id.id);
		}
		Expression[] before;
		auto inner=env.dup;
		Q!(Id,Id)[] carried;
		foreach(n;assigned) if(n in env){
			auto m=freshName();
			before~=defineVersion(m,n,env[n],s);
			inner[n]=m;
			carried~=q(n,m);
		}
		reads(cond,inner);
		if(auto fe=cast(ForExp)s) foreach(id;chain(only(fe.var).filter!(id=>!!id),fe.pattern?targets(fe.pattern):null)) if(id.id in names) inner[id.id]=id.id;
		bdy.s=statements(bdy.s,inner,(Id n)=>n in mentioned||later(n));
		foreach(c;carried){
			auto m=inner.get(c[0],Id());
			if(m==Id()){ env.remove(c[0]); continue; }
			if(m!=c[1]) bdy.s~=mk!AssignExp(s.loc,mk!Identifier(s.loc,c[1]),version_(c[0],m,s));
			env[c[0]]=c[1];
			inner[c[0]]=c[1];
		}
		if(auto dw=cast(DoWhileExp)s) reads(dw.cond,inner);
		return before~s;
	}
	private Expression[] statement(Expression s,ref Env env,scope bool delegate(Id) later){
		if(auto ce=cast(CompoundExp)s){
			ce.s=statements(ce.s,env,later);
			return [s];
		}
		Expression[] definition(ref Expression lhs,Expression rhs,Expression r){
			reads(rhs,env);
			auto before=env.dup;
			Expression[] after;
			pattern(lhs,before,env,after);
			return r~after;
		}
		if(auto de=cast(DefineExp)s) return definition(de.e1,de.e2,de);
		if(auto ae=cast(AAssignExp)s){
			auto ids=targets(ae.e1);
			auto own=ids.filter!(id=>!!(id.id in names)).array;
			if(!own.length||!cast(AssignExp)s&&own.length!=1||own.length!=ids.length){
				if(own.length) failed=true;
				reads(ae.e2,env);
				indices(ae.e1,env);
				return [s];
			}
			if(cast(AssignExp)s){
				auto de=mk!DefineExp(s.loc,ae.e1,ae.e2);
				return definition(de.e1,de.e2,de);
			}
			reads(ae.e2,env);
			indices(ae.e1,env);
			if(!cast(Identifier)unwrap(ae.e1)) return [changed(ae.e1,s,env)];
			auto n=own[0].id,m=freshName(),value=updated(ae,mk!Identifier(s.loc,env.get(n,n)));
			if(!value){ failed=true; return [s]; }
			env[n]=m;
			return [mk!DefineExp(s.loc,mk!Identifier(s.loc,m),value)];
		}
		if(auto fe=cast(ForgetExp)s){
			auto tpl=cast(TupleExp)unwrap(fe.var),value=fe.val?cast(TupleExp)unwrap(fe.val):null;
			auto vars=tpl?tpl.e:[fe.var];
			bool own(Expression v){ auto id=cast(Identifier)unwrap(v); return id&&id.id in names; }
			if(vars.any!own){
				if(tpl&&fe.val&&(!value||value.length!=tpl.length)){ failed=true; return [s]; }
				Expression[] kept;
				foreach(i,v;vars){
					if(own(v)){ env.remove((cast(Identifier)unwrap(v)).id); continue; }
					auto val=tpl?value?value.e[i]:null:fe.val;
					reads(val,env);
					kept~=mk!ForgetExp(s.loc,v,val);
				}
				return kept;
			}
			reads(fe.val,env);
			return [s];
		}
		if(auto fd=cast(FunctionDef)s){
			captures(fd,fd,env);
			return [s];
		}
		if(auto ite=cast(IteExp)s){
			reads(ite.cond,env);
			auto then=env.dup,othw=env.dup;
			ite.then.s=statements(ite.then.s,then,later);
			if(ite.othw) ite.othw.s=statements(ite.othw.s,othw,later);
			auto loc=s.loc.rep.ptr;
			if(loc in reaching){
				env=reaching[loc]?then:othw;
				return [s];
			}
			auto quantum=!!(loc in quantumConditions);
			foreach(n;names){
				auto a=then.get(n,Id()),b=othw.get(n,Id());
				if(a==b){
					if(a==Id()) env.remove(n);
					else env[n]=a;
				}else if(quantum||a==Id()||b==Id()||!later(n)) env.remove(n);
				else{
					auto m=freshName();
					ite.then.s~=defineVersion(m,n,a,s);
					if(!ite.othw) ite.othw=mk!CompoundExp(s.loc,(Expression[]).init);
					ite.othw.s~=defineVersion(m,n,b,s);
					env[n]=m;
				}
			}
			return [s];
		}
		if(auto fe=cast(ForExp)s){
			ranges(fe,env);
			return loop(s,fe.bdy,null,env,later);
		}
		if(auto we=cast(WhileExp)s) return loop(s,we.bdy,we.cond,env,later);
		if(auto re=cast(RepeatExp)s){
			reads(re.num,env);
			return loop(s,re.bdy,null,env,later);
		}
		if(auto dw=cast(DoWhileExp)s) return loop(s,dw.bdy,null,env,later);
		if(auto we=cast(WithExp)s){ // (the inverse of the transformation restores the versions before it)
			SetX!Id inBody;
			mentions(we.bdy,inBody);
			auto inner=env.dup;
			we.trans.s=statements(we.trans.s,inner,(Id n)=>!!(n in inBody));
			auto after=inner.dup;
			we.bdy.s=statements(we.bdy.s,after,later);
			foreach(n;names){
				auto a=env.get(n,Id()),b=inner.get(n,Id()),c=after.get(n,Id());
				if(b!=c&&a!=b) failed=true; // (both change it)
				if(b==c) continue;
				if(c==Id()||!later(n)) env.remove(n);
				else{ // (the reversal of the body receives only this version, and recomputes the others)
					auto m=freshName();
					we.bdy.s~=define(m,c,s.loc);
					env[n]=m;
				}
			}
			return [s];
		}
		reads(s,env);
		return [s];
	}
}
static if(language==silq)
private CompoundExp separateClassicalVersions(FunctionDef fd,bool closures=false){ // (`closures`: also of closures and of variables that closures capture; the source of the body of the analyzed function `fd`, where the classical versions of variables that become quantum have other names, or `null` if there are none, e.g., `x':=1:!uint[2]; x:=x':uint[2]; x[0]:=H(x[0]);` for `x:=1:!uint[2]; x[0]:=H(x[0]);`: the reversal recomputes the classical versions of a variable, and it receives and forgets the quantum ones)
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
		if(!closures&&cast(FunTy)id.type||isTypeTy(id.type)||isQNumericTy(id.type)) excluded.insert(name);
		else if(isOnlyClassical(id.type)){ classicalAt[key]=id.type; classical.insert(name); }
		else{ quantumAt.insert(key); quantum.insert(name); }
	});
	visitStm(fd.origBody_,(Expression x){
		if(auto fe=cast(ForExp)x) if(fe.loopVar&&fe.loopVar.name) excluded.insert(fe.loopVar.name.id);
		if(closures) return;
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
	foreach(p;fd.params) if(p.name&&!p.isConst&&isOnlyClassical(p.vtype)&&!cast(FunTy)p.vtype&&!isTypeTy(p.vtype)&&!isQNumericTy(p.vtype)) classical.insert(p.name.id); // (e.g., `v` for `v[q]:=X(v[q]);`, which does not mention the classical version)
	Id[] names;
	foreach(name;classical) if(name in quantum&&name !in excluded) names~=name;
	if(hasNestedBlock(fd.body_.s)) return null;
	SetX!Key definesAgain; // (the other statements that define a parameter again which earlier statements consume, e.g., `if c { k:=1; } else { k:=2; }` after `forget(k)`)
	void findDefinitions(Expression[] ss){
		foreach(s;mergeCompound(ss)) if(!cast(DefineExp)s&&!cast(FunctionDef)s&&s.loc.rep.ptr){
			auto changes=changedNames(s);
			foreach(n;definedNames(s)) if(!changes.canFind(n)&&!readsBeforeDefining(s,n,true)) definesAgain.insert(Key(s.loc.rep.ptr,n));
			if(auto ite=cast(IteExp)s){
				findDefinitions(ite.then.s);
				if(ite.othw) findDefinitions(ite.othw.s);
			}
		}
	}
	findDefinitions(fd.body_.s);
	bool redefines(Expression s,Id name){ return target(s,name)?!cast(LetExp)unwrap((cast(DefineExp)s).e2):s.loc.rep.ptr&&Key(s.loc.rep.ptr,name) in definesAgain; } // (not, e.g., `(xs,j):=let { j+=1; … } in (xs,j);`, which changes `j`)
	auto r=flatSource(fd);
	Q!(Expression[],size_t)[] redefinitions(Expression[] ss,Id name){ // (the first statements that define a parameter again, also within branches after which it is not available, e.g., for `if c { return x; } (x,k):=h(x,k); …`, whose statements after the early return are in a branch)
		auto i=ss.countUntil!(s=>redefines(s,name));
		if(i>=0) return [q(ss,cast(size_t)i)];
		typeof(return) r;
		foreach(j,s;ss) if(auto ite=cast(IteExp)s) if(!ss[j+1..$].any!(x=>mentions(x,name))) foreach(b;only(ite.then,ite.othw)) if(b) r~=redefinitions(flatten(b.s),name);
		return r;
	}
	auto redefined=fd.params.filter!(p=>p.name&&isOnlyClassical(p.vtype)&&p.name.id !in excluded&&redefinitions(r.s,p.name.id).length).map!(p=>p.name.id).array; // (parameters)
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
	static Identifier[] occurrencesOf(Expression s,Id name){ // (also the free ones in closures and local functions)
		Identifier[] r;
		visitStm(s,(Expression x){
			auto le=cast(LambdaExp)x;
			if(auto id=cast(Identifier)x){ if(id.id==name) r~=id; }
			else if(auto nfd=le?le.fd:cast(FunctionDef)x) foreach(id;nfd.freeIdentifiers) if(id.id==name) r~=id;
		});
		return r;
	}
	static void update(Expression e){ // (the sources of closures with other names, from which their copies are made)
		visitStm(e,(Expression x){
			auto le=cast(LambdaExp)x;
			if(auto nfd=le?le.fd:cast(FunctionDef)x) update(nfd.body_);
			if(le) le.orig=le.fd.copy();
		});
	}
	Expression conversion(Id to,Id from,Expression type,Location loc){ // (`to:=from:τ` for the quantum type `τ` of the classical type `type`)
		import ast.semantic_:getQuantumElements;
		auto ntype=type?getQuantumElements(type):null;
		if(auto ft=cast(ProductTy)type) ntype=productTy(ft.isConst,ft.names,ft.dom,ft.cod,ft.isSquare,ft.isTuple,max(ft.captureAnnotation,CaptureAnnotation.const_),ft.annotation,false);
		static bool local(Expression e){ return e.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning)); }
		if(auto vt=cast(VectorTy)ntype) if(local(vt.num)) ntype=arrayTy(vt.next);
		if(!ntype||local(ntype)) return null;
		auto t=ntype.copy();
		foreach(x;t.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.name) id.id=nameOf(id);
		return mk!DefineExp(loc,mk!Identifier(loc,to),mk!TypeAnnotationExp(loc,mk!Identifier(loc,from),t,TypeAnnotationType.annotation));
	}
	void process(ref Expression[] statements,MapSX!(Id,Version) versions){ // (of a variable of an enclosing block only the versions that the block defines, e.g., of `v` for `forget(v); v:=(1,0):!𝔹^2; v[q]:=X(v[q]);`)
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
			foreach(name;names){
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
			void block(CompoundExp b){ if(b) process(b.s,MapSX!(Id,Version).init); }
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
	process(r.s,parameters);
	if(failed) return null;
	foreach(name;redefined) foreach(e;redefinitions(r.s,name)){ // (the later versions of a parameter that the function consumes and defines again, e.g., `x` for `(a,b):=x; x:=[b,a];`: the reversal receives the parameter)
		auto fresh=freshName();
		if(auto id=target(e[0][e[1]],name)) id.id=fresh;
		else foreach(id;occurrencesOf(e[0][e[1]],name)) id.id=fresh;
		foreach(s;e[0][e[1]+1..$]) foreach(id;occurrencesOf(s,name)) id.id=fresh;
		changed=true;
	}
	if(!changed) return null;
	if(closures) update(r);
	return r;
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
		if(!id.name.canFind("₍")||PreparedStatements.knownLengths.any!(d=>d.getId==id.id)) return false; // (see `isUnionWitness`: the copies of the types do not keep the meanings)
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
		return fd&&(lifted(le)||fd.ftype&&!fd.isSquare&&!fd.ftype.cod.isClassical()&&(classicalPaths(fd.ftype.cod).length||fd.params.any!(p=>SeparatedParameters.mixed(p))));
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
			if(auto fe=cast(ForgetExp)s) if(!fe.val) if(auto id=cast(Identifier)unwrap(fe.var)) if(id.id in active) continue; // (a call has consumed its captures)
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
			auto le=cast(LambdaExp)x,nfd=le?le.fd:cast(FunctionDef)x,loc=x.loc.rep.ptr;
			if(!nfd||!loc) return;
			if(auto other=l.analyzed.get(loc,null)) if(consumedCaptures(other).length||!consumedCaptures(nfd).length) return; // (a loop that a lowered loop replaces does not show what its functions consume, but the lowered loop does)
			l.analyzed[loc]=nfd;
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
	static Shape* shapeOf(Expression[] types){ // (of a variable whose versions have these types, e.g., with variables for the components of `x` in `x:=(0,q); x[0]=dup(r);`, whose first component becomes quantum; `null` if their components do not correspond)
		if(!types.any!mixed) return shapeOf(types[0]);
		auto tts=types.map!openedTuple.array;
		if(tts.any!(tt=>!tt||tt.length!=tts[0].length)) return null;
		auto r=new Shape;
		foreach(i;0..tts[0].length){
			auto c=shapeOf(tts.map!(tt=>tt[i]).array);
			if(!c) return null;
			r.components~=c;
		}
		return r;
	}
	static Id[] indexed(Expression source){ // (the variables that a source assigns to at indices that are not constants, or slices of them)
		Id[] r;
		void target(Expression e){
			e=unwrap(e);
			if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) target(x);
			else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) target(x);
			else if(auto ce=cast(CatExp)e){ target(ce.e1); target(ce.e2); }
			else if(cast(IndexExp)e||cast(SliceExp)e){
				bool constant=true;
				for(;;){
					if(auto idx=cast(IndexExp)e){ constant&=!!idx.a.asIntegerConstant(); e=unwrap(idx.e); }
					else if(auto sl=cast(SliceExp)e){ constant=false; e=unwrap(sl.e); }
					else break;
				}
				if(auto id=constant?null:cast(Identifier)e) r~=id.id;
			}
		}
		foreach(x;source.subexpressions){
			auto le=cast(LambdaExp)x;
			if(auto nfd=le?le.fd:cast(FunctionDef)x){ if(nfd.body_) r~=indexed(nfd.body_); }
			else if(auto de=cast(DefineExp)x) target(de.e1);
			else if(auto ae=cast(AAssignExp)x) target(ae.e1);
		}
		return r;
	}
	private static Expression[] components(Expression e){ // (of a tuple or vector expression)
		if(auto tpl=cast(TupleExp)e) return tpl.e;
		if(auto vec=cast(VectorExp)e) return vec.e;
		return null;
	}
	void collect(FunctionDef fd){
		IdMapSX!(FunctionDef,MapSX!(Id,Expression[])) types; // (of the versions of the variables; `null` for those that are not replaced)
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
			auto own=&types.require(f,MapSX!(Id,Expression[]).init);
			if(isUnionWitness(m)||m.isConst) (*own)[name]=[cast(Expression)null];
			else{
				auto versions=&own.require(name,(Expression[]).init);
				if(!(*versions).any!(t=>t is type||t&&t==type)) *versions~=type;
			}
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
		SetX!Id atIndices;
		foreach(n;indexed(fd.origBody_)) atIndices.insert(n);
		foreach(f,ts;types){
			auto own=&variables.require(f,Shapes.init);
			foreach(n,vs;ts) (*own)[n]=vs.any!mixed&&vs.all!(type=>!!type)&&n !in atIndices?shapeOf(vs):null;
		}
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
		if(!afd){ // (also in code that the analysis skips, e.g., in the `else` branch of `if 1<3 { … } else { … }`, which stays as it is)
			failed|=!loc.rep.ptr;
			return fd.copy();
		}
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
private FunctionDef calledFunction(Expression e){ // (the function that the expression `e` of a call names, also through variables, e.g., `g` for `h(q)` after `h:=g;` with a function `g` outside of all functions, or `null`)
	auto id=cast(Identifier)unwrap(e);
	auto fd=id&&id.meaning?cast(FunctionDef)id.meaning.canonicalSource:null;
	if(fd||!id||!id.meaning) return fd;
	SetX!Declaration seen;
	for(;;){
		auto vd=cast(VarDecl)id.meaning.canonicalSource;
		if(!vd||vd in seen||!vd.initializer||vd.mergedFrom.length) return null;
		seen.insert(vd);
		id=cast(Identifier)unwrap(vd.initializer);
		if(!id||!id.meaning) return null;
		if(auto r=cast(FunctionDef)id.meaning.canonicalSource) return r.isToplevelDeclaration()?r:null;
	}
}
private FunctionDef returnedFunction(FunctionDef fd){ // (the function that a function with parameters in square brackets returns, e.g., `λ(x:𝔹^n)mfree{ … }` for `def g[n:!ℕ](x:𝔹^n)mfree{ … }`, or `null`)
	auto ret=fd.isSquare&&fd.body_&&fd.body_.s.length==1?cast(ReturnExp)fd.body_.s[0]:null;
	auto le=ret?cast(LambdaExp)unwrap(ret.e):null;
	return le?le.fd:null;
}
private FunctionDef withSquareParameters(FunctionDef slice,FunctionDef fd){ // (the function `slice`, which is not analyzed, with the parameters in square brackets of the analyzed function `fd`, e.g., `def s[n:!ℕ](k:!ℕ)⇒k+n;` for `def s(k:!ℕ)⇒k+n;` and `def g[n:!ℕ](x:𝔹^n,k:!ℕ)mfree{ … return (x,k+n); }`)
	FunctionDef[] generic;
	for(auto g=fd;g&&g.isSquare;g=returnedFunction(g)) generic~=g;
	foreach_reverse(g;generic){
		auto lfd=new FunctionDef(null,slice.params,slice.isTuple,null,slice.body_);
		lfd.copyIntrinsicFieldsFrom(slice);
		lfd.loc=slice.loc;
		auto returned=mk!ReturnExp(slice.loc,mk!LambdaExp(slice.loc,lfd));
		auto outer=new FunctionDef(slice.name.copy(),g.params.map!(p=>p.copy()).array,g.isTuple,null,mk!CompoundExp(slice.loc,[cast(Expression)returned]));
		outer.copyIntrinsicFieldsFrom(slice);
		outer.annotation=pure_;
		outer.inferAnnotation=true;
		outer.isSquare=true;
		outer.loc=slice.loc;
		slice=outer;
	}
	return slice;
}
private struct InlinedFunctions{ // (calls of functions that return closures which consume variables that they capture, as the code of these functions, e.g., `y:=x; g:=λ()mfree⇒H(y); r:=g();` for `g:=mk(x); r:=g();` with `def mk(y:𝔹)⇒λ()mfree⇒H(y);`: the reversal of a call of such a closure needs its code, see `LiftedFunctions`)
	alias Key=Q!(const(char)*,size_t);
	FunctionDef fd;
	MapX!(Key,Q!(CallExp,FunctionDef)) calls; // (the analyzed calls with these functions, by location)
	SetX!Id own; // (the variables of `fd`)
	static bool consuming(Expression type){
		auto ft=cast(FunTy)type;
		return ft&&!ft.isSquare&&ft.captureAnnotation>CaptureAnnotation.const_;
	}
	static bool returnsConsuming(Expression type){ // (whether it is the type of functions that return such closures, e.g., of `h:=mk(3);` for `def mk(k:!ℕ)⇒λ(x:𝔹)⇒λ()mfree⇒rotX(k,x);`)
		for(auto ft=cast(FunTy)type;ft;ft=cast(FunTy)ft.cod) if(consuming(ft.cod)) return true;
		return false;
	}
	MapX!(Id,LambdaExp) lambdas; // (the values of the variables that hold classical closures and are defined once)
	FunctionDef calledLambda(Expression callee){
		callee=unwrap(callee);
		if(auto le=cast(LetExp)callee) callee=unwrap(le.e); // (at its last use)
		auto id=cast(Identifier)callee;
		auto le=id?lambdas.get(nameOf(id),null):null;
		return le?le.fd:null;
	}
	static Key keyOf(Expression e){ return Key(e.loc.rep.ptr,e.loc.rep.length); }
	FunctionDef inlinable(CallExp ce){ // (the function whose code can stand for a call, or `null`)
		import ast.looplowering:containsReturn;
		Expression function_=ce.e;
		auto squares=SeparatedResults.squareArguments(function_);
		auto g=calledFunction(function_);
		if(!g&&!squares.length) g=calledLambda(function_);
		auto efd=g?SeparatedResults.evaluated(g):null;
		if(!efd||!efd.body_||!efd.origBody_||efd.isSemError()||efd is fd||!efd.origBody_.s.length||!cast(ReturnExp)efd.origBody_.s[$-1]||efd.origBody_.s[0..$-1].any!containsReturn) return null;
		if(efd.body_.subexpressions.any!(x=>cast(Identifier)x&&(cast(Identifier)x).meaning&&((cast(Identifier)x).meaning.canonicalSource is g||(cast(Identifier)x).meaning.canonicalSource is efd))) return null; // (recursive)
		for(auto f=g;f&&f.isSquare;f=returnedFunction(f)) if(f.params.any!(p=>!p.name||!p.vtype||!isNumericTy(p.vtype))) return null;
		if(efd.params.any!(p=>!p.name||!p.vtype||p.vtype.freeIdentifiers.any!(id=>!id.meaning))) return null;
		foreach(d;g.capturedDecls) if(d&&d.name&&!d.isToplevelDeclaration()&&!cast(FunctionDef)d){ // (the code reads the versions where the function is defined)
			import ast.semantic_:typeForDecl;
			auto type=typeForDecl(d);
			if(!type||!type.isClassical()) return null;
			size_t changes=0;
			foreach(x;fd.origBody_.subexpressions) if((cast(DefineExp)x||cast(AssignExp)x||cast(AAssignExp)x)&&changesInSource(x,d.name.id)) changes++;
			if(changes>(fd.params.any!(p=>p.name&&p.name.id==d.name.id)?0:1)) return null;
		}
		if(g.isToplevelDeclaration()&&g.freeIdentifiers.any!(id=>id.id in own)) return null; // (which would name variables of `fd`)
		return efd;
	}
	void collect(){
		bool needed=false;
		foreach(p;fd.params) if(p.name) own.insert(p.name.id);
		foreach(n;definedWithin(fd.origBody_)) own.insert(n);
		visitAnalyzed(fd.body_,(Expression x){
			auto de=cast(DefineExp)x;
			auto id=de?cast(Identifier)unwrap(de.e1):null;
			auto le=id&&id.type&&id.type.isClassical()?cast(LambdaExp)unwrap(de.e2):null;
			if(le&&(returnsConsuming(id.type)||consuming(id.type))) lambdas[nameOf(id)]=le;
		});
		foreach(n,_;lambdas.dup){
			size_t definitions=0;
			foreach(x;fd.origBody_.subexpressions) if((cast(DefineExp)x||cast(AAssignExp)x)&&changesInSource(x,n)) definitions++;
			if(definitions!=1) lambdas.remove(n);
		}
		visitAnalyzed(fd.body_,(Expression x){
			auto ce=cast(CallExp)x;
			if(!ce||ce.isSquare||!ce.loc.rep.ptr) return;
			auto callee=unwrap(ce.e);
			if(auto le=cast(LetExp)callee) callee=unwrap(le.e); // (at its last use)
			if(consuming(ce.e.type)&&!cast(LambdaExp)callee&&!calledFunction(callee)) needed=true;
			if(consuming(ce.type)||returnsConsuming(ce.type)) if(auto g=inlinable(ce)) calls[keyOf(ce)]=q(ce,g);
		});
		if(!needed) calls.clear();
	}
	static void rename(Expression e,MapSX!(Id,Id) names){ // (also where nested functions define captured variables again)
		if(!e) return;
		if(auto id=cast(Identifier)e){
			if(auto n=names.getPtr(id.id)) id.id=*n;
			return;
		}
		auto le=cast(LambdaExp)e;
		if(auto nfd=le?le.fd:cast(FunctionDef)e){
			if(!le) rename(nfd.name,names);
			auto inner=names.dup;
			foreach(p;nfd.params){
				rename(p.dtype,inner);
				if(p.name) inner.remove(p.name.id);
			}
			rename(nfd.rret,inner);
			rename(nfd.body_,inner);
			if(le) le.orig=le.fd.copy(); // (for copies)
			return;
		}
		if(auto fe=cast(ForExp)e){
			rename(fe.var,names);
			if(auto range=fe.aggr.isRange){ rename(range.left,names); rename(range.step,names); rename(range.right,names); }
			else if(auto c=fe.aggr.isContainer) rename(c.e,names);
			return rename(fe.bdy,names);
		}
		if(auto vfe=cast(VectorForExp)e) return rename(vfe.fe,names);
		if(auto tae=cast(TypeAnnotationExp)e) rename(tae.t,names);
		foreach(c;e.components) rename(c,names);
	}
	static void relocate(CompoundExp code){ // (gives a copy of the source of a function locations of its own, in a copy of its text: other conversions identify the parts of a function by their locations)
		auto source=code.loc.rep.length?Source.get(code.loc.rep):null;
		if(!source) return;
		auto text=source.code;
		auto start=code.loc.rep.ptr-text.ptr,end=start+code.loc.rep.length;
		while(start>0&&text[start-1]!='\n') start--;
		while(end<text.length&&text[end]!='\n') end++;
		auto base=text.ptr+start,copied=new Source(source.name,text[start..end]~"\0\0\0\0").code;
		void move(ref Location l){
			if(l.rep.ptr<base||l.rep.ptr+l.rep.length>text.ptr+end) return;
			l.rep=copied[l.rep.ptr-base..$][0..l.rep.length];
		}
		void rec(Expression e){
			if(!e) return;
			move(e.loc);
			auto nfd=cast(FunctionDef)e;
			if(auto le=cast(LambdaExp)e) nfd=le.fd;
			if(nfd){
				move(nfd.loc);
				if(nfd.name) move(nfd.name.loc);
				foreach(p;nfd.params){ move(p.loc); if(p.name) move(p.name.loc); rec(p.dtype); }
				rec(nfd.rret);
				rec(nfd.body_);
				if(auto le=cast(LambdaExp)e) le.orig=le.fd.copy(); // (for copies)
				return;
			}
			if(auto fe=cast(ForExp)e){
				if(fe.var) move(fe.var.loc);
				if(auto range=fe.aggr.isRange){ rec(range.left); rec(range.step); rec(range.right); }
				else if(auto c=fe.aggr.isContainer) rec(c.e);
				return rec(fe.bdy);
			}
			foreach(c;e.components) rec(c);
		}
		rec(code);
	}
	Expression[] inlined(CallExp ce,CallExp ace,FunctionDef g,Expression target){ // (the statements for `target:=ce;`, or `null`)
		auto loc=ce.loc;
		Expression define(Expression l,Expression r){ return mk!DefineExp(loc,l,r); }
		Expression variable(Id n){ return mk!Identifier(loc,n); }
		MapSX!(Id,Id) names;
		auto body_=flatSource(g);
		relocate(body_);
		foreach(n;definedWithin(body_)) names[n]=freshName();
		foreach(p;g.params) names[p.name.id]=freshName();
		Expression[] r;
		Expression analyzed=ace.e;
		auto squares=SeparatedResults.squareArguments(analyzed);
		if(squares.length){
			auto outer=calledFunction(analyzed);
			foreach_reverse(a;squares){ // (the parameters in square brackets)
				if(!outer||!outer.isSquare) return null;
				auto tpl=outer.isTuple?cast(TupleExp)unwrap(a):null;
				if(outer.isTuple&&(!tpl||tpl.length!=outer.params.length)) return null;
				foreach(i,p;outer.params){
					names[p.name.id]=freshName();
					r~=define(variable(names[p.name.id]),reevaluationCopy(tpl?tpl.e[i]:a));
				}
				outer=returnedFunction(outer);
			}
		}
		auto arg=unwrap(ce.arg);
		auto tpl=g.isTuple?cast(TupleExp)arg:null;
		if(g.isTuple&&(!tpl||tpl.length!=g.params.length)){
			Expression[] ns;
			foreach(p;g.params){
				if(p.isConst) return null;
				ns~=variable(names[p.name.id]);
			}
			r~=define(mk!TupleExp(loc,ns),ce.arg.copy());
		}else foreach(i,p;g.params){
			auto a=tpl?tpl.e[i]:ce.arg;
			if(p.isConst&&!p.vtype.isClassical()){ // (which the call only reads)
				auto id=cast(Identifier)a;
				if(!id) return null;
				names[p.name.id]=id.id;
				continue;
			}
			r~=define(variable(names[p.name.id]),a.copy());
		}
		rename(body_,names);
		auto ret=cast(ReturnExp)body_.s[$-1];
		return r~body_.s[0..$-1]~define(target,ret.e);
	}
	bool changed=false;
	void block(CompoundExp ce){
		Expression[] r;
		foreach(s;ce.s){
			rec(s);
			auto de=cast(DefineExp)s;
			if(!de&&!cast(ReturnExp)s&&!cast(CallExp)s){ r~=s; continue; }
			for(;;){ // (one call after the other)
				CallExp found=null;
				void find(Expression e){
					if(!e||found||cast(LambdaExp)e||cast(FunctionDef)e||cast(IteExp)e||cast(ALogicExp)e||cast(LetExp)e||cast(VectorForExp)e) return;
					foreach(c;e.components) find(c); // (its arguments and its function first)
					if(auto c=cast(CallExp)e) if(!found&&c.loc.rep.ptr&&keyOf(c) in calls) found=c;
				}
				find(de?de.e2:s);
				if(!found) break;
				auto call=calls[keyOf(found)];
				calls.remove(keyOf(found));
				auto whole=de&&unwrap(de.e2) is found&&de.e2 is found;
				auto tmp=whole?Id.init:freshName();
				auto statements=inlined(found,call[0],call[1],whole?de.e1:mk!Identifier(found.loc,tmp));
				if(!statements) continue;
				changed=true;
				r~=statements;
				if(whole){ s=null; break; }
				Expression.CopyArgs cargs;
				cargs.mapExp=(Expression x,ref Expression.CopyArgs _)=>x is found?mk!Identifier(found.loc,tmp):null;
				s=s.copy(cargs);
				de=cast(DefineExp)s;
			}
			if(s) r~=s;
		}
		ce.s=r;
	}
	void rec(Expression e){
		if(!e||cast(FunctionDef)e||cast(LambdaExp)e) return;
		if(auto ce=cast(CompoundExp)e) return block(ce);
		if(auto fe=cast(ForExp)e) return rec(fe.bdy);
		foreach(c;e.components) rec(c);
	}
	static CompoundExp source(FunctionDef fd){ // (of the body of the analyzed function `fd` with such code, or `null` if there are no such calls)
		if(!fd.origBody_||!fd.body_) return null;
		InlinedFunctions r;
		r.fd=fd;
		r.collect();
		if(!r.calls.length) return null;
		auto src=flatSource(fd);
		r.block(src);
		return r.changed?src:null;
	}
}
private struct SeparatedParameters{ // (calls of functions that consume tuples with classical and quantum components, as calls of versions of these functions that take each component as a parameter, e.g., `g'(q,1)` with `def g'(x:𝔹,k:!ℕ)mfree{ t:=(x,k); … }` for `g((q,1))` with `def g(t:𝔹×!ℕ)mfree{ … }`, as the reversal of a call takes its classical arguments as inputs, but not the classical components of other arguments, see `ReverseCallRewriter`; also calls whose argument is another expression for the tuple of the arguments, e.g., `(x,k):=g(q); h(x,k)` for `h(g(q))`)
	alias Key=Q!(const(char)*,size_t);
	static struct Call{
		FunctionDef function_; // (with such parameters, or `null`)
		size_t nargs; // (the length of the tuple if the argument is not a tuple expression, e.g., 2 for `h(g(q))` with `def h(x:𝔹,k:!ℕ)mfree{ … }`)
		Expression type; // (see `componentType`)
	}
	FunctionDef fd;
	MapX!(Key,Call) calls; // (the analyzed calls that change, by location)
	MapX!(const(char)*,FunctionDef) local; // (the functions among them that `fd` defines, by location)
	IdMapX!(FunctionDef,Id) names; // (of the versions)
	SetX!FunctionDef failed;
	static bool separable(Expression type){ return !type.isClassical()&&type.isTupleTy()&&classicalPaths(type).length; }
	static bool mixed(Parameter p){ return p.name&&!p.isConst&&p.vtype&&separable(p.vtype); }
	static Expression value(Expression type,Location loc,ref Parameter[] params){ // (of the type `type`, from new parameters, or `null` if the program cannot state their types)
		if(!separable(type)){
			auto ptype=LiftedFunctions.parameterType(type);
			if(!ptype) return null;
			auto name=freshName();
			params~=mk!Parameter(loc,false,mk!Identifier(loc,name),ptype);
			return mk!Identifier(loc,name);
		}
		auto tt=type.isTupleTy();
		Expression[] r;
		foreach(i;0..tt.length){
			auto component=value(tt[i],loc,params);
			if(!component) return null;
			r~=component;
		}
		return mk!TupleExp(loc,r);
	}
	static bool separate(FunctionDef efd,FunctionDef source){ // (changes `source`, a copy of the source of the analyzed function `efd`; `false` if this is not supported)
		if(source.params.length!=efd.params.length) return false;
		Parameter[] params;
		Expression[] first;
		SetX!Id separated;
		foreach(i,p;source.params){
			if(!mixed(efd.params[i])){ params~=p; continue; }
			auto v=value(efd.params[i].vtype,p.loc,params);
			if(!v) return false;
			separated.insert(p.name.id);
			first~=mk!DefineExp(p.loc,mk!Identifier(p.loc,p.name.id),v);
		}
		bool mentions(Expression type){ return type&&type.freeIdentifiers.any!(id=>id.id in separated); } // (e.g., `𝔹^(t[1])`)
		if(!first.length||mentions(source.rret)||params.any!(p=>mentions(p.dtype))) return false;
		source.params=params;
		source.isTuple|=params.length!=1;
		source.body_.s=first~source.body_.s;
		return true;
	}
	static FunctionDef componentVersion(FunctionDef fd,Scope sc){ // (see `FunctionDef.componentParameters`, or `null`)
		if(fd.componentParameters) return fd.componentParameters is fd?null:fd.componentParameters;
		fd.componentParameters=fd;
		auto tt=fd.params.length==1&&!fd.isSquare&&fd.origBody_&&mixed(fd.params[0])?fd.params[0].vtype.isTupleTy():null;
		if(!tt) return null;
		auto p=fd.params[0],loc=p.loc;
		Parameter[] params;
		Expression[] components;
		foreach(i;0..tt.length){
			auto type=LiftedFunctions.parameterType(tt[i]);
			if(!type) return null;
			auto name=freshName();
			params~=mk!Parameter(loc,false,mk!Identifier(loc,name),type);
			components~=mk!Identifier(loc,name);
		}
		if(fd.rret&&fd.rret.freeIdentifiers.any!(id=>id.id==p.name.id)) return null;
		auto id=new Identifier(freshName());
		id.loc=fd.name?fd.name.loc:fd.loc;
		auto r=new FunctionDef(id,params,true,fd.rret?fd.rret.copy():null,flatSource(fd));
		r.copyIntrinsicFieldsFrom(fd);
		r.loc=fd.loc;
		r.body_.s=mk!DefineExp(loc,mk!Identifier(loc,p.name.id),mk!TupleExp(loc,components))~r.body_.s;
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		r=cast(FunctionDef)presemantic(r,sc);
		if(r) r=functionDefSemantic(r,sc);
		if(!r||!r.isSemCompleted()&&r.sstate!=SemState.passive) return null;
		if(r.sstate==SemState.passive) r.setSemCompleted(); // (as in `classicalSlice`)
		return fd.componentParameters=r;
	}
	static FunctionDef versionSource(FunctionDef fd,Id name){ // (of the analyzed function `fd`, or `null`)
		auto efd=SeparatedResults.evaluated(fd);
		if(!efd||!efd.origBody_) return null;
		auto id=new Identifier(name);
		id.loc=fd.name.loc;
		auto source=new FunctionDef(id,efd.params.map!(p=>p.copy()).array,efd.isTuple,efd.rret?efd.rret.copy():null,flatSource(efd));
		source.copyIntrinsicFieldsFrom(efd);
		source.loc=efd.loc;
		return separate(efd,source)?withSquareParameters(source,fd):null;
	}
	static FunctionDef versionOf(FunctionDef fd){ // (of a function that is not local, or `null`)
		if(fd.separatedParameters) return fd.separatedParameters is fd?null:fd.separatedParameters;
		fd.separatedParameters=fd;
		auto sc=fd.scope_,r=sc?versionSource(fd,freshName()):null;
		if(!r) return null;
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		r=cast(FunctionDef)presemantic(r,sc);
		if(r) r=functionDefSemantic(r,sc);
		if(!r||!r.isSemCompleted()&&r.sstate!=SemState.passive) return null;
		if(r.sstate==SemState.passive) r.setSemCompleted(); // (as in `classicalSlice`)
		return fd.separatedParameters=r;
	}
	static FunctionDef callee(CallExp ce){ // (a function that the program defines, with such parameters, or `null`)
		Expression function_=ce.isSquare?null:ce.e;
		if(function_) SeparatedResults.squareArguments(function_);
		auto fd=function_?calledFunction(function_):null;
		if(!fd||!fd.name||!fd.body_||fd.isSemError()) return null;
		auto efd=SeparatedResults.evaluated(fd);
		return efd&&efd.ftype&&efd.ftype.annotation>=Annotation.mfree&&efd.params.any!mixed?fd:null;
	}
	static Expression componentType(CallExp ce){ // (the type of a function value whose parameter is such a tuple, as a function that takes the components as parameters, e.g., `𝔹×!ℕ !→mfree 𝔹` for `h` in `h((q,1))` with `h:=if c then g else k;` and `def g(t:𝔹×!ℕ)mfree{ … }`, see `FunctionDef.componentParameters`, or `null`)
		auto ft=ce.isSquare?null:cast(FunTy)ce.e.type;
		if(!ft||ft.isSquare||ft.isTuple||ft.nargs!=1||ft.isConst[0]||ft.annotation<Annotation.mfree||!ft.isClassical()||!separable(ft.argTy(0))) return null;
		if(ft.argTy(0).freeIdentifiers.any!(id=>!id.meaning)||ft.cod.freeIdentifiers.any!(id=>!id.meaning)) return null;
		return LiftedFunctions.parameterType(funTy(new bool[](ft.argTy(0).isTupleTy().length),ft.argTy(0),ft.cod,false,true,ft.annotation,true));
	}
	static size_t unnamedArguments(CallExp ce){ // (see `Call.nargs`; 0 if the reversal of the call supports them)
		auto ft=ce.isSquare?null:cast(FunTy)ce.e.type;
		if(!ft||!ft.isTuple||ft.nargs<2||cast(TupleExp)ce.arg) return 0;
		auto classical=iota(ft.nargs).map!(i=>ft.argTy(i).isClassical()).array;
		return classical.any&&iota(ft.nargs).all!(i=>classical[i]||!ft.isConst[i])?ft.nargs:0;
	}
	bool hasVersion(FunctionDef g){
		if(g in names) return true;
		if(g in failed) return false;
		auto isLocal=fd.fscope_&&g.scope_&&g.scope_.isNestedIn(fd.fscope_);
		auto name=freshName();
		if(isLocal?!g.loc.rep.ptr||!versionSource(g,name):!g.isToplevelDeclaration()||!versionOf(g)){
			failed.insert(g);
			return false;
		}
		names[g]=isLocal?name:versionOf(g).name.id;
		if(isLocal) local[g.loc.rep.ptr]=g;
		return true;
	}
	void collect(){
		visitAnalyzed(fd.body_,(Expression x){
			auto ce=cast(CallExp)x;
			if(!ce||!ce.loc.rep.ptr) return;
			auto g=callee(ce);
			auto call=Call(g&&hasVersion(g)?g:null,unnamedArguments(ce));
			if(!call.function_) call.type=componentType(ce);
			if(call.function_||call.nargs||call.type) calls[Key(ce.loc.rep.ptr,ce.loc.rep.length)]=call;
		});
	}
	Expression[] components(Expression e,Expression type,Location loc,ref Expression[] first){ // (of an argument, after the definitions `first`)
		if(!separable(type)) return [e];
		auto tt=type.isTupleTy();
		auto tpl=cast(TupleExp)e;
		auto vec=cast(VectorExp)e;
		auto es=tpl?tpl.e:vec?vec.e:null;
		if(es.length!=tt.length){
			auto names=iota(tt.length).map!(i=>freshName()).array;
			first~=mk!DefineExp(loc,mk!TupleExp(loc,names.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array),e);
			es=names.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array;
		}
		Expression[] r;
		foreach(i,c;es) r~=components(c,tt[i],loc,first);
		return r;
	}
	Expression changed(CallExp ce,Call call,ref Expression.CopyArgs args){ // (the call `ce` in the source)
		auto efd=call.function_?SeparatedResults.evaluated(call.function_):null;
		auto loc=ce.arg.loc;
		Expression[] first,r;
		auto arg=ce.arg.copy(args);
		if(efd&&!efd.isTuple) r=components(arg,efd.params[0].vtype,loc,first);
		else{
			auto nargs=efd?efd.params.length:call.type?(cast(FunTy)call.type).nargs:call.nargs;
			auto tpl=cast(TupleExp)arg;
			Expression[] es=tpl?tpl.e:null;
			if(es.length!=nargs){
				auto names=iota(nargs).map!(i=>freshName()).array;
				first~=mk!DefineExp(loc,mk!TupleExp(loc,names.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array),arg);
				es=names.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array;
			}
			foreach(i,e;es) r~=efd&&mixed(efd.params[i])?components(e,efd.params[i].vtype,loc,first):[e];
		}
		Expression function_=ce.e;
		auto squares=SeparatedResults.squareArguments(function_);
		Expression nfunction=efd?mk!Identifier(function_.loc,names[call.function_]):function_.copy(args);
		foreach_reverse(a;squares) nfunction=mk!CallExp(ce.e.loc,nfunction,a.copy(args),true,false);
		if(call.type) nfunction=mk!TypeAnnotationExp(ce.e.loc,nfunction,call.type.copy(),TypeAnnotationType.annotation);
		Expression res=mk!CallExp(ce.loc,nfunction,mk!TupleExp(loc,r),false,false);
		if(!first.length) return res;
		auto result=freshName();
		return mk!LetExp(ce.loc,mk!CompoundExp(ce.loc,first~mk!DefineExp(ce.loc,mk!Identifier(ce.loc,result),res)),mk!Identifier(ce.loc,result));
	}
	SetX!(const(char)*) quantum; // (the quantum variables in the analyzed function, by location)
	Expression evaluatedBefore(Expression e,ref Expression[] statements,ref SetX!Id read){ // (`e`, a part of a statement, whose arguments that `changed` defines first become the statements `statements` before it; `read`: the quantum variables that the statement reads or consumes before `e`)
		if(auto le=cast(LetExp)e){
			bool changedCall=le.loc.rep.ptr&&Key(le.loc.rep.ptr,le.loc.rep.length) in calls;
			SetX!Id mentioned;
			visitAnalyzed(le.s,(Expression x){ if(auto id=cast(Identifier)x) if(id.loc.rep.ptr&&id.loc.rep.ptr in quantum) mentioned.insert(id.id); });
			if(changedCall&&!mentioned.any!(n=>n in read)){
				foreach(s;le.s.s[0..$-1]){
					auto de=cast(DefineExp)s;
					SetX!Id none;
					de.e2=evaluatedBefore(de.e2,statements,none);
					statements~=de;
				}
				return (cast(DefineExp)le.s.s[$-1]).e2;
			}
			foreach(n;mentioned) read.insert(n);
			return e;
		}
		if(auto id=cast(Identifier)e){
			if(id.loc.rep.ptr&&id.loc.rep.ptr in quantum) read.insert(id.id);
			return e;
		}
		if(auto ce=cast(CallExp)e){
			ce.e=evaluatedBefore(ce.e,statements,read);
			ce.arg=evaluatedBefore(ce.arg,statements,read);
			return e;
		}
		if(auto tpl=cast(TupleExp)e){
			foreach(ref c;tpl.e) c=evaluatedBefore(c,statements,read);
			return e;
		}
		if(auto vec=cast(VectorExp)e){
			foreach(ref c;vec.e) c=evaluatedBefore(c,statements,read);
			return e;
		}
		if(auto tae=cast(TypeAnnotationExp)e){
			tae.e=evaluatedBefore(tae.e,statements,read);
			return e;
		}
		visitAnalyzed(e,(Expression x){ if(auto id=cast(Identifier)x) if(id.loc.rep.ptr&&id.loc.rep.ptr in quantum) read.insert(id.id); });
		return e;
	}
	static CompoundExp source(FunctionDef fd){ // (of the body of the analyzed function `fd` with such calls, or `null` if there are none)
		if(!fd.origBody_||!fd.body_) return null;
		SeparatedParameters r;
		r.fd=fd;
		r.collect();
		if(!r.calls.length) return null;
		visitAnalyzed(fd.body_,(Expression x){ if(auto id=cast(Identifier)x) if(id.loc.rep.ptr&&id.type&&!id.type.isClassical()) r.quantum.insert(id.loc.rep.ptr); });
		Expression.CopyArgs cargs;
		cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
			if(auto le=cast(LambdaExp)x) return mk!LambdaExp(le.loc,cast(FunctionDef)le.fd.copy(args));
			auto ce=cast(CallExp)x;
			if(!ce||ce.isSquare||!ce.loc.rep.ptr) return null;
			auto call=r.calls.get(Key(ce.loc.rep.ptr,ce.loc.rep.length),Call.init);
			return call.function_||call.nargs||call.type?r.changed(ce,call,args):null;
		};
		auto src=flatSource(fd).copy(cargs);
		bool used(Id n){ // (a function, other than by these calls)
			bool r=false;
			visitAnalyzed(src,(Expression x){
				if(auto id=cast(Identifier)x) r|=id.id==n;
				auto nfd=cast(FunctionDef)x;
				if(auto le=cast(LambdaExp)x) nfd=le.fd;
				if(nfd) foreach(type;nfd.params.map!(p=>p.dtype).array~nfd.rret) r|=type&&type.freeIdentifiers.any!(id=>id.id==n);
			});
			return r;
		}
		void define(CompoundExp ce){
			Expression[] s;
			foreach(e;ce.s){
				SetX!Id read;
				if(auto de=cast(DefineExp)e){ // (e.g., `(x,k):=t; p:=g'(x,k);`)
					foreach(x;de.e1.subexpressions){ // (the right-hand side consumes the components that it replaces)
						auto idx=cast(IndexExp)x;
						auto sl=cast(SliceExp)x;
						Expression base=idx?idx.e:sl?sl.e:null;
						while(cast(IndexExp)base) base=(cast(IndexExp)base).e;
						if(auto id=cast(Identifier)base) read.insert(id.id);
					}
					de.e2=r.evaluatedBefore(de.e2,s,read);
				}
				else if(auto ae=cast(AAssignExp)e) ae.e2=r.evaluatedBefore(ae.e2,s,read);
				else if(auto ret=cast(ReturnExp)e) ret.e=r.evaluatedBefore(ret.e,s,read);
				else if(auto ite=cast(IteExp)e) ite.cond=r.evaluatedBefore(ite.cond,s,read);
				else if(auto ce2=cast(CallExp)e) ce2.arg=r.evaluatedBefore(ce2.arg,s,read);
				s~=e;
				auto nfd=cast(FunctionDef)e;
				auto g=nfd&&nfd.loc.rep.ptr?r.local.get(nfd.loc.rep.ptr,null):null;
				if(!g) continue;
				auto version_=nfd.copy();
				version_.name=mk!Identifier(nfd.name.loc,r.names[g]);
				if(!separate(SeparatedResults.evaluated(g),SeparatedResults.evaluated(version_))) continue;
				if(used(nfd.name.id)) s~=version_;
				else s[$-1]=version_; // (other conversions identify the parts of a function by their locations)
			}
			ce.s=s;
		}
		void rec(Expression e){
			if(!e) return;
			if(auto ce=cast(CompoundExp)e){
				foreach(s;ce.s) rec(s);
				return define(ce);
			}
			if(auto nfd=cast(FunctionDef)e) return rec(nfd.body_);
			if(auto le=cast(LambdaExp)e){
				rec(le.fd.body_);
				le.orig=le.fd.copy(); // (for copies)
				return;
			}
			if(auto fe=cast(ForExp)e) return rec(fe.bdy);
			foreach(c;e.components) rec(c);
		}
		rec(src);
		return src;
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
	bool running; // (whether the source runs functions without such slices, see `ran`)
	MapX!(const(char)*,CallExp) ranCalls; // (their analyzed calls, as `calls`)
	Expression[] runFunctions; // (the functions that run them, where the statement of a call does not define one)
	private static SetX!Id received; // (the variables for the results that such calls bind)
	static FunctionDef evaluated(FunctionDef fd){ // (the function that the calls of `fd` evaluate, see `returnedFunction`)
		while(fd&&fd.isSquare) fd=returnedFunction(fd);
		return fd;
	}
	static size_t[][] classicalResults(FunctionDef fd){ // (the classical components of the results of a function that also returns quantum values, see `classicalPaths`)
		if(!fd||!fd.name||!fd.ftype||!fd.body_||fd.isSemError()) return null;
		auto efd=evaluated(fd);
		if(!efd||!efd.ftype||!efd.body_||efd.isSemError()) return null;
		auto cod=efd.ftype.cod;
		return !cod.isClassical()&&efd.ftype.annotation>=Annotation.mfree&&fd.ftype.captureAnnotation<=CaptureAnnotation.const_?classicalPaths(cod):null;
	}
	static bool mixed(FunctionDef fd){ return !!classicalResults(fd).length&&!fd.isToplevelDeclaration(); } // (a local function that returns classical and quantum values)
	static bool nested(FunctionDef fd){ return classicalResults(fd).any!(p=>p.length>1)&&fd.isToplevelDeclaration(); } // (a function outside of all functions that returns classical values within nested tuples, whose patterns become temporaries, e.g., `(t,u):=g(q); (q,k):=t;` for `((q,k),u):=g(q);`, see `callProjection`)
	static Expression[] squareArguments(ref Expression e){ // (of the function `e`, which becomes the one without them, e.g., `g` for `g[2]`; last first)
		Expression[] r;
		for(;;){
			auto ce=cast(CallExp)unwrap(e);
			if(!ce||!ce.isSquare) return r;
			r~=ce.arg;
			e=ce.e;
		}
	}
	static FunctionDef callee(CallExp ce){
		Expression function_=ce&&!ce.isSquare?ce.e:null;
		if(function_) squareArguments(function_);
		auto fd=function_?calledFunction(function_):null; // (also in blocks that have their own versions of a function, e.g., as a branch forgets it)
		return mixed(fd)||nested(fd)?fd:null;
	}
	static CallExp callOf(Expression e){ // (also of a closure that the call consumes, e.g., `let { t:=g(q); forget(g); } in t`)
		e=unwrap(e);
		if(auto le=cast(LetExp)e) if(auto id=cast(Identifier)unwrap(le.e)) foreach(s;le.s.s) if(auto de=cast(DefineExp)s) if(auto did=cast(Identifier)de.e1) if(did.id==id.id) return callOf(de.e2);
		return cast(CallExp)e;
	}
	Id sliceName(FunctionDef g){
		if(g in failed) return Id.init;
		if(g in names) return names[g];
		if(g.isToplevelDeclaration()){
			auto s=classicalSlice(g);
			if(!s){ failed.insert(g); return Id.init; }
			names[g]=s.name.id;
			return names[g];
		}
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
			auto other=!g||!isSelf(g)&&!isLocal(g)&&capturesLocal(g); // (e.g., a function that a variable holds, or a function of an enclosing function that captures variables of that function)
			if(other&&(!running||!runs(ce))) return;
			bool done(Expression e){
				e=unwrap(e);
				if(auto tpl=cast(TupleExp)e) return tpl.e.all!done;
				auto id=cast(Identifier)e;
				return !id||!id.type||id.id in received||!id.type.isClassical()&&!classicalPaths(id.type).length; // (e.g., a temporary for `(q,k)` in `((q,k),u):=g(q);`)
			}
			if(done(de.e1)&&!(cast(Identifier)unwrap(de.e1)&&!de.e1.type.isClassical())) return;
			if(other){ if(de.loc.rep.ptr !in ranCalls) ranCalls[de.loc.rep.ptr]=ce; }
			else if(de.loc.rep.ptr !in calls) calls[de.loc.rep.ptr]=ce;
		});
	}
	bool isLocal(FunctionDef g){ return fd.fscope_&&g.scope_&&g.scope_.isNestedIn(fd.fscope_); }
	bool isSelf(FunctionDef g){ return g is fd||g.loc.rep.ptr&&g.loc.rep is fd.loc.rep&&!g.isSquare&&g.params.length==fd.params.length; } // (the function itself, of which `fd` may be a copy without early returns)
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
			auto efd=evaluated(nfd);
			if(!efd) return;
			if(auto nbody=withoutEarlyReturns(evaluated(g),null,true)){
				efd.body_=nbody;
				found=true;
			}
		},(LambdaExp le){ le.orig=le.fd.copy(); }); // (for copies)
		return found?source:null;
	}
	FunctionDef slice(FunctionDef g){ // (not analyzed)
		auto efd=isSelf(g)?fd:evaluated(g);
		auto ss=mergeCompound(efd.body_.s);
		auto ret=ss.length?cast(ReturnExp)ss[$-1]:null;
		if(!ret||ss[0..$-1].any!(s=>!!mayReturn(s))||hasNestedBlock(efd.body_.s)) return null;
		auto r=sliceDefinition(efd,efd.ftype.cod,ret,names[g]);
		if(!r) return null;
		SetX!Id own; // (the variables of the function, of which the slice can only mention those that it defines, e.g., not `k` where the slice does not compute it, as an unknown function returns it)
		foreach(p;efd.params) if(p.name) own.insert(p.name.id);
		foreach(d;declaredWithin(efd.body_)) if(d.name) own.insert(d.name.id);
		if(r.freeIdentifiers.any!(id=>id.id in own)) return null;
		return withSquareParameters(r,g);
	}
	static Expression zeroValue(Expression type,Location loc){ // (the source of a value of a quantum type, e.g., `vector(n,0:𝔹)` for `𝔹^n`, or `null`)
		if(type==Bool(false)||isFixedIntTy(type)){
			auto stated=LiftedFunctions.parameterType(type);
			auto zero=LiteralExp.makeInteger(0);
			zero.loc=loc;
			zero.sstate=SemState.initial;
			zero.type=null;
			return stated?mk!TypeAnnotationExp(loc,zero,stated,TypeAnnotationType.annotation):null;
		}
		if(auto vt=cast(VectorTy)type){
			auto next=zeroValue(vt.next,loc),stated=cast(VectorTy)LiftedFunctions.parameterType(type);
			if(!next||!stated) return null;
			auto args=mk!TupleExp(loc,[stated.num,next]);
			return mk!CallExp(loc,mk!Identifier(loc,Id.s!"vector"),args,false,false);
		}
		auto tt=cast(TupleTy)type;
		if(!tt) return null;
		Expression[] r;
		foreach(i;0..tt.length){
			auto c=zeroValue(tt[i],loc);
			if(!c) return null;
			r~=c;
		}
		return mk!TupleExp(loc,r);
	}
	static bool runs(CallExp ce){ // (whether `ran` supports a call)
		auto ft=ce&&!ce.isSquare&&ce.e.type&&ce.e.type.isClassical()?cast(FunTy)ce.e.type:null;
		if(!ft||ft.isSquare||ft.annotation<Annotation.mfree||ft.cod.isClassical()||!classicalPaths(ft.cod).length||ft.cod.freeIdentifiers.any!(id=>!id.meaning)) return false;
		Expression function_=ce.e;
		squareArguments(function_);
		if(auto fd=calledFunction(function_)) if(fd.isToplevelDeclaration()&&(!fd.body_||classicalSlice(fd))) return false; // (see `callProjection`)
		return iota(ft.nargs).all!((i){
			auto type=ft.argTy(i);
			return !type.freeIdentifiers.any!(id=>!id.meaning)&&(type.isClassical()?!!LiftedFunctions.parameterType(type):!classicalPaths(type).length&&zeroValue(type,ce.loc));
		});
	}
	Expression[] ran(DefineExp de,CallExp ace){ // (computes the classical results of a call, which do not depend on the quantum arguments, by running the function on other ones and uncomputing the quantum results, e.g., `k':=r(l); (q,k''):=h(q,l); forget(k''=k'); k:=k';` for `(q,k):=h(q,l);` with `def r(l:!ℕ)mfree{ z:=0:𝔹; (d,k):=h(z,l); h(z',l):=(d,k); forget(z'=0:𝔹); return k; }`; `null` if this is not supported)
		auto ce=cast(CallExp)unwrap(de.e2);
		if(!ce) return null;
		auto ft=cast(FunTy)ace.e.type,loc=de.loc;
		auto tpl=ft.isTuple?cast(TupleExp)unwrap(ce.arg):null,atpl=ft.isTuple?cast(TupleExp)unwrap(ace.arg):null;
		if(ft.isTuple&&(!tpl||!atpl||tpl.length!=ft.nargs||atpl.length!=ft.nargs)) return null;
		Expression variable(Id n){ return mk!Identifier(loc,n); }
		Expression define(Expression l,Expression r){ return mk!DefineExp(loc,l,r); }
		Expression copied(Id n){ return mk!CallExp(loc,mk!Identifier(loc,Id.s!"dup"),variable(n),false,false); }
		bool fromOutside(Expression type){ return type.freeIdentifiers.all!(id=>id.meaning&&(id.meaning.isToplevelDeclaration()||id.meaning.scope_&&fd.fscope_&&(!id.meaning.scope_.isNestedIn(fd.fscope_)||fd.params.any!(p=>p is id.meaning)))); }
		static bool calls(Expression e){ return e.subexpressions.any!(x=>cast(CallExp)x&&!(cast(CallExp)x).isSquare); }
		Expression[] r,args,before,after,forward,backward;
		if(calls(ce.e)){ // (evaluated once)
			auto n=freshName();
			r~=define(variable(n),ce.e);
			ce.e=variable(n);
		}
		Parameter[] params;
		auto separate=fromOutside(ft)&&LiftedFunctions.parameterType(ft); // (a function at the start, which the classical part of a loop can call)
		auto f=freshName();
		if(separate){
			params~=mk!Parameter(loc,true,mk!Identifier(loc,f),LiftedFunctions.parameterType(ft));
			args~=ce.e.copy();
		}
		foreach(i;0..ft.nargs){
			auto type=ft.argTy(i);
			if(type.isClassical()){
				auto a=tpl?tpl.e[i]:ce.arg,aa=atpl?atpl.e[i]:ace.arg;
				if(aa.subexpressions.any!(x=>x.type&&!x.type.isClassical())) return null; // (see `callProjection`)
				if(calls(a)){
					auto n=freshName();
					r~=define(variable(n),a);
					a=variable(n);
					if(tpl) tpl.e[i]=a;
					else ce.arg=a;
				}
				args~=readCopy(a);
				auto p=freshName();
				params~=mk!Parameter(loc,true,mk!Identifier(loc,p),LiftedFunctions.parameterType(type));
				forward~=ft.isConst[i]?variable(p):copied(p);
				backward~=ft.isConst[i]?variable(p):copied(p);
				continue;
			}
			auto z=freshName(),received=ft.isConst[i]?z:freshName();
			before~=define(variable(z),zeroValue(type,loc));
			forward~=variable(z);
			backward~=variable(received);
			after~=mk!ForgetExp(loc,variable(received),zeroValue(type,loc));
		}
		Expression[] results;
		Q!(Expression,Expression) result(Expression type){ // (the pattern for the results of the call and the argument of the reversed call)
			auto n=freshName();
			if(type.isClassical()){
				results~=variable(n);
				return q(variable(n),copied(n));
			}
			auto tt=classicalPaths(type).length?openedTuple(type):null;
			if(!tt) return q(variable(n),variable(n));
			auto components=iota(tt.length).map!(i=>result(tt[i])).array;
			return q(cast(Expression)mk!TupleExp(loc,components.map!(c=>c[0]).array),cast(Expression)mk!TupleExp(loc,components.map!(c=>c[1]).array));
		}
		Expression call(Expression[] args){ return mk!CallExp(loc,separate?variable(f):ce.e.copy(),ft.isTuple?mk!TupleExp(loc,args):args[0],false,false); }
		auto res=result(ft.cod);
		auto statements=before~define(res[0],call(forward))~define(call(backward),res[1])~after~mk!ReturnExp(loc,tupleIfMany(results,loc));
		auto name=freshName();
		auto run=new FunctionDef(mk!Identifier(loc,name),params,params.length!=1,null,mk!CompoundExp(loc,statements));
		run.annotation=ft.annotation;
		run.attributes[Id.s!"silq-run"]=LiteralExp.makeString("run"); // (see `isRun`)
		run.loc=loc;
		Expression value;
		Expression[] computed;
		auto bound=bind(ft.cod,de.e1,value,de.e2,computed,loc);
		if(!bound) return null;
		if(separate) runFunctions~=run;
		else r~=run;
		return r~define(tupleIfMany(computed,loc),mk!CallExp(loc,variable(name),tupleIfMany(args,loc),false,false))~bound;
	}
	static Expression[] bind(Expression type,Expression p,ref Expression value,Expression result,ref Expression[] computed,Location loc){ // (the statements for `p:=result`; `p`: the pattern of the definition or a part of it, or `null` for one whose value `value` becomes; `computed`: the variables for the classical components; `null` if this is not supported)
		Expression variable(Id n){ return mk!Identifier(loc,n); }
		Expression define(Expression l,Expression r){ return mk!DefineExp(loc,l,r); }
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
				received.insert(n);
				auto r=bind(tt[i],c,v,variable(n),computed,loc);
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
	private static Expression readCopy(Expression e){ // (of a classical argument of a call: the call consumes it, e.g., `l` for `(l,x):=g(move(l),move(x));` in a lowered loop)
		auto r=e.copy();
		walkIdentifiers(r,(Identifier id){ id.moved=false; },true);
		return r;
	}
	Expression[] separated(DefineExp de,CallExp ace,FunctionDef called){ // (`ace`: the analyzed call, or `null` if this is not supported)
		auto g=evaluated(called);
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
			args~=readCopy(a);
		}
		Expression[] computed;
		Expression value;
		auto bound=bind(g.ftype.cod,de.e1,value,de.e2,computed,loc);
		if(!bound) return null;
		Expression function_=ce.e,analyzed=ace.e;
		auto squares=squareArguments(function_),inferred=squareArguments(analyzed);
		if(squares.length!=inferred.length) squares=inferred.map!(a=>reevaluationCopy(a)).array; // (e.g., `2` for `g(q,k)` with `q:𝔹^2` and `def g[n:!ℕ](x:𝔹^n,k:!ℕ)mfree{ … }`)
		auto computing=variable(names[called]);
		foreach_reverse(a;squares) computing=mk!CallExp(loc,computing,a.copy(),true,false);
		return r~define(tupleIfMany(computed,loc),mk!CallExp(loc,computing,tupleIfMany(args,loc),false,false))~bound;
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
				if(g&&(g in slices||g.isToplevelDeclaration()&&g in names)) if(auto n=separated(de,ace,g)){ r~=n; continue; }
				if(auto rce=de&&de.loc.rep.ptr?ranCalls.get(de.loc.rep.ptr,null):null) if(auto n=ran(de,rce)){ r~=n; continue; }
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
	static CompoundExp source(FunctionDef fd){ return sourceOf(fd,false); }
	static CompoundExp runningSource(FunctionDef fd){ return sourceOf(fd,true); }
	private static CompoundExp sourceOf(FunctionDef fd,bool running){ // (of the body of the analyzed function `fd` with these functions, or `null` if there are no such calls or this is not supported)
		if(!fd.origBody_||!fd.body_) return null;
		SeparatedResults r;
		r.fd=fd;
		r.running=running;
		r.collect();
		if(!r.calls.length&&!r.ranCalls.length) return null;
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
		if(running) foreach(l,ce;r.calls) if(callee(ce) in r.failed&&runs(ce)) r.ranCalls[l]=ce;
		if(!r.slices.length&&!r.names.byKey.any!(g=>g.isToplevelDeclaration())&&!r.ranCalls.length) return null;
		foreach(p;r.places) if(auto l=r.slices.get(p[0],null)) p[1].s~=l.copy();
		auto src=flatSource(fd);
		r.rewrite(src);
		Expression[] first; // (of the function itself or of functions outside of it)
		foreach(g,l;r.slices) if(!r.isLocal(g)) first~=l;
		src.s=r.runFunctions~first~src.s;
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
	Expression[] droppedOnEntry(IteExp ite,bool then){ // (forgets of the variables that a branch drops at its start and defines again after a conditional return, e.g., of `b` for `if c { x:=X(x); if d { return x; } b:=Z(y); … }` after `b:=dup(x);`)
		auto source=analyzed.get(ite.loc.rep.ptr,null);
		auto branch=source?then?source.then:source.othw:null,block=then?ite.then:ite.othw;
		if(!branch||!branch.blscope_||!block||!containsReturn(block)) return null;
		auto names=branch.blscope_.forgottenVarsOnEntry.filter!(d=>!!d.name).map!(d=>d.name.id).filter!(n=>block.s.any!(s=>definedNames(s).canFind(n))).array;
		return names.map!(delegate Expression(n)=>mk!ForgetExp(ite.loc,mk!Identifier(ite.loc,n),null)).array;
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
			auto then=droppedOnEntry(ite,true)~ite.then.s,othw=ite.othw?droppedOnEntry(ite,false)~ite.othw.s:[];
			static bool complete(Expression[] stms){ return returns(stms)||stms.any!(s=>divergesWithoutReturn(s)); } // (the code after the conditional does not follow it)
			bool ends=complete(othw);
			if(!complete(then)){
				if(!ends&&++copies>16) return false;
				then=then~dropped(ite,true,rest)~(ends?rest:rest.map!(x=>x.copy()).array);
			}
			if(!ends) othw=othw~dropped(ite,false,rest)~rest;
			if(!rec(then)||!rec(othw)) return false;
			auto block(Expression[] s,Location loc){ return mk!CompoundExp(loc,s); }
			stms=stms[0..i]~mk!IteExp(ite.loc,ite.cond,block(then,ite.then.loc),block(othw,ite.othw?ite.othw.loc:ite.loc));
			return true;
		}
		if(stms.any!(s=>divergesWithoutReturn(s))) return true; // (e.g., by `assert(false);` at the end of the function after conditional returns)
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
	if(type.nargs==1&&callType.isTuple&&callType.nargs>1&&!type.isConst[0]&&SeparatedParameters.separable(type.argTy(0))) // (e.g., for `h(x,2):=y;` where the value of `h` is `λ(t:𝔹×!ℕ)mfree{ … }`, whose reversal cannot compute the classical component, see `FunctionDef.componentParameters`)
		if(type.argTy(0).isTupleTy().length==callType.nargs) return callType.isConstForReverse.array;
	auto r=type.isConstForReverse.array;
	if(type.nargs==callType.nargs) foreach(i,ref c;r) if(!c) c=(type.argTy(i).isClassical()||SeparatedParameters.separable(type.argTy(i)))&&callType.isConstForReverse[i]; // (also one with classical and quantum components, which the reversal could not compute, e.g., `x:𝔹×!ℕ` for `f:!𝔹×!ℕ !→mfree 𝔹×!ℕ`)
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
	static if(language==silq) if(constForReverse&&constForReverse.length!=fd.params.length){
		if(auto version_=SeparatedParameters.componentVersion(fd,sc)) return reverseFunction(version_,constForReverse);
		constForReverse=null;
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
	static if(language==silq) if(auto source=withoutUnreachable(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withFunctionVariables(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withClassicalCalls(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withSeparateAssignments(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withoutDoWhile(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withClosureLengths(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) bool inlineFunctions(){ // (also calls in the code of these functions; whether there are any)
		bool r=false;
		scope(success) if(auto source=withoutFunctionAliases(bfd)){
			sc.handler.attempt();
			scope(exit) sc.handler.suppress--;
			analyzeAgain(source);
		}
		for(int i=0;i<8;i++) if(auto source=InlinedFunctions.source(bfd)){
			auto before=bfd;
			{
				sc.handler.attempt();
				scope(exit) sc.handler.suppress--;
				analyzeAgain(source);
			}
			if(bfd is before) break;
			r=true;
		}else break;
		return r;
	}
	static if(language==silq) inlineFunctions();
	static if(language==silq) for(int k=0;k<8&&(!k||inlineFunctions());k++){ // (a lifted function can also return such a closure)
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
	static if(language==silq) if(auto source=SeparatedParameters.source(bfd)){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) foreach(prepare;classicalResultPreparations) if(auto source=prepare(bfd)){
		sc.handler.suppress++;
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withSeparateAssignments(bfd)){ // (again, for the variables that `ComponentVariables` introduces)
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=withIterationCounts(bfd)){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		analyzeAgain(source);
	}
	static if(language==silq) if(auto source=copiedVariables(bfd,false)){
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
	string dump; // (for `--dump-reverse`)
	FunctionDef result=null;
	static if(language==silq){
		import ast.semantic_:AnnotationRestart;
		import ast.looplowering:ContinuationRestart;
		auto code=reversedCode;
		reversedCode=fd.name&&!fd.name.name.startsWith("__")?format("reversal of function `%s`",fd.name.name):"reversal of function";
		scope(exit) reversedCode=code;
		FunctionDef attemptWith(bool witnesses,bool sizes=false){
			auto infersBefore=infersWitnesses,sizesBefore=infersSizes;
			infersWitnesses=witnesses;
			infersSizes=sizes;
			scope(exit){
				infersWitnesses=infersBefore;
				infersSizes=sizesBefore;
			}
			sc.handler.attempt();
			scope(exit) sc.handler.suppress--;
			FunctionDef res=null;
			try res=generateReversal(fd,bfd,r,sc,dump);
			catch(Exception e){ if(cast(AnnotationRestart)e||cast(ContinuationRestart)e) throw e; }
			if(res&&(res.isSemCompleted()||res.sstate==SemState.passive)&&!sc.handler.failed) return res;
			foreach(meaning;fd.capturedDecls) resurrect(meaning); // (see `analyzeAgain`)
			return null;
		}
		FunctionDef attempt(){ // (without reporting errors, or `null`)
			if(auto r=attemptWith(false)) return r;
			if(bfd.body_) foreach(x;bfd.body_.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&localWitness(id.meaning)){
				if(auto r=attemptWith(true)) return r;
				return attemptWith(true,true); // (e.g., for `x:=g(x);` with a vector `x` of a known length, whose reversal gets an array, as the code after it hides the length)
			}
			return null;
		}
		result=attempt();
		if(!result) if(auto source=withIterationCounts(bfd,true)){
			auto before=bfd;
			{
				sc.handler.attempt();
				scope(exit) sc.handler.suppress--;
				analyzeAgain(source);
			}
			if(bfd !is before) result=attempt();
		}
		if(!result){ // (other sources of the body, for which the reversal may be supported)
			auto first=bfd;
			FunctionDef alternative(size_t i,FunctionDef from){ // (`from` with another source, or `null` if there is none or the reversal of the function is now known)
				bfd=from;
				auto source=alternativeSources[i](from);
				if(!source) return null;
				{
					sc.handler.attempt();
					scope(exit) sc.handler.suppress--;
					analyzeAgain(source);
				}
				if(bfd is from) return null;
				result=attempt();
				return bfd;
			}
			FunctionDef[alternativeSources.length] versions;
			foreach(i;0..alternativeSources.length) if(!result) versions[i]=alternative(i,first);
			foreach(i,version_;versions) if(version_) foreach(j;0..alternativeSources.length) if(!result&&j!=i) alternative(j,version_); // (e.g., for functions that both call function values and define a parameter again)
			bfd=first;
		}
	}
	if(!result) result=generateReversal(fd,bfd,r,sc,dump); // (it reports the errors)
	static if(__traits(hasMember,astopt,"dumpReverse")) if(astopt.dumpReverse){
		import util.io:stderr;
		stderr.writeln(dump);
	}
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
private FunctionDef generateReversal(FunctionDef fd,FunctionDef bfd,ReverseCallRewriter r,Scope sc,ref string dump){ // (the reversal of the function `fd`, from the analyzed source `bfd`, see `reverseFunction`; `dump`: both, for `--dump-reverse`)
	static if(language==silq) import ast.looplowering:containsReturn;
	enum flags=LowerDefineFlags.createFresh|LowerDefineFlags.reverseMode;
	enum unchecked=true; // TODO: ok?
	enum noImplicitDup=false;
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
		PreparedStatements prepared={lengths: true};
		auto outerLengths=PreparedStatements.knownLengths;
		PreparedStatements.knownLengths=SetX!Declaration.init;
		scope(exit){
			prepared.restore();
			PreparedStatements.knownLengths=outerLengths;
		}
		prepared.process(fbody_);
		ret=getRet(fbody_);
		VersionNames versionNames;
		scope(exit) versionNames.restore();
		versionNames.process(fbody_,bfd.fscope_);
		resolveForgets(fbody_);
	}
	static if(language==silq){
		auto consuming=ConsumingReads(fbody_.s,true);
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
	static if(language==silq){
		Id[] witnessNames(size_t i){ // (of a `const` parameter that the function opens, e.g., `n₍₀₎` in `g[n₍₀₎](z,y)` for `z:𝔹[]`: the same parameter of the reversed function has them as well, see `ast.semantic_.openParameters`)
			return bfd.params.length==fd.params.length&&bfd.params[i].isConst?bfd.params[i].witnessNames:[];
		}
		if(!separate){
			SetX!Id witnesses;
			foreach(i;r.constIndices) foreach(n;witnessNames(i)) witnesses.insert(n);
			if(witnesses.length) walkIdentifiers(fbody_,(Identifier id){ if(nameOf(id) in witnesses) separate=true; },true);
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
		static if(language==silq) if(separate&&i+1<pnames.length) param.witnessNames=witnessNames(r.constIndices.array[i]);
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
			if(fd.isTuple&&!fd.ftype.isConst.all!(c=>c==fd.ftype.isConst[0])){ // (one by one: a tuple cannot be both `const` and consumed)
				argExp=new TupleExp(iota(fd.params.length).map!((i){
					Expression component=mk!IndexExp(fd.loc,mk!Identifier(fd.loc,cpname),LiteralExp.makeInteger(i));
					return fd.params[i].isConst?component:mk!CallExp(fd.loc,getDup(fd.loc,sc),component,false,false);
				}).array);
			}else argExp=new Identifier(cpname);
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
		auto nerrors=sc.handler.errorsHere;
		Id[] dropped; // (the classical variables of the function that it does not return: the reversal does not receive their values, see `unused`)
		static if(language==silq) foreach(n;stmts.map!classicalEscapingNames.joiner){
			if(given.canFind(n)||dropped.canFind(n)||fd.params.any!(p=>p.name&&p.name.id==n)) continue;
			auto available=true;
			foreach(s;stmts) available=availableAfter(s,n,available);
			if(available) dropped~=n;
		}
		static if(language==silq){
			auto keepsBefore=keepsValue;
			keepsValue=keptBy(stmts,received,bfd.fscope_,null);
			scope(exit) keepsValue=keepsBefore;
		}
		auto rev=mk!CompoundExp(fbody_.loc,reverseStatements(stmts~retForgets,retDef?[retDef]:[],bfd.fscope_,unchecked,noImplicitDup,true,false,given,received.filter!(n=>!copied.canFind(n)).array,copied,&excludedCopied,null,null,false,dropped));
		if(sc.handler.errorsHere==nerrors) foreach(n;excludedCopied) if(!given.canFind(n)){ // (its changes are reversed in place, but the reversal does not receive the version at the end, e.g., if the classical part of a `with` statement reads a variable that the reversal changes in place, see `projection`)
			auto changing=mergeCompound(stmts).map!uncomputed.joiner.filter!(s=>changedNames(s).canFind(n)&&classifyStatement(s)!=ComputationClass.classical).array; // (as in `reverseStatements`)
			auto s=changing.find!(s=>!projection(s,bfd.fscope_));
			if(s.empty) s=changing;
			sc.error(format("reversal of change of classical parameter `%s` that is not returned not supported yet",n),s.empty?fd.loc:s.front.loc);
			return null;
		}
		return sc.handler.errorsHere!=nerrors?null:rev;
		}
		CompoundExp rev;
		static if(language==silq){
			ExpandedWiths withs;
			withs.statements(fbody_.s[0..$-1]);
			withs.restore();
			if(withs.found){
				auto flags_=retDef?definedIdentifiers(retDef,true).map!(id=>q(id,id.implicitDup,id.byRef,id.moved)).array:null; // (`reverseStatements` changes them)
				CompoundExp attempt(Expression[] stmts){
					foreach(f;flags_) f[0].implicitDup=f[1],f[0].byRef=f[2],f[0].moved=f[3];
					sc.handler.attempt();
					scope(exit) sc.handler.suppress--;
					auto r=reversal(stmts);
					return sc.handler.failed?null:r;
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
		foreach_reverse(i,type;movedTypes) if(isEmptyTupleTy(type)){ // (a parameter without a value, which the reversal of a statement can read, e.g., `u` in `return (u,c);`)
			auto name=Id.intern(movedNames[i]);
			bool read=false,defined=false;
			foreach(t;rev.s){
				walkIdentifiers(t,(Identifier id){ if(id.id==name) read=true; });
				foreach(x;t.subexpressions) if(auto de=cast(DefineExp)x) walkIdentifiers(de.e1,(Identifier id){ if(id.id==name&&!id.implicitDup) defined=true; }); // (also by the call of a reversed function)
			}
			if(!read||defined) continue;
			body_.s=mk!DefineExp(fd.loc,mk!Identifier(fd.loc,name),mk!TupleExp(fd.loc,(Expression[]).init))~body_.s;
		}
		static if(language==silq) sinkClosureForgets(body_.s);
	}
	static if(__traits(hasMember,astopt,"dumpReverse")) if(astopt.dumpReverse) dump=text(fd,"\n-reverse→\n",result);
	static if(language==silq) result.reverses=fd;
	result=functionDefSemantic(result,sc);
	static if(language==silq) result.reverses=null;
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

static if(language==silq)
bool reportMissingInInverse(Identifier id,Scope sc){ // (as above, for the inverse of the transformation of a `with` statement)
	if(!sc.getWithTransInverse()) return false;
	import std.algorithm:canFind;
	auto what=id.name.canFind("₍")?"needs a length or a width that it cannot recompute":id.isTemporary||id.name.startsWith("__")?"needs a value that it cannot recompute":format("cannot recompute variable `%s`",id.name); // (the witnesses of unions have names like `n₍₀₎`)
	sc.error(format("inverse of `with` transformation %s",what),id.loc);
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
private bool withoutQuantum(Expression e){ // (no quantum values, closures with quantum captures or `return` statements)
	return e.subexpressions.all!(x=>(!x.type||x.type.isClassical())&&!cast(FunctionDef)x&&!cast(ReturnExp)x);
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
private Expression[] conditionPart(Expression[] statements,Expression cond){ // (the statements of the classical part of the body of a loop on which its condition depends, e.g., only `w+=1;` for `while w<2 { w+=1; for i in k { … } k~=[w]; }`, whose other statements can read variables that the reversal does not have before the loop)
	static void bases(Expression e,scope void delegate(Id) dg){ // (the variables that a left-hand side defines or changes, or that `move` consumes)
		e=unwrap(e);
		if(auto id=cast(Identifier)e) dg(id.id);
		else if(auto idx=cast(IndexExp)e) bases(idx.e,dg);
		else if(auto sl=cast(SliceExp)e) bases(sl.e,dg);
		else if(auto tpl=cast(TupleExp)e) foreach(x;tpl.e) bases(x,dg);
		else if(auto vec=cast(VectorExp)e) foreach(x;vec.e) bases(x,dg);
		else if(auto ce=cast(CatExp)e){ bases(ce.e1,dg); bases(ce.e2,dg); }
		else if(auto ce=cast(CallExp)e) walkIdentifiers(ce.arg,(Identifier id){ dg(id.id); });
	}
	static void changes(Expression e,scope void delegate(Id) dg){ // (the variables that a statement defines, changes or consumes, also those of nested blocks)
		if(!e||cast(LambdaExp)e) return;
		if(auto fd=cast(FunctionDef)e){ if(fd.name) dg(fd.name.id); return; }
		if(auto le=cast(LetExp)e){ changes(le.s,dg); changes(le.e,dg); return; }
		if(auto de=cast(DefineExp)e) bases(de.e1,dg);
		else if(auto ae=cast(AAssignExp)e) bases(ae.e1,dg);
		else if(auto fe=cast(ForgetExp)e) bases(fe.var,dg);
		else if(auto ce=cast(CallExp)e){ if(auto id=cast(Identifier)ce.e) if(id.id==Id.s!"move") bases(ce.arg,dg); }
		foreach(c;e.components) changes(c,dg);
	}
	SetX!Id needed;
	walkIdentifiers(cond,(Identifier id){ needed.insert(id.id); });
	auto kept=new bool[](statements.length);
	for(bool more=true;more;){
		more=false;
		foreach(i,s;statements) if(!kept[i]){
			changes(s,(Id n){ if(n in needed) kept[i]=true; });
			if(!kept[i]) continue;
			walkIdentifiers(s,(Identifier id){ needed.insert(id.id); });
			more=true;
		}
	}
	return iota(statements.length).filter!(i=>kept[i]).map!(i=>statements[i]).array;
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
	if(auto pwe=cast(WhileExp)part) pwe.bdy.s=conditionPart(pwe.bdy.s,pwe.cond);
	else if(auto pdw=cast(DoWhileExp)part) pdw.bdy.s=conditionPart(pdw.bdy.s,pdw.cond);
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
static if(language==silq)
private bool makesQuantum(Expression e){ // (an append to a classical vector that makes it quantum, e.g., `r~=[H(0:𝔹)];` after `r:=[];`)
	auto ae=cast(CatAssignExp)e;
	return ae&&ae.e1.type&&ae.e1.type.isClassical()&&ae.e2.type&&!ae.e2.type.isClassical();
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
			static if(language==silq) if(be.e1.type&&be.e1.type.isClassical()&&!makesQuantum(be)) return classical; // (recomputed, see `changedNames`)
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
			static if(language==silq) if(ce.blscope_){ // (the code after a conditional that returns in a quantum branch, which the analysis continues in a block)
				ce.s=mergeCompound(ce.s);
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

Identifier[] definedIdentifiers(Expression e,bool branches=false){ // (the variables that a definition introduces; `branches`: also those in the branches of conditionals)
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
	else if(auto ce=cast(CompoundExp)e) foreach(s;ce.s) r~=definedIdentifiers(s,branches);
	else if(auto ite=branches?cast(IteExp)e:null) foreach(b;only(ite.then,ite.othw)) if(b) r~=definedIdentifiers(b,true);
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
static if(language==silq)
private bool valuesMention(Expression s,Id name){ // (whether the values that the reversal of a statement computes for the quantum variables that nested statements forget mention a variable, see `ForgetExp.uncomputation`, e.g., the number of the iteration for `d` in `while i<2 { i+=1; if c { d=0; } }`, whose version before the iteration depends on the earlier ones)
	bool r=false;
	void values(Expression[] us){
		foreach(u;us) if(auto fe=cast(ForgetExp)u) if(fe.val) walkIdentifiers(fe.val,(Identifier id){ if(nameOf(id)==name) r=true; });
	}
	foreach(x;s.subexpressions){
		if(auto fe=cast(ForgetExp)x){ values(fe.uncomputation); values(fe.outerUncomputation); }
		else if(auto ce=cast(CompoundExp)x){ values(ce.entryUncomputation); values(ce.exitUncomputation); }
		else if(auto ite=cast(IteExp)x) values(ite.uncomputation);
		else if(auto we=cast(WithExp)x) values(we.uncomputation);
		if(r) break;
	}
	return r;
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
	static if(language==silq) if(auto dw=cast(DoWhileExp)e) return definedFunctions(dw.bdy);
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
private bool computesAgain(Expression s,Id n){ // (whether a definition computes a new version of a classical variable from the one before it, e.g., `n:=move(n)+1;`, not one that only moves values, e.g., a swap)
	return s.subexpressions.any!((x){
		auto de=cast(DefineExp)x;
		if(!de||de.isSwap) return false;
		bool rec(Expression l,Expression r){
			l=unwrap(l); r=unwrap(r);
			if(auto lt=cast(TupleExp)l) if(auto rt=cast(TupleExp)r) if(lt.length==rt.length) return iota(lt.length).any!(i=>rec(lt.e[i],rt.e[i]));
			return !cast(Identifier)r&&definedNames(mk!DefineExp(de.loc,l,r)).canFind(n);
		}
		return rec(de.e1,de.e2);
	});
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
		if(auto le=cast(LetExp)e){ // (it consumes the variables that it changes, and its reversal recomputes them from copies, see `lowerLetDefine`)
			static if(language==silq) if(le.isSemCompleted()){ // (not the value of a forget that the reversal adds)
				Id[] consumedInside;
				changes(le.s,&consumedInside,consumed);
				foreach(n;consumedInside) if(!local.canFind(n)&&!consumed.canFind(n)) consumed~=n; // (e.g., `n` for `n:=move(n)+1;`, which is `n:=let{ m:=move(n); } in m+1;`)
			}
			return;
		}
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
				static if(language==silq) auto assigned=!des.empty&&(assigns(we.bdy,n)||computesAgain(we.bdy,n));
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
			static if(language==silq) if(auto we=cast(WithExp)x) if(we.itrans){
				rec(we.itrans);
				if(we.isIndices) foreach(y;we.itrans.subexpressions) if(auto de=cast(DefineExp)y) if(auto id=getIdFromComponent(de.e1)) if(id.meaning) // (a new version of a variable that it declares, e.g., of `c` in `let { c:=v; c[0]+=1; } in c`)
					if(we.trans.subexpressions.any!((z){ auto zid=cast(Identifier)z; return zid&&zid.meaning&&nameOf(zid)==nameOf(id)&&isVersionOf(zid.meaning,r); })) r.insert(id.meaning);
			}
			static if(language==silq) if(auto ae=cast(AAssignExp)x) foreach(repl;ae.replacements) if(repl.new_) r.insert(repl.new_); // (not splits of the versions before them)
		}
	}
	rec(s);
	return r;
}
private bool isVersionOf(Declaration d,SetX!Declaration decls){ return d.derivedSequence.any!(o=>o in decls); } // (also in a nested block, e.g., of `s` in the branches of `let{ s:=1:𝔹; } in (if q then dup(s) else x)`)
static if(language==silq)
private bool consumesLet(Expression e){ // (whether an analyzed call or a tuple has an argument or an entry that its reversal defines with an analyzed `let` or conditional expression, e.g., `X(let{ a:=dup(v[0]); forget(v); } in a)` for `X(v[0])`)
	e=unwrap(e);
	bool defines(Expression a){
		a=unwrap(a);
		return cast(LetExp)a||cast(IteExp)a||consumesLet(a);
	}
	if(auto tpl=cast(TupleExp)e) return tpl.e.any!defines;
	if(auto vec=cast(VectorExp)e) return vec.e.any!defines;
	auto ce=cast(CallExp)e;
	auto ft=ce&&!ce.isSquare?cast(FunTy)ce.e.type:null;
	if(!ft||ft.isSquare) return false;
	auto tpl=ft.isTuple?cast(TupleExp)unwrap(ce.arg):null;
	if(tpl&&tpl.length==ft.nargs) return iota(tpl.length).any!(i=>!ft.isConstForReverse[i]&&defines(tpl.e[i]));
	return !ft.isConstForReverse.any&&defines(ce.arg);
}
bool recomputable(LetExp le){ // (whether the reversal can uncompute a value that an analyzed `let` expression defines by evaluating it again: it only calls `qfree` functions and only reads the variables of enclosing blocks)
	if(!le.isSemCompleted()||!hasOnlyQfreeCalls(le)) return false;
	auto local=declaredWithin(le);
	bool isLocal(Declaration d){ return isVersionOf(d,local); }
	foreach(x;le.subexpressions){
		static if(language==silq) if(auto fd=cast(FunctionDef)x) if(fd.lowersLoop&&fd.annotation>=Annotation.qfree&&fd.ftype&&fd.ftype.captureAnnotation<=CaptureAnnotation.const_) continue; // (as the loop in normal mode)
		if(cast(FunctionDef)x||cast(LambdaExp)x||cast(ReturnExp)x) return false;
		if(auto id=cast(Identifier)x){
			static if(language==silq) if(auto fd=cast(FunctionDef)id.meaning) if(fd.lowersLoop) continue;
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
Id[] definedInSource(Expression e){ // (as `definedWithin`, by the loops instead of the code that they are lowered to, which also defines the variables that `with` statements in the loops consume and define again, e.g., `xs` for `for i in 0..3 { with { ys:=xs; } do { … } }`)
	Id[] r;
	void rec(Expression x){
		if(!x) return;
		if(auto ce=cast(CompoundExp)x) if(ce.loweredFrom) return rec(ce.loweredFrom);
		if(auto de=cast(DefineExp)x) r~=definedNames(de);
		else if(auto fe=cast(ForExp)x){
			if(fe.var) r~=nameOf(fe.var);
			if(fe.pattern) foreach(y;fe.pattern.subexpressions) if(auto id=cast(Identifier)y) r~=nameOf(id);
		}
		foreach(c;x.components) rec(c);
	}
	rec(e);
	return r;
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
		Id[2][] renamedCaptures(FunctionDef fd){ // (variables of the statement that a closure of it captures, whose names are different in the copy)
			Id[2][] r;
			if(fd&&fd.fscope_&&fd.isSemCompleted()) foreach(d;fd.capturedDecls) if(d.name&&isVersionOf(d,own)) if(auto p=renames.getPtr(d.name.id)) r~=[d.name.id,*p];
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
	static if(language==silq) cargs.reinferArguments=(Expression arguments)=>infersAgain(arguments);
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
			foreach(c;renamedCaptures(fd)) renameFree(r,c[0],c[1]);
			return cast(Expression)r;
		}
		if(auto le=cast(LambdaExp)x){
			auto names=keptCaptures(le.fd);
			auto renamed=renamedCaptures(le.fd);
			if(names.length||renamed.length){
				auto source=cast(FunctionDef)le.fd.copy(); // (from the analyzed definition, whose code moves the captures as identifiers, see `moveSemantic`, as for the copies that are analyzed again elsewhere, see `LambdaExp.copyImpl`)
				readCaptures(source,names);
				foreach(c;renamed) renameFree(source,c[0],c[1]);
				auto r=new LambdaExp(source);
				r.loc=le.loc;
				return cast(Expression)r;
			}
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
		bool noop(Expression e){ auto fe=cast(ForgetExp)e; return fe&&!fe.val; }
		return !chain(parts[j+1..$].filter!(t=>t&&!noop(t)),only(result).filter!(e=>!!e)).any!(t=>names.any!(n=>mentionsVariable(t,n))); // (not the parameters and variables of local functions, e.g., `q` for `(q,c):=f(q); def g(q:𝔹){ … } q:=g(q);`)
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
private CompoundExp withNamedCalls(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where classical results of calls that consume quantum values have names, e.g., `m:=g(q); return m+k;` for `return g(q)+k;`, or `null` if there are no such calls: the reversal recomputes them, see `callProjection`)
	import ast.semantic_:consumes;
	if(!fd.origBody_||!fd.body_) return null;
	alias Key=Q!(const(char)*,size_t); // (by location)
	static Key key(Expression e){ return Key(e.loc.rep.ptr,e.loc.rep.length); }
	SetX!Key calls;
	visitAnalyzed(fd.body_,(Expression x){
		auto ce=cast(CallExp)x;
		auto ft=ce&&!ce.isSquare&&ce.loc.rep.ptr?cast(FunTy)ce.e.type:null;
		if(!ft||ft.annotation<Annotation.mfree||!ce.type||!isOnlyClassical(ce.type)||isUnit(ce.type)||isEmpty(ce.type)||isTypeTy(ce.type)) return;
		if(!ce.arg.type||ce.arg.type.isClassical()||!ce.arg.consumes()) return;
		calls.insert(key(ce));
	});
	if(!calls.length) return null;
	bool found=false;
	Expression[] statement(Expression s){
		Expression root=null;
		if(auto de=cast(DefineExp)s) root=de.e2;
		else if(auto ae=cast(AAssignExp)s) root=ae.e2;
		else if(auto ret=cast(ReturnExp)s) root=ret.e;
		else if(auto ite=cast(IteExp)s) root=ite.cond;
		void block(CompoundExp b){ if(b) b.s=b.s.map!statement.array.joiner.array; }
		if(auto ce=cast(CompoundExp)s) block(ce);
		else if(auto ite=cast(IteExp)s) foreach(b;only(ite.then,ite.othw)) block(b);
		else if(auto le=cast(ForExp)s) block(le.bdy);
		else if(auto we=cast(WhileExp)s) block(we.bdy);
		else if(auto re=cast(RepeatExp)s) block(re.bdy);
		else if(auto dw=cast(DoWhileExp)s) block(dw.bdy);
		else if(auto we=cast(WithExp)s) block(we.bdy);
		auto fe=cast(ForExp)s;
		auto ranged=fe&&fe.aggr.isRange;
		if(!root&&!ranged) return [s];
		CallExp[] parts; // (inner ones first)
		void find(Expression e){ // (those that the statement always evaluates)
			if(!e||cast(LambdaExp)e||cast(FunctionDef)e||cast(LetExp)e||cast(VectorForExp)e) return;
			if(auto le=cast(ALogicExp)e) return find(le.e1);
			if(auto ite=cast(IteExp)e) return find(ite.cond);
			foreach(c;e.components) find(c);
			auto ce=cast(CallExp)e;
			if(ce&&!ce.isSquare&&ce.loc.rep.ptr&&key(ce) in calls&&!(cast(DefineExp)s&&e is unwrap(root))) parts~=ce;
		}
		find(root);
		if(ranged) foreach(e;only(fe.aggr.range.left,fe.aggr.range.step,fe.aggr.range.right)) find(e);
		if(!parts.length) return [s];
		found=true;
		auto names=parts.map!(p=>freshName()).array;
		Expression replaced(Expression e,CallExp part){ // (`part`: the one that it defines)
			Expression.CopyArgs cargs;
			cargs.mapExp=(Expression x,ref Expression.CopyArgs _){
				if(x !is part) foreach(i,p;parts) if(x is p) return cast(Expression)mk!Identifier(p.loc,names[i]);
				return null;
			};
			return e.copy(cargs);
		}
		auto r=iota(parts.length).map!(i=>cast(Expression)mk!DefineExp(parts[i].loc,mk!Identifier(parts[i].loc,names[i]),replaced(parts[i],parts[i]))).array;
		if(auto ite=cast(IteExp)s) ite.cond=replaced(ite.cond,null); // (its branches were processed)
		else if(ranged) foreach(e;only(&fe.aggr.range.left,&fe.aggr.range.step,&fe.aggr.range.right)){ if(*e) *e=replaced(*e,null); }
		else s=replaced(s,null);
		return r~s;
	}
	auto r=flatSource(fd);
	r.s=r.s.map!statement.array.joiner.array;
	return found?r:null;
}
private CompoundExp withShapeVersions(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where the versions of a variable with different numbers of components have different names, and values that append classical components to quantum ones list the components, e.g., `(t₀,t₁):=x; y:=[t₀,t₁,0]; y[2]:=X(y[2]);` for `x~=[0]; x[2]:=X(x[2]);` with `x:𝔹^2`, or `null` if there are none, see `ComponentVariables`)
	import ast.looplowering:flattenStatementBlocks;
	import ast.semantic_:typeForDecl;
	if(!fd.origBody_||!fd.body_) return null;
	enum maxLength=64; // (of the listed components)
	static size_t lengthOf(Expression type){ auto tt=type?openedTuple(type):null; return tt?tt.length:size_t.max; }
	alias At=Q!(const(char)*,Id);
	alias Version=Q!(Id,size_t);
	MapSX!(Id,size_t[]) lengths; // (of the versions, that of the first one first)
	SetX!Id mixed,excluded;
	MapX!(At,size_t) at; // (the lengths by the locations of the identifiers)
	MapX!(const(char)*,Q!(size_t,size_t)) assigned; // (the lengths before and after an assignment, by location)
	MapX!(const(char)*,Expression[]) operands; // (the types of the operands of such values, by location)
	void versionOf(Id n,Expression type){
		if(!type) return;
		auto ls=&lengths.require(n,(size_t[]).init),l=lengthOf(type);
		if(!(*ls).canFind(l)) *ls~=l;
		if(ComponentVariables.mixed(type)) mixed.insert(n);
	}
	foreach(p;fd.params) if(p.name) versionOf(p.name.id,p.vtype);
	visitAnalyzed(fd.body_,(Expression x){
		auto loc=x.loc.rep.ptr;
		if(auto id=cast(Identifier)x) if(cast(VarDecl)id.meaning&&id.type){
			auto n=nameOf(id),l=lengthOf(id.type);
			versionOf(n,id.type);
			auto k=At(loc,n);
			if(at.get(k,l)!=l) excluded.insert(n);
			at[k]=l;
		}
		if(auto ae=cast(AAssignExp)x) if(auto id=cast(Identifier)unwrap(ae.e1)) foreach(r;ae.replacements) if(r.previous&&r.new_&&r.new_.name&&r.new_.name.id==nameOf(id)){
			auto before=typeForDecl(r.previous),after=typeForDecl(r.new_);
			versionOf(nameOf(id),before);
			versionOf(nameOf(id),after);
			assigned[loc]=q(lengthOf(before),lengthOf(after));
			if(cast(CatAssignExp)ae&&ae.e2.type&&ComponentVariables.mixed(after)) operands[loc]=[before,ae.e2.type];
		}
		if(auto ce=cast(CatExp)x) if(ComponentVariables.mixed(ce.type)&&ce.e1.type&&ce.e2.type) operands[loc]=[ce.e1.type,ce.e2.type];
	});
	SetX!Id renamed;
	foreach(n;mixed) if(n !in excluded&&lengths[n].length>1) renamed.insert(n);
	if(!renamed.length&&!operands.length) return null;
	bool found=false,failed=false;
	MapX!(Version,Id) names;
	Id nameFor(Id n,size_t l){
		if(lengths[n][0]==l) return n;
		auto k=Version(n,l);
		if(k !in names) names[k]=freshName();
		return names[k];
	}
	MapX!(Id,size_t) last; // (the length at the occurrence before, for those that the analysis replaces, e.g., in `X(x[2])` for `x[2]:=X(x[2]);`)
	Id nameAt(Identifier id){
		auto k=At(id.loc.rep.ptr,id.id);
		if(k in at) last[id.id]=at[k];
		if(id.id !in last){ failed=true; return id.id; }
		return nameFor(id.id,last[id.id]);
	}
	Expression defined(Expression lhs,Expression rhs,Location loc){ // (`rhs`: a source)
		Expression[] before;
		Expression[] components(Expression e,Expression type){
			e=unwrap(e);
			if(auto vec=cast(VectorExp)e) return vec.e;
			if(auto ce=cast(CatExp)e){
				auto types=operands.get(ce.loc.rep.ptr,null);
				if(types.length) return components(ce.e1,types[0])~components(ce.e2,types[1]);
			}
			auto l=lengthOf(type);
			if(l>maxLength){ failed=true; return null; }
			if(!l) return null;
			auto ids=iota(l).map!(i=>freshName()).array;
			auto pattern=mk!TupleExp(loc,ids.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array);
			before~=mk!DefineExp(loc,pattern,e);
			return ids.map!(delegate Expression(n)=>mk!Identifier(loc,n)).array;
		}
		auto ce=cast(CatExp)unwrap(rhs);
		if(ce&&ce.loc.rep.ptr in operands){
			auto types=operands[ce.loc.rep.ptr];
			if(types.all!(type=>lengthOf(type)<=maxLength)&&iota(2).any!(i=>!cast(VectorExp)unwrap(i?ce.e2:ce.e1))){
				found=true;
				rhs=mk!VectorExp(rhs.loc,components(ce.e1,types[0])~components(ce.e2,types[1]));
			}
		}
		auto r=mk!DefineExp(loc,lhs,rhs);
		return before.length?mk!CompoundExp(loc,before~[cast(Expression)r]):r;
	}
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
		if(auto id=cast(Identifier)x){
			if(id.id !in renamed) return null;
			auto n=nameAt(id);
			if(n==id.id) return null;
			found=true;
			auto r=id.copy();
			r.id=n;
			return cast(Expression)r;
		}
		auto le=cast(LambdaExp)x;
		if(auto nfd=le?le.fd:cast(FunctionDef)x){
			auto r=x.copy();
			MapX!(Id,Id) captured;
			foreach(id;nfd.freeIdentifiers) if(id.id in renamed&&id.id !in captured) captured[id.id]=nameAt(id);
			foreach(n,m;captured) if(n!=m){
				found=true;
				renameFree(r,n,m);
			}
			return r;
		}
		if(auto ae=cast(AAssignExp)x) if(auto id=cast(Identifier)unwrap(ae.e1)) if(id.id in renamed){
			auto loc=ae.loc.rep.ptr;
			if(loc !in assigned){ failed=true; return null; }
			auto ls=assigned[loc];
			if(ls[0]==ls[1]) return null;
			found=true;
			auto lhs=mk!Identifier(id.loc,nameFor(id.id,ls[1])),value=ae.e2.copy(args);
			if(cast(AssignExp)ae) return defined(lhs,value,ae.loc);
			if(!cast(CatAssignExp)ae){ failed=true; return null; }
			return defined(lhs,mk!CatExp(ae.loc,mk!Identifier(id.loc,nameFor(id.id,ls[0])),value),ae.loc);
		}
		if(auto de=cast(DefineExp)x) if(auto ce=cast(CatExp)unwrap(de.e2)) if(ce.loc.rep.ptr in operands) return defined(de.e1.copy(args),de.e2.copy(args),de.loc);
		return null;
	};
	auto r=flatSource(fd).copy(cargs);
	r.s=flattenStatementBlocks(r.s);
	return found&&!failed?r:null;
}
private enum classicalResultPreparations=[&withNamedCalls,&withShapeVersions,&ComponentVariables.source,&SeparatedResults.named,&ComponentVariables.source,&SeparatedResults.source]; // (of a function whose reversal recomputes classical results of calls: sources of its body in terms of simpler statements, each made from the analyzed function with the one before)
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
	if(rest.length&&cast(ReturnExp)rest[$-1]) rest=rest[0..$-1]; // (which only returns classical values if the function does)
	auto block=new CompoundExp(rest);
	block.loc=fd.body_.loc;
	auto part=classicalPart(block,fd.fscope_,[],[],tupleIfMany(results,ret.e.loc));
	if(!part) return null;
	auto nret=mk!ReturnExp(ret.loc,tupleIfMany(results.map!(r=>recomputation(r,fd.fscope_)).array,ret.e.loc));
	body_.s=part.s.map!(s=>withSourceLengths(fd,s)).array~[withSourceLengths(fd,nret)];
	return slice;
}
private Expression withSourceLengths(FunctionDef fd,Expression e){ // (`e`, a copy of analyzed code of the function `fd` that is analyzed again, with the lengths of classical arrays as in the source, e.g., `ks.length` for the witness `n₍₀₎`, as other definitions can declare the witnesses in the program with the copy)
	if(!fd.origBody_||!e.subexpressions.any!(x=>cast(Identifier)x&&(cast(Identifier)x).name.canFind("₍"))) return e;
	import ast.semantic_:typeForDecl;
	bool classical(Id n){
		for(auto f=fd;f;f=f.scope_?f.scope_.getFunction():null){ // (also a variable of an enclosing function, of which `fd` only captures the length)
			foreach(p;f.params) if(p.name&&p.name.id==n) return typeForDecl(p)&&typeForDecl(p).isClassical();
			if(f.body_) foreach(x;f.body_.subexpressions) if(auto id=cast(Identifier)x) if(nameOf(id)==n&&id.type) return id.type.isClassical();
		}
		return false;
	}
	MapX!(const(char)*,Expression) lengths; // (by location)
	foreach(x;fd.origBody_.subexpressions) if(auto field=cast(FieldExp)x) if(field.f.id==Id.s!"length"&&x.loc.rep.ptr) if(auto id=cast(Identifier)unwrap(field.e)) if(classical(id.id)) lengths[x.loc.rep.ptr]=x;
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression x,ref Expression.CopyArgs args){ // (also, e.g., `n₍₀₎+1` for `ks.length` after `ks~=[k];`)
		auto source=x.loc.rep.ptr?lengths.get(x.loc.rep.ptr,null):null;
		return source&&source.loc.rep.length==x.loc.rep.length?source.copy():null;
	};
	return e.copy(cargs);
}
/// a function that computes the classical components of the result of `fd` (see `classicalPaths`) from its classical parameters, without the quantum computations, e.g., `k+1` for `def g(xs:𝔹^4,const k:!ℕ)mfree{ xs[k]:=H(xs[k]); return (xs,k+1); }`; with it, the reversal of a call recomputes the classical results that the reversed call receives (see `callProjection`); `null` if the classical part of `fd` cannot be separated, e.g., if it reads a quantum parameter or returns early
FunctionDef classicalSlice(FunctionDef fd){
	if(fd.classicalSlice) return fd.classicalSlice is fd?null:fd.classicalSlice;
	fd.classicalSlice=fd;
	auto sc=fd.scope_;
	if(!sc||!fd.isToplevelDeclaration()||!fd.ftype||!fd.body_||fd.isSemError()) return null;
	auto efd=SeparatedResults.evaluated(fd); // (e.g., `λ(x:𝔹^n,k:!ℕ)mfree⇒(x,k+n)` for `def g[n:!ℕ](x:𝔹^n,k:!ℕ)mfree⇒(x,k+n);`, whose slice is `def s[n:!ℕ](k:!ℕ)⇒k+n;`)
	if(!efd||!efd.scope_||!efd.ftype||!efd.body_||efd.isSemError()) return null;
	auto handler=sc.handler;
	handler.suppress++; // (the slice may not be valid, e.g., if its body reads a quantum parameter)
	scope(exit) handler.suppress--;
	auto bfd=efd;
	bool analyzeAgain(CompoundExp source){ // (as for `reverseFunction`)
		auto src=new FunctionDef(null,efd.params.map!(p=>p.copy()).array,efd.isTuple,efd.rret?efd.rret.copy():null,source);
		src.copyIntrinsicFieldsFrom(efd);
		src.reversalSource=true;
		src.loc=efd.loc;
		src.scope_=efd.scope_;
		src=cast(FunctionDef)presemantic(src,efd.scope_);
		if(src) src=functionDefSemantic(src,efd.scope_);
		if(!src||!src.isSemCompleted()&&src.sstate!=SemState.passive) return false;
		bfd=src;
		return true;
	}
	auto source=astopt.removeLoops&&efd.origBody_&&hasLoop(efd.origBody_)?efd.origBody_.copy():null;
	if(auto explicit=withoutEarlyReturns(efd,null,true)) source=explicit;
	if(source&&!analyzeAgain(source)) return null;
	if(auto lifted=LiftedFunctions.source(bfd,false)) analyzeAgain(lifted);
	foreach(prepare;classicalResultPreparations) if(auto prepared=prepare(bfd)) analyzeAgain(prepared);
	if(hasNestedBlock(bfd.body_.s)) return null;
	auto ss=mergeCompound(bfd.body_.s);
	auto ret=ss.length?cast(ReturnExp)ss[$-1]:null;
	if(!ret||ss[0..$-1].any!(s=>!!mayReturn(s))) return null;
	auto slice=sliceDefinition(bfd,efd.ftype.cod,ret,freshName(),(FunctionDef slice){ fd.classicalSlice=slice; }); // (for recursive calls)
	if(!slice){ fd.classicalSlice=fd; return null; }
	slice=withSquareParameters(slice,fd);
	slice=cast(FunctionDef)presemantic(slice,sc);
	if(slice) slice=functionDefSemantic(slice,sc);
	if(!slice||!slice.isSemCompleted()&&slice.sstate!=SemState.passive){ fd.classicalSlice=fd; return null; }
	if(slice.sstate==SemState.passive) slice.setSemCompleted(); // (as in `reverseFunction`, e.g., for a call in a transformation in a function that is being analyzed)
	return slice;
}
private Expression callProjection(DefineExp de,CallExp ce,Scope sc,Id[] drop,Id[] inner){ // (the classical results of a call, which the classical slice of the function recomputes, e.g., `c:=s(j)` for `(xs,c):=g(xs,j)`, see `classicalSlice`)
	auto callee=ce.e;
	auto squares=SeparatedResults.squareArguments(callee);
	auto fd=calledFunction(callee);
	if(!fd||ce.isSquare||!ce.type||ce.type.isClassical()&&(!ce.arg.type||ce.arg.type.isClassical())) return null; // (e.g., not for `n:=g(k);`, but for `n:=g(q);`, which uncomputes `q`)
	auto efd=SeparatedResults.evaluated(fd);
	if(!efd||!efd.ftype) return null;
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
	foreach(p;classicalPaths(efd.ftype.cod)){
		auto l=atPath(de.e1,p);
		if(!l||!pattern(l)) return null;
		lhs~=l.copy();
	}
	bool available(Expression a){
		if(!a||a.subexpressions.any!(x=>x.type&&!x.type.isClassical())) return false; // (the reversal does not see the quantum values before the call, e.g., `xs.length`)
		return !chain(drop,separating?null:results).any!(n=>mentionsVariable(a,n)); // (e.g., a result that redefines a classical argument that the call consumes, whose reversal is not supported, while a slice only computes forward)
	}
	Expression[] args;
	auto tpl=cast(TupleExp)ce.arg;
	foreach(input;classicalInputs(efd)){
		auto a=!efd.isTuple?ce.arg:tpl&&tpl.length==efd.params.length?tpl.e[input[0]]:null;
		if(a) a=atPath(a,input[1]);
		if(!available(a)) return null;
		args~=recomputation(a,sc,inner);
	}
	Expression fid=mk!Identifier(ce.e.loc,name);
	foreach_reverse(a;squares){
		if(!available(a)) return null;
		fid=mk!CallExp(ce.e.loc,fid,recomputation(a,sc,inner),true,false);
	}
	auto call=mk!CallExp(ce.loc,fid,tupleIfMany(args,ce.arg.loc),false,false);
	return new DefineExp(tupleIfMany(lhs,de.e1.loc),call);
}
}

bool hasExactInverse(ABinaryExp be){ // (classical updates that the reversal of a function reverts in place, e.g., `t+=c` or `t*=2`, but neither `t*=c`, which loses the value for `c=0`, nor updates of floating-point numbers)
	auto num=isNumericTy(be.e1.type);
	if(num==NumericType.ℝ||num==NumericType.ℂ) return false;
	if(auto id=cast(Identifier)unwrap(be.e1)) if(mentionsVariable(be.e2,nameOf(id))) return false; // (the inverse would read the version after the update, e.g., `t+=h(t)`)
	if(cast(AddAssignExp)be||cast(SubAssignExp)be||cast(NSubAssignExp)be||cast(BitXorAssignExp)be||cast(XorAssignExp)be) return true;
	if(!cast(MulAssignExp)be&&!cast(DivAssignExp)be||num!=NumericType.ℕt&&num!=NumericType.ℤt&&num!=NumericType.ℚt) return false; // (e.g., `t*=2` loses the highest bit of `t:!uint[4]`)
	auto val=be.e2.asIntegerConstant(true);
	return val&&val.get()!=0;
}

static if(language==silq)
private Expression withoutAppended(ABinaryExp be){ // (`xs=xs[0..xs.length sub n] coerce τ` for an append `xs~=e` of `n` elements to a classical array, or `null`, e.g., for `xs~=xs`, whose inverse would read the version after the append)
	auto id=cast(CatAssignExp)be?cast(Identifier)unwrap(be.e1):null;
	if(!id||!id.type||!id.type.isClassical()||makesQuantum(be)) return null;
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
private Expression narrowing(Id n,Expression ty,Location loc,Expression current){ // (`current`: the type of the version that it narrows, or `null` for a quantum one whose type only the analysis of the reversed code knows) (`n=n coerce ty`: the reversals of earlier statements expect the type before a statement whose merge widens it, e.g., `!ℕ` for `j` in `if c { j-=1; }`)
	auto lhs=new Identifier(n),var=new Identifier(n);
	lhs.loc=var.loc=loc;
	if(current&&!current.isClassical()&&ty.isClassical()){ // (the value before is quantum, e.g., of type `𝔹^1` for `r:=[true]:!𝔹^1` and `𝔹[]`)
		auto vt=cast(VectorTy)ty;
		if(vt&&(cast(VectorTy)current||cast(ArrayTy)current)) ty=vectorTy(elementType(current),vt.num);
		else if(auto quantum=ty.getQuantum()) ty=quantum;
	}
	auto cv=mk!TypeAnnotationExp(loc,var,ty.copy(),TypeAnnotationType.coercion);
	if(!current||!typeExplicitConversion(current,ty,TypeAnnotationType.coercion)) cv.checksWidth=true;
	if(!current||!current.isClassical()) return mk!DefineExp(loc,lhs,cv); // (of a variable that the statement turns into a quantum one, e.g., `r:=r coerce ⊥^0` after the reversal of the loop in `r:=[]; for i in 0..n{ r~=[H(dup(xs[i]))]; }`)
	auto r=mk!AssignExp(loc,lhs,cv);
	return r;
}
private bool closed(Expression ty){ foreach(id;freeIdentifiers(ty)) return false; return true; }
private bool delegate(Identifier) keepsValue=null; // (whether a variable that a type of the reversed code mentions has the same value everywhere in it, see `statedType`)
private Expression statedType(Expression ty,Declaration loopVar=null){ // (the type `ty` of a version if the reversed code can state it, e.g., `𝔹^n` for a parameter `n`, with the known values of local variables, e.g., for `𝔹^m` after `m:=n+1;`, or `null`; `loopVar`: the variable of the loop around it)
	if(!ty) return null;
	bool keeps(Identifier id){ return keepsValue&&keepsValue(id)||loopVar&&id.meaning&&id.meaning.canonicalSource is loopVar; }
	bool stated(Expression ty){
		foreach(id;freeIdentifiers(ty)) if(!keeps(id)) return false;
		return true;
	}
	if(stated(ty)) return ty;
	SetX!Declaration kept,hidden;
	void sort(Expression e){
		foreach(id;freeIdentifiers(e)) if(id.meaning&&id.meaning !in kept&&id.meaning !in hidden){
			if(keeps(id)) kept.insert(id.meaning);
			else{
				hidden.insert(id.meaning);
				if(auto value=imported!"ast.declaration".knownValueOf(id.meaning)) sort(value);
			}
		}
	}
	sort(ty);
	auto r=imported!"ast.type".withKnownSizes(ty,(Declaration d)=>d in hidden,(Declaration d)=>d in kept);
	return r&&stated(r)?r:null;
}
private bool delegate(Identifier) keptBy(Expression[] statements,scope Id[] received,Scope inner,bool delegate(Identifier) outer){ // (for the reversal of `statements`; `received`: the parameters that the reversed function has as well; `inner`: the scope of the function or of the block; `outer`: as for the code around the block)
	SetX!Id changed,kept;
	foreach(s;statements){
		foreach(n;definedWithin(s)) changed.insert(n);
		foreach(d;declaredWithin(s)) if(d.name) changed.insert(d.name.id);
	}
	foreach(n;received) kept.insert(n);
	return (Identifier id){
		if(!id.meaning||!id.meaning.name) return false;
		if(id.meaning.isToplevelDeclaration()) return true;
		auto n=nameOf(id);
		static if(language==silq) if(n.str.canFind("₍")&&withinTransformation&&isUnionWitness(id.meaning)){ // (those of values from before a transformation, and those that it declares, unless its inverse computes them again, stay available for the inverse)
			if(!recomputesTransformation) return !lostWitnesses.canFind(id.meaning.getId);
			auto source=id.meaning.canonicalSource;
			return source.scope_&&!(inner&&source.scope_.isNestedIn(inner))&&(!outer||outer(id));
		}
		if(n in changed||id.id in changed||n.str.startsWith("__")||n.str.canFind("₍")) return false; // (nor a temporary or a witness)
		if(n in kept) return true;
		auto source=id.meaning.canonicalSource;
		return source.scope_&&!(inner&&source.scope_.isNestedIn(inner))&&(!outer||outer(id));
	};
}
private Declaration mergedVersion(CompoundExp[] blocks,Id n){ // (the version after an `if` statement or a loop, which merges those of the branches or iterations)
	foreach(b;blocks) if(b&&b.blscope_){
		foreach(d;b.blscope_.splitVars) if(d.name&&d.name.id==n&&d.mergedInto) return d.mergedInto;
		foreach(d;b.blscope_.mergedVars) if(d.name&&d.name.id==n&&d.mergedInto) return d.mergedInto;
	}
	return null;
}
private Expression typeBefore(CompoundExp[] blocks,Id n){ // (of the version before an `if` statement or a loop, which the branches or iterations split)
	foreach(b;blocks) if(b&&b.blscope_) foreach(d;b.blscope_.splitVars) if(d.name&&d.name.id==n&&d.splitFrom) return typeForDecl(d.splitFrom);
	return null;
}
static if(language==silq)
private bool losesVersion(Expression s,Id n){ // (whether the branches of a conditional leave versions of a classical variable that have no common type, e.g., `x` for `if c { x:=1; } else { x:=(1,2); }`: none is available after it, also where a recomputation drops their forgets)
	import ast.semantic_:typeForDecl;
	bool lost=false;
	Expression after(Expression s,Expression type){ // (the type of the version after `s`, or `null` if it is not known)
		if(auto ce=cast(CompoundExp)s){
			if(ce.loweredFrom) return after(ce.loweredFrom,type);
			foreach(x;ce.s) type=after(x,type);
			return type;
		}
		if(auto ite=cast(IteExp)s){
			if(auto reaching=branchReachingEnd(ite)) return after(reaching,type);
			if(!type) type=typeBefore([ite.then,ite.othw],n);
			auto before=lost;
			auto then=after(ite.then,type),lostThen=lost;
			lost=before;
			auto othw=ite.othw?after(ite.othw,type):type;
			lost|=lostThen;
			auto r=then&&othw?joinTypes(then,othw):null;
			if(then&&othw&&!r) lost=true;
			return r;
		}
		if(auto we=cast(WithExp)s) return after(we.bdy,after(we.trans,type));
		if(auto de=cast(DefineExp)s) foreach(id;definedIdentifiers(de)) if(nameOf(id)==n&&id.type){ lost=false; return id.type; }
		if(auto ae=cast(AAssignExp)s) foreach(r;ae.replacements) if(r.new_&&r.new_.name&&r.new_.name.id==n) return typeForDecl(r.new_);
		return type;
	}
	after(s,null);
	return lost;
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
			if(merged&&closed(ty)&&ty!=merged) r~=narrowing(n,ty,b.loc,merged);
			continue;
		}
		auto from=m.mergedFrom.find!(d=>d.scope_&&d.scope_.isNestedIn(b.blscope_));
		auto ty=from.empty?typeBefore([ite.then,ite.othw],n):typeForDecl(from.front),merged=typeForDecl(m);
		if(ty&&merged&&closed(ty)&&ty!=merged) r~=narrowing(n,ty,b.loc,merged);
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
		if(before&&after&&closed(before)&&before!=after) r~=narrowing(n,before,s.loc,after);
	}
	return r;
}
private CompoundExp[] blocksOf(Expression s){ // (whose merge can weaken types of variables)
	if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) s=ce.loweredFrom;
	if(auto ite=cast(IteExp)s) return ite.othw?[ite.then,ite.othw]:[ite.then];
	if(auto fe=cast(ForExp)s) return [fe.bdy];
	if(auto re=cast(RepeatExp)s) return [re.bdy];
	return [];
}
private bool narrows(Expression from,Expression to){ // (the reversed code can convert a quantum variable of type `from` to `to`, e.g., of the weaker type `𝔹[]` or of `𝔹^n₍₁₎` with the witness of the merge to `𝔹^n`)
	import ast.semantic_:differOnlyInWidths;
	if(hasOtherSizes) return false;
	return from&&to&&from!=to&&!to.isClassical()&&!from.isClassical()&&!cast(UnionTy)to&&!isSubtype(from,to)&&(typeExplicitConversion(from,to,TypeAnnotationType.coercion)||differOnlyInWidths(from,to));
}
private Id aggregateName(Expression e){ // (of the variable `e` or the one that has the component `e`)
	import ast.semantic_:getIdFromComponent;
	auto id=cast(Identifier)unwrap(e);
	if(!id) id=getIdFromComponent(unwrap(e));
	return id?nameOf(id):Id();
}
private void touchedNames(Expression e,ref SetX!Id r){ // (the variables that a statement defines, changes or consumes, also within nested blocks)
	if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return touchedNames(ce.loweredFrom,r);
	if(auto id=cast(Identifier)e){
		if(!id.constLookup&&!id.implicitDup) r.insert(nameOf(id));
		return;
	}
	if(auto le=cast(LambdaExp)e) return touchedNames(le.fd,r);
	if(auto fd=cast(FunctionDef)e){
		foreach(d;fd.capturedDecls) if(d.name) r.insert(d.name.id);
		return;
	}
	if(auto de=cast(DefineExp)e) foreach(n;definedNames(de)) r.insert(n);
	if(auto ae=cast(AAssignExp)e) r.insert(aggregateName(ae.e1));
	if(auto we=cast(WithExp)e) if(we.isIndices) foreach(x;we.trans.subexpressions) if(auto de=cast(DefineExp)x) r.insert(aggregateName(de.e2)); // (of the component that the statement replaces)
	foreach(c;e.components) touchedNames(c,r);
}
private void resizedNames(Expression e,ref SetX!Id r){ // (the quantum variables whose sizes a statement may change, or that it consumes: the others have the same lengths and widths after it)
	if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return resizedNames(ce.loweredFrom,r);
	if(auto we=cast(WithExp)e){ // (the inverse restores what the transformation changes, unless the body changes its size)
		SetX!Id inBody,inTrans;
		resizedNames(we.bdy,inBody);
		if(we.isIndices) foreach(x;we.trans.subexpressions) if(auto de=cast(DefineExp)x) inTrans.insert(aggregateName(de.e2)); // (of the component that the statement replaces)
		touchedNames(we.trans,inTrans);
		bool resized=false;
		foreach(n;inBody){
			r.insert(n);
			if(n in inTrans) resized=true;
		}
		if(resized) foreach(n;inTrans) r.insert(n);
		return;
	}
	if(auto de=cast(DefineExp)e){
		SetX!Id kept; // (that it defines again with the same type, which states all sizes)
		Identifier[] consumed;
		foreach(x;de.e2.subexpressions) if(auto id=cast(Identifier)x) if(!id.constLookup&&!id.implicitDup) consumed~=id;
		foreach(d;definedIdentifiers(de)){
			auto before=consumed.filter!(id=>nameOf(id)==nameOf(d));
			if(!before.empty&&d.type&&!d.type.hasClassicalComponent()&&before.all!(id=>id.type&&id.type==d.type)) kept.insert(nameOf(d));
			else r.insert(nameOf(d));
		}
		SetX!Id others;
		touchedNames(de.e2,others);
		foreach(n;others) if(n !in kept) r.insert(n);
		return;
	}
	if(auto ae=cast(AAssignExp)e){
		if(cast(CatAssignExp)ae) r.insert(aggregateName(ae.e1));
		return resizedNames(ae.e2,r);
	}
	if(cast(Identifier)e||cast(LambdaExp)e||cast(FunctionDef)e) return touchedNames(e,r);
	foreach(c;e.components) resizedNames(c,r);
}
private Identifier[] lastDefined(CompoundExp e){ // (the variables that the statements of a block define, with their types after the block)
	Identifier[] r;
	SetX!Id seen; // (that later statements define or consume)
	foreach_reverse(s;e.s){
		if(auto de=cast(DefineExp)s) foreach(id;definedIdentifiers(de)) if(nameOf(id) !in seen) r~=id;
		touchedNames(s,seen);
	}
	return r;
}
private bool resizes(CompoundExp bdy,CompoundExp trans){ // (whether the body of a `with` statement may change the size of a variable of the transformation: the inverse can move it to any of the others, e.g., for `with { y:=x; … } do { y~=[0:𝔹]; }`)
	SetX!Id resized,touched;
	resizedNames(bdy,resized);
	touchedNames(trans,touched);
	foreach(n;touched) if(n in resized) return true;
	return false;
}
private bool resizedByBody=false; // (see `resizes`, for the transformation that is reversed now: its values can have other sizes than its types state)
Expression[] restoredTypes(WithExp we,Scope sc){ // (at the end of the inverse of its transformation, which has the scope `sc`: conversions to the types before the statement, if the body does not change the sizes of its variables, e.g., to `𝔹^n₍₀₎` for `with { for i in 0..k{ x~=[0:𝔹]; } } do { … }`)
	import ast.semantic_:typeForDecl;
	Expression[] r;
	if(resizes(we.bdy,we.trans)) return null;
	foreach(n;quantumVersions([we.trans])) if(auto vd=currentVariable(n,we.trans.loc,sc)){
		auto before=typeBefore([we.trans],n),after=typeForDecl(vd);
		bool kept(Identifier id){
			if(!id.meaning||id.meaning.isToplevelDeclaration()) return !!id.meaning;
			auto current=sc.lookup(mk!Identifier(we.trans.loc,nameOf(id)),false,true,Lookup.probing,null);
			return current&&!cast(DeadDecl)current&&!current.isSemError()&&current.canonicalSource is id.meaning.canonicalSource;
		}
		if(narrows(after,before)&&before.freeIdentifiers.all!kept) r~=narrowing(n,before,we.trans.loc,after);
	}
	return r;
}
private bool mentionsSizes(Expression type,Expression[] statements){ // (whether the statements mention a witness of the type, e.g., `n₍₀₎` of `𝔹^n₍₀₎` in `g[n₍₀₎](x)`, if it has any)
	Id[] witnesses;
	foreach(id;type.freeIdentifiers) if(id.meaning&&isUnionWitness(id.meaning)) witnesses~=id.meaning.getId;
	bool mentions(Expression e){
		if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return mentions(ce.loweredFrom);
		if(auto id=cast(Identifier)e) return id.meaning&&witnesses.canFind(id.meaning.getId);
		if(auto le=cast(LambdaExp)e) return mentions(le.fd);
		if(auto fd=cast(FunctionDef)e) return fd.capturedDecls.any!(d=>witnesses.canFind(d.getId));
		foreach(c;e.components) if(mentions(c)) return true;
		return false;
	}
	return !witnesses.length||statements.any!mentions;
}
Q!(Id,Expression)[] quantumTypes(Expression e,Scope sc){ // (of the quantum variables that a statement reads or changes, after it)
	import ast.semantic_:typeForDecl;
	Q!(Id,Expression)[] r;
	SetX!Id names;
	foreach(x;e.subexpressions){
		auto id=cast(Identifier)x;
		if(!id||!id.meaning||!id.type||id.type.isClassical()||!cast(VarDecl)id.meaning||id.meaning.isToplevelDeclaration()||nameOf(id) in names) continue;
		names.insert(nameOf(id));
		if(auto vd=currentVariable(nameOf(id),id.loc,sc)) r~=q(nameOf(id),typeForDecl(vd));
	}
	return r;
}
private bool readsAfter(Expression[] statements,Id n){ // (whether they read the version before them)
	foreach(s;statements){
		if(readsBeforeDefining(s,n,true)) return true;
		if(definedNames(s).canFind(n)) return false;
	}
	return false;
}
private VarDecl currentVariable(Id n,Location loc,Scope sc){ // (that the function can change)
	auto vd=cast(VarDecl)sc.lookup(mk!Identifier(loc,n),false,true,Lookup.probing,null);
	if(!vd||cast(DeadDecl)vd||vd.isConst||vd.isSemError()||!vd.scope_||vd.scope_.getFunction() !is sc.getFunction()) return null;
	return vd;
}
private Expression[] bodyNarrowings(WithExp we,Expression[] stms,Expression[] inverse,Scope sc,Q!(Id,Expression)[] types){ // (at the start of the inverse of `stms`, the transformation: to the types after it, see `quantumTypes`, for the variables that it reads and that have other types after the body, e.g., `x:=x coerce 𝔹^n₍₀₎;`)
	import ast.semantic_:typeForDecl;
	auto within=withinTransformation,recomputes=recomputesTransformation,lost=lostWitnesses;
	withinTransformation=true;
	recomputesTransformation=false;
	scope(exit){
		withinTransformation=within;
		recomputesTransformation=recomputes;
		lostWitnesses=lost;
	}
	lostWitnesses=stms.map!nestedBlockWitnesses.joiner.array;
	auto kept=keptBy(stms~we.bdy.s,null,we.trans.blscope_,keepsValue);
	Expression[] r;
	foreach(t;types) if(readsAfter(inverse,t[0])) if(auto vd=currentVariable(t[0],we.trans.loc,sc)){
		auto current=typeForDecl(vd);
		if(t[1]&&narrows(current,t[1])&&t[1].freeIdentifiers.all!kept&&mentionsSizes(t[1],stms)) r~=narrowing(t[0],t[1],we.trans.loc,current);
	}
	return r;
}
private Id[] quantumVersions(CompoundExp[] blocks){ // (the quantum variables that they split, but not temporaries, e.g., the rest of the container of a `for` loop, which the reversed code does not have)
	Id[] r;
	foreach(b;blocks) if(b&&b.blscope_) foreach(d;b.blscope_.splitVars) if(d.splitFrom&&d.name&&!d.getName.startsWith("__")&&!r.canFind(d.name.id)) if(auto type=typeForDecl(d.splitFrom)) if(!type.isClassical()) r~=d.name.id;
	return r;
}
Expression[] quantumStatementNarrowings(Expression s,Expression[] earlier){ // (`earlier`: the statements before it, whose reversals follow) (as `statementNarrowings`, of quantum variables, e.g., to `𝔹^n` for `y` in `y:=x; for i in 0..k{ y~=[0:𝔹]; }`, whose type after the loop is `𝔹[]`)
	Expression[] r;
	auto blocks=blocksOf(s);
	foreach(n;quantumVersions(blocks)){
		auto before=statedType(typeBefore(blocks,n)),m=mergedVersion(blocks,n);
		auto after=m?typeForDecl(m):null;
		if(before&&narrows(after,before)&&mentionsSizes(before,earlier)) r~=narrowing(n,before,s.loc,after);
	}
	if(auto we=cast(WithExp)s) if(!we.isIndices&&we.trans.blscope_&&!hasOtherSizes&&resizes(we.bdy,we.trans)) foreach(n;quantumVersions([we.trans])){ // (the inverse of its transformation does not restore them, see `restoredTypes`)
		auto before=statedType(typeBefore([we.trans],n));
		if(before&&!before.isClassical()&&!cast(UnionTy)before&&hasSizes(before)&&mentionsSizes(before,earlier)) r~=narrowing(n,before,s.loc,null);
	}
	return r;
}
private bool hasSizes(Expression type){ // (whether there are weaker types of the values, e.g., `𝔹[]` for `𝔹^n`)
	import ast.type:mapSizes;
	bool r=false;
	mapSizes(type,(Expression size){ r=true; return size; });
	return r;
}
Expression[] quantumBlockNarrowings(Expression s,CompoundExp b,Declaration loopVar){ // (to the types at the end of a branch or of the body of a loop, at the start of its reversal)
	Expression[] r;
	auto blocks=blocksOf(s);
	if(b.blscope_) foreach(n;quantumVersions(blocks)){
		auto m=mergedVersion(blocks,n);
		if(!m) continue;
		auto from=m.mergedFrom.find!(d=>d.scope_&&d.scope_.isNestedIn(b.blscope_));
		if(from.empty) continue;
		auto type=statedType(typeForDecl(from.front),loopVar),merged=typeForDecl(m);
		if(type&&narrows(merged,type)&&mentionsSizes(type,[cast(Expression)b])) r~=narrowing(n,type,b.loc,merged);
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
	SetX!Declaration local;
	bool hasLocal=false;
	bool outerClassical(Expression v){ // (a classical variable from outside, which stays available, e.g., `k` in the condition `(let{ n:=k+1; forget(k); } in n)<3`)
		auto id=cast(Identifier)unwrap(v);
		if(!id||!id.meaning||!id.type||!isOnlyClassical(id.type)) return false;
		if(!hasLocal){ local=declaredWithin(e); hasLocal=true; }
		return !isVersionOf(id.meaning,local);
	}
	cargs.reinferArguments=(Expression arguments)=>infersAgain(arguments);
	cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
		if(replacement) if(auto r=replacement(x)) return r;
		auto fe=cast(ForgetExp)x;
		if(!fe||fe.val) return null;
		auto recomputed=(fe.outerUncomputation.length?recomputedBefore(fe):[])~kept;
		bool isRecomputed(Expression v){ return cast(Identifier)unwrap(v)&&recomputed.canFind(nameOf(cast(Identifier)unwrap(v)))||outerClassical(v); }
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
	if(we.isIndices) local~=definedNames(we.bdy); // (the new version of the component, which can have another name than the one before it, see `VersionNames`)
	foreach(x;we.trans.subexpressions){
		if(cast(DefineExp)x) local~=definedNames(x);
		else if(auto fd=cast(FunctionDef)x){ if(fd.name) local~=fd.name.id; } // (e.g., `p` for `with { def p()⇒dup(q); r:=p(); } do { … }`, which the inverse forgets)
		if(auto id=cast(Identifier)x) read~=nameOf(id);
	}
	foreach(x;we.itrans.subexpressions) if(auto de=cast(DefineExp)x) foreach(y;de.e1.subexpressions) if(auto id=cast(Identifier)y) if(!id.constLookup&&!id.implicitDup&&!read.canFind(nameOf(id))) local~=nameOf(id); // (also a temporary that a reversed call defines, e.g., `t` for `f(t):=q; (q,s):=t; forget(s=r[0]);`, the inverse of `with { q:=f(q,r[0]); } do { … }`)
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

Expression[] flatten(Expression[] s){ // (as `mergeCompound`, without changing nested blocks)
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
private Expression[] componentDefinitions(DefineExp de){ // (of a definition of variables by a tuple of values, in an order in which no value mentions a variable that an earlier one defines, e.g., `t₂:=y` in `(t₁,t₂):=(x⊕1,y)`, whose recomputation does not need `x`, or `a:=X(a);` in `(a,b):=(X(a),H(b));`; `null` if there is none, e.g., for `(a,b):=(b,a);`)
	if(de.isSwap||!de.isSemCompleted()) return null;
	auto lt=cast(TupleExp)unwrap(de.e1),rt=cast(TupleExp)unwrap(de.e2);
	if(!lt||!rt||lt.length!=rt.length||lt.length<2) return null;
	auto ids=lt.e.map!(x=>cast(Identifier)unwrap(x)).array;
	if(ids.any!(id=>!id||!id.meaning)) return null;
	bool ordered(size_t i,size_t j){ return !mentions(rt.e[j],nameOf(ids[i])); } // (the definition `j` may follow the definition `i`)
	bool forward=true,backward=true;
	foreach(i;0..lt.length) foreach(j;i+1..lt.length){
		if(!ordered(i,j)) forward=false;
		if(!ordered(j,i)) backward=false;
	}
	if(!forward&&!backward) return null;
	Expression[] r;
	foreach(k;0..lt.length){
		auto i=forward?k:lt.length-1-k;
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
	Id[] restores; // (the quantum variables from outside that its transformations consume and their inverses define again with the same value)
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
static if(language==silq)
Expression valueAfter(Id name,Expression type,Expression[] statements,Location loc,scope Id delegate(Expression,Id,Expression) copy){ // (the value of a quantum variable after the analyzed statements of a block, computed again from the variables that are available there, see `ForgetResolution.value`, or `null`; `copy`: the name of a copy of the version of a classical variable of this type before a statement whose definitions are visible after the block, or `Id()`)
	auto id=mk!Identifier(loc,name);
	id.type=type;
	ForgetResolution resolution;
	resolution.copy=copy;
	resolution.defines=true;
	return resolution.value(id,new ForgetFrame(resolution.parts(statements)),null);
}
WithExp borrowsComponents(WithExp we){ // (the statement in an analyzed replacement of components that takes them only for its transformation, whose inverse gives them back, see `ForgetResolution.keepsComponents`, or `null`)
	ForgetResolution resolution;
	if(!resolution.keepsComponents(we)) return null;
	auto taken=definedWithin(we.trans);
	foreach(s;flatten(we.bdy.s)) if(auto inner=cast(WithExp)s) if(taken.any!(n=>mentionsVariable(inner,n))) return inner;
	return null;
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
			if(keepsComponents(we)) foreach(y;we.trans.subexpressions) if(auto id=cast(Identifier)y) restored~=id;
			auto defs=definedWithin(we.trans);
			if(names(we.bdy).writes.any!(m=>defs.canFind(m))) continue;
			Id[] back;
			foreach(y;we.itrans.subexpressions) if(cast(DefineExp)y) back~=definedNames(y);
			auto forgotten=outerForgets(we).map!(id=>nameOf(id)).array;
			foreach(y;we.trans.subexpressions) if(auto id=cast(Identifier)y) if(back.canFind(nameOf(id))&&!forgotten.canFind(nameOf(id))&&!defs.canFind(nameOf(id))) restored~=id;
		}
		bool staysAvailable(Declaration d){ // (a classical variable, whose value a function does not change by forgetting or moving it: the reversed function has it as well until another statement defines it again, e.g., `n` for `a:=x⊕(n==1); for i in 0..2 { y:=rotX(n,y); } forget(a);`, `i` for `for i in 0..n { a:=i as uint[2]; if a==x { y:=X(y); } }`, or `c` for `t⊕=c==1; r:=(t,c);`)
			auto type=cast(VarDecl)d?typeForDecl(d):null;
			return type&&type.isClassical();
		}
		foreach(x;s.subexpressions) if(auto fe=cast(ForgetExp)x) foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(id.meaning&&staysAvailable(id.meaning)) restored~=id;
		foreach(x;s.subexpressions){
			if(auto id=cast(Identifier)x){
				if(!id.meaning||id.meaning.isToplevelDeclaration()||isLocal(id.meaning)) continue;
				add(r.reads,nameOf(id));
				if(id.type&&!id.type.isClassical()&&!id.constLookup&&!id.implicitDup&&restored.any!(o=>o is id)) add(r.restores,nameOf(id));
				if((!id.constLookup&&!id.implicitDup&&!staysAvailable(id.meaning)||id.byRef)&&!restored.any!(o=>o is id)&&changes(id)) add(r.writes,nameOf(id));
			}else if(!changes(x)) continue;
			else if(auto de=cast(DefineExp)x) lhs(de.e1);
			else if(auto ae=isOpAssignExp(x)) base(ae.e1);
			else if(auto ce=cast(CompoundExp)x){
				if(ce.blscope_) foreach(d;chain(ce.blscope_.forgottenVarsOnEntry,ce.blscope_.forgottenVars)) if(d.name&&!isLocal(d)&&!staysAvailable(d)) add(r.writes,d.name.id);
			}else if(auto we=cast(WithExp)x) foreach(id;outerForgets(we)) if(!id.meaning||!isLocal(id.meaning)) add(r.writes,nameOf(id));
		}
		Id[] consumed; // (classical variables that a nested block defines again, e.g., `n` for `for i in 0..k { forget(n); n:=i; }`)
		foreach(x;s.subexpressions) if(auto id=cast(Identifier)x)
			if(id.meaning&&!id.constLookup&&!id.implicitDup&&!id.meaning.isToplevelDeclaration()&&!isLocal(id.meaning)&&staysAvailable(id.meaning)&&changes(id)) add(consumed,nameOf(id));
		if(consumed.length) foreach(n;definedWithin(s)) if(consumed.canFind(n)) add(r.writes,n);
		r.defines=definedNames(s);
		static if(language==silq) foreach(n;definedFunctions(s)) add(r.defines,n); // (e.g., a closure that the body of a `with` statement defines)
		foreach(n;r.defines) add(r.writes,n);
		return cache[s]=r;
	}
	private bool keepsComponents(WithExp we){ // (whether a statement takes components of variables only for the transformation of a `with` statement, whose inverse gives them back, e.g., `x[0]` for `with { t:=x[0]; } do { if t { y:=X(y); } }`)
		if(!we.isIndices||!we.itrans) return false;
		auto taken=definedWithin(we.trans);
		Id[] given;
		foreach(y;we.itrans.subexpressions) if(auto de=cast(DefineExp)y){
			auto id=cast(Identifier)unwrap(de.e2);
			if(!id) return false;
			given~=nameOf(id);
		}
		WithExp inner=null;
		foreach(x;flatten(we.bdy.s)){
			if(!chain(taken,given).any!(n=>mentionsVariable(x,n))) continue;
			if(inner||!cast(WithExp)x) return false;
			inner=cast(WithExp)x;
		}
		if(!inner||inner.isIndices||!inner.itrans) return false;
		auto defined=definedWithin(inner.trans),back=definedWithin(inner.itrans);
		return given.all!(n=>back.canFind(n))&&!taken.any!(n=>mentionsVariable(inner.bdy,n))&&!names(inner.bdy).writes.any!(m=>defined.canFind(m));
	}
	static bool replayable(Expression s){ // (whether the recomputation can evaluate a statement again, on copies of the variables that it writes)
		if(auto fd=cast(FunctionDef)s) return fd.name&&fd.ftype&&fd.ftype.captureAnnotation<=CaptureAnnotation.const_;
		if(!hasOnlyQfreeCalls(s)) return false;
		foreach(x;s.subexpressions) if(cast(ReturnExp)x||cast(FunctionDef)x||cast(DoWhileExp)x) return false;
		return true;
	}
	MapSX!(Id,Id) current; // (during `value`: the copies of the needed versions of variables that the recomputation defines)
	Id[] bound; // (during `value`: the variables of the enclosing loops that the recomputation evaluates again)
	Id[] localNames(Expression e){ // (that `e` declares for its own parts, e.g., the temporaries of the lowering of a component replacement)
		Id[] r;
		auto n=names(e);
		foreach(x;e.subexpressions) if(auto de=cast(DefineExp)x) foreach(m;definedNames(de)) if(!n.reads.canFind(m)&&!n.writes.canFind(m)&&!n.defines.canFind(m)&&!r.canFind(m)) r~=m;
		return r;
	}
	Expression renamedCopy(Expression e,Id[] renamed){
		MapSX!(Id,Id) renames;
		foreach(m;localNames(e)) renames[m]=freshName(); // (the forget can be in their scope)
		foreach(m;renamed){
			if(m !in current) current[m]=freshName();
			renames[m]=current[m];
		}
		Identifier[] moves; // (of classical variables, whose values the reversal can need again, e.g., for each iteration of a loop)
		foreach(x;e.subexpressions) if(auto id=cast(Identifier)x) if(id.moved&&id.type&&id.type.isClassical()) moves~=id;
		foreach(id;moves) id.moved=false;
		auto c=e.copy();
		foreach(id;moves) id.moved=true;
		walkIdentifiers(c,(Identifier id){ if(auto p=renames.getPtr(id.id)) id.id=*p; },true);
		return c;
	}
	void add(ref Id[] a,Id[] names){ foreach(n;names) if(!a.canFind(n)) a~=n; }
	static struct Consumption{
		Expression statement;
		Identifier[] uses; // (of the same variable)
	}
	Consumption[]* consumptions; // (if not `null`: the statements that consume quantum variables from outside whose values are known after them, see `copiedConsumptions`)
	private SetX!Identifier noted; // (the uses in `consumptions`)
	private void noteConsumptions(Expression s,ForgetFrame* f){
		if(!s.loc.rep.ptr||cast(ReturnExp)s||cast(FunctionDef)s||cast(DoWhileExp)s) return;
		if(auto ce=cast(CompoundExp)s) if(ce.loweredFrom) return;
		auto writes=names(s).writes,defines=names(s).defines;
		auto local=declaredWithin(s);
		SetX!Expression skipped; // (what forgets of the analysis forget)
		SetX!Id captured;
		foreach(x;s.subexpressions){
			if(auto fe=cast(ForgetExp)x) foreach(y;fe.subexpressions) skipped.insert(y);
			auto le=cast(LambdaExp)x;
			if(auto fd=le?le.fd:cast(FunctionDef)x) foreach(d;fd.capturedDecls) if(d.name) captured.insert(d.name.id);
		}
		Consumption[] r;
		foreach(x;s.subexpressions) if(auto id=cast(Identifier)x){
			if(!id.meaning||id.meaning.isToplevelDeclaration()||id.constLookup||id.implicitDup||id.byRef||!id.type||id.type.isClassical()) continue;
			if(id in noted||id in skipped||isVersionOf(id.meaning,local)) continue;
			auto n=nameOf(id);
			if(!writes.canFind(n)||defines.canFind(n)||n in captured) continue;
			auto k=r.countUntil!(c=>nameOf(c.uses[0])==n);
			if(k>=0) r[k].uses~=id;
			else r~=Consumption(s,[id]);
		}
		foreach(c;r){
			if(!c.uses.all!(id=>!!id.loc.rep.ptr)||!value(c.uses[0],f,writes.filter!(w=>w!=nameOf(c.uses[0])).array)) continue;
			foreach(id;c.uses) noted.insert(id);
			*consumptions~=c;
		}
	}
	private Id delegate(Expression,Id,Expression) copy; // (see `valueAfter`)
	private bool defines=false; // (the values are for definitions, which keep the variables that they read, e.g., `dup(x)`, not `x`, see `valueAfter`)
	private IdMapSX!(Expression,Expression) definitionOf; // (the statements of the function for the definitions of components, see `parts`)
	Expression[] parts(Expression[] ss){ // (as `components`: a copy of a variable before a definition of a component is one before the whole statement, see `takeCopies`, e.g., of `k` for `x:=y[k]` of `(x,z):=(y[k],k+1);`)
		Expression[] r;
		foreach(s;ss){
			auto cs=components([s]);
			foreach(c;cs) if(c !is s) definitionOf[c]=s;
			r~=cs;
		}
		return r;
	}
	private void takeCopies(Expression s,ref Slice sl){ // (the recomputation reads the versions before the statement of the classical variables that it needs from copies, if there are any)
		if(!copy||!sl.needed.length) return;
		auto local=declaredWithin(s);
		foreach(n;sl.needed.dup) if(n in current){
			Expression type=null;
			foreach(x;s.subexpressions) if(auto id=cast(Identifier)x) if(nameOf(id)==n&&id.type&&id.meaning&&!isVersionOf(id.meaning,local)) type=id.type;
			if(!type||!type.isClassical()) continue;
			auto c=copy(definitionOf.get(s,s),n,type);
			if(c==Id()) continue;
			sl.replay~=mk!DefineExp(s.loc,mk!Identifier(s.loc,current[n]),mk!Identifier(s.loc,c));
			current.remove(n);
			sl.needed=sl.needed.filter!(m=>m!=n).array;
		}
	}
	bool sliceStatements(Expression[] ss,ref Slice sl,bool visible=false){ // (adds the statements that write the needed variables to the recomputation, last first; `false` if it cannot evaluate one of them again; `visible`: the statements after the block see its definitions)
		foreach_reverse(s;ss){
			if(!sliceStatement(s,sl)) return false;
			if(visible) takeCopies(s,sl);
		}
		return true;
	}
	bool sliceBody(WithExp we,ref Slice sl){ // (the needed variables that the body of a statement changes, e.g., `a+=1;` for `with { t:=H(0:𝔹); } do { a+=1; if t { y:=X(y); } }`, after the parts of its transformation that they depend on, e.g., `t:=dup(e); a⊕=t;` for `with { t:=dup(e); } do { a⊕=t; y:=H(y); }`; `false` if the recomputation cannot evaluate them again)
		auto after=names(we.itrans).writes;
		if(after.any!(m=>sl.needed.canFind(m))) return false;
		add(sl.changed,after);
		add(sl.changed,definedWithin(we.trans)); // (not available after the statement, also the classical ones)
		if(!sliceStatements(parts(flatten(we.bdy.s)),sl,true)) return false;
		return !chain(definedWithin(we.trans),names(we.trans).writes).any!(m=>sl.needed.canFind(m))||sliceStatements(parts(flatten(we.trans.s)),sl);
	}
	bool sliceBodyOnly(WithExp we,ref Slice sl){ // (as `sliceBody`, if the statements that change the needed variables do not depend on the transformation, which may read variables that change after it, e.g., `t:=X(t);` for `with { u:=dup(y); } do { t:=X(t); } if t { y:=X(y); }`)
		auto names_=current.dup;
		auto r=Slice(sl.needed.dup,sl.changed.dup,sl.replay.dup);
		auto after=names(we.itrans).writes;
		if(!after.any!(m=>r.needed.canFind(m))){
			add(r.changed,after);
			add(r.changed,definedWithin(we.trans)); // (see `sliceBody`)
			if(sliceStatements(parts(flatten(we.bdy.s)),r,true)&&!chain(definedWithin(we.trans),names(we.trans).writes).any!(m=>r.needed.canFind(m))){
				sl=r;
				return true;
			}
		}
		current=names_;
		return false;
	}
	bool sliceStatement(Expression s,ref Slice sl){
		auto n=names(s);
		static if(language==silq) if(auto dw=cast(DoWhileExp)s) if(n.writes.any!(w=>sl.needed.canFind(w))) // (by its last iteration, if that does not depend on values that the loop carries from the one before)
			return sliceStatements(parts(flatten(dw.bdy.s)),sl,true)&&!n.writes.any!(w=>sl.needed.canFind(w));
		if(n.writes.any!(w=>sl.needed.canFind(w))){
			bool failed=false;
			auto we=cast(WithExp)s;
			if(we&&we.itrans&&sliceBodyOnly(we,sl)){}
			else if(we&&we.itrans&&!replayable(we)){ if(!sliceBody(we,sl)) return false; }
			else if(auto p=project(s,sl,failed)) sl.replay~=p;
			else if(failed||!replayable(s)) return false;
			else{
				auto renamed=n.defines~n.reads.filter!(m=>(n.writes.canFind(m)||sl.changed.canFind(m))&&!n.defines.canFind(m)&&!bound.canFind(m)).array;
				auto copied=defines?n.restores.filter!(m=>!renamed.canFind(m)&&!bound.canFind(m)).array:null; // (the transformation of the recomputation takes copies, as the variables stay available, e.g., `y` for `with { a:=X(y); } do { w:=dup(a); }`)
				if(auto fd=cast(FunctionDef)s){
					auto id=mk!Identifier(fd.name.loc,fd.name.id);
					auto de=mk!DefineExp(fd.loc,id,functionValue(fd));
					sl.replay~=renamedCopy(de,renamed);
				}else{
					auto c=renamedCopy(s,renamed~copied);
					static if(language==silq) if(auto de=cast(DefineExp)c){ // (a component that a `with` transformation borrows, e.g., `t:=x[0]` of the lowering of a component replacement, for a forget in its body: the recomputation reads a copy, as it does not write it back)
						auto rhs=unwrap(de.e2);
						if((cast(IndexExp)rhs||cast(SliceExp)rhs)&&rhs.byRef){
							rhs.byRef=false;
							rhs.setConstLookup(true);
						}
					}
					sl.replay~=c;
					static if(language==silq) foreach(m;copied){
						sl.replay~=mk!DefineExp(s.loc,mk!Identifier(s.loc,current[m]),mk!CallExp(s.loc,mk!Identifier(s.loc,Id.s!"dup"),mk!Identifier(s.loc,m),false,false));
						current.remove(m);
					}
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
		foreach(h;headers){
			auto own=definedWithin(h); // (e.g., the temporary for `move(t)` in `if a&&dup(move(t)) { … }`)
			foreach(x;h.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&changed.canFind(nameOf(id))&&!own.canFind(nameOf(id))&&!bound.canFind(nameOf(id))) add(r,[nameOf(id)]); // (not the variables of the loops, e.g., `j` for `for i in 0..n { for j in 0..n { if j==1 { a:=X(a); } } }`)
		}
		return r;
	}
	Expression project(Expression s,ref Slice sl,ref bool failed,bool earlier=false){ // (the parts of an `if` statement or a loop that write the needed variables, or `null` for other statements; `earlier`: of the iterations of a `for` loop before the current one)
		CompoundExp body_(Expression[] replay,Location loc){
			auto r=mk!CompoundExp(loc,replay.retro.array);
			return r;
		}
		auto iterated=cast(ForExp)s;
		auto own=definedWithin(s).filter!(n=>!bound.canFind(n)&&!(iterated&&iterated.var&&nameOf(iterated.var)==n)); // (not available after the statement, e.g., `k` for `for i in 0..n { k:=i%2; if k==1 { a:=X(a); } }`)
		auto changed=chain(sl.changed,names(s).writes,own).array; // (also by the statement, e.g., in the other branch or in later iterations)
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
				slices[i]=Slice(sl.needed.dup,chain(sl.changed,b?forgottenNames(b)~definedWithin(b).filter!(n=>!names(s).writes.canFind(n)&&!names(s).reads.canFind(n)).array:null).array,null); // (also the variables of the branch, e.g., the classical value that `t:=1;` defines for a quantum merge)
				if(b&&!sliceStatements(parts(flatten(b.s)),slices[i])){ failed=true; return null; }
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
			if(earlier&&(!fe.var||!fe.aggr.isRange)) return null;
			if(fe.var) bound=chain(outerBound,only(nameOf(fe.var))).array;
		}else if(auto re=cast(RepeatExp)s) bdy=re.bdy;
		else if(auto we=cast(WhileExp)s){
			bdy=we.bdy;
			if(earlier&&iterationCount(we)==Id()) return null;
		}else return null;
		auto carried=sl.needed.dup; // (the variables that the recomputation needs at the end of each iteration)
		if(auto we=cast(WhileExp)s) if(!earlier) add(carried,headerNames([we.cond],changed));
		for(;;){ // (until the ones that it needs at the start of an iteration are among them)
			current=end.dup;
			foreach(m;carried) if(m !in current) current[m]=freshName();
			auto outer=current.dup;
			auto bs=Slice(carried.dup,changed.dup,null);
			if(!sliceStatements(parts(flatten(bdy.s)),bs)){ failed=true; return null; }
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
			auto range=fe.aggr.isRange;
			header=headerNames(earlier?[range.left]~(range.step?[range.step]:[]):headers(fe),changed);
			auto aggr=fe.aggr.copy(Expression.CopyArgs.init);
			Identifier var=null;
			if(fe.var){ // (with another name, as the forget can be in the loop or in a loop with the same variable)
				auto name=freshName();
				walkIdentifiers(nbdy,(Identifier id){ if(id.id==nameOf(fe.var)) id.id=name; },true);
				var=mk!Identifier(fe.var.loc,name);
			}
			if(earlier) aggr=ForAggregate(ForRange(range.leftExclusive,range.left.copy(),range.step?range.step.copy():null,true,mk!Identifier(fe.var.loc,nameOf(fe.var))));
			auto r=new ForExp(var,fe.pattern?fe.pattern.copy():null,aggr,nbdy);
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
		}else if(auto we=cast(WhileExp)s){
			if(earlier) res=new RepeatExp(mk!Identifier(we.loc,iterationCount(we)),nbdy);
			else res=new WhileExp(renamedCopy(we.cond,headerNames([we.cond],changed)),nbdy);
		}
		res.loc=s.loc;
		sl.needed=carried;
		add(sl.needed,header);
		return res;
	}
	private MapX!(Id,Q!(string,Location)) failures; // (why the values of variables are not available, for `reportForget`)
	Expression value(Identifier var,ForgetFrame* frame,Id[] changed){ // (of `var` at the forget, from the variables that are available there, or `null`; `changed`: variables that change between the statements of `frame` and the forget)
		auto name=nameOf(var);
		current.clear();
		bound=[];
		auto result=freshName();
		current[name]=result;
		auto sl=Slice([name],changed.dup,null);
		MapX!(Id,Location) changedAt; // (the first statements that change versions which the recomputation needs)
		Expression fail(string reason,Location loc){
			failures[name]=q(reason,loc);
			return null;
		}
		Expression failWritten(Id[] writes,string temporary,string named,Location loc){
			auto n=writes.find!(w=>sl.needed.canFind(w)&&!w.str.startsWith("__"));
			return fail(n.empty?temporary:format(named,n.front),loc);
		}
		for(auto f=frame;f;f=f.parent){
			foreach_reverse(i,s;f.statements){
				if(!sliceStatement(s,sl)) return failWritten(names(s).writes,"its value depends on this computation, which the reversal cannot repeat","this statement computes `%s`, which the reversal cannot repeat",s.loc);
				takeCopies(s,sl);
				foreach(w;names(s).writes) changedAt[w]=s.loc;
				if(sl.needed.length) continue;
				if(sl.replay.length==1&&names(s).reads.all!(m=>!sl.changed.canFind(m)||m==name)) if(auto fd=cast(FunctionDef)s) return functionValue(fd); // (a local function whose captures are available)
				if(sl.replay.length==1) if(auto de=cast(DefineExp)s) if(!de.isSwap&&cast(Identifier)unwrap(de.e1)&&de.e2.type&&names(s).reads.all!(m=>!sl.changed.canFind(m)||m==name)){ // (its definition, which only reads variables that are available)
					Expression direct=de.e2;
					if(auto ce=cast(CallExp)direct) if(!ce.isSquare){ // (e.g., `forget(t=x)` for `t:=dup(x)`)
						Expression fun=ce.e;
						if(auto sq=cast(CallExp)fun) if(sq.isSquare) fun=sq.e;
						if(auto id=cast(Identifier)fun) if(!defines&&isPreludeSymbol(id)=="dup") direct=ce.arg;
					}
					return direct;
				}
				auto replay=sl.replay.retro.array;
				foreach(r;replay) foreach(x;r.subexpressions) if(auto fe=cast(ForgetExp)x) fe.written=true; // (they are checked where they are, e.g., `forget(t)` in `let{ t:=0:𝔹; for j in 0..2 { forget(t); t:=!x; } } in t` before `x:=H(x)` in an enclosing loop)
				static if(language==silq) freshWitnesses(replay); // (the reversed function can have the same definitions, e.g., of `ys` for `ys:=xs; ys[0]+=1;` with `xs:!ℕ[]`)
				auto bdy=mk!CompoundExp(var.loc,replay);
				auto res=mk!Identifier(var.loc,result);
				auto le=mk!LetExp(var.loc,bdy,res);
				le.type=var.type;
				le.analyzed=true;
				return le;
			}
			if(f.loop){ // (the earlier iterations change the variables that the loop writes: the recomputation evaluates them again, e.g., `a':=dup(w); for j in 0..i { a':=a'⊕x; }` for `a` before `a:=a⊕x` in `a:=dup(w); for i in 0..n { a:=a⊕x; … }`)
				auto n=names(f.loop);
				if(n.writes.any!(w=>sl.needed.canFind(w))){
					bool failed=false;
					auto earlier=cast(ForExp)f.loop||cast(WhileExp)f.loop?project(f.loop,sl,failed,true):null;
					if(!earlier) return failWritten(n.writes,"its value depends on the iterations of this loop, which the reversal cannot repeat","this loop computes `%s`, which the reversal cannot repeat",f.loop.loc);
					sl.replay~=earlier;
				}
				add(sl.changed,n.writes);
			}
			foreach(p;f.earlier){
				auto writes=names(p).writes;
				if(writes.any!(w=>sl.needed.canFind(w))) return failWritten(writes,"its value depends on a value that changes here","its value depends on `%s`, which changes here",p.loc);
				add(sl.changed,writes);
			}
		}
		foreach(n;sl.needed) if(!n.str.startsWith("__")&&n in changedAt) return fail(format("its value depends on `%s`, which changes here",n),changedAt[n]);
		return null; // (e.g., a version of a parameter that the function consumes)
	}
	private Scope scope_; // (of the statements that `block` visits)
	private Expression emptyValue(Expression type,Location loc){ // (of a type that is known to have no components there, e.g., `() coerce 𝔹^n` in the branch of `if n=0`, or `null`)
		import ast.semantic_:classicalUnderFacts;
		auto vt=cast(VectorTy)type;
		if(!vt||vt.next.isClassical()||!scope_||!classicalUnderFacts(type,scope_)) return null;
		return mk!TypeAnnotationExp(loc,mk!TupleExp(loc,(Expression[]).init),type.copy(),TypeAnnotationType.coercion);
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
		foreach(v;quantum.dup) if(auto empty=emptyValue(v.type,loc)){
			r~=makeForget(v,empty,loc);
			gone~=nameOf(v);
			quantum=quantum.filter!(o=>o !is v).array;
		}
		while(quantum.length){
			auto values=quantum.map!(v=>value(v,frame,gone)).array;
			size_t k=0;
			foreach(i;0..quantum.length) if(!iota(quantum.length).any!(j=>j!=i&&values[j]&&mentions(values[j],nameOf(quantum[i])))){ k=i; break; }
			if(values[k]) r~=makeForget(quantum[k],values[k],loc);
			else rest~=quantum[k];
			gone~=nameOf(quantum[k]);
			quantum=quantum[0..k]~quantum[k+1..$];
		}
		if(rest.length){
			auto fe=makeForget(tupleOf(rest,loc),null,loc);
			foreach(v;rest) if(auto id=cast(Identifier)unwrap(v)) if(nameOf(id) in failures){
				auto failure=failures[nameOf(id)];
				fe.failures~=q(nameOf(id),failure[0],failure[1]);
			}
			r=[cast(Expression)fe]~r;
		}
		return r;
	}
	ForgetFrame* block(CompoundExp b,ForgetFrame* parent,Expression loop){ // (returns the frame at its end)
		auto outerScope=scope_;
		scope(exit) scope_=outerScope;
		if(b.blscope_) scope_=b.blscope_;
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
			if(consumptions) noteConsumptions(s,f);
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
private CompoundExp copiedCaptures(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, where closures capture copies of the variables that have quantum and classical versions, e.g., `t':=dup(t); g:=λ(const y:𝔹)lifted⇒y⊕t'; t=0;` for `g:=λ(const y:𝔹)lifted⇒y⊕t; t=0;`, such that these versions can have different names, see `VersionNames`)
	import ast.semantic_:typeForDecl;
	if(!fd.origBody_||!fd.body_||!fd.fscope_) return null;
	SetX!Id classical,quantum,excluded,captured;
	void version_(Id n,Expression type){
		if(cast(FunTy)type||isTypeTy(type)||isQNumericTy(type)) excluded.insert(n);
		else if(isOnlyClassical(type)) classical.insert(n);
		else quantum.insert(n);
	}
	visitAnalyzed(fd.body_,(Expression x){
		auto le=cast(LambdaExp)x;
		if(auto nfd=le?le.fd:cast(FunctionDef)x){
			foreach(c;consumedCaptures(nfd)) excluded.insert(c[0].name.id);
			foreach(d;nfd.capturedDecls) if(d.name&&cast(VarDecl)d) captured.insert(d.name.id);
		}
		if(auto ae=cast(AAssignExp)x) foreach(r;ae.replacements) if(r.new_&&r.new_.name) if(auto type=typeForDecl(r.new_)) version_(r.new_.name.id,type); // (e.g., of `t` for `t=0`)
		auto id=cast(Identifier)x;
		if(!id||!id.type||!id.meaning||!id.meaning.scope_||id.meaning.scope_.getFunction() !is fd) return;
		if(cast(VarDecl)id.meaning) version_(nameOf(id),id.type);
		else excluded.insert(nameOf(id));
	});
	SetX!Id names;
	foreach(n;captured) if(n in classical&&n in quantum&&n !in excluded) names.insert(n);
	if(!names.length) return null;
	auto r=flatSource(fd);
	bool found=false;
	void block(CompoundExp b){
		if(!b) return;
		Expression[] ss;
		foreach(s;b.s){
			void nested(Expression e){
				if(auto ce=cast(CompoundExp)e) block(ce);
				else if(auto ite=cast(IteExp)e){ block(ite.then); block(ite.othw); }
				else if(auto fe=cast(ForExp)e) block(fe.bdy);
				else if(auto we=cast(WhileExp)e) block(we.bdy);
				else if(auto re=cast(RepeatExp)e) block(re.bdy);
				else if(auto dw=cast(DoWhileExp)e){ block(dw.bdy); block(dw.reset); }
				else if(auto we=cast(WithExp)e){ block(we.trans); block(we.bdy); }
			}
			nested(s);
			auto define=cast(DefineExp)s,assign=cast(AssignExp)s,nfd=cast(FunctionDef)s;
			auto value=define?define.e2:assign?assign.e2:nfd;
			SetX!Id reads;
			if(value) foreach(x;value.subexpressions){
				auto le=cast(LambdaExp)x;
				if(auto cfd=le?le.fd:cast(FunctionDef)x) foreach(id;cfd.freeIdentifiers) if(id.id in names) reads.insert(id.id);
			}
			foreach(n;reads){
				found=true;
				auto copy_=freshName();
				ss~=mk!DefineExp(s.loc,mk!Identifier(s.loc,copy_),mk!CallExp(s.loc,mk!Identifier(s.loc,Id.s!"dup"),mk!Identifier(s.loc,n),false,false));
				foreach(x;value.subexpressions) if(cast(LambdaExp)x||cast(FunctionDef)x) renameFree(x,n,copy_);
			}
			ss~=s;
		}
		b.s=ss;
	}
	block(r);
	return found?r:null;
}
private CompoundExp copiedConsumptions(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, whose statements consume copies of the quantum variables whose values are known after them, e.g., `a⊕=c||X(dup(t)); forget(t);` for `a⊕=c||X(t);` after `t:=dup(b);`, or `null` if there are none: the reversal of the consumption would give `t` a value that depends on all variables of the statement, e.g., on `c`, which an earlier statement can change)
	if(!fd.origBody_||!fd.body_) return null;
	ForgetResolution.Consumption[] found;
	ForgetResolution resolution;
	resolution.consumptions=&found;
	resolution.scope_=fd.body_.blscope_;
	resolution.statements(flatten(fd.body_.s),null,null);
	if(!found.length) return null;
	alias At=Q!(const(char)*,Id);
	static Id[] defined(Expression x){ auto de=cast(DefineExp)x; return de?definedNames(de):null; }
	static bool isLoop(Expression x){ return cast(ForExp)x||cast(WhileExp)x||cast(RepeatExp)x; }
	SetX!At uses; // (by location and name)
	foreach(c;found) foreach(id;c.uses) uses.insert(At(id.loc.rep.ptr,id.id));
	bool consumes(Expression x,ref ForgetResolution.Consumption c){ // (whether `x` is the statement in the source, or a copy of it, e.g., of an iteration of a `do`-`while` loop, but not another one that has its location, see `withoutDoWhile`)
		if(x.loc.rep.ptr !is c.statement.loc.rep.ptr||isLoop(x)!=isLoop(c.statement)||defined(x)!=defined(c.statement)) return false;
		foreach(y;x.subexpressions) if(auto id=cast(Identifier)y) if(id.loc.rep.ptr&&c.uses.any!(u=>u.loc.rep.ptr is id.loc.rep.ptr&&u.id==id.id)) return true;
		return false;
	}
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression x,ref Expression.CopyArgs _){
		auto id=cast(Identifier)x;
		if(!id||!id.loc.rep.ptr||At(id.loc.rep.ptr,id.id) !in uses) return null;
		return cast(Expression)mk!CallExp(id.loc,getDup(id.loc,fd.scope_),mk!Identifier(id.loc,id.id),false,false);
	};
	auto r=flatSource(fd).copy(cargs);
	CompoundExp[] blocks=[r];
	foreach(x;r.subexpressions) if(auto ce=cast(CompoundExp)x) if(ce !is r) blocks~=ce;
	foreach(b;blocks){
		Expression[] s;
		foreach(x;b.s){
			s~=x;
			if(cast(CompoundExp)x) continue;
			Id[] names;
			foreach(ref c;found) if(!names.canFind(c.uses[0].id)&&consumes(x,c)) names~=c.uses[0].id;
			foreach(n;names) s~=mk!ForgetExp(x.loc,mk!Identifier(x.loc,n),null);
		}
		b.s=s;
	}
	return r;
}
private CompoundExp withoutOnce(FunctionDef fd){ // (the source of the body of the analyzed function `fd`, without the type annotations that only restrict how often functions can be called, e.g., `k:=h;` for `k:=h:𝟙 once→qfree 𝔹;`, or `null` if there are none: the reversal evaluates calls again whose results it forgets)
	if(!fd.origBody_||!fd.body_) return null;
	SetX!(const(char)*) found; // (by location)
	visitAnalyzed(fd.body_,(Expression x){
		auto tae=cast(TypeAnnotationExp)x;
		if(!tae||!tae.loc.rep.ptr) return;
		auto to=cast(FunTy)tae.type,from=cast(FunTy)tae.e.type;
		if(to&&from&&to.captureAnnotation>=CaptureAnnotation.once&&from.captureAnnotation<=CaptureAnnotation.const_) found.insert(tae.loc.rep.ptr);
	});
	if(!found.length) return null;
	Expression.CopyArgs cargs;
	cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
		auto tae=cast(TypeAnnotationExp)x;
		return tae&&tae.loc.rep.ptr in found?tae.e.copy(args):null;
	};
	return flatSource(fd).copy(cargs);
}
static if(language==silq)
private enum alternativeSources=[function CompoundExp(FunctionDef fd){ return withSeparateAssignments(fd,true); },&withoutOnce,&withoutAbortingBranches,function CompoundExp(FunctionDef fd){ return withCountedLengths(fd); },function CompoundExp(FunctionDef fd){ return withCountedLengths(fd,true); },function CompoundExp(FunctionDef fd){ return separateClassicalVersions(fd,true); },function CompoundExp(FunctionDef fd){ return copiedVariables(fd,true); },&SingleAssignments.source,&SeparatedResults.runningSource,&copiedConsumptions,&copiedCaptures]; // (of the body of a function whose reversal is not supported, see `reverseFunction`)
void resolveForgets(CompoundExp body_){ // (see `ForgetExp.uncomputation`)
	ForgetResolution r;
	r.scope_=body_.blscope_;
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
private struct VersionNames{ // (gives the classical versions of the variables that also have quantum versions other names until `restore`, or the quantum ones if the variable is a classical parameter; branches whose classical version merges with a quantum one convert it at their end, e.g., `if x { a':=0; a:=a':𝔹; } else { a:=dup(w); }` for `if x { a:=0; } else { a:=dup(w); }`: the reversal of a block recomputes its classical variables, while it receives and restores the quantum ones)
	bool found=false; // (some version has another name)
	private Q!(Declaration,Identifier)[] renamed; // (with their names)
	private Q!(CompoundExp,Expression[])[] blocks; // (with their statements)
	private Q!(Identifier,Declaration)[] writtenBack; // (with their meanings: the variables that the inverses of the replacements of components write back)
	private Q!(Declaration,Declaration)[] splits; // (the versions of loops, with those that they are split from)
	void process(CompoundExp e,Scope sc){ // (`sc`: the scope of the versions, unlike those of variables from outside)
		import ast.semantic_:typeForDecl;
		e.s=mergeCompound(e.s); // (first: it moves the statements of nested blocks into the blocks around them, also the conversions, which `restore` would not remove from there)
		LetExp[] lets;
		foreach(x;e.subexpressions) if(auto le=cast(LetExp)x) lets~=le;
		foreach(le;lets) if(!le.isForward(true)) le.s.s=mergeCompound(le.s.s);
		MapSX!(Id,Declaration[]) versions;
		SetX!Id excluded;
		SetX!Id lowered; // (names in the code of lowered loops, whose quantum versions keep them: the reversal reverses the loops)
		Q!(CompoundExp,Declaration)[] ends; // (the versions at the end of a block that merge with others after it)
		Declaration[] forgotten; // (the versions that are forgotten instead)
		WithExp[] replacements; // (of components, e.g., `with { t:=a[0]; } do { forget(t); t:=0; }` for `a[0]=0`)
		void add(Declaration d){
			if(!d||!d.name) return;
			auto ds=&versions.require(d.name.id,Declaration[].init);
			if(!(*ds).canFind!(o=>o is d)) *ds~=d;
		}
		static bool classical(Declaration d){ return isOnlyClassical(typeForDecl(d)); }
		Q!(Declaration,Declaration)[] updates; // (the versions before and after them, which have the same name in the statement)
		Q!(CompoundExp,Expression,Declaration,Declaration)[] entries; // (the loops whose bodies start with quantum versions of classical variables, e.g., of `a` for `a:=1; for i in 0..n { if x { a=dup(w); } }`: the block, the loop, and the versions before and in the loop)
		static CompoundExp loopBody(Expression s){
			if(auto ce=cast(CompoundExp)s) return ce.loweredFrom?loopBody(ce.loweredFrom):null;
			if(auto fe=cast(ForExp)s) return fe.bdy;
			if(auto we=cast(WhileExp)s) return we.bdy;
			if(auto re=cast(RepeatExp)s) return re.bdy;
			return null;
		}
		void replaced(Declaration previous,Declaration next){ // (by an update)
			add(previous);
			add(next);
			if(previous&&next) updates~=q(previous,next);
			if(previous&&next&&previous.name&&typeForDecl(previous)&&typeForDecl(next)&&classical(previous)!=classical(next)) excluded.insert(previous.name.id);
		}
		foreach(x;e.subexpressions){
			if(auto id=cast(Identifier)x){
				if(id.meaning&&!id.meaning.isToplevelDeclaration()) add(id.meaning);
				if(id.type) foreach(tid;id.type.freeIdentifiers) excluded.insert(nameOf(tid));
			}else if(cast(FunctionDef)x||cast(LambdaExp)x){
				foreach(n;capturedNames(x)) excluded.insert(n);
				if(auto fd=cast(FunctionDef)x) if(fd.name) excluded.insert(fd.name.id);
			}else if(auto fe=cast(ForgetExp)x){
				foreach(v;forgottenVariables(fe)) if(auto id=cast(Identifier)unwrap(v)) if(id.meaning) forgotten~=id.meaning;
			}else if(auto fe=cast(ForExp)x){
				if(fe.loopVar&&fe.loopVar.name) excluded.insert(fe.loopVar.name.id);
			}else if(auto ae=cast(AAssignExp)x){
				foreach(r;ae.replacements) replaced(r.previous,r.new_);
			}
			if(auto we=cast(WithExp)x) if(we.isIndices&&we.itrans){
				replacements~=we;
				foreach(y;we.trans.subexpressions) if(auto de=cast(DefineExp)y) foreach(v;definedIdentifiers(de)) if(v.meaning&&classical(v.meaning)) // (a classical component that the statement replaces by a quantum value: its value is in the aggregate, e.g., `a[1]:=CNOT(x,a[1])` for `a:𝔹×!𝔹`)
					foreach(z;we.itrans.subexpressions) if(auto id=cast(Identifier)z) if(id.meaning&&nameOf(id)==nameOf(v)&&!classical(id.meaning)) excluded.insert(nameOf(v));
			}
			if(auto bdy=loopBody(x)) if(bdy.blscope_) foreach(m;bdy.blscope_.mergedVars) foreach(d;bdy.blscope_.splitVars) if(m.name&&d.name&&m.name.id==d.name.id){ // (the versions at the end and at the start of an iteration, and those after and before the loop)
				updates~=q(d,m);
				if(d.splitFrom&&m.mergedInto) updates~=q(d.splitFrom,m.mergedInto);
			}
			auto ce=cast(LetExp)x?(cast(LetExp)x).s:cast(CompoundExp)x;
			if(!ce) continue;
			if(ce.loweredFrom) foreach(s;ce.s) foreach(y;s.subexpressions) if(auto id=cast(Identifier)y) lowered.insert(nameOf(id));
			foreach(s;ce.s) if(auto bdy=loopBody(s)) if(bdy.blscope_) foreach(c;bdy.blscope_.entryConversions) if(isOnlyClassical(c[1])&&!isOnlyClassical(c[2]))
				foreach(d;bdy.blscope_.splitVars) if(d.splitFrom is c[0]) entries~=q(ce,s,c[0],d);
			if(!ce.blscope_) continue;
			forgotten~=ce.blscope_.forgottenVarsOnEntry~ce.blscope_.forgottenVars;
			foreach(d;chain(ce.blscope_.splitVars,ce.blscope_.mergedVars,ce.blscope_.forgottenVarsOnEntry,ce.blscope_.forgottenVars)) add(d);
			foreach(d;chain(ce.blscope_.splitVars,ce.blscope_.mergedVars)){
				if(d.splitFrom){
					if(entries.any!(o=>o[3] is d)){
						add(d.splitFrom);
						add(d);
					}else replaced(d.splitFrom,d);
				}
				if(d.mergedInto){
					add(d.mergedInto);
					if(!ends.any!(o=>o[1] is d)) ends~=q(ce,d);
				}
			}
		}
		auto names=versions.keys.array;
		names.sort!((a,b)=>a.str<b.str);
		foreach(n;names) if(n !in excluded){
			auto ds=versions[n];
			if(ds.any!(d=>!cast(VarDecl)d||!typeForDecl(d))) continue;
			auto cs=ds.filter!classical.array,qs=ds.filter!(d=>!classical(d)).array;
			if(!cs.length||!qs.length) continue;
			bool fixed(Declaration d){ return cast(Parameter)d||!d.scope_||!d.scope_.isNestedIn(sc); }
			auto target=cs.any!fixed?qs:cs;
			if(target.any!fixed||n in lowered&&cs.any!fixed) continue;
			Q!(CompoundExp,Declaration,Declaration,Identifier,Expression)[] conversions; // (the block, the versions before and after the conversion, the variable that an inverse writes back, and the loop before which it is)
			bool ok=true;
			foreach(d;ds) if(d.mergedInto&&d.mergedInto.name&&d.mergedInto.name.id==n&&classical(d)!=classical(d.mergedInto)&&!forgotten.any!(o=>o is d)){
				auto end=ends.find!(o=>o[1] is d);
				if(end.empty||!classical(d)||divergesWithoutReturn(end.front[0])){ ok=false; break; }
				conversions~=q(end.front[0],d,d.mergedInto,Identifier.init,Expression.init);
			}
			foreach(we;replacements) foreach(x;we.itrans.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.name&&id.meaning.name.id==n&&classical(id.meaning)){
				Declaration taken=null; // (the component before the statement)
				foreach(y;we.trans.subexpressions) if(auto de=cast(DefineExp)y) foreach(v;definedIdentifiers(de)) if(v.meaning&&nameOf(v)==n) taken=v.meaning;
				if(taken&&!classical(taken)) conversions~=q(we.bdy,id.meaning,taken,id,Expression.init);
			}
			foreach(o;entries) if(ds.any!(d=>d is o[2])) conversions~=q(o[0],o[2],o[3],Identifier.init,o[1]);
			if(!ok) continue;
			found=true;
			foreach(we;replacements) foreach(x;we.itrans.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&id.meaning.name&&id.meaning.name.id==n) // (the versions before and after the replacement of a component, e.g., of `a` for `a[0]=0`)
				foreach(y;we.trans.subexpressions) if(auto v=cast(Identifier)y) if(v.meaning&&nameOf(v)==n) updates~=q(v.meaning,id.meaning);
			bool connected(Declaration a,Declaration b){ // (e.g., not the versions before and after `forget(a); a:=1;`)
				return a.splitFrom is b||b.splitFrom is a||a.mergedInto is b||b.mergedInto is a||updates.any!(u=>u[0] is a&&u[1] is b||u[0] is b&&u[1] is a);
			}
			auto groups=iota(target.length).array;
			foreach(i;0..target.length) foreach(j;0..i) if(groups[i]!=groups[j]&&connected(target[i],target[j])){
				auto g=groups[i];
				foreach(ref k;groups) if(k==g) k=groups[j];
			}
			auto fresh=target.map!(d=>Id()).array;
			foreach(i,d;target){
				if(fresh[groups[i]]==Id()) fresh[groups[i]]=freshName();
				renamed~=q(d,d.name);
				auto name=new Identifier(fresh[groups[i]]);
				name.loc=d.name.loc;
				d.name=name;
			}
			foreach(c;conversions){
				auto b=c[0],d=c[1],m=c[2];
				if(!blocks.any!(o=>o[0] is b)) blocks~=q(b,b.s);
				static Expression analyzed(Expression e,Expression type,Location loc){ return PreparedStatements.analyzed(e,type,loc); }
				auto type=typeForDecl(m);
				static bool local(Expression e){ return e.freeIdentifiers.any!(id=>!id.meaning||isUnionWitness(id.meaning)); }
				if(local(type)){
					auto vt=cast(VectorTy)type;
					if(!vt||local(vt.next)){
						type=typeForDecl(d).getQuantum();
						vt=cast(VectorTy)type;
					}
					if(vt&&local(vt.num)) type=arrayTy(vt.next); // (e.g., `𝔹[]` for `r` in `r:=[]; for i in 0..n{ r~=[H(dup(xs[i]))]; }`, although `r:=[]` has a type without information)
				}
				auto value=new Identifier(d.name.id);
				value.meaning=d;
				value.constLookup=false;
				value.moved=true;
				analyzed(value,typeForDecl(d),b.loc);
				auto decl=new VarDecl(new Identifier(m.name.id));
				decl.vtype=type;
				decl.loc=b.loc;
				if(c[3]){ writtenBack~=q(c[3],c[3].meaning); c[3].meaning=decl; }
				else if(c[4]){
					splits~=q(m,m.splitFrom);
					m.splitFrom=decl;
					if(auto ce=cast(CompoundExp)c[4]) if(ce.loweredFrom) foreach(x;ce.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning is d){ // (the lowered code starts from the converted version)
						writtenBack~=q(id,id.meaning);
						id.meaning=decl;
					}
				}
				else decl.mergedInto=m;
				auto variable=new Identifier(m.name.id);
				variable.meaning=decl;
				variable.constLookup=false;
				analyzed(variable,type,b.loc);
				Expression.CopyArgs cargs={preserveMeanings: true};
				auto converted=analyzed(new TypeAnnotationExp(value,type.copy(cargs),TypeAnnotationType.annotation),type,b.loc);
				auto k=c[4]?b.s.countUntil!(s=>s is c[4]):b.s.length;
				b.s=b.s[0..k]~analyzed(new DefineExp(variable,converted),unit,b.loc)~b.s[k..$];
			}
		}
	}
	Id[] names(){ return renamed.map!(r=>r[0].name.id).array; } // (that it gives to versions)
	void restore(){
		foreach_reverse(b;blocks) b[0].s=b[1];
		foreach_reverse(r;renamed) r[0].name=r[1];
		foreach_reverse(w;writtenBack) w[0].meaning=w[1];
		foreach_reverse(o;splits) o[0].splitFrom=o[1];
		splits=null;
		writtenBack=null;
		blocks=null;
		renamed=null;
	}
}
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
	private static Expression.CopyArgs analyzedCopies(){ // (copies of analyzed code that keep the scopes of its blocks, whose variables the reversal recomputes)
		Expression.CopyArgs r={preserveSemantic: true};
		r.mapScope=(Scope s)=>s;
		return r;
	}
	bool found; // (whether there are such statements)
	private Q!(CompoundExp,Expression[])[] blocks; // (the nested blocks with their own statements)
	private SetX!Expression quantumBranches; // (the branches of conditionals with quantum conditions: the variables that they assign can be quantum after them)
	private bool becomesQuantum(AssignExp ae,CompoundExp branch){ // (whether the branch of a conditional with a quantum condition assigns to a variable that is quantum after the conditional, e.g., `a=0` for `a:!𝔹`, but not `n=0` for `n:!ℕ`, which is not available after it)
		import ast.semantic_:typeForDecl;
		if(branch !in quantumBranches||!branch.blscope_) return false;
		bool merged(Declaration decl){
			if(!decl||!decl.name) return false;
			foreach(d;branch.blscope_.mergedVars) if(d.name&&d.name.id==decl.name.id&&d.mergedInto){
				auto type=typeForDecl(d.mergedInto);
				if(type&&!type.isClassical()) return true;
			}
			return false;
		}
		return ae.replacements.any!(r=>merged(r.new_));
	}
	bool lengths; // (of a function: the reversal does not have the witnesses that its definitions declare, see `withLength`)
	private static SetX!Declaration knownLengths; // (the witnesses that the reversal defines at its start, so that types can mention them)
	private CompoundExp root;
	void process(CompoundExp e){
		root=e;
		nested(e);
		if(!found) blocks=null;
	}
	private SetX!CompoundExp values; // (the branches of conditional expressions)
	private void nested(Expression e,bool isStatement=false){
		if(!e||cast(FunctionDef)e||cast(LambdaExp)e) return;
		auto ce=cast(CompoundExp)e;
		if(!ce){
			auto ite=cast(IteExp)e;
			if(ite) foreach(b;only(ite.then,ite.othw)) if(b){
				if(ite.cond.type&&!ite.cond.type.isClassical()) quantumBranches.insert(b);
				if(!isStatement&&b.s.length==1) values.insert(b);
			}
			if(auto le=cast(LetExp)e){ nested(le.s); nested(le.e); }
			else if(auto we=cast(WithExp)e){ // (the reversal runs the transformation again, and the analysis derives its inverse)
				auto lostBefore=lostWitnesses;
				scope(exit) lostWitnesses=lostBefore;
				if(!we.isIndices&&resizes(we.bdy,we.trans)) foreach(x;we.trans.s) declaredWitnesses(x,(Id w){ lostWitnesses~=w; }); // (they have other values for the reversed body)
				nested(we.bdy);
			}
			else foreach(x;e.components) nested(x,isStatement&&cast(CommaExp)e);
			if(ite&&isStatement) drops(ite);
			return;
		}
		blocks~=q(ce,ce.s); // (all of them, as `mergeCompound` moves the statements of nested blocks)
		if(ce.loweredFrom) return nested(ce.loweredFrom,true);
		foreach(i,x;ce.s) if(auto r=withoutLogic(x)){
			ce.s=ce.s[0..i]~r~ce.s[i+1..$];
			found=true;
		}
		if(ce in values){
			auto value=ce.s[0];
			nested(value);
			if(value.isSemError()||!value.type) return;
			auto result=newVariable(value); // (`let{ u:=t; r:=u&v; forget(u); } in r` for `move(t)&v`)
			Expression[] s=[definition(result,value)];
			for(size_t i=0;i<s.length;i++) while(auto r=separateOperand(s[i])) s=s[0..i]~r~s[i+1..$];
			if(s.length<=1) return;
			auto block=analyzed(new CompoundExp(s),unit,value.loc);
			ce.s=[cast(Expression)analyzed(new LetExp(block,variable(result,false)),value.type,value.loc)];
			found=true;
			return;
		}
		foreach(x;ce.s) nested(x,true);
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
		if(infersWitnesses) foreach(i,x;s) if(auto r=withKnownValue(x)){
			s[i]=r;
			changed=true;
		}
		auto own=ce.blscope_||ce is root; // (the statements of another block belong to the one around it, whose later ones can read the witness as well)
		if(lengths&&own) for(size_t i=0;i<s.length;i++) if(auto r=withLength(s,i)){
			i+=r.length-s.length;
			s=r;
			changed=true;
		}
		for(size_t i=0;i<s.length;i++) if(auto ae=cast(AssignExp)s[i]) if(auto r=assigned(ae,becomesQuantum(ae,ce))){
			s=s[0..i]~r~s[i+1..$];
			changed=true;
			i+=r.length-1;
		}
		for(size_t i=0;i<s.length;i++) if(auto call=cast(CallExp)s[i]) if(call.type&&!call.isSemError()&&!isUnit(call.type)&&!isEmpty(call.type)){ // (a call whose result is discarded, e.g., `r:=X(t); forget(r);` for `X(t);`)
			auto decl=newVariable(call);
			s=s[0..i]~definition(decl,call)~makeForget(variable(decl,false),null,call.loc)~s[i+1..$];
			changed=true;
			i++;
		}
		for(size_t i=0;i<s.length;i++) while(auto r=separateOperand(s[i])){ // (one part after the other, also of the new statements)
			s=s[0..i]~r~s[i+1..$];
			changed=true;
		}
		if(lengths&&own) for(size_t i=0;i<s.length;i++) if(auto r=withLength(s,i)){ // (also for the arguments that the new definitions open)
			i+=r.length-s.length;
			s=r;
			changed=true;
		}
		for(size_t i=0;i<s.length;i++) if(auto ite=cast(IteExp)s[i]) if(auto r=separateCondition(ite)){
			s=s[0..i]~r~s[i+1..$];
			changed=true;
			i+=r.length-1;
		}
		if(!changed) return;
		found=true;
		ce.s=s;
	}
	private static bool replacesComponents(Expression cond,Id name,Expression[] statements){ // (statements replace a component of a variable that the condition reads, e.g., `a[0]` for `if a[0] { a[0]=0; }`, whose lowering takes the component and puts it back, but not `if a[0] { a[1]=0; }`)
		static Expression[] indices(Expression e){ // (the indices of a component or a slice, the outermost one first)
			e=unwrap(e);
			if(auto sl=cast(SliceExp)e) return indices(sl.e)~sl;
			if(auto idx=cast(IndexExp)e) return indices(idx.e)~idx.a;
			return null;
		}
		static bool overlap(Expression[] a,Expression[] b){ // (components that are only known to be able to overlap are different ones, otherwise the type checker rejects the statement)
			static bool known(Expression x,Expression y){
				if(x==y) return true;
				auto sx=cast(SliceExp)x,sy=cast(SliceExp)y;
				if(!sx&&!sy) return false;
				auto xl=(sx?sx.l:x).asIntegerConstant(),xr=(sx?sx.r:x).asIntegerConstant(),yl=(sy?sy.l:y).asIntegerConstant(),yr=(sy?sy.r:y).asIntegerConstant();
				if(!xl||!xr||!yl||!yr) return false;
				return xl.get()<yr.get()+(sy?0:1)&&yl.get()<xr.get()+(sx?0:1);
			}
			return iota(min(a.length,b.length)).all!(k=>known(a[k],b[k]));
		}
		Expression[][] read; // (the components that the condition reads, or no indices for all of them)
		void reads(Expression e){
			if(!e) return;
			auto x=unwrap(e);
			if(auto id=cast(Identifier)x){ if(nameOf(id)==name) read~=(Expression[]).init; return; }
			auto id=getIdFromComponent(e);
			if(id&&nameOf(id)==name) read~=indices(e);
			if(auto idx=cast(IndexExp)x){ if(!id) reads(idx.e); reads(idx.a); }
			else if(auto sl=cast(SliceExp)x){ if(!id) reads(sl.e); reads(sl.l); reads(sl.r); }
			else foreach(c;x.components) reads(c);
		}
		reads(cond);
		foreach(s;statements) foreach(x;s.subexpressions) if(auto we=cast(WithExp)x) if(we.itrans)
			foreach(y;we.trans.subexpressions) if(auto de=cast(DefineExp)y){
				auto e=unwrap(de.e2);
				if(!cast(IndexExp)e&&!cast(SliceExp)e||!e.byRef) continue;
				auto id=getIdFromComponent(e);
				if(id&&nameOf(id)==name&&definedNames(de).any!(n=>usesUp(n,[cast(Expression)we.bdy]))&&read.any!(r=>overlap(r,indices(e)))) return true;
			}
		return false;
	}
	private static Expression withKnownValue(Expression s){ // (the definition of a classical variable from a quantum value that the reversal does not have at its start with the known value instead, e.g., `n:=m;` for `n:=size(t);` with `t:uint[m]`, or `null`)
		auto de=cast(DefineExp)s;
		if(!de||!de.e2.type||!de.e2.type.isClassical()||!de.e2.isSemCompleted()||de.witnesses.length||isClassicalExp(de.e2)) return null;
		auto value=de.e2.eval();
		if(value is de.e2||!value.type||!isSubtype(value.type,de.e2.type)||!isClassicalExp(value)) return null;
		return analyzed(new DefineExp(de.e1,value),unit,de.loc);
	}
	private static Expression[] withWitnessValues(Expression[] s,size_t i){ // (with definitions of the witnesses of the value of an array or a union type that the definition `s[i]` opens, from another evaluation of the value, where later definitions of classical variables, which the reversal computes first, read them, e.g., `n₍₀₎:=(λ[m:!ℕ](const u:𝔹^m)⇒m)(f(x));` for `t:=f(x); n:=n₍₀₎;` with `f(x):𝔹[]`)
		import ast.semantic_:makeLambda,makeLambdaBody;
		auto de=cast(DefineExp)s[i];
		if(!de||!de.witnesses.length||!de.opened.length||!de.e2.type||de.e2.type.isClassical()) return null;
		auto loc=de.loc;
		static bool mentions(Expression e,Declaration d){ return e.subexpressions.any!((x){ auto id=cast(Identifier)x; return id&&id.meaning is d; }); }
		static bool defines(Expression s,Declaration d){
			auto de=cast(DefineExp)s;
			auto id=de?cast(Identifier)unwrap(de.e1):null;
			return id&&id.meaning is d;
		}
		bool read(VarDecl w){
			if(s.any!(x=>defines(x,w))) return false;
			foreach(x;s[i+1..$]) foreach(y;x.subexpressions) if(auto next=cast(DefineExp)y) if(next.e2.type&&next.e2.type.isClassical()&&mentions(next.e2,w)) return true;
			return false;
		}
		static bool consumes(Expression x){
			auto id=cast(Identifier)x;
			return id&&id.type&&!id.type.isClassical()&&!cast(FunctionDef)id.meaning&&!id.constLookup&&!id.implicitDup;
		}
		auto witnesses=de.witnesses.filter!read.array;
		if(!witnesses.length||de.e2.getAnnotation()<Annotation.qfree||de.e2.subexpressions.any!consumes) return null;
		Parameter[] binders;
		Id[] names;
		Expression type=de.opened[0];
		foreach(w;de.witnesses){
			auto ut=cast(UnionTy)type;
			auto at=cast(ArrayTy)type;
			if(!ut&&!at) return null;
			auto name=ut&&ut.name?ut.name:freshName();
			if(names.canFind(name)) return null;
			names~=name;
			binders~=mk!Parameter(loc,true,mk!Identifier(loc,name),ut?ut.dom.copy():ℕt(true));
			if(ut) type=ut.cod;
			else type=mk!PowExp(loc,at.next.copy(),mk!Identifier(loc,name));
		}
		Expression[] r;
		foreach(w;witnesses){
			auto value=mk!Parameter(loc,true,mk!Identifier(loc,freshName()),type.copy());
			auto inner=makeLambda([value],false,false,Annotation.qfree,makeLambdaBody(mk!Identifier(loc,names[de.witnesses.countUntil!(x=>x is w)]),loc),loc);
			auto outer=makeLambda(binders.map!(b=>b.copy()).array,binders.length>1,true,Annotation.qfree,makeLambdaBody(inner,loc),loc);
			auto cargs=analyzedCopies;
			cargs.mapExp=(Expression x,ref Expression.CopyArgs _)=>cast(UnionTy)x||cast(ProductTy)x?x:null;
			auto arg=de.e2.copy(cargs);
			arg.setConstLookup(true);
			auto call=analyzed(new CallExp(analyzed(outer,funTy([true],arg.type,w.vtype,false,false,Annotation.qfree,true),loc),arg,false,false),w.vtype,loc);
			auto id=new Identifier(w.getId);
			id.meaning=w;
			id.constLookup=false;
			r~=analyzed(new DefineExp(analyzed(id,w.vtype,loc),call),unit,loc);
			knownLengths.insert(w);
		}
		return s[0..i]~r~s[i..$];
	}
	private static Expression[] withLength(Expression[] s,size_t i){ // (with a definition of the length of a quantum array, the witness that the definition `s[i]` declares, if later statements read it, e.g., `n₍₀₎:=1; x:=[dup(y)]:𝔹[]; for i in 0..n₍₀₎ { x[i]:=H(x[i]); }` for `x:=[dup(y)]:𝔹[]; for i in 0..x.length { x[i]:=H(x[i]); }`, or if the length is not known, with a forget from which the reversal computes it once it has the array, e.g., `x:=g(k); for i in 0..n₍₀₎ { … } forget(n₍₀₎=x.length); return x;`; otherwise, `null`)
		if(infersWitnesses) if(auto r=withWitnessValues(s,i)) return r;
		import ast.semantic_:linearSolution,typeForDecl;
		auto de=cast(DefineExp)s[i];
		if(!de||de.witnesses.length!=1||!de.opened.length||!cast(ArrayTy)de.opened[0]||de.opened[0].isClassical()) return null;
		auto witness=de.witnesses[0],loc=de.loc;
		bool defines(Expression e){ auto id=e?cast(Identifier)unwrap(e):null; return id&&id.meaning is witness; }
		if(s.any!(x=>cast(DefineExp)x&&defines((cast(DefineExp)x).e1)||cast(ForgetExp)x&&(cast(ForgetExp)x).val&&defines((cast(ForgetExp)x).var))) return null; // (for a nested block already)
		static bool mentions(Expression e,Declaration d){ return e.subexpressions.any!((x){ auto id=cast(Identifier)x; return id&&id.meaning is d; }); }
		bool typeMentions(Expression type){ return type&&type.freeIdentifiers.any!(id=>id.meaning is witness); }
		bool inQuantumBranch(Expression e){ // (the reversals of the branches define an array of this length, whose types must be the same)
			foreach(x;e.subexpressions){
				auto ite=cast(IteExp)x;
				if(!ite||!ite.cond.type||ite.cond.type.isClassical()) continue;
				foreach(b;only(ite.then,ite.othw)) if(b) foreach(y;b.subexpressions){
					if(auto id=cast(Identifier)y) if(typeMentions(id.type)) return true;
					if(auto ce=cast(CompoundExp)y) if(ce.blscope_) if(chain(ce.blscope_.forgottenVarsOnEntry,ce.blscope_.forgottenVars).any!(d=>typeMentions(typeForDecl(d)))) return true;
				}
			}
			return false;
		}
		if(!s[i+1..$].any!(x=>mentions(x,witness)||inQuantumBranch(x))) return null;
		Expression variable(){
			auto id=new Identifier(witness.getId);
			id.meaning=witness;
			id.constLookup=false;
			return analyzed(id,ℕt(true),loc);
		}
		Expression copiedLength(Expression e){ // (of a copy of an array variable or of a component, e.g., `p[0].length` for `dup(p[0])`)
			import ast.semantic_:isPreludeSymbol;
			static bool isPath(Expression e){
				if(auto idx=cast(IndexExp)e) return isPath(idx.e);
				return !!cast(Identifier)e;
			}
			auto ce=cast(CallExp)e;
			auto sq=ce?cast(CallExp)ce.e:null;
			auto array=e.implicitDup?e:sq&&sq.isSquare&&isPreludeSymbol(cast(Identifier)sq.e)=="dup"?ce.arg:null;
			if(!array||!isPath(array)||!cast(ArrayTy)array.type) return null;
			auto cargs=analyzedCopies;
			array=array.copy(cargs);
			array.implicitDup=false;
			array.setConstLookup(true);
			return analyzed(new FieldExp(array,new Identifier("length")),ℕt(true),loc);
		}
		auto known=knownLength(de.e2,false);
		if(!known) known=copiedLength(de.e2);
		if(auto length=known) if(length.freeIdentifiers.all!(id=>id.meaning&&!(lostWitness(id.meaning)&&id.meaning !in knownLengths))){ // (not in terms of a length that the reversal infers again)
			auto cargs=analyzedCopies;
			auto value=analyzed(new TypeAnnotationExp(length.copy(cargs),ℕt(true),TypeAnnotationType.annotation),ℕt(true),loc);
			knownLengths.insert(witness);
			return s[0..i]~analyzed(new DefineExp(variable(),value),unit,loc)~s[i..$];
		}
		Expression valueFrom(Expression array,VectorTy vt){ // (from the length of a vector of type `vt`)
			auto length=analyzed(new FieldExp(array,new Identifier("length")),ℕt(true),loc);
			auto decl=newVariable(length); // (the solution is in terms of a variable: the type of the array would simplify it to the witness again, e.g., `x.length sub 1` for `x:𝔹^(n₍₁₎+1)`)
			auto value=linearSolution(vt.num,witness.getId,PreparedStatements.variable(decl,true));
			if(!value) return null;
			auto cargs=analyzedCopies;
			cargs.mapExp=(Expression x,ref Expression.CopyArgs _){ auto id=cast(Identifier)x; return id&&id.meaning is decl?length:null; };
			return value.copy(cargs);
		}
		Expression valueOf(Identifier id){
			auto vt=cast(VectorTy)id.type;
			if(!vt||!mentions(vt.num,witness)) return null;
			auto cargs=analyzedCopies;
			auto array=id.copy(cargs);
			array.setConstLookup(true);
			return valueFrom(array,vt);
		}
		static Expression withoutWitness(Expression e,Declaration d){ // (a forget without the witness, e.g., at its last use, or `null` if it forgets nothing else)
			auto fe=cast(ForgetExp)e;
			auto rest=forgottenVariables(fe).filter!((v){ auto id=cast(Identifier)unwrap(v); return !id||id.meaning !is d; }).array;
			if(!rest.length) return null;
			if(rest.length==1) return makeForget(rest[0],null,fe.loc);
			return makeForget(analyzed(new TupleExp(rest),tupleTy(rest.map!(v=>v.type).array),fe.loc),null,fe.loc);
		}
		static bool isOwn(Identifier id,Expression s){ return !id.meaning||isVersionOf(id.meaning,declaredWithin(s)); } // (a variable that the statement declares)
		Expression[] place(Expression[] s,size_t i,Identifier array){ // (with a forget after the last statement that mentions the witness, which the statement `s[i]` defines; `array`: a vector from which its definition computes it, in a nested block)
			foreach_reverse(k;i+1..s.length){ // (the statement that consumes the array, or that defines another one of this length)
				if(auto fe=cast(ForgetExp)s[k]) if(!fe.val&&forgottenVariables(fe).any!(v=>cast(Identifier)unwrap(v)&&(cast(Identifier)unwrap(v)).meaning is witness)){ // (it is forgotten with its value instead)
					auto rest=withoutWitness(fe,witness);
					return place(s[0..k]~(rest?[rest]:[])~s[k+1..$],i,array);
				}
				if(auto next=cast(DefineExp)s[k]) foreach(id;definedIdentifiers(next)) if(auto value=valueOf(id)) return s[0..k+1]~makeForget(variable(),value,loc)~s[k+1..$];
				if(auto ret=cast(ReturnExp)s[k]) if(mentions(ret.e,witness)) if(auto vt=cast(VectorTy)ret.e.type) if(mentions(vt.num,witness)){ // (e.g., `return f[n₍₁₎](u);`)
					auto decl=newVariable(ret.e);
					if(auto value=valueFrom(PreparedStatements.variable(decl,true),vt)){
						auto r=analyzed(new ReturnExp(PreparedStatements.variable(decl,false)),ret.type,ret.loc);
						r.expected=ret.expected;
						r.forgottenVars=ret.forgottenVars;
						return s[0..k]~definition(decl,ret.e)~makeForget(variable(),value,loc)~r~s[k+1..$];
					}
				}
				auto mentioned=mentions(s[k],witness);
				Expression value=null;
				Identifier from=null;
				foreach(x;s[k].subexpressions) if(auto id=cast(Identifier)x) if(auto vt=cast(VectorTy)id.type) if(mentions(vt.num,witness)&&!isOwn(id,s[k])){
					value=valueOf(id);
					from=id;
					break;
				}
				if(!mentioned){
					if(from) return value?s[0..k]~makeForget(variable(),value,loc)~s[k..$]:null;
					continue;
				}
				auto ite=cast(IteExp)s[k];
				auto nested=ite&&ite.cond.type&&ite.cond.type.isClassical()&&!mentions(ite.cond,witness);
				Identifier available(size_t end){ // (a vector from which the witness can be computed after `s[0..end]`)
					static bool resized(Id name,Expression[] statements){ // (by the body of a `with` statement, e.g., `x` by `with { x:=g(x); } do { x~=[0:𝔹]; }`)
						foreach(t;statements) foreach(x;t.subexpressions) if(auto we=cast(WithExp)x){
							SetX!Id names;
							resizedNames(we,names);
							if(name in names) return true;
						}
						return false;
					}
					Identifier kept(Identifier[] ids,Expression[] later){
						foreach(id;ids) if(!usesUp(nameOf(id),later)&&!resized(nameOf(id),later)&&valueOf(id)) return id;
						return null;
					}
					foreach_reverse(j;i..end){
						Identifier id=null;
						if(auto d=cast(DefineExp)s[j]) id=kept(definedIdentifiers(d),s[j+1..end]);
						else if(auto we=cast(WithExp)s[j]) if(we.itrans) id=kept(lastDefined(we.itrans),s[j+1..end]); // (the inverse defines the variables with the new lengths)
						if(id) return id;
					}
					return array?kept([array],s[0..end]):null;
				}
				if(auto id=available(k+1)) return s[0..k+1]~makeForget(variable(),valueOf(id),loc)~s[k+1..$];
				if(nested){ // (the branches change the lengths, e.g., `if c{ y:=f[n₍₁₎](y); }else{ y~=[0:𝔹]; }`: those that mention the witness compute it again)
					auto id=available(k);
					if(!id) return null;
					Q!(CompoundExp,Expression[])[] branches;
					foreach(b;only(ite.then,ite.othw)) if(b&&mentions(b,witness)){
						auto define=analyzed(new DefineExp(variable(),valueOf(id)),unit,loc);
						auto r=place(define~b.s,0,id);
						if(!r) return null;
						branches~=q(b,r);
					}
					foreach(b;branches) b[0].s=b[1];
					return s[0..k]~makeForget(variable(),valueOf(id),loc)~s[k..$];
				}
				return value?s[0..k]~makeForget(variable(),value,loc)~s[k..$]:null;
			}
			return null;
		}
		return place(s,i,null);
		return null;
	}
	private static VarDecl newVariable(Expression value){
		auto r=new VarDecl(new Identifier(freshName()));
		r.vtype=value.type;
		r.loc=value.loc;
		return r;
	}
	private static Identifier variable(VarDecl decl,bool isConst){ // (or that a definition defines or a statement consumes)
		auto id=new Identifier(decl.name.id);
		id.meaning=decl;
		id.constLookup=isConst;
		return analyzed(id,decl.vtype,decl.loc);
	}
	private static Expression definition(VarDecl decl,Expression value){
		auto oe=cast(OpenExp)value;
		auto r=analyzed(new DefineExp(variable(decl,false),owned(oe&&oe.witnesses.length?oe.e:value)),unit,decl.loc);
		if(oe&&oe.witnesses.length){ // (it opens the value, see `ast.semantic_.openUnions`)
			r.witnesses=oe.witnesses;
			r.opened=oe.opened;
		}
		return r;
	}
	private static Expression owned(Expression e){ // (a copy of the analyzed expression `e` whose value a new variable gets: it duplicates the variables that `e` only reads)
		auto cargs=analyzedCopies;
		if(auto ite=cast(IteExp)e) if(ite.othw&&ite.then.s.length==1&&ite.othw.s.length==1){
			CompoundExp branch(CompoundExp b){
				auto r=analyzed(new CompoundExp([owned(b.s[0])]),b.type,b.loc);
				r.blscope_=b.blscope_;
				return r;
			}
			return analyzed(new IteExp(ite.cond.copy(cargs),branch(ite.then),branch(ite.othw)),ite.type,ite.loc);
		}
		auto r=e.copy(cargs);
		if(e.constLookup&&(cast(Identifier)unwrap(e)||cast(IndexExp)unwrap(e)||cast(SliceExp)unwrap(e))) r.implicitDup=true;
		r.constLookup=false;
		return r;
	}
	private static bool consumes(Expression e){ // (a quantum variable from outside)
		auto local=declaredWithin(e);
		return e.subexpressions.any!((x){
			auto id=cast(Identifier)x;
			return id&&id.meaning&&!id.constLookup&&!id.implicitDup&&!id.meaning.isToplevelDeclaration()&&id.type&&!id.type.isClassical()&&!isVersionOf(id.meaning,local);
		});
	}
	private static Expression withoutLogic(Expression s){ // (`r:=if c then dup(move(x))==1 else false;` for `r:=c&&dup(move(x))==1;` with a quantum variable `x`, whose blocks forget the variables that the right operand consumes, or `null` if there is no such operand)
		Expression operand=null;
		if(auto de=cast(DefineExp)s) operand=de.e2;
		else if(auto ae=cast(AAssignExp)s) operand=ae.e2;
		else if(auto ae=cast(AssignExp)s) operand=ae.e2;
		else if(auto ite=cast(IteExp)s) operand=ite.cond;
		else if(auto ret=cast(ReturnExp)s) operand=ret.e;
		else if(!cast(CompoundExp)s&&!cast(ForExp)s&&!cast(WhileExp)s&&!cast(RepeatExp)s&&!cast(DoWhileExp)s&&!cast(WithExp)s&&!cast(FunctionDef)s&&!cast(ForgetExp)s) operand=s;
		if(!operand||s.isSemError()) return null;
		bool replaced(Expression e){ // (within the values that the statement computes, not within nested blocks)
			if(!e||cast(CompoundExp)e||cast(LambdaExp)e||cast(FunctionDef)e) return false;
			if(auto le=cast(ALogicExp)e) if(le.blscope_&&le.forgetScope&&consumes(le.e2)) return true;
			return e.components.any!(c=>replaced(c));
		}
		if(!replaced(operand)) return null;
		auto cargs=analyzedCopies;
		Expression replacement(Expression x,ref Expression.CopyArgs _){
			if(cast(CompoundExp)x||cast(LambdaExp)x) return x;
			auto le=cast(ALogicExp)x;
			if(!le||!le.blscope_||!le.forgetScope||!consumes(le.e2)) return null;
			auto isOr=!!cast(OrElseExp)le;
			auto literal=LiteralExp.makeBoolean(isOr);
			literal.loc=le.loc;
			auto skipped=analyzed(new CompoundExp([cast(Expression)literal]),literal.type,le.loc);
			skipped.blscope_=le.forgetScope;
			auto evaluated=analyzed(new CompoundExp([owned(le.e2.copy(cargs))]),le.e2.type,le.e2.loc);
			evaluated.blscope_=le.blscope_;
			auto cond=le.e1.copy(cargs);
			auto r=analyzed(isOr?new IteExp(cond,skipped,evaluated):new IteExp(cond,evaluated,skipped),le.type,le.loc);
			r.constLookup=le.constLookup;
			return r;
		}
		cargs.mapExp=&replacement;
		auto noperand=operand.copy(cargs);
		if(operand is s) return noperand;
		if(auto ite=cast(IteExp)s){
			auto r=analyzed(new IteExp(noperand,ite.then,ite.othw),ite.type,ite.loc);
			r.constLookup=ite.constLookup;
			return r;
		}
		auto rargs=analyzedCopies;
		rargs.mapExp=(Expression x,ref Expression.CopyArgs _)=>x is operand?noperand:null;
		auto r=s.copy(rargs);
		if(auto ret=cast(ReturnExp)s) (cast(ReturnExp)r).forgottenVars=ret.forgottenVars;
		return r;
	}
	private static Expression[] separateOperand(Expression s){ // (`c:=X(t); if c { … } forget(c);` for `if X(t) { … }` with a quantum variable `t` that the condition consumes, `u:=t; y⊕=u&v; forget(u);` for `y⊕=move(t)&v;`, where the analysis moves `t` in a `let` expression, `r:=X(t)&v; (a,b):=(r,w);` for `(a,b):=(X(t)&v,w);`, or `null` if there is no such part: the reversal recomputes its value before the statement)
		Expression root=null;
		if(auto de=cast(DefineExp)s) root=de.e2;
		else if(auto ae=cast(AAssignExp)s) root=ae.e2;
		else if(auto ite=cast(IteExp)s) root=ite.cond;
		else if(auto ret=cast(ReturnExp)s) root=ret.e;
		else if(cast(CallExp)s) root=s;
		if(!root||s.isSemError()) return null;
		Expression part=null; // (the first one that is not evaluated conditionally)
		Expression component=null; // (the innermost value around it that the statement puts into its result or that a call consumes)
		Expression[] earlier; // (such values that are evaluated before it)
		bool find(Expression e,bool isConst,Expression around){ // (`isConst`: the statement only reads the value of `e`)
			if(!e) return false;
			if(!isConst) around=e;
			auto before=earlier.length;
			bool nested(){
				if(cast(LambdaExp)e||cast(FunctionDef)e||cast(VectorForExp)e) return false;
				if(cast(AndThenExp)e||cast(OrElseExp)e) return find((cast(ALogicExp)e).e1,true,around);
				if(isConst&&!cast(Identifier)unwrap(e)&&!cast(IndexExp)unwrap(e)&&!cast(SliceExp)unwrap(e)&&e.type&&!e.type.isClassical()&&consumes(e)){
					if(!hasOnlyQfreeCalls(e)) return false;
					part=e;
					component=around;
					return true;
				}
				if(cast(LetExp)e) return false;
				if(auto oe=cast(OpenExp)e) if(!isConst&&e !is root&&oe.declares&&oe.witnesses.length&&oe.type&&!oe.type.isClassical()){ // (an array that a call consumes as a vector, whose length the call mentions, e.g., `u:=y; z:=f[n₍₁₎](u);` for `z:=f(y);`)
					auto before=earlier.length;
					if(find(oe.e,false,around)) return true;
					earlier=earlier[0..before];
					part=component=e;
					return true;
				}
				if(auto ite=cast(IteExp)e) return find(ite.cond,true,around);
				if(auto ce=cast(CallExp)e){
					auto ft=ce.isSquare?null:cast(FunTy)ce.e.type;
					if(!ft) return false;
					auto tpl=ft.isTuple?cast(TupleExp)ce.arg:null;
					if(!tpl) return find(ce.arg,!ft.isTuple&&ft.nargs==1&&ft.isConst[0],around);
					return tpl.length==ft.nargs&&iota(tpl.length).any!(i=>find(tpl.e[i],ft.isConst[i],around));
				}
				bool same=cast(TypeAnnotationExp)e||cast(TupleExp)e||cast(VectorExp)e||cast(CatExp)e;
				return e.components.any!(c=>find(c,!same||isConst,around));
			}
			if(nested()) return true;
			if(!isConst&&(cast(CallExp)e||earlier.length==before)) earlier=earlier[0..before]~e;
			return false;
		}
		if(!find(root,cast(IteExp)s||cast(AAssignExp)s&&!cast(CatAssignExp)s,null)) return null;
		auto cargs=analyzedCopies;
		Expression with_(Expression[] parts,Expression[] values){ // (the statement with these values instead of the parts)
			auto rargs=analyzedCopies;
			rargs.mapExp=(Expression x,ref Expression.CopyArgs _){
				foreach(i,y;parts) if(x is y) return values[i];
				return null;
			};
			void argumentsOpened(Expression e){ // (a new definition opens an argument of a call: copies of the call keep the arguments that mention its witness, see `CallExp.argumentsFirst`)
				import ast.semantic_:readsOpenedWitnesses;
				foreach(x;e.subexpressions) if(auto ce=cast(CallExp)x) if(ce.argumentsFirst) ce.argumentsFirst=readsOpenedWitnesses(ce.e,ce.arg);
			}
			if(auto ite=cast(IteExp)s){
				auto cond=ite.cond is part?values[0]:ite.cond.copy(rargs);
				argumentsOpened(cond);
				return analyzed(new IteExp(cond,ite.then,ite.othw),ite.type,ite.loc);
			}
			auto r=s.copy(rargs);
			argumentsOpened(r);
			if(auto ret=cast(ReturnExp)s) (cast(ReturnExp)r).forgottenVars=ret.forgottenVars;
			return r;
		}
		if(component&&(component !is root||cast(ReturnExp)s)){
			SetX!Id consumed;
			foreach(x;component.subexpressions) if(auto id=cast(Identifier)x) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&!id.constLookup&&!id.implicitDup) consumed.insert(nameOf(id));
			auto parts=earlier.filter!(e=>e.subexpressions.any!(x=>cast(Identifier)x&&nameOf(cast(Identifier)x) in consumed)).array~component;
			auto decls=parts.map!newVariable.array;
			return iota(parts.length).map!(i=>definition(decls[i],parts[i])).array~with_(parts,decls.map!(d=>cast(Expression)variable(d,false)).array);
		}
		auto le=cast(LetExp)part;
		if(le&&le.s.blscope_) return le.s.s~with_([part],[le.e])~uncomputationOf(le.s.exitUncomputation,le.s.blscope_.forgottenVars,le.s.loc);
		auto decl=newVariable(part);
		return [definition(decl,part),with_([part],[cast(Expression)variable(decl,true)]),makeForget(variable(decl,false),null,part.loc)];
	}
	private static Expression[] separateCondition(IteExp ite){ // (`c:=a; if c { forget(a); a:=0; } forget(c);` for `if a { forget(a); a:=0; }` with a quantum variable `a`, or `null` if no branch changes a variable of the condition: the reversal recomputes the value of the condition before the statement)
		if(ite.isSemError()||!ite.cond.type||ite.cond.type.isClassical()||!hasOnlyQfreeCalls(ite.cond)) return null;
		auto branches=only(ite.then,ite.othw).filter!(b=>!!b).map!(b=>cast(Expression)b).array;
		Id[] names;
		auto local=declaredWithin(ite.cond); // (those of `let` expressions in it)
		foreach(x;ite.cond.subexpressions){
			if(cast(FunctionDef)x||cast(LambdaExp)x) return null;
			if(auto id=cast(Identifier)x) if(id.meaning&&!id.meaning.isToplevelDeclaration()&&id.type&&!id.type.isClassical()&&!isVersionOf(id.meaning,local)) names~=nameOf(id);
		}
		if(!names.any!(n=>usesUp(n,branches)||replacesComponents(ite.cond,n,branches))) return null;
		auto name=freshName(),loc=ite.cond.loc;
		auto decl=new VarDecl(new Identifier(name));
		decl.vtype=ite.cond.type;
		decl.loc=loc;
		Identifier variable(bool isConst){
			auto id=new Identifier(name);
			id.meaning=decl;
			id.constLookup=isConst;
			return analyzed(id,decl.vtype,loc);
		}
		auto cargs=analyzedCopies;
		auto value=ite.cond.copy(cargs);
		value.constLookup=false;
		if(cast(Identifier)unwrap(value)||cast(IndexExp)unwrap(value)) value.implicitDup=true;
		auto r=analyzed(new IteExp(variable(true),ite.then,ite.othw),ite.type,ite.loc);
		return [cast(Expression)analyzed(new DefineExp(variable(false),value),unit,loc),r,makeForget(variable(false),null,loc)];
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
	private static Expression[] assigned(AssignExp ae,bool quantum){ // (an assignment to quantum variables as a definition after forgets of the versions that it replaces, e.g., `forget(a); a:=0;` for `a=0`, or `t:=a⊕1; forget(a); a:=move(t);` for `a=a⊕1`, or `null`: the reversal recomputes these versions)
		if(ae.isSemError()||!ae.e2.type||ae.witnesses.length) return null;
		Identifier[] vars;
		static bool variables(Expression e,ref Identifier[] vars){
			if(auto id=cast(Identifier)e){ vars~=id; return id.meaning&&id.type; }
			if(auto tpl=cast(TupleExp)e) return tpl.e.all!(x=>variables(x,vars));
			return false;
		}
		if(!variables(ae.e1,vars)||!quantum&&ae.e2.type.isClassical()&&vars.all!(v=>v.type.isClassical())) return null;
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
		auto cargs=analyzedCopies;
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
			else if(cast(NSubExp)be) update=new NSubAssignExp(ae.e1,be.e2);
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
		auto withBlocks=cast(AssertExp)s||cast(IteExp)s||cast(CompoundExp)s||cast(WithExp)s||cast(ForExp)s||cast(DoWhileExp)s||cast(RepeatExp)s; // (statements with blocks abort in the reversals of their blocks)
		auto endless=!!cast(WhileExp)s; // (e.g., `while true { x:=X(x); }`)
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
			if(cast(CallExp)s||endless) statements[i]=abort(); // (as above)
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
			Id[] becomeQuantum; // (classical variables of the block that a statement turns into quantum ones, e.g., `r` for `r:=[]; for i in 0..n{ r~=[H(dup(xs[i]))]; }`, where `VersionNames` does not separate the versions: its reversal turns them back)
			SetX!Id nowQuantum; // (only the statement after which they are quantum changes them, not the later ones that read them, e.g., the condition of an `if` statement)
			foreach(j,s;statements){
				auto names=definedNames(s);
				scope(exit){
					foreach(n;names) nowQuantum.insert(n); // (e.g., for `b:=b~vector(k,0:𝔹);`)
					foreach(n;classicalEscapingNames(s)) nowQuantum.remove(n);
				}
				void quantum(Id n){
					if(n in nowQuantum||names.canFind(n)||!statements[0..j].any!(t=>classicalEscapingNames(t).canFind(n))||!availableAfter(s,n)) return;
					nowQuantum.insert(n);
					if(!changed[j].canFind(n)) changed[j]~=n;
					if(!becomeQuantum.canFind(n)) becomeQuantum~=n;
				}
				foreach(x;s.subexpressions){
					if(auto id=cast(Identifier)x){ if(id.type&&!id.type.isClassical()) quantum(nameOf(id)); }
					else if(auto ae=cast(AAssignExp)x) foreach(r;ae.replacements) if(r.new_&&r.new_.name) if(auto type=typeForDecl(r.new_)) if(!type.isClassical()) quantum(r.new_.name.id);
				}
			}
		}else enum Id[] becomeQuantum=[];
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
					foreach(n;chain(again,classicalDefined[j])) if(!singles.canFind(n)&&availableAfter(s,n)&&!lossy[j].canFind(n)&&!unsupported[j].canFind(n)&&(again.canFind(n)||!movedIntoItself(s,n))){ // (also where it moves the variable into itself after an assignment, e.g., `v` for `with { … } do { v=5; for i in 0..2 { v:=v; … } }`)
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
			if(witnesses.any!(w=>mentionedAfter.canFind(w))) continue; // (e.g., in `return rotX(ks.length,q);` after `ks:=[1,2]:!ℕ[];`)
			dead[i]=iota(i+1,statements.length).all!(j=>dead[j]||noop(statements[j])||!names.any!(n=>availableAfter(s,n)&&mentionsOf[j].canFind(n))&&!witnesses.any!(w=>mentionsOf[j].canFind(w))); // (not the mentions of a version that a later statement defines again, e.g., `v` for `if c { v+=1; forget(v); v:=2; } else { forget(v); }` before `v:=3; xs[v]:=X(xs[v]);`)
		}
		static if(language==silq) foreach(i,s;statements) if(cast(FunctionDef)s&&functions[i].any!(n=>given.canFind(n))&&!((cast(FunctionDef)s).ftype&&(cast(FunctionDef)s).ftype.captureAnnotation>CaptureAnnotation.const_)) dead[i]=true; // (the reversal of the enclosing block has recomputed its definition)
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
			static if(language==silq) if(iota(i+1,statements.length).any!(j=>!dead[j]&&changed[i].any!(n=>valuesMention(statements[j],n)))) continue;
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
		static if(language==silq){
			Id[] excluded; // (and variables without information that a statement with quantum operations consumes and defines again, e.g., `r` for `r:=[]; if c{ r:=r~[H(q)]; }else{ r:=r~[q]; }`: its reversal defines the versions before it)
			foreach(j,s;statements) if(!dead[j]&&classifyStatement(s)!=ComputationClass.classical) foreach(x;s.subexpressions)
				if(auto id=cast(Identifier)x) if(id.type&&singleValued(id.type)&&!id.constLookup&&!id.implicitDup&&!excluded.canFind(nameOf(id))&&escapingIdentifiers(s).any!(e=>nameOf(e)==nameOf(id)&&e.type&&!e.type.isClassical()))
					if(iota(j).any!(i=>!dead[i]&&classicalEscapingNames(statements[i]).canFind(nameOf(id)))) excluded~=nameOf(id);
		}else Id[] excluded; // (variables that a reversed statement which is not recomputed changes, e.g., a loop with quantum statements: the statements that define them are reversed as well)
		bool needed(Id n){ return given.canFind(n)||copied.canFind(n)||becomeQuantum.canFind(n)||middle.any!(t=>readsBesidesUpdates(t,n))||iota(statements.length).any!(j=>!dead[j]&&readsBesidesUpdates(statements[j],n)); } // (otherwise, its values do not matter, e.g., a vector whose components are updated but not read; but the reversal of an update of a copy reads the version after it, e.g., of `k` for `(y,j):=let { repeat 2 { k+=j; j*=2; } } in (x,j);`, which would fail on the version before it)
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
					bool readLater(Id[] names){ // (also in `middle`, which checks a received value for it, e.g., for `k` in `return (y,dup(xs),k);`)
						return iota(i+1,statements.length).any!(k=>!dead[k]&&!noop(statements[k])&&names.any!(n=>reads(statements[k],n)))||names.any!(n=>mentionedAfter.canFind(n)&&!defined.canFind(n));
					}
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
		foreach(e;middle) foreach(id;definedIdentifiers(e,true)) if(checked.canFind(nameOf(id))){ // (also in the values of conditional expressions, e.g., `n` in `return (if c then (x,n) else (H(x),n));`)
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
			static if(language==silq) if(auto be=cast(ABinaryExp)statements[i]) if(isOpAssignExp(be)) if(auto id=cast(Identifier)unwrap(be.e1)) if(id.type&&id.type.isClassical()&&!hasExactInverse(be)&&!makesQuantum(be)){ // (e.g., `t*=c`, which loses the value for `c=0`)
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
			auto nerrors=sc.handler.errorsHere;
			static if(language==silq) auto drops=unused[i];
			else enum Id[] drops=null;
			static if(language==silq){
				bool replaceable=recomputed[i]&&undone[i]&&onlyClassical(statements[i],true),failed; // (`failed`: the reversal is not supported, e.g., for the nested loop in `if n<9 { i:=0; while i<2 { i+=1; } n+=1; } else { assert(false); }`, but the versions before the statement can replace the ones after it, see below)
				bool deferrable=needOld&&!recomputed[i]&&blockedAt[i].length; // (a classical statement that reads variables which later statements change: an enclosing block may recompute it, see `NeedOld`, even if its reversal is not supported, e.g., of `g:=if k<3 then λ(x:𝔹)mfree⇒x else λ(x:𝔹)mfree⇒H(x);` before `for i in 0..2 { x:=g(x); k=k+i; }` in the body of a loop)
				if(replaceable||deferrable) sc.handler.attempt();
			}
			auto r=reverseStatement(statements[i],sc,unchecked,noImplicitDup,hoistClassical,defer,receivedAfter(i)~projected,aliveFor(i),null,&need,merged,drops);
			static if(language==silq) if(replaceable||deferrable){
				failed=sc.handler.failed;
				sc.handler.suppress--;
			}
			static if(language==silq) if(deferrable&&failed){
				needOld.errors~=q(blockedAt.joiner.array,statements[i].loc,redefinitionError);
				auto e=mk!ErrorExp(statements[i].loc);
				e.setSemError();
				return e;
			}
			static if(language==silq) Id[] old,lost;
			static if(language==silq) Id[] lostRead(Expression r){ // (versions before it that its classical part loses, but which its reversal reads, e.g., `v` for `with { … } do { for i in 0..2 { forget(v); v:=w+i; w+=v; } forget(v); }`, or for `if c { with { … } do { k+=1; for i in 0..2 { forget(v); v:=k+i; } forget(v); } } else { with { … } do { for i in 0..2 { forget(v); v:=dup(u); } xs[v]:=X(xs[v]); } }`)
				bool lostByPart(Id n){ return projections[i]?consumesVariable(projections[i],n)&&!availableAfter(projections[i],n):lostBy(i,n); }
				return aliveAt[i].filter!(n=>!old.canFind(n)&&!shadowed[i].canFind(n)&&lostByPart(n)&&!preserved[i].canFind!(o=>o[0]==n)&&readsBeforeDefining(r,n,true)).array;
			}
			static if(language==silq) if(replaceable&&(failed||need.vars.length||need.errors.length||lostRead(r).length)&&sc.handler.errorsHere==nerrors){ // (a classical statement whose reversal needs more than the recomputation keeps: the versions before it, which the recomputation saves, replace the ones after it, as for lossy changes)
				oldVersions[i]=changed[i].map!(n=>cast(Id[2])[n,freshName()]).array;
				auto copy=recomputation(statements[i],sc);
				consumedBy[i]=changed[i].filter!(n=>!availableAfter(copy,n,!(redefined[i].canFind(n)&&aliveAt[i].canFind(n)&&!early[i]))).array;
				auto e=new CompoundExp([]);
				e.loc=statements[i].loc;
				return e;
			}
			static if(language==silq) if(projections[i]&&!readsOld(statements[i])&&sc.handler.errorsHere==nerrors){ // (the reversal of the statement receives copies of them, see `preserved`, e.g., `v` for `with { … } do { with { … } do { for i in 0..2 { forget(v); v:=2; } v:=w+1; } xs[v]:=X(xs[v]); }`, whose reversal then reports the limitation for redefinitions instead of reading a version that it does not have)
				auto more=lostRead(r);
				if(more.length){
					preserved[i]~=more.map!(n=>cast(Id[2])[n,freshName()]).array;
					need=NeedOld.init;
					r=reverseStatement(statements[i],sc,unchecked,noImplicitDup,hoistClassical,defer,receivedAfter(i)~projected,aliveFor(i),null,&need,merged,drops);
				}
			}
			static if(language==silq) if(!recomputed[i]&&!projections[i]&&sc.handler.errorsHere==nerrors){ // (its reversal consumes versions before it that the reversals of earlier statements read, e.g., `b` for `with { … } do { with { … } do { for i in 0..3 { forget(a); a:=i+1; forget(b); b:=i*2; } } xs[a]:=X(xs[a]); }` after `xs[b]:=X(xs[b]);`: the recomputation saves copies of them, which replace them after the reversal, as for `oldVersions`)
				consumedOld[i]=aliveAt[i].filter!(n=>!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&readEarlier(i,n)&&consumesVariable(r,n)&&!availableAfter(r,n)).map!(n=>cast(Id[2])[n,freshName()]).array;
			}
			static if(language==silq) if((projections[i]||recomputed[i]&&undone[i])&&readsOld(statements[i])){ // (also a recomputed statement that is reversed in place, e.g., a loop that a conditional in it changes, for earlier statements that read the versions before it)
				auto defines=definedNames(projections[i]?projections[i]:statements[i]).filter!(n=>aliveAt[i].canFind(n)); // (not new variables, which have no version before it, e.g., `r` for `if c { y:=X(y); n+=1; n+=1; r:=n; } else { r:=n; }`)
				auto pc=chain(projections[i]?projectionChanges[i]:changed[i],defines).array;
				if(chain(need.vars,need.errors.map!(e=>e[0]).joiner).any!(n=>pc.canFind(n))||lossy[i].length||projections[i]&&changed[i].any!(n=>consumesVariable(projections[i],n)&&neededBefore(i,n))) foreach(n;pc) if(!old.canFind(n)) old~=n; // (all of them, as the reversal of the statement may need more once it recomputes some, e.g., an update that it would otherwise reverse first; also for changes that it cannot reverse in place, see `lossyChanges`, and where the projection forgets a version before it that it changes on another path and that an enclosing block or the reversal of an earlier statement reads, e.g., `v` for `if v%4==0 { with { … } do { for i in 0..2 { forget(v); v:=i; } w+=j; xs[0]:=X(xs[0]); } } else { v+=2; }` after `xs[v%4]:=X(xs[v%4]);`, where `changes` does not count the definitions again in the body of the `with` statement)
				static if(language==silq) if(projections[i]) foreach(n;aliveAt[i]) if(!old.canFind(n)&&!changed[i].canFind(n)&&!shadowed[i].canFind(n)&&consumesVariable(projections[i],n)&&(neededBefore(i,n)||readsBefore(statements[i],n))) old~=n; // (also the versions before it that the projection forgets or moves, if it defines them again only for itself, which do not count as changes, see `changedNames`, where the reversals of earlier statements or of the statement read them, e.g., `v` for `if c { xs[0]:=X(xs[0]); k+=1; } else { forget(v); v:=2; }` after `xs[v]:=X(xs[v]);`, or for `if v%4==0 { forget(v); xs[0]:=X(xs[0]); } else { with { … } do { w+=3; forget(v); v:=j; xs[v%4]:=X(xs[v%4]); } }`, whose reversal reads `v` in the condition)
				lost=lostRead(r);
				old~=lost;
				if(old.length&&sc.handler.errorsHere==nerrors) for(;;){ // (versions before the statement that the projection changes: the reversal of the statement recomputes them on copies)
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
			static if(language==silq) if(projections[i]&&!readsOld(statements[i])){ // (its reversal would read the versions that the recomputation leaves, e.g., of `k` for `with { … } do { (x,k):=let { … } in h(x,k); }`, see `ExpandedWiths`)
				auto recomputedNames=chain(definedNames(projections[i]),projectionChanges[i]).array;
				if(need.vars.any!(n=>recomputedNames.canFind(n))) sc.error(redefinitionError,statements[i].loc);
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
			static if(language==silq) r~=quantumStatementNarrowings(statements[i],statements[0..i]);
			static if(language==silq) if(!oldVersions[i].length) r~=statementNarrowings(statements[i],changed[i].filter!(n=>local.canFind(n)||outer.canFind(n)).array); // (not of a variable of an enclosing block whose version before the block its reversal does not see, e.g., `v3` for `for i in 0..3 { forget(v3); v3:=i+v1; v2+=1; }` after `v3:=1;` in the body of a `with` statement that the reversal recomputes and reverts, after which `v3` is not available, see `lostBy`: no reversal reads that version)
			return r;
		}
		Expression[] undoneFirst=iota(statements.length).retro.filter!(i=>undoFirst[i]).map!narrowed.array.joiner.array;
		Expression[] quantumStatements;
		static if(language==silq) SetX!Id dropped; // (versions that the recomputations of later statements keep, which the reversal of a statement defines again for its own variables, e.g., `v` for `with { … } do { v:=u+1; xs[v]:=X(xs[v]); forget(v); }` before `v:=2;`: the reversals of earlier statements do not see them)
		static if(language==silq) Expression[] restored(size_t i){ // (the copies of the versions before the statement, see `preserved`)
			Expression[] r;
			foreach(o;preserved[i]){
				auto loc=statements[i].loc;
				if(projections[i]&&availableAfter(projections[i],o[0])&&!losesVersion(statements[i],o[0])){ // (the projection keeps a version of its own, e.g., `v` for `with { … } do { for i in 0..2 { forget(v); v:=i; } k+=1; xs[0]:=X(xs[0]); forget(v); }` after `xs[v]:=X(xs[v]);`, see `classicalPart`)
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
				if(!consumedBy[i].canFind(o[0])&&!losesVersion(statements[i],o[0])) quantumStatements~=fe;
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
	static if(language==silq){
		auto r=middle;
		foreach_reverse(i,s;statements){
			r~=reversed(s);
			r~=quantumStatementNarrowings(s,statements[0..i]);
		}
		return r;
	}else return chain(middle,statements.retro.map!reversed).array;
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
Expression[] reverseTransformation(WithExp we,Scope sc,bool unchecked,bool noImplicitDup,scope bool delegate(Id) fromOutside,Id[] locals,Q!(Id,Expression)[] types,ref bool failed){ // (`types`: see `quantumTypes`; `failed`: the inverse is not known, as the body has errors) (the inverse of the transformation of a `with` statement; where the changes of its classical variables cannot be reversed in place, e.g., for `if x==0 { x+=1; }`, it recomputes them, as a reversed function does; `fromOutside`: the variables declared before the statement; `locals`: the classical ones of the transformation that are available after it)
	static if(language==silq){
		PreparedStatements prepared;
		scope(exit) prepared.restore();
		prepared.process(we.trans);
		VersionNames versionNames;
		scope(exit) versionNames.restore();
		if(we.trans.blscope_) versionNames.process(we.trans,we.trans.blscope_);
		if(prepared.found||versionNames.found) resolveForgets(we.trans);
		ExpandedWiths withs;
		Expression[] expanded(){
			auto consuming=ConsumingReads(we.trans.s);
			return withs.statements(we.trans.s);
		}
		expanded();
		withs.restore();
		if(withs.found){
			auto r=reverseTransformationImpl(we,we.trans.s,sc,unchecked,noImplicitDup,fromOutside,locals,types,true,versionNames.names,failed);
			if(r) return r[0];
			auto stms=expanded();
			scope(exit) withs.restore();
			r=reverseTransformationImpl(we,stms,sc,unchecked,noImplicitDup,fromOutside,locals,types,true,versionNames.names,failed);
			if(r) return r[0];
		}
		auto versions=versionNames.names;
	}else enum Id[] versions=[];
	return reverseTransformationImpl(we,we.trans.s,sc,unchecked,noImplicitDup,fromOutside,locals,types,false,versions,failed)[0];
}
static if(language==silq)
private void declaredWitnesses(Expression e,scope void delegate(Id) dg){ // (the witnesses of unions that the statement declares, also in nested statements)
	foreach(x;e.subexpressions){
		Id[] declared;
		static Id[] names(VarDecl[] witnesses,Id[] copied){ return witnesses.length?witnesses.map!(w=>w.getId).array:copied; } // (`copied`: of a statement that is not analyzed)
		if(auto de=cast(DefineExp)x) declared=names(de.witnesses,de.witnessNames);
		else if(auto ae=cast(AssignExp)x) declared=names(ae.witnesses,ae.witnessNames);
		else if(auto oe=cast(OpenExp)x){ if(oe.declares) declared=names(oe.witnesses,oe.witnessNames); } // (not those of a `const` parameter)
		else if(auto ite=cast(IteExp)x) declared=ite.mergeWitnessNames;
		foreach(w;declared) dg(w);
	}
}
static if(language==silq)
private void nestedWitnesses(Expression e,scope void delegate(Id) dg){ // (only those that the blocks of the statement declare)
	if(auto ce=cast(CompoundExp)e){
		foreach(s;ce.s) nestedWitnesses(s,dg);
		return;
	}
	foreach(c;e.components){
		if(cast(CompoundExp)c) declaredWitnesses(c,dg);
		else nestedWitnesses(c,dg);
	}
}
static if(language==silq)
private void freshWitnesses(ref Expression[] statements,bool nested=false){ // (`nested`: only those of nested blocks, e.g., for `x[0]+=2;`, as the inverse uses the others as the values that they are) (the definitions that the inverse of a transformation repeats declare other witnesses of unions than the transformation, which are still in scope, e.g., `n₍₀₎` for `b:=[0,1]:!ℕ[];`)
	import ast.looplowering:renameVariables;
	import ast.semantic_:freshWitnessName;
	MapSX!(Id,Id) names;
	void fresh(Id w){ if(w !in names) names[w]=freshWitnessName(w); }
	foreach(s;statements){
		if(nested) nestedWitnesses(s,&fresh);
		else declaredWitnesses(s,&fresh);
	}
	if(names.length) foreach(ref s;statements) s=renameVariables(s,names);
}
static if(language==silq)
struct CopiedReads{ // (as long as it exists, the reads of classical numbers and of types in classical definitions of the transformation of a `with` statement are copies if the variables are available after it and neither its later statements nor the body change what it defines: the inverse compares the values instead of defining the variables again, so that they keep their known values and the types that mention them, e.g., `n` for `with { a:=n; } do { … }` with `x:𝔹^n`)
	private Identifier[] ids;
	@disable this(this);
	this(WithExp we,Expression[] statements,Scope sc){
		bool copies(Identifier id){
			if(!id.implicitDup||id.copied||!cast(VarDecl)id.meaning||!id.type||!isTypeTy(id.type)&&!(id.type.isClassical()&&isNumericTy(id.type))) return false;
			auto current=sc.lookup(mk!Identifier(id.loc,nameOf(id)),false,true,Lookup.probing,null); // (also a capture)
			return current&&!cast(DeadDecl)current&&!current.isSemError()&&current.canonicalSource is id.meaning.canonicalSource;
		}
		auto fd=sc.getFunction();
		bool unchanged(Identifier id){ // (a capture of the function of a loop of `--remove-loops`, which the loop does not change: in the body of the loop, the inverse compares it as well)
			if(!fd||!fd.lowersLoop||!id.implicitDup||id.copied||!cast(VarDecl)id.meaning||!id.type||!id.type.isClassical()) return false;
			auto source=id.meaning.canonicalSource;
			return source.scope_&&!source.scope_.isNestedIn(fd.fscope_)&&!source.isToplevelDeclaration();
		}
		auto stms=flatten(statements);
		bool any=false;
		foreach(s;stms) if(auto de=cast(DefineExp)s) foreach(x;de.e2.subexpressions) if(auto id=cast(Identifier)x){
			if(unchanged(id)) ids~=id;
			else any|=copies(id);
		}
		scope(exit) foreach(id;ids) id.copied=true;
		if(!any) return;
		SetX!Id changed; // (after the statement)
		void writes(Expression e){ // (what a statement defines, changes or forgets, also by the inverses of its `with` statements, e.g., `a` for `with { t:=!a[0]; } do { t=0; }`)
			if(!e) return;
			if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return writes(ce.loweredFrom);
			Expression target=null;
			if(auto de=cast(DefineExp)e) target=de.e1;
			else if(auto ae=cast(AAssignExp)e) target=ae.e1;
			else if(auto fe=cast(ForgetExp)e) target=fe.var;
			else if(auto we=cast(WithExp)e) writes(we.itrans);
			if(target) foreach(id;target.freeIdentifiers) changed.insert(nameOf(id));
			foreach(c;e.components) writes(c);
		}
		writes(we.bdy);
		bool affected(Expression e){ return e.freeIdentifiers.any!(id=>nameOf(id) in changed); }
		foreach_reverse(s;stms){
			auto before=changed.dup;
			void affect(Expression e){ foreach(id;e.freeIdentifiers) before.insert(nameOf(id)); }
			auto de=cast(DefineExp)s;
			if(!de){
				if(affected(s)) affect(s);
				changed=before;
				continue;
			}
			foreach(n;definedNames(de)) before.remove(n);
			void define(Expression l,Expression r){
				auto lt=cast(TupleExp)unwrap(l),rt=cast(TupleExp)unwrap(r);
				if(lt&&rt&&lt.length==rt.length){
					foreach(i;0..lt.length) define(lt.e[i],rt.e[i]);
					return;
				}
				if(affected(l)||!r.type||!r.type.isClassical()||l.type&&!l.type.isClassical()) affect(r); // (what the body does with a quantum value can change the variables that it is computed from, e.g., a phase for `with { x:=H(n); } do { … }`)
				else foreach(x;r.subexpressions) if(auto id=cast(Identifier)x) if(copies(id)&&!unchanged(id)) ids~=id;
			}
			define(de.e1,de.e2);
			changed=before;
		}
	}
	~this(){ foreach(id;ids) id.copied=false; }
}
static if(language==silq)
private Expression[][] reverseTransformationImpl(WithExp we,Expression[] stms,Scope sc,bool unchecked,bool noImplicitDup,scope bool delegate(Id) fromOutside,Id[] locals,Q!(Id,Expression)[] types,bool attempt,Id[] versions,ref bool failed){ // (`attempt`: no result instead of errors; `versions`: the names of versions that only the statements see, see `VersionNames`)
	auto consuming=ConsumingReads(stms);
	auto copied=CopiedReads(we,stms,sc);
	static if(language==silq){
		auto lostBefore=lostWitnesses;
		scope(exit) lostWitnesses=lostBefore;
		lostWitnesses=stms.map!nestedBlockWitnesses.joiner.array;
		auto resizedBefore=resizedByBody;
		scope(exit) resizedByBody=resizedBefore;
		resizedByBody=resizes(we.bdy,we.trans);
	}
	Expression[] inverse(bool recompute,Expression[] checks=null,Id[] forgotten=null){
		auto previous=enclosingInPlace;
		scope(exit) enclosingInPlace=previous;
		if(recompute) enclosingInPlace=false;
		static if(language==silq){
			auto code=reversedCode;
			reversedCode="inverse of `with` transformation";
			scope(exit) reversedCode=code;
			auto recomputes=recomputesTransformation,within=withinTransformation;
			recomputesTransformation=recompute;
			withinTransformation=true;
			scope(exit){
				recomputesTransformation=recomputes;
				withinTransformation=within;
			}
		}
		static if(language==silq){
			auto keepsBefore=keepsValue;
			keepsValue=keptBy(stms~we.bdy.s,null,we.trans.blscope_,keepsValue);
			scope(exit) keepsValue=keepsBefore;
		}
		return reverseStatements(stms,checks,sc,unchecked,noImplicitDup,recompute,false,null,null,null,null,forgotten);
	}
	bool succeeds(ref Expression[] r,bool recompute,Expression[] checks=null,Id[] forgotten=null){
		sc.handler.attempt();
		scope(exit) sc.handler.suppress--;
		r=inverse(recompute,checks,forgotten);
		return !sc.handler.failed;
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
	static int recomputes(Expression[] r,Id n){ // (-1 if it reads the version after the body, 1 if it computes the variable again, 0 otherwise, e.g., for a variable of the body of a `do`-`while` loop)
		foreach(s;r){
			if(readsBeforeDefining(s,n,true)) return -1;
			if(definedNames(s).canFind(n)) return 1;
		}
		return 0;
	}
	Expression[] r;
	if(!iota(stms.length).any!loses&&succeeds(r,false)&&versions.all!(n=>recomputes(r,n)>=0)){
		static if(language==silq){
			freshWitnesses(r,nested:true);
			r=bodyNarrowings(we,stms,r,sc,types)~r;
		}
		return [r];
	}
	if(we.bdy.isSemError()){ // (after an error in the body, whose statements are not completely analyzed)
		failed=true;
		return [r];
	}
	static if(language==silq) auto inBody=changedNames(we.bdy)~definedInSource(we.bdy);
	else auto inBody=changedNames(we.bdy);
	bool recomputable(Expression s){ // (from the versions before the `with` statement, which are only available if neither the transformation nor the body changes them, e.g., not for `a:=n; n:=a+1;`, nor for `x:=n;` before `do { n+=1; }`)
		auto classical=classicalEscapingNames(s),changed=changedNames(s);
		if(!classical.length&&!changed.length) return true; // (the inverse does not compute its variables again: it reads the versions after the body, e.g., `n` for `for i in 0..n{ r~=[H(0:𝔹)]; }`)
		if(chain(definedNames(s).filter!(n=>classical.canFind(n)),changed).any!fromOutside) return false;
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
	static if(language==silq){
		SetX!Id witnesses; // (which stay available, as the types of variables of the body can mention them, e.g., the length of `t` for `with { t:=x[0]; x[0][1]=5; } do { y:=t; }`: the inverse declares others, see `freshWitnesses`)
		foreach(s;stms) declaredWitnesses(s,(Id w){ witnesses.insert(w); });
	}
	foreach(forgotten;attempts) if(succeeds(r,true,null,forgotten)){
		auto names=locals.sort!((a,b)=>a.str<b.str).filter!(n=>recomputes(r,n)>=0).array;
		static if(language==silq) names=names.filter!(n=>n !in witnesses).array;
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
	if(attempt) return null;
	static if(language==silq){
		static bool loops(Expression e){
			if(auto ce=cast(CompoundExp)e) if(ce.loweredFrom) return loops(ce.loweredFrom);
			if(cast(WhileExp)e||cast(DoWhileExp)e) return true;
			foreach(c;e.components) if(loops(c)) return true;
			return false;
		}
		if(stms.any!loops&&!succeeds(r,true)) return [inverse(true)]; // (otherwise it would report that it cannot reverse the loop)
	}
	return [inverse(false)]; // (it reports the errors)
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

static if(language==silq) private Id[] replacedComponents; // (the names of the components of aggregates that the statements being reversed replace, see `WithExp.isIndices`)
Expression revertedUpdate(ABinaryExp be,Expression type){ // (`t=(t-c) coerce τ` for `t+=c`, or `null` for updates by `xor` and for those that make a classical variable quantum, whose reversal gives a quantum variable with the value before the update, e.g., for `t+=1:uint[2]` after `t:=2:!uint[2]`; `type`: the type before the update)
	import ast.semantic_:typeForDecl;
	if(auto ae=cast(AAssignExp)be) foreach(r;ae.replacements) if(r.new_) if(auto after=typeForDecl(r.new_)) if(!after.isClassical()) return null;
	Expression val=null;
	if(cast(AddAssignExp)be) val=new SubExp(be.e1.copy(),keptReads(be.e2));
	else if(cast(SubAssignExp)be||cast(NSubAssignExp)be) val=new AddExp(be.e1.copy(),keptReads(be.e2));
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
private bool consumesNothing(Expression e,Id[] alive){ // (the reversal can evaluate the right-hand side of a definition: it does not consume variables, other than classical ones in `alive`, which the reversal recomputes)
	if(!e.type||!hasOnlyQfreeCalls(e)) return false;
	foreach(x;e.subexpressions){
		if(cast(LetExp)x||cast(LambdaExp)x||cast(IndexExp)x&&(cast(IndexExp)x).moved||cast(SliceExp)x&&(cast(SliceExp)x).moved) return false;
		auto id=cast(Identifier)x;
		if(!id||!id.meaning||id.meaning.isToplevelDeclaration()||id.constLookup||id.implicitDup) continue;
		if(!id.type||!id.type.isClassical()||!alive.canFind(nameOf(id))) return false;
	}
	return true;
}
static if(language==silq)
private Expression checkedValues(Expression e,Id[] alive){ // (the right-hand side `e` of a definition, which reads the classical variables that the reversal recomputes, as for `m:=n;`: it checks the values that it receives for them, e.g., for `n` in `t:=(x,n);`)
	static Expression inner(Expression e){ return cast(TypeAnnotationExp)e?inner((cast(TypeAnnotationExp)e).e):e; }
	static Expression[] entries(Expression e){ // (of a tuple or a vector, or `null` for other expressions)
		if(auto tpl=cast(TupleExp)e) return tpl.e;
		if(auto vec=cast(VectorExp)e) return vec.e;
		if(auto ce=cast(CatExp)e) return [ce.e1,ce.e2]; // (e.g., `r~[(q,i)]`)
		return null;
	}
	bool checked(Expression e){
		e=inner(e);
		if(auto es=entries(e)) return es.any!checked;
		auto id=cast(Identifier)e;
		return id&&id.type&&id.type.isClassical()&&!id.implicitDup&&alive.canFind(nameOf(id));
	}
	Expression[] tuples(Expression e){ // (the value itself or the arguments of a call for parameters that also have quantum components, whose values the reversed call returns, e.g., `(x,n)` in `t:=f((x,n));`)
		e=inner(e);
		if(auto ite=cast(IteExp)e) return ite.then.s.length==1&&ite.othw&&ite.othw.s.length==1?tuples(ite.then.s[0])~tuples(ite.othw.s[0]):null; // (the values of the branches)
		auto ce=cast(CallExp)e;
		if(!ce) return entries(e)?[e]:null;
		auto ft=ce.isSquare?null:cast(FunTy)ce.e.type;
		auto tpl=ft&&ft.isTuple?cast(TupleExp)inner(ce.arg):null;
		if(!ft||(ft.isTuple?!tpl||tpl.length!=ft.nargs:ft.nargs!=1)) return null;
		return iota(ft.nargs).filter!(i=>!ft.isConstForReverse[i]).map!(i=>inner(tpl?tpl.e[i]:ce.arg)).filter!(a=>entries(a).length!=0).array;
	}
	if(!tuples(e).any!checked) return e;
	Expression.CopyArgs cargs={preserveSemantic: true};
	cargs.mapScope=(Scope s)=>s; // (the forgets of the branches, see `lowerDefine`)
	auto r=e.copy(cargs);
	void read(Expression e){
		e=inner(e);
		if(auto es=entries(e)) foreach(c;es) read(c);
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
	static if(language==silq){
		LambdaExp[] defined; // (see `lowerClosureDefine`)
		if(!withinTransformation&&!cast(FunctionDef)e) foreach(x;e.subexpressions) if(auto de=cast(DefineExp)x) defined~=closureValues(de.e2);
	}
	static if(language==silq) if(!cast(FunctionDef)e) foreach(x;e.subexpressions) if(auto le=cast(LambdaExp)x) if(!defined.any!(v=>v is le)){ // (as for a local function, see below, e.g., `y:=(λ()⇒move(v))();`)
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
			then.s=quantumBlockNarrowings(ite,ite.then,null)~branchNarrowings(ite,ite.then,names,given)~then.s;
			if(othw) othw.s=quantumBlockNarrowings(ite,ite.othw,null)~branchNarrowings(ite,ite.othw,names,given)~othw.s;
		}
		static if(language==silq){
			auto cond=reevaluatedHeader(ite.cond,[ite.then,ite.othw],"the condition",sc);
			if(!cond) return error();
		}else auto cond=reevaluationCopy(ite.cond);
		if(old.length) walkIdentifiers(cond,(Identifier id){ if(!id.meaning) foreach(o;old) if(id.id==o[0]) id.id=o[1]; }); // (the condition reads the versions before the statement)
		auto res=mk!IteExp(ite.loc,cond,then,othw);
		propErr(then,res);
		if(othw) propErr(othw,res);
		return res;
	}
	if(auto we=cast(WithExp)e){
		static if(language==silq) if(we.isIndices&&we.itrans) foreach(s;we.bdy.s) if(auto fe=cast(ForgetExp)s) if(!fe.val) foreach(v;forgottenVariables(fe)){ // (the reversal would have to give the component its classical value again, e.g., for `x[0]=dup(b);` after `x:=(0,H(a));`, see `ComponentVariables`)
			auto id=cast(Identifier)unwrap(v);
			if(!id||!id.type||!id.type.isClassical()) continue;
			if(!we.itrans.subexpressions.any!((x){ auto o=cast(Identifier)x; return o&&nameOf(o)==nameOf(id)&&o.type&&!o.type.isClassical(); })) continue;
			sc.error("reversal of assignment of quantum value to classical component not supported yet",we.loc);
			return error();
		}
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
		static if(language==silq){
			auto resized=!we.isIndices&&(hasOtherSizes||resizes(we.bdy,we.trans)); // (the transformation runs again with the values after the body, e.g., `x:=g(x);` for a body with `x~=[0:𝔹];`)
			cargs.reinferArguments=(Expression arguments)=>resized||infersAgain(arguments);
		}
		auto trans=we.trans.copy(cargs);
		static if(language==silq) if(resized) foreach(x;trans.subexpressions){ // (the analysis states the lengths of these values)
			if(auto ce=cast(CompoundExp)x) ce.s=ce.s.filter!((s){ auto de=cast(DefineExp)s; return !de||!de.statesLength; }).array;
			if(auto fe=cast(ForExp)x) fe.lengthsKept=false;
			if(auto re=cast(RepeatExp)x) re.lengthsKept=false;
		}
		static if(language==silq) if(we.isIndices&&we.trans.s.all!(s=>cast(DefineExp)s&&(cast(DefineExp)s).e1.type&&(cast(DefineExp)s).e1.type.isClassical())) noImplicitDup=true; // (the reversal of the replacement of a classical component changes it back in place, it does not check a recomputed value, e.g., for `x[1]:=X(x[1])` in `with { y:=X(y); } do { x[1]:=X(x[1]); }`)
		static if(language==silq){
			auto components=replacedComponents;
			scope(exit) replacedComponents=components;
			if(we.isIndices) foreach(s;we.trans.s) replacedComponents~=definedNames(s);
		}
		static if(language==silq){ // (the reversal runs the transformation again)
			auto lostBefore=lostWitnesses;
			scope(exit) lostWitnesses=lostBefore;
			foreach(s;we.trans.s) declaredWitnesses(s,(Id w){ // (after a body that changes sizes, they have other values)
				if(!resized) lostWitnesses=lostWitnesses.filter!(l=>l!=w).array;
				else if(!lostWitnesses.canFind(w)) lostWitnesses~=w;
			});
		}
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
		bool capturesAggregate(){ // (e.g., for `t:=x[0]; g:=λ()qfree⇒dup(x[1]);`, whose closure captures the component: an ordinary `with` statement also borrows the component for the closures in the reversal, whose captures the forgets compare)
			SetX!Id aggregates;
			foreach(s;we.trans.s) if(auto de=cast(DefineExp)s) if(auto id=getIdFromComponent(unwrap(de.e2))) aggregates.insert(nameOf(id));
			return bdy.subexpressions.any!((x){ auto le=cast(LambdaExp)x; auto fd=le?le.fd:cast(FunctionDef)x; return fd&&fd.freeIdentifiers.any!(id=>nameOf(id) in aggregates); });
		}
		res.isIndices=we.isIndices&&!capturesAggregate;
		if(we.isIndices&&!res.isIndices) foreach(c;only(trans,bdy)) foreach(x;c.subexpressions) if(cast(Identifier)x||cast(IndexExp)x||cast(SliceExp)x) x.byRef=false; // (which only the replacement sets)
		if(we.itrans&&res.isIndices) res.itrans=we.itrans.copy(cargs); // (otherwise, the inverse of the copied transformation is derived again, for the context of the reversal)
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
		assert(!!fd.name);
		auto gid=mk!Identifier(fd.loc,fd.name.name);
		if(captureAnnotation>CaptureAnnotation.const_){
			static if(language==silq) if(!withinTransformation) if(auto r=lowerClosureDefine(fd,gid,fd.loc,sc)) return r;
			sc.error("reversal of `moved` quantum variable capturing not supported yet",fd.loc);
			return error();
		}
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
		static if(language==silq) if(!noImplicitDup&&(cast(TypeAnnotationExp)de.e2||cast(TupleExp)de.e2||cast(VectorExp)de.e2)&&consumesNothing(de.e2,alive)&&!definedNames(de).any!(n=>mentionsVariable(de.e2,n))){ // (its reversal forgets the variables with that value, e.g., `forget(a=dup(x) as uint[3])` for `a:=dup(x) as uint[3];`, and not `x` by the inverse of `dup`; not where it moves a variable into itself, e.g., `(k,w):=(k,1)`)
			auto var=stripElaborationCoercions(de.e1.copy());
			if(auto id=cast(Identifier)var) id.implicitDup=false;
			auto r=mk!ForgetExp(de.loc,var,keptReads(de.e2));
			return r;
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
			static if(language==silq) auto classical=be.e1.type.isClassical()&&!makesQuantum(be);
			else auto classical=be.e1.type.isClassical();
			if(classical){ // (reverted in place, as in the reversal of a `let` expression, see `reversal` in `reverseStatements`)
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
			static if(language==silq) if(auto id=cast(Identifier)unwrap(be.e1)) if((ExpandedWiths.expanding||replacedComponents.canFind(nameOf(id))&&hasExactInverse(be))&&id.type.isClassical()) if(auto r=revertedUpdate(be,id.type)) return r; // (also for a component of an aggregate, e.g., for `x[0]+=2;` with `x:!ℕ[]`) (the statements before it can read a new version, whose type the update would change, e.g., `n` for `with { … } do { (z,n):=let{ n+=1; t:=X(y); } in (t,n); }`)
		}
		if(auto ae=cast(AddAssignExp)e){
			auto res=mk!SubAssignExp(ae.loc,ae.e1.copy(),keptReads(ae.e2));
			return res;
		}
		if(auto ae=cast(SubAssignExp)e?cast(ABinaryExp)e:cast(NSubAssignExp)e?cast(ABinaryExp)e:null){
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
			static if(language==silq) auto appended=noImplicitDup?ae.e2:checkedValues(ae.e2,alive);
			else auto appended=ae.e2;
			auto nlhs=mk!CatExp(ae.loc,ae.e1.copy(),appended);
			auto nrhs=ae.e1;
			static if(language==silq) if(makesQuantum(ae)){ // (the reversal receives the quantum version)
				auto id=cast(Identifier)ae.e1.copy();
				id.type=arrayTy(elementType(ae.e2.type));
				foreach(r;ae.replacements) if(r.new_){
					id.meaning=r.new_;
					id.type=typeForDecl(id.meaning);
				}
				id.setSemCompleted();
				nrhs=id;
			}
			nlhs.type=nrhs.type;
			return lowerDefine!flags(nlhs,nrhs,ae.loc,sc,unchecked,noImplicitDup,defer);
		}
		static if(language==silq) if(auto le=blockUpdate(e)) return lowerLetDefine(le,null,be.loc,sc,old,needOld,be,unchecked);
		if(auto ae=cast(BitXorAssignExp)e) return reevaluationCopy(ae);
		if(auto ae=cast(XorAssignExp)e) return reevaluationCopy(ae);
		sc.error("reversal not supported yet",e.loc);
		return error();
	}
	static Id[] loopVariables(Identifier var){ return var&&var.name!="_"?[var.id]:null; } // (which each iteration of the reversed loop has, e.g., `i` for `v:=[i+1,i];`)
	static if(language==silq) Expression iterationsFromOld(Expression loop,CompoundExp lbdy,Identifier var,ForRange rng,Expression num){ // (each reversed iteration recomputes the versions before it from the versions before the loop, on copies, as its reversal reads them, see `NeedOld`)
		void renameOld(Expression x){ walkIdentifiers(x,(Identifier id){ if(!id.meaning) foreach(o;old) if(id.id==o[0]) id.id=o[1]; },true); }
		auto p=projection(loop,sc,changedNames(loop).filter!(n=>!old.canFind!(o=>o[0]==n)).array);
		auto pbdy=cast(ForExp)p?(cast(ForExp)p).bdy:cast(RepeatExp)p?(cast(RepeatExp)p).bdy:null;
		if(!pbdy) return null;
		auto iold=old.map!(o=>cast(Id[2])[o[0],freshName()]).array;
		auto bdy=cast(CompoundExp)reverseStatement(lbdy,sc,unchecked,noImplicitDup,hoistClassical,defer,null,loopVariables(var),iold,needOld,true);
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
		static if(language==silq){
			auto aggr=fe.aggr;
			if(auto range=aggr.isRange()){
				bool failed=false;
				Expression bound(Expression e){
					if(!e||!readsChangedPart(e,[fe.bdy])) return e;
					auto r=reevaluatedHeader(e,[fe.bdy],"the bounds of the loop",sc);
					if(!r) failed=true;
					return r;
				}
				auto left=bound(range.left),step=bound(range.step),right=bound(range.right);
				if(failed) return error();
				aggr=ForAggregate(ForRange(range.leftExclusive,left,step,range.rightExclusive,right));
			}
			auto aggrRev=aggr.copyReversed();
		}else auto aggrRev=fe.aggr.copyReversed();
		if(!aggrRev){
			sc.error("reversal of aggregate not supported yet",fe.aggr.loc);
			return error();
		}
		static if(language==silq) if(old.length&&!fe.pattern) if(auto r=iterationsFromOld(fe,fe.bdy,fe.var,fe.aggr.isRange(),null)) return r;
		auto bdy=cast(CompoundExp)reverseStatement(fe.bdy,sc,unchecked,noImplicitDup,hoistClassical,defer,null,loopVariables(fe.var),null,needOld,true);
		assert(!!bdy);
		static if(language==silq) bdy.s=quantumBlockNarrowings(fe,fe.bdy,fe.loopVar&&fe.loopVar.name&&!changedNames(fe.bdy).canFind(fe.loopVar.name.id)&&!definedWithin(fe.bdy).canFind(fe.loopVar.name.id)?fe.loopVar:null)~bdy.s;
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
		static if(language==silq) bdy.s=quantumBlockNarrowings(re,re.bdy,null)~bdy.s;
		static if(language==silq){
			auto num=readsChangedPart(re.num,[re.bdy])?reevaluatedHeader(re.num,[re.bdy],"the number of iterations",sc):re.num.copy();
			if(!num) return error();
		}else auto num=re.num.copy();
		auto res=mk!RepeatExp(re.loc,num,bdy);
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

