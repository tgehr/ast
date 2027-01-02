// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.conversion;
import astopt;
import ast.expression,ast.type;
import ast.declaration:Variance;
import ast.lexer:Tok;
import util;

import std.conv, std.range, std.algorithm;


alias Ret(bool witness:true)=Conversion;
alias Ret(bool witness:false)=bool;

abstract class Conversion{
	Expression from,to; // types
	override string toString(){ return text(typeid(this),"(",from,",",to,")"); }
	this(Expression from,Expression to)in{
		assert(isType(from)&&isType(to));
	}do{
		this.from=from;
		this.to=to;
	}

	ExplosionConversion isExplosion(){ return null; }
	NoOpConversion isNoOp(){ return null; }
}

class ExplosionConversion: Conversion{
	this(Expression type){
		super(type,type);
	}
	this(Expression from,Expression to)in{
		assert(isEmpty(from));
	}do{
		super(from,to);
	}
	override ExplosionConversion isExplosion(){ return this; }
}

class ImplosionCoercion: Conversion{
	this(Expression from,Expression to)in{
		assert(isEmpty(to));
	}do{
		super(from,to);
	}
}

bool isNoOpConversion(Expression from,Expression to)in{
	assert(isType(from)&&isType(to));
}do{
	return isEqual(from,to,null); // (judgmental equality, e.g., `!uint[n]` and `!uint[3]` after `n:=3`)
}

private bool convertsToItself(Expression from,Expression to){ // (as `isNoOpConversion`, but the facts do not decide the conditions of conditional types: the code generator converts the representation of a value also in code before the statement that establishes them, see `ConditionalConversion`)
	auto keeps=keepsConditions;
	keepsConditions=true;
	scope(exit) keepsConditions=keeps;
	return isNoOpConversion(from,to);
}
class ConditionalConversion: Conversion{ // (to or from a type that depends on the condition `cond`, see `ast.expression.conditionalType`)
	Expression cond;
	Conversion[2] cases; // (for the values `false` and `true` of the condition, `null` for one that the known values and the facts exclude)
	override string toString(){ return text(typeid(this),"(",cond,",",cases[1],",",cases[0],")"); }
	this(Expression from,Expression to,Expression cond,Conversion[2] cases)in{
		assert(cond&&(cases[0]||cases[1]));
	}do{
		this.cond=cond;
		this.cases=cases;
		super(from,to);
	}
}
private Ret!witness conditionalConversion(bool witness)(IteExp ite,Expression from,Expression to,TypeAnnotationType annotationType,Expression[] same){ // (for each value of the condition of `ite`, one of the types)
	import ast.semantic_:conditionValue;
	Ret!witness[2] cases;
	foreach(k,ref c;cases) c=typeExplicitConversion!witness(underCondition(from,ite.cond,!!k),underCondition(to,ite.cond,!!k),annotationType,null,same);
	if(!cases[0]&&!cases[1]) return typeof(return).init;
	if(!cases[0]||!cases[1]) if(conditionValue(ite.cond)!=(cases[1]?1:0)) return typeof(return).init;
	static if(witness) return new ConditionalConversion(from,to,ite.cond,cases);
	else return true;
}
class NoOpConversion: Conversion{
	this(Expression type){
		super(type,type);
	}
	this(Expression from,Expression to)in{
		assert(isNoOpConversion(from,to));
	}do{
		super(from,to);
	}
	override NoOpConversion isNoOp(){ return this; }
}

class TransitiveConversion: Conversion{
	Conversion a,b;
	override string toString(){ return text(typeid(this),"{",a,"; ",b,"}"); }
	this(Conversion a,Conversion b)in{
		assert(a&&b&&isNoOpConversion(a.to,b.from));
	}do{
		this.a=a;
		this.b=b;
		super(a.from,b.to);
	}
}

Conversion trans(Conversion a,Conversion b)in{
	assert(a&&b&&isNoOpConversion(a.to,b.from));
}do{
	if(!a||!b) return null;
	if(isNoOpConversion(a.from,a.to)) return b;
	if(isNoOpConversion(b.from,b.to)) return a;
	return new TransitiveConversion(a,b);
}

Conversion refl(Expression from,Expression to=null){
	if(!to) to=from;
	if(isNoOpConversion(from,to))
		return new NoOpConversion(from,to);
	return null;
}

Conversion[] componentConversions(Conversion conv,size_t n,out UnionPackConversion pack){ // (the conversions of the components of a tuple of length `n` that `conv` converts on their own, also into a union whose member is a tuple, e.g., `(x,y):⋃[n:!ℕ]. 𝔹^n×𝔹^n`; null otherwise, see `ast.semantic_.componentwiseDefinition`)
	if(auto p=cast(UnionPackConversion)conv){
		pack=p;
		conv=p.payload;
	}
	auto from=conv.from.isTupleTy(),to=conv.to.isTupleTy();
	if(!from||!to||from.length!=n||to.length!=n) return null;
	if(auto tc=cast(TupleConversion)conv) return tc.elements;
	if(conv.isNoOp()) return iota(n).map!(i=>cast(Conversion)new NoOpConversion(from[i],to[i])).array;
	return null;
}

class UnionPackConversion: Conversion{ // (to a member of a union, with a witness for its bound variable, see `unionWitness`)
	Expression witness;
	Conversion payload; // (from `from` to the member)
	this(Expression from,Expression to,Expression witness,Conversion payload)in{
		assert(cast(UnionTy)to&&witness&&payload&&isNoOpConversion(from,payload.from));
	}do{
		this.witness=witness;
		this.payload=payload;
		super(from,to);
	}
}
class UnionUnpackConversion: Conversion{ // (from a union: its members are subtypes of `to`, with the bound variable as the witness of the value, see `UnionTy.isSubtypeImpl`; or from an array, with its length, see `ast.type.arrayUnion`)
	UnionTy relabeled; // (`from`, with a bound variable that `to` does not mention)
	Conversion payload; // (from the codomain of `relabeled` to `to`)
	TypeAnnotationType annotationType;
	Expression[] same; // (the witnesses of the layers around this one, see `typeExplicitConversion`)
	this(Expression from,Expression to,UnionTy relabeled,Conversion payload,TypeAnnotationType annotationType,Expression[] same)in{
		assert((cast(UnionTy)from||cast(ArrayTy)from)&&relabeled&&payload&&isNoOpConversion(relabeled.cod,payload.from));
	}do{
		this.relabeled=relabeled;
		this.payload=payload;
		this.annotationType=annotationType;
		this.same=same;
		super(from,to);
	}
}

class TypeConversion: Conversion{
	this(Expression from,Expression to)in{
		assert(from.isTypeTy&&to.isTypeTy);
		assert(isSubtype(from,to));
	}do{
		super(from,to);
	}
}

class QuantumPromotion: Conversion{
	this(Expression from,Expression to)in{
		assert(from.isClassical());
		assert(!to.isClassical());
		auto cto=to.getClassical();
		assert(isNoOpConversion(from,cto));
	}do{
		super(from,to);
	}
}

class NumericConversion: Conversion{
	this(Expression from,Expression to)in{
		auto wf=isNumericTy(from);
		auto wt=isNumericTy(to);
		assert(wf&&wt&&wf<wt);
	}do{
		super(from,to);
	}
}

class NumericCoercion: Conversion{
	bool needsCheck;
	this(Expression from,Expression to,bool needsCheck)in{
		auto wf=isNumericTy(from);
		auto wt=isNumericTy(to);
		assert(wf&&wt&&wt<wf);
	}do{
		this.needsCheck=needsCheck;
		super(from,to);
	}
}

pragma(inline,true)
Ret!witness numericToNumeric(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(!from.isClassical()&&to.isClassical()) return typeof(return).init;
	auto wf=isNumericTy(from);
	auto wt=isNumericTy(to);
	if(wf&&wt){
		if(wf<=wt){
			static if(witness) {
				if(wf==wt) return new NoOpConversion(from,to);
				return new NumericConversion(from,to);
			}
			else return true;
		}
		if(annotationType==TypeAnnotationType.coercion&&from.isClassical()&&isSubtype(to.getClassical(),from)){
			static if(witness) return new NumericCoercion(from,to,true);
			else return true;
		}
	}
	return typeof(return).init;
}

class TupleConversion: Conversion{ // constant-length vectors or tuples
	Conversion[] elements;
	override string toString(){ return text(typeid(this),"[",elements.map!(e=>e.toString()).join(","),"]"); }
	this(Expression from,Expression to,Conversion[] elements)in{
		auto tpfrom=from.isTupleTy();
		auto tpto=to.isTupleTy();
		assert(tpfrom&&tpto);
		assert(tpfrom.length==elements.length);
		assert(tpto.length==elements.length);
		size_t i=0; // (the components of a run have the same conversion)
		foreach(pair;componentPairs(tpfrom,tpto)){
			assert(isNoOpConversion(pair.a,elements[i].from)&&isNoOpConversion(elements[i].to,pair.b));
			assert(elements[i+1..i+pair.count].all!(e=>e is elements[i]||isNoOpConversion(pair.a,e.from)&&isNoOpConversion(e.to,pair.b)));
			i+=pair.count;
		}
	}do{
		this.elements=elements;
		super(from,to);
	}
}

class VectorConversion: Conversion{
	Conversion next;
	bool checkLength;
	override string toString(){ return text(typeid(this),"(",next,")"); }
	this(VectorTy from,VectorTy to,Conversion next,bool checkLength)in{
		assert(isNoOpConversion(from.next,next.from));
		assert(isNoOpConversion(next.to,to.next));
	}do{
		this.next=next;
		this.checkLength=checkLength;
		super(from,to);
	}
}

class VectorToArrayConversion: Conversion{
	this(VectorTy from,ArrayTy to)in{
		assert(isNoOpConversion(from.next,to.next));
	}do{
		super(from,to);
	}
}

class ArrayToVectorConversion: Conversion{
	bool checkLength;
	this(ArrayTy from,VectorTy to,bool checkLength)in{
		assert(isNoOpConversion(from.next,to.next));
	}do{
		this.checkLength=checkLength;
		super(from,to);
	}
}

class ArrayConversion: Conversion{
	Conversion next;
	override string toString(){ return text(typeid(this),"(",next,")"); }
	this(ArrayTy from,ArrayTy to,Conversion next)in{
		assert(isNoOpConversion(from.next,next.from));
		assert(isNoOpConversion(next.to,to.next));
	}do{
		this.next=next;
		super(from,to);
	}
}

private bool convertComponents(bool witness)(ComponentPairs pairs,TypeAnnotationType annotationType,out Conversion[] elements){ // (whether the types of all pairs of corresponding components have a conversion, with the conversion of each component; those of the same types share it)
	foreach(pair;pairs){
		auto next=typeExplicitConversion!witness(pair.a,pair.b,annotationType);
		if(!next) return false;
		static if(witness) elements~=next.repeat(pair.count).array;
	}
	return true;
}

Ret!witness tupleToTuple(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	auto vec1=cast(VectorTy)from, vec2=cast(VectorTy)to;
	auto arr1=cast(ArrayTy)from, arr2=cast(ArrayTy)to;
	if(vec1&&vec2&&isEqual(vec1.num,vec2.num,null)){ // (by the conversion of the elements, not as tuples, whose conversion lists them, e.g., for `!𝔹^999999999999`; judgmental equality, e.g., `n` and `3` after `n:=3`)
		if(auto next=typeExplicitConversion!witness(vec1.next,vec2.next,annotationType)){
			static if(witness) return new VectorConversion(vec1,vec2,next,false);
			else return true;
		}
	}
	if(vec1&&arr2){
		if(auto next=typeExplicitConversion!witness(vec1.next,arr2.next,annotationType)){
			static if(witness){
				auto nvec2=vectorTy(arr2.next,vec1.num);
				return trans(new VectorConversion(vec1,nvec2,next,false),new VectorToArrayConversion(nvec2,arr2));
			}else return true;
		}
	}
	auto tpl1=from.isTupleTy(), tpl2=to.isTupleTy();
	Conversion[] elements;
	if(tpl1&&tpl2&&tpl1.length==tpl2.length&&convertComponents!witness(componentPairs(tpl1,tpl2),annotationType,elements)){
		static if(witness) return new TupleConversion(from,to,elements);
		else return true;
	}
	if(arr1&&arr2){
		if(auto next=typeExplicitConversion!witness(arr1.next,arr2.next,annotationType)){
			static if(witness) return new ArrayConversion(arr1,arr2,next);
			else return true;
		}
	}
	bool convertsTo(Expression next){ return convertComponents!witness(componentPairs(tpl1.runs,uniformRuns(next,tpl1.length)),annotationType,elements); }
	bool convertsFrom(Expression next){ return convertComponents!witness(componentPairs(uniformRuns(next,tpl2.length),tpl2.runs),annotationType,elements); }
	if(tpl1&&arr2&&convertsTo(arr2.next)){
		static if(witness){
			auto nvec2=vectorTy(arr2.next, tpl1.length);
			return trans(new TupleConversion(from,nvec2,elements),new VectorToArrayConversion(nvec2,arr2));
		}else return true;
	}
	if(tpl1&&vec2&&isEqual(LiteralExp.makeInteger(tpl1.length),vec2.num,null)&&convertsTo(vec2.next)){ // TODO: redundant?
		static if(witness){
			auto nvec2=vectorTy(vec2.next,tpl1.length); // (e.g., for `!𝔹^n` after `n:=3`)
			return trans(new TupleConversion(from,nvec2,elements),new NoOpConversion(nvec2,to));
		}else return true;
	}
	if(vec1&&tpl2&&isEqual(vec1.num,LiteralExp.makeInteger(tpl2.length),null)&&convertsFrom(vec1.next)){ // TODO: redundant?
		static if(witness){
			auto nvec1=vectorTy(vec1.next,tpl2.length); // (e.g., for `!𝔹^n` after `n:=3`)
			return trans(new NoOpConversion(from,nvec1),new TupleConversion(nvec1,to,elements));
		}else return true;
	}
	if(annotationType==TypeAnnotationType.coercion){
		enum checkLength=true;
		if((arr1||vec1)&&to==unit){ // TODO: redundant?
			static if(witness){
				if(arr1){
					auto nvec1=vectorTy(arr1.next, 0);
					return trans(new ArrayToVectorConversion(arr1,nvec1,checkLength),new TupleConversion(nvec1,unit,[]));
				}
				if(vec1){
					auto nvec1=vectorTy(vec1.next, 0);
					return trans(new VectorConversion(vec1,nvec1,refl(vec1.next),checkLength),new TupleConversion(nvec1,unit,[]));
				}
			}else return true;
		}
		if(vec1&&vec2){
			if(auto next=typeExplicitConversion!witness(vec1.next,vec2.next,annotationType)){
				static if(witness) return new VectorConversion(vec1,vec2,next,checkLength);
				else return true;
			}
		}
		if(arr1&&vec2){
			if(auto next=typeExplicitConversion!witness(arr1.next,vec2.next,annotationType)){
				static if(witness){
					auto nvec1=vectorTy(arr1.next,vec2.num);
					return trans(new ArrayToVectorConversion(arr1,nvec1,checkLength),new VectorConversion(nvec1,vec2,next,false));
				}else return true;
			}
		}
		if(vec1&&tpl2&&convertsFrom(vec1.next)){
			static if(witness){
				auto nvec1=vectorTy(vec1.next, tpl2.length);
				return trans(new VectorConversion(vec1,nvec1,refl(vec1.next),checkLength),new TupleConversion(nvec1,to,elements));
			}else return true;
		}
		if(tpl1&&vec2&&convertsTo(vec2.next)){
			static if(witness){
				auto nvec2=vectorTy(vec2.next, tpl1.length);
				return trans(new TupleConversion(from,nvec2,elements),new VectorConversion(nvec2,vec2,refl(vec2.next),checkLength));
			}else return true;
		}
		if(arr1&&tpl2&&convertsFrom(arr1.next)){
			static if(witness){
				auto nvec1=vectorTy(arr1.next, tpl2.length);
				return trans(new ArrayToVectorConversion(arr1,nvec1,checkLength),new TupleConversion(nvec1,to,elements));
			}else return true;
		}
	}
	return typeof(return).init;
}

class UnmultiplexConversion: Conversion{
	Conversion[] conversions;
	Expression index;
	this(IndexExp from,Expression to,Conversion[] conversions){
		super(from,to);
		this.conversions=conversions;
		Expression[] types;
		import ast.semantic_:unwrap;
		if(auto vec=cast(VectorExp)unwrap(from.e)) types=vec.e;
		if(auto tup=cast(TupleExp)unwrap(from.e)) types=tup.e;
		assert(!!types&&types.all!isType);
		assert(types.length==conversions.length);
		assert(iota(types.length).all!(i=>isNoOpConversion(types[i],conversions[i].from)));
		assert(iota(types.length).all!(i=>isNoOpConversion(conversions[i].to,to)));
		import ast.semantic_:isBasicIndexType;
		assert(isBasicIndexType(from.a.type));
		this.index=from.a;
	}
}

Ret!witness unmultiplex(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	auto idx=cast(IndexExp)from;
	import ast.semantic_:isBasicIndexType;
	if(!idx||!isBasicIndexType(idx.a.type)||!isClassical(idx.a.type)) return typeof(return).init;
	Expression[] types;
	import ast.semantic_:unwrap;
	if(auto vec=cast(VectorExp)unwrap(idx.e)) types=vec.e;
	if(auto tup=cast(TupleExp)unwrap(idx.e)) types=tup.e;
	if(!types||!types.all!isType) return typeof(return).init;
	auto conversions=iota(types.length).map!(i=>typeExplicitConversion!witness(types[i],to,annotationType));
	static if(witness){
		auto elements=conversions.array;
		if(elements.all!(x=>!!x)){
			return new UnmultiplexConversion(idx,to,elements);
		}
	}else if(conversions.all) return true;
	return typeof(return).init;
}


class FunctionConversion: Conversion{
	Id[] names;
	Conversion dom,cod;
	this(ProductTy from,ProductTy to,Id[] names,Conversion dom,Conversion cod)in{
		assert(isNoOpConversion(to.dom,dom.from)&&isNoOpConversion(dom.to,from.dom));
		auto subst=functionConversionSubstitution(names,from,to);
		assert(isNoOpConversion(cod.from,from.cod.substitute(subst)),text(cod.from," ",from.cod," ",subst," ",to.cod," ",cod.to));
		assert(from.isConstCompatible(to)); // TODO: explicit isConst conversion for classical parameters?
		assert(from.isTuple==to.isTuple);
		assert(captureAnnotationSubtype(from.captureAnnotation,to.captureAnnotation));
		assert(from.annotation>=to.annotation);
		assert(from.isClassical==to.isClassical);
	}do{
		super(from,to);
		this.names=names;
		this.dom=dom;
		this.cod=cod;
	}
}

MapSX!(Id,Expression) functionConversionSubstitution(Id[] names,ProductTy from,ProductTy to)in{
	assert(from.names==names&&to.names==names);
}do{
	MapSX!(Id,Expression) subst;
	foreach(i;0..names.length){
		if(!names[i]) continue;
		if(to.argTy(i) == from.argTy(i)) continue;
		auto tae=new TypeAnnotationExp(varTy(names[i],to.argTy(i)),from.argTy(i),TypeAnnotationType.annotation);
		tae.brackets++;
		tae.type = from.argTy(i);
		tae.setSemCompleted();
		subst[names[i]]=tae.eval();
	}
	return subst;
}

pragma(inline,true)
Ret!witness functionToFunction(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(from.isClassical!=to.isClassical) return typeof(return).init;
	auto ft1=cast(ProductTy)from,ft2=cast(ProductTy)to;
	if(!ft1||!ft2) return typeof(return).init;
	if(!(ft1.annotation>=ft2.annotation)) return typeof(return).init;
	if(ft1.isTuple!=ft2.isTuple){
		if(!ft1.isTuple){
			auto nft1=ft1.setTuple(true);
			assert(!!nft1);
			static if(witness) return typeExplicitConversion!witness(nft1,ft2,annotationType);
			else return typeExplicitConversion!witness(nft1,ft2);
		}
		if(!ft2.isTuple){
			auto nft2=ft2.setTuple(true);
			assert(!!nft2);
			static if(witness) return typeExplicitConversion!witness(ft1,nft2,annotationType);
			else return typeExplicitConversion!witness(ft1,nft2);
		}
	}
	if(ft1.isSquare!=ft2.isSquare) return typeof(return).init;
	if(ft1.nargs!=ft2.nargs) return typeof(return).init;
	if(!ft1.isConstCompatible(ft2)) return typeof(return).init;
	Id[] names;
	if(ft1.names!=ft2.names){
		names=ft1.freshNames(ft2);
	}else names=ft1.names;
	ft1=ft1.relabelAll(names);
	ft2=ft2.relabelAll(names);
	// TODO: support non-subtyping conversions in dom and cod?
	auto dom=typeExplicitConversion!witness(ft2.dom,ft1.dom,TypeAnnotationType.annotation);
	if(!dom) return typeof(return).init;
	auto subst=functionConversionSubstitution(names,ft1,ft2);
	assert(!ft1.cod.hasFreeVar(Id()));
	auto nft1Cod=ft1.cod.substitute(subst);
	assert(!ft2.cod.hasFreeVar(Id()));
	auto nft2Cod=ft2.cod;
	auto cod=typeExplicitConversion!witness(nft1Cod,nft2Cod,TypeAnnotationType.annotation);
	if(!cod) return typeof(return).init;
	return new FunctionConversion(ft1,ft2,names,dom,cod);
}

class AnnotationPun: Conversion{
	this(ProductTy from,ProductTy to)in{
		assert(isNoOpConversion(from.setAnnotation(to.annotation),to));
	}do{
		super(from,to);
	}
}

pragma(inline,true)
Ret!witness annotationPun(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType)in{
	assert(annotationType==TypeAnnotationType.punning);
}do{
	auto ft1=cast(ProductTy)from, ft2=cast(ProductTy)to;
	if(ft1&&ft2){
		auto nft1=ft1.setAnnotation(ft2.annotation);
		static if(witness){
			return trans(new AnnotationPun(ft1,nft1),typeExplicitConversion!true(nft1,ft2,annotationType));
		}else return nft1==ft2;
	}
	return typeof(return).init;
}

class ℤtoFixedConversion: Conversion{
	this(NumericTy from,Expression to)in{
		assert(from is numericTy(NumericType.ℤt, true));
		auto toInt=isFixedIntTy(to);
		assert(toInt && toInt.isClassical);
	}do{
		super(from,to);
	}
}

pragma(inline,true)
Ret!witness ℤtoFixed(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(annotationType<TypeAnnotationType.conversion) return typeof(return).init;
	if(isSubtype(from,ℤt(true))){
		if(isFixedIntTy(to)){
			static if(witness) return trans(numericToNumeric!witness(from,ℤt(true),TypeAnnotationType.annotation),new ℤtoFixedConversion(ℤt(true),to));
			else return true;
		}
		if(auto zmod=isℤmodTy(to)){
			if(zmod.isStar){
				if(annotationType>=TypeAnnotationType.coercion){
					static if(witness){
						import ast.semantic_:getℤmodTy,preludeTyScope;
						auto nstar=getℤmodTy(zmod.N,false,true,to.loc,preludeTyScope(to));
						return trans(typeExplicitConversion!witness(from,nstar,annotationType),
						             typeExplicitConversion!witness(nstar,to,annotationType));
					}else return true;
				}
			}else{
				auto tocl=to.getClassical();
				static if(witness){
					return trans(numericToNumeric!witness(from,ℤt(true),TypeAnnotationType.annotation),
					             trans(new ℤtoℤmodConversion(ℤt(true),tocl),
					                   typeExplicitConversion!witness(tocl,to,TypeAnnotationType.annotation)));
				}else return true;
			}
		}
	}
	return typeof(return).init;
}

class UintToℕConversion: Conversion{
	this(Expression from, NumericTy to)in{
		assert(isUint(from) && from.isClassical());
		assert(to is numericTy(NumericType.ℕt, true));
	}do{
		super(from,to);
	}
}

class IntToℤConversion: Conversion{
	this(Expression from, NumericTy to)in{
		assert(isInt(from) && from.isClassical());
		assert(to is numericTy(NumericType.ℤt, true));
	}do{
		super(from,to);
	}
}

class ℤmodCoercion: Conversion{
	bool checkN;
	this(Expression from,Expression to,bool checkN)in{
		assert(from.isClassical==to.isClassical);
		auto zmodFrom=isℤmodTy(from),zmodTo=isℤmodTy(to);
		assert(zmodFrom&&zmodTo);
		assert(zmodFrom.isStar>=zmodTo.isStar);
	}do{
		this.checkN=checkN;
		super(from,to);
	}
}

class ℤtoℤmodConversion: Conversion{
	this(NumericTy from,Expression to)in{
		assert(isℤmodTy(to) && to.isClassical());
		assert(from is numericTy(NumericType.ℤt, true));
	}do{
		super(from,to);
	}
}

class ℤmodToℕConversion: Conversion{
	this(Expression from,NumericTy to)in{
		assert(isℤmodTy(from) && from.isClassical());
		assert(to is numericTy(NumericType.ℕt, true));
	}do{
		super(from,to);
	}
}

pragma(inline, true)
Ret!witness fixedToNumeric(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(annotationType<TypeAnnotationType.conversion) return typeof(return).init;
	if(!from.isClassical()) return typeof(return).init;
	if(auto fromInt=isFixedIntTy(from)){
		if(!fromInt.isSigned && isSubtype(ℕt(true),to)){
			static if(witness) return trans(new UintToℕConversion(from,ℕt(true)),numericToNumeric!witness(ℕt(true),to,TypeAnnotationType.annotation));
			else return true;
		}
		if(fromInt.isSigned && isSubtype(ℤt(true),to)){
			static if(witness) return trans(new IntToℤConversion(from,ℤt(true)),numericToNumeric!witness(ℤt(true),to,TypeAnnotationType.annotation));
			else return true;
		}
	}
	if(auto fromℤmod=isℤmodTy(from)){
		if(isSubtype(ℕt(true),to)){
			static if(witness) return trans(new ℤmodToℕConversion(from,ℕt(true)),numericToNumeric!witness(ℕt(true),to,TypeAnnotationType.annotation));
			else return true;
		}
	}
	/+if((isRat(from)||isFloat(from))&&isSubtype(ℚt(from.isClassical()),to))
		return true;+/
	return typeof(return).init;
}

class FixedToVectorConversion: Conversion{
	bool checkLength;
	this(Expression from,VectorTy to,bool checkLength)in{
		assert(isFixedIntTy(from));
		assert(isNoOpConversion(Bool(from.isClassical()),to.next));
	}do{
		this.checkLength=checkLength;
		super(from,to);
	}
}

pragma(inline,true)
Ret!witness fixedToVector(bool witness)(Expression from,Expression to,TypeAnnotationType type){
	if(type<TypeAnnotationType.conversion) return typeof(return).init;
	if(auto fromInt=isFixedIntTy(from)){
		if(isSubtype(vectorTy(Bool(fromInt.isClassical),fromInt.bits),to)||isSubtype(arrayTy(Bool(fromInt.isClassical)),to)){
			static if(witness){
				auto vec=vectorTy(Bool(fromInt.isClassical),fromInt.bits);
				Conversion direct=null;
				enum checkLength=false;
				direct=new FixedToVectorConversion(from,vec,checkLength);
				return trans(direct,typeExplicitConversion!true(vec,to,type));
			}else return true;
		}
		if(type==TypeAnnotationType.coercion) if(auto vec2=cast(VectorTy)to){
			auto vec=vectorTy(Bool(fromInt.isClassical),vec2.num);
			static if(witness){
				if(auto next=typeExplicitConversion!true(vec,to,type))
					return trans(new FixedToVectorConversion(from,vec,true),next);
			}else if(typeExplicitConversion!false(vec,to,type)) return true;
		}
	}
	return typeof(return).init;
}

class VectorToFixedConversion: Conversion{
	bool checkLength;
	this(VectorTy from,Expression to,bool checkLength)in{
		assert(isNoOpConversion(Bool(to.isClassical()),from.next));
		assert(isFixedIntTy(to));
	}do{
		this.checkLength=checkLength;
		super(from,to);
	}
}

pragma(inline,true)
Ret!witness vectorToFixed(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(annotationType<TypeAnnotationType.conversion) return typeof(return).init;
	if(auto toInt=isFixedIntTy(to)){
		if(isSubtype(from,vectorTy(Bool(toInt.isClassical),toInt.bits))||annotationType==TypeAnnotationType.coercion&&isSubtype(from,arrayTy(Bool(toInt.isClassical)))){
			static if(witness){
				auto vec=vectorTy(Bool(toInt.isClassical),toInt.bits);
				Conversion direct=null;
				enum checkLength=false;
				direct=new VectorToFixedConversion(vec,to,checkLength);
				return trans(typeExplicitConversion!true(from,vec,annotationType),direct);
			}else return true;
		}
	}
	return typeof(return).init;
}

class BoolToFixedConversion: Conversion{
	bool allowZero; // n=0 is allowed
	bool checkNonzero; // n≠0 is not known
	this(Expression from,Expression to,bool allowZero,bool checkNonzero)in{
		assert(isNumericTy(from)==NumericType.Bool);
		auto toInt=isFixedIntTy(to);
		assert(!!toInt);
		assert(from.isClassical()==toInt.isClassical);
	}do{
		this.allowZero=allowZero;
		this.checkNonzero=checkNonzero;
		super(from,to);
	}
}

pragma(inline,true)
Ret!witness boolToFixed(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(annotationType<TypeAnnotationType.conversion) return typeof(return).init;
	if(isNumericTy(from)!=NumericType.Bool) return typeof(return).init;
	if(from.isClassical()) return typeof(return).init; // classical 𝔹 converts via ℤtoFixed
	auto toInt=isFixedIntTy(to);
	if(!toInt||toInt.isClassical) return typeof(return).init;
	// consuming `as` conversions are rejected in semantic if n is not statically known to be nonzero
	static if(witness){
		bool isNonzero=isNonzero(toInt.bits,true);
		bool allowZero=annotationType==TypeAnnotationType.conversion&&!isNonzero;
		bool checkZero=!allowZero&&!isNonzero&&annotationType<TypeAnnotationType.punning;
		return new BoolToFixedConversion(from,to,allowZero,checkZero);
	}else return true;
}

class UintToℤmodCoercion: Conversion{
	bool check;
	this(Expression from,Expression to,bool check)in{
		auto zmod2=isℤmodTy(to);
		assert(!zmod2.isStar);
		assert(isUint(from)&&zmod2);
		assert(from.isClassical()==to.isClassical());
		assert(to.isClassical()||!check);
	}do{
		this.check=check;
		super(from,to);
	}
}

class ℤmodToUintCoercion: Conversion{
	bool checkBits=true;
	this(Expression from,Expression to,bool checkBits)in{
		assert(isℤmodTy(from)&&isUint(to));
		assert(from.isClassical()==to.isClassical());
	}do{
		this.checkBits=checkBits;
		super(from,to);
	}
}

class ℤstarToℤmodConversion: Conversion{
	this(Expression from,Expression to)in{
		auto zmod1=isℤmodTy(from),zmod2=isℤmodTy(to);
		assert(zmod1&&zmod2);
		assert(zmod1.isStar&&!zmod2.isStar);
		assert(isEqual(zmod1.N,zmod2.N,null));
		assert(zmod1.isClassical==zmod2.isClassical);
	}do{
		super(from,to);
	}
}

class ℤmodToℤstarCoercion: Conversion{
	bool checkUnit=true;
	this(Expression from,Expression to,bool checkUnit)in{
		auto zmod1=isℤmodTy(from),zmod2=isℤmodTy(to);
		assert(zmod1&&zmod2);
		assert(!zmod1.isStar&&zmod2.isStar);
		assert(isEqual(zmod1.N,zmod2.N,null));
		assert(!checkUnit||zmod1.isClassical);
		assert(zmod1.isClassical==zmod2.isClassical);
	}do{
		this.checkUnit=checkUnit;
		super(from,to);
	}
}


Ret!witness zmodVsUint(bool witness)(Expression from,Expression to,TypeAnnotationType annotationType){
	if(auto zmodFrom=isℤmodTy(from)){
		if(auto zmodTo=isℤmodTy(to)){
			if(zmodFrom.isStar&&!zmodTo.isStar&&isEqual(zmodFrom.N,zmodTo.N,null)){
				if(zmodFrom.isClassical||!zmodTo.isClassical){
					static if(witness){
						if(zmodFrom.isClassical){
							auto tocl=to.getClassical();
							return trans(new ℤstarToℤmodConversion(from,tocl),typeExplicitConversion!witness(tocl,to,annotationType));
						}else return new ℤstarToℤmodConversion(from,to);
					}else return true;
				}
			}
		}
	}
	if(annotationType==TypeAnnotationType.conversion){ // (the residues modulo `2^k` are the values of `uint[k]`, with the same representation)
		static bool sameValues(FixedIntTy uint_,Expression N){
			if(uint_.isSigned) return false;
			auto two=LiteralExp.makeInteger(2);
			two.loc=N.loc;
			auto power=new PowExp(two,uint_.bits);
			power.loc=N.loc;
			power.type=ℕt(true);
			power.setSemCompleted();
			return isEqual(power.eval(),N,null); // (also with known values, e.g., for `ℤmod[n]` after `n:=2^k`)
		}
		auto uintFrom=isFixedIntTy(from),uintTo=isFixedIntTy(to);
		auto zmodFrom=isℤmodTy(from),zmodTo=isℤmodTy(to);
		if(uintFrom&&zmodTo&&!zmodTo.isStar&&(uintFrom.isClassical||!zmodTo.isClassical)&&sameValues(uintFrom,zmodTo.N)){
			static if(witness){
				if(!uintFrom.isClassical) return new UintToℤmodCoercion(from,to,false);
				auto tocl=to.getClassical();
				return trans(new UintToℤmodCoercion(from,tocl,false),typeExplicitConversion!witness(tocl,to,TypeAnnotationType.annotation));
			}else return true;
		}
		if(zmodFrom&&uintTo&&(zmodFrom.isClassical||!uintTo.isClassical)&&sameValues(uintTo,zmodFrom.N)){
			import ast.semantic_:getℤmodTy,preludeTyScope;
			auto nstar=zmodFrom.isStar?getℤmodTy(zmodFrom.N,false,zmodFrom.isClassical,to.loc,preludeTyScope(from)):from; // (as for a coercion)
			static if(witness){
				auto tocl=zmodFrom.isClassical?to.getClassical():to;
				Conversion r=new ℤmodToUintCoercion(nstar,tocl,false);
				if(zmodFrom.isStar) r=trans(typeExplicitConversion!witness(from,nstar,TypeAnnotationType.annotation),r);
				return zmodFrom.isClassical?trans(r,typeExplicitConversion!witness(tocl,to,TypeAnnotationType.annotation)):r;
			}else return true;
		}
	}
	if(annotationType<TypeAnnotationType.coercion) return typeof(return).init;
	if(auto uintFrom=isFixedIntTy(from)){
		if(!uintFrom.isSigned){
			if(auto zmodTo=isℤmodTy(to)){
				if(uintFrom.isClassical || !zmodTo.isClassical){
					if(zmodTo.isStar){
						if(uintFrom.isClassical/+||annotationType>=TypeAnnotationType.punning+/){
							import ast.semantic_:getℤmodTy,preludeTyScope;
							auto nstar=getℤmodTy(zmodTo.N,false,uintFrom.isClassical,to.loc,preludeTyScope(from));
							static if(witness){
								return trans(typeExplicitConversion!witness(from,nstar,annotationType),
								             typeExplicitConversion!witness(nstar,to,annotationType));
							}else return true;
						}
					}else{
						if(uintFrom.isClassical){
							auto tocl=to.getClassical();
							static if(witness){
								return trans(new UintToℤmodCoercion(from,tocl,annotationType==TypeAnnotationType.coercion),
								             typeExplicitConversion!witness(tocl,to,annotationType.annotation));
							}else return true;
						}else if(!zmodTo.isClassical&&annotationType>=TypeAnnotationType.punning){
							static if(witness) return new UintToℤmodCoercion(from,to,false);
							else return true;
						}
					}
				}
			}
		}
	}
	if(auto zmodFrom=isℤmodTy(from)){
		if(auto uintTo=isFixedIntTy(to)){
			if(!uintTo.isSigned && (zmodFrom.isClassical || !uintTo.isClassical)){
				if(zmodFrom.isStar){
					import ast.semantic_:getℤmodTy,preludeTyScope;
					auto nstar=getℤmodTy(zmodFrom.N,false,zmodFrom.isClassical,to.loc,preludeTyScope(from));
					static if(witness){
						return trans(typeExplicitConversion!witness(from,nstar,TypeAnnotationType.annotation),
						             typeExplicitConversion!witness(nstar,to,annotationType));
					}else return true;
				}else{
					static if(witness){
						if(zmodFrom.isClassical){
							auto tocl=to.getClassical();
							return trans(new ℤmodToUintCoercion(from,tocl,annotationType==TypeAnnotationType.coercion),
						             typeExplicitConversion!witness(tocl,to,annotationType.annotation));
						}else return new ℤmodToUintCoercion(from,to,annotationType==TypeAnnotationType.coercion);
					}else return true;
				}
			}
		}
		if(auto zmodTo=isℤmodTy(to)){
			if(!zmodFrom.isStar&&zmodTo.isStar&&isEqual(zmodFrom.N,zmodTo.N,null)){
				if(zmodFrom.isClassical||!zmodTo.isClassical&&annotationType>=TypeAnnotationType.punning){
					static if(witness){
						if(zmodFrom.isClassical){
							auto tocl=to.getClassical(), checkUnit=annotationType==TypeAnnotationType.coercion;
							return trans(new ℤmodToℤstarCoercion(from,tocl,checkUnit),typeExplicitConversion!witness(tocl,to,annotationType));
						}else return new ℤmodToℤstarCoercion(from,to,annotationType==TypeAnnotationType.coercion);
					}else return true;
				}
			}
			if(zmodFrom.isStar>=zmodTo.isStar){
				if(zmodFrom.isClassical||!zmodTo.isClassical){
					static if(witness){
						if(zmodFrom.isClassical){
							auto tocl=to.getClassical(), checkN=annotationType==TypeAnnotationType.coercion;
							return trans(new ℤmodCoercion(from,tocl,checkN),typeExplicitConversion!witness(tocl,to,annotationType));
						}else return new ℤmodCoercion(from,to,annotationType==TypeAnnotationType.coercion);
					}else return true;
				}
			}
		}
	}
	return typeof(return).init;
}

/+
class ParameterizedSubtypeConversion: Conversion{
	struct ParameterConversion{
		Variance variance;
		Conversion conversion;
	}
	ParameterConversion[] parameters;
	this(CallExp from,CallExp to,ParameterConversion[] parameters)in{
		// TODO
	}do{
		this.parameters=parameters;
		super(from,to);
	}
}
+/

Ret!witness typeExplicitConversion(bool witness=false)(Expression from,Expression to,TypeAnnotationType annotationType,Expression stated=null,Expression[] same=null){ // (`stated`: the type of the value that the program states, see `statedType`; `same`: the witnesses of the members at the same values, see `typeExplicitConversionImpl`)
	if(auto r=typeExplicitConversionImpl!witness(from,to,annotationType,stated,same)) return r;
	if(from&&to){ // (through the values of type variables, see `unfoldTypeVariables`)
		if(conditionalTypes){
			auto vfrom=withTypeVariableValues(from),vto=withTypeVariableValues(to);
			if(vfrom !is from||vto !is to) if(auto r=typeExplicitConversionImpl!witness(vfrom,vto,annotationType,stated,same)) return r;
		}
		auto ufrom=unfoldTypeVariables(from),uto=unfoldTypeVariables(to);
		if(ufrom !is from||uto !is to) return typeExplicitConversionImpl!witness(ufrom,uto,annotationType,stated,same);
	}
	return typeof(return).init;
}
private Expression coercionWitness(Expression from,UnionTy to,out UnionTy relabeled){ // (for a coercion of a vector to a union of vectors: the value of the bound variable of its first layer for which the lengths are the same if those of the other layers are `0`, e.g., `m sub n` for `𝔹^m` and `⋃[k:!ℕ]. 𝔹^(n+k)`, which fails if `m<n`)
	if(to.dom!=ℕt(true)||!cast(VectorTy)from&&!cast(TupleTy)from) return null;
	auto n=to.freshName(from);
	auto u=to.relabel(n);
	relabeled=u;
	Id[] others; // (the bound variables of the other layers)
	auto member=u.cod;
	for(auto ut=cast(UnionTy)member;ut;ut=cast(UnionTy)member){
		if(ut.dom!=ℕt(true)&&ut.dom!=Bool(true)) return null;
		auto m=ut.freshName(from,varTy(n,u.dom));
		while(others.canFind(m)) m=m.apos;
		others~=m;
		member=ut.relabel(m).cod;
	}
	enum maxComponents=64;
	bool found=false;
	ℤ factor=1; // (e.g., `2` for `2·i+1`)
	Expression w;
	void subtract(Expression e){ // (`false` if another summand mentions the variable)
		if(auto ae=cast(AddExp)e){
			subtract(ae.e1);
			subtract(ae.e2);
			return;
		}
		if(auto id=cast(Identifier)e){
			if(id.id==n&&!found){ found=true; return; }
			if(others.canFind(id.id)) return;
		}
		if(auto se=cast(NSubExp)e) if(w&&!se.e2.hasFreeVar(n)&&!others.any!(m=>se.e2.hasFreeVar(m))&&se.e2.type&&isSubtype(se.e2.type,ℕt(true))){ // (e.g., for `⋃[n:!ℕ]. 𝔹^4×𝔹^(n sub 3)`)
			auto r=new AddExp(w,se.e2);
			r.loc=e.loc;
			r.type=ℕt(true);
			r.setSemCompleted();
			w=r.eval();
			subtract(se.e1);
			return;
		}
		if(auto me=cast(MulExp)e) foreach(k;0..2){
			auto x=k?me.e2:me.e1,y=k?me.e1:me.e2;
			auto id=cast(Identifier)x;
			auto c=y.asIntegerConstant();
			if(id&&c&&c.get()>0&&(id.id==n&&!found||others.canFind(id.id))){
				if(id.id==n){ found=true; factor=c.get(); }
				return;
			}
		}
		if(!w||e.hasFreeVar(n)||others.any!(m=>e.hasFreeVar(m))||!e.type||!isSubtype(e.type,ℕt(true))){ w=null; return; }
		auto r=new NSubExp(w,e);
		r.loc=e.loc;
		r.type=ℕt(true);
		r.setSemCompleted();
		w=r.eval();
	}
	bool solve(Expression from,Expression member){ // (the first length in `member` that determines the variable, e.g., of the second component for `⋃[k:!ℕ]. 𝔹[]×𝔹^(k+1)`)
		auto fv=cast(VectorTy)from,tv=cast(VectorTy)member;
		if(fv&&tv){
			w=fv.num;
			found=false;
			factor=1;
			subtract(tv.num);
			return found&&w||solve(fv.next,tv.next);
		}
		if(cast(ArrayTy)member) return false;
		auto ft=from.isTupleTy(),tt=member.isTupleTy();
		if(!ft||!tt||ft.length!=tt.length||ft.length>maxComponents) return false;
		return iota(ft.length).any!(i=>solve(ft[i],tt[i]));
	}
	if(!solve(from,member)) return null;
	if(factor!=1){
		auto c=LiteralExp.makeInteger(factor);
		c.loc=w.loc;
		auto r=new IDivExp(w,c);
		r.loc=w.loc;
		r.type=ℕt(true);
		r.setSemCompleted();
		w=r.eval();
	}
	return found&&w&&w.type&&isSubtype(w.type,ℕt(true))?w:null;
}
/// the witness of `ut` for which the registers of the members have the lengths of vectors of bits in `from`, or the other way around, e.g., `k` for the conversion of a value of type `𝔹^k` to `⋃[n:!ℕ]. uint[n]`, or `null`
Expression conversionWitness(Expression from,UnionTy ut,out UnionTy u){
	static Expression asBits(Expression type){
		if(auto it=isFixedIntTy(type)) return vectorTy(Bool(type.isClassical()),it.bits);
		if(auto vt=cast(VectorTy)type){
			auto next=asBits(vt.next);
			return next is vt.next?type:vectorTy(next,vt.num);
		}
		if(auto at=cast(ArrayTy)type){
			auto next=asBits(at.next);
			return next is at.next?type:arrayTy(next);
		}
		if(auto tt=type.isTupleTy()){
			if(tt.length>64) return type;
			auto components=iota(tt.length).map!(i=>asBits(tt[i])).array;
			return iota(tt.length).all!(i=>components[i] is tt[i])?type:tupleTy(components);
		}
		if(auto ut=cast(UnionTy)type){
			auto cod=asBits(ut.cod);
			return cod is ut.cod?type:unionLayer(ut.name,ut.dom,cod);
		}
		return type;
	}
	auto bits=asBits(from);
	auto but=cast(UnionTy)asBits(ut);
	if(!but||bits is from&&but is ut) return null;
	UnionTy v;
	auto r=unionWitness(bits,but,v);
	if(r) u=ut.relabel(v.name);
	return r;
}
private Ret!witness typeExplicitConversionImpl(bool witness=false)(Expression from,Expression to,TypeAnnotationType annotationType,Expression stated=null,Expression[] same=null){
	static if(witness){
		if(isEmpty(from)) return new ExplosionConversion(from,to);
		if(conditionalTypes?convertsToItself(from,to):isNoOpConversion(from,to)) return new NoOpConversion(from,to);
		if(isTypeTy(from)&&isTypeTy(to)&&isSubtype(from,to)) return new TypeConversion(from,to);
	}else if(isEmpty(from)||isSubtype(from,to)) return true; // (as the conversion, also to a union whose witness a value of an empty type does not give, e.g., `⋃[t:!ℕ^2]. 𝔹^t[0]`)
	if(auto ite=conditionalType(to)) return conditionalConversion!witness(ite,from,to,annotationType,same);
	{ // (also where the check for a conversion does not compute it, e.g., for `x coerce !ℕ^k` with `x:⋃[n:!ℕ]. !ℕ^(n+1)`)
		if(auto fu=cast(UnionTy)from){ // (each member, whose bound variables are the witnesses of the members of the layers of `to` at the same values, as for `UnionTy.isSubtypeImpl`)
			auto n=fu.freshName([to]~same);
			auto u=fu.relabel(n);
			if(auto r=typeExplicitConversion!witness(u.cod,to,annotationType,null,same~varTy(n,u.dom))){
				static if(witness) return new UnionUnpackConversion(from,to,u,r,annotationType,same);
				else return true;
			}
		}else if(auto tu=cast(UnionTy)to){ // (a member of `to`: not for a union, whose members the conversion of each member above converts to members of `to` with these witnesses, rather than all with the same witness, as this would, after it, which would double the time with each layer of `from` where the conversion fails)
			UnionTy u;
			auto rest=same.length?same[1..$]:null;
			if(auto w=unionWitness(from,tu,u,null,stated,same))
				if(auto r=typeExplicitConversion!witness(from,u.cod.substitute(u.name,w),annotationType,null,rest)){
					static if(witness) return new UnionPackConversion(from,to,w,r);
					else return true;
				}
			if(annotationType==TypeAnnotationType.coercion) if(auto w=coercionWitness(from,tu,u))
				if(auto r=typeExplicitConversion!witness(from,u.cod.substitute(u.name,w),annotationType,null,rest)){
					static if(witness) return new UnionPackConversion(from,to,w,r);
					else return true;
				}
			if(annotationType>=TypeAnnotationType.conversion) if(auto w=conversionWitness(from,tu,u))
				if(auto r=typeExplicitConversion!witness(from,u.cod.substitute(u.name,w),annotationType,null,rest)){
					static if(witness) return new UnionPackConversion(from,to,w,r);
					else return true;
				}
			if(same.length&&same[0].type&&isSubtype(same[0].type,tu.dom)){ // (the member at the same value also where it converts without being a subtype, e.g., for `⋃[a:*]. !a × (a !→ a)`, where unification does not find `a`)
				auto m=tu.freshName(from,same[0]);
				auto v=tu.relabel(m);
				auto member=v.cod.substitute(m,same[0]);
				auto fv=cast(VectorTy)from,mv=cast(VectorTy)member;
				if(!fv||!mv||fv.num==mv.num) if(auto r=typeExplicitConversion!witness(from,member,annotationType,null,rest)){ // (not where a coercion would change the length, e.g., of an array to a member of `⋃[k:!ℕ]. 𝔹^(n·k)`)
					static if(witness) return new UnionPackConversion(from,to,same[0],r);
					else return true;
				}
			}
			if(auto at=cast(ArrayTy)from){
				auto v=arrayUnion(at,[to]~same);
				if(auto r=typeExplicitConversion!witness(v.cod,to,annotationType,null,[cast(Expression)varTy(v.name,v.dom)])){
					static if(witness) return new UnionUnpackConversion(from,to,v,r,annotationType,[]);
					else return true;
				}
			}
		}
	}
	if(auto ite=conditionalType(from)) return conditionalConversion!witness(ite,from,to,annotationType,same);
	static if(witness){
		if(from.isClassical()&&!to.isClassical()){
			auto cto=to.getClassical();
			if(auto r=typeExplicitConversion!true(from,cto,annotationType))
				return trans(r,new QuantumPromotion(cto,to));
		}
		if(auto r=functionToFunction!true(from,to,annotationType)) return r;
	}
	if(auto r=numericToNumeric!witness(from,to,annotationType)) return r;
	if(annotationType>=annotationType.conversion){
		if(auto r=ℤtoFixed!witness(from,to,annotationType)) return r;
		if(auto r=fixedToNumeric!witness(from,to,annotationType)) return r;
		if(auto r=fixedToVector!witness(from,to,annotationType)) return r;
		if(auto r=vectorToFixed!witness(from,to,annotationType)) return r;
		if(auto r=boolToFixed!witness(from,to,annotationType)) return r;
	}
	if(auto r=tupleToTuple!witness(from,to,annotationType)) return r;
	if(auto r=unmultiplex!witness(from,to,annotationType)) return r;
	if(auto r=zmodVsUint!witness(from,to,annotationType)) return r;
	if(annotationType>=annotationType.coercion){
		if(isEmpty(to)){
			static if(witness) return new ImplosionCoercion(from,to);
			else return true;
		}
	}
	if(annotationType==TypeAnnotationType.punning)
		return annotationPun!witness(from,to,annotationType);
	return typeof(return).init;
}
bool isLiteral(Expression expr){
	auto lit=cast(LiteralExp)expr, negLit=cast(UMinusExp)expr?cast(LiteralExp)(cast(UMinusExp)expr).e:null;
	return lit||negLit;
}
bool annotateLiteral(Expression expr, Expression type){
	auto lit=cast(LiteralExp)expr, negLit=cast(UMinusExp)expr?cast(LiteralExp)(cast(UMinusExp)expr).e:null;
	if(!lit&&!negLit) return false;
	bool check(){
		if(isSubtype(expr.type,ℕt(false))&&isFixedIntTy(type))
			return true;
		if(isSubtype(expr.type,ℤt(false))&&isInt(type))
			return true;
		if(isSubtype(expr.type,ℤt(false)))
			if(auto zmod=isℤmodTy(type))
				if(!zmod.isStar||lit&&lit.isOne()||negLit&&negLit.isOne())
					return true;
		if(isSubtype(expr.type,ℝ(false))&&(isRat(type)||isFloat(type)))
			return true;
		return false;
	}
	if(!check()) return false;
	auto ltype=type.getClassical();
	if(negLit){
		import ast.semantic_:minusType;
		assert(minusType(ltype)==ltype);
		negLit.type=ltype;
	}
	expr.type=ltype;
	return true;
}
Ret!witness explicitConversion(bool witness=false)(Expression expr,Expression type,TypeAnnotationType annotationType,Expression stated=null){ // (`stated`: the type of `expr` that the program states, see `statedType`)
	assert(expr.type);
	assert(expr.type.isSemEvaluated());
	assert(type);
	assert(type.isSemEvaluated());
	if(annotationType==TypeAnnotationType.punning) return typeExplicitConversion!witness(expr.type,type,annotationType,stated);
	if(annotateLiteral(expr,type)){
		static if(witness) return refl(type);
		else return true;
	}
	if(auto r=typeExplicitConversion!witness(expr.type,type,annotationType,stated)) return r;
	return componentwiseExplicitConversion!witness(expr,type,annotationType);
}
private Ret!witness componentwiseExplicitConversion(bool witness)(Expression expr,Expression type,TypeAnnotationType annotationType){ // (of the components of a tuple or vector, see `explicitConversion`: in a function of its own, as its closures make it allocate its frame, also for each component, e.g., for the entries of a large table)
	Expression[] es;
	bool isVec=false;
	if(auto tpl1=cast(TupleExp)expr) es=tpl1.e;
	if(auto vec1=cast(VectorExp)expr){
		es=vec1.e;
		isVec=true;
	}
	if(es.length){
		Expression ety2=null;
		void update(){
			assert(!isVec||ety2);
			expr.type=isVec?vectorTy(ety2,es.length):tupleTy(es.map!(e=>e.type).array);
		}
		if(auto tpl2=type.isTupleTy()){
			if(es.length!=tpl2.length) return typeof(return).init;
			if(isVec){
				ety2=tpl2.length?tpl2[0]:bottom;
				foreach(ty;iota(1,tpl2.length).map!(i=>tpl2[i]))
					ety2=meetTypes(ety2,ty);
			}
			if(!isVec||ety2){
				auto next=iota(es.length).map!(i=>explicitConversion!witness(es[i],isVec?ety2:tpl2[i],annotationType));
				static if(witness){
					auto elements=next.array;
					update();
					if(elements.all!(x=>!!x)){
						if(elements.all!(x=>!!cast(NoOpConversion)x)) return new NoOpConversion(expr.type);
						return new TupleConversion(expr.type,type,elements);
					}
				}else if(next.all){
					update();
					return true;
				}
			}
		}
		if(auto arr2=cast(ArrayTy)type){
			ety2=arr2.next;
			auto next=iota(es.length).map!(i=>explicitConversion!witness(es[i],arr2.next,annotationType));
			static if(witness){
				auto elements=next.array;
				update();
				if(elements.all!(x=>!!x)){
					auto nvec2=vectorTy(arr2.next, es.length);
					return trans(new TupleConversion(expr.type,nvec2,elements),new VectorToArrayConversion(nvec2,arr2));
				}
			}else if(next.all){
				update();
				return true;
			}
		}
		if(auto vec2=cast(VectorTy)type){
			ety2=vec2.next;
			bool checkLength=annotationType==TypeAnnotationType.coercion;
			bool ok=checkLength;
			if(witness||!ok){
				auto len=LiteralExp.makeInteger(es.length);
				len.loc=expr.loc;
				auto eq=mk!EqExp(expr.loc,len,vec2.num);
				eq.type=Bool(true);
				eq.setSemCompleted();
				bool proven=eq.eval()==LiteralExp.makeBoolean(1);
				if(proven) checkLength=false;
				ok|=proven;
			}
			if(ok){
				auto next=iota(es.length).map!(i=>explicitConversion!witness(es[i],vec2.next,annotationType));
				static if(witness){
					auto elements=next.array;
					update();
					if(elements.all!(x=>!!x)){
						auto nvec2=vectorTy(vec2.next, es.length);
						return trans(new TupleConversion(expr.type,nvec2,elements),new VectorConversion(nvec2,vec2,refl(vec2.next),checkLength));
					}
				}else if(next.all){
					update();
					return true;
				}
			}
		}
	}
	return typeof(return).init;
}


private noreturn unknownConvError(T...)(Conversion conv,auto ref T args){
	assert(0,text("unknown conversion: ",conv?typeid(conv):null," ",conv));
}
auto dispatchConversion(alias f,alias default_=unknownConvError,T...)(Conversion conv,auto ref T args){
	import core.lifetime:forward;
	// TODO: implement without cast cascade
	if(auto econv=cast(ExplosionConversion)conv) return f(econv,forward!args);
	if(auto icoer=cast(ImplosionCoercion)conv) return f(icoer,forward!args);
	if(auto nconv=cast(NoOpConversion)conv) return f(nconv,forward!args);
	if(auto tconv=cast(TransitiveConversion)conv) return f(tconv,forward!args);
	if(auto tconv=cast(TypeConversion)conv) return f(tconv,forward!args);
	if(auto uconv=cast(UnionPackConversion)conv) return f(uconv,forward!args);
	if(auto cconv=cast(ConditionalConversion)conv) return f(cconv,forward!args);
	if(auto uconv=cast(UnionUnpackConversion)conv) return f(uconv,forward!args);
	if(auto qprom=cast(QuantumPromotion)conv) return f(qprom,forward!args);
	if(auto nconv=cast(NumericConversion)conv) return f(nconv,forward!args);
	if(auto ncoer=cast(NumericCoercion)conv) return f(ncoer,forward!args);
	if(auto tconv=cast(TupleConversion)conv) return f(tconv,forward!args);
	if(auto vconv=cast(VectorConversion)conv) return f(vconv,forward!args);
	if(auto vconv=cast(VectorToArrayConversion)conv) return f(vconv,forward!args);
	if(auto aconv=cast(ArrayToVectorConversion)conv) return f(aconv,forward!args);
	if(auto aconv=cast(ArrayConversion)conv) return f(aconv,forward!args);
	if(auto uconv=cast(UnmultiplexConversion)conv) return f(uconv,forward!args);
	if(auto fconv=cast(FunctionConversion)conv) return f(fconv,forward!args);
	if(auto anpun=cast(AnnotationPun)conv) return f(anpun,forward!args);
	if(auto zconv=cast(ℤtoFixedConversion)conv) return f(zconv,forward!args);
	if(auto uconv=cast(UintToℕConversion)conv) return f(uconv,forward!args);
	if(auto iconv=cast(IntToℤConversion)conv) return f(iconv,forward!args);
	if(auto fconv=cast(FixedToVectorConversion)conv) return f(fconv,forward!args);
	if(auto vconv=cast(VectorToFixedConversion)conv) return f(vconv,forward!args);
	if(auto bconv=cast(BoolToFixedConversion)conv) return f(bconv,forward!args);
	if(auto zconv=cast(ℤmodCoercion)conv) return f(zconv,forward!args);
	if(auto zconv=cast(ℤtoℤmodConversion)conv) return f(zconv,forward!args);
	if(auto zconv=cast(ℤmodToℕConversion)conv) return f(zconv,forward!args);
	if(auto uconv=cast(UintToℤmodCoercion)conv) return f(uconv,forward!args);
	if(auto zconv=cast(ℤmodToUintCoercion)conv) return f(zconv,forward!args);
	if(auto zconv=cast(ℤstarToℤmodConversion)conv) return f(zconv,forward!args);
	if(auto zconv=cast(ℤmodToℤstarCoercion)conv) return f(zconv,forward!args);
	// if(auto pconv=cast(ParameterizedSubtypeConversion)conv) return f(pconv,forward!args);
	return default_(conv,forward!args);
}
