// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.type;
import astopt;
import std.format: format;

enum CaptureAnnotation{
	none,
	const_,
	moved,
	once,
	spent,
}

static if(language==silq){
	enum Annotation{
		none,
		mfree,
		qfree,
	}
	enum deterministic=Annotation.mfree;
	enum pure_=Annotation.qfree;
}else static if(language==psi){
	enum Annotation{
		none,
		pure_,
		mfree=pure_, // (for code shared with Silq)
		qfree=pure_, // (for code shared with Silq)
	}
	enum deterministic=Annotation.pure_;
	enum pure_=Annotation.pure_;
}

import std.array, std.algorithm, std.conv;
import std.functional, std.range;
import ast.expression, ast.declaration, util;
import ast.modules: isInPrelude;
import ast.scope_: Scope, TypeTransition;
import util: MapX, MapSX;

// The type constructors below share one instance per distinct argument list.
// std.functional.memoize would keep every instance for the life of the
// process, which a long-running host cannot afford: each check builds fresh
// types (a 𝔹^n for each new n), so each check would leave its syntax tree
// reachable from the cache. These caches can be dropped between checks with
// clearTypeCaches. A one-shot compile never does, and behaves as before.
private void function()[] typeCacheClearers;

void clearTypeCaches(){
	foreach(clear;typeCacheClearers) clear();
}

private template memoize(alias fun){
	import std.traits: Parameters, ReturnType;
	import std.typecons: Tuple;
	alias Args=Tuple!(Parameters!fun);
	MapSX!(Args,ReturnType!fun) cache;
	bool registered=false;
	ReturnType!fun memoize(Parameters!fun args){
		if(!registered){
			registered=true;
			typeCacheClearers~=function(){ cache.clear(); };
		}
		auto key=Args(args);
		if(auto r=cache.getPtr(key)) return *r;
		auto r=fun(args);
		cache[key]=r;
		return r;
	}
}

enum NumericType{
	none,
	Bool,
	ℕt,
	ℤt,
	ℚt,
	ℝ,
	ℂ,
}

NumericType isNumericTy(Expression t){
	if(!t) return NumericType.none;
	t=unfoldTypeVariable(t);
	auto ty = cast(NumericTy)t;
	if(!ty) return NumericType.none;
	return ty.nty;
}

struct FixedIntTy {
	Expression bits;
	bool isSigned, isClassical;

	bool opCast(T: bool)() const pure @safe nothrow {
		return !!bits;
	}
}

FixedIntTy isFixedIntTy(Expression e){
	assert(e&&e.isSemEvaluated());
	e=unfoldTypeVariable(e);
	auto ce=cast(CallExp)e;
	if(!ce || !ce.isSquare) return FixedIntTy();
	auto bits=ce.arg;
	bool isClassical=ce.isClassical_;

	auto id=cast(Identifier)ce.e;
	if(!id||!id.meaning||!isInPrelude(id.meaning)) return FixedIntTy();

	bool isSigned;
	switch(id.name){
		case "int":
			isSigned=true;
			break;
		case "uint":
			isSigned=false;
			break;
		default:
			return FixedIntTy();
	}
	return FixedIntTy(bits, isSigned, isClassical);
}

bool isInt(Expression e){
	if(auto ty=isFixedIntTy(e)) return ty.isSigned;
	else return false;
}
bool isUint(Expression e){
	if(auto ty=isFixedIntTy(e)) return !ty.isSigned;
	else return false;
}

struct ℤmodTy{
	Expression N;
	bool isStar,isClassical;
	bool opCast(T:bool)(){
		return !!N;
	}
}

ℤmodTy isℤmodTy(Expression e){
	assert(e&&e.isSemEvaluated());
	e=unfoldTypeVariable(e);
	auto ce=cast(CallExp)e;
	if(!ce||!ce.isSquare) return ℤmodTy();
	auto id=cast(Identifier)ce.e;
	if(!id||!id.meaning||!isInPrelude(id.meaning)) return ℤmodTy();
	bool isStar=id.name=="ℤstar";
	if(!isStar&&id.name!="ℤmod") return ℤmodTy();
	auto N=ce.arg;
	auto isClassical=ce.isClassical_;
	return ℤmodTy(N,isStar,isClassical);
}


string preludeNumericTypeName(Expression e){
	auto ce=cast(CallExp)e;
	if(!ce || !ce.isSquare) return null;
	auto id=cast(Identifier)ce.e;
	if(!id||!id.meaning||!isInPrelude(id.meaning)) return null;
	return id.name;
}

bool isFloat(Expression e){ return preludeNumericTypeName(e)=="float"; }
bool isRat(Expression e){ return preludeNumericTypeName(e)=="rat"; }

bool isSubtype(Expression lhs,Expression rhs,EqualityContext* ctx=null){
	if(lhs) if(auto tt=cast(TypeTy)rhs){ // (e.g., `isTypeTy(𝔹)`)
		if(lhs.isLeafType()) return tt.hasLeafSubtype(lhs);
		if(lhs.isStructuredType()) return false;
	}
	return isSubtypeUncached(lhs,rhs,ctx);
}
private bool isSubtypeUncached(Expression lhs,Expression rhs,EqualityContext* ctx,Expression[] same=null){ // (`same`: see `UnionTy.isSubtypeImpl`)
	if(isSubtypeShallow(lhs,rhs,ctx,same)) return true;
	if(lhs&&rhs){ // (through the values of type variables, see `unfoldTypeVariables`)
		if(conditionalTypes&&!keepsConditions){
			auto vl=withTypeVariableValues(lhs),vr=withTypeVariableValues(rhs);
			if((vl !is lhs||vr !is rhs)&&isSubtypeShallow(vl,vr,ctx,same)) return true;
		}
		auto ul=unfoldTypeVariables(lhs),ur=unfoldTypeVariables(rhs);
		if(ul !is lhs||ur !is rhs) return isSubtypeShallow(ul,ur,ctx,same);
	}
	return false;
}
private bool isSubtypeShallow(Expression lhs,Expression rhs,EqualityContext* ctx,Expression[] same=null){
	if(!lhs||!rhs) return false;
	assert(lhs.isSemEvaluated());
	assert(rhs.isSemEvaluated());
	if(lhs is rhs) return true;
	if(conditionalTypes){ // (for each value of the condition)
		if(auto ite=conditionalType(rhs)) return isEmpty(lhs)||isEqual(lhs,rhs,ctx)||only(true,false).all!(k=>isSubtype(underCondition(lhs,ite.cond,k),branchType(ite,k),ctx));
		if(!cast(UnionTy)rhs) if(auto ite=conditionalType(lhs)) return only(true,false).all!(k=>isSubtype(branchType(ite,k),underCondition(rhs,ite.cond,k),ctx));
	}
	auto lhsClassical=lhs.isClassical(),rhsClassical=rhs.isClassical();
	if(lhsClassical&&!rhsClassical&&!isEmpty(lhs)) { // (empty types are classical, but may have quantum components)
		rhs = rhs.getClassical();
		if(!rhs) return false;
		if(lhs is rhs) return true;
	} else if(!lhsClassical&&rhsClassical&&!isUnit(rhs)) { // (a unit type is classical, and may be equal to a type that is not classical by its form, by the known values of the variables that this type mentions, e.g., `𝔹^n` and `𝔹^0` after `n:=0`, see `VectorTy.isSubtypeImpl`)
		return false;
	}
	if(auto ru=cast(UnionTy)rhs) if(!cast(UnionTy)lhs) return isEmpty(lhs)||isSubtypeOfUnion(lhs,ru,ctx,same); // (an empty type is a subtype also of a union, whose witness its values, of which there are none, need not give, e.g., `⊥` of `⋃[n:!ℕ]. 𝔹^n`, as for conversions, see `ast.conversion.typeExplicitConversionImpl`)
	return lhs.isSubtypeImpl(rhs,ctx);
}

bool mentionsNegative(Expression type){ // (a difference in a size of `type` that is negative by the known values: only code that does not run can have such a type, see `ast.semantic_.contradicted`, and code that runs cannot evaluate it, so that a merge takes the type of the other branch, e.g., `𝔹^1` and not `𝔹^((1-2)+2)`)
	foreach(x;type.subexpressions){
		Expression e1=null,e2=null;
		if(auto se=cast(SubExp)x){ if(se.type&&isSubtype(se.type,ℕt(true))) e1=se.e1,e2=se.e2; }
		else if(auto nse=cast(NSubExp)x) e1=nse.e1,e2=nse.e2;
		else if(auto tae=cast(TypeAnnotationExp)x){ // (its evaluated form, `-1 coerce !ℕ`)
			if(tae.type&&isSubtype(tae.type,ℕt(true))) if(auto c=tae.e.asIntegerConstant()) if(c.get()<0) return true;
		}
		if(!e1) continue;
		auto a=knownForm(e1,null).eval().asIntegerConstant(),b=knownForm(e2,null).eval().asIntegerConstant();
		if(a&&b&&a.get()<b.get()) return true;
	}
	return false;
}
private bool combiningTypes=false; // (no witnesses that are `0` without need, as for `⋃[a:!ℕ]. 𝔹^(n+a)` and `⋃[a:!ℕ][b:!ℕ][c:!ℕ]. 𝔹^(n+a+b·c)`, whose join has fewer witnesses: otherwise, the types of a loop could get more of them with each iteration of the analysis, see `BinaryExp.unifySum`)
Expression combineTypes(Expression lhs,Expression rhs,bool meet,EqualityContext* here=null,bool allowQNumeric=false){ // TODO: more general solution // TODO: ⊤/⊥? (`here`: the types are at the same point, where the values in them compare also by the known values of the variables that they mention and the facts, e.g., the lengths of vectors, see `ast.expression.knownValuesEqual`; otherwise by the laws of arithmetic alone, as for merges, where those of the branches do not hold, see `sameLengths`)
	if(!lhs||!rhs) return null;
	if(isEmpty(lhs)) return meet?lhs:rhs;
	if(isEmpty(rhs)) return meet?rhs:lhs;
	if(lhs == rhs) return !meet&&lhs !is rhs&&mentionsNegative(lhs)?rhs:lhs;
	auto combining=combiningTypes;
	combiningTypes=true;
	scope(exit) combiningTypes=combining;
	auto l=lhs.eval(), r=rhs.eval();
	if(isEmpty(lhs)) return meet?lhs:rhs;
	if(isEmpty(rhs)) return meet?rhs:lhs;
	auto result = l.combineTypesImpl(r,meet,here);
	if(!result&&(cast(UnionTy)r&&!cast(UnionTy)l||conditionalType(r)&&!conditionalType(l))) result=r.combineTypesImpl(l,meet,here); // (see `UnionTy.combineTypesImpl` and `IteExp.combineTypesImpl`)
	if(!result){ // (through the values of type variables, see `unfoldTypeVariables`)
		import ast.semantic_:withJoinedSizes;
		if(isSubtype(l,r,here)) return meet?lhs:here?rhs:withJoinedSizes(rhs,[lhs]);
		if(isSubtype(r,l,here)) return meet?rhs:here?lhs:withJoinedSizes(lhs,[rhs]);
		auto ul=unfoldTypeVariables(l),ur=unfoldTypeVariables(r);
		if(ul !is l||ur !is r) result=ul.combineTypesImpl(ur,meet,here);
	}
	if(!allowQNumeric && isQNumeric(result)) return null;
	return meet?result:withoutLayers(result);
}

Expression joinTypes(Expression lhs,Expression rhs,EqualityContext* here=null){
	return combineTypes(lhs,rhs,false,here);
}
/// as `joinTypes`, but members of unions that the analysis opened have the join of the unions if they have no other one, e.g., `⋃[k:!ℕ]. !uint[k]` for `!uint[k₍₀₎]` and `!uint[k₍₁₎]` (`bound`: further variables whose values the unions can keep)
Expression joinMembers(Expression lhs,Expression rhs,EqualityContext* here=null,scope bool delegate(Declaration) bound=null){
	if(auto r=joinTypes(lhs,rhs,here)) return r;
	static if(language==silq){
		if(!lhs||!rhs) return null;
		bool packed(Declaration d){ return isUnionWitness(d)||d.name&&d.getName.canFind("₍")||bound&&bound(d); } // (also a variable that the lowering of a loop declares for a witness)
		auto l=eliminateVariables(lhs,&packed,&packed),r=eliminateVariables(rhs,&packed,&packed);
		if(!l||!r) return null;
		if(l !is lhs||r !is rhs) if(auto j=joinTypes(l,r,here)) return j;
		static bool hasUnion(Expression type){ return type.subexpressions.any!(x=>!!cast(UnionTy)x); }
		return hasUnion(l)||hasUnion(r)?joinTypes(withAnyWidths(l),withAnyWidths(r),here):null; // (not for integers of different widths otherwise, e.g., `!uint[2]` and `!uint[3]`)
	}else return null;
}
static if(language==silq) private Expression withAnyWidths(Expression type){ // (a supertype with unions over all widths of integers, e.g., `⋃[k:!ℕ]. uint[k]` for `uint[n+1]`)
	if(isFixedIntTy(type)){
		auto ce=cast(CallExp)type;
		if(!ce) return type;
		auto name=Id.s!"k";
		auto cod=new CallExp(ce.e,varTy(name,ℕt(true)),ce.isSquare,ce.isClassical_);
		cod.loc=ce.loc;
		cod.type=ce.type;
		cod.setSemEvaluated();
		return unionTy(name,ℕt(true),cod);
	}
	if(auto ut=cast(UnionTy)type) return unionOf(ut.name,ut.dom,withAnyWidths(ut.cod));
	if(auto vt=cast(VectorTy)type) return vectorTy(withAnyWidths(vt.next),vt.num);
	if(auto at=cast(ArrayTy)type) return arrayTy(withAnyWidths(at.next));
	if(auto tt=cast(TupleTy)type) return mapComponents!withAnyWidths(tt);
	return type;
}
Expression meetTypes(Expression lhs,Expression rhs,EqualityContext* here=null){
	return combineTypes(lhs,rhs,true,here);
}

abstract class Type: Expression{
	override @property string kind(){ return "type"; }
	override string toString(){ return "T"; }
	override Annotation getAnnotation(){ return pure_; }
}

class NumericTy: Type{
	private NumericType nty;
	static if(language==silq) {
		private bool classical;
		private this(NumericType nty, bool classical){
			assert(nty);
			assert(!theNumeric[nty][classical]);
			this.nty = nty;
			this.classical = classical;
			this.type = classical ? ctypeTy() : nty == NumericType.Bool ? qtypeTy() : qnumericTy();
			setSemEvaluated();
		}
	} else {
		private enum classical=true;
		private this(NumericType nty) {
			assert(!theNumeric[nty]);
			this.nty = nty;
			this.type = typeTy();
			setSemEvaluated();
		}
	}
	override NumericTy getClassical(){
		if(this.classical) return this;
		return numericTy(this.nty, true);
	}
	override NumericTy getQuantum(){
		if(!this.classical) return this;
		return numericTy(this.nty, false);
	}
	override Expression combineTypesImpl(Expression r, bool meet, EqualityContext* here){
		auto ty = cast(NumericTy)r;
		if(!ty) return null;
		if(meet) return numericTy(min(nty, ty.nty), classical || ty.classical);
		return numericTy(max(nty, ty.nty), classical && ty.classical);
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		auto ty = cast(NumericTy)r;
		if(!ty) return false;
		assert(ty !is this);
		return nty <= ty.nty && classical >= ty.classical;
	}
	override string toString(){
		size_t i = 1;
		static if(language==silq) {
			i = !classical;
		}
		final switch(nty) {
			case NumericType.none: assert(0);
			case NumericType.Bool: return "!𝔹"[i..$];
			case NumericType.ℕt: return "!ℕ"[i..$];
			case NumericType.ℤt: return "!ℤ"[i..$];
			case NumericType.ℚt: return "!ℚ"[i..$];
			case NumericType.ℝ: return "!ℝ"[i..$];
			case NumericType.ℂ: return "!ℂ"[i..$];
		}
	}
	override bool isLeafType(){ return true; }
	mixin AtomicType;
}
static if(language==silq) private NumericTy[2][7] theNumeric;
else private NumericTy[7] theNumeric;

NumericTy Bool(bool classical=true){
	return numericTy(NumericType.Bool, classical);
}

NumericTy ℕt(bool classical=true){
	return numericTy(NumericType.ℕt, classical);
}

NumericTy ℤt(bool classical=true){
	return numericTy(NumericType.ℤt, classical);
}

NumericTy ℚt(bool classical=true){
	return numericTy(NumericType.ℚt, classical);
}

NumericTy ℝ(bool classical=true){
	return numericTy(NumericType.ℝ, classical);
}

NumericTy ℂ(bool classical=true){
	return numericTy(NumericType.ℂ, classical);
}

NumericTy numericTy(NumericType which, bool classical){
	if(!which) return null;
	static if(language==silq){
		return theNumeric[which][classical] ? theNumeric[which][classical] : (theNumeric[which][classical] = new NumericTy(which, classical));
	} else {
		return theNumeric[which] ? theNumeric[which] : (theNumeric[which] = new NumericTy(which));
	}
}


class AggregateTy: Type{
	DatDecl decl;
	static if(language==silq){
		bool classical;
		private AggregateTy classicalTy;
		private AggregateTy quantumTy;
	}else enum classical=true;
	this(DatDecl decl,bool classical,AggregateTy classicalTy=null,AggregateTy quantumTy=null){
		if(!classical) assert(decl.isQuantum);
		this.decl=decl;
		static if(language==silq){
			this.classical=classical;
			if(classical) this.classicalTy=this;
			else this.classicalTy=classicalTy?classicalTy:New!AggregateTy(decl,true,null,decl.isQuantum?this:null);
			if(decl.isQuantum){
				if(!classical) this.quantumTy=this;
				else this.quantumTy=quantumTy?quantumTy:New!AggregateTy(decl,false,this,null);
			}
		}
		this.type=typeTy(); // TODO
		setSemEvaluated();
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		if(auto r=cast(AggregateTy)rhs)
			return decl is r.decl && classical==r.classical;
		return false;
	}
	override string toString(){
		return decl&&decl.name?decl.name.name:"<anonymous aggregate>";
	}
	override AggregateTy getClassical(){
		static if(language==silq) return classicalTy;
		else return this;
	}
	override AggregateTy getQuantum(){
		static if(language==silq) return quantumTy;
		else return this;
	}

	mixin AtomicType;
}

class ContextTy: Type{
	static if(language==silq) private bool classical;
	else private enum classical=true;
	private this(bool classical){
		static if(language==silq) this.classical=classical;
		this.type = classical ? ctypeTy() : typeTy();
		setSemEvaluated();
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(ContextTy)rhs;
		return r&&r.classical==classical;
	}
	override string toString(){
		static if(language==silq) return (classical?"!":"")~"`Ctx";
		else return "`Ctx";
	}
	override ContextTy getClassical(){
		return contextTy(true);
	}
	override bool isLeafType(){ return true; }
	mixin AtomicType;
}
static if(language==silq) private ContextTy[2] theContextTy;
else private ContextTy theContextTy;
ContextTy contextTy(bool classical=true){
	static if(language==silq) return theContextTy[classical]?theContextTy[classical]:(theContextTy[classical]=new ContextTy(classical));
	else return theContextTy?theContextTy:(theContextTy=new ContextTy(true));
}


final class BottomTy: Type{
	this(){
		type = etypeTy;
		setSemEvaluated();
	}
	override string toString(){
		return "⊥";
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		return !!cast(BottomTy)rhs;
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		return true;
	}
	override Expression combineTypesImpl(Expression r,bool meet,EqualityContext* here){
		return meet?this:r;
	}
	override BottomTy getClassical(){
		return this;
	}
	override bool isLeafType(){ return true; }
	mixin AtomicType;
}
private BottomTy theBottomTy;
BottomTy bottom(){
	return theBottomTy?theBottomTy:(theBottomTy=new BottomTy());
}


class ClassicalTy: Expression{
	Expression inner;
	this(Expression inner){
		this.inner = inner;
	}
	override string toString(){
		return "!" ~ inner.toString();
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(ClassicalTy)rhs;
		if(!r) return false;
		return isEqual(inner,r.inner,&ctx);
	}
	override ClassicalTy copyImpl(CopyArgs args){
		return new ClassicalTy(inner.copy(args));
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(inner);
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		return new ClassicalTy(inner.substitute(subst,tt));
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		assert(false);
	}
	override Annotation getAnnotation(){
		return pure_;
	}
	override Expression evalImpl(){
		return inner.eval().getClassical();
	}
}


struct ComponentRun{ // (`count` consecutive components of type `type`, see `ITupleTy.runs`)
	Expression type;
	size_t count;
}
interface ITupleTy{
	@property size_t length();
	@property ComponentRun[] runs(); // (the types of the components: the work for a long vector, or for a long tuple that an update of a component of a vector makes of it, does not have to grow with the length)
	Expression opIndex(size_t i);
	Expression opSlice(size_t l,size_t r);
}
struct ComponentPairs{ // (see `componentPairs`)
	private ComponentRun[] a,b;
	private size_t usedA,usedB; // (of the components of the first runs)
	@property bool empty(){ return !a.length||!b.length; }
	@property auto front(){ import std.typecons:tuple; return tuple!("a","b","count")(a[0].type,b[0].type,min(a[0].count-usedA,b[0].count-usedB)); }
	void popFront(){
		auto count=front.count;
		usedA+=count, usedB+=count;
		if(usedA==a[0].count) a=a[1..$], usedA=0;
		if(usedB==b[0].count) b=b[1..$], usedB=0;
	}
}
ComponentPairs componentPairs(ComponentRun[] a,ComponentRun[] b){ return ComponentPairs(a,b); } // (the pairs of the types of corresponding components, with the numbers of consecutive components that have them)
ComponentPairs componentPairs(ITupleTy a,ITupleTy b){ return componentPairs(a.runs,b.runs); }
ComponentRun[] uniformRuns(Expression type,size_t length){ return length?[ComponentRun(type,length)]:[]; } // (of `length` components of type `type`)
Expression mapComponents(alias f)(ITupleTy tt){ // (the type of tuples with the component types `f(t)`, or `null` where it is `null` for one of them)
	ComponentRun[] runs;
	foreach(run;tt.runs){
		auto type=f(run.type);
		if(!type) return null;
		runs~=ComponentRun(type,run.count);
	}
	return tupleOfRuns(runs);
}
Expression mapComponents(alias f)(ITupleTy a,ITupleTy b){ // (as above, for corresponding components)
	ComponentRun[] runs;
	foreach(pair;componentPairs(a,b)){
		auto type=f(pair.a,pair.b);
		if(!type) return null;
		runs~=ComponentRun(type,pair.count);
	}
	return tupleOfRuns(runs);
}
Expression mapChanged(alias f)(TupleTy tt){ // (as `mapComponents`, but `tt` itself if `f` changes no type)
	ComponentRun[] runs;
	bool changed=false;
	foreach(run;tt.runs){
		auto type=f(run.type);
		if(!type) return null;
		changed|=type !is run.type;
		runs~=ComponentRun(type,run.count);
	}
	return changed?tupleOfRuns(runs):tt;
}
Expression combineComponents(ITupleTy tt,Expression type,bool meet=false,EqualityContext* here=null){ // (the join, or the meet, of `type` and the types of all components, or `null`)
	foreach(run;tt.runs){
		if(!type) break;
		type=combineTypes(type,run.type,meet,here);
	}
	return type;
}
private ComponentRun[] slicedRuns(ComponentRun[] runs,size_t l,size_t r){ // (of the components `l..r`)
	ComponentRun[] slice;
	size_t start=0;
	foreach(run;runs){
		auto first=max(l,start),last=min(r,start+run.count);
		if(first<last) slice~=ComponentRun(run.type,last-first);
		start+=run.count;
	}
	return slice;
}
Expression replaceComponents(ITupleTy tt,size_t l,size_t r,ComponentRun[] by){ // (`tt`, but with the component types `by` for the components `l..r`)
	return tupleOfRuns(slicedRuns(tt.runs,0,l)~by~slicedRuns(tt.runs,r,tt.length));
}

class TupleTy: Type,ITupleTy{
	private ComponentRun[] runs_;
	private size_t length_;
	private size_t[] ends; // (of the runs, if they have more than one component)
	private Expression[] listed;
	override ITupleTy isTupleTy(){ return this; }
	override bool isStructuredType(){ return true; }
	@property size_t length(){ return length_; }
	@property ComponentRun[] runs(){ return runs_; }
	@property Expression[] types(){ // (one by one, for code that has to go through all components anyway)
		if(!isSemEvaluated()) return runs_.map!(run=>run.type.repeat(run.count)).joiner.array;
		if(listed.length!=length) listed=runs_.map!(run=>run.type.repeat(run.count)).joiner.array;
		return listed;
	}
	Expression opIndex(size_t i){
		if(!ends.length) return runs_[i].type;
		return runs_[ends.assumeSorted.lowerBound(i+1).length].type;
	}
	Expression opSlice(size_t l,size_t r)in{
		assert(l<=r&&r<=length);
	}do{
		return tupleOfRuns(slicedRuns(runs_,l,r));
	}
	this(Expression[] types)in{
		assert(types.all!());
	}do{
		this(types.map!(type=>ComponentRun(type,1)).array,types.length);
	}
	this(ComponentRun[] runs,size_t length)in{
		assert(runs.all!(run=>run.type&&run.count));
		assert(runs.map!(run=>run.count).sum==length);
	}do{
		runs_=runs;
		length_=length;
		if(runs.length==length) return;
		size_t end=0;
		foreach(run;runs) ends~=end+=run.count;
	}
	override TupleTy copyImpl(CopyArgs args){
		return new TupleTy(runs_.map!(run=>ComponentRun(run.type.copy(args),run.count)).array,length);
	}
	override string toString(){
		if(!length) return "𝟙";
		if(length==1) return "("~runs_[0].type.toString()~")¹";
		if(length>=32&&2*runs_.length<=length){ // (e.g., `∏(vector(2,!𝔹)~[𝔹]~vector(97,!𝔹))`, which denotes the same type)
			string[] parts;
			for(size_t i=0;i<runs_.length;){
				auto j=i;
				while(j<runs_.length&&runs_[j].count==1) j++;
				if(j==i) parts~=text("vector(",runs_[i].count,",",runs_[i].type,")"), i++;
				else parts~=text("[",runs_[i..j].map!(run=>run.type.toString()).join(","),"]"), i=j;
			}
			return "∏("~parts.join("~")~")";
		}
		string addp(Expression a){
			if(cast(FunTy)a||cast(UnionTy)a||cast(IteExp)a) return "("~a.toString()~")";
			return a.toString();
		}
		return types.map!(a=>a.isTupleTy()&&a!=unit?"("~a.toString()~")":addp(a)).join(" × ");
	}
	override bool isConstant(){ return runs_.all!(run=>run.type.isConstant()); }
	override bool isTotal(){ return runs_.all!(run=>run.type.isTotal()); }
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		return mapChanged!(type=>type.substitute(subst,tt))(this);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto tt=rhs.isTupleTy();
		if(!tt||length!=tt.length) return false;
		typeof(componentPairs(this,tt).front)[] later; // (see `hasUndeterminedSum`)
		foreach(pair;componentPairs(this,tt)){
			if(hasUndeterminedSum(pair.a,subst)) later~=pair;
			else if(!pair.a.unify(pair.b,subst,meet)) return false;
		}
		return later.all!(pair=>pair.a.unify(pair.b,subst,meet));
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		if(auto r=cast(TupleTy)rhs) return length==r.length&&componentPairs(this,r).all!(pair=>isEqual(pair.a,pair.b,&ctx));
		return false;
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		auto rtup=r.isTupleTy();
		if(rtup&&length==rtup.length)
			return componentPairs(this,rtup).all!(pair=>isSubtype(pair.a,pair.b,ctx));
		if(auto rarr=cast(ArrayTy)r) return runs_.all!(run=>isSubtype(run.type,rarr.next,ctx));
		if(auto rvec=cast(VectorTy)r) if(!rtup&&isEqual(LiteralExp.makeInteger(length),rvec.num,ctx)) // (e.g., `!𝔹^n` after `n:=3`)
			return runs_.all!(run=>isSubtype(run.type,rvec.next,ctx));
		return false;
	}
	override Expression combineTypesImpl(Expression r,bool meet,EqualityContext* here){
		auto rtup=r.isTupleTy();
		if(rtup&&length==rtup.length)
			if(auto type=mapComponents!((a,b)=>combineTypes(a,b,meet,here))(this,rtup)) return type;
		if(here&&!rtup) if(auto rvec=cast(VectorTy)r) if(isEqual(LiteralExp.makeInteger(length),rvec.num,here)) // (e.g., `!𝔹^n` after `n:=2`, as for subtyping)
			if(auto type=mapComponents!(type=>combineTypes(type,rvec.next,meet,here))(this)) return type;
		auto rarr=cast(ArrayTy)r;
		if(!rarr&&!meet){
			if(auto rvec=cast(VectorTy)r)
				rarr=arrayTy(rvec.next);
			if(rtup)
				if(auto next=combineComponents(rtup,combineComponents(this,bottom,meet,here),meet,here))
					rarr=arrayTy(next);
		}
		if(rarr){
			if(meet){
				if(auto type=mapComponents!(type=>combineTypes(type,rarr.next,meet,here))(this)) return type;
			}else if(auto next=combineComponents(this,rarr.next,meet,here)) return arrayTy(next);
		}
		return null;
	}
	override Expression getClassical(){ return mapComponents!(type=>type.getClassical())(this); }
	override Expression getQuantum(){ return mapComponents!(type=>type.getQuantum())(this); }
	override bool mayBeClassical(){ return runs_.all!(run=>run.type.mayBeClassical()); }
	override bool mayBeQuantum(){ return runs_.all!(run=>run.type.mayBeQuantum()); }
	override int componentsImpl(scope int delegate(Expression) dg){ // (each run once)
		foreach(run;runs_) if(auto r=dg(run.type)) return r;
		return 0;
	}
	override Expression evalImpl(){
		assert(isTypeTy(type) || isQNumericTy(type));
		auto evaluated=runs_.map!(run=>ComponentRun(run.type.eval(),run.count)).array;
		auto r=tupleOfRuns(evaluated); // (e.g., a product type of the source, `𝔹×𝔹` is `𝔹^2`)
		if(auto tt=cast(TupleTy)r) if(tt.runs_.length==runs_.length&&iota(runs_.length).all!(i=>evaluated[i].type is runs_[i].type)) return this;
		return r;
	}
}

Type unit(){ return tupleTy([]); }

Type tupleTy(Expression[] types){ return tupleOfRuns(types.map!(type=>ComponentRun(type,1)).array); }
Type tupleOfRuns(ComponentRun[] runs)in{
	assert(runs.all!(run=>isType(run.type)||isQNumeric(run.type)));
	assert(runs.all!(run=>run.type.isSemEvaluated()));
}do{
	ComponentRun[] merged; // (equal neighbors in the same run)
	size_t length=0;
	foreach(run;runs) if(run.count){
		if(merged.length&&merged[$-1].type==run.type) merged[$-1].count+=run.count;
		else merged~=run;
		length+=run.count;
	}
	if(merged.length==1) return vectorTy(merged[0].type,length);
	return memoize!((ComponentRun[] runs,size_t length){
		auto r=new TupleTy(runs,length);
		r.type=typeOfTupleTy(runs.map!(run=>run.type).array);
		r.setSemEvaluated();
		return r;
	})(merged,length);
}

size_t numComponents(Expression t){
	if(auto tpl=t.isTupleTy())
		return tpl.length;
	return 1;
}

class ArrayTy: Type{
	Expression next;
	this(Expression next)in{
		assert(next);
	}do{
		this.next=next;
	}
	override bool isStructuredType(){ return true; }
	override ArrayTy copyImpl(CopyArgs args){
		return new ArrayTy(next.copy(args));
	}
	override string toString(){
		bool p=cast(FunTy)next||cast(UnionTy)next||cast(IteExp)next||cast(VectorTy)next||next.isTupleTy()&&next!=unit; // (`(𝔹^n)[]`, not `𝔹^n[]`, which is `𝔹^(n[])`)
		return p?"("~next.toString()~")[]":next.toString()~"[]";
	}
	override bool isConstant(){ return next.isConstant(); }
	override bool isTotal(){ return next.isTotal(); }
	override ArrayTy substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		return arrayTy(next.substitute(subst,tt));
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		if(auto vt=cast(VectorTy)rhs)
			return next.unify(vt.next,subst,meet);
		if(auto tt=cast(TupleTy)rhs)
			return tt.runs.all!(run=>next.unify(run.type,subst,meet));
		if(auto at=cast(ArrayTy)rhs)
			return next.unify(at.next,subst,meet);
		return false;
	}
	override ArrayTy evalImpl(){
		assert(isTypeTy(type) || isQNumericTy(type));
		return arrayTy(next.eval());
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		if(auto r=cast(ArrayTy)rhs)
			return isEqual(next,r.next,&ctx);
		return false;
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		auto larr=this,rarr=cast(ArrayTy)r;
		if(!rarr) return false;
		return isSubtype(larr.next,rarr.next,ctx);
	}
	override Expression combineTypesImpl(Expression r,bool meet,EqualityContext* here){
		auto larr=this,rarr=cast(ArrayTy)r;
		if(rarr){
			auto combinedNext=combineTypes(larr.next,rarr.next,meet,here);
			if(combinedNext) return arrayTy(combinedNext);
		}
		if(auto rvec=cast(VectorTy)r){
			if(!meet&&isZero(rvec.num)) return this; // (as for subtyping, e.g., `!𝔹[]` with `𝔹^0`)
			auto nnext=combineTypes(next,rvec.next,meet,here);
			if(nnext){
				if(meet) return vectorTy(nnext,rvec.num);
				else return arrayTy(nnext);
			}
			auto len=rvec.num.asIntegerConstant(true);
			if(!len||len.get()!=0) return null;
		}
		if(auto rtup=r.isTupleTy()){
			if(meet){
				if(auto type=mapComponents!(type=>combineTypes(next,type,meet,here))(rtup)) return type;
			}else if(auto nnext=combineComponents(rtup,next,meet,here)) return arrayTy(nnext);
		}
		return null;
	}
	override Expression getClassical(){
		auto nnext=next.getClassical();
		if(!nnext) return null;
		return arrayTy(nnext);
	}
	override Expression getQuantum(){
		return null; // length is classical
	}
	override bool mayBeClassical(){ return next.mayBeClassical(); }
	override bool mayBeQuantum(){ return false; } // TODO: ok?
	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(next);
	}
}

ArrayTy arrayTy(Expression next)in{
	assert(isType(next)||isQNumeric(next));
	assert(next.isSemEvaluated());
}do{
	return memoize!((Expression next){
		auto r = new ArrayTy(next);
		r.type = typeOfArrayTy(next);
		r.setSemEvaluated();
		return r;
	})(next);
}

private bool sameLengths(Expression a,Expression b,EqualityContext* here){ // (of vector types, for joins: also by the laws of arithmetic, e.g., `n+m` and `m+n`, see `ast.semantic_.sameByArithmetic`; `here`: also by the known values of the variables that they mention and the facts, see `combineTypes`)
	if(a==b) return true;
	if(here) return isEqual(a,b,here);
	import ast.semantic_:sameByArithmetic;
	return sameByArithmetic(a,b);
}
private Expression joinedLength(Expression a,Expression b,EqualityContext* here){ // (of vectors with the lengths `a` and `b`, see `sameLengths`; `here`: both exist)
	import ast.semantic_:joinedSize;
	return here?a:joinedSize(a,b);
}
class VectorTy: Type, ITupleTy{
	Expression next,num;
	this(Expression next,Expression num)in{
		assert(next);
		assert(num);
	}do{
		this.next=next;
		this.num=num;
	}
	override ITupleTy isTupleTy(){
		if(auto len=num.asIntegerConstant())
			if(len.get()<=size_t.max) return this;
		return null;
	}
	override bool isStructuredType(){ return true; }
	override VectorTy copyImpl(CopyArgs args){
		return new VectorTy(next.copy(args), num.copy(args));
	}
	@property size_t length(){
		auto iconst=num.asIntegerConstant();
		assert(!!iconst);
		return iconst.get().to!size_t(); // TODO: avoid crash if length is too big
	}
	@property ComponentRun[] runs(){ return uniformRuns(next,length); }
	Expression opIndex(size_t i){ return next; }
	Expression opSlice(size_t l,size_t r){
		assert(0<=l&&l<=r&&r<=length);
		auto len=LiteralExp.makeInteger(r-l);
		return vectorTy(next,len);
	}
	override string toString(){
		import ast.parser: rbp;
		import ast.lexer: Tok;
		bool p=cast(FunTy)next||cast(UnionTy)next||cast(IteExp)next||cast(VectorTy)next||next.isTupleTy&&next!=unit; // (`(𝔹^n)^2`, not `𝔹^n^2`, which is `𝔹^(n^2)`)
		return (p?"("~next.toString()~")^":next.toString()~"^")~(cast(PowExp)num?"("~num.toString()~")":num.toStringImpl(rbp!(Tok!"^"),Expression.prNone)); // (`𝔹^(2 ^ n)`, not `𝔹^2 ^ n`)
	}
	override bool isConstant(){ return next.isConstant() && num.isConstant(); }
	override bool isTotal(){ return next.isTotal() && num.isTotal(); }
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto nnext=next.substitute(subst,tt),nnum=num.substitute(subst,tt);
		if(!nnum.type||!isSubtype(nnum.type,ℕt(true))) return arrayTy(nnext);
		return vectorTy(nnext,nnum);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto lengthFirst=!num.asIntegerConstant()&&hasUndeterminedSum(next,subst); // (e.g., for `(𝔹^(m+n))^n`)
		if(auto tt=cast(TupleTy)rhs){
			auto length=LiteralExp.makeInteger(tt.length);
			if(lengthFirst&&!num.unify(length,subst,meet)) return false;
			return tt.runs.all!(run=>next.unify(run.type,subst,meet)) && (lengthFirst||num.unify(length,subst,meet));
		}
		if(auto vt=cast(VectorTy)rhs){
			if(lengthFirst) return num.unify(vt.num,subst,meet)&&next.unify(vt.next,subst,meet);
			auto r=next.unify(vt.next,subst,meet);
			if(auto nlit=num.asIntegerConstant())
				if(nlit.get()==0&&num==vt.num) return true;
			return r && num.unify(vt.num,subst,meet);
		}
		return false;
	}
	override VectorTy evalImpl(){
		assert(isTypeTy(type) || isQNumericTy(type));
		return vectorTy(next.eval(),num.eval());
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		if(auto r=cast(VectorTy)rhs)
			return isEqual(next,r.next,&ctx)&&isEqual(num,r.num,&ctx);
		return false;
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		if(auto rarr=cast(ArrayTy)r){
			if(auto nlit=num.asIntegerConstant())
				if(nlit.get()==0) return true; // (as for an empty tuple, e.g., when the array type was made classical)
			return isSubtype(next,rarr.next,ctx);
		}
		auto lvec=this,rvec=cast(VectorTy)r;
		if(rvec){
			if(!isEqual(num,rvec.num,ctx)) return false;
			if(isZero(num)||isZero(rvec.num)) return true; // (the lengths are equal, e.g., `𝔹^n` and `!𝔹^0` after `n:=0`)
			return isSubtype(lvec.next,rvec.next,ctx);
		}
		auto ltup=this.isTupleTy(),rtup=r.isTupleTy();
		if(ltup&&rtup&&ltup.length==rtup.length)
			return rtup.runs.all!(run=>isSubtype(next,run.type));
		if(!ltup&&rtup&&isEqual(num,LiteralExp.makeInteger(rtup.length),ctx)) // (e.g., `!𝔹^n` after `n:=3`)
			return rtup.runs.all!(run=>isSubtype(next,run.type,ctx));
		return false;
	}
	override Expression combineTypesImpl(Expression r,bool meet,EqualityContext* here){
		if(auto rarr=cast(ArrayTy)r){
			if(!meet&&isZero(num)) return rarr;
			auto nnext=combineTypes(next,rarr.next,meet,here);
			if(nnext){
				if(meet) return vectorTy(nnext,num);
				else return arrayTy(nnext);
			}
		}
		auto lvec=this,rvec=cast(VectorTy)r;
		if(rvec){
			if(!meet&&isZero(num)!=isZero(rvec.num)&&!sameLengths(num,rvec.num,here)) return arrayTy(isZero(num)?rvec.next:next); // (the items of a vector of length `0` do not matter, as for arrays, e.g., `!𝔹[]` for `𝔹^0` and `!𝔹^n`)
			auto nnext=combineTypes(lvec.next,rvec.next,meet,here);
			if(!nnext) return null;
			if(sameLengths(num,rvec.num,here)){
				return vectorTy(nnext,meet?num:joinedLength(num,rvec.num,here));
			}else if(!meet){
				return arrayTy(nnext);
			}else return null;
		}
		auto ltup=this.isTupleTy(),rtup=r.isTupleTy();
		if(rtup){
			bool equal=false;
			if(ltup) equal=ltup.length==rtup.length;
			else equal=num==LiteralExp.makeInteger(rtup.length)||here&&isEqual(num,LiteralExp.makeInteger(rtup.length),here); // (`here`: e.g., `!𝔹^n` after `n:=2`, as for subtyping)
			if(equal){
				if(auto type=mapComponents!(type=>combineTypes(next,type,meet,here))(rtup)) return type;
			}else if(!meet){
				if(auto nnext=combineComponents(rtup,next,meet,here)) return arrayTy(nnext);
			}else return null;
		}
		return null;
	}
	override Expression getClassical(){
		auto nnext=next.getClassical();
		if(!nnext) return null;
		return vectorTy(nnext,num);
	}
	override Expression getQuantum(){
		auto nnext=next.getQuantum();
		if(!nnext){
			if(isZero(num)) return unit;
			return null;
		}
		return vectorTy(nnext,num);
	}
	override bool mayBeClassical(){ return next.mayBeClassical(); }
	override bool mayBeQuantum(){ return next.mayBeQuantum(); }
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(next)) return r;
		return dg(num);
	}
}

VectorTy vectorTy(Expression next,Expression num)in{
	assert(isType(next)||isQNumeric(next));
	assert(next.isSemEvaluated(), format("unevaluated vector item type %s", next));
	assert(num&&isSubtype(num.type,ℕt(true)));
	assert(num.isSemEvaluated(), format("unevaluated vector length %s", num));
}do{
	return memoize!((Expression next,Expression num){
		if(!conditionalTypes&&num.subexpressions.any!(x=>!!cast(IteExp)x)) conditionalTypes=true; // (the facts can decide the condition of a length, see `ast.expression.conditionalValue`)
		auto r = new VectorTy(next,num);
		r.type = typeOfVectorTy(next, num);
		r.setSemEvaluated();
		return r;
	})(next,num);
}
VectorTy vectorTy(Expression next, size_t num){
	return vectorTy(next, LiteralExp.makeInteger(num));
}

static Expression elementType(Expression ty){
	if(auto at=cast(ArrayTy)ty) return at.next;
	if(auto vt=cast(VectorTy)ty) return vt.next;
	return null;
}

class StringTy: Type{
	static if(language==silq) bool classical;
	else enum classical=true;
	private this(bool classical){
		this.type=typeOfStringTy(classical);
		setSemEvaluated();
	}
	override string toString(){
		static if(language==silq) return classical?"!string":"string";
		else return "string";
	}
	override bool isLeafType(){ return true; }
	mixin AtomicType;
}

StringTy stringTy(bool classical=true){
	static if(language==silq) return memoize!((bool classical)=>new StringTy(classical))(classical);
	else{
		static StringTy theStringTy;
		return theStringTy?theStringTy:(theStringTy=new StringTy(true));
	}
}

string captureAnnotationToString(CaptureAnnotation captureAnnotation){
	return captureAnnotation?captureAnnotation==CaptureAnnotation.const_?"const":text(captureAnnotation):"";
}

bool captureAnnotationSubtype(CaptureAnnotation captureAnnotation1,CaptureAnnotation captureAnnotation2){
	if(captureAnnotation1==captureAnnotation2) return true;
	if(!captureAnnotation1) return true;
	if(!captureAnnotation2) return false;
	if(captureAnnotation1==CaptureAnnotation.const_||captureAnnotation1==CaptureAnnotation.moved)
		if(captureAnnotation2==CaptureAnnotation.once)
			return true;
	if(captureAnnotation1==CaptureAnnotation.const_&&captureAnnotation2==CaptureAnnotation.spent)
		return true;
	return false;
}
bool captureAnnotationCombinable(CaptureAnnotation captureAnnotation1,CaptureAnnotation captureAnnotation2,bool meet){
	if(captureAnnotation1==captureAnnotation2) return true;
	if(!meet){
		if(!captureAnnotation1||!captureAnnotation2) return true;
		if(captureAnnotation1==CaptureAnnotation.spent||captureAnnotation2==CaptureAnnotation.spent) return false;
		return true; // const, moved, once are intercombinable
	}else{
		// if(!captureAnnotation1||!captureAnnotation2) return true; // TODO?
		if(!captureAnnotation1||!captureAnnotation2) return false;
		if(captureAnnotation1==CaptureAnnotation.spent||captureAnnotation2==CaptureAnnotation.spent) return false;
		if(captureAnnotation1==CaptureAnnotation.once||captureAnnotation2==CaptureAnnotation.once) return true;
		return false; // TODO: combine `const` and `moved` to `none`?
	}
}
CaptureAnnotation combineCaptureAnnotation(CaptureAnnotation captureAnnotation1,CaptureAnnotation captureAnnotation2,bool meet)in{
	assert(captureAnnotationCombinable(captureAnnotation1,captureAnnotation2,meet));
}do{
	if(captureAnnotation1==captureAnnotation2) return captureAnnotation1;
	if(!meet){
		if(!captureAnnotation1) return captureAnnotation2;
		if(!captureAnnotation2) return captureAnnotation1;
		assert(captureAnnotation1!=CaptureAnnotation.spent&&captureAnnotation2!=CaptureAnnotation.spent);
		return CaptureAnnotation.once;
	}else{
		if(!captureAnnotation1||!captureAnnotation2) return CaptureAnnotation.none;
		assert(captureAnnotation1!=CaptureAnnotation.spent&&captureAnnotation2!=CaptureAnnotation.spent);
		assert(captureAnnotation1==CaptureAnnotation.once||captureAnnotation2==CaptureAnnotation.once);
		if(captureAnnotation1==CaptureAnnotation.once) return captureAnnotation2;
		if(captureAnnotation2==CaptureAnnotation.once) return captureAnnotation1;
		assert(0);
	}
}

string annotationToString(Annotation annotation){
	static if(language==silq) return annotation?text(annotation):"";
	static if(language==psi){
		final switch(annotation){
			case Annotation.none: return "";
			case Annotation.pure_: return "pure";
		}
	}
}

private bool mentionsSourceName(Expression type,Id name){ // (`type` mentions a variable that has the name `name` in the source, which copies for another analysis use, see `Identifier.copyImpl`: a bound variable of that name would capture it there, e.g., in the copy of `⋃[n:!ℕ]. 𝔹^(n''+n)` for the function of a lowered loop)
	return type.freeIdentifiers.any!(id=>id.meaning&&id.meaning.name&&id.meaning.name.id==name);
}
class ProductTy: Type{
	override bool isStructuredType(){ return true; }
	Parameter[] params;
	bool[] isConst;
	Id[] names;
	Expression dom, cod; // `dom` set by semantic analysis
	bool isSquare,isTuple;
	CaptureAnnotation captureAnnotation;
	Annotation annotation;
	static if(language==silq){
		private ProductTy classicalTy;
		bool isClassical_;
	}else enum isClassical_=true;
	this(Parameter[] params, Expression cod, bool isSquare, bool isTuple, CaptureAnnotation captureAnnotation, Annotation annotation, bool isClassical_)in{
		assert(cod);
		// TODO: assert that all names are distinct
	}do{
		this.params = params;
		this.isConst = params.map!(p => p.isConst).array;
		this.names = params.map!(p => p.name ? p.getId : Id()).array;
		this.isSquare = isSquare;
		this.isTuple = isTuple;
		this.cod = cod;
		this.captureAnnotation = isClassical_&&captureAnnotation==CaptureAnnotation.const_?CaptureAnnotation.none:captureAnnotation;
		this.annotation = annotation;
		static if(language==silq){
			this.isClassical_=isClassical_||captureAnnotation==CaptureAnnotation.none;
		}
	}
	override void setSemCompleted() {
		if(!isSemError()){
			assert(dom && dom.isSemEvaluated(), format("completed semantic analysis of product type without domain: %s", this));
			assert(cod && cod.isSemCompleted(), format("completed semantic analysis of product type without codomain: %s", this));
		}
		super.setSemCompleted();
	}
	override ProductTy copyImpl(CopyArgs args){
		if(args.preserveSemantic&&sstate==SemState.completed&&params.any!(p=>p.sstate==SemState.completed)) // (a function type that the analysis completed as an expression, whose parameters it declared, e.g., the type argument of `dup` in `dup(f)` for a generic function `f`: copies of those parameters cannot keep their analysis, so the copy is one of its value)
			if(auto value=cast(ProductTy)eval()) if(value !is this) return value.copyImpl(args);
		if(!args.preserveSemantic&&isSemEvaluated()){ // (see `mentionsSourceName`)
			auto self=this;
			foreach(name;names) if(name){
				auto n=name;
				while(n!=name&&(self.names.canFind(n)||hasFreeVar(n))||mentionsSourceName(this,n)) n=n.apos;
				if(n!=name) self=self.relabel(name,n);
			}
			if(self !is this) return self.copyImpl(args);
		}
		auto r = new ProductTy(params.map!(p=>p.copy(args)).array, cod.copy(args), isSquare, isTuple, captureAnnotation, annotation, isClassical_);
		if(args.preserveSemantic) {
			r.dom = dom;
		}
		return r;
	}
	/+private+/ @property ITupleTy tdom()in{ // TODO: make private
		assert(isTuple);
		assert(dom);
	}do{
		auto r=dom.isTupleTy;
		assert(!!r);
		return r;
	}
	override string toString(){
		auto c=cod ? cod.toString() : "<missing codomain>";
		auto del=isSquare?"[]":"()";
		string getParamKind(bool const_){
			string paramKind=null;
			static if(language==silq){
				if(const_&&!isSquare) paramKind="const ";
				if(!const_&&isSquare) paramKind="moved ";
			}
			return paramKind;
		}
		string r;
		if(cod && !cod.hasAnyFreeVar(names) && params.all!(p=>p.vtype||p.dtype)){
			string d;
			string addp(bool const_,Expression a,string del="()"){
				auto paramKind=getParamKind(const_);
				if(cast(ProductTy)a||cast(UnionTy)a||cast(IteExp)a) return del[0]~(paramKind?paramKind~"(":"")~a.toString()~(paramKind?")":"")~del[1];
				if(a.isTupleTy()) return (paramKind?paramKind~"(":"")~a.toString()~(paramKind?")":"");
				return paramKind~a.toString();
			}
			d=params.empty?(dom?dom.toString():"𝟙"):params.map!((p){
				auto paramKind=getParamKind(p.isConst);
				auto pty = p.vtype ? p.vtype : p.dtype;
				auto ptup = pty.isTupleTy();
				return (ptup && ptup.length > 1) ? "("~paramKind~pty.toString()~")" : addp(p.isConst, pty);
			}).join(" × ");
			if(isTuple&&params.length==1){
				d="("~d~")¹";
			}
			static if(language==silq) auto arrow=(isClassical_?"!":"")~"→";
			else enum arrow="→";
			if(isSquare) d=del[0]~d~del[1];
			r=d~" "~(captureAnnotation!=CaptureAnnotation.const_?captureAnnotationToString(captureAnnotation):"")~arrow~(annotation?annotationToString(annotation):"")~" "~c;
		}else{
			string args;
			args=params.map!((p){
				auto paramKind=getParamKind(p.isConst);
				auto pty = p.vtype ? p.vtype : p.dtype;
				return paramKind~(p.name ? p.name.toString() : "_")~(pty ? ":"~pty.toString() : "");
			}).join(",");
			if(isTuple&&params.length==1){
				args~=",";
			}
			static if(language==silq) auto pi=(isClassical_?"!":"")~"∏";
			else enum pi="Π";
			r=pi~del[0]~args~del[1]~(captureAnnotation!=CaptureAnnotation.const_?captureAnnotationToString(captureAnnotation):"")
				~(captureAnnotation!=CaptureAnnotation.const_&&annotation?" ":"")~annotationToString(annotation)~". "~c;
		}
		return r;
	}
	override bool isConstant(){ return dom.isConstant() && cod.isConstant(); }
	override bool isTotal(){ return dom.isTotal() && cod.isTotal(); }
	@property size_t nargs(){
		return params.length;
	}
	Expression argTy(size_t i){
		auto ty = params[i].vtype;
		assert(ty.isSemEvaluated());
		return ty;
	}
	bool argConst(size_t i){
		return params[i].isConst;
	}
	bool argConstForReverse(size_t i){
		if(argConst(i)) return true;
		auto ty = argTy(i);
		return ty.isClassical() && !ty.mayBeQuantum();
	}
	bool argConstForSubtyping(size_t i){
		return argConst(i) || argTy(i).isClassical;
	}
	override int freeVarsImpl(scope int delegate(Identifier) dg){
		if(dom) {
			if(auto r=dom.freeVarsImpl(dg)) return r;
		} else {
			assert(!isSemCompleted());
		}
		return cod.freeVarsImpl(v=>names.canFind(v.id)?0:dg(v));
	}
	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){
		if(dom){
			if(auto r=dom.freeIdentifiersImpl(dg)) return r;
		}else foreach(p;params) if(auto ty=p.vtype?p.vtype:p.dtype) if(auto r=ty.freeIdentifiersImpl(dg)) return r; // (a copy without semantic analysis, e.g., in the reversal of a function, as for `UnionTy`)
		return cod.freeIdentifiersImpl(id=>names.canFind(id.id)?0:dg(id));
	}
	private ProductTy relabel(Id oname,Id nname)in{
		assert(names.canFind(oname));
		assert(!hasFreeVar(nname));
		assert(!names.canFind(nname));
	}out(r){
		if(oname&&oname!=nname){
			assert(r.names.canFind(nname));
			assert(!r.names.canFind(oname));
		}
	}do{
		if(!oname||oname==nname) return this;
		import std.algorithm;
		auto i=names.countUntil(oname);
		assert(i!=-1);
		auto nnames=names.dup;
		nnames[i]=nname;
		auto nvar=varTy(nname,argTy(i));
		return productTy(isConst,nnames,dom,cod.substitute(oname,nvar),isSquare,isTuple,captureAnnotation,annotation,isClassical_);
	}
	private ProductTy relabelAway(Id oname)in{
		assert(names.canFind(oname));
	}out(r){
		if(!!oname) assert(!r.names.canFind(oname));
	}do{
		if(!oname) return this;
		auto nname=oname;
		while(names.canFind(nname)||hasFreeVar(nname)) nname=nname.apos;
		return relabel(oname,nname);
	}
	private Id freshName(Id base,Expression block){
		auto nn=base;
		if(!nn) nn=Id.intern("x");
		while(hasFreeVar(nn)||block.hasFreeVar(nn)) nn=nn.apos;
		return nn;
	}
	Id[] freshNames(Expression block){
		Expression[] mentions=[block];
		foreach(e;only(isType(block)?block:null,block.type)) if(e){ // (and the values of the type variables that it mentions, through which the unification looks, e.g., `n` for an argument of type `t` after `t:=uint[n]`, see `unfoldTypeVariables`)
			auto u=unfoldTypeVariables(e);
			if(u !is e) mentions~=u;
		}
		auto nnames=names.dup;
		foreach(i,ref nn;nnames){
			if(!nn) nn=Id.intern("x");
			while(hasFreeVar(nn)||mentions.any!(e=>e.hasFreeVar(nn))||nnames[0..i].canFind(nn)) nn=nn.apos;
		}
		return nnames;
	}
	ProductTy relabelAll(Id[] nnames)out(r){
		assert(nnames.length==names.length);
		foreach(n;nnames) assert(!hasFreeVar(n));
	}do{
		if(nnames==names) return this;
		MapSX!(Id,Expression) subst;
		foreach(i;0..names.length) subst[names[i]]=varTy(nnames[i],argTy(i));
		return productTy(isConst,nnames,dom,cod.substitute(subst),isSquare,isTuple,captureAnnotation,annotation,isClassical_);
	}
	override ProductTy substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		foreach(n;names){
			if(!n) continue;
			bool ok=true;
			foreach(k,v;subst) if(v.hasFreeVar(n)) ok=false;
			if(ok) continue;
			auto r=cast(ProductTy)relabelAway(n).substitute(subst,tt);
			assert(!!r);
			return r;
		}
		auto ndom=dom.substitute(subst,tt);
		auto nsubst=subst.dup;
		foreach(n;names) nsubst.remove(n);
		auto ncod=cod.substitute(nsubst,tt);
		return productTy(isConst,names,ndom,ncod,isSquare,isTuple,captureAnnotation,annotation,isClassical_);
	}
	private ProductTy sameShape(Expression rhs){ // (`rhs`, if it is a product type, with its parameters as a tuple iff they are one here, if possible)
		auto r=cast(ProductTy)rhs;
		if(!r) return null;
		if(isTuple&&!r.dom.isTupleTy()) return null;
		return r.setTuple(isTuple);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto r=sameShape(rhs);
		if(!r) return false;
		if(isConst.length!=r.isConst.length) return false;
		if(isSquare!=r.isSquare||annotation>r.annotation||!captureAnnotationSubtype(r.captureAnnotation,captureAnnotation)||
		   isClassical_&&!r.isClassical_||nargs!=r.nargs)
			return false;
		foreach(name;names){
			if(r.hasFreeVar(name))
				return relabelAway(name).unify(r,subst,meet);
		}
		foreach(name;r.names){
			if(hasFreeVar(name))
				return unify(r.relabelAway(name),subst,meet);
		}
		// assert(!names.any!(name=>r.hasFreeVar(name)));
		// assert(!r.names.any!(name=>hasFreeVar(name)));
		r=r.relabelAll(iota(names.length).map!(i=>names[i]?names[i]:r.names[i]).array);
		MapSX!(Id,UnificationResult) nsubst;
		foreach(k,v;subst) if(!names.canFind(k)) nsubst[k]=v;
		MapSX!(Id,UnificationResult) before;
		auto bound=r.names; // (`null` for those of a type without them, e.g., `a !→ b`)
		auto dependent=!meet&&r.cod.hasAnyFreeVar(bound);
		if(dependent) foreach(k,v;nsubst) before[k]=v;
		auto res=dom.unify(r.dom,nsubst,!meet)&&cod.unify(r.cod,nsubst,meet);
		bool escapes(ref MapSX!(Id,UnificationResult) result){ // (a variable stands for a type that mentions a parameter, e.g., `b:=!ℕ^n` for `a !→ b` and `∏(n:!ℕ). !ℕ^n`)
			foreach(k,v;result) foreach(high;0..2) if(auto t=v.bound(!!high)) if(t.hasAnyFreeVar(bound)&&!(k in before&&before[k].bound(!!high) is t)) return true;
			return false;
		}
		if(res&&dependent&&escapes(nsubst)) if(auto weak=eliminateNames(r.cod,bound)) // (`b:=!ℕ[]`)
			if(dom.unify(r.dom,before,!meet)&&cod.unify(weak,before,meet)&&!before.byValue.any!(v=>only(false,true).any!(high=>v.bound(high)&&v.bound(high).hasAnyFreeVar(bound)))) nsubst=before;
		foreach(k,v;nsubst) subst[k]=v;
		return res;
	}
	private static bool unifyStated(Expression type,Expression stated,Expression aty,ref MapSX!(Id,UnificationResult) subst){ // (the type of an argument, also its stated type, see `statedFirst`)
		if(stated&&stated==aty) stated=null; // (e.g., of a parameter, where facts are visible that are not visible at its declaration, see `ast.semantic_.rescope`)
		bool unify(Expression rhs){
			if(!stated){
				if(!type.unify(rhs,subst,false)) return false;
				return true;
			}
			MapSX!(Id,UnificationResult) nsubst;
			foreach(k,v;subst) nsubst[k]=v;
			if(!type.unify(rhs,nsubst,false)) return false;
			subst=nsubst;
			return true;
		}
		if(!stated) return unify(aty);
		return statedFirst(stated,aty)?unify(stated)||unify(aty):unify(aty)||unify(stated);
	}
	Expression inferredArgument(size_t i,UnificationResult bounds){ // (the `i`-th square-bracket argument that unification found: its lower bound, else its upper bound)
		Expression value=null;
		if(auto low=bounds.bound(false)){
			if(argTy(i)==qtypeTy||isQNumericTy(argTy(i)))
				low=low.getQuantum();
			if(low&&!value) value=low;
		}
		if(auto high=bounds.bound(true)){
			if(argTy(i)==ctypeTy)
				high=high.getClassical();
			else if(isQNumericTy(argTy(i)))
				high=high.getQuantum();
			if(high&&!value) value=high;
		}
		return value;
	}
	Expression packArguments(Expression[] gargs){ // (the square-bracket arguments as one argument)
		if(!isTuple){
			assert(gargs.length==1);
			return gargs[0];
		}
		auto tgarg=new TupleExp(gargs);
		tgarg.type=tupleTy(gargs.map!(garg=>garg.type).array);
		tgarg.setSemCompleted();
		return tgarg;
	}
	private bool unifyArguments(Expression arg,ref MapSX!(Id,UnificationResult) subst){ // (the types of the parameters with those of the arguments)
		Expression[] atys,stated;
		auto tpl=arg.type.isTupleTy();
		if(isTuple&&tpl){
			atys=iota(tpl.length).map!(i=>tpl[i]).array;
			if(atys.length!=nargs) return false;
			if(auto targ=cast(TupleExp)arg) if(targ.length==atys.length) stated=targ.e.map!statedType.array;
		}else{
			atys=[arg.type];
			stated=[statedType(arg)];
		}
		bool matches(size_t i){ return unifyStated(argTy(i),i<stated.length?stated[i]:null,atys[i],subst); }
		size_t[] later; // (see `hasUndeterminedSum`)
		foreach(i;0..min(atys.length,nargs)){
			if(hasUndeterminedSum(argTy(i),subst)) later~=i;
			else if(!matches(i)) return false;
		}
		return later.all!matches;
	}
	private Expression inferredArguments(ref MapSX!(Id,UnificationResult) subst){ // (`null` if unification did not determine all of them)
		auto gargs=new Expression[](names.length);
		foreach(i,n;names){
			gargs[i]=inferredArgument(i,subst[n]);
			if(!gargs[i]) return null;
		}
		return packArguments(gargs);
	}
	ProductTy calledType(){ // (the type of the function whose arguments are in parentheses, e.g., `𝔹^n × 𝔹^m !→ 𝔹^(n+m)` for `∏[n:!ℕ]. ∏[m:!ℕ]. 𝔹^n × 𝔹^m !→ 𝔹^(n+m)`, or `null`)
		auto r=this;
		while(r&&r.isSquare) r=cast(ProductTy)r.cod;
		return r;
	}
	ProductTy withMergedBrackets(){ // (with the parameters of all pairs of square brackets in one, e.g., `∏[n:!ℕ,m:!ℕ]. 𝔹^n × 𝔹^m !→ 𝔹^(n+m)`, for error messages; `null` if they depend on each other or share names)
		bool[] isConst;
		Id[] names;
		Expression[] types;
		auto r=this;
		for(;r&&r.isSquare;r=cast(ProductTy)r.cod){
			if(r.names.any!(n=>!n||names.canFind(n))) return null;
			foreach(i;0..r.names.length){
				types~=r.argTy(i);
				if(types[$-1].hasAnyFreeVar(names)) return null;
			}
			isConst~=r.isConst;
			names~=r.names;
		}
		return r&&isConst.length==names.length?productTy(isConst,names,tupleTy(types),r,true,true,captureAnnotation,annotation,isClassical_):null;
	}
	private Expression tryMatchAll(Expression arg,out Expression garg,Scope target,bool reversed){ // (`tryMatch` for several pairs of square brackets: `garg` is the tuple of their arguments)
		import ast.semantic_:freshName;
		ProductTy[] levels;
		auto cod=this;
		for(;cod&&cod.isSquare;cod=cast(ProductTy)levels[$-1].cod) levels~=cod.relabelAll(cod.names.map!(_=>freshName()).array);
		if(!cod) return null;
		MapSX!(Id,UnificationResult) subst;
		foreach(l;levels) foreach(n;l.names) subst[n]=UnificationResult(target,reversed);
		if(!cod.unifyArguments(arg,subst)) return null;
		bool unknown(Id n){ return n in subst&&!subst[n].bound(false)&&!subst[n].bound(true); }
		for(bool changed=true;changed;){ // (also from the types of the inferred arguments, e.g., `n` for `[n:!ℕ][τ:*^n](x:∏ τ)`)
			changed=false;
			foreach(l;levels) foreach(i,n;l.names){
				auto value=unknown(n)?null:l.inferredArgument(i,subst[n]);
				auto needed=levels.map!(l=>l.names).join.filter!(n=>unknown(n)&&l.argTy(i).hasFreeVar(n)).array;
				if(!needed.length||!value||!value.type||!l.argTy(i).unify(value.type,subst,false)) continue;
				changed|=needed.any!(n=>!unknown(n));
			}
		}
		Expression[] gargs;
		Expression fun=this;
		foreach(l;levels){
			auto g=l.inferredArguments(subst);
			auto ft=cast(ProductTy)fun;
			fun=g&&ft?ft.tryApply(g,true):null;
			if(!fun) return null;
			gargs~=g;
		}
		auto called=cast(ProductTy)fun;
		if(!called) return null;
		auto tpl=new TupleExp(gargs);
		tpl.type=tupleTy(gargs.map!(g=>g.type).array);
		tpl.setSemCompleted();
		garg=tpl;
		return called.tryApply(arg,false,target);
	}
	Expression tryMatch(Expression arg,out Expression garg,Scope target=null,bool reversed=false)in{assert(isSquare&&cast(ProductTy)cod);}do{
		auto cod=cast(ProductTy)this.cod;
		assert(!!cod);
		if(cod.isSquare) return tryMatchAll(arg,garg,target,reversed);
		auto nnames=freshNames(arg);
		if(nnames!=names) return relabelAll(nnames).tryMatch(arg,garg,target,reversed);
		MapSX!(Id,UnificationResult) subst;
		foreach(i,n;names) subst[n]=UnificationResult(target,reversed);
		if(!cod.unifyArguments(arg,subst)) return null;
		garg=inferredArguments(subst);
		if(!garg) return null;
		cod=cast(ProductTy)tryApply(garg,true);
		if(!cod) return null;
		return cod.tryApply(arg,false,target);
	}
	Expression tryMatchReverse(Expression arg,Expression resultTy,out Expression garg)in{assert(isSquare&&cast(ProductTy)cod);}do{
		auto cod=cast(ProductTy)this.cod;
		assert(!!cod);
		auto nnames=freshNames(arg);
		if(nnames!=names) return relabelAll(nnames).tryMatchReverse(arg,resultTy,garg);
		Expression[] args;
		auto tpl=cast(TupleExp)arg;
		if(cod.isTuple&&tpl){
			if(tpl.length!=cod.nargs) return null;
			args=tpl.e;
		}else args=[arg];
		MapSX!(Id,UnificationResult) subst;
		foreach(i,n;names) subst[n]=UnificationResult.init;
		if(resultTy&&!cod.cod.hasAnyFreeVar(cod.names))
			if(!cod.cod.unify(resultTy,subst,false))
				return null;
		auto fromResult=names.map!(n=>!!subst[n].bound(false)||!!subst[n].bound(true)).array;
		foreach(i,a;args){
			if(i>=cod.nargs) continue;
			if(!cod.isConstForReverse[i]) continue;
			if(!a.type||!unifyStated(cod.argTy(i),statedType(a),a.type,subst))
				return null;
		}
		foreach(i,n;names){
			if(fromResult[i]||!isTypeTy(argTy(i))) continue;
			foreach(j;0..cod.nargs)
				if(!cod.isConstForReverse[j]&&cod.argTy(j).hasFreeVar(n))
					return null;
		}
		garg=inferredArguments(subst);
		if(!garg) return null;
		auto r=tryApply(garg,true);
		if(auto inst=cast(ProductTy)r)
			foreach(j;0..inst.nargs)
				if(!inst.isConst[j]&&inst.argTy(j).hasClassicalComponent()) // TODO: fix
					return null;
		return r;
	}
	Expression tryApply(Expression arg,bool isSquare,Scope target=null){
		assert(arg.isSemCompleted());
		if(isSquare != this.isSquare) return null;
		if(!isSubtype(arg.type,dom)&&!argumentsConvertStated(arg)) return null;
		return applyUnchecked(arg,target);
	}
	private bool argumentsConvertStated(Expression arg){ // (with the witnesses of unions from the types that the program states for the arguments, which the code generator converts one at a time, see `convertsStated`)
		if(isSquare||dom.hasAnyFreeVar(names)) return false;
		auto tpl=cast(TupleExp)arg,tdom=dom.isTupleTy();
		if(isTuple&&tpl&&tdom&&tdom.length==tpl.length) return iota(tpl.length).all!(i=>isSubtype(tpl.e[i].type,tdom[i])||convertsStated(tpl.e[i],tdom[i]));
		return convertsStated(arg,dom);
	}
	private bool mentionsParameters(){
		return names.any!(n=>n!=Id()&&cod.hasFreeVar(n));
	}
	private Expression codomainAt(Expression arg,bool isSquare){ // (`tryApply` for comparisons: a codomain that does not mention the parameters is compared as it is, without the transition of its type `let`s, which copies them, also those of the function types in it)
		if(mentionsParameters()) return tryApply(arg,isSquare);
		if(isSquare!=this.isSquare||!isSubtype(arg.type,dom)) return null;
		return cod;
	}
	private Expression applyUnchecked(Expression arg,Scope target){
		MapSX!(Id,Expression) subst;
		static Expression value(Expression e){ // (e.g., `n` for an implicit duplicate of `n`, and without the brackets of `f[n]`)
			static if(language==silq) e=withoutDeclarations(e);
			e=e.eval();
			if(!cast(Identifier)e&&!cast(LiteralExp)e||!e.implicitDup&&!e.brackets) return e;
			Expression.CopyArgs cargs={preserveSemantic: true};
			e=e.copy(cargs);
			e.implicitDup=false;
			e.constLookup=true;
			e.brackets=0;
			return e;
		}
		if(isTuple){
			auto targTy=arg.type.isTupleTy();
			if(!targTy) return null; // (arg.type may be ⊥)
			assert(!!tdom);
			auto targ=cast(TupleExp)arg;
			if(targ&&targ.length==names.length){
				foreach(i,n;names) subst[n]=value(targ.e[i]);
			}else{
				foreach(i,n;names){
					auto exp=new IndexExp(arg,LiteralExp.makeInteger(i));
					exp.type=targTy[i];
					exp.setSemCompleted();
					subst[n]=exp.eval();
				}
			}
		}else{
			assert(names.length==1);
			subst[names[0]]=value(arg);
		}
		// the codomain moves from the expression context of the callee into a
		// type used at the call site; transition it to the type context first
		import ast.substitute: transitionToType;
		auto r=transitionToType(cod,target);
		subst=lengthsOfArguments(r,subst);
		static if(language==psi) if(isSquare) foreach(name;names) if(auto p=subst.getPtr(name))
			if(isType(*p)) *p=unfoldTypeVariables(*p);
		return r.substitute(subst);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=sameShape(rhs);
		if(!r) return false;
		assert(isTuple==r.isTuple);
		if(isConst!=r.isConst||isSquare!=r.isSquare||annotation!=r.annotation||captureAnnotation!=r.captureAnnotation||
		   isClassical_!=r.isClassical_||nargs!=r.nargs)
			return false;
		auto flipped=ctx.flipped();
		return this.isSubtypeImpl(r,&ctx)&&r.isSubtypeImpl(this,&flipped);
	}
	auto isConstForReverse(){
		return iota(nargs).map!(i=>argConstForReverse(i));
	}
	private auto isConstForSubtyping(){
		return iota(nargs).map!(i=>argConstForSubtyping(i));
	}

	bool isConstCompatible(ProductTy rhs){
		assert(isTuple == rhs.isTuple);
		assert(nargs == rhs.nargs);
		return iota(nargs).all!(i =>
			argConst(i) == rhs.argConst(i) ||
			argTy(i).isClassical || rhs.argTy(i).isClassical
		);
	}

	override bool isSubtypeImpl(Expression rhs,EqualityContext* ctx){
		auto r=sameShape(rhs);
		if(!r) return false;
		if(isSquare!=r.isSquare||nargs!=r.nargs||!isConstCompatible(r))
			return false;
		if(annotation<r.annotation||!captureAnnotationSubtype(captureAnnotation,r.captureAnnotation)||!isClassical_&&r.isClassical_)
			return false;
		auto name=freshName(Id(),r);
		auto vars=varTy(name,r.dom);
		if(ctx){
			auto flipped=ctx.flipped(); // (the domain is contravariant)
			if(!isSubtype(r.dom,dom,&flipped)) return false;
		}else if(!isSubtype(r.dom,dom)) return false;
		auto lCod=mentionsParameters()?applyUnchecked(vars,null):cod; // (see `codomainAt`)
		auto rCod=r.mentionsParameters()?r.applyUnchecked(vars,null):r.cod;
		if(!lCod) return false;
		assert(!!rCod);
		return isSubtype(lCod,rCod,ctx);
	}
	override Expression combineTypesImpl(Expression rhs,bool meet,EqualityContext* here){
		auto r=cast(ProductTy)rhs;
		if(!r) return null;
		if(!captureAnnotationCombinable(captureAnnotation,r.captureAnnotation,meet)) return null;
		CaptureAnnotation ncaptureAnnotation;
		// ignore const classical captures for combining capture annotations:
		auto classicalConst1=isClassical_&&captureAnnotation==CaptureAnnotation.const_;
		auto classicalConst2=r.isClassical_&&r.captureAnnotation==CaptureAnnotation.const_;
		if(classicalConst1&&classicalConst2) ncaptureAnnotation=CaptureAnnotation.const_;
		else if(classicalConst1) ncaptureAnnotation=r.captureAnnotation;
		else if(classicalConst2) ncaptureAnnotation=captureAnnotation;
		else ncaptureAnnotation=combineCaptureAnnotation(captureAnnotation,r.captureAnnotation,meet);
		auto nannotation=meet?max(annotation,r.annotation):min(annotation,r.annotation);
		auto nisClassical=meet?isClassical_||r.isClassical_:isClassical_&&r.isClassical_;
		auto ndom=combineTypes(dom,r.dom,!meet,here);
		if(!ndom) return null;
		auto tpl=isTuple?ndom.isTupleTy():null;
		if(isTuple!=r.isTuple||isTuple&&!tpl||isTuple&&names!=r.names){
			auto nl=setTuple(false);
			auto nr=r.setTuple(false);
			if(!nl||!nr) return null;
			return combineTypes(nl,nr,meet,here);
		}
		if(!equal(isConstForSubtyping,r.isConstForSubtyping)||isSquare!=r.isSquare||nargs!=r.nargs)
			return null;
		auto nIsConst=isConst==r.isConst?isConst:zip(isConst,r.isConst).map!(x=>x[0]&&x[1]).array;
		if(isTuple){
			assert(names==r.names);
			assert(!!tpl);
			if(tpl.length!=names.length) return null;
			auto vars=new TupleExp(iota(names.length).map!(i=>cast(Expression)varTy(names[i],tpl[i])).array);
			vars.type=ndom;
			vars.setSemCompleted();
			auto lCod=codomainAt(vars,isSquare);
			auto rCod=r.codomainAt(vars,isSquare);
			if(!lCod||!rCod) return null;
			auto ncod=combineTypes(lCod,rCod,meet,here);
			if(!ncod) return null;
			return productTy(nIsConst,names,ndom,ncod,isSquare,isTuple,ncaptureAnnotation,nannotation,nisClassical);
		}else{
			Expression lCod,rCod;
			auto nnames=this.names;
			if(names[0]!=Id()||r.names[0]!=Id()){
				auto name=nnames[0];
				if(names[0]!=r.names[0]){
					name=freshName(Id(),r);
					nnames=[name];
				}
				auto var=varTy(name,ndom);
				lCod=codomainAt(var,isSquare);
				rCod=r.codomainAt(var,isSquare);
			}else{
				lCod=cod;
				rCod=r.cod;
			}
			if(!lCod||!rCod) return null;
			auto ncod=combineTypes(lCod,rCod,meet,here);
			if(!ncod) return null;
			return productTy(nIsConst,nnames,ndom,ncod,isSquare,isTuple,ncaptureAnnotation,nannotation,nisClassical);
		}
	}
	final ProductTy setCaptureAnnotation(CaptureAnnotation captureAnnotation){
		return productTy(isConst,names,dom,cod,isSquare,isTuple,captureAnnotation,annotation,isClassical_);
	}
	final ProductTy setAnnotation(Annotation annotation){
		return productTy(isConst,names,dom,cod,isSquare,isTuple,captureAnnotation,annotation,isClassical_);
	}
	ProductTy setTuple(bool tuple)in{
		assert(!tuple||dom.isTupleTy());
	}do{
		if(tuple==isTuple) return this;
		Id[] nnames;
		bool[] nIsConst;
		if(tuple){
			auto tpl=dom.isTupleTy();
			assert(!!tpl);
			assert(!isTuple&&names.length==1);
			nnames=iota(tpl.length).map!(i=>Id.intern(names[0].str~lowNum(i))).array;
			assert(isConst.length==1);
			nIsConst=isConst[0].repeat(tpl.length).array;
		}else{
			if(!isConst.empty&&!isConst.all!(x=>x==isConst.front))
				return null;
			nnames=[Id.intern("t")];
			nIsConst=[isConst.empty?false:isConst.front];
		}
		foreach(i,ref nn;nnames) while(hasFreeVar(nn)) nn=nn.apos;
		Expression narg;
		if(tuple){
			auto tpl=dom.isTupleTy();
			assert(!!tpl);
			assert(!isTuple&&names.length==1);
			auto vars=new TupleExp(iota(nnames.length).map!(i=>cast(Expression)varTy(nnames[i],tpl[i])).array);
			vars.type=dom;
			vars.setSemCompleted();
			narg=vars;
		}else{
			assert(isTuple&&nnames.length==1);
			narg=varTy(nnames[0],dom);
		}
		auto ncod=tryApply(narg,isSquare);
		assert(!!ncod);
		return productTy(nIsConst,nnames,dom,ncod,isSquare,tuple,captureAnnotation, annotation,isClassical(this));
	}
	override ProductTy getClassical(){
		static if(language==silq) {
			if(classicalTy) return classicalTy;
			if(isClassical_) return classicalTy=this;
			return classicalTy=productTy(isConst, names, dom, cod, isSquare, isTuple, captureAnnotation, annotation, true);
		} else {
			return this;
		}
	}
	override int componentsImpl(scope int delegate(Expression) e){
		return 0; // TODO: ok?
	}
	override Expression evalImpl(){
		assert(isTypeTy(type));
		auto ndom=dom;
		auto ncod=cod.eval();
		return productTy(isConst,names,ndom,ncod,isSquare,isTuple,captureAnnotation,annotation,isClassical_);
	}
}

ProductTy productTy(bool[] isConst,Id[] names,Expression dom,Expression cod,bool isSquare,bool isTuple,CaptureAnnotation captureAnnotation,Annotation annotation,bool isClassical)in{
	assert(dom && dom.isSemEvaluated(), format("function domain not analyzed: %s", dom));
	assert(cod && cod.isSemEvaluated());
	if(isTuple){
		auto tdom=dom.isTupleTy();
		assert(tdom&&names.length==tdom.length&&isConst.length==tdom.length);
	}else assert(names.length==1&&isConst.length==1);
}do{
	return memoize!((bool[] isConst,Id[] names,Expression dom,Expression cod,bool isSquare,bool isTuple,CaptureAnnotation captureAnnotation, Annotation annotation,bool isClassical){
		Expression[] types;
		if(isTuple) {
			auto tdom = dom.isTupleTy;
			assert(tdom);
			types = iota(tdom.length).map!(i => tdom[i]).array;
		} else {
			types = [dom];
		}
		assert(types.length == names.length);
		auto params = new Parameter[names.length];
		MapSX!(Id,Expression) subst;
		foreach(i, name; names) {
			Identifier id;
			if(name) {
				id = varTy(name, types[i]);
				if(name) subst[name] = id;
			}
			auto p = new Parameter(isConst[i], id, types[i]);
			params[i] = p;
			p.vtype = p.dtype;
			p.setSemEvaluated();
		}
		cod = cod.substitute(subst);
		auto r = new ProductTy(params, cod, isSquare, isTuple, captureAnnotation, annotation, isClassical);
		r.dom = dom;
		r.type = typeOfProductTy(isConst, names, dom, cod, isSquare, isTuple, captureAnnotation, annotation, isClassical);
		r.setSemEvaluated();
		return r;
	})(isConst, names, dom, cod, isSquare, isTuple, captureAnnotation, annotation, isClassical);
}

alias FunTy=ProductTy;
FunTy funTy(bool[] isConst,Expression dom,Expression cod,bool isSquare,bool isTuple,Annotation annotation,bool isClassical)in{
	assert(dom&&cod);
	if(isTuple){
		auto tdom=dom.isTupleTy();
		assert(tdom&&isConst.length==tdom.length);
	}else assert(isConst.length==1);
}do{
	auto nargs=1+[].length;
	if(isTuple) if(auto tpl=dom.isTupleTy()) nargs=tpl.length;
	return productTy(isConst,iota(nargs).map!(_=>Id()).array,dom,cod,isSquare,isTuple,CaptureAnnotation.const_,annotation,isClassical);
}

FunTy funTy(Expression dom,Expression cod,bool isSquare,bool isTuple,Annotation annotation,bool isClassical)in{
	assert(dom&&cod);
}do{
	auto nargs=1+[].length;
	if(isTuple) if(auto tpl=dom.isTupleTy()) nargs=tpl.length;
	return funTy(false.repeat(nargs).array,dom,cod,isSquare,isTuple,annotation,isClassical);
}

FunTy funTy(Expression dom,Expression cod,bool isSquare,bool isTuple,bool isClassical)in{
	assert(dom&&cod);
}do{
	return funTy(dom,cod,isSquare,isTuple,pure_,isClassical);
}

class UnionTy: Type{ // (`⋃[x:τ]. ρ`: the values of the types `ρ[v/x]` for the values `v` of the classical type `τ`, see also `unionLayer`)
	Parameter[] params; // (the binder `x:τ`)
	Expression cod;
	this(Parameter param,Expression cod)in{
		assert(param&&cod);
	}do{
		this.params=[param];
		this.cod=cod;
	}
	@property Id name(){ return params[0].name?params[0].getId:Id(); }
	@property Expression dom(){ return params[0].vtype; }
	override UnionTy copyImpl(CopyArgs args){
		auto self=this;
		if(!args.preserveSemantic&&isSemEvaluated()&&name){ // (see `mentionsSourceName`)
			auto n=name;
			while(n!=name&&hasFreeVar(n)||mentionsSourceName(this,n)) n=n.apos;
			self=relabel(n);
		}
		return new UnionTy(self.params[0].copy(args),self.cod.copy(args));
	}
	override string toString(){
		string r="⋃";
		Expression e=this;
		for(auto ut=cast(UnionTy)e;ut;ut=cast(UnionTy)e){
			auto p=ut.params[0],ty=p.vtype?p.vtype:p.dtype;
			r~="["~(p.name?p.name.toString():"_")~(ty?":"~ty.toString():"")~"]";
			e=ut.cod;
		}
		return r~". "~e.toString();
	}
	override bool isConstant(){ return dom.isConstant()&&cod.isConstant(); }
	override bool isTotal(){ return dom.isTotal()&&cod.isTotal(); }
	override int freeVarsImpl(scope int delegate(Identifier) dg){
		if(auto ty=dom?dom:params[0].dtype) if(auto r=ty.freeVarsImpl(dg)) return r;
		auto n=name;
		return cod.freeVarsImpl(v=>n&&v.id==n?0:dg(v));
	}
	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){
		if(auto ty=dom?dom:params[0].dtype) if(auto r=ty.freeIdentifiersImpl(dg)) return r;
		auto n=name;
		return cod.freeIdentifiersImpl(id=>n&&id.id==n?0:dg(id));
	}
	Id freshName(scope Expression[] avoid...){ // (a name for the bound variable that does not capture a variable of `avoid` or of the union)
		auto nn=name?name:Id.intern("x");
		while(avoid.any!(e=>e.hasFreeVar(nn))||nn!=name&&hasFreeVar(nn)) nn=nn.apos;
		return nn;
	}
	UnionTy relabel(Id nname)in{
		assert(!!nname);
	}do{
		if(nname==name) return this;
		auto ncod=name?cod.substitute(name,varTy(nname,dom)):cod;
		return unionTy(nname,dom,ncod);
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto n=name;
		if(n){
			Expression[] captures;
			foreach(k,v;subst) if(k!=n&&v.hasFreeVar(n)&&cod.hasFreeVar(k)) captures~=v;
			if(captures.length){
				foreach(k,v;subst) captures~=v;
				return relabel(freshName(captures)).substituteImpl(subst,tt);
			}
		}
		auto ndom=dom.substitute(subst,tt);
		auto nsubst=subst.dup;
		if(n) nsubst.remove(n);
		auto ncod=cod.substitute(nsubst,tt);
		return unionLayer(n,ndom,ncod);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto n=freshName(rhs);
		while(n in subst) n=n.apos;
		MapSX!(Id,UnificationResult) nsubst;
		foreach(k,v;subst) nsubst[k]=v;
		bool r;
		auto ru=cast(UnionTy)rhs;
		if(ru) while(ru.hasFreeVar(n)||n in subst) n=n.apos;
		auto lcod=relabel(n).cod;
		auto viaSubtype=!cast(UnionTy)lcod; // (the unification of the members of a nested union falls back to the subtype check only for the whole union, see `Expression.unify`, not for each of its layers, which would search the witnesses of the layers within it again, e.g., where the member does not unify for any values of the bound variables)
		if(ru) r=dom.unify(ru.dom,nsubst,meet)&&lcod.unify(ru.relabel(n).cod,nsubst,meet,viaSubtype);
		else{ // (a member of the union: its bound variable is local to the unification, e.g., `a:=𝔹` for `⋃[n:!ℕ]. a^n` and `𝔹^3`, see `isSubtypeOfUnion`)
			if(!meet) nsubst[n]=UnificationResult(true,combiningTypes);
			r=lcod.unify(rhs,nsubst,meet,viaSubtype);
		}
		foreach(k,v;nsubst) if(k!=n) subst[k]=v;
		return r;
	}
	override Expression evalImpl(){
		return unionOf(name,dom.eval(),cod.eval());
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(UnionTy)rhs;
		if(!r||!isEqual(dom,r.dom,&ctx)) return false;
		auto n=freshName(r);
		return isEqual(relabel(n).cod,r.relabel(n).cod,&ctx);
	}
	override bool isSubtypeImpl(Expression rhs,EqualityContext* ctx){ // (each member is a subtype of `rhs`: the bound variables of the layers are not among its variables)
		Expression member=this;
		Expression[] same; // (the witnesses of the members at the same values, layer by layer, e.g., for `⋃[a:*]. !a × (a !→ a)`, where unification does not find `a`: `unionWitness` tries them after those that unification finds, as the members of the layers would otherwise be compared once for each of the choices for the outer layers, e.g., for the nested unions of the types of the values of functions that return themselves, see `astopt.inferenceLimit`)
		for(auto u=cast(UnionTy)member;u;u=cast(UnionTy)member){
			auto n=u.freshName([rhs]~same);
			same~=varTy(n,u.dom);
			member=u.relabel(n).cod;
		}
		if(!cast(UnionTy)rhs) return isSubtype(member,rhs,ctx);
		return isSubtypeUncached(member,rhs,ctx,same);
	}
	private bool isSimplerThan(UnionTy rhs){ // (fewer witnesses or smaller members, e.g., `⋃[n:!ℕ]. 𝔹^(n sub 1)` than `⋃[n:!ℕ]. 𝔹^((n sub 1) sub 1)`)
		static size_t[2] complexity(UnionTy type){ // (the numbers of its layers and of the subexpressions of its members)
			size_t[2] r;
			Expression member=type;
			for(;cast(UnionTy)member;member=(cast(UnionTy)member).cod) r[0]++;
			foreach(x;member.subexpressions) r[1]++;
			return r;
		}
		return complexity(this)[]<complexity(rhs)[];
	}
	override Expression combineTypesImpl(Expression rhs,bool meet,EqualityContext* here){
		if(isSubtype(rhs,this,here)){
			auto ru=cast(UnionTy)rhs;
			if(!meet&&(!ru||ru.isSimplerThan(this))&&isSubtype(this,rhs,here)) return rhs; // (the simpler one of two that have the same values, e.g., `⋃[a:!ℕ]. 𝔹^(n+a)` and `⋃[a:!ℕ][b:!ℕ]. 𝔹^((n+a)+b)`; otherwise, the types of a loop whose body appends an array of any length would grow with each iteration of the analysis)
			return meet?rhs:this;
		}
		if(isSubtype(this,rhs,here)) return meet?this:rhs;
		if(!meet) if(auto r=joinInstances(rhs,here)) return r;
		if(!meet){ // (the generalization of the members and `rhs`, which keeps the relations between the lengths of their vectors, e.g., `⋃[m:!ℕ]. (!ℕ^m)^2` for `⋃[n:!ℕ]. (!ℕ^(n+2))^2` and `(!ℕ^1)^2`, see `generalize`)
			auto n=freshName(rhs),lc=relabel(n).cod;
			Expression rc=rhs;
			Id rn;
			if(auto ru=cast(UnionTy)rhs){
				rn=ru.freshName(lc);
				while(rn==n) rn=rn.apos;
				rc=ru.relabel(rn).cod;
			}
			Expression[2][] lengths;
			Id[] names;
			Expression[] doms;
			if(auto g=generalize(lc,rc,lengths,names,doms,[lc,rc],here)) if(!g.hasFreeVar(n)&&!(rn&&g.hasFreeVar(rn))){
				foreach_reverse(i,name;names) g=unionOf(name,doms[i],g);
				if(isSubtype(this,g,here)&&isSubtype(rhs,g,here)) return g;
			}
		}
		if(auto ru=cast(UnionTy)rhs) if(isEqual(dom,ru.dom,here)){
			auto n=freshName(ru);
			if(auto ncod=combineTypes(relabel(n).cod,ru.relabel(n).cod,meet,here)) return unionOf(n,dom,ncod);
		}
		auto n=freshName(rhs); // (the members combined with `rhs`, e.g., `!ℕ[]` for `⋃[n:!ℕ]. !ℕ^(n+2)` and `!ℕ^0`)
		if(auto ncod=combineTypes(relabel(n).cod,rhs,meet,here)){
			auto r=unionOf(n,dom,ncod);
			if(meet?isSubtype(r,this,here)&&isSubtype(r,rhs,here):isSubtype(this,r,here)&&isSubtype(rhs,r,here)) return r;
		}
		return null;
	}
	private Expression joinInstances(Expression rhs,EqualityContext* here){ // (the generalization of the members of all layers and of `rhs` that keeps the lengths of the vectors of the members that mention the bound variables of the layers where the lengths of `rhs` at the same positions are their values for values of those variables that unification finds, e.g., `⋃[t:!ℕ^3]. 𝔹^t[0] × 𝔹[]` for `⋃[t:!ℕ^3]. ⋃[w:!ℕ^3]. 𝔹^t[0] × 𝔹^w[1]` and `𝔹^s[0] × 𝔹[]`, where the generalization of the lengths alone gives `⋃[m:!ℕ]. 𝔹^m × 𝔹[]`, whose annotation to the union of the first components fails; or `null`)
		Instances instances;
		Expression body=this;
		for(auto u=cast(UnionTy)body;u;u=cast(UnionTy)body){
			auto n=u.freshName(rhs);
			while(instances.layers.canFind(n)) n=n.apos;
			instances.layers~=n;
			instances.doms~=u.dom;
			body=u.relabel(n).cod;
		}
		Id[] rlayers; // (of `rhs`, which the result does not mention)
		Expression rbody=rhs;
		for(auto u=cast(UnionTy)rbody;u;u=cast(UnionTy)rbody){
			auto n=u.freshName(body);
			while(instances.layers.canFind(n)||rlayers.canFind(n)) n=n.apos;
			rlayers~=n;
			rbody=u.relabel(n).cod;
		}
		Expression[2][] lengths;
		Id[] names;
		Expression[] doms;
		auto g=generalize(body,rbody,lengths,names,doms,[body,rbody],here,&instances);
		if(!g||!instances.used||rlayers.any!(n=>g.hasFreeVar(n))) return null; // (otherwise as below)
		foreach_reverse(i,name;names) g=unionOf(name,doms[i],g);
		foreach_reverse(i,n;instances.layers) g=unionOf(n,instances.doms[i],g);
		if(isSubtype(this,g,here)&&isSubtype(rhs,g,here)) return g;
		return null;
	}
	override Expression getClassical(){
		auto ncod=cod.getClassical();
		return ncod?unionLayer(name,dom,ncod):null;
	}
	override Expression getQuantum(){
		auto ncod=cod.getQuantum();
		return ncod?unionLayer(name,dom,ncod):null;
	}
	override bool mayBeClassical(){ return cod.mayBeClassical(); }
	override bool mayBeQuantum(){ return cod.mayBeQuantum(); }
	override int componentsImpl(scope int delegate(Expression) dg){
		return 0; // (as for `ProductTy`, see `freeIdentifiers`)
	}
}

private struct Instances{ // (the bound variables of the layers of a union, and the values for them that unification finds from the lengths of the vectors of the other type at the positions of those of the members that mention them, the first one for each, see `UnionTy.joinInstances`)
	Id[] layers;
	Expression[] doms;
	MapSX!(Id,Expression) values;
	bool used; // (whether a length of the other type is an instance)
	bool instance(Expression la,Expression lb,EqualityContext* here){ // (`lb` is `la` for the values of the bound variables)
		if(layers.any!(n=>n !in values&&la.hasFreeVar(n))){
			MapSX!(Id,Expression.UnificationResult) subst;
			foreach(n;layers) if(n !in values) subst[n]=Expression.UnificationResult.init;
			la.substitute(values).eval().unify(lb,subst,false); // (its bounds are candidates also where it fails, see `unionWitness`)
			foreach(i,n;layers){
				if(n in values) continue;
				auto w=subst[n].bound(false);
				if(w&&w.type&&isSubtype(w.type,doms[i].substitute(values))) values[n]=w;
			}
		}
		if(!values.length||!sameLengths(la.substitute(values).eval(),lb,here)) return false;
		used=true;
		return true;
	}
}
private Expression generalize(Expression a,Expression b,ref Expression[2][] lengths,ref Id[] names,ref Expression[] doms,Expression[] avoid,EqualityContext* here,Instances* instances=null){ // (a type whose instances are `a` and `b`, with a variable for each pair of different lengths of their vectors, the same variable for the same pair; or `null`, see `UnionTy.combineTypesImpl`; `here`: see `combineTypes`; `instances`: the lengths of `a` whose instances those of `b` are are kept)
	if(a==b) return a;
	Id freshName(string base){
		auto name=Id.intern(base);
		while(avoid.any!(e=>e.hasFreeVar(name))||names.canFind(name)) name=name.apos;
		return name;
	}
	Expression length(Expression la,Expression lb,bool fresh=true){ // (of vectors, or the widths of fixed-size integers, which have no variable of their own: integers of different widths on different paths are incompatible)
		Expression num=sameLengths(la,lb,here)?joinedLength(la,lb,here):null;
		if(!num&&instances&&instances.instance(la,lb,here)) num=la;
		foreach(i,p;lengths) if(!num&&p[0]==la&&p[1]==lb) num=varTy(names[i],doms[i]);
		if(!num) if(auto ia=cast(IndexExp)la) if(auto ib=cast(IndexExp)lb){ // (the same component of classical vectors or arrays, e.g., `t[1]` and `t₍₁₎[1]`: a variable for the whole vector, whose component it keeps, as the witnesses of the decays of the types that mention the vector do; not for components of slices, e.g., `t'[0..2][0]` for the decay of `vector(t[0..2][0],…)`, whose decay gives the whole vector a variable, not the slice)
			auto ta=ia.e.type,tb=ib.e.type;
			if(cast(Identifier)ia.e&&cast(Identifier)ib.e&&ta&&tb&&ta==tb&&ta.isClassical()&&(cast(VectorTy)ta||cast(ArrayTy)ta)&&ia.type&&sameLengths(ia.a,ib.a,here)){
				Expression w=null;
				foreach(i,p;lengths) if(p[0]==ia.e&&p[1]==ib.e) w=varTy(names[i],doms[i]);
				if(!w){
					auto name=freshName("w");
					lengths~=[ia.e,ib.e];
					names~=name;
					doms~=ta;
					w=varTy(name,ta);
				}
				auto idx=new IndexExp(w,ia.a);
				idx.type=ia.type;
				idx.setSemCompleted();
				num=idx.eval();
			}
		}
		if(!num&&fresh){
			auto name=freshName("m");
			lengths~=[la,lb];
			names~=name;
			doms~=ℕt(true);
			num=varTy(name,ℕt(true));
		}
		return num;
	}
	auto va=cast(VectorTy)a,vb=cast(VectorTy)b;
	if(va&&vb){
		Expression next=null;
		if(isZero(va.num)!=isZero(vb.num)) next=isZero(va.num)?vb.next:va.next; // (as for joins, see `VectorTy.combineTypesImpl`)
		if(!next||next.freeIdentifiers.any!(id=>true)) next=generalize(va.next,vb.next,lengths,names,doms,avoid,here,instances);
		if(!next) return null;
		return vectorTy(next,length(va.num,vb.num));
	}
	auto fa=isFixedIntTy(a),fb=isFixedIntTy(b);
	if(fa&&fb&&fa.isSigned==fb.isSigned&&fa.isClassical==fb.isClassical){ // (as for vectors)
		auto bits=length(fa.bits,fb.bits,false);
		if(!bits) return joinTypes(a,b,here);
		auto ce=cast(CallExp)unfoldTypeVariable(a);
		auto r=new CallExp(ce.e,bits,true,fa.isClassical);
		r.loc=ce.loc;
		r.type=ce.type;
		r.constLookup=true;
		r.setSemEvaluated();
		return r;
	}
	auto aa=cast(ArrayTy)a,ab=cast(ArrayTy)b;
	if(aa&&ab){
		auto next=generalize(aa.next,ab.next,lengths,names,doms,avoid,here,instances);
		return next?arrayTy(next):null;
	}
	auto ta=a.isTupleTy(),tb=b.isTupleTy();
	if(ta&&tb&&ta.length==tb.length&&(cast(TupleTy)a||cast(TupleTy)b))
		return mapComponents!((a,b)=>generalize(a,b,lengths,names,doms,avoid,here,instances))(ta,tb);
	return joinTypes(a,b,here);
}
Expression unionOf(Id name,Expression dom,Expression cod){ // (`⋃[name:dom]. cod`, normalized as by its evaluation, see `UnionTy.evalImpl`)
	if(!name||!cod.hasFreeVar(name)) if(!isEmpty(dom)) return cod; // (`⋃[x:τ]. ρ ⊆ ρ`, and `ρ ⊆ ⋃[x:τ]. ρ` with any witness)
	if(auto vt=cast(VectorTy)cod) if(auto id=cast(Identifier)vt.num) // (`⋃[n:!ℕ]. τ^n` and `τ[]` are mutual subtypes)
		if(id.id==name&&!vt.next.hasFreeVar(name)&&dom==ℕt(true)) return arrayTy(vt.next);
	return unionTy(name,dom,cod);
}
Expression unionLayer(Id name,Expression dom,Expression cod){ // (`⋃[name:dom]. cod` for the values of another union, e.g., after a substitution: they have a witness also where `unionOf` drops the layer, e.g., for `⋃[m:!ℕ]. !ℕ^m`, the type of the parameter of `f[0]` for `def f[n:!ℕ](x:⋃[m:!ℕ]. !ℕ^(n+m))`)
	return name&&(cod.hasFreeVar(name)||anyWitness(dom))?unionTy(name,dom,cod):unionOf(name,dom,cod);
}
private Expression withoutLayers(Expression type){ // (a union that is a join, without the layers that `unionOf` drops)
	auto ut=cast(UnionTy)type;
	if(!ut) return type;
	auto cod=withoutLayers(ut.cod),r=unionOf(ut.name,ut.dom,cod);
	return cod is ut.cod&&cast(UnionTy)r?type:r;
}
Expression anyWitness(Expression dom){ // (a value of the domain of a union whose members do not mention the bound variable, e.g., for `⋃[m:!ℕ]. !ℕ^0`, or `null`)
	if(!dom.isClassical()) return null;
	auto type=isNumericTy(dom);
	if(type==NumericType.none) return null;
	return type==NumericType.Bool?LiteralExp.makeBoolean(false):LiteralExp.makeInteger(0);
}
Expression widenUnions(Expression type,Expression previous){ // (the type `type` of an iteration of an inference, after `previous`: where it has more boolean witnesses, their sums become natural numbers, e.g., `⋃[m:!ℕ]. 𝔹^(m+1)` for `⋃[m:!𝔹][m':!𝔹]. 𝔹^((m+m')+1)` after `⋃[m:!𝔹]. 𝔹^(m+1)` for `repeat s { m:=measure(1:𝔹); z:=z~vector(m,1:𝔹); }`: otherwise, each iteration would add another one)
	static size_t count(Expression type){
		size_t r=0;
		for(auto ut=cast(UnionTy)type;ut;ut=cast(UnionTy)type){
			if(ut.dom==Bool(true)) r++;
			type=ut.cod;
		}
		if(auto tt=cast(TupleTy)type) foreach(run;tt.runs) r+=count(run.type);
		else if(auto vt=cast(VectorTy)type) r+=count(vt.next);
		else if(auto at=cast(ArrayTy)type) r+=count(at.next);
		return r;
	}
	if(!type||!previous||type==previous) return type;
	auto before=count(previous);
	if(!before||count(type)<=before) return type;
	Expression rec(Expression type){
		if(cast(UnionTy)type){
			Id[] names;
			Expression[] doms;
			auto members=type;
			for(auto ut=cast(UnionTy)members;ut;ut=cast(UnionTy)members){
				auto name=ut.freshName(type);
				while(names.canFind(name)) name=name.apos;
				names~=name;
				doms~=ut.dom;
				members=ut.relabel(name).cod;
			}
			members=rec(members);
			Expression pack(Id[] names,Expression[] doms,Expression members){
				foreach_reverse(i,name;names) members=unionOf(name,doms[i],members);
				return members;
			}
			auto r=pack(names,doms,members);
			foreach(i;0..names.length) if(i<names.length&&doms[i]==Bool(true)) for(size_t j=i+1;j<names.length;){
				if(doms[j]==Bool(true)){
					MapSX!(Id,Expression) subst;
					subst[names[i]]=varTy(names[i],ℕt(true));
					subst[names[j]]=LiteralExp.makeInteger(0);
					auto nnames=names[0..j]~names[j+1..$],ndoms=doms[0..j]~doms[j+1..$],nmembers=members.substitute(subst).eval();
					ndoms[i]=ℕt(true);
					auto nr=pack(nnames,ndoms,nmembers);
					if(isSubtype(r,nr)){
						names=nnames, doms=ndoms, members=nmembers, r=nr;
						continue;
					}
				}
				j++;
			}
			return r;
		}
		if(auto tt=cast(TupleTy)type) return mapComponents!rec(tt);
		if(auto vt=cast(VectorTy)type) return vectorTy(rec(vt.next),vt.num);
		if(auto at=cast(ArrayTy)type) return arrayTy(rec(at.next));
		return type;
	}
	return rec(type);
}
UnionTy arrayUnion(ArrayTy at,Expression[] avoid){ // (`⋃[n:!ℕ]. τ^n` for `τ[]`, whose bound variable the types of `avoid` do not mention)
	Id n=Id.s!"n";
	while(only(cast(Expression)at).chain(avoid).any!(e=>e.hasFreeVar(n))) n=n.apos;
	return unionTy(n,ℕt(true),vectorTy(at.next,varTy(n,ℕt(true))));
}
UnionTy unionTy(Id name,Expression dom,Expression cod)in{
	assert(dom&&dom.isSemEvaluated());
	assert(cod&&cod.isSemEvaluated());
}do{
	return memoize!((Id name,Expression dom,Expression cod){
		Identifier id=null;
		if(name){
			id=varTy(name,dom);
			cod=cod.substitute(name,id);
		}
		auto p=new Parameter(true,id,dom);
		p.vtype=p.dtype;
		p.setSemEvaluated();
		auto r=new UnionTy(p,cod);
		r.type=typeOfUnionTy(name,dom,cod);
		r.setSemEvaluated();
		return r;
	})(name,dom,cod);
}
Expression typeOfUnionTy(Id name,Expression dom,Expression cod){ // (the values of the bound variable are classical data of the values of the union, as the lengths of arrays, see `typeOfArrayTy`)
	if(!name||!cod.hasFreeVar(name)&&isEmpty(dom)) return cod.type;
	if(auto r=joinTypes(ctypeTy,cod.type)) return r;
	return cod.type;
}

/// a witness `w:τ` with `lhs ⊆ ρ[w/x]` for `rhs=⋃[x:τ]. ρ`, from the bounds that unification determines, the least one first, e.g., `n` for `𝔹^n ⊆ ⋃[m:!ℕ]. 𝔹^m`, or `null`; `stated`: the type of the value that the program states, which unification tries first, see `statedType`
/// the innermost scope of the uses of variables in `e`, whose facts hold for their values; `null` if it is unknown
Scope scopeOfUses(Expression e){
	Scope at=null;
	foreach(id;e.freeIdentifiers){
		auto s=id.scope_;
		if(!s||s is at) continue;
		if(!at||s.isNestedIn(at)) at=s;
		else if(!at.isNestedIn(s)) return null;
	}
	return at;
}
Expression unionWitness(Expression lhs,UnionTy rhs,out UnionTy relabeled,EqualityContext* ctx=null,Expression stated=null,Expression[] same=null){ // (`same`: the witnesses of the members at the same values for the layers of `rhs`, which it tries last, see `UnionTy.isSubtypeImpl`)
	auto n=stated?rhs.freshName(lhs,stated):rhs.freshName(lhs);
	auto u=rhs.relabel(n);
	relabeled=u;
	Expression[] tried; // (each candidate once: e.g., the bounds are often equal, and the check of a nested union repeats the checks of its layers)
	bool witnesses(Expression w){
		if(tried.canFind(w)) return false;
		tried~=w;
		if(!w.type||!isSubtype(w.type,u.dom)) return false;
		auto member=u.cod.substitute(n,w);
		return same.length>1?isSubtypeUncached(lhs,member,ctx,same[1..$]):isSubtype(lhs,member,ctx);
	}
	foreach(from;statedFirst(stated,lhs)?only(stated,lhs):only(lhs,stated)){
		if(!from) continue;
		MapSX!(Id,Expression.UnificationResult) subst;
		auto determined=Expression.UnificationResult(true,combiningTypes);
		determined.scope_=scopeOfUses(from); // (e.g., `x sub 5` for `𝔹^x` and `⋃[k:!ℕ]. 𝔹^(k+5)` after `assert(x≥5)`)
		subst[n]=determined;
		u.cod.unify(from,subst,false,false); // (its bounds are candidates also where it fails, e.g., `𝔹` for `!𝔹 × (𝔹 !→ 𝔹)` and `⋃[a:*]. !a × (a !→ a)`, whose lower bound `!𝔹` from `!a` does not unify with `𝔹`; so it does not fall back to the subtype check, which gives no bounds and which would search the witnesses of the layers of a nested union again, see `Expression.unify`)
		Expression[] candidates;
		foreach(w;only(subst[n].bound(false),subst[n].bound(true))){
			if(!w) continue;
			candidates~=w;
			if(isType(w)) foreach(v;only(w.getClassical(),w.getQuantum())) if(v) candidates~=v; // (e.g., `a` for `!a × (a !→ a)`, whose lower bound is `!a`)
		}
		foreach(w;candidates) if(witnesses(w)) return w;
	}
	if(same.length&&witnesses(same[0])) return same[0];
	static bool hasNoElements(Expression type){ // (e.g., `⊥^0`, the type of `[]`, also as a part, e.g., of `⊥^0 × !ℕ`)
		if(auto vt=cast(VectorTy)type) if(auto k=vt.num.asIntegerConstant(true)) if(k.get()==0) return true;
		return type.subexpressions.any!((x){ if(auto vt=cast(VectorTy)x) if(auto k=vt.num.asIntegerConstant(true)) return k.get()==0; return false; });
	}
	if(!u.cod.hasFreeVar(n)||!tried.length&&(hasNoElements(lhs)||u.cod.subexpressions.any!(x=>!!conditionalType(x)))||!combiningTypes&&cast(UnionTy)u.cod) if(auto w=anyWitness(u.dom)) if(witnesses(w)) return w; // (`0` for `⊥^0` and `⋃[j:!ℕ]. (!ℕ^j)[]`, or where the bound variables are not unique, e.g., for `!𝔹^3` and `⋃[n:!ℕ][m:!ℕ]. !𝔹^(((n+1)+n)+m)`)
	return null;
}
/// the type of `e` as the program states it, before its evaluation, e.g., `[!ℕ,!ℚ[]][1]` for `v:[!ℕ,!ℚ[]][1]`, whose type is `!ℚ[]`: unification tries it first, as the evaluation can lose structure that it matches, see `unionWitness`; or `null`
Expression statedType(Expression e){
	SetX!VarDecl following; // (the variables whose definitions it follows)
	Expression rec(Expression e){
		Expression stated=null;
		if(auto tae=cast(TypeAnnotationExp)e){
			if(tae.type&&tae.t.isSemCompleted()&&!tae.t.isSemError()) stated=tae.t;
		}else if(auto oe=cast(OpenExp)e){ // (e.g., the definition of an array, see `ast.semantic_.openOperand`)
			stated=rec(oe.e);
		}else if(auto id=cast(Identifier)e){
			auto vd=cast(VarDecl)id.meaning;
			while(vd&&!vd.initializer&&!vd.definition&&vd.splitFrom&&!acrossLoop(vd.scope_,vd.splitFrom.scope_)) vd=cast(VarDecl)vd.splitFrom; // (e.g., in a branch, but not in a loop, whose lowering passes the variable as a parameter of its evaluated type)
			if(vd){
				if(vd in following) return null; // (an erroneous definition can refer to itself, e.g., `a:=a;` at the top level)
				following.insert(vd);
				if(vd.dtype&&!vd.dtype.isSemEvaluated()&&vd.dtype.isSemCompleted()&&!vd.dtype.isSemError()) stated=vd.dtype; // (e.g., of a parameter)
				else if(auto de=vd.definition){ // (also `p:=p` for a parameter that the body opens, see `openedParameter`)
					auto lid=cast(Identifier)de.e1;
					if(lid&&lid.meaning is vd) stated=rec(de.e2);
					else if(auto ltpl=cast(TupleExp)de.e1) if(auto rtpl=cast(TupleExp)de.e2) if(ltpl.length==rtpl.length) foreach(i,c;ltpl.e) if(auto cid=cast(Identifier)c) if(cid.meaning is vd) stated=rec(rtpl.e[i]); // (e.g., `(a,b):=(x:S,y:T)`)
				}
				if(!stated&&vd.initializer) stated=rec(vd.initializer);
			}
		}
		if(!stated||!e.type||stated is e.type||!isSubtype(e.type,stated.eval())) return null; // (it describes the value, e.g., `!ℚ^n` for `v` after `v:=x:[!ℕ,!ℚ[]][1]`, which opens the array)
		foreach(x;stated.freeVars) if(x.meaning&&!x.meaning.isToplevelDeclaration()&&!e.type.hasFreeVar(x.id)) return null; // (it mentions only variables that the type mentions, which the uses of the value keep)
		return stated;
	}
	return rec(e);
}
/// whether unification tries the stated type before the type: where it is the type before its evaluation; otherwise, it can be less precise, e.g., `!ℚ[]` for `v` after `v:=x:[!ℕ,!ℚ[]][1]`, whose type `!ℚ^n` opens the array, and unification tries it only if the type does not unify
bool statedFirst(Expression stated,Expression type){
	return stated&&isEqual(stated.eval(),type,null);
}
/// `e` converts implicitly to `type` with the witnesses of unions from the type that the program states for it, see `statedType`
bool convertsStated(Expression e,Expression type){
	import ast.conversion:typeExplicitConversion;
	auto stated=statedType(e);
	return stated&&typeExplicitConversion(e.type,type,TypeAnnotationType.annotation,stated);
}
private bool isSubtypeOfUnion(Expression lhs,UnionTy rhs,EqualityContext* ctx,Expression[] same=null){
	UnionTy u;
	if(unionWitness(lhs,rhs,u,ctx,null,same)) return true;
	if(auto at=cast(ArrayTy)lhs) return isSubtype(arrayUnion(at,cast(Expression)rhs~same),rhs,ctx); // (e.g., for `⋃[n:!ℕ][m:!ℕ]. τ^(n+m)`, with the length of the array as the witness)
	return false;
}

Expression typeOfVariadicTy(Expression next, bool isClassical)in{
	assert(next&&next.type,text(next));
	if(auto tpl=cast(TupleTy)next.type)
		assert(tpl.runs.all!(run=>isType(run.type)||isQNumeric(run.type)));
	else{
		auto et=elementType(next.type);
		assert(isType(et)||isQNumeric(et));
	}
}do{
	if(auto tpl=cast(TupleTy)next.type){
		Expression r=combineComponents(tpl,utypeTy);
		return isClassical ? r.getClassicalTy() : r;
	}
	auto enext=elementType(next.type);
	return isClassical ? enext.getClassicalTy() : enext;
}

class VariadicTy: Type{
	Expression next;
	bool isClassical_;
	override ITupleTy isTupleTy(){
		auto r=eval();
		if(cast(VariadicTy)r) return null;
		return r.isTupleTy();
	}
	this(Expression next,bool isClassical_){
		this.next=next;
		this.isClassical_=isClassical_;
	}
	override VariadicTy copyImpl(CopyArgs args){
		return new VariadicTy(next.copy(args), isClassical_);
	}
	override string toString(){
		auto ns="("~next.toString()~")";
		import std.uni:isAlpha;
		return (isClassical_?"!":"")~(ns[0].isAlpha?"∏ ":"∏")~ns;
	}
	override bool isConstant(){ return next.isConstant(); }
	override bool isTotal(){ return next.isTotal(); }
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		return variadicTy(next.substitute(subst,tt),isClassical_);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		if(auto vt=cast(VariadicTy)rhs)
			return next.unify(vt.next,subst,meet);
		static if(language==silq) if(auto vt=cast(VectorTy)rhs) if(!vt.num.asIntegerConstant(true)) if(auto id=cast(Identifier)next){ // (the list of the types of its components, e.g., `vector(n,𝔹)` for `𝔹^n`, see `reduce`)
			auto sc=id.id in subst?subst[id.id].scope_:null;
			if(!sc) return false;
			import ast.semantic_:getPreludeSymbol,expressionSemantic,ExpSemContext;
			CopyArgs cargs={preserveSemantic: true};
			auto args=mk!TupleExp(id.loc,[vt.num.copy(cargs),vt.next.copy(cargs)]);
			auto list=expressionSemantic(mk!CallExp(id.loc,getPreludeSymbol("vector",id.loc,sc),args,false,false),ExpSemContext.forType(sc));
			return list.isSemCompleted()&&!list.isSemError()&&next.unify(list.eval(),subst,meet);
		}
		// if(auto at=cast(ArrayTy)rhs) // TODO
		if(auto tt=rhs.isTupleTy()){
			auto types=iota(tt.length).map!(i=>tt[i]).array;
			if(auto id=cast(Identifier)next){
				if(id.id in subst){
					if(auto bound=subst[id.id].bound(meet)){
						if(auto cmb=combineTypeLists(bound,types,meet)){
							auto ur=subst[id.id];
							if(meet) ur.upperBound=cmb;
							else ur.lowerBound=cmb;
							subst[id.id]=ur;
							return true;
						}
					}
				}
			}
			return next.unify(typeList(types),subst,meet);
		}
		return false;
	}
	private static TupleExp typeList(Expression[] types){
		auto tpl=new TupleExp(types);
		tpl.type=tupleTy(tpl.e.map!(e=>e.type).array);
		tpl.setSemCompleted();
		return tpl;
	}
	private static TupleExp combineTypeLists(Expression bound,Expression[] types,bool meet){
		Expression[] bs;
		if(auto tpl=cast(TupleExp)bound) bs=tpl.e;
		else if(auto vec=cast(VectorExp)bound) bs=vec.e;
		else return null;
		if(bs.length!=types.length) return null;
		Expression[] cs;
		foreach(i;0..bs.length){
			if(!(isType(bs[i])||isQNumeric(bs[i]))) return null;
			auto c=combineTypes(bs[i],types[i],meet);
			if(!c) return null;
			cs~=c;
		}
		return typeList(cs);
	}
	override Expression evalImpl(){
		assert(isTypeTy(type));
		auto ne=next.eval();
		bool hasElements=false;
		Expression[] elements;
		if(auto vec=cast(VectorExp)ne){
			hasElements=true;
			elements=vec.e;
		}
		if(auto tpl=cast(TupleExp)ne){
			hasElements=true;
			elements=tpl.e;
		}
		if(hasElements){
			auto tt=tupleTy(elements);
			if(isClassical_) return tt.getClassical;
			return tt;
		}
		if(auto r=reduce(ne)){
			if(isClassical_) if(auto cr=r.getClassical()) return cr;
			return r;
		}
		if(ne is next) return this;
		return variadicTy(ne,isClassical_);
	}
	private static Expression reduce(Expression list){
		Expression n,x;
		if(isVectorCall(list,n,x)){
			if((isType(x)||isQNumeric(x))&&n.type&&isSubtype(n.type,ℕt(true)))
				return vectorTy(x,n);
			return null;
		}
		if(auto cat=cast(CatExp)list){
			auto l=variadicTy(cat.e1,false).eval(), r=variadicTy(cat.e2,false).eval();
			auto lv=cast(VectorTy)l, rv=cast(VectorTy)r;
			if(lv&&rv&&lv.next==rv.next){
				auto num=new AddExp(lv.num,rv.num);
				num.type=ℕt(true);
				num.loc=cat.loc;
				num.setSemCompleted();
				return vectorTy(lv.next,num.eval());
			}
			auto lt=l.isTupleTy(), rt=r.isTupleTy();
			if(lt&&rt&&!cast(VariadicTy)l&&!cast(VariadicTy)r) return tupleOfRuns(lt.runs~rt.runs);
		}
		return null;
	}
	private static bool isVectorCall(Expression e,out Expression n,out Expression x){
		auto ce=cast(CallExp)e;
		if(!ce||ce.isSquare) return false;
		Identifier id=cast(Identifier)ce.e;
		if(auto sce=cast(CallExp)ce.e) if(sce.isSquare) id=cast(Identifier)sce.e;
		if(!id||!id.meaning) return false;
		import ast.semantic_:isPreludeSymbol;
		if(isPreludeSymbol(id.meaning)!="vector") return false;
		auto tpl=cast(TupleExp)ce.arg;
		if(!tpl||tpl.length!=2) return false;
		n=tpl.e[0];
		x=tpl.e[1];
		return true;
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		if(auto r=cast(VariadicTy)rhs)
			return isEqual(next,r.next,&ctx)&&isClassical(this)==isClassical(r); // (the classicality of the types, as for subtyping: not the annotation of one of them, e.g., `∏[!𝔹^n for n in ns]` is classical)
		return false;
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		if(auto vt=cast(VariadicTy)r)
			return isEqual(next,vt.next,ctx) && isClassical(this)>=isClassical(vt); // TODO: improve
		// if(auto vt=cast(VectorTy)rhs) ... // TODO
		// if(auto at=cast(ArrayTy)rhs) ... // TODO
		if(auto tt=r.isTupleTy()){
			auto tpl=new TupleExp(iota(tt.length).map!(i=>tt[i]).array);
			tpl.type=tupleTy(iota(tt.length).map!(i=>tt[i].type).array);
			tpl.setSemCompleted();
			return isEqual(next,tpl,ctx); // TODO: improve
		}
		return false;
	}
	override Expression combineTypesImpl(Expression r,bool meet,EqualityContext* here){
		if(this==r) return this;
		if(auto vt=cast(VariadicTy)r){
			if(!isEqual(next,vt.next,here)) return null; // TODO: combine elementwise
			bool classical=meet?isClassical_||vt.isClassical_:isClassical_&&vt.isClassical_;
			return variadicTy(next,classical);
		}
		return null; // TODO
	}
	override Expression getClassical(){
		if(isClassical_) return this;
		return variadicTy(next, true);
	}
	override Expression getQuantum(){
		return null; // TODO
	}
	override bool mayBeClassical(){ return true; } // TODO
	override bool mayBeQuantum(){ return true; } // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(next);
	}
}

Expression variadicTy(Expression next,bool isClassical)in{
	assert(next&&next.isSemEvaluated());
	if(auto tpl=cast(TupleTy)next.type)
		assert(tpl.runs.all!(run=>isType(run.type)||isQNumeric(run.type)));
	else assert(isType(elementType(next.type))||isQNumeric(elementType(next.type)));
}do{
	if(auto ve=cast(VectorExp)next){
		next=new TupleExp(ve.e);
		next.type=tupleTy(ve.e.map!(e=>e.type).array);
		next.setSemCompleted();
		next=next.eval();
	}
	return memoize!((Expression next,bool isClassical){
		auto r = new VariadicTy(next, isClassical);
		r.type = typeOfVariadicTy(next, isClassical);
		r.setSemCompleted();
		assert(!r.isClassical_ || r.type.isClassical);
		return r;
	})(next,isClassical).eval();
}

Identifier varTy(Id name,Expression type,bool classical=false)in{
	assert(name&&type);
}do{
	return memoize!((Id name,Expression type,bool classical){
		auto r=new Identifier(name);
		static if(language==silq) r.classical=classical;
		r.type=type;
		r.setSemEvaluated();
		return r;
	})(name,type,classical);
}

struct FreeIdentifiers{
	Expression self;
	int opApply(scope int delegate(Identifier) dg){
		return self.freeIdentifiersImpl(dg);
	}
}
bool isVariableMention(Identifier id){ // (a mention of a variable: not of a top-level function or type, which is never consumed, redefined or made `const`, e.g., `int` in `int[n]`)
	auto m=id.meaning;
	if(!m) return false;
	return !(m.isToplevelDeclaration()&&(cast(FunctionDef)m||cast(DatDecl)m));
}
auto freeIdentifiers(Expression self){
	return FreeIdentifiers(self);
}
static if(language==silq) struct EvaluatedIdentifiers{
	Expression self;
	int opApply(scope int delegate(Identifier) dg){
		foreach(id;self.freeIdentifiers) if(auto r=dg(id)) return r;
		foreach(x;self.subexpressions) if(auto tae=cast(TypeAnnotationExp)x) if(tae.type&&tae.type !is tae.t) foreach(id;EvaluatedIdentifiers(tae.t)) if(auto r=dg(id)) return r;
		return 0;
	}
}
static if(language==silq) auto evaluatedIdentifiers(Expression self){ // (the variables that the evaluation of an analyzed expression reads: also those in the types of annotations as the program writes them, e.g., `x` in `1 as uint[size(x)]` of type `uint[n]`)
	return EvaluatedIdentifiers(self);
}
bool hasFreeIdentifier(Expression self,Id name){
	foreach(id;self.freeIdentifiers) if(id.id==name) return true;
	return false;
}
bool isUnionWitness(Declaration d){ // (the variable that a definition declares for the bound variable of the union of its value, see `ast.semantic_.openUnions`)
	auto vd=cast(VarDecl)d;
	return vd&&vd.isTemporary&&vd.getName.canFind("₍");
}
bool isPackable(Declaration d){ // (a variable whose value a union keeps where the variable leaves its scope: a witness, or a variable of a classical type whose values are not types, see `eliminateVariables`)
	auto vd=cast(VarDecl)d;
	return vd&&vd.vtype&&(isUnionWitness(vd)||vd.vtype.isClassical()&&!isTypeTy(vd.vtype));
}
bool readByMerge(Declaration d){ // (a classical local whose value the merge reads to convert the merged variables whose types mention it into unions, see `ast.scope_.Scope.merge`)
	return !cast(Parameter)d&&isPackable(d);
}
Expression mapSizes(Expression type,scope Expression delegate(Expression) size){ // (`type` with `size(e)` for the lengths and widths `e` in it)
	if(auto vt=cast(VectorTy)type){
		auto next=mapSizes(vt.next,size),num=size(vt.num);
		return next is vt.next&&num is vt.num?type:vectorTy(next,num);
	}
	if(auto at=cast(ArrayTy)type){
		auto next=mapSizes(at.next,size);
		return next is at.next?type:arrayTy(next);
	}
	if(auto tt=cast(TupleTy)type) return mapChanged!(type=>mapSizes(type,size))(tt);
	if(auto ut=cast(UnionTy)type){
		auto cod=mapSizes(ut.cod,size);
		return cod is ut.cod?type:unionLayer(ut.name,ut.dom,cod);
	}
	if(auto ce=cast(CallExp)type){ // (e.g., `uint[n-1]`)
		auto arg=size(ce.arg);
		if(arg is ce.arg) return type;
		auto r=new CallExp(ce.e,arg,ce.isSquare,ce.isClassical_);
		r.loc=ce.loc;
		r.type=ce.type;
		r.setSemCompleted();
		return r.eval();
	}
	return type;
}
Expression withNaturalSubtractions(Expression type){ // (`type` with `a sub b` for the differences `a-b` in its sizes that are natural numbers by the facts where it is used, see `ast.semantic_.naturalDifference`, e.g., `𝔹^(n sub 1)` for `𝔹^(n-1)` after `if n=0 { return; }`: the same type, which is also one without the facts)
	static Expression size(Expression e){
		static bool natural(Expression x){ return cast(SubExp)x&&x.type==ℕt(true); }
		if(!e.subexpressions.any!natural||hasBinders(e)) return e;
		Expression.CopyArgs args={preserveSemantic: true};
		args.mapExp=(Expression x,ref Expression.CopyArgs args){
			if(!natural(x)) return cast(Expression)null;
			auto se=cast(SubExp)x;
			auto r=new NSubExp(se.e1.copy(args),se.e2.copy(args));
			r.loc=se.loc;
			r.type=se.type;
			r.constLookup=se.constLookup;
			r.setSemCompleted();
			return cast(Expression)r;
		};
		return e.copy(args).eval();
	}
	return mapSizes(type,(Expression e)=>size(e));
}
private Expression packWitness(Expression type,scope bool delegate(Declaration) eliminated,scope bool delegate(Declaration) packed){ // (`⋃[n:τ]. ρ[n/w]` for an eliminated witness or packed variable `w:τ` that `type` mentions and that the types of the others do not mention: the last witness, otherwise the last variable in `type`)
	static size_t index(Declaration d){ // (the number of the witness, see `ast.semantic_.witnessName`)
		size_t r=0;
		foreach(dchar c;d.getName.findSplitAfter("₍")[1].findSplitBefore("₎")[0]) r=10*r+(c-'₀');
		return r;
	}
	Declaration[] candidates;
	foreach(id;type.freeIdentifiers){
		auto d=id.meaning;
		if(!d||!eliminated(d)||candidates.canFind!(c=>c is d)||!isUnionWitness(d)&&!(packed&&packed(d)&&isPackable(d))) continue;
		if(type.freeIdentifiers.any!(o=>o.id==d.getId&&o.meaning !is d)) continue; // (another version of the variable)
		candidates~=d;
	}
	Declaration last=null;
	foreach(d;candidates){
		if(candidates.any!(c=>c !is d&&(cast(VarDecl)c).vtype.freeIdentifiers.any!(id=>id.meaning is d))) continue;
		if(!last||(isUnionWitness(d)?!isUnionWitness(last)||index(d)>index(last):!isUnionWitness(last))) last=d;
	}
	if(!last) return type;
	auto dom=(cast(VarDecl)last).vtype,name=isUnionWitness(last)?Id.intern(last.getName.findSplitBefore("₍")[0]):last.getId;
	auto at=cast(ArrayTy)dom;
	auto ofLength=at&&lengthOnly(type,last.getId); // (the union over the length, e.g., `⋃[n:!ℕ]. 𝔹^(n sub 1)` for `𝔹^(v.length sub 1)`)
	if(ofLength){ dom=ℕt(true); name=Id.s!"n"; }
	while(type.freeIdentifiers.any!(id=>id.id==name&&id.meaning !is last)) name=name.apos;
	auto var=varTy(name,dom);
	auto cod=withNaturalSubtractions(type).substitute(last.getId,ofLength?varTy(last.getId,vectorTy(at.next,var)):var);
	auto r=unionOf(name,dom,dom==ℕt(true)?withoutDifferences(cod,name):cod); // (the facts about the variable do not hold for the bound variable; the length of a vector is that of its type, see `FieldExp.evalImpl`)
	return isSubtype(type,r)?r:type; // (otherwise, the conversions into the union would not find the witness, e.g., for `!𝔹^dup(t)[dup(i)]`)
}
private Expression withoutDifferences(Expression type,Id name){ // (`type` with `n` for `n sub c`, where it mentions the variable `n` named `name`, a bound variable of type `!ℕ`, only in this difference: the values of the difference are all natural numbers, so that a union over `n` is the same, e.g., `𝔹[]` for `⋃[n:!ℕ]. 𝔹^(n sub 1)`)
	size_t uses=0,differences=0;
	Expression subtracted=null;
	bool isDifference(Expression x){
		auto se=cast(NSubExp)x;
		auto id=se?cast(Identifier)se.e1:null;
		return id&&id.id==name&&!se.e2.hasFreeVar(name)&&(!subtracted||isEqual(se.e2,subtracted,null));
	}
	foreach(id;type.freeIdentifiers) if(id.id==name) uses++;
	foreach(x;type.subexpressions){
		if(cast(LetExp)x||cast(LambdaExp)x||cast(FunctionDef)x||cast(CompoundExp)x) return type;
		if(!isDifference(x)) continue;
		subtracted=(cast(NSubExp)x).e2;
		differences++;
	}
	if(!differences||uses!=differences) return type;
	Expression.CopyArgs cargs={preserveSemantic: true};
	cargs.mapExp=(Expression x,ref Expression.CopyArgs args){
		if(!isDifference(x)) return null;
		Expression.CopyArgs nargs={preserveSemantic: true};
		return (cast(NSubExp)x).e1.copy(nargs);
	};
	return type.copy(cargs).eval();
}
bool lengthOnly(Expression cod,Id name){ // (`cod` reads only the length of the parameter `name`, e.g., `!𝔹^x.length`, and contains no code, whose substitution would analyze it again, e.g., a `let` expression)
	size_t uses=0,lengths=0;
	foreach(id;cod.freeIdentifiers) if(id.id==name) uses++;
	foreach(x;cod.subexpressions){
		if(cast(LetExp)x||cast(LambdaExp)x||cast(FunctionDef)x||cast(CompoundExp)x) return false;
		if(auto fe=cast(FieldExp)x) if(auto id=cast(Identifier)fe.e) if(id.id==name&&fe.f.name=="length") lengths++;
	}
	return uses==lengths;
}
static if(language==silq)
Expression withoutDeclarations(Expression e){ // (`e` for a type or a known value, where the code declares the witnesses of the variables that it opens, e.g., so that `size(a)` evaluates to `n₍₀₎` for `a:𝔹[]` and `def size[n:!ℕ](const x:𝔹^n)lifted⇒n;`, see `OpenExp.isTotal`)
	static bool declaresForVariable(Expression x){
		auto oe=cast(OpenExp)x;
		return oe&&oe.declares&&!oe.scalar&&cast(Identifier)oe.e;
	}
	if(!e.subexpressions.any!declaresForVariable) return e;
	Expression.CopyArgs cargs={preserveSemantic: true};
	e=e.copy(cargs);
	foreach(x;e.subexpressions) if(declaresForVariable(x)) (cast(OpenExp)x).declares=false;
	return e;
}
MapSX!(Id,Expression) lengthsOfArguments(Expression cod,MapSX!(Id,Expression) subst){ // (`subst` with values for the lengths that the types of the arguments give, also for an argument that the evaluation of a type could not repeat, e.g., so that `!𝔹^x.length` becomes `!𝔹^n` for `measure(q)` with `q:𝔹^n`: the call evaluates it, see `FieldExp.evalImpl`; not substituted before the other arguments, whose names the lengths can mention, e.g., `v` in `f(v[0..v.length sub 1])` for a parameter `v`)
	MapSX!(Id,Expression) r;
	foreach(n,v;subst){
		r[n]=v;
		if(v.isTotal()||!cast(VectorTy)v.type||!lengthOnly(cod,n)) continue;
		auto vd=new VarDecl(new Identifier(n));
		vd.vtype=v.type;
		auto marker=new Identifier(n);
		marker.meaning=vd;
		marker.type=v.type;
		marker.constLookup=true;
		marker.setSemEvaluated();
		r[n]=marker;
	}
	return r;
}
/// a supertype of `type` that does not mention the variables for which `eliminated` holds, as the join with a type that does not mention them, or `null`
Expression eliminateVariables(Expression type,scope bool delegate(Declaration) eliminated,scope bool delegate(Declaration) packed=null,scope bool delegate(Declaration) available=null){ // (`packed`: the eliminated variables whose values are available where the type is weakened, which unions keep, see `packWitness`; `available`: the variables that the known values of eliminated ones can mention instead, see `withKnownSizes`)
	if(available) type=withKnownSizes(type,eliminated,available);
	return weakenPartTypes(eliminateVariablesImpl(type,eliminated,packed),eliminated);
}
/// `type` with the known values of the variables for which `eliminated` holds, where those only mention variables for which `available` holds, e.g., `!ℕ^(n+1)` for `!ℕ^x` after `x:=n+1`, see `ast.declaration.knownValueOf`
Expression withKnownSizes(Expression type,scope bool delegate(Declaration) eliminated,scope bool delegate(Declaration) available){
	import ast.declaration:knownValueOf;
	if(!type||type.isLeafType()) return type;
	bool expressible(Declaration d){
		auto v=eliminated(d)?knownValueOf(d):null;
		if(!v||!v.isSemCompleted()) return false;
		foreach(id;v.freeIdentifiers) if(!id.meaning||eliminated(id.meaning)||!available(id.meaning)) return false;
		return !v.subexpressions.any!(x=>cast(CallExp)x||cast(IteExp)x); // (a type does not repeat calls)
	}
	bool mentions(Expression type){
		foreach(id;type.freeIdentifiers) if(id.meaning&&expressible(id.meaning)) return true;
		return false;
	}
	if(!mentions(type)) return type;
	type=knownForm(type,null,null,&expressible).eval();
	if(!mentions(type)) return type;
	MapSX!(Id,Expression) subst; // (in the types of functions and in unions, which `knownForm` does not visit)
	foreach(id;type.freeIdentifiers) if(id.meaning&&expressible(id.meaning)&&id.id !in subst) subst[id.id]=knownForm(id,null,null,&expressible);
	foreach(id;type.freeIdentifiers) if(id.id in subst&&!(id.meaning&&expressible(id.meaning))) return type;
	return type.substitute(subst).eval();
}
/// `type` where the types of its parts do not mention variables for which `gone` holds and that the parts do not mention themselves, e.g., `!ℕ[]` instead of `!ℕ^(2·w.length)` for `x~x` in `⋃[x:!ℕ[]]. !ℕ^f(x~x).length`, a type of the result of a function with the parameter `w`: a substitution of `w` would not reach it, as the part does not change
Expression weakenPartTypes(Expression type,scope bool delegate(Declaration) gone){
	if(!type||type.isLeafType()) return type;
	bool stale(Expression x){
		if(!x.type||x.type.isLeafType()) return false;
		foreach(id;x.type.freeIdentifiers) if(id.meaning&&gone(id.meaning)&&!x.freeIdentifiers.any!(y=>y.meaning is id.meaning)) return true;
		return false;
	}
	bool parts(Expression e,scope bool delegate(Expression) accepts){ // (one of them is accepted, also of the members of unions and of the types of functions, see `UnionTy.componentsImpl`)
		foreach(x;e.subexpressions){
			if(accepts(x)) return true;
			if(auto ut=cast(UnionTy)x) if(parts(ut.dom,accepts)||parts(ut.cod,accepts)) return true;
			if(auto pt=cast(ProductTy)x) if(parts(pt.dom,accepts)||parts(pt.cod,accepts)) return true;
		}
		return false;
	}
	if(!parts(type,&stale)||parts(type,(Expression x)=>cast(LetExp)x||cast(LambdaExp)x||cast(FunctionDef)x||cast(CompoundExp)x)) return type; // (not code, whose copy would define other variables)
	Expression.CopyArgs args={preserveSemantic: true};
	args.postCopy=(Expression x,Expression c){
		if(stale(x)) if(auto w=eliminateVariables(x.type,gone)) c.type=w;
	};
	return type.copy(args).eval();
}
/// a supertype of `type` that does not mention the bound variables called `names`, e.g., `!ℕ[]` for `!ℕ^n` and `n`, or `null` if none is known
Expression eliminateNames(Expression type,Id[] names){
	bool codeMentions(Expression e){ // (a `let` expression or a function in it, whose copy would define other variables)
		foreach(x;e.subexpressions) if(cast(LetExp)x||cast(LambdaExp)x||cast(FunctionDef)x||cast(CompoundExp)x) return names.any!(n=>e.hasFreeIdentifier(n));
		return false;
	}
	Expression withoutCode(Expression type){
		if(!codeMentions(type)) return type;
		if(auto vt=cast(VectorTy)type){
			auto next=withoutCode(vt.next);
			if(!next) return null;
			return codeMentions(vt.num)?arrayTy(next):vectorTy(next,vt.num);
		}
		if(auto at=cast(ArrayTy)type){
			auto next=withoutCode(at.next);
			return next?arrayTy(next):null;
		}
		if(auto tt=cast(TupleTy)type) return mapComponents!withoutCode(tt);
		return null;
	}
	type=withoutCode(type);
	if(!type) return null;
	MapSX!(Id,Expression) subst;
	Declaration[] variables;
	foreach(id;type.freeIdentifiers) if(names.canFind(id.id)&&id.id !in subst){
		auto name=new Identifier(id.id);
		name.loc=id.loc;
		auto d=new VarDecl(name);
		d.vtype=id.type;
		d.loc=id.loc;
		variables~=d;
		auto use=new Identifier(id.id);
		use.loc=id.loc;
		use.meaning=d;
		use.type=id.type;
		use.constLookup=true;
		use.setSemEvaluated();
		subst[id.id]=use;
	}
	return variables.length?eliminateVariables(type.substitute(subst),(Declaration d)=>variables.canFind!(v=>v is d)):type;
}
private Expression eliminateVariablesImpl(Expression type,scope bool delegate(Declaration) eliminated,scope bool delegate(Declaration) packed){
	bool mentions(Expression e){
		foreach(id;e.freeIdentifiers) if(id.meaning&&eliminated(id.meaning)) return true;
		return false;
	}
	if(!mentions(type)) return type;
	auto u=unfoldTypeVariables(type,eliminated); // (an eliminated type variable stands for its value, see `typeVariableValue`)
	if(u !is type) return eliminateVariablesImpl(u,eliminated,packed);
	auto p=packWitness(type,eliminated,packed); // (the values of the type for the values of the witness)
	if(p !is type) return eliminateVariablesImpl(p,eliminated,packed);
	if(auto ut=cast(UnionTy)type){
		auto dom=eliminateVariablesImpl(ut.dom,eliminated,packed),cod=dom?eliminateVariablesImpl(ut.cod,eliminated,packed):null;
		return cod?unionOf(ut.name,dom,cod):null;
	}
	if(auto vt=cast(VectorTy)type){
		auto next=eliminateVariablesImpl(vt.next,eliminated,packed);
		if(!next) return null;
		return mentions(vt.num)?arrayTy(next):vectorTy(next,vt.num);
	}
	if(auto at=cast(ArrayTy)type){
		auto next=eliminateVariablesImpl(at.next,eliminated,packed);
		return next?arrayTy(next):null;
	}
	if(auto tt=cast(TupleTy)type) return mapComponents!(type=>eliminateVariablesImpl(type,eliminated,packed))(tt);
	return null;
}


// kinds (in PSI, all types are classical: `*` denotes `ctype` and `qtype` is not used)
private enum TypeType {
	etype,
	utype,
	ctype,
	qtype,
	mtype,
	badty,
}
private immutable TypeType[5][5] typeJoin = [
	[TypeType.etype, TypeType.ctype, TypeType.ctype, TypeType.mtype, TypeType.mtype],
	[TypeType.ctype, TypeType.utype, TypeType.ctype, TypeType.qtype, TypeType.mtype],
	[TypeType.ctype, TypeType.ctype, TypeType.ctype, TypeType.mtype, TypeType.mtype],
	[TypeType.mtype, TypeType.qtype, TypeType.mtype, TypeType.qtype, TypeType.mtype],
	[TypeType.mtype, TypeType.mtype, TypeType.mtype, TypeType.mtype, TypeType.mtype],
];
private immutable TypeType[5][5] typeMeet = [
	[TypeType.etype, TypeType.badty, TypeType.etype, TypeType.badty, TypeType.etype],
	[TypeType.badty, TypeType.utype, TypeType.utype, TypeType.utype, TypeType.utype],
	[TypeType.etype, TypeType.utype, TypeType.ctype, TypeType.utype, TypeType.ctype],
	[TypeType.badty, TypeType.utype, TypeType.utype, TypeType.qtype, TypeType.qtype],
	[TypeType.etype, TypeType.utype, TypeType.ctype, TypeType.qtype, TypeType.mtype],
];

final class TypeTy: Type{
	private TypeType tyty;
	final bool hasLeafSubtype(Expression lhs)in{ // (as `isSubtypeUncached`: among the types without components, only kinds and `⊥` are subtypes of a kind)
		assert(lhs.isLeafType());
	}do{
		if(auto ty=cast(TypeTy)lhs) return typeJoin[ty.tyty][this.tyty]==this.tyty;
		return !!cast(BottomTy)lhs;
	}
	private this(TypeType tyty){
		assert(theTypeTys[tyty] is null, "types are singletons");
		static if(language==psi) assert(tyty!=TypeType.mtype);
		this.tyty = tyty;
		// TODO: types capturing quantum values?
		this.type=(tyty == TypeType.ctype ? this : ctypeTy());
		setSemEvaluated();
	}
	override string toString(){
		final switch(tyty) {
			case TypeType.etype: return "etype";
			case TypeType.utype: return "utype";
			case TypeType.ctype: return language==psi?"*":"ctype";
			case TypeType.qtype: return "qtype";
			case TypeType.mtype: return "*";
			case TypeType.badty: return "null";
		}
	}
	override bool isSubtypeImpl(Expression r,EqualityContext* ctx){
		assert(r !is this);
		auto ty=cast(TypeTy)r;
		if(!ty) return false;
		return typeJoin[this.tyty][ty.tyty] == ty.tyty;
	}
	override Expression combineTypesImpl(Expression r,bool meet,EqualityContext* here){
		assert(r !is this);
		auto ty=cast(TypeTy)r;
		if(!ty) return null;
		return typeTyImpl(meet ? typeMeet[this.tyty][ty.tyty] : typeJoin[this.tyty][ty.tyty]);
	}
	override TypeTy copyImpl(CopyArgs args){
		return this;
	}
	override Expression evalImpl(){ return this; }
	override bool isLeafType(){ return true; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){
		return 0;
	}
}


private TypeTy[5] theTypeTys;
private TypeTy typeTyImpl(TypeType tyty) {
	if(tyty==TypeType.badty) return null;
	static if(language==psi) if(tyty==TypeType.mtype) tyty=TypeType.ctype; // (no quantum types in PSI: `*` is `ctype`, `qtype` is unused)
	return theTypeTys[tyty] ? theTypeTys[tyty] : (theTypeTys[tyty] = new TypeTy(tyty));
}
TypeTy etypeTy(){ return typeTyImpl(TypeType.etype); }
TypeTy utypeTy(){ return typeTyImpl(TypeType.utype); }
TypeTy ctypeTy(){ return typeTyImpl(TypeType.ctype); }
TypeTy qtypeTy(){ return typeTyImpl(TypeType.qtype); }
TypeTy typeTy(){ return typeTyImpl(TypeType.mtype); }

bool isTypeTy(Expression e){ return isSubtype(e,typeTy); }
bool isType(Expression e){ return e&&isTypeTy(e.type); }

bool isEmptyTy(Expression e){ return isSubtype(e,etypeTy); }
bool isEmpty(Expression e){ return e&&isEmptyTy(e.type); }

bool isUnitTy(Expression e){ return isSubtype(e,utypeTy); }
bool isUnit(Expression e){ return e&&isUnitTy(e.type); }

bool isClassicalTy(Expression e){ return isSubtype(e,ctypeTy); }
bool isClassical(Expression e){ return e&&isClassicalTy(e.type); }

bool isQuantumTy(Expression e){
	static if(language==silq) return isSubtype(e,qtypeTy);
	else return false;
}
bool isQuantum(Expression e){ return e&&isQuantumTy(e.type); }

Expression getClassicalTy(Expression e)in{ // typeof(!x) for x:e
	assert(isType(e)||isQNumeric(e));
}do{
	return ctypeTy;
}

bool hasClassicalComponentTy(Expression e){ return !isQuantumTy(e); }
bool hasClassicalComponent(Expression e){ return e&&hasClassicalComponentTy(e.type); }

bool hasQuantumComponentTy(Expression e){ return !isClassicalTy(e); }
bool hasQuantumComponent(Expression e){ return e&&hasQuantumComponentTy(e.type); }

class QNumericTy: Type{ // (only used in Silq)
	this(){
		this.type=ctypeTy;
		setSemEvaluated();
	}
	override QNumericTy copyImpl(CopyArgs args){
		return this;
	}
	override string toString(){
		return "qnumeric";
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		return !!cast(QNumericTy)rhs;
	}
	override Expression evalImpl(){ return this; }
	override bool isLeafType(){ return true; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){
		return 0;
	}
}
private QNumericTy theQNumericTy;
QNumericTy qnumericTy(){ return theQNumericTy?theQNumericTy:(theQNumericTy=new QNumericTy()); }
bool isQNumericTy(Expression e){
	static if(language==silq) return e==qnumericTy;
	else return false;
}
bool isQNumeric(Expression e){ return e&&isQNumericTy(e.type); }

Expression typeOfTupleTy(scope Expression[] e...)in{
	assert(e.all!(e=>isType(e)||isQNumeric(e)));
}do{
	if(!e.length) return utypeTy;
	if(e.any!isEmpty) return etypeTy;
	static if(language==silq){
		if(e.any!isQNumeric) return qnumericTy;
	}
	if(e.all!isUnit) return utypeTy;
	if(e.all!isClassical) return ctypeTy;
	if(e.all!isQuantum) return qtypeTy;
	return typeTy;
}

Expression typeOfArrayTy(Expression e)in{
	assert(isType(e)||isQNumeric(e));
}do{
	static if(language==silq){
		if(isQNumeric(e)) return qnumericTy;
	}
	if(isEmpty(e)) return utypeTy;
	if(isQNumeric(e)) return qnumericTy;
	if(isClassical(e)) return ctypeTy;
	return typeTy;
}

Expression typeOfVectorTy(Expression e,Expression num)in{
	assert(isType(e)||isQNumeric(e));
	assert(num&&isSubtype(num.type,ℕt(true)));
}do{
	if(isQNumeric(e)) return qnumericTy;
	auto nume=num.eval();
	if(isZero(nume)) return utypeTy;
	if(isEmpty(e)){
		if(isNonzero(nume)) return etypeTy;
		return utypeTy;
	}
	return e.type;
}

Expression typeOfStringTy(bool classical){ return classical?ctypeTy:typeTy; }

Expression typeOfProductTy(bool[] isConst,Id[] names,Expression dom,Expression cod,bool isSquare,bool isTuple,CaptureAnnotation captureAnnotation,Annotation annotation,bool isClassical){
	return isClassical?ctypeTy:typeTy;
}
