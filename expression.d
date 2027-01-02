// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.expression;

import std.array, std.algorithm, std.range, std.conv, std.string, std.exception;
import std.meta: AliasSeq;

import ast.lexer, ast.parser, ast.scope_, ast.type, ast.declaration, util;
import util.maybe;
import util: MapX, SetX, MapSX;
import util.tuple: Q=Tuple, q=tuple;
import astopt;

enum SemState{
	initial,
	started,
	passive,
	completed,
	evaluated,
	error,
}

abstract class Node{
	// debug auto cccc=0;
	Location loc;
	abstract @property string kind();

	// semantic information
	SemState sstate;

	final bool isSemStarted() const {
		return sstate >= SemState.started;
	}
	final bool isSemFinal() const {
		return sstate >= SemState.completed;
	}
	final bool isSemCompleted() const {
		return sstate >= SemState.completed && sstate < SemState.error;
	}
	final bool isSemEvaluated() const {
		return sstate == SemState.evaluated;
	}
	final bool isSemError() const {
		return sstate == SemState.error;
	}
	void setSemForceError() {
		sstate = SemState.error;
	}
	void setSemForceCompleted() {
		assert(!isSemError());
		sstate = SemState.completed;
	}
	void setSemError() {
		if(isSemError()) return;
		assert(!isSemFinal(), "expression marked as error after being analyzed");
		sstate = SemState.error;
	}
	void setSemCompleted() {
		if(isSemFinal()) return;
		// assert(!isSemFinal(), "expression already analyzed");
		sstate = SemState.completed;
	}
	void setSemEvaluated() {
		if(isSemEvaluated()) return;
		setSemCompleted();
		assert(sstate == SemState.completed);
		sstate = SemState.evaluated;
	}
}


abstract class Expression: Node{
	Expression type;
	int brackets=0;

	override void setSemCompleted() {
		if(!isSemError() && type !is this) {
			assert(type, format("completed semantic analysis of expression without type: %s %s", typeid(this).name, this));
			assert(type.isSemCompleted(), format("type not analyzed: %s", this.type));
			assert(type.isSemEvaluated(), format("type not evaluated: %s", this.type));
		}
		super.setSemCompleted();
	}

	struct CopyArgs{
		bool preserveSemantic=false;
		bool preserveMeanings=false;
		Declaration[] boundFunctions; // (with `preserveMeanings`, meanings declared within (versions of) these functions are not preserved)
		bool isBound(Declaration d){
			if(!d||!d.scope_) return false;
			auto f=d.scope_.getFunction();
			return f&&boundFunctions.canFind(f.canonicalSource);
		}
		struct Rename{
			Declaration decl;
			Id nid;
		}
		Rename* rename;
		static if(language==silq) bool analyzedLambdas=false; // (analyzed lambdas are copied from their analyzed definitions, see `LambdaExp.copyImpl`)
		static if(language==silq) bool delegate(Expression) reinferArguments; // (copies of calls whose square-bracket arguments the analysis inferred infer them again where this accepts the arguments, see `CallExp.inferredArguments`)
		// optional remapping of analyzed-tree references (see ast.substitute.rescopeTwin)
		Declaration delegate(Declaration) mapDecl;
		Scope delegate(Scope) mapScope;
		Expression delegate(Expression, ref CopyArgs) mapExp;
		void delegate(Expression,Expression) postCopy;
	}
	size_t erpId=0;
	abstract Expression copyImpl(CopyArgs args);
	final T copy(this T)(CopyArgs args=CopyArgs.init){
		if(args.mapExp) if(auto r=cast(T)args.mapExp(this,args)) return r;
		assert(!isSemCompleted() || type.isSemEvaluated());
		auto self=cast(T)this;
		auto r=self.copyImpl(args);
		assert(!!r);
		if(r is this){
			assert(isSemEvaluated());
			return r;
		}
		assert(!r.isSemEvaluated());
		r.loc=loc;
		if(args.preserveSemantic){
			r.sstate = isSemEvaluated() ? SemState.completed : sstate;
			r.type = type;
			r.constLookup = constLookup;
		}
		r.brackets=brackets;
		r.byRef=byRef;
		r.implicitDup=implicitDup;
		r.erpId=erpId;
		if(args.postCopy) args.postCopy(this,r);
		return r;
	}

	enum int prNone=-1;
	enum int prInf=int.max;
	@property int lprec(){ return prInf; }
	@property int rprec(){ return prInf; }
	override string toString(){ return _brk("{}()"); }
	string toStringImpl(int cl,int cr){ return toString(); }
	protected string _brk(string s,int cl=prNone,int cr=prNone){
		auto br=brackets;
		if(!implicitDup&&(lprec<=cl||rprec<cr)) br=max(br,1);
		return std.array.replicate("(",br)~(implicitDup?"dup(":"")~s~(implicitDup?")":"")~std.array.replicate(")",br);
	}

	override @property string kind(){return "expression";}
	bool isCompound(){ return false; }
	bool isConstant(){ return false; }
	bool isTotal(){ return false; }
	bool isLeafType(){ return false; } // (a type without components, e.g., `𝔹` or `*`, which mentions no variable, see `freeIdentifiers`)
	bool isStructuredType(){ return false; } // (the type of arrays, vectors, tuples or functions, which is not a kind such as `*`)

	Maybe!ℤ asIntegerConstant(bool eval=false) {
		if(!eval) return none!(ℤ);
		if(type && (isEmpty(type) || !isSubtype(type, ℤt(true)))) return none!(ℤ);
		auto ev = this.eval();
		return ev.asIntegerConstant(false);
	}
	Maybe!(Q!(ℤ, ℤ, int, int)) asRationalConstant() {
		return none!(Q!(ℤ, ℤ, int, int));
	}
	Maybe!(Q!(ℤ, ℤ, int, int)) asImaginaryRationalConstant() {
		return none!(Q!(ℤ, ℤ, int, int));
	}
	Maybe!string asStringConstant() {
		return none!string;
	}

	final Expression eval(){
		if(isSemEvaluated()) return this;
		assert(!isSemError(), format("eval on invalid expression: %s", this));
		assert(isSemCompleted(), format("eval on unanalyzed expression: %s", this));
		auto r=evalImpl();
		if(r !is this) {
			if(!r.type){
				r.type=type;
				r.constLookup=constLookup; // (a node that the evaluation made in place of this one, e.g., a call whose argument evaluates to another expression, stands for the same use of its value, e.g., an argument that a call consumes in the body of a function in a type, see `substitute`)
			}else if(r is this) return r;
			else assert(isSubtype(r.type,type), format("evaluation changed type from %s to %s; expression %s evaluated to %s", type, r.type, this, r));
			if(!r.loc.line) r.loc=loc;
		}
		r.setSemEvaluated();
		return r;
	}
	abstract Expression evalImpl();

	final Expression substitute(Id name,Expression exp){
		MapSX!(Id,Expression) subst;
		subst[name]=exp;
		return substitute(subst);
	}
	final Expression substitute(MapSX!(Id,Expression) subst,TypeTransition* tt=null){
		assert(isSemCompleted());
		auto r=substituteImpl(subst,tt);
		if(r !is this) {
			assert(type !is this);
			assert(!r.type || r.type.isSemEvaluated(), format("eval %s -> %s, unevaluated type %s", this, r, r.type));
			if(!r.type){
				r.type = type.substitute(subst,tt);
				r.constLookup = constLookup; // (a node that the substitution made in place of this one stands for the same use of its value, e.g., an argument that a call consumes in the body of a function in a type, see `ast.substitute.substituteFunctionDefExp`)
			}
			r.setSemCompleted();
		}
		return r.eval();
	}
	abstract Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt); // TODO: name might be free in the _types_ of subexpressions

	static struct UnificationResult{
		Expression lowerBound=null;
		Expression upperBound=null;
		bool witness=false; // (of a union, where any value will do, see `BinaryExp.unifySum`)
		bool sparing=false; // (in a join, not `0` without need, see `ast.type.combineTypes`)
		Scope scope_=null; // (of a call that infers its arguments, whose facts can make a difference a natural number, see `ast.semantic_.naturalValue`)
		bool reversed=false; // (see `CallExp.reversed`)
		this(Scope scope_,bool reversed=false){ this.scope_=scope_; this.reversed=reversed; }
		this(bool witness,bool sparing){ this.witness=witness; this.sparing=sparing; }
		Expression bound(bool meet){
			if(meet) return upperBound;
			return lowerBound;
		}
		void add(Expression e,bool meet){
			add(UnificationResult(e,meet));
		}
		void relax(Expression e,bool meet){
			EqualityContext here; // (the bounds are at the same point, e.g., from the types of the arguments of a call, see `ast.type.combineTypes`)
			if(meet){
				if(upperBound) upperBound=joinTypes(upperBound,e,&here);
			}else{
				if(lowerBound) lowerBound=meetTypes(lowerBound,e,&here);
			}
		}
		void add(UnificationResult ur){
			EqualityContext here; // (see `relax`)
			if(ur.lowerBound){
				if(!lowerBound) lowerBound=ur.lowerBound;
				else lowerBound=joinTypes(lowerBound,ur.lowerBound,&here);
			}
			if(ur.upperBound){
				if(!upperBound) upperBound=ur.upperBound;
				else upperBound=meetTypes(upperBound,ur.upperBound,&here);
			}
		}

		this(Expression e,bool meet){
			if(meet) upperBound=e;
			else lowerBound=e;
		}
	}

	private static bool attempt(ref MapSX!(Id,UnificationResult) subst,scope bool delegate(ref MapSX!(Id,UnificationResult)) unification){ // (the bounds that it adds where it fails do not take part in the next one)
		MapSX!(Id,UnificationResult) nsubst;
		foreach(k,v;subst) nsubst[k]=v;
		if(!unification(nsubst)) return false;
		foreach(k,v;nsubst) subst[k]=v;
		return true;
	}
	final bool unify(Expression rhs,ref MapSX!(Id,UnificationResult) subst, bool meet, bool viaSubtype=true){ // (`rhs` can be unevaluated, e.g., a stated type, see `ast.type.statedType`; `viaSubtype`: whether it succeeds without bounds where `rhs` is a subtype, see `ast.type.UnionTy.unifyImpl`)
		if(unifyImpl(rhs,subst,meet)) return true;
		auto l=eval(),r=rhs.eval();
		if((l !is this||r !is rhs)&&l.unifyImpl(r,subst,meet) || viaSubtype&&isSubtype(r,l)) return true; // (not the same attempt again: it would double the work at each level of the type)
		auto ur=unfoldTypeVariables(r);
		if(ur !is r) return unify(ur,subst,meet,viaSubtype);
		if(sameValues(l,r,subst)) return true;
		if(hasKnownValueType(r)){ // (e.g., `2·m` and `2·k+(n div 2)` after `n:=0`: only constants, as other known values, e.g., `k+3` for `n:=k+3`, can mention variables that are not available where the bounds are used)
			import ast.semantic_:factSubstitution;
			import ast.declaration:knownValueOf;
			auto facts=factSubstitution(r,r).representative;
			Expression constant(Expression v){ return v&&v.asIntegerConstant(true)?v:null; }
			auto known=knownForm(r,null,(Identifier id)=>facts?constant(facts(id)):null,(Declaration d)=>!!constant(knownValueOf(d))).eval();
			if(known!=r) return l.unifyImpl(known,subst,meet);
		}
		return false;
	}
	private static bool sameValues(Expression l,Expression r,ref MapSX!(Id,UnificationResult) subst){ // (classical integers without the variables that the unification determines, by the known values of the variables that they mention, the facts and the laws of arithmetic, see `knownValuesEqual`, e.g., `n sub 1` and `m` after `n:=m+1`, for the value of a generic parameter that an earlier argument determines and that does not simplify to a variable, see `Identifier.unifyImpl`)
		if(!hasKnownValueType(l)||!hasKnownValueType(r)) return false;
		import ast.type:freeIdentifiers;
		if(only(l,r).any!(e=>e.freeIdentifiers.any!(id=>!!(id.id in subst)))) return false;
		return isEqual(l,r,null);
	}
	abstract bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet);

	int freeVarsImpl(scope int delegate(Identifier) dg){ // (by default, the free variables of the components)
		foreach(x;components) if(auto r=x.freeVarsImpl(dg)) return r;
		return 0;
	}
	int freeIdentifiersImpl(scope int delegate(Identifier) dg){ // (see `ast.type.freeIdentifiers`; the identifiers and the expressions that bind variables override it)
		foreach(x;components) if(auto r=x.freeIdentifiersImpl(dg)) return r;
		return 0;
	}
	static struct FreeVars{
		Expression self;
		int opApply(scope int delegate(Identifier) dg)in{
			assert(!!self);
		}do{
			if(auto r=self.freeVarsImpl(dg)) return r;
			if(self.type && self.type !is self)
				foreach(v;self.type.freeVars())
					if(auto r=dg(v)) return r;
			return 0;
		}
	}
	final FreeVars freeVars()in{
		assert(!!this);
	}do{
		return FreeVars(this);
	}
	final bool hasFreeVar(Id id)in{
		assert(!!this);
	}do{
		foreach(var;freeVars){
			if(var.id == id)
				return true;
		}
		return false;
	}
	final bool hasFreeVar(string name){
		return hasFreeVar(Id.intern(name));
	}
	final bool hasAnyFreeVar(R)(R r){
		foreach(var;freeVars){
			if(r.canFind(var.id))
				return true;
		}
		return false;
	}
	abstract int componentsImpl(scope int delegate(Expression) dg);
	static struct Components{
		Expression self;
		bool ignoreTypes;
		int opApply(scope int delegate(Expression) dg)in{
			assert(!!self);
		}do{
			if(auto r=self.componentsImpl(dg)) return r;
			return 0;
		}
	}
	final Components components()in{
		assert(!!this);
	}do{
		return Components(this,false);
	}
	final int subexpressionsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(this)) return r;
		foreach(x;components) if(auto r=x.subexpressionsImpl(dg)) return r;
		return 0;
	}
	static struct Subexpressions{
		Expression self;
		int opApply(scope int delegate(Expression) dg)in{
			assert(!!self);
		}do{
			if(auto r=self.subexpressionsImpl(dg)) return r;
			return 0;
		}
	}
	final Subexpressions subexpressions()in{
		assert(!!this);
	}do{
		return Subexpressions(this);
	}
	final override bool opEquals(Object o){
		if(o is this) return true;
		auto r=cast(Expression)o;
		if(!r) return false;
		EqualityContext ctx;
		ctx.syntactic=true; // (judgmental equality, see `isEqual`)
		return isEqualImpl(r,ctx);
	}
	bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		return this is rhs;
	}
	bool isSubtypeImpl(Expression rhs,EqualityContext* ctx){
		return .isEqual(this,rhs,ctx);
	}
	Expression combineTypesImpl(Expression rhs,bool meet,EqualityContext* here){ // (`here`: see `ast.type.combineTypes`)
		if(this == rhs) return this;
		return null;
	}

	ITupleTy isTupleTy(){
		return null;
	}
	Expression getClassical(){
		if(isClassical(this)) return this;
		return null;
	}
	Expression getQuantum(){
		if(isQuantum(this)) return this;
		return null;
	}
	bool mayBeClassical(){ return isClassical(this); }
	bool mayBeQuantum(){ return isQuantum(this); }

	Annotation getAnnotation(){
		return Annotation.none;
	}
	static if(language==silq){
		final bool isQfree(){ return getAnnotation()>=Annotation.qfree; }
	}else static if(language==psi){
		final bool isPure(){ return getAnnotation()>=Annotation.pure_; }
	}
	final bool isDeterministic(){ return getAnnotation()>=deterministic; }

	// semantic information
	bool constLookup=true;
	void setConstLookup(bool constLookup){ this.constLookup=constLookup; }
	bool byRef=false;
	bool implicitDup=false;
}

mixin template VariableFree(){
	override int freeVarsImpl(scope int delegate(Identifier)){ return 0; }
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){ return this; }
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return combineTypes(this,rhs,meet)!is null;
	}
}
mixin template AtomicType(){ // (a type without components that is its own copy and its own value, e.g., `𝔹`)
	override typeof(this) copyImpl(CopyArgs args){ return this; }
	override bool isConstant(){ return true; }
	override bool isTotal(){ return true; }
	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
}

enum TypeAnnotationType{
	annotation,
	conversion,
	coercion,
	punning,
}

mixin template PrecedenceToString(){
	override string toString(){ return toStringImpl(prNone,prNone); }
}

class TypeAnnotationExp: Expression{
	Expression e,t;
	TypeAnnotationType annotationType;
	static if(language==silq) bool checksWidth=false; // (a coercion of a reversal, whose operand can also have a union type: the run checks the widths of its registers, see `ast.semantic_.withWidth`)
	this(Expression e, Expression t, TypeAnnotationType annotationType){
		this.e=e; this.t=t;
		this.annotationType=annotationType;
	}
	override Expression copyImpl(CopyArgs args){
		if(weakening&&!args.preserveSemantic&&!args.preserveMeanings) return e.copy(args);
		auto r=new TypeAnnotationExp(e.copy(args),t.copy(args),annotationType);
		r.fromElaboration=fromElaboration;
		static if(language==silq) r.checksWidth=checksWidth;
		if(unresolvedT) r.unresolvedT=unresolvedT.copy(args);
		return r;
	}
	override @property string kind(){ return e.kind; }
	override @property int lprec(){
		final switch(annotationType) with(TypeAnnotationType){
			case annotation: return lbp!(Tok!":");
			case conversion: return lbp!(Tok!"as");
			case coercion: return lbp!(Tok!"coerce");
			case punning: return lbp!(Tok!"pun");
		}
	}
	override @property int rprec(){
		final switch(annotationType) with(TypeAnnotationType){
			case annotation: return rbp!(Tok!":");
			case conversion: return rbp!(Tok!"as");
			case coercion: return rbp!(Tok!"coerce");
			case punning: return rbp!(Tok!"pun");
		}
	}
	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){
		static immutable op=[": "," as "," coerce "," pun "];
		static assert(TypeAnnotationType.max==TypeAnnotationType.punning);
		auto myLbp=lprec, myRbp=rprec;
		return _brk(e.toStringImpl(cl,myLbp)~op[annotationType]~(type?type.toStringImpl(myRbp,cr):t.toStringImpl(myRbp,cr)),cl,cr);
	}
	override bool isConstant(){
		return e.isConstant() && (type ? type.isConstant() : t.isConstant());
	}
	override bool isTotal(){
		return annotationType<TypeAnnotationType.coercion && e.isTotal() && (type ? type : t).isTotal();
	}
	override Maybe!ℤ asIntegerConstant(bool eval=false) {
		if (annotationType >= TypeAnnotationType.coercion || !type || !isSubtype(type, ℤt(true)))
			return none!ℤ();
		return this.e.asIntegerConstant(eval);
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(e)) return r;
		return dg(type?type:t);
	}
	override TypeAnnotationExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		auto nt=t.substitute(subst,tt);
		if(ne is e && nt is t) return this;
		auto r=mk!TypeAnnotationExp(loc,ne, nt, annotationType);
		r.type=nt.eval();
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return e.unify(rhs,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto tae=cast(TypeAnnotationExp)rhs;
		if(!tae) return false;
		return isEqual(e,tae.e,&ctx)&&isEqual(t,tae.t,&ctx)&&annotationType==tae.annotationType;
	}
	override Annotation getAnnotation(){
		return e.getAnnotation();
	}
	override Expression evalImpl(){
		auto ne = e.eval();
		if(annotationType == TypeAnnotationType.annotation && isSubtype(ne.type, type) || ne.type == type) { // (otherwise, the annotation converts, e.g., `vector(0,0:𝔹):𝔹[]`: `𝔹^0` is classical)
			return ne;
		}
		if(isTypeTy(type) && isSubtype(ne.type, type)) return ne; // (a conversion of a type to a wider kind is the type itself, e.g., `𝔹 as *`)
		if(annotationType==TypeAnnotationType.conversion||annotationType==TypeAnnotationType.coercion)
			if(auto v=classicalIntConstant(ne))
				if(auto w=fitToType(v.get,type))
					return makeIntConstant(w.get,type);
		if(type == ℕt(true)) {
			// `(a - b) coerce !N`  ->  `a sub b`
			auto se = cast(SubExp)ne;
			if(se && se.type == ℤt(true)) {
				auto r=new NSubExp(se.e1, se.e2);
				r.loc=loc;
				r.type=type;
				r.setSemCompleted();
				return r.eval(); // (with the normal form of `a`)
			}
		}
		if(ne is e && type is t) return this;
		return new TypeAnnotationExp(ne, type, annotationType);
	}
	bool fromElaboration=false;
	bool weakening=false; // (of a value whose type mentions variables that the statement updates, which the analysis of a copy weakens itself, see `ast.semantic_.weakenUpdated`)
	Expression unresolvedT=null; // type expression before wildcard resolution
	// semantic information
	override void setConstLookup(bool constLookup){
		e.setConstLookup(constLookup);
		super.setConstLookup(constLookup);
	}
}

class OpenExp: Expression{ // (a value of a union type used as the value of its member, whose witnesses are `const` locals, e.g., `lengths(3)` in `lengths(3)[0]`, or an array used as a vector, whose length is the witness, see `ast.semantic_.openOperand`)
	Expression e;
	this(Expression e){ this.e=e; }
	override OpenExp copyImpl(CopyArgs args){
		auto r=new OpenExp(e.copy(args));
		r.witnessNames=witnesses.length?witnesses.map!(w=>declares?w.getId:w.name.id).array:witnessNames; // (those of a parameter by their names, which the parameters of the functions of lowered loops have as well)
		r.openedArray=witnesses.length?!!cast(ArrayTy)opened[witnesses.length-1]:openedArray;
		if(auto type=witnesses.length?cast(UnionTy)opened[0]:openedUnion) r.openedUnion=type.copy(args);
		r.declares=declares;
		r.scalar=scalar;
		static if(language==silq) r.relates=relates;
		if(args.preserveSemantic){
			r.witnesses=witnesses;
			r.opened=opened;
		}
		return r;
	}
	override bool isTotal(){ return !declares&&e.isTotal(); } // (an opening that declares its witnesses can neither be dropped nor repeated)
	override @property string kind(){ return e.kind; }
	override @property int lprec(){ return e.lprec; }
	override @property int rprec(){ return e.rprec; }
	override string toString(){ return e.toString(); }
	override string toStringImpl(int cl,int cr){ return e.toStringImpl(cl,cr); }
	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(e);
	}
	override OpenExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		if(ne is e) return this;
		auto r=mk!OpenExp(loc,ne);
		r.witnesses=witnesses;
		r.opened=opened;
		r.declares=declares;
		r.scalar=scalar;
		r.type=type;
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return false;
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto oe=cast(OpenExp)rhs;
		if(!oe||witnesses.length!=oe.witnesses.length||!isEqual(e,oe.e,&ctx)) return false;
		foreach(i;0..witnesses.length){
			if(ctx.lookup(witnesses[i],oe.witnesses[i])) continue;
			if(!declares||!oe.declares||scalar||oe.scalar||e.getAnnotation()<deterministic||ctx.isBound(witnesses[i])||ctx.isBound(oe.witnesses[i])) return false;
			ctx.bind(witnesses[i],oe.witnesses[i]); // (the openings of equal values declare equal witnesses)
		}
		return true;
	}
	override Annotation getAnnotation(){
		return e.getAnnotation();
	}
	override Expression evalImpl(){
		if(scalar&&witnesses.length){ // (the witness stands for the value)
			auto use=mk!Identifier(loc,witnesses[0].getId);
			use.meaning=witnesses[0];
			use.scope_=witnesses[0].scope_;
			use.type=witnesses[0].vtype;
			use.constLookup=true;
			use.setSemCompleted();
			return use;
		}
		return this;
	}
	// semantic information
	VarDecl[] witnesses; // (of the bound variables of the unions, or of the length of the array, or the value itself, see `scalar`)
	bool scalar; // (a classical value whose witness is the value, which the type of a call mentions, see `ast.semantic_.witnessParts`)
	Expression[] opened; // (as for `DefineExp`)
	Id[] witnessNames; // (as for `DefineExp`)
	bool openedArray; // (as for `DefineExp`)
	Expression openedUnion; // (as for `DefineExp`)
	bool declares=true; // (otherwise, they are the witnesses of a `const` parameter, see `ast.semantic_.openParameters`, or of another argument that is the same variable, see `openArguments`)
	static if(language==silq) bool relates=false; // (a fact relates its length to its witnesses, see `ast.semantic_.relateOpening`: in the copy of a call in a lowered loop, where another argument mentions the length, see `ast.looplowering.coerceKnownLengths`)
	override void setConstLookup(bool constLookup){
		e.setConstLookup(constLookup);
		super.setConstLookup(constLookup);
	}
}

// workaround for the bug:
UnaryExp!(Tok!"&") isAddressExp(Expression self){return cast(UnaryExp!(Tok!"&"))self;}

class ErrorExp: Expression{
	this(){}//{setSemError();}
	override string toString(){return _brk("__error");}
	override ErrorExp copyImpl(CopyArgs args){
		return new ErrorExp();
	}

	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){
		return 0;
	}
}

class ToplevelPartExp: Expression{ // (a part of the initializer of a top-level definition that is not a constant, of which a reference from another part only keeps the type, see `toplevelProjection`)
	string text; // (of the reference, e.g., `xs[1]`)
	this(string text,Expression type){ this.text=text; this.type=type; }
	override string toString(){ return _brk(text); }
	override @property string kind(){ return "part of a top-level definition"; }
	override ToplevelPartExp copyImpl(CopyArgs args){
		return new ToplevelPartExp(text,type);
	}

	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){
		return 0;
	}
}

class LiteralExp: Expression{
	Token lit; // TODO: add literal expressions with dedicated types
	this(Token lit){ // TODO: suitable contract
		this.lit=lit;
	}
	static LiteralExp makeInteger(T)(T i)if(text(T.init)=="0"){
		Token tok;
		tok.type=Tok!"0";
		tok.str=text(i);
		auto r=new LiteralExp(tok);
		r.type=i>=0?(i<=1?Bool(true):ℕt(true)):ℤt(true);
		r.setSemEvaluated();
		return r;
	}
	static LiteralExp makeString(string s, Location loc=Location.init){
		Token tok;
		tok.type=Tok!"``";
		tok.str=s;
		auto r=new LiteralExp(tok);
		r.type=stringTy();
		r.loc=loc;
		r.setSemEvaluated();
		return r;
	}
	static LiteralExp makeBoolean(bool b){
		auto r=makeInteger(b?1:0);
		r.type=Bool(true);
		return r;
	}
	override LiteralExp copyImpl(CopyArgs args){
		auto r=new LiteralExp(lit);
		r.parsedStr=parsedStr;
		r.parsedVal=parsedVal;
		if(args.preserveSemantic) r.type=type;
		return r;
	}
	override string toString(){
		return _brk(lit.toString());
	}
	override bool isConstant(){
		assert(!!type);
		return type.isConstant();
	}
	override bool isTotal(){
		assert(!!type);
		return type.isTotal();
	}

	private static bool hasBasePrefix(string str){
		if(str.length<2) return false;
		if(str[0]!='0') return false;
		switch(str[1]){
			case 'b','B','o','O','x','X': return true;
			default: return false;
		}
	}
	private static ℤ parseIntegerConstant(string str)in{
		assert(!!str.length);
	}do{
		if(str[0]=='+') return parseIntegerConstant(str[1..$]);
		if(str[0]=='-') return -parseIntegerConstant(str[1..$]);
		if(hasBasePrefix(str)){
			if(str[1]=='b'||str[1]=='B'){
				ℤ r=0;
				foreach(c;str[2..$]) r=2*r+int(c=='1');
				return r;
			}
			if(str[1]=='o'||str[1]=='O'){
				ℤ r=0;
				foreach(c;str[2..$]) r=8*r+int(c-'0');
				return r;
			}
		}
		if(str.length<=18){ // (without arbitrary precision; not with digit separators)
			ulong r=0;
			bool digits=true;
			foreach(c;str){
				digits&='0'<=c&&c<='9';
				r=10*r+(c-'0');
			}
			if(digits) return ℤ(r);
		}
		return ℤ(str);
	}

	private string parsedStr; // lit.str when parsedVal was computed (for cache)
	private ℤ parsedVal;
	override Maybe!ℤ asIntegerConstant(bool eval=false) {
		if(lit.type!=Tok!"0") return none!(ℤ);
		if(parsedStr !is lit.str){
			parsedVal=parseIntegerConstant(lit.str);
			parsedStr=lit.str;
		}
		return just(parsedVal);
	}
	// returns (x, y, b, n) where the value is x/y * b**n; y > 0, b > 0
	private static Maybe!(Q!(ℤ, ℤ, int, int)) parseRationalConstant(string str){
		if(hasBasePrefix(str)) return just(q(parseIntegerConstant(str),ℤ(1),1,0));
		int base = 10;
		int exp = 0;
		string numPart = str;
		auto e = str.find("e");
		if(auto f = str.find("E")) if(!e.length||f.ptr<e.ptr) e = f;
		if(e.length > 0) {
			numPart = str[0..(e.ptr - str.ptr)];
			auto es = e[1..$];
			long x = 0, sign = 1;
			if(es.length&&(es[0]=='+'||es[0]=='-')){ if(es[0]=='-') sign=-1; es=es[1..$]; }
			foreach(c;es) if(x<=int.max) x=10*x+(c-'0');
			x*=sign;
			exp = x<int.min?int.min:x>int.max?int.max:cast(int)x;
		}

		string intPart = numPart, fracPart = "";
		auto dot = numPart.find(".");
		if(dot.length > 0) {
			intPart = str[0..(dot.ptr - numPart.ptr)];
			fracPart = dot[1..$];
		}
		exp -= fracPart.length;

		return just(q(ℤ(intPart ~ fracPart), ℤ(1), base, exp));
	}
	override Maybe!(Q!(ℤ, ℤ, int, int)) asRationalConstant() {
		if(lit.type == Tok!"0") return just(q(parseIntegerConstant(lit.str), ℤ(1), 1, 0));
		if(lit.type != Tok!".0") return none!(Q!(ℤ, ℤ, int, int));
		return parseRationalConstant(lit.str);
	}
	// returns 0 if this is a scientific-notation literal whose value is zero, 1 if the value
	// is one, 2 if the value is a larger natural number, and -1 if the value should be typed as !ℚ
	int asNaturalScientificValue(){
		if(lit.type!=Tok!".0") return -1;
		auto str=lit.str;
		ptrdiff_t epos=-1;
		foreach(i,c;str) if(c=='e'||c=='E'){ epos=i; break; }
		if(epos<0) return -1; // no scientific notation
		long exp=0, esign=1;
		auto i=epos+1;
		if(i<str.length&&(str[i]=='+'||str[i]=='-')){ if(str[i]=='-') esign=-1; i++; }
		if(i>=str.length||str[i]<'0'||str[i]>'9') return -1; // malformed exponent
		enum long sat=1L<<40;
		for(;i<str.length;i++) if(exp<sat) exp=10*exp+(str[i]-'0');
		exp*=esign;
		auto mantissa=str[0..epos], intPart=mantissa, fracPart="";
		bool hasPeriod=false;
		foreach(j,c;mantissa){
			if(c=='.'){
				intPart=mantissa[0..j];
				hasPeriod=true;
				fracPart=mantissa[j+1..$];
				break;

			}
		}
		if(hasPeriod) return -1; // TODO: type 2.0 and 2.0e0 as !ℕ ?
		auto digits=intPart~fracPart;
		long n=exp-cast(long)fracPart.length;
		size_t lead=0;
		while(lead<digits.length&&digits[lead]=='0') lead++;
		auto s=digits[lead..$];
		if(!s.length) return 0; // zero
		size_t tz=0;
		while(tz<s.length&&s[$-1-tz]=='0') tz++;
		if(n<0&&cast(long)tz<-n) return -1; // value has fractional digits
		if(s[0..$-tz]=="1"&&n+cast(long)tz==0) return 1; // one
		return 2;
	}
	override Maybe!(Q!(ℤ, ℤ, int, int)) asImaginaryRationalConstant() {
		if(lit.type != Tok!".0i") return none!(Q!(ℤ, ℤ, int, int));
		if(!lit.str.endsWith("i"))  return none!(Q!(ℤ, ℤ, int, int));
		return parseRationalConstant(lit.str[0..$-1]);
	}
	override Maybe!string asStringConstant() {
		if(lit.type != Tok!"``") return none!string;
		return just(lit.str);
	}

	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(LiteralExp)rhs;
		if(!r) return false;
		if(lit.type!=r.lit.type) return false;
		switch(lit.type){
			case Tok!"0":
				return lit.str==r.lit.str;
			default:
				return this is r;
		}
	}

	override Annotation getAnnotation(){ return pure_; }
	override Expression evalImpl(){
		return this;
	}
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
	mixin VariableFree;
}

bool isZero(Expression e, bool eval=false){
	if(!e.type) return false;
	if(auto v = e.asIntegerConstant(eval))
		return v.get() == 0;
	return false;
}
bool isOne(Expression e, bool eval=false){
	if(!e.type) return false;
	if(auto v = e.asIntegerConstant(eval))
		return v.get() == 1;
	return false;
}
bool isNonzero(Expression e, bool eval=false){
	if(!e.type) return false;
	if(auto v = e.asIntegerConstant(eval))
		return v.get() != 0;
	return false;
}
bool isPositive(Expression e, bool eval=false){
	if(!e.type) return false;
	if(auto v = e.asIntegerConstant(eval))
		return v.get() > 0;
	return false;
}
bool isFalse(Expression e, bool eval=false){
	if(!e.type) return false;
	return isZero(e, eval);
}
bool isTrue(Expression e, bool eval=false){
	if(!e.type) return false;
	return isNonzero(e, eval);
}

Maybe!ℤ classicalIntConstant(Expression e){
	if(!e||!e.type||!e.type.isClassical()) return none!ℤ;
	if(!isNumericTy(e.type)&&!isFixedIntTy(e.type)) return none!ℤ;
	auto ne=e;
	if(!e.isSemEvaluated()&&e.isSemCompleted()){
		foreach(id;e.freeVars) return none!ℤ;
		ne=e.eval();
	}
	auto le=cast(LiteralExp)ne;
	if(!le) return none!ℤ;
	auto v=le.asIntegerConstant();
	if(!v) return none!ℤ;
	if(isFixedIntTy(le.type?le.type:e.type)) return fitToType(v.get,le.type?le.type:e.type);
	return v;
}
Maybe!ℤ fitToType(ℤ v,Expression type){
	if(!type||!type.isClassical()) return none!ℤ;
	if(auto fit=isFixedIntTy(type)){
		auto b=fit.bits.eval().asIntegerConstant();
		if(!b||b.get<0||b.get>1024) return none!ℤ;
		auto n=b.get.to!size_t;
		ℤ m=ℤ(1)<<n;
		ℤ lo=fit.isSigned?-(m/2):ℤ(0), hi=fit.isSigned?m/2:m; // [lo,hi)
		if(lo<=v&&v<hi) return just(v);
		if(n==0) return just(ℤ(0));
		auto w=v%m;
		if(w<0) w+=m;
		if(w>=hi) w-=m;
		return just(w);
	}
	switch(isNumericTy(type)){
		case NumericType.ℕt: return v>=0?just(v):none!ℤ;
		case NumericType.ℤt: return just(v);
		case NumericType.Bool: return just(v!=0?ℤ(1):ℤ(0));
		default: return none!ℤ;
	}
}
Expression makeIntConstant(ℤ v,Expression type){
	auto r=LiteralExp.makeInteger(v);
	r.type=type;
	return r;
}

struct Id {
	static __gshared MapSX!(string,Id) interned;
	static __gshared SetX!Id primed; // (the names in the source that end with `'`: other such names are those of renamed variables, see `apos` and `ast.scope_.withoutPrimes`)
	size_t raw = 0;

	@property
	size_t length() const pure @trusted nothrow {
		pragma(inline, true);
		if(!raw) return 0;
		return *cast(immutable(size_t)*)(raw - size_t.sizeof);
	}

	@property
	immutable(char)* ptr() const pure @trusted nothrow {
		pragma(inline, true);
		return cast(immutable(char)*)raw;
	}

	@property
	string str() const pure @trusted nothrow {
		pragma(inline, true);
		if(!raw) return null;
		size_t len = *cast(immutable(size_t)*)(raw - size_t.sizeof);
		return (cast(immutable(char)*)raw)[0..len];
	}

	template s(string v) {
		__gshared static immutable Id s;
		shared static this() {
			s = intern(v);
		}
	}

	static Id intern(string s) @trusted {
		// TODO make thread-safe?
		import core.stdc.stdlib: malloc;
		import core.stdc.string: memcpy;
		size_t len = s.length;
		if(len == 0) return Id();
		if(auto p = interned.getPtr(s)) {
			assert((*p).str == s);
			return *p;
		}
		auto mem = malloc(size_t.sizeof + len);
		assert(mem);
		*cast(size_t*)mem = len;
		auto p = cast(char*)mem + size_t.sizeof;
		memcpy(p, s.ptr, len);
		auto id = Id(cast(size_t)p);
		s = (cast(immutable(char)*)p)[0..len];
		interned[s] = id;
		return id;
	}

	bool opCast(T: bool)() const pure @safe nothrow {
		return !!raw;
	}

	bool opEquals(Id other) const pure @safe nothrow {
		return raw == other.raw;
	}

	size_t toHash() const pure @safe nothrow {
		return hashOf(raw);
	}

	string toString() const pure @safe nothrow {
		return str;
	}

	Id apos() @safe {
		assert(!!raw);
		return Id.intern(str ~ "'");
	}
}

struct EqualityContext{
	private MapSX!(Declaration,Declaration) mapL, mapR;
	bool syntactic=false; // (without the known values of variables, as for `==`, see `knownValuesEqual`)
	bool byName=false; // (free variables with the same canonical source are equal only if they have the same names, as for the code generator, which finds variables by name, see `hqir.Writer.exprInfoImpl`)
	bool delegate(Expression,Expression,ref EqualityContext) congruent; // (values that facts or the laws of arithmetic equate, see `knownValuesEqual`)
	int arithmeticDepth=0; // (see `ast.semantic_.arithmeticDifference`)
	private static Declaration source(Declaration d){
		return d?d.canonicalSource:d;
	}
	bool isBound(Declaration d){
		return source(d) in mapL||source(d) in mapR;
	}
	EqualityContext flipped(){ // (the same bindings, for comparisons with swapped sides)
		EqualityContext r;
		r.mapL=mapR;
		r.mapR=mapL;
		r.syntactic=syntactic;
		r.byName=byName;
		r.congruent=congruent, r.arithmeticDepth=arithmeticDepth;
		return r;
	}
	bool lookup(Declaration l,Declaration r){
		l=source(l), r=source(r);
		if(l is r) return true;
		auto pl = mapL.getPtr(l);
		auto pr = mapR.getPtr(r);
		if(pl||pr) return pl&&pr&&*pl is r&&*pr is l;
		return false;
	}
	void bind(Declaration ma,Declaration mb){
		ma=source(ma), mb=source(mb);
		if(auto p = mapL.getPtr(ma)){
			if(*p is mb) return;
			mapR.remove(*p);
		}else if(auto p = mapR.getPtr(mb)){
			mapL.remove(*p);
		}
		mapL[ma]=mb;
		mapR[mb]=ma;
	}
	private static void mergedVersions(Expression stmt,ref Declaration[] acc){ // (variables merged after `if` statements and loops that some path changes; the others are earlier versions, whose canonical sources are compared, e.g., a variable from outside of the statements)
		static bool earlier(Declaration d){ return d.mergedFrom.all!(f=>f.canonicalSource is d.canonicalSource); }
		void merged(Scope sc){
			if(sc) foreach(m;sc.mergedVars) if(m.mergedInto&&!earlier(m.mergedInto)) acc~=m.mergedInto;
		}
		void block(CompoundExp ce){ if(ce) merged(ce.blscope_); }
		if(auto ite=cast(IteExp)stmt){ block(ite.then); block(ite.othw); }
		else if(auto fe=cast(ForExp)stmt) block(fe.bdy);
		else if(auto we=cast(WhileExp)stmt) block(we.bdy);
		else if(auto re=cast(RepeatExp)stmt) block(re.bdy);
		else if(auto wi=cast(WithExp)stmt){ if(!wi.isIndices) foreach(ce;[wi.trans,wi.bdy,wi.itrans]) block(ce); }
		else if(auto dw=cast(DoWhileExp)stmt){
			block(dw.bdy);
			merged(dw.exitScope);
		}
	}
	private bool pairBound(Expression sa,Expression sb){
		import ast.substitute: statementBoundVarsImpl;
		Declaration[] da,db;
		static void collect(Expression stmt,ref Declaration[] acc,bool merged){
			statementBoundVarsImpl(stmt,(id){ if(id.meaning) acc~=id.meaning; return 0; });
			// a function definition binds the definition itself (the name
			// identifier may not carry a meaning)
			if(auto fd=cast(FunctionDef)stmt)
				if(!acc.length||acc[$-1] !is fd) acc~=fd;
			if(auto ae=cast(AAssignExp)stmt) // (an assignment binds new versions of the assigned variables)
				foreach(r;ae.replacements) if(r.new_) acc~=r.new_;
			if(auto de=cast(DefineExp)stmt) foreach(w;de.witnesses) acc~=w; // (and the witnesses that it declares, e.g., the length of an array that it opens, see `ast.substitute.statementWitnessesImpl`)
			if(auto ae=cast(AssignExp)stmt) foreach(w;ae.witnesses) acc~=w;
			static if(language==silq) if(auto wi=cast(WithExp)stmt) if(wi.isIndices){ // (the inverse transformation writes back the components, redefining the aggregates)
				import ast.semantic_:getIdFromComponent;
				if(wi.itrans) foreach(x;wi.itrans.s)
					if(auto de=cast(DefineExp)x)
						if(auto id=getIdFromComponent(de.e1)) if(id.meaning) acc~=id.meaning;
			}
			if(merged) mergedVersions(stmt,acc);
		}
		bool collectAll(bool merged){
			da=db=null;
			collect(sa,da,merged);
			collect(sb,db,merged);
			static if(language==silq) if(auto wa=cast(WithExp)sa) if(auto wb=cast(WithExp)sb) if(!wa.isIndices&&!wb.isIndices&&wa.itrans&&wb.itrans){ // (the versions that the inverse transformations define, e.g., of `r` in `with { for i in 0..n { r+=i; } } do { } return r;`)
				static void collectInverse(Expression[] ss,ref Declaration[] acc,bool merged){
					foreach(x;ss){
						if(auto ce=cast(CompoundExp)x) if(!ce.blscope_){ collectInverse(ce.s,acc,merged); continue; }
						collect(x,acc,merged);
						if(auto we=cast(WithExp)x) if(!we.isIndices&&we.itrans) collectInverse(we.itrans.s,acc,merged); // (also those of a nested `with` statement, e.g., of `r` for an inverse that ends with the inverse of `with { for i in 0..n { r+=i; } } do { }`)
					}
				}
				collectInverse(wa.itrans.s,da,merged);
				collectInverse(wb.itrans.s,db,merged);
			}
			return da.length==db.length;
		}
		if(!collectAll(true)&&!collectAll(false)) return false; // (the copies declare different merged versions, e.g., where one of them forgets one that nothing uses at its merge: they are paired by the versions that they merge, see `pairedMerges`)
		foreach(i;0..da.length) bind(da[i],db[i]);
		return true;
	}
	private bool pairedMerges(Expression sa,Expression sb){ // (the merged versions that `pairBound` binds are equal only if the versions that they merge are, e.g., not for variables from outside of the statements that only one path changes)
		Declaration[] da,db;
		mergedVersions(sa,da);
		mergedVersions(sb,db);
		bool merges(Declaration a,Declaration b){
			auto fa=a.mergedFrom,fb=b.mergedFrom;
			return fa.length==fb.length&&iota(fa.length).all!(j=>lookup(fa[j],fb[j]));
		}
		if(da.length==db.length) return iota(da.length).all!(i=>merges(da[i],db[i]));
		static Declaration[] unique(Declaration[] ds){ Declaration[] r; foreach(d;ds) if(!r.any!(x=>x is d)) r~=d; return r; } // (a merge lists its merged versions for each branch)
		da=unique(da), db=unique(db);
		auto used=new bool[](db.length);
		foreach(a;da) foreach(j,b;db) if(!used[j]&&merges(a,b)){ // (a merged version that only one of the copies declares stays unbound, so that what uses it differs)
			used[j]=true;
			bind(a,b);
			break;
		}
		return true;
	}
	private void pairedMergeWitnesses(Expression sa,Expression sb){ // (the witnesses that the merges of the copies of a conditional declare are equal if their values in the branches are, see `Scope.mergeWitnesses`, as for the merged versions, see `pairedMerges`)
		auto ia=cast(IteExp)sa,ib=cast(IteExp)sb;
		if(!ia||!ib) return;
		static auto witnesses(CompoundExp ce){
			auto bs=ce?cast(BlockScope)ce.blscope_:null;
			return bs?bs.mergeWitnesses:null;
		}
		auto ta=witnesses(ia.then),tb=witnesses(ib.then),ea=witnesses(ia.othw),eb=witnesses(ib.othw);
		Expression valueIn(typeof(ea) ws,VarDecl w){
			foreach(x;ws) if(x[0] is w) return x[1];
			return null;
		}
		auto used=new bool[](tb.length);
		foreach(wa;ta) foreach(j,wb;tb){
			if(used[j]||isBound(wa[0])||isBound(wb[0])||!isEqual(wa[1],wb[1],&this)) continue;
			auto va=valueIn(ea,wa[0]),vb=valueIn(eb,wb[0]);
			if((va is null)!=(vb is null)||va&&!isEqual(va,vb,&this)) continue;
			used[j]=true;
			bind(wa[0],wb[0]);
			break;
		}
		auto usedElse=new bool[](eb.length);
		foreach(wa;ea) foreach(j,wb;eb){ // (also the witnesses that only the `else` branches give values, e.g., after a `then` branch that aborts, `if false { b:=bits(3); } else { b:=bits(2); }`)
			if(usedElse[j]||valueIn(ta,wa[0])||valueIn(tb,wb[0])||isBound(wa[0])||isBound(wb[0])||!isEqual(wa[1],wb[1],&this)) continue;
			usedElse[j]=true;
			bind(wa[0],wb[0]);
			break;
		}
	}

	private bool functionDefEquals(FunctionDef a,FunctionDef b){
		if(a.isTuple!=b.isTuple||a.isSquare!=b.isSquare) return false;
		if(a.params.length!=b.params.length) return false;
		foreach(i;0..a.params.length){
			auto pa=a.params[i],pb=b.params[i];
			if(pa.isConst!=pb.isConst) return false;
			if((pa.vtype is null)!=(pb.vtype is null)) return false;
			if(pa.vtype){ // (the annotations may be evaluated to different extents, e.g., in a substituted copy)
				if(!pa.vtype.isEqualImpl(pb.vtype,this)) return false;
			}else{
				if((pa.dtype is null)!=(pb.dtype is null)) return false;
				if(pa.dtype&&!pa.dtype.isEqualImpl(pb.dtype,this)) return false;
			}
			bind(pa,pb);
		}
		if((a.ret is null)!=(b.ret is null)) return false;
		if(a.ret){
			if(!a.ret.isEqualImpl(b.ret,this)&&(a.rret||b.rret)) return false; // (an inferred return type is determined by the body, e.g., more precisely in a substituted copy that is analyzed again)
		}else{
			if((a.rret is null)!=(b.rret is null)) return false;
			if(a.rret&&!a.rret.isEqualImpl(b.rret,this)) return false;
		}
		if((a.body_ is null)!=(b.body_ is null)) return false;
		if(a.body_&&!a.body_.isEqualImpl(b.body_,this)) return false;
		return true;
	}

	private bool stmtEquals(Expression a,Expression b){
		if(a is b) return true;
		if(auto fa=cast(FunctionDef)a){
			auto fb=cast(FunctionDef)b;
			if(!fb) return false;
			return functionDefEquals(fa,fb);
		}
		if(cast(FunctionDef)b) return false;
		return a.isEqualImpl(b,this);
	}

	bool stmtsEquals(Expression[] sa,Expression[] sb){
		static Expression[] flatten(Expression[] ss){
			Expression[] r;
			foreach(s;ss){
				if(cast(ForgetExp)s) continue; // TODO: get rid of this
				if(auto ce=cast(CompoundExp)s)
					if(!cast(ComponentReplaceExp)s){
						r~=flatten(ce.s);
						continue;
					}
				r~=s;
			}
			return r;
		}
		auto fa=flatten(sa), fb=flatten(sb);
		if(fa.length!=fb.length) return false;
		foreach(i;0..fa.length){
			if(!pairBound(fa[i],fb[i])) return false;
			if(!stmtEquals(fa[i],fb[i])) return false;
			if(!pairedMerges(fa[i],fb[i])) return false;
			pairedMergeWitnesses(fa[i],fb[i]);
		}
		return true;
	}
}

bool isEqual(Expression a,Expression b,EqualityContext* ctx){
	if(a is b) return true;
	if(!a||!b) return false;
	EqualityContext fresh;
	if(!ctx) ctx=&fresh;
	if(a.isEqualImpl(b,*ctx)) return true;
	if(!cast(LetExp)a) if(auto lb=cast(LetExp)b) if(auto fwd=lb.forwardedValue()) return isEqual(a,fwd,ctx); // (as for `a`, see `LetExp.isEqualImpl`)
	if(ctx.congruent&&ctx.congruent(a,b,*ctx)) return true;
	// (types may be evaluated to different extents, e.g., an annotation and its substituted copy)
	if(a.isSemCompleted()&&b.isSemCompleted()&&a.type&&b.type&&isTypeTy(a.type)&&isTypeTy(b.type)){
		auto ea=a.eval(),eb=b.eval();
		if(ea !is a||eb !is b) return ea.isEqualImpl(eb,*ctx);
	}
	if(knownValuesEqual(a,b,*ctx)) return true;
	if(!ctx.syntactic&&a.isSemCompleted()&&b.isSemCompleted()&&a.type&&b.type&&(isTypeTy(a.type)||isQNumeric(a))&&(isTypeTy(b.type)||isQNumeric(b))){ // (through the values of type variables, but not for judgmental equality, which distinguishes the variables, see `unfoldTypeVariables`)
		if(conditionalTypes&&!keepsConditions){
			auto va=withTypeVariableValues(a),vb=withTypeVariableValues(b);
			if((va !is a||vb !is b)&&isEqual(va,vb,ctx)) return true;
		}
		auto ua=unfoldTypeVariables(a),ub=unfoldTypeVariables(b);
		if(ua !is a||ub !is b) return isEqual(ua,ub,ctx);
	}
	return false;
}

bool knownValuesEqual(Expression a,Expression b,ref EqualityContext ctx){ // (with the values that the definitions of variables determine, e.g., `n+1` and `4` after `n:=3`, see `knownValueOf`)
	if(ctx.syntactic||!hasKnownValueType(a)||!hasKnownValueType(b)) return false;
	import ast.semantic_:factSubstitution,contradicted,arithmeticallyEqual;
	if(conditionalTypes){
		auto ba=withKnownBranches(a),bb=withKnownBranches(b);
		if(ba !is a||bb !is b) return isEqual(ba,bb,&ctx);
	}
	auto facts=factSubstitution(a,b); // (see `ast.scope_.BlockScope.facts`)
	auto ka=knownForm(a,&ctx,facts.representative),kb=knownForm(b,&ctx,facts.representative);
	auto syntactic=ctx.syntactic,congruent=ctx.congruent;
	ctx.syntactic=true; // (the known values are already substituted)
	scope(exit) ctx.syntactic=syntactic, ctx.congruent=congruent;
	auto same=sameLoopContexts(ka,kb,ctx);
	if(same){
		ctx.congruent=facts.congruent; // (also the laws of arithmetic, e.g., for `n+m` and `m+n`, see `ast.semantic_.arithmeticallyEqual`)
		if(ka is a&&kb is b&&!facts.representative){ if(ctx.congruent(ka,kb,ctx)) return true; } // (the comparison of the components failed already)
		else if(isEqual(ka,kb,&ctx)) return true;
	}
	if(unchangedInLoopsEqual(a,b,ka,kb,facts.representative,facts.congruent,ctx)) return true;
	auto contradiction=same&&facts.at&&contradicted(facts.at);
	if(same&&!contradiction) return false;
	ctx.congruent=(Expression x,Expression y,ref EqualityContext c)=>arithmeticallyEqual(x,y,c,null);
	if(contradiction) return isEqual(knownForm(a,&ctx),knownForm(b,&ctx),&ctx); // (in code that does not run, whose facts contradict the known values: by the known values alone, e.g., `k+n` and `k+2` in the `else` branch of `if n≠0` after `n:=2`, where the facts give `0` for `n`)
	// (without known values and facts, only by the laws of arithmetic, which compare the variables as the syntactic comparison does, e.g., `n+m` and `m+n` for the type of a value that a loop carries and the one that its body computes)
	return ctx.congruent(a,b,ctx);
}
private bool unchangedInLoopsEqual(Expression a,Expression b,Expression ka,Expression kb,scope Expression delegate(Identifier) representative,bool delegate(Expression,Expression,ref EqualityContext) congruent,ref EqualityContext ctx){ // (`a` and `b`, whose known forms `ka` and `kb` use variables in loops, with the uses in loops and outside of them of the variables that the loops do not change as the same variables, see `sameLoopContexts`, first only with the known values of the variables declared in those loops)
	import ast.declaration:VarDecl,loopContext,insideLoop;
	import ast.type:freeIdentifiers;
	Scope[] loops; // (the loops around uses that are not around their variables)
	foreach(e;only(a,b,ka,kb)) foreach(id;e.freeIdentifiers){
		auto vd=cast(VarDecl)id.meaning;
		if(!vd||vd.isToplevelDeclaration()||ctx.isBound(vd)) continue;
		Scope[] ls;
		if(loopContext(id.scope_,vd.canonicalSource.scope_,ls)) foreach(l;ls) if(!loops.canFind!(x=>x is l)) loops~=l;
	}
	if(!loops.length) return false;
	bool inLoops(Declaration d){ return d.scope_&&loops.all!(l=>insideLoop(d.scope_,l)); }
	auto ia=knownForm(a,&ctx,representative,&inLoops),ib=knownForm(b,&ctx,representative,&inLoops);
	ctx.congruent=congruent;
	return sameLoopContexts(ia,ib,ctx,true)&&isEqual(ia,ib,&ctx)||sameLoopContexts(ka,kb,ctx,true)&&isEqual(ka,kb,&ctx);
}
bool sameLoopContexts(Expression a,Expression b,ref EqualityContext ctx,bool unchanged=false){ // (a use in a loop of a variable from outside the loop stands for another variable than its uses outside the loop, as for `--remove-loops`, which passes it as a parameter; `unchanged`: not if the loops that contain one of the uses but not the other do not change the variable, see `BlockScope.loopChanged`, as the function of a loop captures the variables that the types of the variables at the loop mention, see `ast.scope_.Scope.ScopeState.loopParams`, whose uses in the loop then have their values outside of it, e.g., `m` for `n:=x.length` in the body for `x:𝔹^m`)
	import ast.declaration:VarDecl,loopContext;
	import ast.type:freeIdentifiers;
	Declaration[] sources;
	Scope[][] contexts;
	bool changes(Scope l,Declaration d){
		auto bs=cast(BlockScope)l;
		return !bs||!d.name||d.name.id in bs.loopChanged;
	}
	foreach(e;[a,b]) foreach(id;e.freeIdentifiers){
		auto vd=cast(VarDecl)id.meaning;
		if(!vd||vd.isToplevelDeclaration()||ctx.isBound(vd)) continue;
		auto source=vd.canonicalSource;
		Scope[] loops;
		if(!loopContext(id.scope_,source.scope_,loops)) return false;
		auto i=sources.countUntil!(d=>d is source);
		if(i<0){ sources~=source; contexts~=loops; }
		else if(!equal!((x,y)=>x is y)(contexts[i],loops)){
			if(!unchanged) return false;
			foreach(l;chain(contexts[i],loops)) if(contexts[i].canFind!(x=>x is l)!=loops.canFind!(x=>x is l)&&changes(l,source)) return false;
		}
	}
	return true;
}
bool hasKnownValueType(Expression e){ // (a classical integer, see `knownValueOf`)
	if(!e||!e.isSemCompleted()||!e.type||!e.type.isClassical()) return false;
	auto nt=isNumericTy(e.type);
	return nt!=NumericType.none&&nt<=NumericType.ℤt;
}
static if(language==psi)
Expression withoutForwarding(Expression e){ // PSI forwards operator results through temporaries.
	while(auto le=cast(LetExp)e){
		auto value=le.forwardedValue();
		if(!value) break;
		e=value;
	}
	return e;
}
static if(language==psi)
Expression staticTypeValue(Expression e){ // A local type can be erased only if evaluating its definition cannot fail or draw.
	if(!isType(e)||isEmpty(e.type)) return null;
	auto t=withoutForwarding(e);
	return t.isDeterministic()&&t.isTotal()?t.eval():null;
}
Expression withoutIdentityAnnotations(Expression e){ // Keep conversions and checks, even when their result has the same type.
	while(auto a=cast(TypeAnnotationExp)e){
		if(a.annotationType!=TypeAnnotationType.annotation||!isEqual(a.e.type,a.type,null)) break;
		e=a.e;
	}
	return e;
}
bool hasBinders(Expression e){ // (substitution does not avoid capture)
	import ast.type:ProductTy;
	foreach(x;e.subexpressions) if(cast(LambdaExp)x||cast(LetExp)x||cast(FunctionDef)x||cast(ProductTy)x) return true;
	return false;
}
Expression knownForm(Expression e,EqualityContext* ctx,scope Expression delegate(Identifier) facts=null,scope bool delegate(Declaration) known=null){ // (`e` with the known values of the variables that it mentions, e.g., `4` for `n+1` after `n:=3`, see `knownValueOf`; `facts`: the representatives of the variables that facts equate to others, also within the known values, see `ast.semantic_.factSubstitution`; `known`: only of those variables)
	import ast.declaration:knownValueOf,changesAcrossLoop;
	import ast.type:freeIdentifiers;
	if(!e.isSemCompleted()||hasBinders(e)) return e;
	MapSX!(Id,Expression) subst;
	SetX!Id other;
	foreach(id;e.freeIdentifiers){
		auto bound=ctx&&id.meaning&&ctx.isBound(id.meaning);
		auto v=facts&&!bound?facts(id):null;
		if(!v) v=id.meaning&&!bound&&!changesAcrossLoop(id.scope_,id.meaning)&&(!known||known(id.meaning))?knownValueOf(id.meaning):null;
		if(v&&facts&&!cast(Identifier)v&&!v.asIntegerConstant()) v=knownForm(v,ctx,facts,known); // (a known value, which mentions variables without known values)
		else if(auto vid=cast(Identifier)v) if(facts&&vid !is id) if(auto r=facts(vid)) v=r;
		if(!v) other.insert(id.id);
		else if(auto p=subst.getPtr(id.id)){ if(!isEqual(*p,v,null)) other.insert(id.id); }
		else subst[id.id]=v;
	}
	foreach(x;other) subst.remove(x); // (the same name for another variable)
	if(!subst.length||!foldable(e,subst)) return e;
	return e.substitute(subst);
}
Expression definitionValue(Declaration meaning,bool typeVariable,bool deterministic=true){ // (see `Identifier.getInitializer` and `typeVariableValue`)
	auto vd=cast(VarDecl)meaning;
	if(!vd) return null;
	if(!vd.initializer) if(auto source=cast(VarDecl)vd.canonicalSource) vd=source; // (e.g., the version merged from the scope of a `with` transformation has the value of its definition)
	if(vd.definition) if(auto td=cast(FixedPointDeclaration)vd.definition.toplevel) if(!td.typeFinal) return null;
	if(!vd.scope_&&!vd.isSemFinal()) return null;
	assert(vd.isSemFinal());
	auto init=vd.initializer;
	if(vd.isSemError()||!init) return null;
	if(init.type&&vd.vtype&&!isSubtype(init.type,vd.vtype)) return null; // (e.g., the value before a coercion, as for `x` in `(x coerce ⊥)~y:=…`)
	auto local=!cast(TopScope)vd.scope_;
	if(typeVariable?!local||!isTypeTy(vd.vtype):local&&!isQNumeric(vd.vtype)) return null;
	if(isEmpty(vd.vtype)) return null; // (a variable of an empty type has no value, e.g., `x` after `x:=y coerce ⊥`, although `⊥` is also a type of types)
	static if(language==psi) if(typeVariable&&deterministic) return staticTypeValue(init);
	if(deterministic&&!init.isDeterministic()) return null; // (a variable does not stand for a value that each evaluation computes anew, e.g., `t` after `t:=f(x)` for a function `f` that measures, see `lowerNondeterministicType`)
	return init.eval();
}
Expression typeVariableValue(Declaration decl){ // (the value of a local type variable, which it depends on as on its type, see `isLiveTypeDependent`)
	auto vd=cast(VarDecl)decl;
	if(!vd) return null;
	if(!vd.initializer) if(auto source=cast(VarDecl)vd.canonicalSource) vd=source;
	if(!vd.isSemFinal()) return null; // (e.g., being analyzed)
	return definitionValue(decl,true);
}
bool keepsConditions=false; // (compare conditional types only for each value of their conditions, not by what is known about them, see `ast.conversion.ConditionalConversion`)
bool conditionalTypes=false; // (the program has types that depend on a condition, see `conditionalType`)
IteExp conditionalType(Expression type){ // (`type` if it is a type that depends on a classical condition, e.g., `if x then !ℕ else ⊥`, or `null`)
	auto ite=conditionalTypes?cast(IteExp)type:null;
	return ite&&ite.isSemCompleted()&&isType(ite)&&ite.cond.type&&ite.cond.type.isClassical()&&ite.then.s.length==1&&ite.othw&&ite.othw.s.length==1?ite:null;
}
bool hasConditionalType(Expression type){ return conditionalTypes&&type.subexpressions.any!(x=>!!conditionalType(x)); }
IteExp conditionalValue(Expression e){ // (`e` if it is a classical integer that depends on a classical condition, e.g., `if 4≤n then n else 4` in the length of a vector, or `null`)
	auto ite=conditionalTypes?cast(IteExp)e:null;
	return ite&&ite.isSemCompleted()&&hasKnownValueType(ite)&&ite.cond.type&&ite.cond.type.isClassical()&&ite.then.s.length==1&&ite.othw&&ite.othw.s.length==1?ite:null;
}
bool isEndOfRange(Expression e){ // (`if a≤b then b else a`, see `ast.semantic_.endOfRange`)
	auto ite=cast(IteExp)e;
	auto le=ite&&ite.othw&&ite.then.s.length==1&&ite.othw.s.length==1?cast(LeExp)ite.cond:null;
	return le&&le.e1==ite.othw.s[0]&&le.e2==ite.then.s[0];
}
Expression withKnownBranches(Expression e){ // (a type or a value `e` with the branches of the conditional values in it whose conditions the known values of variables and the facts where they are used decide, e.g., `n sub 4` for `(if 4≤n then n else 4) sub 4` in the branch of `if n≥4`)
	import ast.semantic_:conditionValue;
	static T analyzedComparison(T)(Expression a,Expression b){
		auto r=mk!T(a.loc,a,b);
		r.type=Bool(true);
		r.setSemCompleted();
		return r;
	}
	int value(Expression x){
		auto ite=conditionalValue(x);
		if(!ite) return -1;
		auto r=conditionValue(ite.cond);
		if(r<0) if(auto le=cast(LeExp)ite.cond) if(isEndOfRange(ite)&&conditionValue(analyzedComparison!LeExp(le.e2,le.e1))==1) return 0; // (e.g., `4` for `if 4≤n then n else 4` where `n≤4`)
		return r;
	}
	if(!conditionalTypes||!e.isSemCompleted()||!e.subexpressions.any!(x=>value(x)>=0)||hasBinders(e)) return e;
	Expression.CopyArgs args={preserveSemantic: true};
	args.mapExp=(Expression x,ref Expression.CopyArgs args){
		auto v=value(x);
		return v<0?null:withKnownBranches(branchType(cast(IteExp)x,v>0));
	};
	return e.copy(args).eval();
}
Expression branchType(IteExp type,bool value){ return (value?type.then:type.othw).s[0]; } // (of a conditional type where its condition has this value)
Expression conditionalTy(Expression cond,Expression then,Expression othw){ // (`if cond then then else othw` for types)
	import ast.type:joinTypes;
	static CompoundExp branch(Expression type){
		auto r=mk!CompoundExp(type.loc,[type]);
		r.type=type.type;
		r.setSemCompleted();
		return r;
	}
	if(then==othw) return then;
	import ast.semantic_:unwrap;
	if(auto ne=cast(UNotExp)unwrap(cond)) return conditionalTy(ne.e,othw,then);
	auto r=mk!IteExp(cond.loc,cond,branch(then),branch(othw));
	r.type=joinTypes(then.type,othw.type);
	r.setSemCompleted();
	return r.eval();
}
private Expression decideConditions(Expression type,scope int delegate(Expression) value){ // (`type` with the branches of the conditional types in it whose conditions have the value `1` or `0` by `value`, not `-1`)
	if(!conditionalTypes||!type||type.isLeafType()||!type.isSemCompleted()) return type;
	if(auto ite=conditionalType(type)){
		auto v=value(ite.cond);
		if(v>=0) return decideConditions(branchType(ite,v>0),value);
		auto then=decideConditions(branchType(ite,true),value),othw=decideConditions(branchType(ite,false),value);
		return then is branchType(ite,true)&&othw is branchType(ite,false)?type:conditionalTy(ite.cond,then,othw);
	}
	if(auto vt=cast(VectorTy)type){ // (with the kinds of the new components, see `withKnownKinds`)
		auto next=decideConditions(vt.next,value);
		return next is vt.next?type:vectorTy(next,vt.num);
	}
	if(auto at=cast(ArrayTy)type){
		auto next=decideConditions(at.next,value);
		return next is at.next?type:arrayTy(next);
	}
	if(auto tt=cast(TupleTy)type) return mapChanged!(t=>decideConditions(t,value))(tt);
	bool decided(Expression x){ auto ite=conditionalType(x); return ite&&value(ite.cond)>=0; }
	if(!type.subexpressions.any!decided||type.subexpressions.any!(x=>cast(LambdaExp)x||cast(LetExp)x||cast(FunctionDef)x)) return type;
	Expression.CopyArgs args={preserveSemantic: true};
	args.mapExp=(Expression x,ref Expression.CopyArgs args)=>decided(x)?decideConditions(x,value):null;
	return type.copy(args).eval();
}
Expression joinUnderCondition(Expression cond,Expression then,Expression othw){ // (the type of a value with the type `then` where `cond` holds and `othw` where it does not, e.g., `(if x then !ℕ else 𝟙)^n` for `!ℕ^n` and `𝟙^n`)
	if(then==othw) return then;
	auto vt=cast(VectorTy)then,vo=cast(VectorTy)othw;
	auto at=cast(ArrayTy)then,ao=cast(ArrayTy)othw;
	if(vt&&vo&&isEqual(vt.num,vo.num,null)) return vectorTy(joinUnderCondition(cond,vt.next,vo.next),vt.num);
	if(at&&ao) return arrayTy(joinUnderCondition(cond,at.next,ao.next));
	auto tt=then.isTupleTy(),to=othw.isTupleTy();
	if(tt&&to&&tt.length==to.length) return mapComponents!((a,b)=>joinUnderCondition(cond,a,b))(tt,to);
	return conditionalTy(cond,then,othw);
}
bool sameCondition(Expression a,Expression b){ // (for all values of the variables that they mention, not only by the facts where they are used, e.g., not `x` and `y` in the branch of `if x&&y`)
	EqualityContext ctx;
	ctx.syntactic=true;
	return isEqual(a,b,&ctx)||isEqual(knownForm(a,&ctx),knownForm(b,&ctx),&ctx);
}
Expression underCondition(Expression type,Expression cond,bool holds){ // (`type` where the condition `cond` has the value `holds`, see `conditionalType`)
	import ast.semantic_:unwrap;
	Expression[] conds;
	bool[] values;
	void add(Expression e,bool holds){ // (also the conditions that it is composed of, e.g., `x` and `y` for `x&&y` where it holds)
		e=unwrap(e);
		if(auto ne=cast(UNotExp)e) return add(ne.e,!holds);
		conds~=e;
		values~=holds;
		if(holds){
			if(auto ae=cast(AndExp)e){ add(ae.e1,true); add(ae.e2,true); }
			if(auto ae=cast(AndThenExp)e){ add(ae.e1,true); add(ae.e2,true); }
		}else{
			if(auto oe=cast(OrExp)e){ add(oe.e1,false); add(oe.e2,false); }
			if(auto oe=cast(OrElseExp)e){ add(oe.e1,false); add(oe.e2,false); }
		}
	}
	add(cond,holds);
	int value(Expression c){
		c=unwrap(c);
		foreach(i,x;conds) if(sameCondition(c,x)) return values[i];
		if(auto ne=cast(UNotExp)c){ auto r=value(ne.e); return r<0?r:1-r; }
		int both(Expression a,Expression b){ auto r=value(a),s=value(b); return !r||!s?0:r<0||s<0?-1:1; }
		int either(Expression a,Expression b){ auto r=value(a),s=value(b); return r==1||s==1?1:r<0||s<0?-1:0; }
		if(auto ae=cast(AndExp)c) return both(ae.e1,ae.e2);
		if(auto ae=cast(AndThenExp)c) return both(ae.e1,ae.e2);
		if(auto oe=cast(OrExp)c) return either(oe.e1,oe.e2);
		if(auto oe=cast(OrElseExp)c) return either(oe.e1,oe.e2);
		return -1;
	}
	return decideConditions(type,&value);
}
private Expression withKind(IteExp type,Expression then,Expression othw,Expression kind){
	static CompoundExp branch(Expression type){
		auto r=mk!CompoundExp(type.loc,[type]);
		r.type=type.type;
		r.setSemEvaluated();
		return r;
	}
	auto r=mk!IteExp(type.loc,type.cond,branch(then),branch(othw));
	r.type=kind;
	r.setSemEvaluated();
	return r;
}
private Expression withKind(Identifier type,Expression kind){
	Expression.CopyArgs args={preserveSemantic: true};
	auto r=type.copy(args);
	r.type=kind;
	r.setSemEvaluated();
	return r;
}
Expression withKindsOf(Expression type,Expression other){ // (`type` with the kinds of the conditional types and type variables in `other`, which is the same type, see `withKnownKinds`)
	if(!conditionalTypes||type is other||type.isLeafType()) return type;
	auto ia=conditionalType(type),ib=conditionalType(other);
	if(ia&&ib) return withKind(ia,withKindsOf(branchType(ia,true),branchType(ib,true)),withKindsOf(branchType(ia,false),branchType(ib,false)),ib.type);
	if(cast(Identifier)type&&cast(Identifier)other) return type.type==other.type?type:withKind(cast(Identifier)type,other.type);
	auto va=cast(VectorTy)type,vb=cast(VectorTy)other;
	if(va&&vb) return vectorTy(withKindsOf(va.next,vb.next),va.num);
	auto aa=cast(ArrayTy)type,ab=cast(ArrayTy)other;
	if(aa&&ab) return arrayTy(withKindsOf(aa.next,ab.next));
	auto ta=cast(TupleTy)type,tb=cast(TupleTy)other;
	if(ta&&tb&&ta.length==tb.length) return mapComponents!withKindsOf(ta,tb);
	return type;
}
Expression withKnownKinds(Expression type){ // (`type`, whose conditional types have the kinds of the branches that are known to be selected where they are used, see `withKnownConditions`, e.g., `if x then !𝔹 else 𝔹` is classical in the branch of `if x`; also type variables with such values)
	import ast.type:joinTypes;
	import ast.semantic_:conditionValue;
	if(!conditionalTypes||!type||type.isLeafType()) return type;
	if(auto ite=conditionalType(type)){
		auto then=withKnownKinds(branchType(ite,true)),othw=withKnownKinds(branchType(ite,false));
		auto v=conditionValue(ite.cond);
		auto kind=v<0?joinTypes(then.type,othw.type):(v?then:othw).type;
		if(!kind||kind==ite.type&&then is branchType(ite,true)&&othw is branchType(ite,false)) return type;
		return withKind(ite,then,othw,kind);
	}
	if(auto id=cast(Identifier)type){
		static if(language==silq) if(id.classical) return type;
		auto value=id.typeVariableValue();
		auto kind=value?withKnownKinds(value).type:null;
		return !kind||kind==id.type||!value.subexpressions.any!(x=>!!conditionalType(x))?type:withKind(id,kind);
	}
	if(auto vt=cast(VectorTy)type){
		auto next=withKnownKinds(vt.next);
		return next is vt.next?type:vectorTy(next,vt.num);
	}
	if(auto at=cast(ArrayTy)type){
		auto next=withKnownKinds(at.next);
		return next is at.next?type:arrayTy(next);
	}
	if(auto tt=cast(TupleTy)type) return mapChanged!withKnownKinds(tt);
	return type;
}
Expression withKnownConditions(Expression type){ // (`type` with the branches of the conditional types in it whose conditions the known values of variables and the facts where the type is used decide, e.g., `!ℕ` for `if x then !ℕ else ⊥` in the branch of `if x`)
	import ast.semantic_:conditionValue;
	return keepsConditions?type:decideConditions(type,(Expression c)=>conditionValue(c));
}
Expression withTypeVariableValues(Expression type){ // (as `unfoldTypeVariables`, but with the conditional types as they are for each value of their conditions: two types can be the same without the facts, which are visible only where one of them is used)
	auto keeps=keepsConditions;
	keepsConditions=true;
	scope(exit) keepsConditions=keeps;
	return unfoldTypeVariables(type);
}
Expression operandType(Expression type){ // (at which an operator uses a value of type `type`: the structure of the value of a type variable, or a common type of the branches of a conditional type whose condition is not known, if there is one, e.g., `!ℕ` for `if x then !𝔹 else !ℕ`)
	type=unfoldTypeVariables(type);
	auto ite=conditionalType(type);
	if(!ite) return type;
	import ast.type:joinTypes;
	auto r=joinTypes(operandType(branchType(ite,true)),operandType(branchType(ite,false)));
	return r?r:type;
}
Expression unfoldTypeVariable(Expression e){ // (the value of `e` if it is a local type variable, for the structure of the type, through the type variables that it mentions, e.g., `𝔹^n` for `t` after `s:=𝔹; t:=s^n;`, see `typeVariableValue`)
	if(conditionalType(e)){ // (as the value of a type variable)
		auto known=withKnownConditions(e);
		return known is e?e:unfoldTypeVariable(known);
	}
	auto id=cast(Identifier)e;
	if(!id) return e;
	auto v=id.typeVariableValue();
	if(!v) return e;
	if(id.classical) v=v.getClassical();
	if(!v) return e;
	return unfoldTypeVariables(v);
}
Expression unfoldTypeVariables(Expression e,scope bool delegate(Declaration) which=null){ // (`e` with the values of the local type variables that it mentions, e.g., `𝔹^n` for `t` after `t:=𝔹^n`, see `typeVariableValue`; `which`: only those)
	import ast.type:freeIdentifiers;
	if(!e||e.isLeafType()||!e.isSemCompleted()) return e;
	if(conditionalTypes&&!which) e=withKnownConditions(e);
	bool any=false; // (usually, there is no type variable: then nothing is allocated)
	foreach(id;e.freeIdentifiers) if((!which||id.meaning&&which(id.meaning))&&id.typeVariableValue()){ any=true; break; }
	if(!any) return e;
	MapSX!(Id,Expression) subst;
	SetX!Id other;
	foreach(id;e.freeIdentifiers){
		auto v=!which||id.meaning&&which(id.meaning)?id.typeVariableValue():null;
		if(!v) other.insert(id.id);
		else if(auto p=subst.getPtr(id.id)){ if(*p !is v) other.insert(id.id); }
		else subst[id.id]=v;
	}
	foreach(x;other) subst.remove(x); // (the same name for another variable)
	if(!subst.length) return e;
	return unfoldTypeVariables(e.substitute(subst).eval(),which); // (the values can mention other type variables)
}
bool foldable(Expression e,ref MapSX!(Id,Expression) subst){ // (the evaluation after the substitution computes no huge numbers, e.g., not `2^n` after `n:=10^8`)
	enum limit=1<<12;
	ulong bits(Expression e,bool substituted=false){ // (an upper bound for the length of the value, or for its constant parts)
		if(auto id=cast(Identifier)e){
			if(!substituted) if(auto v=subst.getPtr(id.id)) return bits(*v,true);
			return 0;
		}
		if(auto c=e.asIntegerConstant()) return 64*c.get().ulongLength;
		if(auto p=cast(BinaryExp!(Tok!"^"))e){
			auto k=p.e2.asIntegerConstant();
			if(!substituted) if(auto id=cast(Identifier)p.e2) if(auto v=subst.getPtr(id.id)) k=(*v).asIntegerConstant();
			if(!k) return bits(p.e1,substituted);
			if(k.get()>limit) return limit+1;
			return min(bits(p.e1,substituted)*k.get().toLong(),limit+1)+bits(p.e2,substituted);
		}
		if(auto m=cast(BinaryExp!(Tok!"·"))e) return bits(m.e1,substituted)+bits(m.e2,substituted);
		ulong r=0;
		foreach(x;e.components) r=max(r,bits(x,substituted));
		return min(r+1,limit+1);
	}
	return bits(e)<=limit;
}

class Identifier: Expression{
	bool moved=false;
	@property string name(){return id.str;}
	@property auto ptr(){return id.ptr;}
	@property auto length(){return id.length;}
	this(Id id){
		this.id=id;
	}
	this(string name){
		this(Id.intern(name));
	}
	override Identifier copyImpl(CopyArgs args){
		Identifier r;
		static if(language==silq) bool keeps=keepsMeaning&&!args.preserveSemantic&&!args.isBound(meaning);
		else enum keeps=false;
		bool resetName(){
			if(!meaning||!meaning.name||!meaning.name.name.length) return false;
			if(args.preserveSemantic) return false;
			if(args.preserveMeanings&&!args.isBound(meaning)) return false; // (a bound meaning is looked up again by name)
			if(keeps) return false;
			return true;
		}
		if(resetName())
			r=new Identifier(meaning.name.id); // TODO: this is a hack
		else r=new Identifier(id);
		if(args.preserveSemantic){
			r.meaning=meaning;
			r.scope_=scope_;
			static if(language==silq){
				r.outerWanted=outerWanted;
				r.classical=classical;
				r.keepsMeaning=keepsMeaning; // (for the copies of the copy, e.g., of the type arguments that the analysis of an iteration of a loop copies, see `ast.looplowering.restoreShadowedMeanings`)
			}
			r.opaqueTypeVariable=opaqueTypeVariable;
			if(args.mapDecl){
				auto oldmeaning=r.meaning;
				r.meaning=args.mapDecl(r.meaning);
				// a template use may deliberately display an id different
				// from its meaning's name; preserve that relationship
				if(r.meaning&&r.meaning.name&&oldmeaning&&oldmeaning.name&&(id==oldmeaning.name.id||id==oldmeaning.getId)){
					static if(language==silq) r.id=id==oldmeaning.getId?r.meaning.getId:r.meaning.name.id; // (a renamed use stays renamed, which the type of a function binds by the renamed names of its parameters, see `ProductTy.freeVarsImpl`)
					else r.id=r.meaning.name.id;
				}
			}
			if(args.mapScope) r.scope_=args.mapScope(r.scope_);
		}else{
			if(args.preserveMeanings&&!args.isBound(meaning)||keeps){
				r.meaning=meaning;
				r.scope_=scope_; // TODO: make unnecessary
				r.opaqueTypeVariable=opaqueTypeVariable;
			}
			static if(language==silq){
				r.keepsMeaning=keeps;
				if(!r.meaning) r.copiedMeaning=meaning?meaning:copiedMeaning;
			}
			static if(language==silq){
				r.outerWanted=outerWanted;
				r.classical=classical;
			}
		}
		if(args.rename){
			if(meaning && args.rename.decl.canonicalSource is meaning.canonicalSource){
				r.id=args.rename.nid;
			}
		}
		r.moved=moved;
		static if(language==silq) r.copied=copied;
		static if(language==silq) r.loopArgument=loopArgument;
		r.isTemporary=isTemporary;
		return r;
	}
	bool isTemporary=false; // introduced by the compiler for an intermediate value
	static if(language==silq) bool copied=false; // (a use that copies the variable, also for the inverse, see `ast.reverse.CopiedReads`)
	static if(language==silq) bool loopArgument=false; // (moved to the function of a loop of `--remove-loops`: the analysis of the loop checked its accesses of the components that the conditions around it read, see `Scope.consume`)
	static if(language==silq) bool componentCapture=false; // (the aggregate of a component that a closure accesses while other components of it are being replaced: the closure captures it, see `ast.semantic_.captureComponentAggregate`)
	static if(language==silq) Declaration copiedMeaning; // (of the analyzed identifier of which this one is a copy without the meaning, see `copyImpl`, e.g., for the copies that the lowerings of loops analyze, which keep it where the name denotes another variable there, see `ast.looplowering.restoreShadowedMeanings`)
	static if(language==silq) bool keepsMeaning=false; // (the copies of the identifier keep its meaning, e.g., of one whose meaning `ast.looplowering.restoreShadowedMeanings` restored, also in the copies for the analyses of the function of the loop again)
	static if(language==silq) bool typeCopy=false; // (of a copy of an analyzed type that the analysis adds to the code, e.g., the length of `x:𝔹^n` for `x.length`: not a mention of the variable by the code, see `Scope.checkCaptureRedefinition`; its copies do not keep it, as they are analyzed again)
	override string toString(){
		if(!numPrintedBlocks) if(auto initializer=temporaryInitializer()) return _brk(initializer);
		static if(language==silq) return _brk((moved?"move(":"")~(classical?"!":"")~name~(moved?")":""));
		else return _brk(name);
	}
	@property string displayName(){ // (for messages: without the `move` around it, e.g., `t` for the variable in `move(t)`)
		if(auto initializer=temporaryInitializer()) return initializer;
		static if(language==silq) return (classical?"!":"")~name;
		else return name;
	}
	string temporaryInitializer(){
		static if(language==silq) if(auto component=componentName(id)) return component;
		auto vd=meaning?cast(VarDecl)meaning.canonicalSource:null;
		if(!vd||!vd.isTemporary||!vd.initializer) return null;
		if(cast(Identifier)vd.initializer) return vd.initializer.toString();
		string rep=vd.initializer.loc.rep;
		if(!cast(TupleExp)vd.initializer) for(;;){ // (without the parentheses around it, e.g., `r[0]` for the argument in `f(r[0])`)
			ptrdiff_t depth=0;
			if(rep.length<3||rep[0]!='('||rep.countUntil!((dchar c){ depth+=c=='('?1:c==')'?-1:0; return !depth; })!=rep.walkLength-1) break;
			import std.string:strip;
			rep=rep[1..$-1].strip;
		}
		return rep.length?rep:vd.initializer.toString();
	}
	override @property string kind(){return "identifier";}

	override int freeVarsImpl(scope int delegate(Identifier) dg){
		return dg(this);
	}
	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){
		return dg(this);
	}
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		if(id !in subst) return this;
		if(tt&&tt.localRoot&&meaning&&meaning.scope_&&meaning.scope_.isNestedIn(tt.localRoot)&&!cast(FunctionDef)meaning) return this;
		assert(constLookup || implicitDup || type&&type.isClassical(), format("consume in eval() expression: %s", this)); // (a classical value can be consumed by each use)
		auto result=subst[id];
		assert(result.isSemCompleted());
		static if(language==silq){
			if(classical) {
				return result.eval().getClassical();
			}
		}
		if(constLookup!=result.constLookup && !type.isClassical() || implicitDup && !result.implicitDup){
			Expression.CopyArgs cargs={preserveSemantic: true};
			result=result.copy(cargs); // TODO: avoid multiple copies in same substitute call?
			if(constLookup != result.constLookup&& !type.isClassical()) result.setConstLookup(constLookup);
			if(implicitDup) result.implicitDup=true;
		}
		assert(constLookup == result.constLookup || type.isClassical(), "bad setConstLookup");
		return result;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		rhs=rhs.eval(); // (the value of the variable, also from a stated type, see `unify`)
		if(id !in subst) return this==rhs||(meet?isSubtype(this,rhs):isSubtype(rhs,this))||sameValue(rhs); // (also another version of the same variable, e.g., a split)
		if(subst[id].witness&&type&&hasKnownValueType(rhs)&&!isSubtype(rhs.type,type)) return false; // (e.g., not `a+k` for `b:!𝔹` in `b+n` for `(a+k)+l`, which has other solutions, see `BinaryExp.unifySum`)
		if(this==rhs){
			if(subst[id].bound(meet)&&subst[id].bound(meet)!=this) return false;
			subst[id].add(this,meet);
			return true;
		}
		if(subst[id].bound(meet)==this) return false;
		static if(language==silq){
			if(isType(this)&&isType(rhs))
				if(rhs.isClassical<classical) return false;
		}
		void addSubst(Expression r){
			if(isType(r)){
				if(type==qtypeTy){
					if(auto q=r.getQuantum())
						r=q;
				}else if(type==ctypeTy){
					if(auto c=r.getClassical())
						r=c;
				}
			}
			auto ur=UnificationResult(r,meet);
			if(classical){
				if(isType(r)){
					if(auto q=r.getQuantum())
						ur.relax(q,meet);
					if(auto c=r.getClassical())
						ur.relax(c,meet);
				}
			}
			subst[id].add(ur);
		}
		if(subst[id].bound(meet)){
			if(!subst[id].bound(meet).unify(rhs,subst,meet)) return false;
			EqualityContext here; // (the bound and `rhs` are at the same point, see `UnificationResult.relax`)
			if((isType(subst[id].bound(meet))||isQNumeric(subst[id].bound(meet)))&&(isType(rhs)||isQNumeric(rhs)))
				if(auto cmb=combineTypes(subst[id].bound(meet),rhs,meet,&here)){ // TODO: good?
					addSubst(cmb);
				}
			return true;
		}
		if(rhs.hasFreeVar(id)) return false; // TODO: fixpoint types
		addSubst(rhs);
		return true;
	}
	private bool sameValue(Expression rhs){ // (classical integers that the type system considers equal, e.g., through known values, see `knownValuesEqual`)
		return hasKnownValueType(this)&&hasKnownValueType(rhs)&&isEqual(this,rhs,null);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		if(auto r=cast(Identifier)rhs){
			if(meaning&&r.meaning&&(ctx.isBound(meaning)||ctx.isBound(r.meaning)||meaning.canonicalSource is r.meaning.canonicalSource)){
				// at least one of the identifiers is bound within the
				// expressions currently being compared (or the meanings
				// descend from a common canonical source): they are equal
				// iff their meanings are paired up (alpha-equivalence)
				if(!ctx.lookup(meaning,r.meaning)) return false;
				if(ctx.isBound(meaning)||ctx.isBound(r.meaning)) return true; // (the types of bound variables are determined by their definitions, e.g., more precisely in a substituted copy that is analyzed again)
				if(ctx.byName&&meaning.getId!=r.meaning.getId) return false;
				static if(language==silq) if(conditionalTypes&&classical==r.classical&&isType(this)&&isType(r)) return true; // (a type variable whose kinds can differ where they are known, see `withKnownKinds`)
				return isEqual(valueType,r.valueType,&ctx);
			}
			if(id==r.id && isClassical(this)==isClassical(r) && meaning==r.meaning) {
				if(meaning) {
					assert(isEqual(type,r.type,&ctx));
					return true;
				}
				return isEqual(type,r.type,&ctx);
			}
		}
		return false;
	}
	override bool isSubtypeImpl(Expression rhs,EqualityContext* ctx){
		if(auto r=cast(Identifier)rhs){
			if(ctx&&meaning&&r.meaning&&(ctx.isBound(meaning)||ctx.isBound(r.meaning)))
				return ctx.lookup(meaning,r.meaning);
			if(id==r.id && (isClassical(this)||!isClassical(r)) && meaning==r.meaning)
				return true;
		}
		return false;
	}
	override Expression combineTypesImpl(Expression rhs, bool meet, EqualityContext* here){
		if(auto r=cast(Identifier)rhs){
			if(id==r.id && meaning==r.meaning){
				if(!isClassical(this)^meet) return this;
				if(!isClassical(r)^meet) return rhs;
				return this;
			}
		}
		return null;
	}
	override Expression getClassical(){
		assert(isSemEvaluated());
		static if(language==silq){
			if(auto r=super.getClassical()) return r;
			assert(isType(this)||isQNumeric(this));
			if(classical) return this;
			if(!meaning) return varTy(id,ctypeTy,true);
			auto r=new Identifier(id);
			r.classical=true;
			r.type=getClassicalTy(type);
			r.meaning=meaning;
			r.scope_=scope_;
			r.constLookup=constLookup;
			r.implicitDup=implicitDup;
			r.setSemEvaluated();
			return r;
		}else return this;
	}
	override Expression getQuantum(){
		assert(isSemEvaluated());
		static if(language==silq){
			if(!isType(this)&&!isQNumeric(this)) return null; // (error recovery, e.g., a type variable `w` that a later definition makes a value, `w:=X(w)`)
			if(isQuantum(this)) return this;
			if(meaning){
				import ast.semantic_:typeForDecl;
				auto prev=typeForDecl(meaning);
				if(isQuantumTy(prev)){
					auto r=new Identifier(id);
					r.classical=false;
					r.meaning=meaning;
					r.scope_=scope_;
					r.constLookup=constLookup;
					r.implicitDup=implicitDup;
					r.type=r.typeFromMeaning;
					assert(isQuantumTy(r.type));
					r.setSemEvaluated();
					return r;
				}
			}
			return null;
		}else return null;
	}
	override bool mayBeClassical(){
		return isType(this); // could be substituted with unit type
	}
	override bool mayBeQuantum(){
		return isType(this); // could be substituted with unit type
	}

	final Expression typeFromMeaning(Declaration meaning){
		if(!meaning) return null;
		import ast.semantic_:typeForDecl;
		import ast.semantic_:rescope;
		auto r=typeForDecl(meaning);
		if((isType(r)||isQNumeric(r))&&classical) return getClassicalTy(r);
		if(!conditionalTypes||!r||!scope_) return r;
		r=rescope(r,scope_);
		return type&&type==r?withKindsOf(r,type):r; // (a use that has a type keeps its kinds, as its scope can have the facts of later statements by now, see `withKnownKinds`)
	}
	final Expression typeFromMeaning(){
		return typeFromMeaning(meaning);
	}
	final @property Expression valueType(){ // (without the view of the length of an array, which does not change the value, see `ast.semantic_.arrayLengthView`)
		if(meaning&&cast(VectorTy)type) if(auto t=typeFromMeaning) if(cast(ArrayTy)t) return t;
		return type;
	}

	override Annotation getAnnotation(){ return pure_; }

	static if(language==silq) override ITupleTy isTupleTy(){
		auto v=unfoldTypeVariable(this);
		return v !is this?v.isTupleTy():null;
	}
	override Expression evalImpl(){
		if(auto init=getInitializer()) {
			return init;
		}
		return this;
	}
	override bool isConstant(){
		if(auto init=getInitializer())
			return init.isConstant();
		if(auto fd=cast(FunctionDef)meaning){
			if(!fd.isNested){
				assert(!fd.capturedDecls);
				return true;
			}
		}
		if(auto dd=cast(DatDecl)meaning){
			if(!dd.isNested){
				assert(!dd.capturedDecls);
				return true;
			}
		}
		return super.isConstant();
	}
	override bool isTotal(){
		if(auto init=getInitializer())
			return init.isTotal();
		return true;
	}
	Expression getInitializer(){ // (the value of a top-level variable or of a local of a quantum numeric type, which its uses stand for; a local type variable keeps its value, see `typeVariableValue`)
		auto init=definitionValue(false);
		return init&&classical?init.getClassical():init;
	}
	Expression typeVariableValue(){ // (the value of a local type variable, e.g., `𝔹^n` for `t` after `t:=𝔹^n`: the variable keeps it at run time, the analysis looks through it, see `unfoldTypeVariables`)
		if(opaqueTypeVariable) return null;
		auto r=definitionValue(true);
		import ast.semantic_:rescope;
		return conditionalTypes&&r&&scope_?rescope(r,scope_):r; // (the facts where it is used decide its conditions, e.g., `!ℕ` for `T` in the branch of `if x` after `T:=if x then !ℕ else 𝟙;`)
	}
	private Expression definitionValue(bool typeVariable){
		if(byRef) return null; // TODO: why is this suddenly needed?
		return .definitionValue(meaning,typeVariable);
	}
	// semantic information:
	override void setConstLookup(bool constLookup){
		if(this.constLookup==constLookup) return;
		implicitDup=true;
		this.constLookup=false;
	}
	bool consumedDuringBorrow=false;
	bool lazyCapture=false;
	bool typeofSuppressedCapture=false;
	bool erroneousUse=false; // (in the argument of an erroneous call: consumption is not reported again)
	static if(language==silq){
		bool outerWanted=true; // (use user friendly type of result of adapted reverse result)
		bool classical=false;
	}
	else enum classical=false;
	bool opaqueTypeVariable=false; // (a use of a local type variable whose value mentions a version that is no longer available, e.g., `t` after `t:=𝔹^n; n+=1;`, see `typeVariableValue`)
	Id id; // (after the flags, which fill the end of `Expression`: an `Identifier` fits into the 128-byte size class of the GC)
	Declaration meaning;
	Scope scope_;
	Identifier[] recaptures;
}

class PlaceholderExp: Expression{
	Identifier ident;
	this(Identifier ident){ this.ident = ident; }
	override PlaceholderExp copyImpl(CopyArgs args){
		return new PlaceholderExp(ident.copy(args));
	}
	override string toString(){ return _brk("?"); }
	override @property string kind(){ return "placeholder"; }

	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
}

class WildcardExp: Expression{
	this(){}
	override WildcardExp copyImpl(CopyArgs args){
		return new WildcardExp();
	}
	override string toString(){ return _brk("_"); }
	override @property string kind(){ return "wildcard"; }

	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }
}

class TypeofExp: Expression{
	Expression e;
	this(Expression e){ this.e=e; }
	override TypeofExp copyImpl(CopyArgs args){
		return new TypeofExp(e.copy(args));
	}
	override string toString(){ return _brk("typeof("~e.toString~")"); }
	override @property string kind(){ return "typeof"; }

	override Expression evalImpl(){ return this; }
	mixin VariableFree;
	override int freeVarsImpl(scope int delegate(Identifier) dg){ return e.freeVarsImpl(dg); } // (the type depends on the variables of the operand, e.g., `n` for `typeof(vector(n,0:𝔹))` in the type of a parameter of a lambda, which the transformations of loops see as a read of `n`)
	override int componentsImpl(scope int delegate(Expression) dg){ return dg(e); }
}

abstract class AUnaryExp: Expression{
	Expression e;
	this(Expression next){e = next;}
}

class UnaryExp(TokenType op): AUnaryExp{
	this(Expression next){ super(next); }
	override UnaryExp!op copyImpl(CopyArgs args){
		return new UnaryExp!op(e.copy(args));
	}
	override @property int rprec(){ return nbp; } // prefix operator: operand parsed with min binding power nbp
	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){
		import std.uni;
		enum oc=TokChars!op;
		auto inner=e.toStringImpl(nbp,cr);
		static if(oc[$-1].isAlpha) inner=" "~inner;
		else if(inner.length&&inner[0]==oc[$-1]) inner="("~inner~")";
		return _brk(oc~inner,cl,cr);
	}
	static if(op==Tok!"&"){
		override @property string kind(){
			return "address";
		}
		//override UnaryExp!(Tok!"&") isAddressExp(){return this;}
	}
	override bool isConstant(){ return e.isConstant(); }
	override bool isTotal(){ return e.isTotal(); }

	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(e);
	}
	override UnaryExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		if(ne is e) return this;
		auto r=mk!UnaryExp(loc,ne);
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto ue=cast(typeof(this))rhs;
		if(!ue) return false;
		return e.unify(ue.e,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto ue=cast(UnaryExp!op)rhs;
		return ue&&isEqual(e,ue.e,&ctx);
	}

	override Annotation getAnnotation(){ return e.getAnnotation(); }

	override Expression evalImpl(){
		auto ne=e.eval();
		if(isNumericTy(type)) {
			static if(op==Tok!"-"){
				if(auto v=ne.asIntegerConstant()){
					return LiteralExp.makeInteger(-v.get());
				}
			}else static if(op==Tok!"+"){
				if(auto v=ne.asIntegerConstant()){
					return LiteralExp.makeInteger(v.get());
				}
			}else static if(op==Tok!"¬"){
				if(type.isClassical()) if(auto v=ne.asIntegerConstant()){
					return LiteralExp.makeBoolean(v.get()==0);
				}
			}
		}
		if(ne is e) return this;
		return new UnaryExp!op(ne);
	}
}
class PostfixExp(TokenType op): Expression{
	Expression e;
	this(Expression next){e = next;}
	override PostfixExp!op copyImpl(CopyArgs args){
		return new PostfixExp!op(e.copy(args));
	}
	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){return _brk(e.toStringImpl(cl,lbp!op)~TokChars!op,cl,cr);}

	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(e);
	}
	override PostfixExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		if(ne is e) return this;
		auto r=mk!PostfixExp(loc,ne);
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto pe=cast(PostfixExp)rhs;
		if(!pe) return false;
		return e.unify(pe.e,subst,meet);
	}

	override Expression evalImpl(){
		auto ne=e.eval();
		if(ne is e) return this;
		return new PostfixExp!op(ne);
	}
}

class IndexExp: Expression{ //e[a]
	Expression e;
	Expression a;
	bool isArraySyntax=false; // e[] vs e[()]
	static if(language==silq) bool isClassical_=false;
	else enum isClassical_=true;
	static if(language==silq) bool moved=false; // (by `move`, which consumes it rather than `dup`ing it, see `moveSemantic`)
	static if(language==silq) Expression throughSlices; // (the component that an access through slices accesses, as the analysis compares them: that access, within the bounds of whose slices it is, e.g., `x[0..2][i]` for `x[0+i]`, see `ast.semantic_.componentThroughSlices`)
	static if(language==silq){
		ComponentCaptureDecl componentCapture; // (a closure whose context holds it reads the value of this lookup from it instead of from the aggregate, or the component `componentIndex` of it, see `ast.semantic_.captureComponent`)
		Expression componentIndex;
	}
	this(Expression exp, Expression arg){e=exp; a=arg;}
	override IndexExp copyImpl(CopyArgs args){
		auto r=new IndexExp(e.copy(args),a.copy(args));
		r.isArraySyntax=isArraySyntax;
		static if(language==silq) r.isClassical_=isClassical_;
		static if(language==silq) r.moved=moved;
		static if(language==silq) r.throughSlices=throughSlices;
		static if(language==silq) if(componentCapture){ r.componentCapture=componentCapture; r.componentIndex=componentIndex?componentIndex.copy(args):null; }
		return r;
	}
	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){
		static if(language==silq) return _brk((isClassical_?"!":"")~e.toStringImpl(cl,lbp!(Tok!"["))~a.tupleToString(true),cl,cr);
		else return _brk(e.toStringImpl(cl,lbp!(Tok!"["))~a.tupleToString(true),cl,cr);
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(e)) return r;
		if(auto r=dg(a)) return r;
		return 0;
	}
	override IndexExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		auto na=a.substitute(subst,tt);
		if(ne is e&&na is a) return this;
		auto r=new IndexExp(ne,na);
		r.isArraySyntax=isArraySyntax;
		static if(language==silq) r.isClassical_=isClassical_;
		static if(language==silq) r.moved=moved;
		r.loc=loc;
		if(type&&ne.type&&na.type){ // (the type of the components of the substituted aggregate, which can be a subtype, e.g., `(1,0)[i]` for a parameter `t:!ℕ^2`)
			import ast.semantic_:indexType;
			auto ty=type.substitute(subst,tt);
			if(auto nty=indexType(ne.type,na)){
				if(isClassical_) nty=nty.getClassical();
				if(nty&&nty.isSemEvaluated()&&nty!=ty&&isSubtype(nty,ty)) r.type=nty;
			}
		}
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto idx=cast(IndexExp)rhs;
		if(!idx) return false;
		// TODO: improve
		{
			Expression[] l,r;
			if(typeList(e,l)&&typeList(idx.e,r)&&l.length==r.length&&!cast(TupleExp)e!=!cast(TupleExp)idx.e)
				return iota(l.length).all!(i=>l[i].unify(r[i],subst,meet))&&a.unify(idx.a,subst,meet);
		}
		return e.unify(idx.e,subst,meet)&&a.unify(idx.a,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto idx=cast(IndexExp)rhs;
		if(!idx||isClassical_!=idx.isClassical_||!isEqual(a,idx.a,&ctx)) return false;
		{
			Expression[] l,r;
			if(typeList(e,l)&&typeList(idx.e,r)&&!cast(TupleExp)e!=!cast(TupleExp)idx.e)
				return l.length==r.length&&iota(l.length).all!(i=>isEqual(l[i],r[i],&ctx));
		}
		return isEqual(e,idx.e,&ctx);
	}
	private static bool typeList(Expression e,out Expression[] types){ // (the types of a tuple or vector of types, whose components are the same types, e.g., `(!ℕ,!ℚ[])[t]` and `[!ℕ,!ℚ[]][t]`, which can be the type of a component of an argument `(!ℕ,!ℚ[])` for a parameter `types:*[]`, whose value is `[!ℕ,!ℚ[]]`)
		if(auto tpl=cast(TupleExp)e) types=tpl.e;
		else if(auto vec=cast(VectorExp)e) types=vec.e;
		else return false;
		return types.all!isType;
	}
	override bool isSubtypeImpl(Expression rhs,EqualityContext* ctx){
		if(isEqual(this,rhs,ctx)) return true;
		// TODO: improve
		return false;
	}
	override Expression combineTypesImpl(Expression rhs, bool meet, EqualityContext* here){
		if(this == rhs) return this;
		// TODO: improve
		return null;
	}
	override Expression getClassical(){
		assert(isSemEvaluated());
		static if(language==silq){
			assert(isType(this), format("index not a type: %s", this));
			if(auto r=super.getClassical()) return r;
			auto r=new IndexExp(e,a);
			r.isClassical_=true;
			r.type=getClassicalTy(type);
			r.setSemEvaluated();
			return r;
		}else return this;
	}
	override Expression getQuantum(){
		assert(isSemEvaluated());
		static if(language==silq){
			assert(isType(this), format("index not a type: %s", this));
			// TODO
			return null;
		}else return null;
	}
	override bool mayBeClassical(){
		return super.mayBeClassical()||isType(this); // may evaluate to unit type
	}
	override bool mayBeQuantum(){
		return super.mayBeQuantum()||isType(this); // may evaluate to unit type
	}

	override Annotation getAnnotation(){ return min(e.getAnnotation(), a.getAnnotation()); }

	override Expression evalImpl(){
		auto ne=e.eval();
		auto na=a.eval();
		if(auto vfe=cast(VectorForExp)ne) if(auto r=vfe.elementAt(na)) return r.eval(); // (e.g., `τs[i]→σ` for `[τ→σ for τ in τs][i]`)
		Expression[] exprs;
		if(auto tpl=cast(TupleExp)ne) exprs=tpl.e;
		if(auto vec=cast(VectorExp)ne) exprs=vec.e;
		if(exprs.length){
			if(auto v=na.asIntegerConstant()){
				auto idx=v.get();
				if(0<=idx&&idx<exprs.length&&iota(exprs.length).all!(j=>j==idx||exprs[j].isTotal())){
					auto r=exprs[cast(size_t)idx].eval();
					static if(language==silq){
						if(isClassical_)
							r=r.getClassical();
					}
					if(!r.type||isSubtype(r.type,type)) return r; // (not a component of another empty type than the index, e.g., `v` of type `!⊥^2` for `(v,)[0]` of type `⊥`, see `SliceExp.evalImpl`)
				}
			}
		}
		if(ne is e && na is a) return this;
		auto r=new IndexExp(ne,na);
		r.isArraySyntax=isArraySyntax;
		static if(language==silq) r.isClassical_=isClassical_;
		if(ne.type&&ne.type!=e.type&&!isEmpty(ne.type)){ // (the type of a component of the evaluated aggregate, which can be a subtype of that of `e`, e.g., `!ℕ` for `(vector(1,2:!ℕ):!ℤ[])[0]`, whose annotation evaluates to the vector, as an analysis of the index would give it, see `ast.checker`)
			import ast.semantic_:indexType;
			if(auto ty=indexType(ne.type,na)){
				if(isClassical_) ty=getClassicalTy(ty);
				if(isSubtype(ty,type)) r.type=ty;
			}
		}
		return r;
	}

	override bool isTotal(){
		if(!e.isTotal()||!a.isTotal()||!e.type) return false;
		auto idx=a.asIntegerConstant();
		if(!idx) return false;
		if(auto vt=cast(VectorTy)e.type){
			auto len=vt.num.asIntegerConstant();
			return len&&0<=idx.get()&&idx.get()<len.get();
		}
		if(auto tt=cast(TupleTy)e.type) return 0<=idx.get()&&idx.get()<tt.length;
		return false;
	}
	override bool isConstant(){ return e.isConstant()&&a.isConstant()&&(isTotal()||language==silq&&isSemCompleted()&&!cast(IndexExp)eval()&&eval().isConstant()); } // (also a component of the value of a call of a simple value alias, e.g., `a()[1]` for `def a()⇒(1,2);`, see `CallExp.isConstant`)

	AAssignExp.Replacement[] replacements;
}

class SliceExp: Expression{
	Expression e;
	Expression l,r;
	static if(language==silq) bool moved=false; // (by `move`, see `moveSemantic`)
	static if(language==silq) Expression throughSlices; // (see `IndexExp.throughSlices`)
	static if(language==silq) ComponentCaptureDecl componentCapture; // (see `IndexExp.componentCapture`)
	this(Expression exp, Expression left,Expression right){e=exp; l=left; r=right; }
	override SliceExp copyImpl(CopyArgs args){
		auto res=new SliceExp(e.copy(args),l.copy(args),r.copy(args));
		static if(language==silq) res.moved=moved;
		static if(language==silq) res.throughSlices=throughSlices;
		static if(language==silq) res.componentCapture=componentCapture;
		return res;
	}
	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){
		return _brk(e.toStringImpl(cl,lbp!(Tok!"["))~'['~l.toString()~".."~r.toString()~']',cl,cr);
	}
	override Expression evalImpl(){
		auto ne=e.eval(), nl=l.eval(), nr=r.eval();
		Expression[] exprs;
		auto tpl=cast(TupleExp)ne, vec=cast(VectorExp)ne;
		if(tpl) exprs=tpl.e;
		if(vec) exprs=vec.e;
		if(tpl||vec){
			if(auto lv=nl.asIntegerConstant()){
				if(auto rv=nr.asIntegerConstant()){
					auto lid=lv.get(), rid=rv.get();
					if(cast(size_t)lid==0 && cast(size_t)rid==exprs.length && isSubtype(ne.type,type)) return ne; // (the evaluated operand, e.g., `[1]` for `([1,2]:!ℕ[])[0..1][0..1]`, whose operand `e` is the inner slice; otherwise, the components, e.g., `[0,2,1,3]` of type `!ℕ^4` for `([0,2,1,3]:!ℕ[])[0..4]`, as below)
					if(0<=lid&&lid<=rid&&rid<=exprs.length&&iota(exprs.length).all!(j=>lid<=j&&j<rid||exprs[j].isTotal())){
						auto rexprs=exprs[cast(size_t)lid..cast(size_t)rid];
						if(tpl){
							auto res=mk!TupleExp(loc,rexprs);
							return res;
						}
						if(vec){
							auto res=mk!VectorExp(loc,rexprs);
							return res;
						}
					}
				}
			}
		}
		if(ne is e && nl is l && nr is r) return this;
		return new SliceExp(ne,nl,nr);
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto x=dg(e)) return x;
		if(auto x=dg(l)) return x;
		if(auto x=dg(r)) return x;
		return 0;
	}
	override SliceExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		auto nl=l.substitute(subst,tt);
		auto nr=r.substitute(subst,tt);
		if(ne is e && nl is l && nr is r) return this;
		auto res=mk!SliceExp(loc,ne,nl,nr);
		return res;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto sl=cast(SliceExp)rhs;
		if(!sl) return false;
		return e.unify(sl.e,subst,meet)&&l.unify(sl.l,subst,meet)&&r.unify(sl.r,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto sl=cast(SliceExp)rhs;
		if(!sl) return false;
		return isEqual(e,sl.e,&ctx) && isEqual(l,sl.l,&ctx) && isEqual(r,sl.r,&ctx);
	}

	override Annotation getAnnotation(){ return min(e.getAnnotation(), l.getAnnotation(), r.getAnnotation()); }

	AAssignExp.Replacement[] replacements; // (the promotion of the aggregate of a replaced slice, as for an index, see `ast.semantic_.promoteQuantumReadAggregates`)
}

string tupleToString(Expression e,bool isSquare){
	auto d=isSquare?"[]":"()";
	bool isTuple=!!cast(TupleExp)e;
	auto str=e.toString();
	if(isTuple||e.brackets){
		assert(str[0]=='(' && str[$-1]==')');
		str=str[1..$-1];
	}
	return d[0]~str~d[1];
}

class CallExp: Expression{
	Expression e;
	Expression arg;
	bool isSquare;
	static if(language==silq) bool isClassical_;
	else enum isClassical_=true;
	this(Expression exp, Expression arg, bool isSquare, bool isClassical_)in{
		assert(exp&&arg);
	}do{
		e=exp; this.arg=arg; this.isSquare=isSquare;
		static if(language==silq) this.isClassical_=isClassical_;
	}
	override CallExp copyImpl(CopyArgs args){
		static if(language==silq) bool reinfer=inferredArguments&&!args.preserveSemantic&&cast(CallExp)e&&(cast(CallExp)e).isSquare&&(args.reinferArguments&&args.reinferArguments((cast(CallExp)e).arg)||isDup()); // (always for `dup`, whose type only depends on its argument, e.g., for a copy of `r:=dup(m)` where `m` has another type)
		else enum reinfer=false;
		if((argumentsFirst||mergeWitnessArguments||reinfer)&&!args.preserveSemantic) if(auto sq=cast(CallExp)e) if(sq.isSquare){ // (the analysis of the copy infers the arguments again, after it opens the arguments, or with the witnesses of its own merges)
			auto r=new CallExp(sq.e.copy(args),arg.copy(args),isSquare,isClassical_);
			r.checkReverse=checkReverse;
			r.reversed=reversed;
			return r;
		}
		auto r=new CallExp(e.copy(args),arg.copy(args),isSquare,isClassical_);
		r.checkReverse=checkReverse;
		r.reversed=reversed;
		r.inferredArguments=inferredArguments; // (also where the copy keeps them: its copies can infer them again)
		if(args.preserveSemantic){
			r.argumentsFirst=argumentsFirst;
			r.mergeWitnessArguments=mergeWitnessArguments;
		}
		return r;
	}
	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){
		static if(language==silq) return _brk((isClassical_?"!":"")~e.toStringImpl(cl,lbp!(Tok!"("))~arg.tupleToString(isSquare),cl,cr);
		else return _brk(e.toStringImpl(cl,lbp!(Tok!"("))~arg.tupleToString(isSquare),cl,cr);
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(e)) return r;
		return dg(arg);
	}
	override CallExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		auto narg=arg.substitute(subst,tt);
		if(ne is e&&narg is arg) return this;
		auto r=mk!CallExp(loc,ne,narg,isSquare,isClassical_);
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto ce=cast(CallExp)rhs;
		if(!ce) return false;
		auto zmod1=isℤmodTy(this),zmod2=isℤmodTy(this); // TODO: generalize
		if(zmod1&&zmod2&&zmod1.isStar<=zmod2.isStar){
			return arg.unify(ce.arg,subst,meet);
		}
		return e.unify(ce.e,subst,meet)&&arg.unify(ce.arg,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto ce=cast(CallExp)rhs;
		if(!ce||isSquare!=ce.isSquare||isClassical_!=ce.isClassical_) return false;
		if(argumentsFirst||ce.argumentsFirst) return isEqual(arg,ce.arg,&ctx)&&isEqual(e,ce.e,&ctx); // (as the evaluation, see `argumentsFirst`: the function reads the witnesses that the arguments declare)
		return isEqual(e,ce.e,&ctx)&&isEqual(arg,ce.arg,&ctx);
	}
	override bool isSubtypeImpl(Expression rhs,EqualityContext* ctx){
		if(isEqual(this,rhs,ctx)) return true;
		if(auto rcall = cast(CallExp)rhs){
			if(!isClassical_ && rcall.isClassical_) return false;
			if(isType(this) && isType(rhs) && isSquare==rcall.isSquare){
				if(e.isEqual(rcall.e,ctx)){
					if(auto id=cast(Identifier)e){
						if(id.meaning){
							if(auto dat=cast(DatDecl)id.meaning){
								auto rid=cast(Identifier)rcall.e;
								assert(rid && rid.meaning == dat);
								bool check(Variance variance,Expression t1,Expression t2){
									final switch(variance){
										case Variance.invariant_: return t1.isEqual(t2,ctx);
										case Variance.covariant: return isSubtype(t1,t2,ctx);
										case Variance.contravariant: return isSubtype(t2,t1,ctx);
									}
								}
								if(!dat.isTuple){
									assert(dat.params.length==1);
									return check(dat.params[0].variance,arg,rcall.arg);
								}
								assert(dat.isTuple);
								auto tup=arg.isTupleTy(), rtup=rcall.arg.isTupleTy();
								if(tup && rtup && tup.length==dat.params.length && tup.length==rtup.length){ // TODO: assert this?
									return iota(tup.length).all!(i=>check(dat.params[i].variance,tup[i],rtup[i]));
								}
							}
						}
					}
				}
				auto zmod1=isℤmodTy(this),zmod2=isℤmodTy(rcall);
				if(zmod1&&zmod2&&zmod1.N==zmod2.N){
					return zmod1.isStar>=zmod2.isStar;
				}
			}
		}
		return super.isSubtypeImpl(rhs,ctx);
	}
	override Expression combineTypesImpl(Expression rhs, bool meet, EqualityContext* here){
		if(this == rhs) return this;
		if(auto rcall = cast(CallExp)rhs){
			if(isType(type) && isType(rhs) && isSquare==rcall.isSquare){
				if(e==rcall.e){
					if(arg==rcall.arg){
						if(isClassical_ && !rcall.isClassical_){
							return meet?this:rcall;
						}else{
							assert(rcall.isClassical_ && !isClassical_);
							return !meet?this:rcall;
						}
					}
					if(auto id=cast(Identifier)e){
						if(id.meaning){
							if(auto dat=cast(DatDecl)id.meaning){
								auto rid=cast(Identifier)rcall.e;
								assert(rid && rid.meaning == dat);
								Expression combine(Variance variance,Expression t1,Expression t2){
									final switch(variance){
										case Variance.invariant_: return t1==t2||here&&isEqual(t1,t2,here) ? t1 : null;
										case Variance.covariant: return combineTypes(t1,t2,meet,here);
										case Variance.contravariant: return combineTypes(t1,t2,!meet,here);
									}
								}
								import ast.semantic_: ExpSemContext, callSemantic; // TODO: get rid of this?
								if(!dat.isTuple){
									assert(dat.params.length==1);
									assert(arg != rcall.arg); // (checked at start of function)
									auto combined=combine(dat.params[0].variance,arg,rcall.arg);
									if(!combined) return null;
									return callSemantic(new CallExp(e,combined,isSquare,isClassical_), ExpSemContext.forType(null));
								}
								assert(dat.isTuple);
								auto tup=arg.isTupleTy(), rtup=rcall.arg.isTupleTy();
								if(tup && rtup && tup.length==dat.params.length && tup.length==rtup.length){ // TODO: assert this?
									auto combined=iota(tup.length).map!(i=>combine(dat.params[i].variance,tup[i],rtup[i])).array;
									if(combined.any!(x=>x is null)) return null;
									auto rarg=new TupleExp(combined);
									return callSemantic(new CallExp(e,rarg,isSquare,isClassical_), ExpSemContext.forType(null));
								}
							}
						}
					}
				}
				auto zmod1=isℤmodTy(this),zmod2=isℤmodTy(rcall);
				if(zmod1&&zmod2&&zmod1.isStar!=zmod2.isStar&&zmod1.N==zmod2.N){
					import ast.semantic_:getℤmodTy,preludeTyScope;
					return getℤmodTy(zmod1.N,false,zmod1.isClassical&&zmod2.isClassical,loc,preludeTyScope(this));
				}
			}
		}
		return super.combineTypesImpl(rhs,meet,here);
	}
	override Expression getClassical(){
		assert(isSemEvaluated());
		static if(language==silq){
			assert(isType(this)||isQNumeric(this), format("call not a type: %s", this));
			if(auto r=super.getClassical()) return r;
			auto r=new CallExp(e,arg,isSquare,true);
			r.type=getClassicalTy(type);
			r.setSemEvaluated();
			return r;
		}else return this;
	}
	override Expression getQuantum(){
		assert(isSemEvaluated());
		static if(language==silq){
			assert(isType(this)||isQNumeric(this), format("call not a type: %s", this));
			if(isFixedIntTy(this)||isℤmodTy(this)){ // TODO: generalize
				auto r=new CallExp(e,arg,isSquare,false);
				r.type=qtypeTy;
				r.setSemEvaluated();
				return r;
			}
			return null;
		}else return null;
	}
	override bool mayBeClassical(){
		return super.mayBeClassical()||isType(this)&&!isFixedIntTy(this)&&!isℤmodTy(this); // may evaluate to unit type
	}
	override bool mayBeQuantum(){
		return super.mayBeQuantum()||isType(this)&&!isFixedIntTy(this)&&!isℤmodTy(this); // may evaluate to unit type
	}

	override bool isTotal(){
		// TODO: get rid of special-casing
		if(!isSemCompleted()) return false;
		static if(language==psi) if(isPure()) if(auto id=cast(Identifier)e) if(auto fd=cast(FunctionDef)id.meaning){
			// Check a nonrecursive alias before substitution. Otherwise an
			// unused argument could fail, or repeated parameters could make
			// the totality check expand a nested call exponentially.
			FunctionDef[] chain;
			if(auto body_=valueAliasBody(fd,1,chain)) return arg.isTotal()&&body_.isTotal();
		}
		auto r=isSemEvaluated()?this:this.eval();
		return !!isFixedIntTy(r);
	}

	override Annotation getAnnotation(){
		auto fty=cast(FunTy)e.type;
		if(!fty) return Annotation.none;
		return min(e.getAnnotation(),fty.annotation,arg.getAnnotation());
	}

	final private Expression isDup(){
		import ast.semantic_:isPreludeSymbol;
		static if(language==silq) {
			if(isSquare || isClassical_) return null;
			auto ce2=cast(CallExp)e;
			if(!ce2) return null;
			if(!ce2.isSquare || ce2.isClassical_) return null;
			auto id=cast(Identifier)ce2.e;
			if(!id) return null;
			if(isPreludeSymbol(id)!="dup") return null;
			return arg;
		} else {
			return null;
		}
	}

	override bool isConstant(){
		if(type.isClassical()) {
			if(auto e = isDup()) {
				return e.isConstant();
			}
		}
		if(isSemEvaluated){
			import ast.type:isFixedIntTy;
			if(auto ft=isFixedIntTy(this))
				return ft.bits.isConstant();
			import ast.type:isℤmodTy;
			if(auto zmt=isℤmodTy(this))
				return zmt.N.isConstant();
		}
		import ast.consteval:exactBuiltinCall;
		if(exactBuiltinCall(this)) return true; // (e.g., `ceil(log₂(5))`, see `evalImpl`)
		if(isSemCompleted()) if(auto u=unfoldValueAlias()) if(u.isSemCompleted()&&u.eval().isConstant()) return true; // (a call of a simple value alias with a constant value, e.g., `f(1)` for `def f(x:!ℕ)⇒x+1;`, see `evalImpl`)
		return super.isConstant();
	}

	override Expression evalImpl(){
		import ast.consteval:exactBuiltinCall;
		if(auto v=exactBuiltinCall(this)){ // (a built-in function with an integer result of arguments that are known exactly)
			auto lit=makeIntConstant(v.get,type);
			lit.loc=loc;
			return lit;
		}
		auto ne=e.eval(), narg=arg.eval();
		CallExp r;
		if(ne is e && narg is arg) r=this;
		else r=new CallExp(ne,narg,isSquare,isClassical_);
		if(auto u=r.unfoldTypeAlias()) return u;
		if(auto u=r.unfoldValueAlias()) if(u.type&&isSubtype(u.type,type)) return u;
		// TODO: partially evaluate arbitrary functions
		if(type.isClassical() || constLookup) {
			if(auto sub=r.isDup()) if(isSubtype(sub.type,type)) return sub.eval(); // TODO: ok?
		}
		return r;
	}
	private Expression unfoldTypeAlias(){ // (the type that the call stands for if it calls a simple parameterized type alias, e.g., `⋃[tag:!ℕ]. [!ℕ,!ℚ[]][tag]` for `sum[!ℕ,!ℚ[]]` after `def sum[types:*[]]⇒⋃[tag:!ℕ]. types[tag];`, see `typeAliasBody`)
		auto id=cast(Identifier)e;
		auto fd=id?cast(FunctionDef)id.meaning:null;
		if(!fd||fd.isSquare!=isSquare||!arg.isTotal()) return null; // (the type can mention a parameter more than once, or not at all)
		static if(language==psi) if(fd.annotation<deterministic||!arg.isDeterministic()) return null;
		auto body_=typeAliasBody(fd);
		if(!body_) return null;
		MapSX!(Id,Expression) subst;
		if(fd.isTuple){
			auto targ=cast(TupleExp)arg;
			if(!targ||targ.length!=fd.params.length) return null;
			foreach(i,p;fd.params) subst[p.getId]=targ.e[i];
		}else subst[fd.params[0].getId]=arg;
		auto r=body_.substitute(subst);
		return isClassical_?r.getClassical():r;
	}
	private Expression unfoldValueAlias(){ // (the value that the call stands for if it applies a simple value alias to all of its arguments, e.g., `i₍₀₎` for `tag[τs][i₍₀₎](x)` after `def tag[τs:*[]][i:!ℕ](const x:τs[i])⇒i;`, see `valueAliasBody`)
		CallExp[] calls; // (innermost first)
		Expression f=this;
		for(auto ce=cast(CallExp)f;ce;ce=cast(CallExp)f){ calls=ce~calls; f=ce.e; }
		auto id=cast(Identifier)f;
		auto fd=id?cast(FunctionDef)id.meaning:null;
		if(!fd) return null;
		FunctionDef[] chain;
		auto body_=valueAliasBody(fd,calls.length,chain);
		if(!body_) return null;
		MapSX!(Id,Expression) subst;
		bool partial=false;
		foreach(k,g;chain){
			auto call=calls[k];
			if(g.isSquare!=call.isSquare) return null;
			// A PSI call evaluates each argument once. Substitution can
			// discard or duplicate it, so it must be pure and total.
			static if(language==psi) if(g.annotation<deterministic||!call.arg.isDeterministic()||!call.arg.isTotal()) return null;
			Expression[] args=[call.arg];
			if(g.isTuple){
				auto targ=cast(TupleExp)call.arg;
				if(!targ||targ.length!=g.params.length) return null;
				args=targ.e;
			}
			foreach(i,p;g.params){
				if(p.getId in subst) return null; // (a parameter that shadows another one)
				static if(language==silq) if(!args[i].isTotal()){ // (the value can mention a parameter more than once, or not at all: with an argument that may abort, only if it evaluates the parameter, so that it aborts where the call does, e.g., `2·(n sub k)` for `twice(n sub k)` after `def twice(x:!ℕ)⇒2*x;`)
					if(!strictValue(body_)||!mentions(body_,p)) return null;
					partial=true;
				}
				subst[p.getId]=args[i];
			}
		}
		if(partial){ // (it aborts at the call, as the evaluation of the value combines its parts at the location of their root, e.g., `n sub k` in `2·(n sub k)`)
			Expression.CopyArgs cargs={preserveSemantic: true};
			auto value=body_.copy(cargs);
			foreach(x;value.subexpressions) x.loc=loc;
			return value.substitute(subst);
		}
		return body_.substitute(subst);
	}
	// semantic information
	bool checkReverse=true; // (calls to reverse in the frontend implementation of reverse are more liberal)
	bool reversed=false; // (the reversal of a call, whose argument has the type of a result of the function: the inferred square-bracket arguments exist, e.g., `n₍₀₎ sub 1` for `n` in `n+1` and `n₍₀₎`)
	Declaration newFunctionVar=null; // `once` → `spent` replacement
	bool argumentsFirst=false; // (the inferred square-bracket arguments of the function read the witnesses of opened arguments, see `ast.semantic_.openOperand`: the arguments are evaluated before the function)
	bool mergeWitnessArguments=false; // (the inferred square-bracket arguments mention witnesses of merges, which the merges of a copy may not declare, e.g., in the function of a lowered loop: the copy infers them again)
	bool inferredArguments=false; // (the square-bracket arguments of the function are inferred from the types of the arguments, which copies infer again where they analyze the call with other types of the arguments, see `CopyArgs.reinferArguments`, e.g., the definitions of the body of a `do`-`while` loop that its lowering computes again after the loop from values that the loop returns, see `ast.looplowering.liftedExitDefinitions`)
}

private Declaration[] mentionedDeclarations(Expression e){ // (by `e` or by the types of its subexpressions, which the substitution of parameters in `e` evaluates as well, e.g., `f` in `g(n-1).length+2` for `def g(const n:!ℕ):(!𝔹^f(n))[]`, see `Expression.substitute`)
	Declaration[] r;
	void add(Expression e){
		foreach(x;e.freeVars) if(x.meaning&&!r.canFind!((a,b)=>a is b)(x.meaning)) r~=x.meaning;
	}
	add(e);
	foreach(x;e.subexpressions) if(x.type) add(x.type);
	return r;
}
Expression typeAliasBody(FunctionDef fd){ // (the type that a call of `fd` stands for, with its parameters, if `fd` is a simple parameterized type alias: its classical parameters determine the type that its body returns, it captures nothing, and the unfolding of the aliases that the type mentions terminates; otherwise `null`)
	static FunctionDef[] mentioned(Expression e){ // (the functions that `e` mentions, also through the values of top-level variables, e.g., `foo` for `__afoo()` after `__afoo:=foo;`, as for `valueAliasBody`)
		FunctionDef[] r;
		Declaration[] seen;
		void rec(Expression e){
			foreach(d;mentionedDeclarations(e)){
				if(seen.canFind!((a,b)=>a is b)(d)) continue;
				seen~=d;
				if(auto g=cast(FunctionDef)d) r~=g;
				else if(auto vd=cast(VarDecl)d) if(vd.isToplevelDeclaration()&&vd.initializer&&vd.initializer.isSemCompleted()) rec(vd.initializer);
			}
		}
		rec(e);
		return r;
	}
	static bool recursive(FunctionDef fd,FunctionDef[] path){
		if(path.canFind!((a,b)=>a is b)(fd)) return true;
		auto body_=typeAliasCandidate(fd);
		if(!body_) return false;
		foreach(g;mentioned(body_)) if(recursive(g,path~fd)) return true;
		return false;
	}
	auto body_=typeAliasCandidate(fd);
	if(!body_) return null;
	foreach(g;mentioned(body_)) if(recursive(g,[fd])) return null;
	return body_;
}
private Expression typeAliasCandidate(FunctionDef fd){ // (the type that the body of `fd` returns, if its classical parameters determine it and it captures nothing, see `typeAliasBody`)
	if(!fd.body_||fd.body_.s.length!=1||fd.capturedDecls.length||fd.isSemError()||!fd.body_.isSemCompleted()) return null;
	if(!fd.params.all!(p=>p.vtype&&p.vtype.isClassical())) return null;
	auto ret=cast(ReturnExp)fd.body_.s[0];
	if(!ret||!ret.e||!ret.e.isSemCompleted()||ret.e.isSemError()||!isType(ret.e)||!ret.e.isDeterministic()) return null; // (e.g., not `uint[1+measure(q) as !ℕ]`)
	return ret.e;
}

Expression valueAliasBody(FunctionDef fd,size_t calls,out FunctionDef[] chain){ // (the value that `calls` nested calls of `fd` and of the functions that their results are, `chain`, stand for, with the parameters of those functions, if `fd` is a simple value alias: the parameters determine the deterministic classical integer that the last body returns, the others return the next function, and the unfolding of the aliases that the value mentions terminates, as `fd` is not on a cycle of them; otherwise `null`, e.g., for a partial application)
	auto body_=valueAliasCandidate(fd,chain);
	if(!body_||chain.length!=calls) return null;
	Declaration[] seen;
	bool reaches(Expression e){ // (an alias that `e` mentions, or the value of a top-level variable that it mentions, e.g., `__alog₂` after `__alog₂:=log₂;`, evaluates to a value that mentions `fd`, see `typeAliasCandidate`)
		foreach(d;mentionedDeclarations(e)){
			if(d is fd) return true;
			if(seen.canFind!((a,b)=>a is b)(d)) continue;
			seen~=d;
			if(auto g=cast(FunctionDef)d){
				FunctionDef[] gchain;
				if(auto gb=typeAliasCandidate(g)) if(reaches(gb)) return true;
				if(auto gb=valueAliasCandidate(g,gchain)) if(reaches(gb)) return true;
			}else if(auto vd=cast(VarDecl)d){
				if(vd.isToplevelDeclaration()&&vd.initializer&&vd.initializer.isSemCompleted()&&reaches(vd.initializer)) return true;
			}
		}
		return false;
	}
	if(reaches(body_)) return null;
	return body_;
}
private bool strictValue(Expression e){ // (evaluating `e` evaluates all of its subexpressions: not, e.g., `x≠0&&y`, `if c then x else y` or `[f(i) for i in 0..n]`, see `unfoldValueAlias`)
	foreach(x;e.subexpressions) if(cast(IteExp)x||cast(OrElseExp)x||cast(AndThenExp)x||cast(VectorForExp)x) return false;
	return true;
}
private bool mentions(Expression e,Parameter p){
	foreach(x;e.freeVars) if(x.meaning&&x.meaning.canonicalSource is p) return true;
	return false;
}
private bool aliasValueType(Expression type){ // (a classical integer, or a tuple of such values, e.g., `!ℕ×!ℕ×!ℕ^2` for `(1,2,(3,4))`, see `valueAliasCandidate`; not an array, whose value could be a large table that the types would repeat)
	if(!type||!type.isClassical()) return false;
	if(auto tt=cast(TupleTy)type) return tt.runs.all!(run=>aliasValueType(run.type));
	if(auto vt=cast(VectorTy)type) return aliasValueType(vt.next);
	auto nt=isNumericTy(type);
	return nt!=NumericType.none&&nt<=NumericType.ℤt;
}
private Expression valueAliasCandidate(FunctionDef fd,ref FunctionDef[] chain){ // (the value that the body of `fd` returns through the bodies of the functions that it and they return, `chain`, if it is a deterministic classical integer, or a tuple of such values, that only their parameters determine, e.g., through the lengths of arrays, see `valueAliasBody`)
	for(;;){
		if(!fd.body_||fd.body_.s.length!=1||fd.isSemError()||!fd.body_.isSemCompleted()) return null;
		auto ret=cast(ReturnExp)fd.body_.s[0];
		if(!ret||!ret.e||!ret.e.isSemCompleted()||ret.e.isSemError()) return null;
		chain~=fd;
		if(auto le=cast(LambdaExp)ret.e){
			if(!le.fd) return null;
			fd=le.fd; // (a curried function, e.g., `def tag[τs:*[]][i:!ℕ](const x:τs[i])⇒i;`)
			continue;
		}
		auto body_=ret.e;
		static if(language==psi) body_=withoutForwarding(body_);
		if(!aliasValueType(body_.type)||!body_.isDeterministic()||hasBinders(body_)) return null;
		foreach(x;body_.freeVars){
			if(!x.meaning) return null;
			static if(language==silq) if(!x.constLookup&&!x.implicitDup&&!(x.type&&x.type.isClassical())) return null; // (not a value that consumes a quantum argument, e.g., `g(q)` for `q:𝔹` with `def g(q:𝔹)qfree:!ℕ`: the substitution of the parameters cannot move the arguments, see `Identifier.substituteImpl`)
			if(auto p=cast(Parameter)x.meaning.canonicalSource) if(chain.any!(g=>g.params.any!(q=>q is p))) continue; // (also a version of a parameter, e.g., of one that is not `const`)
			if(!x.meaning.isToplevelDeclaration()) return null; // (not a captured variable)
		}
		return body_;
	}
}

abstract class ABinaryExp: Expression{
	Expression e1,e2;
	this(Expression left, Expression right){e1=left; e2=right;}
	override bool isConstant(){
		return e1.isConstant() && e2.isConstant();
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(e1)) return r;
		if(auto r=dg(e2)) return r;
		return 0;
	}
	override Annotation getAnnotation(){
		return min(e1.getAnnotation(), e2.getAnnotation());
	}
}

abstract class ALogicExp: ABinaryExp{
	this(Expression left,Expression right){super(left,right);}

	// semantic information
	BlockScope blscope_;
	BlockScope forgetScope;
}

abstract class AAssignExp: ABinaryExp{
	this(Expression left,Expression right){super(left,right);}

	// semantic information
	static struct Replacement{
		Declaration previous;
		Declaration new_;
	}
	Replacement[] replacements;
}

Expression[] summands(Expression e){ // (e.g., `a`, `b` and `c` for `(a+b)+c`)
	if(auto ae=cast(AddExp)e) return summands(ae.e1)~summands(ae.e2);
	return [e];
}
private Expression[] distributed(Expression e){ // (e.g., `2·a` and `2·b` for `2·(a+b)`)
	auto me=cast(MulExp)e;
	if(!me) return [e];
	auto first=!!cast(AddExp)me.e1;
	auto parts=summands(first?me.e1:me.e2),factor=first?me.e2:me.e1;
	if(parts.length==1) return [e];
	Expression[] r;
	foreach(x;parts){
		auto y=new MulExp(factor,x);
		y.loc=e.loc;
		y.type=e.type;
		y.setSemCompleted();
		r~=y.eval();
	}
	return r;
}
private Expression sum(Expression[] summands,ℤ constant,Expression type,Location loc){ // (see `summands`)
	if(constant!=0||!summands.length){
		auto c=LiteralExp.makeInteger(constant);
		c.loc=loc;
		summands~=c;
	}
	auto r=summands[0];
	foreach(x;summands[1..$]){
		auto next=new AddExp(r,x);
		next.loc=loc;
		next.type=type;
		next.setSemCompleted();
		r=next.eval();
	}
	return r;
}
private ℤ coefficient(Expression e,out Expression base){ // (e.g., `2` and `k` for `2·k`, or `1` and `k` for `k`)
	base=e;
	if(auto me=cast(MulExp)e) if(auto c=me.e1.asIntegerConstant(true)) if(c.get>0){
		base=me.e2;
		return c.get;
	}
	return ℤ(1);
}
private Expression product(ℤ factor,Expression e){
	if(factor==1) return e;
	auto r=new MulExp(LiteralExp.makeInteger(factor),e);
	r.loc=e.loc;
	r.type=e.type;
	r.setSemCompleted();
	return r.eval();
}
private Expression quotient(Expression e,Expression factor){ // (`q` where `e` has the form `factor·q`, e.g., `2·k` for `4·k` and `2`, or `null`)
	if(isEqual(e,factor,null)) return LiteralExp.makeInteger(1);
	static foreach(op;[Tok!"+",Tok!"-",Tok!"sub"]) if(auto be=cast(BinaryExp!op)e){ // (e.g., `m sub 1` for `(2·m) sub 2` and `2`)
		auto q1=quotient(be.e1,factor),q2=q1?quotient(be.e2,factor):null;
		if(!q2) return null;
		auto r=new BinaryExp!op(q1,q2);
		r.loc=be.loc;
		r.type=be.type;
		r.setSemCompleted();
		return r.eval();
	}
	if(auto n=e.asIntegerConstant(true)) if(auto d=factor.asIntegerConstant(true)) return d.get!=0&&n.get%d.get==0?LiteralExp.makeInteger(n.get/d.get):null;
	auto me=cast(MulExp)e;
	if(!me) return null;
	if(isEqual(me.e1,factor,null)) return me.e2;
	if(isEqual(me.e2,factor,null)) return me.e1;
	auto c=me.e1.asIntegerConstant(true),d=factor.asIntegerConstant(true);
	return c&&d&&d.get!=0&&c.get%d.get==0?product(c.get/d.get,me.e2):null;
}
private Expression logarithm(Expression e,ℤ base)in{ // (the natural number `x` where `e` has the form `base^x`, e.g., `10` for `1024` and `2`, `k+1` for `2·2^k` and `2`, or `k` for `2^(2·k)` and `4`, or `null`)
	assert(base>1);
}do{
	import ast.type:ℕt;
	if(auto c=e.asIntegerConstant(true)){
		ℤ n=c.get,x=0;
		if(n<1) return null;
		for(;n%base==0;n/=base) x+=1;
		return n==1?LiteralExp.makeInteger(x):null;
	}
	if(auto me=cast(MulExp)e){
		auto x1=logarithm(me.e1,base),x2=x1?logarithm(me.e2,base):null;
		if(!x2) return null;
		ℤ constant=0;
		Expression[] rest;
		foreach(x;[x1,x2]) foreach(y;summands(x)){
			if(auto c=y.asIntegerConstant(true)) constant+=c.get;
			else rest~=y;
		}
		return sum(rest,constant,ℕt(true),e.loc);
	}
	auto pe=cast(PowExp)e;
	if(!pe||!pe.e2.type||!isSubtype(pe.e2.type,ℕt(true))) return null;
	if(auto x=logarithm(pe.e1,base)){
		if(auto c=x.asIntegerConstant(true)) return c.get==0?x:product(c.get,pe.e2);
		auto r=new MulExp(x,pe.e2);
		r.loc=e.loc;
		r.type=ℕt(true);
		r.setSemCompleted();
		return r.eval();
	}
	if(auto c=pe.e1.asIntegerConstant(true)) if(c.get>1) if(auto x=logarithm(LiteralExp.makeInteger(base),c.get)) return quotient(pe.e2,x);
	return null;
}
private Expression root(ℤ n,ℤ degree){ // (as a literal, or `null`)
	auto r=integerRoot(n,degree);
	return r<0?null:LiteralExp.makeInteger(r);
}
ℤ integerRoot(ℤ n,ℤ degree){ // (the natural number whose power with the exponent `degree` is `n`, or `-1`)
	if(n<0||degree<1) return ℤ(-1);
	ℤ low=0,high=n+1; // (`low^degree<=n` and `high^degree>n`)
	bool exceeds(ℤ x){
		if(x<=1) return x>n;
		ℤ power=1;
		for(ℤ i=0;i<degree;i+=1) if((power*=x)>n) return true;
		return false;
	}
	while(high-low>1){
		auto middle=(low+high)/2;
		if(exceeds(middle)) high=middle;
		else low=middle;
	}
	if(low>1){
		ℤ power=1;
		for(ℤ i=0;i<degree;i+=1) power*=low;
		if(power!=n) return ℤ(-1);
	}else if(low!=n) return ℤ(-1);
	return low;
}
private bool isUndetermined(Expression e,ref MapSX!(Id,Expression.UnificationResult) subst,size_t variables=1){ // (`e` mentions `variables` or more of the variables that the unification has not determined yet)
	import ast.type:freeIdentifiers;
	Id[] ids;
	foreach(id;e.freeIdentifiers) if(auto p=subst.getPtr(id.id)) if(!p.lowerBound&&!p.upperBound&&!ids.canFind(id.id)) ids~=id.id;
	return ids.length>=variables;
}
bool hasUndeterminedSum(Expression type,ref MapSX!(Id,Expression.UnificationResult) subst){ // (a sum, a product or a power of variables that other types can determine, which the unification matches first, e.g., `𝔹^(m+n)` in `𝔹^(m+n) × 𝔹^n`)
	return type.subexpressions.any!(x=>(cast(AddExp)x||cast(MulExp)x||cast(PowExp)x)&&isUndetermined(x,subst,2));
}
private bool isLogicToken(TokenType op){ return op==Tok!"&&"||op==Tok!"||"; }
template BinaryExpParent(TokenType op)if(isLogicToken(op)){ alias BinaryExpParent = ALogicExp; }
private bool isAssignToken(TokenType op){ return TokenTypeToString(op).endsWith("←"); }
template BinaryExpParent(TokenType op)if(isAssignToken(op)){ alias BinaryExpParent = AAssignExp; }
template BinaryExpParent(TokenType op)if(!isAssignToken(op)&&!isLogicToken(op)){ alias BinaryExpParent = ABinaryExp; }
class BinaryExp(TokenType op): BinaryExpParent!op{
	mixin PrecedenceToString;
	override @property int lprec(){ return lbp!op; }
	override @property int rprec(){ return rbp!op; }
	static if(op==Tok!":="){
		Declaration toplevel;
	}
	static if(op==Tok!":="||op==Tok!"←"){
		VarDecl[] witnesses; // (of the bound variables of the unions that the value is in, which the definition or the assignment opens, see `openUnions`)
		Expression[] opened; // (the unions, the inner ones with the witnesses of the outer ones, and the member)
		Id[] witnessNames; // (of the definition that this one is a copy of, which its analysis reuses, so that the copies of the analyzed code that mention them refer to its own, e.g., `size[n₍₁₎+1](x)` in a lowered loop)
		bool openedArray; // (the definition that this one is a copy of opened an array, see `ast.semantic_.openedAsArray`)
		Expression openedUnion; // (or this union, see `ast.semantic_.openedAsUnion`)
		static if(op==Tok!":=") bool[] carriedWitnesses; // (the witnesses of `witnessNames` that are variables of the program that a lowered loop carries, not `const` temporaries)
	}
	static if(op==Tok!":=") bool decay; // (a decay, see `ast.semantic_.decayTypeMentions`)
	static if(op==Tok!":=") Expression assignee; // (of an assignment to a component whose value this definition computes first, e.g., `v[0]` for `v[0]=v[0][1..v[0].length]`, see `ast.semantic_.weakenUpdated`)
	static if(op==Tok!":=") Id decayOf; // (of a decay: the variable whose update it is for, whose value before the update its witness is, see `ast.semantic_.decayDependents`)
	static if(op==Tok!":=") bool exitOpening; // (it opens an array after a loop whose exit facts mention its length, see `ast.semantic_.openExitArrays`: the fact that the witness is the length of the array relates the witness to those facts, see `ast.semantic_.relateOpening`)
	static if(language==silq) static if(op==Tok!":="||op==Tok!"←"){
		static if(op==Tok!":=") bool constLocal; // (it defines a `const` local variable of a `let` expression or of the transformation of a `with` statement, whose value the analysis wraps into `dup`, see `ast.semantic_.unwrapConstLocals`: a copy that is analyzed again defines a `const` variable again)
		static if(op==Tok!":=") bool statesLength; // (the analysis added it: the exact length of a vector to which a loop appends, see `ast.semantic_.keepLengths`)
		static if(op==Tok!":=") bool loopVariable; // (it defines the variable of a `for` loop from the parameter of the function of the loop of `--remove-loops`, see `ast.semantic_.loopVariableFact`)
		static if(op==Tok!":=") Id[] exitWitnesses; // (of the call of the function of a lowered `do`-`while` loop: the values of the loop that its result packs into unions, whose witnesses it declares under their names, see `ast.semantic_.bindExitWitnesses`)
		static if(op==Tok!":=") bool[] exitWitnessesCarried; // (the variables of `exitWitnesses` that the loop carries)
		static if(op==Tok!":=") Expression[] exitTypes; // (the types in the body of the loop of the components of the left-hand side that mention `exitWitnesses`)
		static if(op==Tok!"←") bool loopExit; // (of the values that the function of a lowered loop returns for the variables that it passes as `const`, whose new versions stand for those after the loop, see `ast.looplowering.linkLoweredVariables`)
	}
	static if(op==Tok!"→"){
		CaptureAnnotation captureAnnotation;
		Annotation annotation;
		bool isLifted;
		this(Expression left, Expression right,CaptureAnnotation captureAnnotation, Annotation annotation,bool isLifted){
			super(left,right); this.captureAnnotation=captureAnnotation; this.annotation=annotation; this.isLifted=isLifted;
		}
		override BinaryExp!op copyImpl(CopyArgs args){
			return new BinaryExp!op(e1.copy(args),e2.copy(args),captureAnnotation,annotation,isLifted);
		}
		override string toStringImpl(int cl,int cr){
			return _brk(e1.toStringImpl(cl,lbp!op) ~ " "~captureAnnotationToString(captureAnnotation)~TokChars!op~annotationToString(annotation)~" "~e2.toStringImpl(rbp!op,cr),cl,cr);
		}
	}else{
		this(Expression left, Expression right){super(left,right);}
		static if(op==Tok!"-") override Expression copyImpl(CopyArgs args){
			if(!args.preserveSemantic&&!args.preserveMeanings&&isSemEvaluated()&&type==ℕt(true)) return new NSubExp(e1.copy(args),e2.copy(args)); // (in a type, e.g., `𝔹^(n-1)` in the branch of `if n≠0` for the parameter of the function of a loop there, which does not know the facts that make the difference a natural number)
			return new BinaryExp!op(e1.copy(args),e2.copy(args));
		}
		else static if(language==silq&&op==Tok!"-←") override Expression copyImpl(CopyArgs args){
			bool natural(){ // (e.g., `k` after `k-=1` in `while k>0 { k-=1; … }`, also for a copy where the facts that show it are not known, e.g., in the reversal of the loop)
				if(replacements.length!=1) return false;
				auto vd=cast(VarDecl)replacements[0].new_;
				return vd&&vd.vtype&&vd.vtype==ℕt(true);
			}
			if(!args.preserveSemantic&&!args.preserveMeanings&&isSemCompleted()&&natural()) return new NSubAssignExp(e1.copy(args),e2.copy(args));
			return new BinaryExp!op(e1.copy(args),e2.copy(args));
		}
		else override BinaryExp!op copyImpl(CopyArgs args){
			auto r=new BinaryExp!op(e1.copy(args),e2.copy(args));
			static if(op==Tok!":="||op==Tok!"←"){
				r.witnessNames=witnesses.length?witnesses.map!(w=>w.getId).array:witnessNames;
				r.openedArray=witnesses.length?!!cast(ArrayTy)opened[witnesses.length-1]:openedArray;
				if(auto type=witnesses.length?cast(UnionTy)opened[0]:openedUnion) r.openedUnion=type.copy(args);
			}
			static if(language==silq) static if(op==Tok!":=") r.statesLength=statesLength;
			static if(language==silq) static if(op==Tok!":=") if(constLocal&&!args.preserveSemantic){ // (see `constLocal`)
				auto lhs=r.e1;
				if(auto tae=cast(TypeAnnotationExp)lhs) lhs=tae.e;
				if(cast(Identifier)lhs) if(auto ce=cast(CallExp)r.e2) if(!ce.isSquare){ // (not in a copy of a copy that is not analyzed yet, which defines a `const` variable already, e.g., of the body of a loop that a lowering copies again)
					auto f=ce.e;
					if(auto sq=cast(CallExp)f) if(sq.isSquare) f=sq.e;
					if(auto id=cast(Identifier)f) if(id.id==Id.s!"dup"){
						Expression constant(Expression x){ auto c=new UnaryExp!(Tok!"const")(x); c.loc=x.loc; return c; }
						r.e2=ce.arg;
						if(auto tae=cast(TypeAnnotationExp)r.e1) tae.e=constant(tae.e);
						else r.e1=constant(r.e1);
					}
				}
			}
			static if(op==Tok!":="){ r.decay=decay; r.decayOf=decayOf; r.exitOpening=exitOpening; }
			static if(language==silq) static if(op==Tok!":="){
				r.constLocal=constLocal;
				r.loopVariable=loopVariable;
				r.carriedWitnesses=carriedWitnesses;
				r.exitWitnesses=exitWitnesses;
				r.exitWitnessesCarried=exitWitnessesCarried;
				r.exitTypes=exitTypes;
			}
			static if(language==silq) static if(op==Tok!"←") r.loopExit=loopExit;
			return r;
		}
		override string toStringImpl(int cl,int cr){
			return _brk(e1.toStringImpl(cl,lbp!op) ~ " "~TokChars!op~" "~e2.toStringImpl(rbp!op,cr),cl,cr);
		}
	}
	override bool isTotal(){
		// Negative powers of zero and fractional powers of negative bases can fail.
		static if(language==psi&&op==Tok!"^")
			if(!e2.type||!isSubtype(e2.type,ℕt())&&!isPositive(e1,true)) return false;
		static if(op==Tok!"sub"||op==Tok!"sub←"){
			return false;
		}else{
			static if(op==Tok!"/"||op==Tok!"div"||op==Tok!"%"||op==Tok!"/←"||op==Tok!"div←"||op==Tok!"%←"){
				if(!isNonzero(e2, true))
					return false;
			}else static if(op!=Tok!":="&&op!=Tok!"←"&&op!=Tok!"="&&op!=Tok!"≠"&&op!=Tok!"<"&&op!=Tok!"≤"&&op!=Tok!">"&&op!=Tok!"≥"){
				if(isNumericTy(type) >= NumericType.ℝ){
					// floats can overflow and we disallow inf/nan
					// TODO: ℝ,ℂ not necessarily implemented using floats
					return false;
				}
			}
			return e1.isTotal()&&e2.isTotal();
		}
	}
	//override string toString(){return e1.toString() ~ " "~ e2.toString~TokChars!op;} // RPN
	static if(op==Tok!":="){
		override @property string kind(){ return "variable declaration"; }
		override void setSemError(){
			foreach(decl;&varDecls)
				if(decl) decl.setSemError();
			super.setSemError();
		}

		int varDecls(scope int delegate(VarDecl) dg){
			import ast.semantic_:unwrap;
			auto e1u=unwrap(e1);
			if(auto id=cast(Identifier)e1u){
				auto decl=cast(VarDecl)id.meaning;
				return dg(decl);
			}
			if(auto tpl1=cast(TupleExp)e1u){
				foreach(e;tpl1.e){
					auto id=cast(Identifier)e;
					if(!id) continue;
					auto decl=cast(VarDecl)id.meaning;
					if(auto r=dg(decl)) return r;
				}
				return 0;
			}
			if(auto ce=cast(CallExp)e1u){
				auto ft=cast(ProductTy)ce.e.type;
				if(!ft||ft.isSquare!=ce.isSquare)
					return 0;
				if(auto id=cast(Identifier)ce.arg){
					if(iota(ft.nargs).all!(i=>!ft.isConstForReverse[i])){
						auto decl=cast(VarDecl)id.meaning;
						return dg(decl);
					}
					return 0;
				}
				if(auto tpl=cast(TupleExp)ce.arg){
					if(!ft.isTuple||ft.nargs==tpl.length){
						auto movedIndices=iota(tpl.length).filter!(i=>!ft.isConstForReverse[ft.isTuple?i:0]);
						foreach(i;movedIndices){
							auto id=cast(Identifier)tpl.e[i];
							if(!id) continue;
							auto decl=cast(VarDecl)id.meaning;
							if(auto r=dg(decl)) return r;
						}
					}
					return 0;
				}
			}
			if(auto ce=cast(CatExp)e1u){
				if(auto id1=cast(Identifier)unwrap(ce.e1))
					if(auto r=dg(cast(VarDecl)id1.meaning))
					   return r;
				if(auto id2=cast(Identifier)unwrap(ce.e2))
					if(auto r=dg(cast(VarDecl)id2.meaning))
					   return r;
			}
			return 0;
		}
	}
	override BinaryExp!op substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne1=e1.substitute(subst,tt);
		auto ne2=e2.substitute(subst,tt);
		if(ne1 is e1&&ne2 is e2) return this;
		static if(op==Tok!"→"){
			auto r=new BinaryExp!op(ne1,ne2,captureAnnotation,annotation,isLifted);
		}else{
			auto r=new BinaryExp!op(ne1,ne2);
		}
		r.loc=loc;
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto be=cast(typeof(this))rhs;
		static if(util.among(op,Tok!"+",Tok!"-",Tok!"sub",Tok!"·",Tok!"^")){
			bool operands(Expression r1,Expression r2){ return attempt(subst,(ref nsubst)=>e1.unify(r1,nsubst,meet)&&e2.unify(r2,nsubst,meet)); }
			if(be&&operands(be.e1,be.e2)) return true;
		}else if(be) return e1.unify(be.e1,subst,meet)&&e2.unify(be.e2,subst,meet);
		static if(op==Tok!"·"){ // (e.g., `n` is `m sub 1` for `2·n` and `(2·m) sub 2`)
			import ast.type:freeIdentifiers;
			bool open(Expression e){ return e.freeIdentifiers.any!(x=>!!(x.id in subst)); }
			auto factor=open(e1)?e2:e1,rest=open(e1)?e1:e2;
			if(!open(factor)&&open(rest)) if(auto q=.quotient(rhs,factor)) return rest.unify(q,subst,meet);
			if(open(factor)&&isUndetermined(e1,subst)!=isUndetermined(e2,subst)){ // (e.g., `3` for `n` in `2^n·m` and `24` if `m` is `3`)
				auto first=isUndetermined(e1,subst);
				if(auto q=.quotient(rhs,known(first?e2:e1,subst))) if(attempt(subst,(ref nsubst)=>(first?e1:e2).unify(q,nsubst,meet))) return true;
			}
			if(isUndetermined(e1,subst)&&e1==e2&&unifyRoot(e1,ℤ(2),rhs,subst,meet)) return true;
		}
		static if(op==Tok!"^") if(unifyPower(rhs,subst,meet)) return true;
		static if(op==Tok!"+") return unifyArithmetic(rhs,subst,meet)||attempt(subst,(ref nsubst)=>unifySum(rhs,nsubst,meet))||attempt(subst,(ref nsubst)=>unifySum(rhs,nsubst,meet,true))||unifyLinear(rhs,subst,meet);
		else static if(op==Tok!"·") return unifyArithmetic(rhs,subst,meet)||unifyLinear(rhs,subst,meet);
		else static if(util.among(op,Tok!"-",Tok!"sub")){
			if(type==ℕt(true)&&rhs.type==ℕt(true)) if(auto se=cast(BinaryExp!(op==Tok!"-"?Tok!"sub":Tok!"-"))rhs) if(operands(se.e1,se.e2)) return true; // (the same number, see `ast.semantic_.naturalDifference`)
			if(unifyDifference(rhs,subst,meet)) return true;
		}
		static if(util.among(op,Tok!"-",Tok!"sub")) return unifyArithmetic(rhs,subst,meet);
		else return false;
	}
	static if(util.among(op,Tok!"-",Tok!"sub"))
	private bool unifyDifference(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){ // (of natural numbers, where the unification determines a variable that a known number is subtracted from, e.g., `n` is `k+1` for `n sub 1` and `k`)
		import ast.type:freeIdentifiers;
		auto id=cast(Identifier)e1;
		if(!id||id.id !in subst||type!=ℕt(true)||!rhs.type||!isSubtype(rhs.type,type)||!e2.type||!isSubtype(e2.type,type)) return false;
		if(e2.freeIdentifiers.any!(x=>!!(x.id in subst))) return false;
		auto sum=new BinaryExp!(Tok!"+")(rhs,e2);
		sum.loc=rhs.loc;
		sum.type=type;
		sum.setSemCompleted();
		return id.unify(sum.eval(),subst,meet);
	}
	static if(op==Tok!"·"||op==Tok!"^")
	private static bool unifyRoot(Expression base,ℤ degree,Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){ // (natural numbers, e.g., `3` for `n` in `n^2` and `9`)
		import ast.type:ℕt;
		auto n=rhs.asIntegerConstant(true);
		if(!n||!base.type||!isSubtype(base.type,ℕt(true))) return false;
		auto r=.root(n.get,degree);
		return r&&base.unify(r,subst,meet);
	}
	static if(op==Tok!"^")
	private bool unifyPower(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){ // (natural numbers, where the exponent for a known base or the base for a known exponent is unique, e.g., `10` for `n` in `2^n` and `1024`)
		import ast.type:ℕt;
		if(!e1.type||!isSubtype(e1.type,ℕt(true))||!e2.type||!isSubtype(e2.type,ℕt(true))||!rhs.type||!isSubtype(rhs.type,ℕt(true))) return false;
		if(auto base=known(e1,subst).asIntegerConstant(true)){
			if(base.get<2) return false;
			auto x=.logarithm(rhs,base.get);
			if(!x) x=imported!"ast.semantic_".exponentByArithmetic(rhs,base.get);
			return x&&e2.unify(x,subst,meet);
		}
		auto exponent=known(e2,subst).asIntegerConstant(true);
		return exponent&&unifyRoot(e1,exponent.get,rhs,subst,meet);
	}
	private static Expression known(Expression x,ref MapSX!(Id,UnificationResult) subst){ // (with the values of the variables that the unification has determined)
		import ast.type:freeIdentifiers;
		MapSX!(Id,Expression) values;
		foreach(id;x.freeIdentifiers) if(auto p=subst.getPtr(id.id)) if(p.lowerBound||p.upperBound) values[id.id]=p.lowerBound?p.lowerBound:p.upperBound;
		return values.length?x.substitute(values).eval():x;
	}
	static if(op==Tok!"+"||op==Tok!"·")
	private bool unifyLinear(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){ // (integers where the unification has not determined one of the variables yet, whose value follows from the laws of arithmetic, e.g., `k+1` for `m` in `(m+1)+m` and `2·k+3`, see `ast.semantic_.linearSolution`)
		import ast.type:freeIdentifiers,ℕt;
		import ast.semantic_:linearSolution,naturalValue;
		if(!hasKnownValueType(this)||!hasKnownValueType(rhs)) return false;
		Identifier variable=null;
		foreach(id;this.freeIdentifiers) if(isUndetermined(id,subst)){
			if(variable&&variable.id!=id.id||subst[id.id].sparing) return false; // (not in a join: the types of a loop that appends arrays would grow with each iteration of the analysis)
			variable=id;
		}
		if(!variable) return isEqual(known(this,subst),rhs,null);
		auto value=linearSolution(known(this,subst),variable.id,rhs);
		if(value&&variable.type&&isSubtype(variable.type,ℕt(true))) value=naturalValue(value,subst[variable.id].scope_,subst[variable.id].reversed);
		return value&&variable.type&&isSubtype(value.type,variable.type)&&variable.unify(value,subst,meet);
	}
	static if(op==Tok!"+")
	private bool unifySum(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet,bool zeros=false){ // (`zeros`: with `0` for the witnesses in products, e.g., for `k` in `(k+n)+2·k` and `a+2·b`, where `2·k` would match `2·b`; integers with the same summands where a variable that the unification has not determined yet is the sum of those that the others do not match, e.g., `a+b` for `c` in `n+c` and `(n+a)+b`, or `3` in `n+c` and `5` with `n=2`; of several such witnesses of unions, the one with the largest type is that sum and the others are `0`, or each boolean is one of the summands, see `hasUndeterminedSum`)
		import ast.type:freeIdentifiers;
		if(!type||!isSubtype(type,ℤt(true))||!rhs.type||!isSubtype(rhs.type,ℤt(true))) return false;
		ℤ constant=0;
		Expression[] rest;
		foreach(y;.summands(rhs)){
			if(auto c=y.asIntegerConstant(true)) constant+=c.get;
			else rest~=y;
		}
		bool cancel(Expression x){ // (the variables of `x` are determined)
			bool remove(Expression y){
				if(auto c=y.asIntegerConstant(true)){ constant-=c.get; return true; }
				Expression base,other;
				auto times=.coefficient(y,base);
				ptrdiff_t find(){ return rest.countUntil!((z){ Expression b; return .coefficient(z,b)>=times&&isEqual(base,b,null); }); }
				auto i=find();
				if(i<0){ // (e.g., `2·(a+b)` in `(c+2·a)+2·b`, or the other way around)
					auto parts=.distributed(y);
					if(parts.length>1){
						foreach(z;parts) if(!remove(z)) return false;
						return true;
					}
					auto all=rest.map!distributed.join;
					if(all.length==rest.length) return false;
					rest=all;
					i=find();
					if(i<0) return false;
				}
				auto left=.coefficient(rest[i],other)-times; // (e.g., `k` is left for `k` and `2·k`)
				rest=rest[0..i]~(left>0?[.product(left,other)]:[])~rest[i+1..$];
				return true;
			}
			foreach(y;.summands(known(x,subst))) if(!remove(y)) return false;
			return true;
		}
		static bool fits(Identifier id,Expression[] parts,ℤ part){ // (the sum of `parts` and `part` has the type of `id`, e.g., not `a+b` for `!𝔹`, where `a` and `b` are booleans)
			if(!id.type||part<0||!parts.all!(y=>y.type&&isSubtype(y.type,id.type))) return false;
			return !isSubtype(id.type,Bool(true))||parts.length+part<=1;
		}
		bool match(Expression x,bool constants){ // (`constants`: `x` can also match a part of the constant summands)
			if(auto me=cast(MulExp)x){ // (all multiples of the factor of a variable, e.g., `a+b` for `c` in `n+2·c` and `(n+2·a)+2·b`)
				auto first=isUndetermined(me.e1,subst);
				Expression variable=first?me.e1:me.e2,factor=first?me.e2:me.e1;
				auto id=cast(Identifier)variable;
				if(id&&!isUndetermined(factor,subst)){
					factor=known(factor,subst);
					Expression[] parts,others;
					foreach(y;rest) if(auto q=.quotient(y,factor)) parts~=q; else others~=y;
					ℤ part=0;
					if(constants) if(auto c=factor.asIntegerConstant(true)) if(c.get!=0&&constant%c.get==0) part=constant/c.get;
					if(parts.length||part!=0){
						if(!fits(id,parts,part)||!id.unify(.sum(parts,part,id.type,rhs.loc),subst,meet)) return false;
						rest=others;
						if(part!=0) constant=0;
						return true;
					}
				}
			}
			foreach(i,y;rest){
				if(!attempt(subst,(ref nsubst)=>x.unify(y,nsubst,meet,false))) continue;
				rest=rest[0..i]~rest[i+1..$];
				return true;
			}
			return false;
		}
		bool zero(Expression e){
			auto id=cast(Identifier)e;
			auto p=id?subst.getPtr(id.id):null;
			if(!p) return false;
			auto forced=!rest.length&&constant==0&&id.type&&isSubtype(id.type,ℕt(true)); // (natural numbers whose sum is `0`)
			return (p.witness&&!p.sparing||forced)&&id.unify(.sum([],ℤ(0),id.type,rhs.loc),subst,meet);
		}
		auto open=.summands(this);
		foreach(x;open) if(!isUndetermined(x,subst)&&!cancel(x)) return false;
		open=open.filter!(x=>isUndetermined(x,subst)).array;
		auto variables=open.any!(x=>!!cast(Identifier)x);
		if(zeros&&!open.any!(x=>!!cast(MulExp)x)) return false;
		foreach(x;open) if(!cast(Identifier)x){
			auto me=cast(MulExp)x; // (e.g., `2·a`)
			if(zeros&&me&&isUndetermined(me,subst)&&(zero(me.e1)||zero(me.e2))) continue;
			if(!isUndetermined(x,subst)?cancel(x):match(x,!variables)) continue;
			if(!me||!zero(me.e1)&&!zero(me.e2)) return false;
		}
		Identifier[] vars;
		foreach(x;open) if(auto id=cast(Identifier)x){
			if(!isUndetermined(id,subst)){ if(!cancel(id)) return false; }
			else if(vars.any!(v=>v.id==id.id)) return false;
			else vars~=id;
		}
		if(!vars.length) return !rest.length&&constant==0;
		bool witness(Identifier id){ return subst[id.id].witness; }
		bool sparing(Identifier id){ return subst[id.id].sparing; }
		static bool larger(Expression a,Expression b){ return a&&b&&!isSubtype(a,b)&&isSubtype(b,a); }
		size_t main=0; // (a variable that is not such a witness, or else the first one with the largest type)
		foreach(i,id;vars[1..$]) if(witness(vars[main])&&(!witness(id)||larger(id.type,vars[main].type))) main=i+1;
		if(!fits(vars[main],rest,constant)){
			if(!vars.all!(id=>witness(id)&&id.type&&isSubtype(id.type,Bool(true)))||!rest.all!(y=>y.type&&isSubtype(y.type,Bool(true)))||constant<0||rest.length+constant>vars.length) return false;
			if(rest.length+constant<vars.length&&vars.any!sparing) return false;
			foreach(i,id;vars){ // (e.g., `a` and `b` for the booleans `c` and `d` in `(n+c)+d` and `(n+a)+b`)
				auto part=i<rest.length||i-rest.length>=constant?0:1;
				if(!id.unify(.sum(i<rest.length?[rest[i]]:[],ℤ(part),id.type,rhs.loc),subst,meet)) return false;
			}
			return true;
		}
		foreach(i,id;vars) if(i!=main&&!zero(id)){ // (in a join, a boolean is one of the summands, e.g., `c` is `a` and `d` is `b+n` for `(k+c)+d` and `((k+a)+b)+n` with the booleans `a` and `c`: otherwise, the types of a loop that appends arrays would grow with each iteration of the analysis)
			auto j=sparing(id)&&larger(vars[main].type,id.type)?rest.countUntil!(y=>fits(id,[y],ℤ(0))):-1;
			if(j<0||!id.unify(rest[j],subst,meet)) return false;
			rest=rest[0..j]~rest[j+1..$];
		}
		return vars[main].unify(.sum(rest,constant,vars[main].type,rhs.loc),subst,meet);
	}


	static if(util.among(op,Tok!"+",Tok!"-",Tok!"sub",Tok!"·"))
	private bool unifyArithmetic(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		// `x op c` or `c op x` with constant `c` unifies with a constant `k` if `x` unifies with the unique solution
		if(!e1.type||!e2.type||!isNumericTy(e1.type)||!isNumericTy(e2.type)||!rhs.type||!isNumericTy(rhs.type)) return false;
		auto kv=rhs.asIntegerConstant(true);
		if(!kv) return false;
		auto c1=e1.asIntegerConstant(true), c2=e2.asIntegerConstant(true);
		if(!!c1==!!c2) return false;
		auto var=c1?e2:e1;
		ℤ c=c1?c1.get:c2.get, k=kv.get, target;
		static if(op==Tok!"+") target=k-c;
		else static if(op==Tok!"-"||op==Tok!"sub"){
			static if(op==Tok!"sub") if(k<0) return false;
			target=c1?c-k:k+c;
		}
		else static if(op==Tok!"·"){
			if(c==0||k%c!=0) return false;
			target=k/c;
		}
		if(target<0&&isSubtype(var.type,ℕt(true))) return false;
		auto lit=LiteralExp.makeInteger(target);
		lit.loc=rhs.loc;
		return var.unify(lit,subst,meet);
	}

	override Expression evalImpl(){
		import ast.consteval;

		auto ne1 = e1.eval(), ne2 = e2.eval();
		static if(op == Tok!"~"){
			auto ok1=false,ok2=false;
			Expression[] es1=[],es2=[];
			if(auto tpl1=cast(TupleExp)ne1){ ok1=true; es1=tpl1.e; } // (of the evaluated operands, e.g., `[2,2]` for `[2,2]:!ℕ[]`)
			if(auto vec1=cast(VectorExp)ne1){ ok1=true; es1=vec1.e; }
			if(auto tpl2=cast(TupleExp)ne2){ ok2=true; es2=tpl2.e; }
			if(auto vec2=cast(VectorExp)ne2){ ok2=true; es2=vec2.e; }
			if(ok1 && ok2){
				auto r=new TupleExp(es1 ~ es2);
				if(type&&!type.isTupleTy()&&r.e.all!(x=>!!x.type)) r.type=tupleTy(r.e.map!(x=>x.type).array); // (where the concatenation has the type of an array, e.g., `!ℕ[]` for `[0,3]~([1]:!ℕ[])`, the tuple of the components has its own type, as for `(0,3,1):!ℕ[]`, which evaluates to the tuple, see `TypeAnnotationExp.evalImpl`; the code generator reads a tuple by its type)
				return r;
			}
		} else static if(util.among(op, Tok!"+", Tok!"-", Tok!"sub", Tok!"·", Tok!"^", Tok!"=", Tok!"≠", Tok!"<", Tok!"≤", Tok!">", Tok!"≥", Tok!"div", Tok!"%", Tok!"&", Tok!"|", Tok!"⊕", Tok!"∧", Tok!"∨", Tok!"⊻", Tok!"&&", Tok!"||")){
			static if(util.among(op, Tok!"+", Tok!"-", Tok!"·", Tok!"=", Tok!"≠")) if(type && (isFixedIntTy(e1.type) || isFixedIntTy(e2.type))) {
				if(auto v1=classicalIntConstant(ne1)) if(auto v2=classicalIntConstant(ne2)){
					static if(op==Tok!"="||op==Tok!"≠"){
						if(isNumericTy(type)==NumericType.Bool&&type.isClassical()){
							auto r=LiteralExp.makeBoolean(op==Tok!"="?v1.get==v2.get:v1.get!=v2.get);
							r.type=type;
							return r;
						}
					}else{
						static if(op==Tok!"+") auto v=v1.get+v2.get;
						else static if(op==Tok!"-") auto v=v1.get-v2.get;
						else static if(op==Tok!"·") auto v=v1.get*v2.get;
						else static assert(0);
						if(isFixedIntTy(type)) if(auto w=fitToType(v,type))
							return makeIntConstant(w.get,type);
					}
				}
			}
			if(isNumericTy(e1.type) && isNumericTy(e2.type) && !isEmpty(type)) { // (e.g., the length `n sub 0`, whose type is `⊥` as an error gave the variable `n` of a branch that type, with the merged version of `n`)
				assert(isNumericTy(type));
				auto v1 = ne1.asIntegerConstant(), v2 = ne2.asIntegerConstant();
				Expression e = evalNumericBinop!op(loc, ne1, v1, ne2, v2);
				if(e) {
					assert(e.type);
					assert(isNumericTy(e.type)||isEmpty(e.type)); // (e.g., an operand evaluates to `x coerce ⊥`)
					if(!isSubtype(e.type, type)) {
						e = new TypeAnnotationExp(e, type, TypeAnnotationType.coercion);
						e.type = type;
						e.loc = loc;
						e.setSemCompleted();
						e = e.eval();
					}
					return e;
				}
			}
		}
		if(ne1 is e1 && ne2 is e2) return this;
		static if(op == Tok!"→") {
			return new BinaryExp!op(ne1, ne2, captureAnnotation, annotation, isLifted);
		} else static if(op == Tok!"~") {
			auto r = new BinaryExp!op(ne1, ne2);
			import ast.semantic_:concatType;
			auto rtype=concatType(unfoldTypeVariables(ne1.type),unfoldTypeVariables(ne2.type));
			if(rtype && isSubtype(rtype, type)) r.type = rtype; // (the type of the evaluated operands, which an analysis of the result gives, e.g., `!ℕ[]` for `[0]~a` from `([0]:!ℤ[])~a` with `a:!ℕ[]`: a coercion of it does not depend on whether it is analyzed again, see `TypeAnnotationExp.evalImpl`)
			return r;
		} else {
			return new BinaryExp!op(ne1, ne2);
		}
	}

	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		static if(language==silq&&(op==Tok!"-←"||op==Tok!"sub←")) // (a copy of `r-=1` can be `r sub=1`, see `copyImpl`, e.g., in the type `𝔹^(let{ r:=n+1; r-=1; } in r)` of a parameter of the function of a loop)
			auto be=cast(BinaryExp!(Tok!"-←"))rhs?cast(ABinaryExp)rhs:cast(BinaryExp!(Tok!"sub←"))rhs?cast(ABinaryExp)rhs:null;
		else auto be=cast(BinaryExp!op)rhs;
		return be && isEqual(e1,be.e1,&ctx)&&isEqual(e2,be.e2,&ctx);
	}
	// semantic information
	static if(op==Tok!":="){
		bool isSwap=false;
		AAssignExp.Replacement[] replacements;
	}
	static if(isAssignToken(op)&&op!=Tok!"←"){
		Expression operation;
	}
}

class FieldExp: Expression{
	Expression e;
	Identifier f;

	this(Expression e,Identifier f){ this.e=e; this.f=f; }

	override FieldExp copyImpl(CopyArgs args){
		return new FieldExp(e.copy(args),f.copy(args));
	}

	mixin PrecedenceToString;
	override string toStringImpl(int cl,int cr){
		return _brk(e.toStringImpl(cl,lbp!(Tok!"."))~"."~f.toString(),cl,cr);
	}

	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(e);
	}
	override FieldExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		if(ne is e) return this;
		auto r=mk!FieldExp(loc,ne,f);
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto fe=cast(FieldExp)rhs;
		if(!fe||f!=fe.f) return false;
		return e.unify(fe.e,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto fe=cast(FieldExp)rhs;
		if(!fe||!isEqual(f,fe.f,&ctx)) return false;
		return isEqual(e,fe.e,&ctx);
	}

	override Annotation getAnnotation(){
		return e.getAnnotation();
	}
	override bool isTotal(){
		return !f.meaning&&f.name=="length"&&e.isTotal();
	}
	override bool isConstant(){ // (the length of a constant aggregate, e.g., `a().length` for a simple value alias `a` of a tuple, see `CallExp.isConstant`)
		if(f.meaning||f.name!="length"||!isSemCompleted()||!e.isConstant()) return false;
		auto r=eval();
		return !cast(FieldExp)r&&r.isConstant(); // (not a length that the evaluation keeps, e.g., of `([0,1]:!ℕ[]) coerce !ℕ^2`, a coercion that can fail)
	}

	override Expression evalImpl(){
		auto ne = e.eval();
		if(!f.meaning && f.name == "length" && ne.isTotal()){
			if(auto vec=cast(VectorExp)ne) return LiteralExp.makeInteger(vec.e.length);
			if(auto tpl=cast(TupleExp)ne) return LiteralExp.makeInteger(tpl.e.length);
			if(auto vt=cast(VectorTy)ne.type){
				if(auto len=vt.num.asIntegerConstant())
					return LiteralExp.makeInteger(len.get);
				return vt.num; // (as `ast.semantic_.expressionSemanticImpl(FieldExp)`, e.g., `dup(a).length` is `n` for `a:!ℕ^n`)
			}
			if(auto tt=cast(TupleTy)ne.type) return LiteralExp.makeInteger(tt.length); // (e.g., `0` for `x.length` with `x:𝟙`)
		}
		if(!f.meaning&&f.name=="length") if(auto oe=cast(OpenExp)ne) if(auto vt=cast(VectorTy)oe.type) return vt.num; // (which mentions the witnesses)
		if(ne is e) return this;
		return new FieldExp(ne,f);
	}
}

class IteExp: Expression{
	Expression cond;
	CompoundExp then, othw;
	this(Expression cond, CompoundExp then, CompoundExp othw){
		this.cond=cond; this.then=then; this.othw=othw;
	}
	override IteExp copyImpl(CopyArgs args){
		auto r=new IteExp(cond.copy(args),then.copy(args),othw?othw.copy(args):null);
		if(args.preserveSemantic){
			r.condForget=condForget?condForget.copy(args):null;
			r.condKept=condKept;
			r.condKeptReads=condKeptReads;
		}
		r.mergeWitnessNames=mergeWitnessNames;
		r.mergeWitnessVars=mergeWitnessVars;
		r.neverTaken=neverTaken;
		r.filter=filter;
		return r;
	}
	bool filter=false; // (of a vector comprehension, see `VectorForExp.clauses`: its condition has to be classical)
	private @property bool isExpression(){ // (`if x then a else b`, not a statement)
		if(!isSemCompleted()||!type||isUnit(type)||isEmpty(type)) return false;
		return only(then,othw).all!(b=>b&&b.s.length==1&&!(b.blscope_&&(b.blscope_.forgottenVars.length||b.blscope_.forgottenVarsOnEntry.length)));
	}
	override @property int lprec(){ return isExpression?0:prInf; }
	override @property int rprec(){ return isExpression?0:prInf; }
	override string toString(){ return toStringImpl(prNone,prNone); }
	override string toStringImpl(int cl,int cr){
		if(isExpression) return _brk(text("if ",cond," then ",then.s[0]," else ",othw.s[0]),cl,cr);
		bool othwForgets=othw&&othw.blscope_&&(othw.blscope_.forgottenVars.length||othw.blscope_.forgottenVarsOnEntry.length);
		return _brk("if "~cond.toString() ~ " " ~ then.toString() ~ (othw&&othw.s.length||othwForgets?" else " ~ (!othwForgets&&othw.s.length==1&&cast(IteExp)othw.s[0]?othw.s[0].toString():othw.toString()):""));
	}
	override bool isCompound(){ return true; }

	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(cond)) return r;
		if(auto r=dg(then)) return r;
		if(othw) if(auto r=dg(othw)) return r;
		return 0;
	}
	override IteExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		import ast.substitute: ttTransitionIte;
		if(tt) return cast(IteExp)ttTransitionIte(this,subst,tt);
		auto ncond=cond.substitute(subst,tt);
		auto nthen=cast(CompoundExp)then.substitute(subst,tt);
		auto nothw=othw?cast(CompoundExp)othw.substitute(subst,tt):null;
		assert(!!nthen && !!nothw==!!othw);
		if(ncond is cond&&nthen is then&&nothw is othw) return this;
		auto r=mk!IteExp(loc,ncond,nthen,nothw);
		r.neverTaken=neverTaken;
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto ite=cast(IteExp)rhs;
		if(!conditionalType(this)) return ite&&unifyParts(ite,subst,meet);
		return ite&&attempt(subst,(ref MapSX!(Id,UnificationResult) subst)=>unifyParts(ite,subst,meet))||unifyBranches(rhs,subst,meet);
	}
	private bool unifyParts(IteExp ite,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return cond.unify(ite.cond,subst,meet)&&then.unify(ite.then,subst,meet)
			&&(!othw&&!ite.othw||othw&&ite.othw&&othw.unify(ite.othw,subst,meet));
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto ite=cast(IteExp)rhs;
		if(!ite||!isEqual(cond,ite.cond,&ctx)) return false;
		if(conditionalValue(this)&&conditionalValue(ite)) return only(true,false).all!(k=>isEqual(branchType(this,k),branchType(ite,k),&ctx)); // (also by the laws of arithmetic, e.g., for `if k≤n+m then n+m else k` and `if k≤m+n then m+n else k`)
		return isEqual(then,ite.then,&ctx)&&isEqual(othw,ite.othw,&ctx);
	}
	private bool unifyBranches(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){ // (a type for each value of the condition, or only the known one)
		import ast.semantic_:conditionValue;
		if(!conditionalType(this)) return false;
		auto v=conditionValue(cond);
		return only(true,false).all!(k=>v>=0&&v!=k||branchType(this,k).unify(underCondition(rhs,cond,k),subst,meet));
	}
	override Expression combineTypesImpl(Expression rhs,bool meet,EqualityContext* here){ // (for each value of the condition)
		import ast.type:combineTypes;
		if(!conditionalType(this)) return super.combineTypesImpl(rhs,meet,here);
		Expression[2] r;
		foreach(k,ref x;r){
			x=combineTypes(branchType(this,!!k),underCondition(rhs,cond,!!k),meet,here);
			if(!x) return null;
		}
		return conditionalTy(cond,r[1],r[0]);
	}
	override Expression getClassical(){
		static if(language==silq){
			assert((isType(this)||isQNumeric(this))&&cond.type&&cond.type.isClassical());
			if(auto r=super.getClassical()) return r;
			assert(then&&then.s.length==1);
			auto nthen=new CompoundExp([then.s[0].getClassical()]);
			nthen.type=then.s[0].type;
			nthen.setSemCompleted();
			assert(othw&&othw.s.length==1);
			auto nothw=new CompoundExp([othw.s[0].getClassical()]);
			nothw.type=othw.s[0].type;
			nothw.setSemCompleted();
			auto r=new IteExp(cond,nthen,nothw);
			r.neverTaken=neverTaken;
			r.type=getClassicalTy(type);
			r.setSemCompleted();
			return r.eval();
		}else return this;
	}
	override bool mayBeClassical(){
		if(!cond.type||!cond.type.isClassical()) return true; // TODO: what to do here?
		assert(then&&then.s.length==1);
		assert(othw&&othw.s.length==1);
		return then.s[0].mayBeClassical()||othw.s[0].mayBeClassical();
	}
	override bool mayBeQuantum(){
		if(!cond.type||!cond.type.isClassical()) return true; // TODO: what to do here?
		assert(then&&then.s.length==1);
		assert(othw&&othw.s.length==1);
		return then.s[0].mayBeQuantum()||othw.s[0].mayBeQuantum();
	}
	override Annotation getAnnotation(){
		return min(cond.getAnnotation(), then.getAnnotation(), othw?othw.getAnnotation():Annotation.max); // (without `else`: an erroneous if expression, whose missing `else` the analysis reported, see `ast.semantic_.expressionSemanticImpl(IteExp)`)
	}
	override Expression evalImpl(){
		auto ncond=cond.eval(),nthen=cast(CompoundExp)then.eval(),nothw=cast(CompoundExp)othw.eval();
		assert(nthen&&nothw); // TODO: check statically
		if(conditionalType(this)){ // (nested types that depend on the same condition, e.g., after a substitution)
			import ast.semantic_:unwrap;
			if(auto ne=cast(UNotExp)unwrap(ncond)){ // (`if x then b else a` for `if !x then a else b`)
				auto r=new IteExp(ne.e,nothw,nthen);
				r.loc=loc;
				r.type=type;
				r.setSemCompleted();
				return r.eval();
			}
			nthen=cast(CompoundExp)underCondition(nthen,ncond,true);
			nothw=cast(CompoundExp)underCondition(nothw,ncond,false);
			assert(nthen&&nothw);
		}
		if(ncond.type&&ncond.type.isClassical()){ // (constant folding)
			if(auto c=ncond.asIntegerConstant()){
				auto branch=c.get()!=0?nthen:nothw;
				if(branch.s.length==1&&branch.s[0].type&&isSubtype(branch.s[0].type,type))
					return branch.s[0];
			}
			if(nthen.s.length==1&&nothw.s.length==1&&nthen.s[0]==nothw.s[0]&&nthen.s[0].type&&isSubtype(nthen.s[0].type,type)&&ncond.isTotal()) // (e.g., `0` for `if k≤0 then 0 else k sub k`)
				return nthen.s[0];
		}
		if(ncond is cond && nthen is then && nothw is othw) return this;
		auto r=new IteExp(ncond,nthen,nothw);
		r.type=type;
		r.neverTaken=neverTaken;
		return r;
	}
	// semantic information
	override void setConstLookup(bool constLookup){
		then.setConstLookup(constLookup);
		othw.setConstLookup(constLookup);
		super.setConstLookup(constLookup);
	}
	Expression condForget=null; // manual re-derivation of the condition
	Declaration[2][] condKept; // (the variables that the condition reads whose values from before the branches `condForget` needs, as the branches change them, see `Scope.derivesConditionAgain`, with their versions that it mentions)
	Expression[] condKeptReads; // (the reads of components of such variables that it shares with the condition, whose values from before the branches it needs)
	MapSX!(Id,Expression) conditionalVariables; // (see `ast.semantic_.conditionalVariables`)
	byte neverTaken=-1; // (the branch that a literal condition never takes, as written: 1 for `then`, 2 for `othw`, 0 for neither or where that branch is empty; decided by the first analysis or before a transformation changes the branches, and kept by copies, also where a substitution makes the condition constant, see `ast.semantic_.decideNeverTaken`)
	bool opensArrays; // (the arrays that its branches define again are opened, see `ast.semantic_.openUpdatedVariable`)
	Id[] mergeWitnessNames; // (of the witnesses of its merge, which the analysis of a copy reuses, see `ast.scope_.Scope.mergeWitnesses`)
	Id[] mergeWitnessVars; // (the merged variables of those witnesses, by which a copy reuses them)
	static if(language==silq) Expression[] uncomputation; // (as `ForgetExp.uncomputation`, for variables that both branches forget, which the reversal recomputes before the reversed statement, see `ast.reverse.resolveForgets`)
}

class WithExp: Expression{
	CompoundExp trans;
	CompoundExp bdy;
	this(CompoundExp trans, CompoundExp bdy, bool isIndices=false){
		this.trans=trans;
		this.bdy=bdy;
		this.isIndices=isIndices;
	}
	override WithExp copyImpl(CopyArgs args){
		auto r=new WithExp(trans.copy(args),bdy.copy(args),isIndices);
		if(itrans&&(isIndices||args.preserveSemantic||hasLoweredLoop(trans))) r.itrans=itrans.copy(args); // (e.g., a function in a type is copied with its analyzed body; a copy of a lowered loop that is analyzed again is not reversed as the loop, see `CompoundExp.loweredFrom`)
		return r;
	}
	private static bool hasLoweredLoop(Expression e){ // (also nested in other statements, e.g., in a branch or in a nested `with` statement)
		static if(language==silq) foreach(x;e.subexpressions) if(auto ce=cast(CompoundExp)x) if(ce.lowersLoop) return true;
		return false;
	}
	override string toString(){ return _brk("with "~trans.toString()~" do "~bdy.toString()~(itrans?" /+"~itrans.toString()~"+/":"")); }
	override @property string kind(){ return "with"; }
	override bool isCompound(){ return true; }

	override Expression evalImpl(){ return this; }
	override Annotation getAnnotation(){
		if(!itrans) return Annotation.none;
		return min(trans.getAnnotation(),bdy.getAnnotation(),itrans.getAnnotation());
	}
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(trans)) return r;
		return dg(bdy);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){ // (e.g., within a function that is part of a type)
		auto r=cast(WithExp)rhs;
		return r&&isIndices==r.isIndices&&isEqual(trans,r.trans,&ctx)&&isEqual(bdy,r.bdy,&ctx);
	}
	// semantic information
	CompoundExp itrans; // inverse transform
	static if(language==silq) Expression[] uncomputation; // (as `ForgetExp.uncomputation`, for the variables of enclosing blocks that `itrans` forgets at their last uses, see `ast.reverse.outerForgets`)
	bool isIndices=false;
	AAssignExp.Replacement[] replacements;
	Declaration aggregate(bool old)in{
		assert(isIndices);
		assert(old?!!trans:!!itrans);
	}do{
		Declaration meaning;
		foreach(e;(old?trans:itrans).s){
			import ast.semantic_:unwrap,getIdFromComponent;
			auto de=cast(DefineExp)e;
			assert(!!de,text(this," ",e," ",typeid(e)));
			auto idx=unwrap(old?de.e2:de.e1);
			assert((cast(IndexExp)idx||cast(SliceExp)idx)&&idx.byRef);
			auto id=getIdFromComponent(idx);
			assert(id);
			if(!id.meaning) return null;
			if(!meaning) meaning=id.meaning;
			else assert(meaning.getId==id.meaning.getId); // TODO: meaning is id.meaning?
		}
		return meaning;
	}
}

class RepeatExp: Expression{
	Expression num;
	CompoundExp bdy;
	bool noSplit=false;
	bool lengthsKept=false; // (see `ForExp.lengthsKept`)
	this(Expression num, CompoundExp bdy){
		this.num=num; this.bdy=bdy;
	}
	override RepeatExp copyImpl(CopyArgs args){
		auto r=new RepeatExp(num.copy(args),bdy.copy(args));
		r.noSplit=noSplit;
		r.lengthsKept=lengthsKept;
		return r;
	}
	override string toString(){ return _brk("repeat "~num.toString()~" "~bdy.toString()); }
	override @property string kind(){ return "repeat loop"; }
	override bool isCompound(){ return true; }
	override Annotation getAnnotation(){ return min(num.getAnnotation(),bdy.getAnnotation()); }

	override Expression evalImpl(){ return this; }
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(num)) return r;
		return dg(bdy);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){ // (e.g., within a `let` expression that is part of a type)
		auto r=cast(RepeatExp)rhs;
		return r&&isEqual(num,r.num,&ctx)&&isEqual(bdy,r.bdy,&ctx);
	}
}

struct ForRange{
	bool leftExclusive;
	Expression left;
	Expression step;
	bool rightExclusive;
	Expression right;
	Location loc()in{ // TODO: store full extent?
		assert(!!this);
	}do{
		return left.loc.to(right.loc);
	}
	bool opCast(T:bool)(){ return left&&right; }

	string toString()in{
		assert(!!this);
	}do{
		return (leftExclusive?"(":"[")~left.toString()~".."~(step?step.toString()~"..":"")~right.toString()~(rightExclusive?")":"]");
	}

	ForRange copy(Expression.CopyArgs args)in{
		assert(!!this);
	}do{
		return ForRange(leftExclusive,left.copy(args),step?step.copy(args):null,rightExclusive,right.copy(args));
	}

	ForRange copyReversed(){
		auto nleftExclusive=rightExclusive;
		auto nleft=right.copy();
		auto nrightExclusive=leftExclusive;
		auto nright=left.copy();
		auto ostep=step?step.copy():null;
		if(!ostep){
			import ast.reverse:constantExp; // TODO: move?
			ostep=constantExp(1);
			ostep.loc=left.loc.to(right.loc);
		}
		auto nstep=mk!UMinusExp(ostep.loc,ostep);
		return ForRange(nleftExclusive,nleft,nstep,nrightExclusive,nright);
	}

	bool isTotal()in{
		assert(!!this);
	}do{
		return left.isTotal()&&(!step||step.isTotal)&&right.isTotal();
	}

	int componentsImpl(scope int delegate(Expression) dg)in{
		assert(!!this);
	}do{
		if(auto r=dg(left)) return r;
		if(step) if(auto r=dg(step)) return r;
		if(auto r=dg(right)) return r;
		return 0;
	}

	ForRange eval()in{
		assert(!!this);
	}do{
		auto left=this.left.eval();
		auto step=this.step?this.step.eval():this.step;
		auto right=this.right.eval();
		return ForRange(leftExclusive,left,step,rightExclusive,right);
	}
	Annotation getAnnotation(){
		auto r=left.getAnnotation();
		if(step) r=min(r,step.getAnnotation());
		r=min(r,right.getAnnotation());
		return r;
	}

	// semantic information
	Expression elementType(){
		auto r=joinTypes(left.type, right.type);
		if(r==ℤt(true)){
			if(isSubtype(left.type,ℕt(true))&&(!step||isSubtype(step.type,ℕt(true))))
				return ℕt(true);
			if(isSubtype(right.type,ℕt(true))&&step&&!step.isSemError()){
				if(auto val=step.asIntegerConstant(true)){
					if(val.get()<0)
						return ℕt(true);
				}
			}
		}
		return r;
	}
}

struct ForContainer{
	Expression e;
	Location loc()in{
		assert(!!this);
	}do{
		return e.loc;
	}
	bool opCast(T:bool)(){ return !!e; }

	string toString()in{
		assert(!!this);
	}do{
		return e.toString();
	}

	ForContainer copy(Expression.CopyArgs args)in{
		assert(!!this);
	}do{
		return ForContainer(e.copy(args));
	}

	ForContainer copyReversed()in{
		assert(!!this);
	}do{
		// TODO
		return ForContainer.init;
	}

	bool isTotal()in{
		assert(!!this);
	}do{
		return e.isTotal();
	}

	int componentsImpl(scope int delegate(Expression) dg)in{
		assert(!!this);
	}do{
		return dg(e);
	}

	ForContainer eval()in{
		assert(!!this);
	}do{
		return ForContainer(e.eval());
	}
	Annotation getAnnotation(){
		return e.getAnnotation();
	}

	// semantic information
	Expression elementType(){
		if(auto vec=cast(VectorTy)e.type)
			return vec.next;
		if(auto arr=cast(ArrayTy)e.type)
			return arr.next;
		if(auto tpl=cast(TupleTy)e.type) return combineComponents(tpl,bottom);
		return null;
	}
}

struct ForAggregate{
	ForRange range;
	ForContainer container;
	this(ForRange range){ this.range=range; }
	this(ForContainer container){ this.container=container; }
	ForRange isRange(){ return range; }
	ForContainer isContainer(){ return container; }
	bool opCast(T:bool)(){ return range||container; }

	Location loc()=>fwd!"loc"();

	private auto fwd(string method,T...)(auto ref T args)in{
		assert(!!this);
	}do{
		import core.lifetime:forward;
		if(range){
			return __traits(getMember,range,method)(forward!args);
		}else{
			assert(!!container);
			return __traits(getMember,container,method)(forward!args);
		}
	}
	private auto fwdWrap(string method,T...)(auto ref T args)in{
		assert(!!this);
	}do{
		import core.lifetime:forward;
		if(range){
			return ForAggregate(__traits(getMember,range,method)(forward!args));
		}else{
			return ForAggregate(__traits(getMember,container,method)(forward!args));
		}
	}

	string toString()=>fwd!"toString"();

	ForAggregate copy(Expression.CopyArgs args)=>fwdWrap!"copy"(args);
	ForAggregate copyReversed()=>fwdWrap!"copyReversed"();

	bool isTotal()=>fwd!"isTotal";
	int componentsImpl(scope int delegate(Expression) dg)=>fwd!"componentsImpl"(dg);
	ForAggregate eval()=>fwdWrap!"eval"();
	Annotation getAnnotation()=>fwd!"getAnnotation"();

	// semantic information
	Expression elementType()=>fwd!"elementType"();
}

class ForExp: Expression{
	Identifier var;
	Expression pattern;
	ForAggregate aggr;
	CompoundExp bdy;
	this(Identifier var,Expression pattern,ForAggregate aggr,CompoundExp bdy){
		this.var=var;
		this.pattern=pattern;
		this.aggr=aggr;
		this.bdy=bdy;
	}
	override ForExp copyImpl(CopyArgs args){
		auto r=new ForExp(var?var.copy(args):null,pattern?pattern.copy(args):null,aggr.copy(args),bdy.copy(args));
		r.noSplit=noSplit;
		r.lengthsKept=lengthsKept;
		r.comprehension=comprehension;
		static if(language==silq){
			r.container=container;
			r.elementNames=elementNames;
			r.readsVector=readsVector;
		}
		if(args.preserveSemantic){
			enforce(!fescope_&&!loopVar,"TODO");
		}
		return r;
	}
	final string toStringNoBody(){
		return "for "~(pattern?pattern.toString():var?var.toString():"_")~" in "~aggr.toString();
	}
	override string toString(){ return _brk(toStringNoBody()~bdy.toString()); }
	override @property string kind(){ return "for loop"; }
	override bool isCompound(){ return true; }
	override Annotation getAnnotation(){ return min(aggr.getAnnotation(),bdy.getAnnotation()); }

	override bool isTotal(){ return aggr.isTotal()&&bdy.isTotal(); }

	bool noSplit=false;
	bool comprehension=false; // (of a vector comprehension, see `ast.semantic_.comprehensionLoops`)
	bool lengthsKept=false; // (statements after the loop give the vectors to which it appends their exact lengths, see `ast.semantic_.keepLengths`)
	static if(language==silq) bool readsVector=false; // (over the components of a copy of a vector, which it cannot consume, see `ast.semantic_.readLoop`)
	static if(language==silq) Id[] elementNames; // (of a loop over the components of a vector: its variables)
	static if(language==silq) Id container; // (the temporary from which each iteration of a loop over the components of a value takes the next one, see `ast.reverse.PreparedStatements`)
	// semantic information
	BlockScope fescope_;
	VarDecl loopVar;

	override Expression evalImpl(){ return this; }
	override int freeVarsImpl(scope int delegate(Identifier) dg){
		import ast.substitute:statementFreeVarsImpl;
		return statementFreeVarsImpl(this,dg);
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		import ast.substitute:substituteForExp;
		return substituteForExp(this,subst,tt);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return combineTypes(this,rhs,meet)!is null;
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=aggr.componentsImpl(dg)) return r;
		return dg(bdy);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){ // (e.g., within a `let` expression that is part of a type)
		auto r=cast(ForExp)rhs;
		if(!r||pattern||r.pattern||!var!=!r.var) return this is rhs;
		if(auto ra=aggr.isRange()){
			auto rb=r.aggr.isRange();
			if(!rb||ra.leftExclusive!=rb.leftExclusive||ra.rightExclusive!=rb.rightExclusive) return false;
			if(!isEqual(ra.left,rb.left,&ctx)||!isEqual(ra.step,rb.step,&ctx)||!isEqual(ra.right,rb.right,&ctx)) return false;
		}else{
			auto ca=aggr.isContainer(),cb=r.aggr.isContainer();
			if(!ca||!cb||!isEqual(ca.e,cb.e,&ctx)) return false;
		}
		if(loopVar&&r.loopVar) ctx.bind(loopVar,r.loopVar);
		return isEqual(bdy,r.bdy,&ctx);
	}
}

class WhileExp: Expression{
	Expression cond;
	CompoundExp bdy;
	bool noSplit=false;
	bool exitOpened=false; // (its analysis follows it with definitions that open the arrays whose lengths its exit facts mention, see `ast.semantic_.openExitArrays`, which a copy of the analyzed code has as well)
	this(Expression cond,CompoundExp bdy){
		this.cond=cond;
		this.bdy=bdy;
	}
	override WhileExp copyImpl(CopyArgs args){
		auto r=new WhileExp(cond.copy(args),bdy.copy(args));
		r.noSplit=noSplit;
		r.exitOpened=exitOpened;
		return r;
	}
	override string toString(){ return _brk("while "~cond.toString()~bdy.toString()); }
	override @property string kind(){ return "while loop"; }
	override bool isCompound(){ return true; }
	override Annotation getAnnotation(){ return min(cond.getAnnotation(),bdy.getAnnotation()); }

	override Expression evalImpl(){ return this; }
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(cond)) return r;
		return dg(bdy);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){ // (e.g., within a `let` expression that is part of a type)
		auto r=cast(WhileExp)rhs;
		return r&&isEqual(cond,r.cond,&ctx)&&isEqual(bdy,r.bdy,&ctx);
	}
}

class DoWhileExp: Expression{
	CompoundExp bdy;
	Expression cond;
	CompoundExp reset; // (without it, the variables defined by the body are forgotten implicitly before the next iteration)
	bool noSplit=false;
	static if(language==silq) bool exitOpened=false; // (see `WhileExp.exitOpened`)
	this(CompoundExp bdy,Expression cond,CompoundExp reset){
		this.bdy=bdy;
		this.cond=cond;
		this.reset=reset;
	}
	override DoWhileExp copyImpl(CopyArgs args){
		auto r=new DoWhileExp(bdy.copy(args),cond.copy(args),reset?reset.copy(args):null);
		r.noSplit=noSplit;
		r.implicitReset=implicitReset;
		static if(language==silq) r.exitOpened=exitOpened;
		if(args.preserveSemantic) r.exitScope=args.mapScope?cast(BlockScope)args.mapScope(exitScope):exitScope;
		return r;
	}
	override string toString(){ return _brk("do"~bdy.toString()~"while "~cond.toString()~(reset&&!implicitReset?reset.toString():"")); }
	override @property string kind(){ return "do-while loop"; }
	override bool isCompound(){ return reset&&!implicitReset; }
	override Annotation getAnnotation(){ return min(bdy.getAnnotation(),cond.getAnnotation(),reset?reset.getAnnotation():Annotation.max); }

	override Expression evalImpl(){ return this; }
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(bdy)) return r;
		if(auto r=dg(cond)) return r;
		return reset?dg(reset):0;
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){ // (e.g., within a `let` expression that is part of a type)
		auto r=cast(DoWhileExp)rhs;
		return r&&isEqual(bdy,r.bdy,&ctx)&&isEqual(cond,r.cond,&ctx)&&isEqual(reset,r.reset,&ctx);
	}

	// semantic information
	bool implicitReset=false; // (the reset block is synthesized: it only forgets the variables defined by the body)
	BlockScope exitScope; // (the state after the final iteration, whose definitions remain visible after the loop)
}

private size_t numPrintedBlocks=0; // (around the expression that is printed: the temporaries print by their names in blocks and `let` expressions, as in their definitions, e.g., `__tmp1 := x[0]`, while messages show what they stand for, see `Identifier.temporaryInitializer`)
class CompoundExp: Expression{
	Expression[] s;
	this(Expression[] ss){s=ss;}
	override CompoundExp copyImpl(CopyArgs args){
		auto r=new CompoundExp(s.map!(e=>e.copy(args)).array);
		if(args.mapScope) r.blscope_=cast(BlockScope)args.mapScope(blscope_);
		static if(language==silq){
			if(args.preserveSemantic) r.loweredFrom=loweredFrom;
			r.lowersLoop=lowersLoop;
		}
		return r;
	}

	override string toString(){
		numPrintedBlocks++;
		scope(exit) numPrintedBlocks--;
		Expression[] flat;
		void rec(Expression[] s){
			foreach(e;s){
				if(auto ce=cast(CompoundExp)e){
					if(!ce.blscope_){
						rec(ce.s);
						continue;
					}
				}
				flat~=e;
			}
		}
		rec(s);
		return "{"~(blscope_&&blscope_.forgottenVarsOnEntry.length?text(" /+",blscope_.forgottenVarsOnEntry,"+/"):"")~"\n"~indent(join(map!(a=>a.toString()~(a.isCompound()?"":";"))(flat),"\n"))~"\n}"~(blscope_&&blscope_.forgottenVars.length?text(" /+",blscope_.forgottenVars,"+/"):"");
	}
	string toStringFunctionDef(){
		if(s.length==1)
			if(auto ret=cast(ReturnExp)s[0]){
				if(auto le=cast(LambdaExp)ret.e)
					return le.toString;
				return " ⇒ "~ret.e.toString();
			}
		return toString();
	}
	override bool isCompound(){ return true; }

	// semantic information
	BlockScope blscope_;
	static if(language==silq) Expression loweredFrom; // (the analyzed loop that this block lowers, see `lowerLoop`)
	static if(language==silq) bool lowersLoop; // (also in a copy that does not keep `loweredFrom`)
	static if(language==silq) Expression[] entryUncomputation,exitUncomputation; // (as `ForgetExp.uncomputation`, for the quantum variables that its scope forgets on entry and at its end)
	static if(language==silq) CompoundExp boundsChecks; // (of the prologue of a replacement of components through slices: the analyzed checks of the bounds of the slices, which `lowerIndexReplacement` puts before the replacement, see `buildIndexReplacements`)

	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){ // (statements bind local variables that are not free in the overall expression)
		import ast.substitute:blockFreeVarsImpl;
		return blockFreeVarsImpl(s,null,dg);
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		foreach(x;s) if(auto r=dg(x)) return r;
		return 0;
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ns=s.dup;
		bool chg=false;
		foreach(i,ref x;ns){ x=x.substitute(subst,tt); if(x !is s[i]) chg=true; }
		if(!chg) return this;
		auto r=mk!CompoundExp(loc,ns);
		static if(language==silq) r.lowersLoop=lowersLoop;
		return r;

	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto ce=cast(CompoundExp)rhs;
		if(!ce) return false;
		if(s.length!=ce.s.length) return false;
		return iota(s.length).all!(i=>s[i].unify(ce.s[i],subst,meet));
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto ce=cast(CompoundExp)rhs;
		if(!ce) return false;
		// compare up to alpha-equivalence: pair up the declarations bound by
		// corresponding statements, then compare under the pairing
		return ctx.stmtsEquals(s,ce.s);
	}
	override Annotation getAnnotation(){ return reduce!min(Annotation.max, s.map!(x=>x.getAnnotation())); }
	override CompoundExp evalImpl(){
		auto ns = s.map!(s=>s.eval()).array;
		if(iota(s.length).all!(i => ns[i] is s[i])) return this;
		return new CompoundExp(ns);
	}
}

class ComponentReplaceExp: CompoundExp{
	Expression reads;
	Expression statement;
	Expression writes;
	this(Expression reads,Expression statement,Expression writes){
		this.reads=reads;
		this.statement=statement;
		this.writes=writes;
		Expression[] s;
		if(reads) s~=reads;
		s~=statement;
		if(writes) s~=writes;
		super(s);
	}
}

class TupleExp: Expression{
	Expression[] e;
	this(Expression[] e){
		this.e=e;
	}
	override TupleExp copyImpl(CopyArgs args){
		return new TupleExp(e.map!(e=>e.copy(args)).array);
	}
	override string toString(){ return _brk("("~e.map!(to!string).join(",")~(e.length==1?",":"")~")"); }
	override @property string kind(){ return "tuple expression"; }
	override bool isConstant(){ return e.all!(x=>x.isConstant()); }
	override bool isTotal(){ return e.all!(x=>x.isTotal()); }
	final @property size_t length(){ return e.length; }

	override int componentsImpl(scope int delegate(Expression) dg){
		foreach(x;e) if(auto r=dg(x)) return r;
		return 0;
	}
	override TupleExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.dup;
		bool chg=false;
		foreach(i,ref x;ne){ x=x.substitute(subst,tt); if(x !is e[i]) chg=true; }
		if(!chg) return this;
		auto r=mk!TupleExp(loc,ne);
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto te=cast(TupleExp)rhs;
		if(!te||e.length!=te.e.length) return false;
		return all!(i=>e[i].unify(te.e[i],subst,meet))(iota(e.length));
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto tpl=cast(TupleExp)rhs;
		if(!tpl||e.length!=tpl.e.length) return false;
		return all!(i=>isEqual(e[i],tpl.e[i],&ctx))(iota(e.length));
	}
	override Annotation getAnnotation(){
		return reduce!min(pure_, e.map!(x=>x.getAnnotation()));
	}
	override Expression evalImpl(){
		auto ne = e.map!(e=>e.eval()).array;
		if(iota(e.length).all!(i => ne[i] is e[i])) return this;
		return new TupleExp(ne);
	}
	// semantic information
	override void setConstLookup(bool constLookup){
		foreach(x;e) x.setConstLookup(constLookup);
		super.setConstLookup(constLookup);
	}
}

class LambdaExp: Expression{
	FunctionDef orig;
	FunctionDef fd;
	this(FunctionDef orig){
		this(orig,orig.copy());
	}
	this(FunctionDef orig,FunctionDef fd){
		this.orig=orig;
		this.fd=fd;
	}
	override LambdaExp copyImpl(CopyArgs args){
		if(args.preserveSemantic&&isSemCompleted()) return new LambdaExp(orig,fd); // (the copy is not analyzed again, e.g., a hoisted read of an aliased component)
		static if(language==silq) if(fd.readsReplacedComponent&&isSemCompleted()) return new LambdaExp(fd.copy(args)); // (the analyzed definition reads the temporary that holds the component)
		static if(language==silq) if(args.analyzedLambdas&&isSemCompleted()) return new LambdaExp(fd.copy(args)); // (the copy is analyzed where the variables that the source mentions may not be available, e.g., after a lowered `do`-`while` loop, see `ast.looplowering.liftedExitDefinitions`)
		return new LambdaExp(orig);
	}
	override string toString(){
		string d=fd.isSquare?"[]":"()";
		return _brk("λ"~d[0]~join(map!(to!string)(fd.params),",")~d[1]~(fd.annotation?text(fd.annotation):"")~(fd.body_?fd.body_.toStringFunctionDef():";"));
	}

	override int freeVarsImpl(scope int delegate(Identifier) dg){
		import ast.substitute:functionDefFreeVarsImpl;
		return functionDefFreeVarsImpl(fd,dg);
	}
	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){
		return freeVarsImpl(dg);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(LambdaExp)rhs;
		if(!r) return false;
		// compare the definitions structurally (up to alpha-equivalence)
		return ctx.functionDefEquals(fd,r.fd);
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		import ast.substitute:substituteFunctionDefExp;
		auto nfd=cast(FunctionDef)substituteFunctionDefExp(fd,subst,false,tt);
		if(nfd is fd) return this;
		Expression.CopyArgs cargs={preserveMeanings: true};
		auto r=mk!LambdaExp(loc,nfd.copy(cargs),nfd); // (copies are made from the substituted definition)
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return this is rhs; // TODO
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		foreach(decl,ids;fd.captures){
			foreach(c;ids)
				if(auto r=dg(c))
					return r;
		}
		return 0;
	}
	override Expression evalImpl(){ return this; } // TODO: partially evaluate lambdas?
	override Annotation getAnnotation(){ return pure_; }
}

class LetExp: Expression{
	CompoundExp s;
	Expression e;
	bool analyzed=false; // (a copy of an analyzed `let` expression renames its variables whose names are taken where it is analyzed again)
	bool reanalyzing=false; // (a substituted copy of it is being analyzed again, see `ast.substitute.rescopeLet`)
	LetExp original_; // (of a copy, also of a substituted one: the `let` expression of the source, see `ast.semantic_.generalLetExpSemantic`)
	VectorForExp comprehension; // (the vector comprehension that it stands for, see `ast.semantic_.comprehensionLoops`)
	bool forgetWrapper=false; // (made by the analysis around an expression for the forgets after it, see `ast.lastuse.LastUses`)
	@property LetExp original(){ return original_?original_:this; }
	private static void scopeOpenings(Expression x,scope void delegate(OpenExp) dg){ // (the openings that declare witnesses where `x` is, see `evalImpl`, not those within nested `let` expressions and functions, whose blocks bind them)
		if(cast(LetExp)x||cast(LambdaExp)x||cast(FunctionDef)x) return;
		if(auto oe=cast(OpenExp)x) if(oe.declares&&oe.witnesses.length) dg(oe);
		foreach(c;x.components) scopeOpenings(c,dg);
	}
	static if(language==silq) Expression[] resultUncomputation; // (as `CompoundExp.exitUncomputation`, for the quantum variables of its block that its result forgets, if it is the right-hand side of an update whose reversal reverses its block, see `ast.reverse.resultForgets`)
	this(CompoundExp s,Expression e){
		this.s=s;
		this.e=e;
	}
	override LetExp copyImpl(CopyArgs args){
		FunctionDef[] copiedDefs; // (including nested ones, whose captures may mention bound declarations)
		if(args.preserveMeanings){
			auto prevPostCopy=args.postCopy;
			args.postCopy=(Expression src,Expression cpy){
				if(prevPostCopy) prevPostCopy(src,cpy);
				if(auto cfd=cast(FunctionDef)cpy) copiedDefs~=cfd;
			};
		}
		auto ns=s.copy(args), ne=e.copy(args);
		if(args.preserveMeanings){
			MapSX!(Declaration,Declaration) bound;
			void unbindDefined(Expression src,Expression cpy){ // (the copy defines its own variables)
				if(auto id=cast(Identifier)src){
					if(auto id2=cast(Identifier)cpy){
						if(!id.constLookup&&!id.implicitDup&&cast(VarDecl)id.meaning){
							bound[id.meaning]=null;
							if(id.meaning.name&&id2.id==id.meaning.getId) id2.id=id.meaning.name.id;
							id2.meaning=null;
							id2.scope_=null;
						}
					}
					return;
				}
				if(auto tpl=cast(TupleExp)src){
					if(auto tpl2=cast(TupleExp)cpy)
						foreach(i,x;tpl.e) if(i<tpl2.e.length) unbindDefined(x,tpl2.e[i]);
					return;
				}
				if(auto tae=cast(TypeAnnotationExp)src){
					if(auto tae2=cast(TypeAnnotationExp)cpy) unbindDefined(tae.e,tae2.e);
					return;
				}
			}
			void pair(Expression src,Expression cpy){
				if(auto sfd=cast(FunctionDef)src){
					if(auto cfd=cast(FunctionDef)cpy) bound[sfd]=cfd;
					return;
				}
				if(auto svd=cast(VarDecl)src){
					if(auto cvd=cast(VarDecl)cpy) bound[svd]=cvd;
					return;
				}
				if(auto ce=cast(CommaExp)src){
					if(auto ce2=cast(CommaExp)cpy){ pair(ce.e1,ce2.e1); pair(ce.e2,ce2.e2); }
					return;
				}
				if(auto ce=cast(CompoundExp)src){
					if(auto ce2=cast(CompoundExp)cpy)
						foreach(i,x;ce.s) if(i<ce2.s.length) pair(x,ce2.s[i]);
					return;
				}
				if(auto de=cast(DefineExp)src){
					if(auto de2=cast(DefineExp)cpy) unbindDefined(de.e1,de2.e1);
					return;
				}
			}
			foreach(i,stmt;s.s) if(i<ns.s.length) pair(stmt,ns.s[i]);
			auto fn=s.blscope_?s.blscope_.getFunction():null;
			bool isLocal(Declaration d){ // (the copy also makes its own declarations within nested scopes, e.g., of `if` statements and loops)
				return s.blscope_&&d.scope_&&d.scope_.isNestedIn(s.blscope_)&&d.scope_.getFunction() is fn;
			}
			void unbind(Identifier id){
				auto d=id.meaning;
				if(d.name&&id.id==d.getId) id.id=d.name.id; // (the declaration is looked up again by name)
				id.meaning=null;
				id.scope_=null;
			}
			foreach(fd;copiedDefs) if(fd.ret&&fd.ret.freeIdentifiers.any!(id=>!id.meaning||bound.getPtr(id.meaning)||isLocal(id.meaning))){ // (the analyzed return type that the copy of a nested function shares, see `FunctionDef.copyImpl`, is recomputed if it mentions locals, which the copy declares again, e.g., the witness of the length of an array that the function of a lowered loop updates: below, the captures of the copy do not unbind the shared identifiers, and `rebind` rebinds its own return type annotation)
				fd.ret=null;
				import ast.substitute: computeCapturesFromBody;
				computeCapturesFromBody(fd);
			}
			if(s.blscope_){
				void unbindLocal(Expression x){
					if(auto id=cast(Identifier)x){
						auto d=id.meaning;
						if(!d) return;
						if(auto p=bound.getPtr(d)){ // (e.g., a use of a function defined in a block without its own scope)
							if(*p){ id.meaning=*p; return; }
						}else if(!isLocal(d)) return;
						unbind(id);
						return;
					}
					if(auto fd=cast(FunctionDef)x){ // (as for a lambda, the captures of a nested function definition)
						foreach(decl;fd.capturedDecls) foreach(c;fd.captures[decl]) unbindLocal(c);
						return;
					}
					foreach(c;x.components) unbindLocal(c);
					static if(language==silq) if(auto we=cast(WithExp)x) if(we.itrans) unbindLocal(we.itrans); // (not a component)
					if(auto fe=cast(ForExp)x){ // (the loop variable is not a component)
						if(fe.var) unbindLocal(fe.var);
						if(fe.pattern) unbindLocal(fe.pattern);
					}
				}
				foreach(stmt;ns.s) unbindLocal(stmt);
				unbindLocal(ne);
			}
			if(bound.length||s.blscope_){
				int rebind(Identifier id){ // (also within nested function definitions, which are not components)
					if(!id.meaning) return 0;
					if(auto p = bound.getPtr(id.meaning)){
						if(!*p&&id.meaning.name&&id.id==id.meaning.getId) id.id=id.meaning.name.id;
						id.meaning=*p;
						if(!*p) id.scope_=null;
					}else if(isLocal(id.meaning)) unbind(id);
					return 0;
				}
				import ast.substitute: statementFreeVarsImpl, computeCapturesFromBody;
				foreach(stmt;ns.s) statementFreeVarsImpl(stmt,&rebind);
				ne.freeVarsImpl(&rebind);
				foreach(fd;copiedDefs) computeCapturesFromBody(fd);
			}
		}
		auto r=new LetExp(ns,ne);
		r.analyzed=analyzed;
		r.original_=original;
		r.comprehension=comprehension;
		r.forgetWrapper=forgetWrapper;
		return r;
	}
	Expression isForward(bool allowForgets=false){
		if(s.blscope_) return null;
		if(allowForgets?s.s.length==0||s.s.length>2:s.s.length!=1) return null;
		auto de=cast(DefineExp)s.s[0];
		if(!de) return null;
		auto id=cast(Identifier)e;
		if(!id||id.implicitDup) return null;
		auto dId=cast(Identifier)de.e1;
		if(!dId||dId.implicitDup) return null;
		if(id.id!=dId.id) return null;
		if(s.s.length>=2){
			assert(allowForgets);
			if(!s.s[1..$].all!((cs){
				auto fe=cast(ForgetExp)cs;
				if(!fe) return false;
				if(!!fe.val) return false;
				return true;
			}))
				return null;
		}
		return de.e2;
	}
	override string toString(){
		//if(auto fwd=isForward()) return fwd.toString()~"/+*+/";
		if(comprehension) return _brk(comprehension.toString());
		numPrintedBlocks++;
		scope(exit) numPrintedBlocks--;
		if(s.s.length==1) return _brk(text("let ",s.s[0]," in ",e));
		return _brk(text("let",s," in ",e));
	}

	override int freeVarsImpl(scope int delegate(Identifier) dg){
		import ast.substitute:blockFreeVarsImpl;
		return blockFreeVarsImpl(s.s,e,dg);
	}
	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){
		return freeVarsImpl(dg);
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto fwd=isForward(true)){
			if(auto r=dg(fwd)) return r;
			foreach(cs;s.s[1..$])
				if(auto r=dg(cs))
					return r;
			return 0;
		}else{
			foreach(cs;s.components)
				if(auto r=dg(cs))
					return r; // TODO: improve
			return dg(e);
		}
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		import ast.substitute: ttTransitionLet, rescopeLet;
		if(tt) return ttTransitionLet(this,subst,tt);
		MapSX!(Id,Expression) active;
		foreach(k,v;subst) if(freeVarsImpl((id)=>id.id==k?1:0)) active[k]=v;
		if(!active.length) return this;
		if(isSemCompleted()&&s.blscope_) return rescopeLet(this,active);
		SetX!Id taken;
		foreach(k,v;subst) taken[k]=[];
		freeVarsImpl((id){ taken[id.id]=[]; return 0; });
		import ast.substitute:collectBoundNamesImpl,BlockSubst,substituteBlockCompound,substituteLValue;
		foreach(stmt;s.s) collectBoundNamesImpl(stmt,taken);
		MapSX!(Declaration,Declaration) declMap;
		auto ctx=BlockSubst(active,MapSX!(Id,Id).init,&taken,&declMap,false);
		auto ns=substituteBlockCompound(s,ctx);
		auto ne=substituteLValue(e,ctx);
		if(ns is s&&ne is e&&!ctx.changed) return this;
		auto r=mk!LetExp(loc,ns,ne);
		r.original_=original;
		return r;
	}
	Expression forwardedValue(){ // (the value of `let { v:=e; } in v`, also of an analyzed one, which declares `v` in its block)
		if(s.s.length!=1) return null;
		auto st=s.s[0];
		while(auto ce=cast(CompoundExp)st){ // (e.g., the block of a lowered definition)
			if(ce.s.length!=1) return null;
			st=ce.s[0];
		}
		auto de=cast(DefineExp)st;
		if(!de) return null;
		auto id=cast(Identifier)e,dId=cast(Identifier)de.e1;
		if(!id||!dId||id.implicitDup||dId.implicitDup||id.id!=dId.id) return null;
		if(id.meaning&&dId.meaning&&id.meaning !is dId.meaning) return null;
		return de.e2;
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(LetExp)rhs;
		auto fwd=forwardedValue(),rfwd=r?r.forwardedValue():null;
		if(fwd||rfwd) return isEqual(fwd?fwd:this,rfwd?rfwd:rhs,&ctx); // (e.g., `let { t:=n+m; } in t` and `n+m`, as for a temporary of a lowering)
		if(!r) return false;
		if(!ctx.stmtsEquals(s.s,r.s.s)) return false;
		if(s.blscope_&&r.s.blscope_){ // (the versions of the block that no statement declares, which each analysis declares anew, e.g., after a conditional whose branches both abort, `if false { x:=n; } else { x:=(n,)[1]; }`, also where the result mentions them within a nested expression, e.g., `let { a:=dup(x); } in a`)
			Declaration[] ownA,ownB;
			static bool ofBlock(Declaration m,Scope bls){ // (also a split, e.g., into the block of the result; also a version of the block whose canonical source is not, e.g., in a copy of the type of a call for a `const` definition)
				for(;m;m=m.splitFrom) if(m.scope_ is bls) return true;
				return false;
			}
			foreach(id;e.freeIdentifiers) if(id.meaning) if(auto d=id.meaning.canonicalSource) if((d.scope_ is s.blscope_||ofBlock(id.meaning,s.blscope_))&&!ctx.isBound(d)&&!ownA.canFind(d)) ownA~=d;
			foreach(id;r.e.freeIdentifiers) if(id.meaning) if(auto d=id.meaning.canonicalSource) if((d.scope_ is r.s.blscope_||ofBlock(id.meaning,r.s.blscope_))&&!ctx.isBound(d)&&!ownB.canFind(d)) ownB~=d;
			void pair(Id delegate(Declaration) key){ // (the ones whose keys are unique on both sides)
				SetX!Id ambiguous;
				MapX!(Id,Declaration) keyed(Declaration[] own){
					MapX!(Id,Declaration) m;
					foreach(d;own) if(!ctx.isBound(d)){
						auto k=key(d);
						if(k in m) ambiguous.insert(k);
						else m[k]=d;
					}
					return m;
				}
				auto keyedA=keyed(ownA),keyedB=keyed(ownB);
				foreach(k,a;keyedA) if(k !in ambiguous) if(auto b=keyedB.get(k,null)) ctx.bind(a,b);
			}
			pair(d=>d.getId);
			pair((Declaration d){ // (by their names without the primes that renamings add, which depend on the analysis, e.g., `x'` and `x''`)
				auto n=d.getId.str;
				while(n.length>1&&n[$-1]=='\'') n=n[0..$-1];
				return Id.intern(n);
			});
		}
		return isEqual(e,r.e,&ctx);
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return this is rhs; // TODO
	}
	override Expression evalImpl(){
		if(auto fwd=isForward()) return fwd.eval(); // (e.g., `let { a:=dup(n); } in a` is `n`)
		// (classical definitions are substituted by name: a use whose name is bound must refer to a declaration of the
		// `let`, as the name refers to an enclosing declaration again once the binding is consumed)
		SetX!Declaration letDecls;
		SetX!Id bound;
		void collect(Expression[] ss){
			void lhs(Expression x){
				if(auto tpl=cast(TupleExp)x){
					foreach(y;tpl.e) lhs(y);
					return;
				}
				if(auto id=cast(Identifier)x){
					if(id.meaning) letDecls.insert(id.meaning);
					bound.insert(id.id);
				}
			}
			foreach(x;ss){
				if(auto ce=cast(CompoundExp)x) collect(ce.s);
				else if(auto de=cast(DefineExp)x) lhs(de.e1);
				else static if(language==silq) if(auto we=cast(WithExp)x){
					collect(we.trans.s);
					collect(we.bdy.s);
					if(we.itrans) collect(we.itrans.s);
				}
			}
		}
		collect(s.s);
		if(type){
			bool bad=false;
			type.freeVarsImpl((id){ if(id.id in bound){ bad=true; return 1; } return 0; });
			if(bad) return this;
		}
		MapSX!(Id,Expression) cur;
		SetX!Id forgotten; // (variables from outside that the statements forget)
		SetX!Id opened; // (the variables of the definitions that open values, and the witnesses that they declare, which are not the values of expressions, e.g., of `z:=lengths(m)` with a union type, see `OpenExp`: what depends on them keeps the `let` expression)
		bool isLetDecl(Declaration d){
			if(d in letDecls) return true;
			if(d.splitFrom&&isLetDecl(d.splitFrom)) return true;
			return d.mergedFrom.length&&d.mergedFrom.all!(m=>isLetDecl(m)); // (e.g., defined in the body of a `with`)
		}
		bool refersToLet(Expression x){
			bool ok=true;
			x.freeVarsImpl((id){
				if(id.id in cur&&!(id.meaning&&isLetDecl(id.meaning))){ ok=false; return 1; }
				if(id.id in opened){ ok=false; return 1; }
				return 0;
			});
			return ok;
		}
		bool substitutable(Expression x){ // (a function that updates its copy of a variable is not substituted into, e.g., `λ(){ y+=1; return y; }`, nor one that consumes it, e.g., `λ(){ y:=move(y); return y; }`, whose analysis records the consumption of the capture)
			bool updates(Expression b,bool inFunction){
				bool target(Expression lhs){
					if(auto tpl=cast(TupleExp)lhs) return tpl.e.any!target;
					auto id=cast(Identifier)lhs;
					return id&&id.id in cur;
				}
				bool moved(Expression e){ // (by `move`, of the variable or of one of its components)
					if(auto id=cast(Identifier)e) return id.moved&&id.id in cur;
					static if(language==silq){
						bool component=false;
						if(auto idx=cast(IndexExp)e) component=idx.moved;
						else if(auto sl=cast(SliceExp)e) component=sl.moved;
						if(!component) return false;
						for(;;){
							if(auto idx=cast(IndexExp)e) e=idx.e;
							else if(auto sl=cast(SliceExp)e) e=sl.e;
							else break;
						}
						auto id=cast(Identifier)e;
						return id&&id.id in cur;
					}else return false;
				}
				foreach(se;b.subexpressions){
					if(inFunction) if(auto ae=cast(AAssignExp)se){
						auto lhs=ae.e1;
						for(;;){
							if(auto idx=cast(IndexExp)lhs) lhs=idx.e;
							else if(auto fe=cast(FieldExp)lhs) lhs=fe.e;
							else break;
						}
						if(auto id=cast(Identifier)lhs) if(id.id in cur) return true;
					}
					if(inFunction&&moved(se)) return true;
					if(inFunction) if(auto fe=cast(ForgetExp)se) if(target(fe.var)) return true;
					FunctionDef fd;
					if(auto le=cast(LambdaExp)se) fd=le.fd;
					else fd=cast(FunctionDef)se;
					if(fd&&fd.body_&&updates(fd.body_,true)) return true;
				}
				return false;
			}
			return !updates(x,false);
		}
		Expression read(Expression x){ // (the value is read by each use, e.g., that of `k:=move(m)` with `m` of an enclosing `let`)
			MapSX!(Id,Expression) reads;
			foreach(id;x.freeIdentifiers){
				if(id.constLookup||id.implicitDup||id.id in reads||!cast(VarDecl)id.meaning) continue;
				Expression.CopyArgs cargs={preserveSemantic: true};
				auto r=id.copy(cargs);
				r.moved=false;
				if(id.type&&!id.type.isClassical()) r.constLookup=true; // (a borrow, which the substitution keeps for the `const` uses, e.g., of a closure that captures a quantum value, and turns into an implicit `dup` for the others, see `Identifier.substituteImpl`)
				else r.setConstLookup(true);
				reads[id.id]=r;
			}
			return reads.length?x.substitute(reads):x;
		}
		bool consumesOutside(Expression x){ // (by `move`, a variable from outside the `let`, or one of its components, which the value would only read, see `read`, e.g., the capture `t` for `let { __tmp:=move(t); } in __tmp`, the operand of `move(t)+1` in the body of a local function that consumes it)
			foreach(se;x.subexpressions){
				auto base=se;
				if(auto id=cast(Identifier)se){
					if(!id.moved) continue;
				}else{
					static if(language==silq){
						if(auto idx=cast(IndexExp)se){ if(!idx.moved) continue; }
						else if(auto sl=cast(SliceExp)se){ if(!sl.moved) continue; }
						else continue;
						for(;;){
							if(auto idx=cast(IndexExp)base) base=idx.e;
							else if(auto sl=cast(SliceExp)base) base=sl.e;
							else break;
						}
					}else continue;
				}
				auto id=cast(Identifier)base;
				if(id&&cast(VarDecl)id.meaning&&!isLetDecl(id.meaning)) return true;
			}
			return false;
		}
		bool run(Expression[] ss){
			foreach(x;ss){
				if(auto ce=cast(CompoundExp)x){
					if(ce.blscope_||!run(ce.s)) return false;
					continue;
				}
				if(auto de=cast(DefineExp)x){
					if(!de.e2.type||!de.e2.type.isClassical()||isEmpty(de.e2.type)) return false; // (e.g., `x coerce ⊥` has no value)
					if(de.e2.getAnnotation()<pure_) return false;
					if(!de.e2.isSemCompleted()||de.e2.isSemError()) return false;
					if(!refersToLet(de.e2)||!substitutable(de.e2)||consumesOutside(de.e2)) return false;
					{
						bool opens=de.witnesses.length!=0;
						scopeOpenings(de.e2,(OpenExp oe){
							opens=true;
							foreach(w;oe.witnesses) opened.insert(w.getId);
						});
						if(opens){ // (see `opened`)
							bool open(Expression y){
								if(auto tpl=cast(TupleExp)y) return tpl.e.all!open;
								auto id=cast(Identifier)y;
								if(!id) return false;
								opened.insert(id.id);
								return true;
							}
							if(!open(de.e1)) return false;
							foreach(w;de.witnesses) opened.insert(w.getId);
							continue;
						}
					}
					auto rhs=read(cur.length?de.e2.substitute(cur):de.e2.eval());
					if(auto id=cast(Identifier)de.e1){
						cur[id.id]=rhs;
						continue;
					}
					auto tpl=cast(TupleExp)de.e1,val=cast(TupleExp)rhs;
					if(!tpl||!val||tpl.length!=val.length) return false;
					foreach(i,y;tpl.e){
						auto id=cast(Identifier)y;
						if(!id) return false;
						cur[id.id]=val.e[i];
					}
					continue;
				}
				if(auto fe=cast(ForgetExp)x){ // (forgetting a classical variable does not affect values)
					bool forget(Expression y){
						if(auto tpl=cast(TupleExp)y) return tpl.e.all!forget;
						auto id=cast(Identifier)y;
						if(!id||!id.meaning) return false;
						if(!isLetDecl(id.meaning)){ // (a variable from outside, which the value cannot mention then, see below, e.g., the parameter `k` that its last use forgets in `let { t:=let { n:=k+m; } in m; forget(k); } in t`)
							if(fe.val||id.id in cur) return false;
							forgotten.insert(id.id);
							return true;
						}
						if(id.id !in cur) return false;
						cur.remove(id.id);
						return true;
					}
					if(!fe.var.type||!fe.var.type.isClassical()||!forget(fe.var)) return false;
					continue;
				}
				static if(language==silq) if(auto we=cast(WithExp)x){ // (the inverse of the transformation restores the variables it changes)
					if(we.isIndices) return false;
					auto before=cur.dup;
					SetX!Id changed;
					bool ok=true;
					void names(Expression[] ts){
						void add(Expression y){
							if(auto tpl=cast(TupleExp)y){
								foreach(z;tpl.e) add(z);
								return;
							}
							if(auto id=cast(Identifier)y) changed.insert(id.id);
							else ok=false;
						}
						foreach(t;ts){
							if(auto ce=cast(CompoundExp)t) names(ce.s);
							else if(auto de=cast(DefineExp)t) add(de.e1);
							else if(auto fe=cast(ForgetExp)t) add(fe.var);
						}
					}
					names(we.trans.s);
					if(!ok||!run(we.trans.s)||!run(we.bdy.s)) return false;
					foreach(n;changed){
						if(auto v=before.getPtr(n)) cur[n]=*v;
						else cur.remove(n);
					}
					continue;
				}
				return false;
			}
			return true;
		}
		if(!run(s.s)||!refersToLet(e)||!substitutable(e)) return this;
		{ // (see `opened`)
			bool opens=false;
			scopeOpenings(e,(OpenExp oe){ opens=true; });
			if(opens) return this;
		}
		auto r=cur.length?e.substitute(cur):e.eval();
		if(type&&r.type&&!isSubtype(r.type,type)) return this;
		if(forgotten.length){
			bool mentions=false;
			r.freeVarsImpl((id){ if(id.id in forgotten){ mentions=true; return 1; } return 0; });
			if(mentions) return this;
		}
		return r;
	}
	override Annotation getAnnotation(){ return min(s.getAnnotation(),e.getAnnotation()); }
	override Expression getClassical(){
		if(auto r=super.getClassical()) return r;
		static if(language==silq){
			assert(isType(this)||isQNumeric(this), format("let not a type: `%s`", this));
			auto ne=e.eval().getClassical();
			if(!ne) return null;
			auto r=mk!LetExp(loc,s,ne);
			r.original_=original;
			r.type=getClassicalTy(type);
			r.setSemEvaluated();
			return r;
		}else return this;
	}

	// semantic information
	bool forgetPatternVars=false;
}

class VectorExp: Expression{
	Expression[] e;
	this(Expression[] e){
		this.e=e;
	}
	override VectorExp copyImpl(CopyArgs args){
		return new VectorExp(e.map!(e=>e.copy(args)).array);
	}
	override string toString(){ return _brk("["~e.map!(to!string).join(",")~"]");}
	override @property string kind(){ return "vector expression"; }
	override bool isConstant(){ return e.all!(x=>x.isConstant()); }
	override bool isTotal(){ return e.all!(x=>x.isTotal()); }

	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(VectorExp)rhs;
		if(!r||e.length!=r.e.length) return false;
		return all!(i=>isEqual(e[i],r.e[i],&ctx))(iota(e.length));
	}

	override int componentsImpl(scope int delegate(Expression) dg){
		foreach(x;e) if(auto r=dg(x)) return r;
		return 0;
	}
	override VectorExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.dup;
		bool chg=false;
		foreach(i,ref x;ne){ x=x.substitute(subst,tt); if(x !is e[i]) chg=true; }
		if(!chg) return this;
		auto r=mk!VectorExp(loc,ne);
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto ae=cast(VectorExp)rhs;
		if(!ae||e.length!=ae.e.length) return false;
		return all!(i=>e[i].unify(ae.e[i],subst,meet))(iota(e.length));
	}
	override Annotation getAnnotation(){ return reduce!min(pure_,e.map!(x=>x.getAnnotation())); }
	override Expression evalImpl(){
		auto ne = e.map!(e=>e.eval()).array;
		if(iota(e.length).all!(i => ne[i] is e[i])) return this;
		return new VectorExp(ne);
	}
	// semantic information
	override void setConstLookup(bool constLookup){
		foreach(x;e) x.setConstLookup(constLookup);
		super.setConstLookup(constLookup);
	}
}

class VectorForExp: Expression{
	ForExp fe;
	bool asLoops=false; // (see `ast.semantic_.comprehensionLoops`; for a copy of a vector whose components it only reads, see `ast.semantic_.readVector`)
	int clauses; // (the number of clauses after the first `for`: further `for`s and filters, which are nested statements around the element, e.g., `for i in 0..n{ if i%2=0{ for j in 0..i{ (i,j) } } }` for `[(i,j) for i in 0..n if i%2=0 for j in 0..i]`; the analysis replaces a comprehension with such clauses, see `ast.semantic_.comprehensionLoops`)
	this(ForExp fe,int clauses=0)in{
		assert(fe.bdy&&fe.bdy.s.length==1);
	}do{
		this.fe=fe;
		this.clauses=clauses;
	}
	private static CompoundExp blockOf(Expression clause){
		if(auto fe=cast(ForExp)clause) return fe.bdy;
		return (cast(IteExp)clause).then;
	}
	static Expression[] clauseStatements(ForExp fe,int clauses){ // (the nested statements for all clauses, the outermost first)
		Expression[] r=[fe];
		foreach(_;0..clauses) r~=blockOf(r[$-1]).s[0];
		return r;
	}
	static CompoundExp innermost(ForExp fe,int clauses){ // (the block with the element)
		return blockOf(clauseStatements(fe,clauses)[$-1]);
	}
	private string clausesToString(){
		string r=innermost(fe,clauses).s[0].toString();
		foreach(x;clauseStatements(fe,clauses)){
			if(auto ite=cast(IteExp)x) r~=" if "~ite.cond.toString();
			else r~=" "~(cast(ForExp)x).toStringNoBody();
		}
		return "["~r~"]";
	}
	override VectorForExp copyImpl(CopyArgs args){
		if(args.preserveSemantic&&fd&&isSemCompleted()){ // (an analyzed comprehension that is not analyzed again, e.g., the components of a variadic type whose element `checkIndex` evaluates: as for a lambda, the copy refers to the synthesized function, see `LambdaExp.copyImpl`)
			auto r=new VectorForExp(fe);
			r.fd=fd;
			r.len=len?len.copy(args):null;
			r.lowered=lowered?lowered.copy(args):null;
			return r;
		}
		if(args.preserveSemantic) enforce(!fd&&!len,"TODO");
		if(fd) if(auto e=analyzedElement()){ // (the body is not substituted after semantic analysis, the synthesized function is)
			auto bargs=args;
			bargs.boundFunctions~=fd.canonicalSource;
			auto nbdy=new CompoundExp([e.copy(bargs)]);
			nbdy.loc=fe.bdy.loc;
			Identifier nvar=fe.var?fe.var.copy(args):null; // (the binders are those of the synthesized function, e.g., renamed by a substitution)
			Expression npattern=null;
			if(fe.pattern) npattern=(cast(DefineExp)analyzedStatements()[0]).e1.copy(bargs);
			else if(nvar) nvar.id=fd.params[0].name.id;
			auto nfe=mk!ForExp(fe.loc,nvar,npattern,fe.aggr.copy(args),nbdy);
			nfe.noSplit=fe.noSplit;
			return new VectorForExp(nfe);
		}
		auto r=new VectorForExp(fe.copy(args),clauses);
		r.asLoops=asLoops;
		return r;
	}
	override string toString(){
		if(fd) if(auto r=analyzedToString()) return _brk(r);
		return _brk(clausesToString());
	}
	private Expression[] analyzedStatements(){
		if(!fd.body_||fd.params.length!=1||!fd.params[0].name) return null;
		Expression[] stmts;
		void add(Expression x){
			if(auto ce=cast(CompoundExp)x) foreach(y;ce.s) add(y);
			else stmts~=x;
		}
		foreach(x;fd.body_.s) add(x);
		if(!stmts.length) return null;
		auto ret=cast(ReturnExp)stmts[$-1];
		if(!ret||!ret.e) return null;
		return stmts;
	}
	Expression analyzedElement(){ // (the element expression of the synthesized function)
		auto stmts=analyzedStatements();
		if(!stmts.length) return null;
		if(stmts.length==2){ // (element pattern)
			if(!fe.pattern) return null;
			auto de=cast(DefineExp)stmts[0];
			auto id=de?cast(Identifier)de.e2:null;
			if(!id||id.id!=fd.params[0].name.id) return null;
		}else if(stmts.length!=1||fe.pattern) return null;
		return (cast(ReturnExp)stmts[$-1]).e;
	}
	Expression elementAt(Expression index){ // (the element at `index` of the analyzed comprehension over a container: its element expression for the element of the container, e.g., `τs[i]→σ` for `[τ→σ for τ in τs][i]`, see `IndexExp.evalImpl`; `null` otherwise, e.g., over a range or with an element pattern)
		if(!fd||fe.pattern||!isSemCompleted()||!index.isSemCompleted()) return null;
		auto cnt=fe.aggr.isContainer();
		if(!cnt||!cnt.e.isSemCompleted()||!cnt.e.type) return null;
		auto elt=analyzedElement();
		if(!elt||!fd.params[0].name) return null;
		Expression next=null;
		if(auto at=cast(ArrayTy)cnt.e.type) next=at.next;
		else if(auto vt=cast(VectorTy)cnt.e.type) next=vt.next;
		if(!next) return null;
		CopyArgs cargs={preserveSemantic: true};
		auto c=cnt.e.copy(cargs);
		c.implicitDup=false;
		c.constLookup=true;
		auto r=new IndexExp(c,index.copy(cargs));
		r.loc=index.loc;
		r.type=next;
		r.setSemCompleted();
		MapSX!(Id,Expression) subst;
		subst[fd.params[0].name.id]=r;
		return elt.substitute(subst);
	}
	private string analyzedToString(){
		auto stmts=analyzedStatements();
		if(!stmts.length) return null;
		auto ret=cast(ReturnExp)stmts[$-1];
		auto pname=fd.params[0].name;
		string binder=pname.toString();
		if(stmts.length==2){ // (element pattern)
			auto de=cast(DefineExp)stmts[0];
			auto id=de?cast(Identifier)de.e2:null;
			if(!id||id.id!=pname.id) return fallbackToString();
			binder=de.e1.toString();
		}else if(stmts.length!=1) return fallbackToString();
		return "["~ret.e.toString()~" for "~binder~" in "~fe.aggr.toString()~"]";
	}
	private string fallbackToString(){ // (the synthesized function, as a lambda applied to the element)
		auto pname=fd.params[0].name.toString();
		string d=fd.isSquare?"[]":"()";
		auto lambda="λ"~d[0]~fd.params.map!(to!string).join(",")~d[1]~(fd.annotation?text(fd.annotation):"")~fd.body_.toStringFunctionDef();
		return "[("~lambda~")("~pname~") for "~pname~" in "~fe.aggr.toString()~"]";
	}
	override @property string kind(){ return "vector comprehension"; }
	override bool isConstant(){ return false; } // TODO?
	override bool isTotal(){ return fe.isTotal(); }

	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto vfe=cast(VectorForExp)rhs;
		if(!vfe||clauses!=vfe.clauses) return false;
		if(fd&&vfe.fd){
			if(!ctx.functionDefEquals(fd,vfe.fd)) return false;
			auto a=fe.aggr,b=vfe.fe.aggr;
			if(auto ra=a.isRange()){
				auto rb=b.isRange();
				if(!rb||ra.leftExclusive!=rb.leftExclusive||ra.rightExclusive!=rb.rightExclusive) return false;
				if(!isEqual(ra.left,rb.left,&ctx)||!isEqual(ra.right,rb.right,&ctx)) return false;
				if(!ra.step!=!rb.step||ra.step&&!isEqual(ra.step,rb.step,&ctx)) return false;
				return true;
			}
			auto ca=a.isContainer(),cb=b.isContainer();
			return ca&&cb&&isEqual(ca.e,cb.e,&ctx);
		}
		return isEqual(fe,vfe.fe,&ctx);
	}

	// semantic information
	FunctionDef fd; // synthesized function mapping one element of the aggregate to one element of the result
	Expression len; // length of the result, `null` if the aggregate is an array of unknown length
	Expression lowered; // TODO: ideally the lowering is done after semantic analysis

	override int freeVarsImpl(scope int delegate(Identifier) dg){
		if(auto r=fe.aggr.componentsImpl(e=>e.freeVarsImpl(dg))) return r;
		if(fd){
			import ast.substitute:functionDefFreeVarsImpl;
			return functionDefFreeVarsImpl(fd,dg);
		}
		SetX!Id bound;
		if(fe.var) bound[fe.var.id]=[];
		import ast.substitute:defineLhsBoundVarsImpl;
		if(fe.pattern) fe.pattern.defineLhsBoundVarsImpl((id){ bound[id.id]=[]; return 0; });
		return fe.bdy.s[0].freeVarsImpl((id){ return id.id in bound?0:dg(id); });
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		import ast.substitute:substituteForExp,substituteFunctionDefExp,substituteForAggregate;
		ForExp nfe;
		if(fd){
			auto naggr=substituteForAggregate(fe.aggr,subst,tt);
			if(naggr.range is fe.aggr.range&&naggr.container is fe.aggr.container) nfe=fe;
			else{
				nfe=new ForExp(fe.var,fe.pattern,naggr,fe.bdy);
				nfe.loc=fe.loc;
				nfe.fescope_=fe.fescope_;
				nfe.loopVar=fe.loopVar;
				nfe.type=fe.type;
				nfe.sstate=fe.sstate;
			}
		}else nfe=cast(ForExp)substituteForExp(fe,subst,tt);
		assert(!!nfe);
		auto nfd=fd?cast(FunctionDef)substituteFunctionDefExp(fd,subst,false,tt):null;
		assert(!fd||nfd);
		auto nlen=len?len.substitute(subst,tt):null;
		auto nlowered=lowered?lowered.substitute(subst,tt):null;
		if(nfe is fe&&nfd is fd&&nlen is len&&nlowered is lowered) return this;
		auto r=mk!VectorForExp(loc,nfe,clauses);
		r.fd=nfd;
		r.len=nlen;
		r.lowered=nlowered;
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		return combineTypes(this,rhs,meet)!is null; // TODO
	}
	override int componentsImpl(scope int delegate(Expression) dg){
		if(fd){ // analyzed: like a lambda applied to the aggregate
			foreach(decl,ids;fd.captures){
				foreach(c;ids)
					if(auto r=dg(c))
						return r;
			}
			return fe.aggr.componentsImpl(dg);
		}
		if(auto r=dg(fe.bdy.s[0])) return r;
		return fe.aggr.componentsImpl(dg);
	}
	private Expression evalElements(){ // (the vector of the elements of the analyzed comprehension over a vector literal, e.g., `[!ℕ→σ,!𝔹→σ]` for `[τ→σ for τ in [!ℕ,!𝔹]]`, see `elementAt`; `null` otherwise)
		if(fe.pattern||!isSemCompleted()) return null;
		auto cnt=fe.aggr.isContainer();
		if(!cnt||!cnt.e.isSemCompleted()||cnt.e.isSemError()) return null;
		auto c=cnt.e.eval();
		Expression[] es;
		if(auto vec=cast(VectorExp)c) es=vec.e;
		else if(auto tpl=cast(TupleExp)c) es=tpl.e;
		else return null;
		if(!es.all!(x=>x.isSemCompleted()&&x.isTotal())) return null; // (the element expression can mention the element more than once, or not at all)
		auto elt=analyzedElement();
		if(!elt||!fd.params[0].name) return null;
		Expression[] r;
		foreach(x;es){
			MapSX!(Id,Expression) subst;
			subst[fd.params[0].name.id]=x;
			r~=elt.substitute(subst);
		}
		auto v=new VectorExp(r);
		v.loc=loc;
		return v;
	}
	override Expression evalImpl(){
		if(fd) if(auto r=evalElements()) return r;
		if(fd||clauses) return this;
		auto naggr=fe.aggr.eval();
		auto ns=fe.bdy.s[0].eval();
		if(naggr is fe.aggr&&ns is fe.bdy.s[0])
			return this;
		auto nbdy=new CompoundExp([ns]);
		nbdy.loc=fe.bdy.loc;
		nbdy.type=fe.bdy.type;
		nbdy.setSemEvaluated();
		auto nfe=new ForExp(fe.var,fe.pattern,naggr,nbdy);
		nfe.loc=nfe.loc;
		nfe.type=fe.type;
		nfe.setSemEvaluated();
		return new VectorForExp(nfe);
	}
	override Annotation getAnnotation(){
		auto r=fe.aggr.getAnnotation();
		if(fd){
			import ast.semantic_:typeForDecl;
			if(auto ft=cast(FunTy)typeForDecl(fd)){
				return min(r,ft.annotation);
			}
		}
		return min(fe.bdy.s[0].getAnnotation(),r);
	}
}

class ReturnExp: Expression{
	Expression e;
	static if(language==silq) Q!(Id,Declaration,Identifier)[] lostDependencies; // (the variables that are forgotten before an enclosing conditional because of this `return`, with a variable that each depends on and its consumption before the `return`, for error messages)
	this(Expression e){
		this.e=e;
	}
	override ReturnExp copyImpl(CopyArgs args){
		auto r=new ReturnExp(e.copy(args));
		r.expected=expected;
		if(args.mapDecl) r.forgottenVars=forgottenVars.map!(d=>args.mapDecl(d)).filter!(d=>!!d).array; // (a variable that the copy substitutes away by its value is not forgotten, as for the forgotten variables of blocks)
		return r;
	}
	override string toString(){ return "return"~(e?" "~e.toString():"")~(forgottenVars.length?text(" /+",forgottenVars,"+/"):""); }
	override @property string kind(){ return "return statement"; }
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(ReturnExp)rhs;
		if(!r) return false;
		return isEqual(e,r.e,&ctx);
	}

	string expected;
	Scope scope_; // (that it returns from, see `ast.lastuse.LastUse.loopConsumesDependency`)

	override Expression evalImpl(){
		auto ne=e.eval();
		if(ne is e) return this;
		return new ReturnExp(e);
	}
	mixin VariableFree; // TODO!
	override int componentsImpl(scope int delegate(Expression) dg){ return dg(e); }

	// semantic information:
	Declaration[] forgottenVars;
	static if(language==silq) Expression[] uncomputation; // (as `ForgetExp.uncomputation`, for `forgottenVars`)
}

class AssertExp: Expression{
	Expression e;
	static if(language==silq) bool forReturn; // (`assert(false)` in place of a `return` that does not run, see `ast.looplowering.erpDropUnreachable`: a branch that ends with it returns, as the original one does, see `ast.semantic_.returnsOnEveryPath`)
	this(Expression e){
		this.e=e;
	}
	override AssertExp copyImpl(CopyArgs args){
		auto r=new AssertExp(e.copy(args));
		static if(language==silq) r.forReturn=forReturn;
		return r;
	}
	override string toString(){ return _brk("assert("~e.toString()~")"); }

	override bool isConstant(){
		return e.isConstant()&&isTrue(e);
	}
	override bool isTotal(){
		return e.isTotal()&&isTrue(e);
	}

	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(e);
	}
	override AssertExp substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		auto ne=e.substitute(subst,tt);
		if(ne is e) return this;
		auto r=mk!AssertExp(loc,ne);
		static if(language==silq) r.forReturn=forReturn;
		return r;
	}
	override bool unifyImpl(Expression rhs,ref MapSX!(Id,UnificationResult) subst,bool meet){
		auto ae=cast(AssertExp)rhs;
		if(!ae) return false;
		return e.unify(ae.e,subst,meet);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto ae=cast(AssertExp)rhs;
		return ae&&isEqual(e,ae.e,&ctx);
	}

	override Annotation getAnnotation(){ return e.getAnnotation(); }

	override Expression evalImpl(){
		auto ne = e.eval();
		if(ne is e) return this;
		return new AssertExp(e);
	}
}

class ObserveExp: Expression{
	Expression e;
	this(Expression e){
		this.e=e;
	}
	override ObserveExp copyImpl(CopyArgs args){
		return new ObserveExp(e.copy(args));
	}
	override string toString(){ return _brk("observe("~e.toString()~")"); }

	override Expression evalImpl(){
		auto ne=e.eval();
		if(ne is e) return this;
		return new ObserveExp(e);
	}
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		return dg(e);
	}
}

class CObserveExp: Expression{
	Expression var;
	Expression val;
	this(Expression var,Expression val){
		this.var=var; this.val=val;
	}
	override CObserveExp copyImpl(CopyArgs args){
		return new CObserveExp(var.copy(args),val.copy(args));
	}
	override string toString(){ return _brk("cobserve("~var.toString()~","~val.toString()~")"); }

	override Expression evalImpl(){
		auto nval=val.eval();
		if(nval is val) return this;
		return new CObserveExp(var,val);
	}
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(var)) return r;
		return dg(val);
	}
}

static if(language==silq)
final class ComponentRefresh{ // (a variable that a definition computes from components of an aggregate, e.g., `t` for `t:=w[0]&&b;`, and that cannot be uncomputed after another component of the aggregate has changed, as the dependencies of the variable are those of the whole aggregate: the function is analyzed again with a statement `forget(t=w[0]&&b)` after the change that computes the value again and defines the variable with it, if the analysis can prove that the value is the same, see `ast.semantic_.refreshAfterChange`)
	Id name;
	Expression value; // (unanalyzed)
	FunctionDef fd;
	CompoundExp block; // (of the original body of `fd`, which contains `statement`: the block of the definition or one in the branches of a conditional in it)
	ForgetExp statement;
	const(char)* definition,after; // (the locations of the definition, and of the statement with the change)
	// (what the value reads)
	SetX!Id variables;
	MapX!(Id,Expression[]) components; // (of variables that are read in no other way; unanalyzed)
	SetX!Id sources_; // (what the definitions of these variables read except for components, and so on)
	// (the current analysis, between the definition and `statement`)
	Q!(Declaration,Declaration)[] sources; // (the versions of `variables` and of the variable itself at the definition and those with the same values that such statements define, and what they stand for, see `Declaration.canonicalSource`)
	MapX!(Id,Expression[]) analyzed; // (`components`)
	Q!(Scope,const(char)*)[] changed; // (where something else than other components changed: the scopes and the locations of the innermost statements)
	Q!(Scope,const(char)*)[] sourcesChanged; // (where `sources_` changed, after which the variables that the value reads cannot be uncomputed)
	const(char)*[] otherChanges; // (the locations in `sourcesChanged` before `statement`)
	bool active,verified;
	const(char)* loopEnd; // (the location of a loop that `--remove-loops` lowers and after whose analysis the value is still the same)
}
class ForgetExp: Expression{
	Expression var;
	Expression val;
	this(Expression var,Expression val){
		this.var=var;
		this.val=val;
	}
	override ForgetExp copyImpl(CopyArgs args){
		auto v=val;
		static if(language==silq) auto opened=unconverted&&!args.preserveSemantic;
		else enum opened=false;
		if(opened){ static if(language==silq) v=unconverted; }
		else if(convertedValue&&!args.preserveSemantic) if(auto tae=cast(TypeAnnotationExp)v) v=tae.e; // (the analysis of the copy converts the value again, to the type of the variable that it forgets there, whose witnesses can differ, see `ast.semantic_.expressionSemanticImpl`)
		auto r=new ForgetExp(var.copy(args),v?v.copy(args):null);
		static if(language==silq) r.failures=failures;
		static if(language==silq) r.refresh=refresh;
		r.written=written;
		if(args.preserveSemantic) r.convertedValue=convertedValue;
		static if(language==silq) if(args.preserveSemantic&&unconverted) r.unconverted=unconverted.copy(args);
		return r;
	}
	static if(language==silq) ComponentRefresh refresh=null; // (computes the value of the variable again and defines the variable with it, see `ComponentRefresh`)
	static if(language==silq) Q!(Id,string,Location)[] failures; // (of the variables of a forget without a value whose values the reversal cannot recompute: the reasons and where they are, see `ast.reverse.ForgetResolution`)
	override string toString(){ return _brk("forget("~var.toString()~(val?"="~val.toString():"")~")"); }

	override Expression evalImpl(){
		if(!val) return this;
		auto nval=val.eval();
		if(nval is val) return this;
		auto r=new ForgetExp(var,nval);
		r.written=written;
		r.convertedValue=convertedValue;
		return r;
	}
	override Annotation getAnnotation(){ // (forgetting a classical value has no effect, and forgetting a quantum value uncomputes it, as in `qfree` functions)
		if(!var.type) return Annotation.none;
		return val?min(pure_,val.getAnnotation()):pure_;
	}
	mixin VariableFree; // TODO
	override int componentsImpl(scope int delegate(Expression) dg){
		if(auto r=dg(var)) return r;
		if(!val) return 0;
		return dg(val);
	}
	override bool isEqualImpl(Expression rhs,ref EqualityContext ctx){
		auto r=cast(ForgetExp)rhs;
		if(!r) return false;
		return isEqual(var,r.var,&ctx)&&isEqual(val,r.val,&ctx);
	}
	bool convertedValue=false; // (the analysis converted the value to the type of the variable)
	static if(language==silq) Expression unconverted=null; // (the value without the conversion, if it is a register whose width is only known at run time, see `ast.semantic_.withWidth`)
	bool written; // (stated by the program, unlike the forgets that the analysis synthesizes, which copies repeat: it is checked where it is, also where the code generator uncomputes it at the split of a branch, see `ast.lastuse.LastUse.updateDependenciesOnConsumptionLocal`)
	// semantic information
	bool isStatement=false; // TODO: get rid of this
	static if(language==silq) Expression[] uncomputation; // (for a forget without value: forgets with values that uncompute its quantum variables, which the reversal recomputes, and a forget of the others, see `ast.reverse.resolveForgets`)
	static if(language==silq){
		Expression[] outerUncomputation; // (for a forget without value within a part of a statement that the reversal evaluates again: forgets with values of the variables of enclosing blocks that the statement forgets that way, which the reversal recomputes before the statement, see `ast.reverse.embeddedForgets`)
		Expression outerStatement; // (that statement)
		Id[] outerHoisted; // (variables that it forgets that way and that the reversal recomputes before an enclosing conditional instead, see `ast.reverse.resolveForgets`)
	}
}

alias CommaExp=BinaryExp!(Tok!",");
alias AssignExp=BinaryExp!(Tok!"←");
alias DefineExp=BinaryExp!(Tok!":=");
alias OrElseAssignExp=BinaryExp!(Tok!"||←");
alias AndThenAssignExp=BinaryExp!(Tok!"&&←");
alias OrAssignExp=BinaryExp!(Tok!"∨←");
alias XorAssignExp=BinaryExp!(Tok!"⊻←");
alias AndAssignExp=BinaryExp!(Tok!"∧←");
alias AddAssignExp=BinaryExp!(Tok!"+←");
alias SubAssignExp=BinaryExp!(Tok!"-←");
alias NSubAssignExp=BinaryExp!(Tok!"sub←");
alias MulAssignExp=BinaryExp!(Tok!"·←");
alias DivAssignExp=BinaryExp!(Tok!"/←");
alias IDivAssignExp=BinaryExp!(Tok!"div←");
alias ModAssignExp=BinaryExp!(Tok!"%←");
alias PowAssignExp=BinaryExp!(Tok!"^←");
alias CatAssignExp=BinaryExp!(Tok!"~←");
alias BitOrAssignExp=BinaryExp!(Tok!"|←");
alias BitXorAssignExp=BinaryExp!(Tok!"⊕←");
alias BitAndAssignExp=BinaryExp!(Tok!"&←");
alias AddExp=BinaryExp!(Tok!"+");
alias SubExp=BinaryExp!(Tok!"-");
alias NSubExp=BinaryExp!(Tok!"sub");
alias MulExp=BinaryExp!(Tok!"·");
alias DivExp=BinaryExp!(Tok!"/");
alias IDivExp=BinaryExp!(Tok!"div");
alias ModExp=BinaryExp!(Tok!"%");
alias PowExp=BinaryExp!(Tok!"^");
alias CatExp=BinaryExp!(Tok!"~");
alias BitOrExp=BinaryExp!(Tok!"|");
alias BitXorExp=BinaryExp!(Tok!"⊕");
alias BitAndExp=BinaryExp!(Tok!"&");
alias UPlusExp=UnaryExp!(Tok!"+");
alias UMinusExp=UnaryExp!(Tok!"-");
alias UNotExp=UnaryExp!(Tok!"¬");
alias UBitNotExp=UnaryExp!(Tok!"~");
alias LtExp=BinaryExp!(Tok!"<");
alias LeExp=BinaryExp!(Tok!"≤");
alias GtExp=BinaryExp!(Tok!">");
alias GeExp=BinaryExp!(Tok!"≥");
alias EqExp=BinaryExp!(Tok!"=");
alias NeqExp=BinaryExp!(Tok!"≠");
alias OrElseExp=BinaryExp!(Tok!"||");
alias AndThenExp=BinaryExp!(Tok!"&&");
alias OrExp=BinaryExp!(Tok!"∨");
alias XorExp=BinaryExp!(Tok!"⊻");
alias AndExp=BinaryExp!(Tok!"∧");
alias Exp=Expression;

static if(language==silq){
private MapX!(Id,string) componentNames; // (the components that temporaries stand for, for messages, e.g., `x[0][1]` for the second one of the variables that `x[0]:=[x[0][1],x[0][0]];` splits `x[0]` into, see `ast.semantic_.ComponentRegrouping`)
void setComponentName(Id name,string component){ componentNames[name]=component; }
string componentName(Id name){ return componentNames.length?componentNames.get(name,null):null; }
}
T mk(T,A...)(Location loc,A args){ // (a new node at `loc`)
	auto r=new T(args);
	r.loc=loc;
	return r;
}

template isOneOf(T,List...){
	enum isOneOf=List.length!=0&&(is(T==List[0])||isOneOf!(T,List[1..$]));
}
alias declKinds=AliasSeq!(
	FunctionDef,DatDecl,DefineExp,CommaExp,ImportExp
);
alias assignKinds=AliasSeq!(
	AssignExp,OrElseAssignExp,AndThenAssignExp,OrAssignExp,XorAssignExp,AndAssignExp,
	AddAssignExp,SubAssignExp,NSubAssignExp,MulAssignExp,DivAssignExp,IDivAssignExp,
	ModAssignExp,PowAssignExp,CatAssignExp,BitOrAssignExp,BitXorAssignExp,BitAndAssignExp
);
private alias stmKindsCommon=AliasSeq!(
	CallExp,TypeAnnotationExp,CompoundExp,IteExp,ReturnExp,FunctionDef,CommaExp,
	DefineExp,assignKinds,
	ForExp,WhileExp,RepeatExp,ObserveExp,CObserveExp,AssertExp,ForgetExp
);
static if(language==silq) alias stmKinds=AliasSeq!(stmKindsCommon,WithExp,DoWhileExp);
else static if(language==psi) alias stmKinds=AliasSeq!(stmKindsCommon,DatDecl);
else alias stmKinds=stmKindsCommon;
// statement kinds that are handled by analyzing them as expressions
alias exprStmKinds=AliasSeq!(CallExp,TypeAnnotationExp,ObserveExp,CObserveExp,AssertExp,ForgetExp);
private alias expKindsCommon=AliasSeq!(
	IteExp,AssertExp,LiteralExp,LetExp,LambdaExp,CallExp,ForgetExp,Identifier,
	FieldExp,IndexExp,SliceExp,TupleExp,VectorExp,TypeAnnotationExp,
	UPlusExp,UMinusExp,UNotExp,UBitNotExp,
	AddExp,SubExp,NSubExp,MulExp,DivExp,IDivExp,ModExp,PowExp,
	BitOrExp,BitXorExp,BitAndExp,AndThenExp,OrElseExp,OrExp,XorExp,AndExp,
	LtExp,LeExp,GtExp,GeExp,EqExp,NeqExp,CatExp,VectorForExp,
	ClassicalTy,ProductTy,ArrayTy,TupleTy,VectorTy,VariadicTy,TypeTy,
	QNumericTy,BottomTy,NumericTy,StringTy,UnionTy,OpenExp
);
static if(language==psi) alias expKinds=AliasSeq!(expKindsCommon,PlaceholderExp);
else alias expKinds=expKindsCommon;
alias unanalyzedExpKinds=AliasSeq!(
	CommaExp,WildcardExp,TypeofExp,BinaryExp!(Tok!"×"),BinaryExp!(Tok!"→")
);

private noreturn unknownDeclError(T...)(Expression s,auto ref T args){
	assert(0,text("unknown declaration: ",s?typeid(s):null," ",s));
}
auto dispatchDecl(alias f,alias default_=unknownDeclError,T...)(Expression d,auto ref T args){
	import core.lifetime:forward;
	static foreach(K;declKinds) if(auto x=cast(K)d) return f(x,forward!args);
	return default_(d,args);
}

private noreturn unknownStmError(T...)(Expression s,auto ref T args){
	assert(0,text("unknown statement: ",s?typeid(s):null," ",s));
}
auto dispatchStm(alias f,alias default_=unknownStmError,bool unanalyzed=false,T...)(Expression s,auto ref T args){
	import core.lifetime:forward;
	static if(unanalyzed) if(auto idx=cast(IndexExp)s) return f(idx,forward!args);
	static foreach(K;stmKinds) if(auto x=cast(K)s) return f(x,forward!args);
	return default_(s,args);
}

// TODO: type dispatch

private noreturn unknownExpError(T...)(Expression e,auto ref T args){
	assert(0,text("unknown expression: ",e?typeid(e):null," ",e));
}
auto dispatchExp(alias f,alias default_=unknownExpError,bool unanalyzed=false,T...)(Expression e,auto ref T args){
	import core.lifetime:forward;
	static foreach(K;expKinds) if(auto x=cast(K)e) return f(x,forward!args);
	static if(unanalyzed) static foreach(K;unanalyzedExpKinds) if(auto x=cast(K)e) return f(x,forward!args);
	return default_(e,forward!args);
}
