// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.declaration;
import astopt;

import std.array, std.algorithm, std.range, std.conv, std.exception;
import ast.lexer, ast.type, ast.expression, ast.scope_, util;

// what the dependency of a declaration is formed from: `reads` and the dependencies of `consumes` when they were consumed
struct DefinitionSources{
	import util.tuple:Q=Tuple,q=tuple;
	bool known=false;
	SetX!Declaration reads;
	Q!(Declaration,Dependency)[] consumes;
	static DefinitionSources empty(){ return DefinitionSources(true); }
	DefinitionSources dup(){ return DefinitionSources(known,reads.dup,consumes.map!(c=>q(c[0],c[1].dup)).array); }
	void consume(Declaration decl,Dependency dep){
		consumes~=q(decl,dep.dup);
	}
	void join(DefinitionSources rhs){
		if(!known) return;
		if(!rhs.known){
			this=DefinitionSources.init;
			return;
		}
		foreach(x;rhs.reads) reads.insert(x);
		foreach(c;rhs.consumes) consume(c[0],c[1]);
	}
}

abstract class Declaration: Expression{
	Identifier name;
	this(Identifier name){
		this.name=name;
		this.type=unit;
	}
	protected Identifier copyNameImpl(CopyArgs args){
		return name?name.copy(args):null;
	}
	void copyAnalyzedFieldsFrom(Declaration d){
		loc=d.loc;
		if(d.isSemError()) sstate=SemState.error;
		else if(d.isSemCompleted()) sstate=SemState.completed;
		canonicalSource_=d.canonicalSource;
		loopExitSplit=d.loopExitSplit;
		// scope, rename, split/merge links, type-const blockers are established per copy
	}
	override @property string kind(){ return "declaration"; }
	final @property Id getId(){ auto r=rename?rename:name; return r?r.id:Id(); }
	final @property string getName(){ auto r=rename?rename:name; return r?r.name:""; }
	override string toString(){ return getName; }

	bool isLinear(){ return true; }
	bool isConst(){ return false; }
	bool isPinned(){ return false; } // `const` parameters
	Expression typeNoAnalyze(){ return null; } // (as `ast.semantic_.typeForDecl`, but never triggers further semantic analysis)
	Expression typeWithoutMentions; // (its type, if that mentions no variable, see `isLiveTypeDependent`)
	private Expression identifiersOfType; // (the type that `typeIdentifiers_` was collected from)
	private Identifier[] typeIdentifiers_;
	final Identifier[] typeIdentifiers(Expression type)in{ // (the free identifiers of the evaluated type `type` of this declaration, see `ast.type.freeIdentifiers`: an evaluated type does not change, so they are collected once for the queries that look for the variables it mentions)
		assert(type&&type.isSemEvaluated());
	}do{
		if(identifiersOfType !is type){
			import ast.type:freeIdentifiers;
			Identifier[] ids;
			foreach(id;type.freeIdentifiers) ids~=id;
			typeIdentifiers_=ids;
			identifiersOfType=type;
		}
		return typeIdentifiers_;
	}

	override Expression evalImpl(){ return this; }

	mixin VariableFree;
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }

	// semantic information
	Scope scope_;
	Identifier rename=null;
	bool revealedAfterReturn=false; // (a capture of a function that the run reverses: visible to the analysis of the reversed body also where a `return` hides the classical variables from outside, see `Scope.hiddenAfterReturn`, `ast.reverse.reverseFunction`)
	Declaration splitFrom=null;
	Declaration[] splitInto=[];
	Declaration[] mergedFrom=[];
	Declaration mergedInto=null;
	Declaration promotedFrom=null; // if this declaration quantum-promotes another one, the original declaration
	Declaration[] replacementVersions=[]; // the versions of an aggregate that this version derives from while components of them are being replaced (see `Scope.versionComponentReplacements`)
	EarlyForgottenDecl earlyForgotten=null; // if consumption was speculative early forget
	DefinitionSources definitionSources; // (what the dependency is formed from)
	ReturnExp forgottenBeforeEarlyReturn=null; // if forgotten before a conditional because of this early return in a branch

	final void cutDerivation(){
		loopExitSplit=true;
		canonicalSource_=this;
		foreach(d;splitInto) d.resetCanonicalSource();
	}
	Declaration canonicalSource_=null;
	Declaration supersededBy=null; // (the version that the splits of this version of the last iteration of the analysis of a loop were moved to, see `ast.scope_.Scope.fixLoopSplitMergeGraph`: this version stands for it)
	Declaration canonicalSource(){ // TODO: compute eagerly instead?
		if(supersededBy) return supersededBy.canonicalSource;
		if(canonicalSource_) return canonicalSource_;
		if(splitFrom&&!loopExitSplit) return canonicalSource_=splitFrom.canonicalSource;
		if(mergedFrom.length&&mergedFrom.all!(d=>d.canonicalSource is mergedFrom[0].canonicalSource)) // (no path changes it)
			return canonicalSource_=mergedFrom[0].canonicalSource;
		return canonicalSource_=this;
	}
	final void resetCanonicalSource(){ // (e.g., after a split is relinked)
		if(!canonicalSource_) return;
		canonicalSource_=null;
		foreach(d;splitInto) d.resetCanonicalSource();
		if(mergedInto) mergedInto.resetCanonicalSource();
	}

	bool isToplevelDeclaration(){
		return scope_&&cast(TopScope)scope_;
	}
	bool isAggregateMember(){
		return scope_&&cast(AggregateScope)scope_;
	}

	static struct SplitSequence{ // (a declaration and the versions that it is split from, innermost first)
		Declaration front;
		@property bool empty(){ return front is null; }
		void popFront(){ front=front.splitFrom; }
	}
	@property splitSequence(){
		return SplitSequence(this);
	}
	bool isSplitFrom(Declaration outer){
		for(auto d=this;d;d=d.splitFrom) if(d is outer) return true;
		return false;
	}

	@property Declaration[] derivedSequence(){
		Declaration[] result;
		SetX!Declaration visited;
		void visit(Declaration d){
			if(d in visited) return;
			visited.insert(d);
			result~=d;
			if(d.splitFrom) visit(d.splitFrom);
			foreach(m;d.mergedFrom) visit(m);
		}
		visit(this);
		return result;
	}
	bool isDerivedFrom(Declaration origin){
		MapX!(Declaration,bool) memo;
		bool rec(Declaration d){
			if(d is origin) return true;
			if(d in memo) return memo[d];
			bool r=d.splitFrom&&!d.loopExitSplit&&rec(d.splitFrom)||d.mergedFrom.length&&d.mergedFrom.all!(m=>rec(m));
			memo[d]=r;
			return r;
		}
		return rec(this);
	}
	// semantic information
	Expression typeConstBlocker=null;
	uint typeConstBlockDepth=0;
	bool loopExitSplit=false; // (at the exit of a `do`-`while` loop whose earlier iterations may change the value)
}

class CompoundDecl: Expression{
	Expression[] s;
	this(Expression[] ss){s=ss;}
	override CompoundDecl copyImpl(CopyArgs args){
		return new CompoundDecl(s.map!(s=>s.copy(args)).array);
	}

	override string toString(){return "{\n"~indent(join(map!(a=>a.toString()~(a.isCompound()?"":";"))(s),"\n"))~"\n}";}
	override bool isCompound(){ return true; }
	override int componentsImpl(scope int delegate(Expression) dg){ return 0; }

	// semantic information
	AggregateScope ascope_;

	override Expression evalImpl(){ return this; }

	mixin VariableFree; // TODO!
}



class VarDecl: Declaration{
	Expression dtype;
	this(Identifier name){ super(name); }
	override VarDecl copyImpl(CopyArgs args){
		//enforce(!args.preserveSemantic||util.among(sstate,SemState.initial,SemState.error),"TODO");
		//return new VarDecl(dtype.copy(args));
		auto r=new VarDecl(copyNameImpl(args));
		if(dtype) r.dtype=dtype.copy(args);
		r.isConst_=isConst_;
		r.isTemporary=isTemporary;
		return r;
	}
	bool isConst_=false;
	bool isTemporary=false; // introduced by the compiler for an intermediate value
	bool explicitType; // (for diagnostics) whether the type of the variable is annotated in its definition, e.g., `q:=1/2:!ℚ`
	bool replaceType; // (with the flags together, a `VarDecl` fits into the 368-byte size class of the GC)
	bool outOfScopeMerged; // (`outOfScopeCause` stands for the conditional whose merge made the dependency unknown, see `Scope.cancelDup`)
	bool outOfScopeDiverged; // (the merge after branches that diverge, see `OutOfScopeDecl.diverged`)
	bool outOfScopeKeptValue; // (the merge of versions that keep the value, see `OutOfScopeDecl.keptValue`)
	bool outOfScopeKeptAfterAbort; // (see `OutOfScopeDecl.keptAfterAbort`)
	bool mergeWitness; // (declared by the merge of a conditional, see `ast.scope_.Scope.mergeWitnesses`)
	bool lengthKnown; // (the known value of another variable mentions its length, e.g., of `m` after `m:=x.length;`, see `ast.semantic_.relateOpening`)
	void setTemporary(bool isTemporary){
		this.isTemporary=isTemporary;
		if(isTemporary) name.meaning=this;
	}
	override bool isConst(){ return isConst_; }
	override string toString(){ return (isConst?"const ":"")~getName~(dtype?": "~dtype.toString():vtype?": "~vtype.toString():""); }
	@property override string kind(){ return "variable"; }
	alias copyAnalyzedFieldsFrom=Declaration.copyAnalyzedFieldsFrom;
	void copyAnalyzedFieldsFrom(VarDecl d){
		copyAnalyzedFieldsFrom(cast(Declaration)d);
		isTemporary=d.isTemporary; // (e.g., a witness, see `ast.type.isUnionWitness`)
		// dtype, vtype, initializer and definition are established per copy
	}

	override bool isLinear(){
		return vtype&&!vtype.isClassical();
	}
	override Expression typeNoAnalyze(){ return vtype; }
	// semantic information
	private Expression vtype_;
	@property Expression vtype(){ return vtype_; }
	@property Expression vtype(Expression type){
		vtype_=type;
		if(scope_) scope_.noteType(this); // (see `Scope.typeMentioning`)
		return type;
	}
	Expression initializer;
	Expression knownValue; // (see `knownValueOf`)
	static if(language==silq) Expression knownSource; // (see `knownSourceOf`)
	bool knownValuePending; // (`knownValueOf` is computing it, also further up the stack, e.g., through the comparisons of the values of merged versions with facts that mention it, see `ast.expression.knownValuesEqual`)
	DefineExp definition;
	Expression typeSource; // (for diagnostics) the loop or assignment that determines the type of the variable, e.g., `x = n/2`
	VarDecl loweredFrom; // (for diagnostics, and for redefinitions, see `ast.scope_.Scope.keptAtLoopExit`) the variable after the loop in the analysis before the loop was lowered
	static if(language==silq) size_t loweredAt; // (the time of the analysis at the end of the code of the lowered loop that defines it, see `loweredFrom` and `ast.lastuse.LastUses.tick`: the uses before it are in that code)
	Identifier outOfScopeCause;
	Identifier outOfScopeDup; // (the use in a consuming position whose implicit `dup` was cancelled, if the variable is used after it, see `LastUse.implicitDupUses`)
	Identifier outOfScopeUse; // (where it went out of scope, for the versions split from it that are consumed there, see `Scope.recordConsumption`)
}

Expression knownValueOf(Declaration d){ // (the value that the definition of a classical variable determines, e.g., `3` for `n:=3` or for `m:=n` after it, see `knownValuesEqual`)
	auto vd=knownDefinition(d);
	return vd?vd.knownValue:null;
}
static if(language==silq)
Expression knownSourceOf(Declaration d){ // (the expression that defines the known value of `d` in the program, e.g., `n` for `m:=n` after `n:=3`, or the variable that a `const` parameter of the function of a lowered loop stands for, see `ast.semantic_.knownParameters`)
	auto vd=knownDefinition(d);
	return vd?vd.knownSource:null;
}
private VarDecl knownDefinition(Declaration d){ // (the version whose definition determines the value of `d`)
	MapX!(Declaration,VarDecl) memo; // (merges that share their predecessors)
	VarDecl rec(Declaration d){
		auto vd=cast(VarDecl)d;
		if(!vd) return null;
		if(vd.knownValue||vd.initializer) return vd.knownValue?vd:null;
		if(d in memo) return memo[d];
		if(vd.knownValuePending) return null; // (unknown while it is computed, as for `memo`)
		memo[d]=null;
		vd.knownValuePending=true;
		scope(exit) vd.knownValuePending=false;
		VarDecl r=null;
		auto source=vd.canonicalSource;
		if(source !is vd){ // (no path changes it, e.g., in a branch, or after a loop that does not change it)
			if(!changesAcrossLoop(vd.scope_,source)) r=rec(source);
		}else if(!vd.splitFrom&&vd.mergedFrom.length&&!vd.mergedFrom.any!(m=>acrossLoop(m.scope_,vd.scope_))){ // (not, e.g., after a loop that changes it)
			r=rec(vd.mergedFrom[0]);
			if(r) foreach(m;vd.mergedFrom[1..$]){
				auto v=rec(m);
				if(!v||!isEqual(r.knownValue,v.knownValue,null)){ r=null; break; }
			}
		}
		memo[d]=r;
		return r;
	}
	return rec(d);
}

Scope loopWithBody(Scope sc){ // (the loop whose body is `sc`, as the scope of the first iteration of its analysis, as the types of the variables that the loop changes can keep uses at the scope of an earlier iteration; or the body of the function of a loop of `--remove-loops`, which knows what the body of the loop knows, e.g., not the value `0` of `n` after `n:=0` for `if n>0 { x:=vector(n-1,y); }`, unlike the types of its parameters; `null` for other scopes)
	auto bs=cast(BlockScope)sc;
	if(!bs) return null;
	if(bs.isLoopBody) return bs.firstIteration?bs.firstIteration:bs;
	static if(language==silq) if(auto fsc=cast(FunctionScope)bs.parent) if(fsc.fd&&fsc.fd.lowersLoop&&fsc.fd.body_&&fsc.fd.body_.blscope_ is bs) return bs;
	return null;
}
bool insideLoop(Scope sc,Scope loop){ // (see `loopWithBody`)
	for(;sc;sc=sc.parentScope()) if(loopWithBody(sc) is loop) return true;
	return false;
}
bool loopContext(Scope use,Scope decl,out Scope[] loops){ // (the loops whose bodies contain `use` but not `decl`, see `loopWithBody`, or `false` if the scopes are not related)
	if(!use||!decl) return false;
	Scope[] ancestors;
	for(auto sc=decl;sc;sc=sc.parentScope()) ancestors~=sc;
	for(auto sc=use;sc;sc=sc.parentScope()){
		auto i=ancestors.countUntil!(x=>x is sc);
		if(i>=0){
			foreach(x;ancestors[0..i]) if(auto l=loopWithBody(x)) loops~=l;
			return true;
		}
		if(auto l=loopWithBody(sc)) loops~=l;
	}
	return false;
}
bool changesAcrossLoop(Scope use,Declaration d){ // (a loop whose body contains `use` but not `d` may change `d`, so that its later iterations may see another value, see `BlockScope.loopChanged`, or the scopes are not related otherwise, see `loopContext`; the function of a loop of `--remove-loops` only captures variables that the loop does not change)
	if(!use||!d.scope_) return true;
	Scope[] ancestors;
	for(auto sc=d.scope_;sc;sc=sc.parentScope()) ancestors~=sc;
	for(auto sc=use;sc;sc=sc.parentScope()){
		auto i=ancestors.countUntil!(x=>x is sc);
		if(i>=0) return ancestors[0..i].any!(x=>!!loopWithBody(x));
		if(auto bs=cast(BlockScope)sc) if(bs.isLoopBody&&(!d.name||d.name.id in bs.loopChanged)) return true;
	}
	return true;
}
bool acrossLoop(Scope a,Scope b){
	Scope[] loops;
	return !loopContext(a,b,loops)||loops.length!=0;
}

static if(language==silq)
Parameter openedParameter(Declaration d){ // (the `moved` parameter whose opening definition `p:=p` at the start of the body declares `d`, see `ast.semantic_.openParameters`, also where a nested scope splits it, but not after an update)
	auto vd=cast(VarDecl)d;
	while(vd&&vd.splitFrom) vd=cast(VarDecl)vd.splitFrom;
	if(!vd||cast(Parameter)vd||!vd.name||!vd.scope_) return null;
	auto fd=vd.scope_.getFunction();
	if(!fd||!fd.body_||vd.scope_ !is fd.body_.blscope_) return null;
	foreach(p;fd.params) if(!p.isConst&&p.witnessNames.length&&p.name&&p.name.id==vd.name.id&&p.loc.rep is vd.loc.rep) return p;
	return null;
}
string displayName(Declaration d){ // (for messages, e.g., `x[0]` for the temporary that holds the component during an assignment to it)
	auto vd=cast(VarDecl)d.canonicalSource;
	static if(language==silq) if(vd&&vd.name) if(auto component=componentName(vd.name.id)) return component;
	if(vd&&vd.isTemporary&&vd.initializer&&vd.name){
		auto id=new Identifier(vd.name.id);
		id.meaning=vd;
		if(auto initializer=id.temporaryInitializer()) return initializer;
	}
	return d.getName;
}
string describe(Declaration d,string kind="variable"){ // (for messages: "variable `x`", or, for a temporary, "component `x[0]`" or "value `move(t)`")
	import std.format:format;
	auto name=displayName(d);
	if(name!=d.getName) if(auto vd=cast(VarDecl)d.canonicalSource){
		static if(language==silq) if(vd.name&&componentName(vd.name.id)) return format("component `%s`",name);
		if(vd.isTemporary&&vd.initializer) kind=cast(IndexExp)vd.initializer||cast(SliceExp)vd.initializer?"component":"value";
	}
	return format("%s `%s`",kind,name);
}
string notConsumedMessage(Declaration d){ // (a parameter could also be `const`)
	import std.format:format;
	auto p=cast(Parameter)d;
	static if(language==silq) if(!p) p=openedParameter(d);
	if(p&&p.scope_) if(auto fd=p.scope_.getFunction()) if(fd.elementOf) return describe(d)~" is not consumed"; // (not a parameter in the source, e.g., `x` in `[dup(x) for x in xs]`)
	if(p) return format("%s `%s` is not consumed (perhaps return it or annotate it `const`)",p.kind,p.getName);
	static if(language==silq) if(d.name&&componentName(d.name.id)) return describe(d)~" is not consumed";
	return describe(d,d.kind)~" is not consumed (perhaps return it)";
}

static if(language==silq)
class ComponentCaptureDecl: VarDecl{ // (the value of a component of an aggregate that a closure accesses while other components of the aggregate are being replaced, or of a slice that contains it: the contexts of the closures around the access, up to the function of the aggregate, hold it instead of the aggregate, see `ast.semantic_.captureComponent`)
	Declaration aggregate; // (the version of the aggregate, which the analysis treats as captured)
	Expression access; // (the component or the slice, in the function of the aggregate, which computes it when it creates the outermost closure)
	this(Identifier name,Declaration aggregate,Expression access){
		super(name);
		this.aggregate=aggregate;
		this.access=access;
		this.isConst_=true;
	}
}

class Parameter: VarDecl{
	this(bool isConst, Identifier name, Expression type){
		super(name); this.dtype=type;
		this.isConst_=isConst;
	}
	override Parameter copyImpl(CopyArgs args){
		auto ofType=sstate==SemState.evaluated&&vtype is dtype; // (a parameter of a function type, see `productTy`)
		auto binder=sstate==SemState.completed&&vtype; // (of an analyzed type of the program, e.g., `n` in `⋃[n:!ℕ]. uint[n]`; analyzed functions are not copied)
		enforce(!args.preserveSemantic||ofType||binder||util.among(sstate,SemState.initial,SemState.error),"TODO");
		auto type=dtype;
		static if(language==silq) if(args.analyzedLambdas&&sstate==SemState.completed&&vtype) type=vtype; // (the analyzed type, e.g., `!𝔹^n₍₅₎` for `y:!𝔹^(x.length)`, where the copy may be analyzed without `x`, see `LambdaExp.copyImpl`)
		auto r=new Parameter(isConst,copyNameImpl(args),type?type.copy(args):type);
		if(args.preserveSemantic&&ofType) r.vtype=r.dtype;
		if(args.preserveSemantic&&binder) r.vtype=vtype;
		r.witnessNames=witnessNames;
		return r;
	}
	override bool isLinear(){
		return !isConst&&(!vtype||!vtype.isClassical());
	}
	override bool isPinned(){
		return isConst_;
	}
	Id[] witnessNames; // (of the witnesses of its union type, which each analysis of the body reuses, see `ast.semantic_.openParameters`)
	VarDecl[] witnesses; // (of a `const` parameter of a union type, defined at the start of the body, which its uses read, see `OpenExp`)
	final VarDecl[] ownWitnesses(){ // (not those of another parameter, see `ast.semantic_.openWithPassedWitnesses`)
		return witnesses.length&&!cast(Parameter)witnesses[0]&&witnesses[0].scope_&&scope_&&witnesses[0].scope_.getFunction() is scope_.getFunction()?witnesses:[];
	}
	Expression[] opened; // (as for `DefineExp`)
	override string toString(){
		static if(language==silq){
			return (isConst?"const ":"moved ")~getName~(vtype?": "~vtype.toString():dtype?": "~dtype.toString():"");
		}else return getName~(vtype?": "~vtype.toString():dtype?": "~dtype.toString():"");
	}
	@property override string kind(){ return "parameter"; }
}

abstract class FixedPointDeclaration: Declaration{
	this(Identifier name){ super(name); }
	bool typeFinal=false;
	FixedPointDeclaration[] dependents=[];
	size_t numUpdatesPending=0;
	int numInferenceRepetitions=0;
	static if(language==silq) Expression lastFtype; // (the type of the function that `ast.semantic_.setFtype` determined last, also across resets of `ftype`)
	bool unsealed=false;
	bool tainted=false;
}

class ToplevelDefinition: FixedPointDeclaration{
	DefineExp definition;
	DefineExp original;
	Expression result;
	VarDecl[] vars;
	int numActiveUpdates=0; // (analyses, together with the following reanalysis of dependents)
	string[] projecting; // (the parts of the value that are being analyzed on demand, see `toplevelProjection`)
	MapSX!(string,Expression) projections; // (the analyzed parts, each analyzed once per analysis of the definition)
	this(DefineExp definition){
		super(null);
		this.definition=definition;
	}
	override ToplevelDefinition copyImpl(CopyArgs args){ assert(0); }
	override string toString(){ return text("toplevel definition `",definition,"`"); }
}

struct LoweredForRange{ // (of the function of a `for` loop over a range that `ast.looplowering` defines, see `FunctionDef.loweredFor`)
	Id left,right; // (the variables for the bounds that the code before the definition defines, the left one updated to the first value of the parameter for the loop variable, unless the step aligns it; the right one is passed as the parameter of the same name, which the condition of the function compares with it)
	int sign; // (of the step: the parameter increases from the first value if it is positive, decreases if it is negative; `0` if it is not known)
	bool leftStrict; // (the parameter is never the value of the left variable: an exclusive bound, unless the variable is updated to the next value)
	bool staticCondition; // (the condition compares the parameter with the right bound, without a branch on the sign of the step)
	bool opCast(T:bool)()const{ return !!right; }
}
static if(language==silq) struct ChangedCapture{ // (see `FunctionDef.changedCaptures`)
	Expression type; // (when the function starts: of the variable where the function is defined, or a weaker one that also has the values that the recursive calls capture)
	Identifier call; // (the function in a recursive call that captures a changed value, the last one that weakened `type` if there is one)
	Expression captured; // (the type of that value)
	bool weakened; // (`type` is weaker than the type of the variable where the function is defined)
}
class FunctionDef: FixedPointDeclaration{
	alias ftypeFinal=typeFinal;
	Parameter[] params;
	bool isTuple;
	bool isSquare=false;
	auto annotation=Annotation.none;
	bool inferAnnotation=false;
	static if(language==silq) bool lowersLoop=false; // (the function of a loop that `ast.looplowering` defines, whose non-`const` parameters the call moves)
	static if(language==silq) LoweredForRange loweredFor; // (the function of a `for` loop over a range: how its first parameter, for the loop variable, relates to the bounds, see `ast.semantic_.loopFunctionFacts`)
	VectorForExp elementOf; // (the function of the elements of a vector comprehension, whose body has the facts at the comprehension and the bounds of its parameter, see `ast.semantic_.comprehensionFacts`)
	FunctionDef typeOwner; // (of a lambda in a type, which has no scope after its analysis: the function whose analysis analyzed it, which is analyzed again in its place when the types that it depends on change, see `ast.semantic_.reanalyzeDependents`)
	Location annotationLoc; // (explicit annotation)
	Expression[Annotation.max+1] weakenedBy; // weakenedBy[a]: why inferred annotation is below `a`
	void weakenAnnotation(Annotation annotation,Expression cause){
		foreach(a;annotation+1..this.annotation+1) if(!weakenedBy[a]) weakenedBy[a]=cause;
		this.annotation=min(this.annotation,annotation);
	}
	Expression rret;
	CompoundExp body_;
	this(Identifier name, Parameter[] params, bool isTuple, Expression rret, CompoundExp body_)in{
		assert(isTuple||params.length==1);
	}do{
		super(name); this.params=params; this.isTuple=isTuple; this.rret=rret; this.body_=body_;
	}
	void copyIntrinsicFieldsFrom(FunctionDef fd){
		// non-semantic fields shared by all copies (see also copyImpl)
		isSquare=fd.isSquare;
		annotation=fd.annotation;
		inferAnnotation=fd.inferAnnotation;
		static if(language==silq) lowersLoop=fd.lowersLoop;
		static if(language==silq) loweredSources=fd.loweredSources;
		static if(language==silq) loweredFor=fd.loweredFor;
		static if(language==silq) orderedRanges=fd.orderedRanges;
		elementOf=fd.elementOf;
		annotationLoc=fd.annotationLoc;
		weakenedBy=fd.weakenedBy;
		attributes=fd.attributes.dup;
	}
	alias copyAnalyzedFieldsFrom=Declaration.copyAnalyzedFieldsFrom;
	void copyAnalyzedFieldsFrom(FunctionDef fd){
		copyAnalyzedFieldsFrom(cast(Declaration)fd);
		copyIntrinsicFieldsFrom(fd);
		ret=fd.ret;
		hasReturn=fd.hasReturn;
		static if(language==psi) retNames=fd.retNames;
		context=fd.context;
		thisVar=fd.thisVar;
		isConstructor=fd.isConstructor;
		sealed=fd.sealed;
		captureAnnotationReady=fd.captureAnnotationReady;
		ftypeFinal=fd.ftypeFinal;
	}
	override FunctionDef copyImpl(CopyArgs args){
		enforce(!args.preserveSemantic||util.among(sstate,SemState.initial,SemState.error),"TODO");
		bool keepsMeanings=args.preserveMeanings||args.preserveSemantic&&sstate==SemState.initial; // (e.g., a loop iteration of a copy with preserved meanings)
		Identifier[] selfReferences; // (recursive references refer to the copy)
		FunctionDef[] nestedDefs;
		if(keepsMeanings){
			if(args.preserveMeanings) args.boundFunctions~=canonicalSource; // (the copy declares its own parameters and locals)
			auto prevPostCopy=args.postCopy;
			args.postCopy=(Expression src,Expression cpy){
				if(prevPostCopy) prevPostCopy(src,cpy);
				if(auto id=cast(Identifier)cpy)
					if(id.meaning&&(id.meaning is this||id.meaning.isSplitFrom(this)))
						selfReferences~=id;
				if(auto nfd=cast(FunctionDef)cpy) nestedDefs~=nfd;
			};
		}
		auto rtype=rret;
		static if(language==silq) if(args.analyzedLambdas&&rret&&sstate==SemState.completed&&ret) rtype=ret; // (the analyzed return type, as for the parameters, see `Parameter.copyImpl`)
		auto r=new FunctionDef(copyNameImpl(args),params.map!(p=>p.copy(args)).array,isTuple,rtype?rtype.copy(args):null,body_?body_.copy(args):null);
		r.copyIntrinsicFieldsFrom(this);
		foreach(id;selfReferences) id.meaning=r;
		if(selfReferences.length){
			import ast.substitute: computeCapturesFromBody;
			foreach(nfd;nestedDefs) computeCapturesFromBody(nfd);
		}
		if(args.preserveMeanings){
			bool mentionsBound(Expression e){
				import ast.type: freeIdentifiers;
				foreach(id;e.freeIdentifiers)
					if(args.isBound(id.meaning))
						return true;
				return false;
			}
			if(!ret||!mentionsBound(ret)) r.ret=ret; // (otherwise recomputed)
			r.hasReturn=hasReturn;
			static if(language==psi) r.retNames=retNames;
		}
		if(keepsMeanings){ // (identifiers with preserved meanings are not looked up again)
			import ast.substitute: computeCapturesFromBody;
			computeCapturesFromBody(r);
			static if(language==silq){
				r.typeofMentions=typeofMentions.dup;
				r.numRecaptured=args.preserveMeanings?0:numRecaptured;
			}
		}
		return r;
	}
	override string toString(){
		string d=isSquare?"[]":"()";
		return "def "~(name?getName:"")~d[0]~join(map!(to!string)(params),",")~(isTuple&&params.length==1?",":"")~d[1]~annotationToString(annotation)~(body_?body_.toStringFunctionDef():";");
	}

	override bool isCompound(){ return true; }
	override bool isLinear(){ return ftype ? !ftype.isClassical() : context && context.vtype != contextTy(true) || capturedDecls.any!(d=>d.isLinear()); } // TODO: ok?
	override Annotation getAnnotation(){ return pure_; }

	override int freeVarsImpl(scope int delegate(Identifier) dg){
		import ast.substitute:functionDefFreeVarsImpl;
		return functionDefFreeVarsImpl(this,dg);
	}
	override int freeIdentifiersImpl(scope int delegate(Identifier) dg){
		return freeVarsImpl(dg);
	}
	override Expression substituteImpl(MapSX!(Id,Expression) subst,TypeTransition* tt){
		import ast.substitute:substituteFunctionDefExp;
		return substituteFunctionDefExp(this,subst,false,tt);
	}

	@property override string kind(){ return "function"; }

	// semantic information
	FunctionScope fscope_;
	bool declaringParameters=false; // (analyzing the types of the parameters)
	DatDecl dataTypeOf=null;
	VarDecl context;
	static if(language==psi) VarDecl contextVal;
	VarDecl thisVar; // for constructors
	MapX!(Declaration,Identifier[]) captures;
	Declaration[] capturedDecls;
	Declaration[] movedCaptures; // (captures consumed from the enclosing scope, in order)
	bool captureAnnotationReady=false;
	bool sealed=false;
	static if(language==silq){
		SetX!Id consumingCaptures; // consumed classical captures
		bool captureReanalysis=false;
		MapSX!(Id,ChangedCapture) changedCaptures; // (the consumed captures that the function can change before it calls itself, by name: a recursive call captures their current values, e.g., `x` in `def f(n:!ℕ){ x:=H(x); if n==0 { return x; } return f(n-1); }`, see `ast.semantic_.captureChanged`)
		bool captureTypesChanged=false; // (the current analysis added some of them or weakened their types: the function is analyzed again)
		size_t numRecaptured=size_t.max; // (the number of captures at the first recursive lookup in the current analysis: its `recaptures` are only those, see `ast.semantic_.capturesRequireAnalysis`; 0 in the first analysis of a copy whose identifiers keep their meanings, which looks nothing up)
		Scope typeBoundary=null; // (of a closure within a type: the scope in which the analysis of the type started)
		bool readsReplacedComponent=false; // (its source reads the component from the aggregate, see `LambdaExp.copyImpl`)
		bool reanalyzedAfterComponentRead=false; // (see `ast.semantic_.functionDefSemantic`)
		ComponentCaptureDecl[] componentCaptures; // (of the components that it and the closures nested in it access, see `ast.semantic_.captureComponent`)
		Declaration[] wholeAggregates; // (of component captures, which its context holds entirely all the same, as it or a closure nested in it accesses a component of them without one, see `ast.semantic_.heldComponents`)
		Declaration[] typeofMentions; // (the variables of enclosing scopes that `typeof` operands in the function mention without capturing them, e.g., `b` in `λ(x:typeof(X(b)))qfree⇒x`, see `ast.reverse.reverseFunction`)
	}
	void addCapture(Declaration meaning,Identifier id)in{
		assert(!!meaning&&(!meaning.isLinear||context&&context.vtype==contextTy(false)));
	}do{
		if(meaning !in captures) capturedDecls~=meaning;
		captures[meaning]~=id;
	}
	static if(language==silq) final Expression startType(Declaration capture){ // (of a capture that a recursive call captures with a changed value, when the function starts; `null` for others)
		if(!changedCaptures.length||!capture.name) return null;
		auto c=changedCaptures.getPtr(capture.name.id);
		return c?c.type:null;
	}
	final bool isConsumedCapture(Declaration capture)in{
		assert(capture in captures);
		assert(!!fscope_);
	}do{
		static if(language==silq) if(capture.name&&capture.name.id in consumingCaptures) return true;
		auto id=captures[capture][0];
		if(!id.meaning||!id.meaning.scope_) return false;
		return id.meaning.scope_.isNestedIn(fscope_);
	}
	@property string contextName()in{assert(!!context,text(this));}do{ return context.getName; }
	final CaptureAnnotation getCaptureAnnotation(){
		bool hasConsumed=false;
		bool hasConst=false;
		foreach(capture;capturedDecls){
			import ast.semantic_:typeForDecl;
			auto type=typeForDecl(capture);
			static if(language==silq) if(auto start=startType(capture)) type=start;
			if(!type||type.isClassical()) continue;
			if(isConsumedCapture(capture)) hasConsumed=true;
			else hasConst=true;
		}
		if(!hasConsumed&&!hasConst) return CaptureAnnotation.none;
		if(!captureAnnotationReady){
			if(hasConsumed) return CaptureAnnotation.moved;
			return CaptureAnnotation.none;
		}
		if(!hasConsumed) return CaptureAnnotation.const_;
		if(!hasConst) return CaptureAnnotation.moved;
		return CaptureAnnotation.once;
	}
	Expression ret; // return type
	private FunTy ftype_;
	@property FunTy ftype(){ return ftype_; }
	@property FunTy ftype(FunTy type){
		ftype_=type;
		if(scope_) scope_.noteType(this); // (see `Scope.typeMentioning`)
		return type;
	}
	override Expression typeNoAnalyze(){ return ftype; }
	void delegate(Expression)[] ftypeCallbacks; // called as soon as ftype has been determined
	bool hasReturn;
	bool isConstructor;
	static if(language==psi) string[] retNames;
	MapSX!(Id,Expression) attributes;

	void seal(){
		sealed=true;
	}
	bool inferringReturnType;
	static if(language==silq) bool returnTypeNarrowed=false; // (the analysis found a return type that the values of earlier `return`s only have under their facts, e.g., `!ℕ^n` for `if n=0{ return []; } return vector(n,0);`: the function is analyzed again with it, as with a declared one, e.g., so that `n` is available at these `return`s, see `ast.semantic_.returnExpSemantic`)
	static if(language==silq) Expression provedReturnType=null; // (the return type from before the early-return elimination, see `ast.looplowering.erpRewrite`: the rewritten code can lose the facts for it, so its returns coerce their values to it)
	CompoundExp origBody_=null;
	// (a return type annotation whose value depends on types that are not final yet, e.g., on the return type of the function itself through the functions that it calls: it is evaluated again in each analysis, and the return type is inferred from its value and from the returned values, but it must be the value of the annotation once the types are final, see `annotationMismatch`)
	Expression annotationSource=null;
	Expression annotationValue=null;
	Scope annotationScope=null;
	bool evaluatingAnnotation=false;
	static if(language==silq) bool openRanges=false, weakenedByRanges=false; // (it has vectors whose lengths depend on whether a range ends before it starts, see `ast.semantic_.endOfRange`; some type is less precise due to that, see `ast.semantic_.compareOrderedRanges`)
	static if(language==silq) bool orderedRanges=false; // (it assumes that no range ends before it starts, see `ast.semantic_.assumeOrderedRanges`)
	static if(language==silq) bool annotationAssumed=false; // (the current analysis of the function relied on annotations that the analysis infers, which can still become weaker, where weaker ones would give other results: calls in types that are `qfree` are not opened into witnesses, see `ast.semantic_.witnessParts`; where it then weakens the annotation of the function, the function is analyzed again, see `ast.semantic_.restartForAnnotation`)
	bool annotationDependsOnInference=false;
	bool nestedAnnotations=false; // (a function that this one defines, directly or not, has such an annotation: this one is analyzed again once its type is final, see `ast.semantic_.semantic`)

	// inference mode
	bool finalPassDone=false;
	SetX!Id loweredConstIds; // for nested loop lowering
	SetX!Id loweredOwnIds; // (of the function of a lowered loop: the variables that it defines from its parameters, which the code in it does not capture from outside, see `CapturingScope.lookupImpl`)
	static if(language==silq) SetX!Id reversedOwnIds; // (of a function that the reversal at run time defines: the names that the code of the reversed function binds to its own parameters and variables only, which the analysis of the copies does not look up outside, see `ast.reverse.reverseFunction` and `CapturingScope.lookupImpl`)
	static if(language==silq) SetX!Declaration loweredSources; // (of the function of a lowered loop: the canonical sources of the variables of the loop that it takes as parameters, see `ast.looplowering.restoreShadowedMeanings`)
	bool keepLoops=false;
	static if(language==silq) bool reversalSource=false; // (a copy of a function that is analyzed again to be reversed: its loops and those of the functions in it are lowered if they contain a `return`, and kept otherwise, with and without `--remove-loops`, see `ast.semantic_.inReversalSource`)
	int erpStage=0; // early-return elimination: 1: analyzing with loops kept, 2: rewritten
	static if(language==silq) int errorsBeforeAnalysis=-1; // (the number of errors reported before the current analysis, see `ast.semantic_.refreshAfterChange`)
	int errorsBeforeBody=-1; // (the number of errors reported before the analysis of the body, see `ast.looplowering.ContinuationRestart`)
	CompoundExp erpOrigBody_=null; // (the body before the early-return elimination rewrote it, see `ast.looplowering.restartForContinuation`)
	bool deferredSpecificityCheck=false;
	void unseal()in{
		assert(sealed);
	}do{
		sealed=false;
		unsealed=true;
	}

	@property Scope realScope(){
		if(!scope_) return null;
		if(isConstructor) return scope_.getDatDecl().scope_;
		return scope_;
	}
	@property bool isNested(){ return !!cast(NestedScope)realScope; }

	@property size_t numArgs(){
		if(!ftype) return 0;
		return ftype.dom.numComponents;
	}

	@property size_t numReturns(){
		if(!ftype) return 0;
		return ftype.cod.numComponents;
	}

	bool boolAttribute(Id attr, bool default_=false) {
		auto p = attributes.getPtr(attr);
		if(!p||!*p) return default_;
		auto val = *p;
		if(!val) return default_;
		auto num = val.asIntegerConstant();
		if(!num) return default_; // TODO
		return num.get() != 0;
	}

	string stringAttribute(Id attr, string default_=null) {
		auto p = attributes.getPtr(attr);
		if(!p) return default_;
		auto e = cast(LiteralExp)*p;
		if(!e) return default_;
		auto str = e.asStringConstant();
		if(!str) return default_; // TODO
		return str.get();
	}

	FunctionDef reversed=null;
	static if(language==silq) FunctionDef reverses=null; // (the function that this one reverses, while the reversal is analyzed, see `ast.reverse.reportMissingInReversal`)
	static if(language==silq) FunctionDef[] reversedFor; // (for calls that take other parameters as inputs, see `ast.reverse.reverseFunction`)
	static if(language==silq) bool separateInputs=false; // (of a function that the reversal at run time defines: each input is a parameter of its own, which the type of the last parameter mentions, see `ast.reverse.reverseFunction`)
	static if(language==silq) bool[] reversedInputs; // (of a function in `reversedFor`: the parameters of the original function that it takes as inputs)
	FunctionDef classicalSlice=null; // (see `ast.reverse.classicalSlice`; the function itself if there is none)
	static if(language==silq) FunctionDef componentParameters=null; // (the version of a function whose single parameter is a tuple which takes its components as parameters, for reversed calls that know it as such a function, see `ast.reverse.constForReversedCall`; the function itself if there is none)
	static if(language==silq) FunctionDef separatedParameters=null; // (see `ast.reverse.SeparatedParameters`; the function itself if there is none)
	bool isMain=false;
}


enum Variance{
	invariant_,
	covariant,
	contravariant,
}

class DatParameter: Parameter{
	Variance variance;
	this(Variance variance, Identifier name, Expression type){
		this.variance=variance;
		super(true,name,type);
	}
	override DatParameter copyImpl(CopyArgs args){
		return new DatParameter(variance,copyNameImpl(args),dtype ? dtype.copy(args) : null);
	}
	override string toString(){
		final switch(variance)with(Variance){
			case invariant_: return super.toString();
			case covariant: return "+"~super.toString();
			case contravariant: return "-"~super.toString();
		}
	}
}

class DatDecl: Declaration{
	AggregateTy dtype;
	bool hasParams;
	DatParameter[] params;
	bool isTuple;
	bool isQuantum;
	CompoundDecl body_;
	this(Identifier name,bool hasParams,DatParameter[] params,bool isTuple,bool isQuantum,CompoundDecl body_)in{
		if(hasParams) assert(isTuple||params.length==1);
		else assert(isTuple&&params.length==0);
	}do{
		super(name);
		this.hasParams=hasParams;
		this.params=params;
		this.isTuple=isTuple;
		this.isQuantum=isQuantum;
		this.body_=body_;
	}
	override DatDecl copyImpl(CopyArgs args){
		return new DatDecl(copyNameImpl(args),hasParams,params.map!(p=>p.copy(args)).array,isTuple,isQuantum,body_.copy(args));
	}
	override string toString(){
		return "dat "~getName~(hasParams?text("[",params.map!(to!string).joiner(","),"]"):"")~(body_?body_.toString():";");
	}

	override bool isCompound(){ return true; }
	override bool isLinear(){ return false; }

	final MapSX!(Id,Expression) getSubst(Expression arg){
		MapSX!(Id,Expression) subst;
		if(isTuple){
			foreach(i,p;params)
				subst[p.getId]=new IndexExp(arg,new LiteralExp(Token(Tok!"0",to!string(i)))).eval();
		}else{
			assert(params.length==1);
			subst[params[0].getId]=arg;
		}
		return subst;
	}

	// semantic information
	int semanticDepth=0; // TODO: get rid of this
	FunctionDef constructor;
	DataScope dscope_;
	VarDecl context;
	MapX!(Declaration,Identifier[]) captures;
	Declaration[] capturedDecls;
	void addCapture(Declaration meaning,Identifier id){
		if(meaning !in captures) capturedDecls~=meaning;
		captures[meaning]~=id;
	}
	@property string contextName()in{assert(!!context);}do{ return context.getName; }
	@property bool isNested(){ return !!cast(NestedScope)scope_; }

	FunctionDef fd;
	FunctionDef toFunctionDef()in{ // TODO: parse DatDecl with params as function with a local DatDecl inside in the first place?
		assert(hasParams&&isSemCompleted());
	}do{
		if(fd) return fd;
		auto fparams=params.map!((dparam){
			auto name=new Identifier(dparam.getId);
			name.loc=dparam.name.loc;
			auto param=mk!Parameter(dparam.loc,dparam.isConst, name, dparam.dtype);
			param.vtype=dparam.vtype;
			assert(dparam.isSemCompleted());
			param.sstate=dparam.sstate;
			return param;
		}).array;
		auto id=mk!Identifier(this.loc,getId);
		id.meaning=this;
		import ast.semantic_:typeForDecl;
		id.type=typeForDecl(this);
		id.setSemCompleted();
		auto ids=fparams.map!((fparam){
			auto id=mk!Identifier(fparam.loc,fparam.getId);
			id.meaning=fparam;
			id.type=fparam.vtype;
			id.setSemCompleted();
			return id;
		}).array;
		Expression arg=ids[0];
		if(isTuple){
			arg=new TupleExp(ids.map!((Expression id)=>id).array);
			arg.loc=ids.length?ids[0].loc.to(ids[$-1].loc):this.loc;
			arg.type=tupleTy(ids.map!(id=>id.type).array);
			arg.setSemCompleted();
		}
		CallExp call=mk!CallExp(id.loc.to(arg.loc),id,arg,true,false);
		import ast.semantic_: ConstResult, InType, expSemContext, callSemantic; // TODO: get rid of this?
		auto ncall=callSemantic(call,expSemContext(null,ConstResult.no,InType.no));
		ncall.setSemCompleted();
		auto ret=new ReturnExp(ncall);
		ret.type=unit;
		ret.setSemCompleted();
		auto bdy=new CompoundExp([ret]);
		bdy.type=unit;
		bdy.setSemCompleted();
		fd=new FunctionDef(null, fparams, isTuple, null, bdy);
		fd.loc=this.loc;
		fd.dataTypeOf=this;
		fd.isSquare=true;
		fd.annotation=pure_;
		fd.scope_=this.scope_;
		fd.ftype=cast(ProductTy)id.type;
		assert(fd.ftype);
		assert(!captures.length,"nested dat decl not supported");
		fd.fscope_=new FunctionScope(this.dscope_.parent,fd);
		foreach(fparam; fparams) {
			fparam.scope_ = fd.fscope_;
		}
		foreach(pid; ids) pid.scope_ = fd.fscope_;
		fd.context=this.context;
		fd.ret=fd.ftype.cod;
		assert(isType(fd.ret));
		fd.hasReturn=true;
		static if(language==psi) fd.retNames=["r"];
		fd.setSemCompleted();
		return fd;
	}
}

class ImportExp: Declaration{
	Expression[] e;
	this(Expression[] e){
		super(null);
		this.e=e;
	}
	override ImportExp copyImpl(CopyArgs args){
		return new ImportExp(e.map!(e=>e.copy(args)).array);
	}
	static string getPath(Expression e){
		static string doIt(Expression e){
			import util.path;
			if(auto i=cast(Identifier)e) return i.name;
			if(auto f=cast(BinaryExp!(Tok!"."))e) return buildPath(doIt(f.e1),doIt(f.e2));
			assert(0);
		}
		return doIt(e);
	}
	override @property string kind(){ return "import declaration"; }
	override string toString(){ return "import "~e.map!(to!string).join(","); }
	override bool isLinear(){ return false; }
}


// special declarations used during semantic analysis

abstract class DeadDecl: Declaration{
	bool sameExplanation(DeadDecl other){ return this is other; }
	this(Identifier name){
		super(name);
	}
	override DeadDecl copyImpl(CopyArgs cargs){
		return this; // TODO: ok?
	}
	bool reportUndefinedIdentifier(Identifier id,Scope sc){ return false; }
	bool reportRedefinition(Declaration decl,Scope sc){ return false; }
	bool consumedByError(){ return false; } // (by an erroneous use, after which the uses of the variable are erroneous, see `ConsumedDecl.reportUndefinedIdentifier`)
	bool wasAvailable(){ return true; } // (on every path, before something consumed it, see `ast.semantic_.undefinedIdentifierError`)
	abstract void explain(string kind,Scope sc);
}

class ConsumedDecl: DeadDecl{
	override bool sameExplanation(DeadDecl other){
		auto o=cast(ConsumedDecl)other;
		return o&&typeid(o) is typeid(this)&&o.use is use;
	}
	Identifier use;
	static if(language==silq) bool synthesized=false; // (by a forget that the analysis synthesized, which the analysis of a copy repeats, see `ast.semantic_.lengthWithoutUse`)
	this(Declaration decl,Identifier use)in{
		assert(!!use);
	}do{
		super(decl.name);
		this.type=decl.type;
		this.use=use;
	}
	override void explain(string kind,Scope sc){ explainConsumption(kind,use,sc); }
	protected final void explainConsumption(string kind,Identifier use,Scope sc){
		import std.format:format;
		static if(language==silq){
			import ast.callfailure:isCapture,consumptionReason;
			if(kind=="previous declaration"&&use.meaning&&isCapture(use.meaning,sc)) kind="capture";
			auto reason=consumptionReason(use,sc);
		}else auto reason="";
		static if(language==silq) if(use.meaning&&use.meaning.name) if(auto component=componentName(use.meaning.name.id)) return sc.note(format("component `%s` consumed here%s",component,reason),use.loc);
		sc.note(format("%s `%s` consumed here%s",kind,use.meaning,reason),use.loc);
	}
	override bool consumedByError(){ return use.erroneousUse; }
	static if(language==silq)
	override bool reportUndefinedIdentifier(Identifier id,Scope sc){
		import std.format:format;
		if(use.erroneousUse) return true;
		if(!use.meaning) return false;
		auto blocking=sc.blockingComponentReplacement(use.meaning);
		if(!blocking) return false; // (consumed by a conversion whose result has components that are being replaced)
		sc.error(format("cannot access aggregate `%s` while its components are being replaced",use.meaning.getName),id.loc);
		sc.note("replaced component is here",blocking.location.loc);
		return true;
	}
	static if(language==silq)
	override bool reportRedefinition(Declaration decl,Scope sc){
		return use.meaning&&sc.blockedRedefinitionError(decl,use.meaning);
	}
	override string toString(){
		return text("consumed(",super.toString(),",",use.loc,")");
	}
}

class OutOfScopeDecl: ConsumedDecl{
	Identifier cause;
	Identifier dupUse;
	bool merged; // (`cause` stands for the conditional whose merge made the dependency unknown)
	bool diverged; // (the merge of one branch after branches that diverge, whose merged versions do not depend on each other, see `Scope.merge`)
	bool keptValue; // (the merge of versions of the dependency that all keep its value from before the conditional, see `BlockScope.keptValues`)
	bool keptAfterAbort; // (`keptValue`, where an abort consumed it, see `BlockScope.keptAfterAbort`)
	override bool sameExplanation(DeadDecl other){
		auto o=cast(OutOfScopeDecl)other;
		return o&&o.use is use&&o.cause is cause&&o.dupUse is dupUse&&o.merged==merged&&o.diverged==diverged&&o.keptValue==keptValue&&o.keptAfterAbort==keptAfterAbort;
	}
	this(Declaration decl,Identifier use,Identifier cause,Identifier dupUse=null,bool merged=false,bool diverged=false,bool keptValue=false,bool keptAfterAbort=false)in{
		assert(!!cause);
	}do{
		super(decl,use);
		this.cause=cause;
		this.dupUse=dupUse;
		this.merged=merged;
		this.diverged=diverged;
		this.keptValue=keptValue;
		this.keptAfterAbort=keptAfterAbort;
	}
	override void explain(string kind,Scope sc){
		import std.format:format;
		static bool endsAfter(Location a,Location b){ return a.rep.ptr+a.rep.length>b.rep.ptr+b.rep.length; }
		if(dupUse&&endsAfter(use.loc,dupUse.loc)){
			sc.note(format("%s `%s` went out of scope here",kind,use.meaning),use.loc);
			sc.note(format("`%s` was used in a consuming position here",dupUse.name),dupUse.loc);
		}else explainConsumption(kind,dupUse?dupUse:use,sc); // (a later use that does not follow it in the program is, e.g., the condition of `if v { t:=v; }`, which is evaluated again after the branches)
		if(merged&&diverged) sc.note(format("`%s` not recomputable after this conditional, which merges its dependency `%s` after a branch that diverges",use.name,cause.name),cause.loc);
		else if(merged&&keptValue) sc.note(format("`%s` not recomputable after this conditional, which merges its dependency `%s` after %s on some path",use.name,cause.name,keptAfterAbort?"an abort":"a `return`"),cause.loc);
		else if(merged) sc.note(format("`%s` not recomputable after this conditional, which redefines its dependency `%s` on some path",use.name,cause.name),cause.loc);
		else sc.note(format("`%s` not recomputable after dependency `%s` was consumed here",use.name,cause.name),cause.loc);
	}
	override string toString(){
		return text("outOfScope(",super.toString(),",",cause.loc,")");
	}
}

class EarlyForgottenDecl: DeadDecl{
	Declaration decl;
	Declaration consumed;
	Identifier use;
	string action="consume";
	EarlyForgottenDecl reportVia=null;
	this(Declaration decl,Declaration consumed,Identifier use)in{
		assert(!!decl&&!!consumed&&!!use);
	}do{
		super(decl.name);
		this.type=decl.type;
		this.decl=decl;
		this.consumed=consumed;
		this.use=use;
	}
	override bool reportUndefinedIdentifier(Identifier id,Scope sc){
		import std.format:format;
		import ast.semantic_:typeDependency;
		if(reportVia) return reportVia.reportUndefinedIdentifier(id,sc);
		if(isSemError()) return true;
		setSemForceError();
		static if(language==silq) if(!imported!"ast.semantic_".openBeforeDependents(consumed,[decl],sc)) imported!"ast.semantic_".copyForTypes(consumed,use.loc,[decl],sc);
		sc.error(format("cannot %s `const` %s `%s`",action,consumed.kind,use.displayName),use.loc);
		sc.note(format("`%s` cannot be consumed because the %s of live %s `%s` depends on it",consumed.name,typeDependency(decl,consumed),decl.kind,decl.getName),decl.loc);
		return true;
	}
	override void explain(string kind,Scope sc){
		import std.format:format;
		if(isSemError()) return; // report only once
		setSemForceError();
		sc.note(format("%s `%s` consumed here",kind,decl),use?use.loc:decl.loc);
	}
	override string toString(){
		return text("earlyForgotten(",super.toString(),",",use?text(use.loc):"<?>",")");
	}
}

class LoopForgottenDecl: DeadDecl{ // (a variable of the body of a `do`-`while` loop that the next iteration can only forget at its last use)
	Declaration decl;
	this(Declaration decl){
		super(decl.name);
		this.type=decl.type;
		this.decl=decl;
	}
	override void explain(string kind,Scope sc){
		import std.format:format;
		sc.note(format("%s `%s` is forgotten within the loop, as the next iteration cannot keep it",kind,decl.getName),decl.loc);
	}
	override string toString(){
		return text("loopForgotten(",super.toString(),")");
	}
}

class EarlyReturnForgottenDecl: ConsumedDecl{
	Declaration decl;
	ReturnExp ret;
	this(Declaration decl,Identifier use,ReturnExp ret)in{
		assert(!!ret);
	}do{
		super(decl,use);
		this.decl=decl;
		this.ret=ret;
	}
	override bool reportUndefinedIdentifier(Identifier id,Scope sc){
		import std.format:format;
		auto source=decl.canonicalSource;
		if(isSemError()||source.isSemError()) return true; // (report only once, also for the later iterations of a loop)
		setSemForceError();
		static if(language==silq) auto refreshes=imported!"ast.semantic_".refreshAfterChange(decl,sc,ret);
		else enum refreshes=false;
		sc.error(notConsumedMessage(decl),decl.loc);
		if(!refreshes&&!cast(Parameter)source) source.setSemForceError();
		static if(language==silq) foreach(l;ret.lostDependencies) if(l[0]==decl.getId&&l[1].getId!=l[0]){
			sc.note(format("`%s` depends on `%s`, which is consumed here",displayName(decl),displayName(l[1])),l[2].loc);
			break;
		}
		sc.note("at function return",ret.loc);
		sc.note(format("`%s` cannot be forgotten before the conditional, as it is used again here",decl.getName),id.loc);
		return true;
	}
	override void explain(string kind,Scope sc){
		import std.format:format;
		sc.note(format("%s `%s` forgotten here, before a conditional with an early return",kind,use.meaning),use.loc);
		sc.note("early return is here",ret.loc);
	}
	override string toString(){
		return text("earlyReturnForgotten(",super.toString(),",",ret.loc,")");
	}
}
class IllegalConsumedDecl: ConsumedDecl{
	EarlyForgottenDecl earlyForgotten;
	this(Declaration decl,Identifier use,EarlyForgottenDecl earlyForgotten)in{
		assert(!!earlyForgotten);
	}do{
		super(decl,use);
		this.earlyForgotten=earlyForgotten;
	}
	override bool reportUndefinedIdentifier(Identifier id,Scope sc){
		return earlyForgotten.reportUndefinedIdentifier(id,sc);
	}
}

class DeadMerge: DeadDecl{
	bool quantumControl;
	size_t numBranches=2;
	bool declaredBefore=true; // (before the statement whose paths are merged)
	bool unconsumed=false; // (reported by the merge, e.g., `q` for `if c{ measure(q); }`: not again for the statements around it)
	Declaration goneMention; // (a `const` local of a branch that the type mentions)
	private Declaration localDeclaration(out string where){ // (of a variable that only the statement declares, on some path or in a loop, whose name is `where`, e.g., `x` for `for i in 0..3 { x:=i; }`, or `null`)
		import ast.scope_:BlockScope;
		if(declaredBefore||!mergedFrom.length) return null;
		foreach(d;mergedFrom) if(auto dm=cast(DeadMerge)d) if(auto r=dm.localDeclaration(where)) if(where) return r; // (e.g., of an earlier iteration)
		Declaration decl=mergedFrom[0];
		if(cast(LoopForgottenDecl)decl) return null; // (it explains itself)
		if(auto cd=cast(ConsumedDecl)decl) if(cd.use.meaning) decl=cd.use.meaning;
		while(decl.splitFrom) decl=decl.splitFrom;
		for(auto s=decl.scope_;s&&s !is scope_;s=s.parentScope()) if(auto bs=cast(BlockScope)s){
			if(bs.isLoopBody) where="loop";
			else static if(language==silq) if(bs.isWithTransformation) where="transformation of a `with` statement";
		}
		return where||mergedFrom.length<numBranches?decl:null;
	}
	override bool wasAvailable(){
		string where;
		return declaredBefore||!localDeclaration(where)&&mergedFrom.all!(d=>!!cast(DeadDecl)d);
	}
	private bool explainLocal(Scope sc){
		import std.format:format;
		string where;
		auto decl=localDeclaration(where);
		if(!decl||!where&&mergedFrom.length!=1) return false;
		sc.note(where?format("`%s` is declared within the %s, so it is not available after it",decl.getName,where):"declared on only one path",decl.loc);
		return true;
	}
	this(Identifier name){
		super(name);
	}
	override bool reportUndefinedIdentifier(Identifier id,Scope sc){
		if(mergedFrom.length<numBranches&&mergedFrom.any!(d=>d.isSemError())) return true;
		bool handled=false;
		foreach(d;mergedFrom)
			if(auto dd=cast(DeadDecl)d)
				handled=dd.reportUndefinedIdentifier(id,sc)||handled;
		return handled;
	}
	override bool reportRedefinition(Declaration decl,Scope sc){
		SetX!DeadDecl visited;
		return reportRedefinitionImpl(decl,sc,visited);
	}
	override bool consumedByError(){ // (in a branch, also within a loop or a branch of the branch, whose merge is dead, e.g., `q` for `if c==0 { repeat 2 { t:=tqx(q); } }`)
		SetX!DeadDecl visited;
		return consumedByErrorImpl(visited);
	}
	private bool consumedByErrorImpl(ref SetX!DeadDecl visited){
		if(unconsumed) return true;
		foreach(d;mergedFrom){
			auto dd=cast(DeadDecl)d;
			if(!dd||dd in visited) continue;
			visited.insert(dd);
			if(auto dm=cast(DeadMerge)dd){
				if(dm.consumedByErrorImpl(visited)) return true;
			}else if(dd.consumedByError()) return true;
		}
		return false;
	}
	private bool reportRedefinitionImpl(Declaration decl,Scope sc,ref SetX!DeadDecl visited){
		foreach(d;mergedFrom){
			auto dd=cast(DeadDecl)d;
			if(!dd||dd in visited) continue;
			visited.insert(dd);
			if(auto dm=cast(DeadMerge)dd){
				if(dm.reportRedefinitionImpl(decl,sc,visited)) return true;
			}else if(dd.reportRedefinition(decl,sc)) return true;
		}
		return false;
	}
	override void explain(string kind,Scope sc){
		import std.format:format;
		import ast.semantic_:typeForDecl;
		assert(mergedFrom.length!=0);
		if(explainLocal(sc)) return;
		auto deadDecls=mergedFrom.map!(d=>cast(DeadDecl)d).filter!(d=>!!d).array;
		if(deadDecls.length){
			DeadDecl[] explained;
			foreach(dd;deadDecls){
				if(explained.any!(e=>e.sameExplanation(dd))) continue;
				explained~=dd;
				dd.explain(kind,sc); // TODO: good?
			}
			return;
		}
		if(goneMention){
			sc.note(format("declared with type `%s` here",typeForDecl(mergedFrom[0])),mergedFrom[0].loc);
			sc.note(format("`const` variable `%s` is not visible after its block",goneMention.getName),goneMention.loc);
		}else if(mergedFrom.length==1){
			sc.note("declared on only one path",mergedFrom[0].loc);
		}else if(mergedFrom.length<numBranches){
			foreach(d;mergedFrom){
				auto type=typeForDecl(d);
				sc.note("declared on this path",d.loc);
			}
			auto d=mergedFrom[$-1];
			sc.note("however, not declared on all paths",d.loc);
		}else if(mergedFrom.length==numBranches){
			Expression common=bottom;
			foreach(d;mergedFrom){
				auto type=typeForDecl(d);
				if(type) common=common?joinTypes(common,type):null;
			}
			if(quantumControl){
				bool ok=false;
				foreach(d;mergedFrom){
					auto type=typeForDecl(d);
					if(!type||isEmpty(type)) continue; // (e.g., the version after an erroneous assignment)
					if(!isType(type.getQuantum)){
						sc.note(format("declaration under quantum `if` has type `%s` which cannot be promoted to quantum",type),d.loc);
						if(type.isSubtype(ℤt(true))){
							sc.note("did you mean to use `int[n]` or `uint[n]`, with explicit bit width `n`?",d.loc);
						}else if(cast(ArrayTy)type){
							sc.note("quantum-dependent tuple length not yet supported",d.loc);
						}else if(cast(FunTy)type){
							sc.note("quantum-dependent closures not yet supported",d.loc);
						}
						ok=true;
						break; // TODO: good?
					}
				}
				if(ok) return;
				if(common&&!common.getQuantum){
					foreach(d;mergedFrom){
						auto type=typeForDecl(d);
						sc.note(format("declared with type `%s` here",type),d.loc);
					}
					auto d=mergedFrom[$-1];
					sc.note(format("declarations under quantum `if` have common type `%s` which cannot be promoted to quantum",common),d.loc);
					if(cast(ArrayTy)common){
						sc.note("quantum-dependent tuple length not yet supported",d.loc);
					}else if(cast(FunTy)type){
						sc.note("quantum-dependent closures not yet supported",d.loc);
					}
					return;
				}
			}
			if(!common){
				foreach(d;mergedFrom){
					auto type=typeForDecl(d);
					sc.note(format("declared with type `%s` here",type),d.loc);
				}
				auto d=mergedFrom[$-1];
				static if(language==silq){
					import ast.semantic_:differOnlyInWidths;
					auto type=typeForDecl(d);
					if(quantumControl&&type&&mergedFrom.all!((e){ auto t=typeForDecl(e); return t&&differOnlyInWidths(t,type); })){
						sc.note("quantum-dependent bit width not yet supported",d.loc);
						return;
					}
				}
				sc.note("declarations on different paths have incompatible types",d.loc);
			}
		}
	}
	override string toString(){
		return text("deadMerge(",super.toString(),")");
	}
}

bool isConstLocal(Declaration decl){
	auto vd=cast(VarDecl)decl;
	return vd&&!cast(Parameter)vd&&vd.isConst_;
}
