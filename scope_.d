// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.scope_;
import astopt;

import std.format, std.conv, std.range, std.algorithm;
import util.tuple:Q=Tuple,q=tuple;
import ast.lexer, ast.expression, ast.declaration, ast.type, ast.error;
import util, util.hashtable: HashMap, PersistentMap, Storage;

alias SymbolTable=PersistentMap!(Id,Declaration,(a,b)=>a==b,hashOf,symbolProperties); // (the copies for nested scopes share the entries that did not change; `liveValues` skips the dead entries, which accumulate in long scopes)
enum SymbolProperty:ubyte{
	live=1,
	notFixedClassical=2, // (live, and not a classical variable whose type mentions no variables, which stays classical, see `Scope.close`)
}
ubyte symbolProperties(Declaration d){
	static bool quantum(Expression type){ // (as `hasQuantumComponent`, but without its lookup for the usual kinds of types)
		if(type.type is qtypeTy) return true;
		if(type.type is ctypeTy) return false;
		return hasQuantumComponent(type);
	}
	if(auto vd=cast(VarDecl)d){
		auto type=vd.vtype;
		if(type&&type.isSemEvaluated()&&!quantum(type)&&!type.freeIdentifiers.any!(id=>!!id.meaning)) return SymbolProperty.live;
		return SymbolProperty.live|SymbolProperty.notFixedClassical;
	}
	return cast(DeadDecl)d?0:SymbolProperty.live|SymbolProperty.notFixedClassical;
}

struct Dependency{
	bool isTop;
	SetX!Declaration dependencies;
	Declaration lostVar; // (if `isTop`: a consumed value it depended on, if known)
	Identifier lostAt; // (where `lostVar` was consumed)
	void joinWith(Dependency rhs){
		if(isTop){
			if(!lostVar&&rhs.isTop&&rhs.lostVar){ // (the consumption that explains it, e.g., in another branch of a merge)
				lostVar=rhs.lostVar;
				lostAt=rhs.lostAt;
			}
			return;
		}
		if(rhs.isTop){
			this=rhs;
			return;
		}
		foreach(x;rhs.dependencies)
			dependencies.insert(x);
	}
	void remove(Declaration decl){
		dependencies.remove(decl);
	}
	void replace(Declaration decl, Dependency rhs, Identifier consumedAt=null){
		if(decl !in dependencies) return;
		dependencies.remove(decl);
		if(rhs.isTop&&consumedAt) rhs.lose(decl,consumedAt);
		joinWith(rhs);
	}
	void lose(Declaration decl,Identifier consumedAt)in{ // (a value depended on `decl`, which `consumedAt` consumes and which has this dependency itself: the later one of the consumptions explains why it cannot be uncomputed, e.g., that of `w` for `t` in `b:=X(b); t:=w=1; w+=1;` after `w:=0:uint[2]; if b{ w+=1; }`, but that of `x` for `X(z)` in `z:=dup(x); if X(z){ return x; }`)
		assert(isTop);
	}do{
		if(lostVar&&(lostByError()||!lostAt||consumedAt.loc.rep.ptr<=lostAt.loc.rep.ptr||decl.name&&decl.name.name.startsWith("__"))) return; // (not a temporary)
		lostVar=decl;
		lostAt=consumedAt;
	}
	void replace(Declaration decl,Declaration ndecl){
		if(decl in dependencies){
			dependencies.remove(decl);
			dependencies.insert(ndecl);
		}
	}
	Dependency dup(){
		return Dependency(isTop, dependencies.dup, lostVar, lostAt);
	}
	bool lostByError(){ return isTop&&lostAt&&lostAt.erroneousUse; } // (error recovery: an erroneous use consumed what it depended on, see `dependencyLostByError`)
	private Q!(bool,SetX!Id) getIds(){
		SetX!Id result;
		foreach(decl;dependencies){
			auto id=decl.getId;
			if(id==Id()) continue;
			assert(id !in result);
			result.insert(id);
		}
		return q(isTop,result);
	}
	bool matches(Dependency rhs){ // TODO: make faster?
		auto ids=getIds,rids=rhs.getIds;
		return ids==rids;
	}
}

struct Dependencies{
	private alias Table=PersistentMap!(Declaration,Dependency*,(a,b)=>a is b,(a)=>a.toHash()); // (an entry is not changed in place: a change replaces it)
	private alias Keys=PersistentMap!(Declaration,bool,(a,b)=>a is b,(a)=>a.toHash());
	private alias Index=PersistentMap!(Declaration,Keys,(a,b)=>a is b,(a)=>a.toHash());
	private static final class State{
		Table table; // (the copies for nested scopes share the entries that did not change)
		Index mentionedBy; // (for each declaration, the variables whose dependencies mention it)
		Keys nontrivial; // (the variables whose dependencies mention some variable)
	}
	private State state; // (apart from the scope, which then stays within its size class of the garbage collector; a copy shares it, see `dup`)
	private @property ref Table table(){ if(!state) state=new State; return state.table; }
	private @property ref Index mentionedBy(){ if(!state) state=new State; return state.mentionedBy; }
	private @property ref Keys nontrivial(){ if(!state) state=new State; return state.nontrivial; }
	private static bool isNontrivial(ref Dependency v){ return !v.isTop&&v.dependencies.length; }
	private static Dependency* box(Dependency v){
		auto r=new Dependency;
		*r=v;
		return r;
	}
	private void addIndex(Declaration x,Declaration k){
		auto s=mentionedBy.get(x,Keys.init);
		s[k]=true;
		mentionedBy[x]=s;
	}
	private void removeIndex(Declaration x,Declaration k){
		auto s=mentionedBy.get(x,Keys.init);
		if(k !in s) return;
		s.remove(k);
		if(s.length) mentionedBy[x]=s;
		else mentionedBy.remove(x);
	}
	private void reindex(Declaration k,Dependency* old,ref Dependency nv){ // (`old`: the entry for `k` before, if any)
		if(old&&!old.isTop) foreach(x;old.dependencies) if(nv.isTop||x !in nv.dependencies) removeIndex(x,k);
		if(!nv.isTop) foreach(x;nv.dependencies) if(!old||old.isTop||x !in old.dependencies) addIndex(x,k);
		auto was=old&&isNontrivial(*old),now=isNontrivial(nv);
		if(was==now) return;
		if(now) nontrivial[k]=true;
		else nontrivial.remove(k);
	}
	Declaration[] nontrivialKeys(){ // (the variables whose dependencies mention some variable)
		Declaration[] r;
		nontrivial.eachKey((Declaration k){ r~=k; });
		return r;
	}
	bool tracked(Declaration decl){ pragma(inline,true); return !!(decl in table); }
	@property size_t numChanges(){ return table.numChanges; } // (equal for a copy and the table it was copied from while neither changes)
	void startLog(Declaration[] initial=null){ table.startLog(initial); }
	void stopLog(){ table.stopLog(); }
	@property bool isLogging(){ return table.isLogging; }
	@property Declaration[] changeLog(){ return table.changeLog; } // (see `PersistentMap.changeLog`)
	Dependency getCopy(Declaration decl){ return table[decl].dup; }
	private static bool same(ref Dependency a,ref Dependency b){
		return a.isTop==b.isTop&&a.lostVar is b.lostVar&&a.lostAt is b.lostAt&&a.dependencies==b.dependencies;
	}
	Dependency get(Declaration decl){
		auto v=*table[decl];
		return v.dependencies.isSmall?v:v.dup; // (the caller cannot change the entry, which the copies share)
	}
	Declaration[] keys(){ return table.keys; }
	void set(Declaration decl,Dependency dep){
		Dependency* old;
		table.tryGet(decl,old);
		reindex(decl,old,dep);
		table[decl]=box(dep);
	}
	void remove(Declaration decl){
		Dependency* old;
		if(table.tryGet(decl,old)){
			auto top=Dependency(true);
			reindex(decl,old,top);
		}
		table.remove(decl);
	}
	Declaration[] mentioning(Declaration decl){ // (the variables whose dependencies mention `decl`, in the order of the table)
		auto s=mentionedBy.peek(decl);
		if(!s) return null;
		Q!(size_t,Declaration)[] r;
		s.eachKey((Declaration k){
			size_t pos;
			auto found=table.tryGetPosition(k,pos);
			assert(found);
			r~=q(pos,k);
		});
		sort!"a[0]<b[0]"(r);
		return r.map!(x=>x[1]).array;
	}
	void update(scope void delegate(Declaration,ref Dependency) dg){ updateKeys(dg,table.keys); } // (of all variables)
	void updateKeys(scope void delegate(Declaration,ref Dependency) dg,Declaration[] keys){ // (of the variables `keys` that have entries)
		foreach(k;keys){
			Dependency* v;
			if(!table.tryGet(k,v)) continue;
			auto nv=v.dup;
			dg(k,nv);
			if(!same(nv,*v)) set(k,nv);
		}
	}
	void joinWith(ref Dependencies rhs){ joinWithKeys(rhs,table.keys); }
	void joinWithKeys(ref Dependencies rhs,Declaration[] keys){ // (of the variables `keys` that have entries in both)
		foreach(k;keys){
			Dependency* v,r;
			if(!table.tryGet(k,v)||!rhs.table.tryGet(k,r)) continue;
			auto nv=v.dup;
			nv.joinWith(*r);
			if(k in nv.dependencies) nv=Dependency(true); // TODO: get rid of this
			if(!same(nv,*v)) set(k,nv);
		}
	}
	void pushUp(Declaration removed, bool keep, Identifier consumedAt=null)in{
		assert(removed in table,text(removed," ",removed.loc," ",toString()));
	}do{
		Dependency x=*table[removed];
		if(!keep) remove(removed);
		foreach(k;mentioning(removed)){
			auto v=table[k].dup;
			v.replace(removed, x, consumedAt);
			if(k in v.dependencies)
				v=Dependency(true); // TODO: get rid of this
			set(k,v);
		}
	}
	void replace(Declaration decl,Declaration ndecl)in{
		assert(decl in table,text(decl.loc," ",toString()));
		assert(ndecl !in table,text(ndecl.loc," ",toString()));
	}do{
		replaceInDependencies(decl,ndecl);
		set(ndecl,*table[decl]);
		remove(decl);
	}
	void replaceInDependencies(Declaration decl,Declaration ndecl,Declaration except=null){ // (in those of all variables except `except`)
		foreach(k;mentioning(decl)){
			if(k is except) continue;
			auto v=table[k].dup;
			v.replace(decl,ndecl);
			set(k,v);
		}
	}
	void merge(Declaration decl,Declaration ndecl)in{ // (`ndecl` is another version of the variable of `decl`)
		assert(decl in table&&ndecl in table);
	}do{
		auto dep=*table[decl];
		remove(decl);
		auto changed=mentioning(decl);
		foreach(k;changed){
			auto v=table[k].dup;
			v.replace(decl,ndecl);
			set(k,v);
		}
		auto nv=table[ndecl].dup;
		nv.joinWith(dep);
		set(ndecl,nv);
		foreach(k;chain(changed,only(ndecl))){ // (only these can come to mention themselves)
			auto v=table[k];
			if(k in v.dependencies)
				set(k,Dependency(true)); // TODO: get rid of this
		}
	}
	void substitute(Declaration decl,Dependency dep){ // substitute `decl` by `dep` inside all tracked sets (`decl` itself has no entry)
		foreach(k;mentioning(decl)){
			auto v=table[k].dup;
			v.replace(decl,dep);
			if(k in v.dependencies)
				v=Dependency(true); // TODO: get rid of this
			set(k,v);
		}
	}
	Dependencies dup(){
		Dependencies r;
		r.state=new State;
		r.state.table=table.dup;
		r.state.mentionedBy=mentionedBy.dup;
		r.state.nontrivial=nontrivial.dup;
		return r;
	}
	bool canForget(Declaration decl)in{
		assert(decl in table||decl.isSemError(),text(decl," ",toString()));
	}do{
		if(decl !in table) return true;
		return !table[decl].isTop;
	}
	void clear(){
		table.clear();
		mentionedBy.clear();
		nontrivial.clear();
	}
	private HashMap!(Id,typeof(Dependency.getIds()),(a,b)=>a is b,(a)=>a.toHash) getIds(){
		typeof(return) result;
		foreach(decl,dependency;table){
			auto id=decl.getId;
			if(id==Id()) continue;
			assert(id !in result,text(decl," ",toString()," ",result));
			result[id]=dependency.getIds();
		}
		return result;
	}
	bool matches(Dependencies rhs){ // (as `getIds==rhs.getIds`: the entries that the tables share give the same identifiers, and each identifier has at most one entry in a table)
		Declaration[] keys;
		table.eachDifference(rhs.table,(Declaration k){ keys~=k; });
		typeof(getIds()) ids,rids;
		foreach(k;keys){
			auto id=k.getId;
			if(id==Id()) continue;
			if(auto v=table.peek(k)) ids[id]=(*v).getIds();
			if(auto v=rhs.table.peek(k)) rids[id]=(*v).getIds();
		}
		return ids==rids;
	}
	string toString(){
		string r="[";
		foreach(k,v;table) r~=text(k,":",*v)~", ";
		if(r.length>2) r=r[0..$-2];
		return r~"]";
	}
}

struct DummyWitnessContext{
	MapX!(Declaration,Declaration) dummies; // candidate -> dummy placeholder
	MapX!(Declaration,Declaration) results; // candidates witnessed so far
	MapSX!(Declaration,Dependency) consumedDeps; // dependency each decl had when it was consumed while this context was active
	SetX!Id[] nestedLoopCarried; // the loop-carried candidates of each nested quantum loop analyzed while this context was active
	Q!(Id,Dependency)[] nestedLoopEntries; // their dependencies at the loop headers, which their versions after the lowered nested loops have as well, also where no iteration reads them, e.g., `x` for `x=dup(y); do{ x=0:𝔹; … }while c;`
	Dependency[] reconstructed; // dependencies of quantum guards whose inputs change while borrowed, and of variables that recomputed temporaries depend on (see `noteImplicitDupCancelled`)
	size_t order; // (of the implicit duplications and the recomputed temporaries below)
	MapX!(Identifier,size_t) dupOrder; // implicit duplications
	Q!(size_t,SetX!Id)[] recomputed; // variables that temporaries forgotten by recomputation depend on
}

import ast.lastuse;
string withoutPrimes(string msg){ // (the names of renamed variables in backquotes as in the source, e.g., `n` for `n'`, unless the message also mentions another variable of that name)
	import std.string: indexOf;
	import std.uni: isAlphaNum;
	import std.utf: decode;
	if(msg.indexOf('\'')==-1) return msg;
	MapSX!(string,string) names; // (without and with the primes, or the empty string if they are ambiguous)
	string replaced(bool search){
		string r;
		size_t copied=0;
		bool code=false;
		for(size_t i=0;i<msg.length;){
			auto start=i;
			bool isWord(dchar c){ return isAlphaNum(c)||c=='_'||c>='₀'&&c<='₎'; }
			auto c=decode(msg,i);
			if(c=='`') code=!code;
			if(!code||!isWord(c)) continue;
			for(auto next=i;next<msg.length;i=next) if(!isWord(decode(msg,next))) break;
			auto end=i;
			while(i<msg.length&&msg[i]=='\'') i++;
			auto name=msg[start..end],full=msg[start..i];
			if(search){
				auto known=names.getPtr(name);
				names[name]=known&&*known!=full?"":full;
			}else if(i!=end&&names[name].length&&Id.intern(full) !in Id.primed){
				r~=msg[copied..end];
				copied=i;
			}
		}
		return r~msg[copied..$];
	}
	replaced(true);
	return replaced(false);
}
enum Lookup{
	consuming,
	constant,
	probing,
	probingWithCapture,
}

static if(language==silq)
final class AbortingBranchEnd{ // (the versions of the variables at the end of a branch that aborts, before it is closed, see `continueAbortingBranches`)
	SymbolTable table;
	SetX!Id droppable; // (quantum variables of the branch that it can forget, also at their last uses, e.g., `q` for `q:=dup(b); b:=fail(b);`)
	Id[] fresh; // (the variables that the branch defines, which are not from outside)
	MapX!(Id,Dependency) dependencies; // (of the versions of the variables)
	this(BlockScope bs){
		import ast.semantic_: typeForDecl;
		table=bs.rnsymtab.dup;
		void note(Declaration d,bool own=false){
			auto type=typeForDecl(d);
			auto tracked=bs.dependencyTracked(d);
			auto dep=tracked?bs.getDependency(d).dup:Scope.getDefaultDependency(d);
			dependencies[d.getId]=dep;
			if(!type||type.isClassical()) return;
			if(own&&(!dep.isTop||bs.lastUses.canForget(d,true,false))) droppable.insert(d.getId);
		}
		SetX!Id split;
		foreach(s;bs.splitVars){
			split.insert(s.getId);
			auto d=table.get(s.getId,null);
			if(!d||cast(DeadDecl)d||d.isSemError()) continue;
			note(d);
		}
		void visit(Declaration d){
			if(!d||cast(DeadDecl)d||d.scope_ !is bs||!cast(VarDecl)d||d.getId in split) return;
			fresh~=d.getId;
			if(!d.isSemError()) note(d,true);
		}
		if(bs.logSinceNesting&&bs.rnsymtab.isLogging){ // (its own variables are among its changes)
			SetX!Id seen;
			foreach(id;bs.rnsymtab.changeLog) if(id !in seen){ seen.insert(id); visit(table.get(id,null)); }
		}else foreach(d;table.liveValues()) visit(d);
	}
}

final class Mentions{ // (the variables that a branch or a loop body that diverges mentions, see `Scope.closeUnreachable`)
	private SetX!Id names;
	Id[] ids;
	void add(Id id){
		if(id in names) return;
		names.insert(id);
		ids~=id;
	}
	bool opCall(Declaration d){ return !!(d.getId in names); }
}
abstract class Scope{
	final TopScope getTopScope(){
		for(Scope sc=this;sc;){
			if(auto ts=cast(TopScope)sc) return ts;
			auto nsc=cast(NestedScope)sc;
			if(!nsc) return null;
			sc=nsc.parent;
		}
		return null;
	}
	abstract @property ErrorHandler handler();
	import ast.looplowering:LoopContinuation;
	LoopContinuation loopContinuation; // loop lowering: code after a loop that the lowering may absorb
	int droppedCodeAnalysis; // loop lowering: the code after a loop that the lowering drops is being analyzed, without lowering its loops (see `unreachableSemantic`)
	static if(language==silq) int copiedLengthAnalysis; // loop lowering: the copy of the length in the type of a variable is being analyzed within a function that is nested in the body of a loop, without lowering its loops (see `ast.semantic_.lengthWithoutUse`)
	static if(language==silq) bool unreachableCode=false; // (the rest of the block follows a statement that does not complete, see `compoundExpSemantic`, e.g., `assert(false)`, also the one in a branch whose literal condition never takes it, see `statementSemanticImpl(IteExp)`)
	final bool inUnreachableCode(){ // (code that never runs: the analysis checks its types, but not what it consumes, as it does not need to forget its variables; not the functions that it defines)
		static if(language==silq) for(Scope s=this;s;s=s.parentScope()){
			if(s.unreachableCode) return true;
			if(cast(FunctionScope)s) break;
		}
		return false;
	}
	uint typeofOperand=0; // block modifications while analyzing `typeof`
	bool allowsLinear(){
		return true;
	}
	Scope parentScope(){
		return null;
	}
	@property bool inferenceMode(){
		return false;
	}
	final bool canInsert(Id id){
		auto decl=symtabLookup(id,false,null);
		return !decl||cast(DeadDecl)decl;
	}
	static if(language==silq){
		final Declaration reveal(Declaration decl,bool force=false){ // (makes a variable of this scope that is not visible anymore visible to lookups by its name until `unreveal`, without renaming it, e.g., for the analysis of the copies of a function by its reversal at run time, see `ast.reverse.reverseFunction`; the entry that it replaced; `force`: also in place of another visible variable of the same name)
			auto prev=symtab.get(decl.name.id,null);
			if(prev&&!cast(DeadDecl)prev&&!force) return prev; // (another visible variable of the same name, which lookups find instead)
			symtab[decl.name.id]=decl;
			return prev;
		}
		final void unreveal(Declaration decl,Declaration prev){
			if(symtab.get(decl.name.id,null) !is decl) return;
			if(prev) symtab[decl.name.id]=prev;
			else symtab.remove(decl.name.id);
		}
	}

	static if(language==silq) final bool checkCaptureRedefinition(Declaration decl){
		auto fd=getFunction();
		if(!fd||!decl.name||!fd.fscope_||cast(Parameter)decl) return true;
		if(Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes) return true;
		bool inBody(Identifier id){
			if(!fd.body_||!fd.body_.blscope_||!id.scope_||!id.scope_.isNestedIn(fd.body_.blscope_)) return false;
			if(id.keepsMeaning||id.typeCopy) return false; // (a copy of the analyzed code or of a type that the transformation of a loop analyzes with its meaning, see `ast.looplowering.restoreShadowedMeanings`: the analysis of the loop counts the mentions of the code itself; or of a type that the analysis adds, see `ast.semantic_.markTypeCopy`)
			for(auto f=id.scope_.getFunction();f&&f !is fd;f=f.scope_?f.scope_.getFunction():null) // (not the mentions of the functions of lowered loops in the body: of the types of their parameters, of the type arguments that the analysis inferred in the code that they analyze again, of their recursive calls, and of that code, whose mentions the analysis of the loop itself counts, e.g., `n` for `x:𝔹^n` in `repeat 2 { y:=dup(x); forget(y); }` before `n:=1;` in `f[n:!ℕ](x:𝔹^n)`, which the normal mode accepts)
				if(f.lowersLoop) return false;
			return true;
		}
		foreach(capture,allIds;fd.captures){
			if(!capture.name||capture.name.id!=decl.name.id) continue;
			auto ids=allIds.filter!inBody.array;
			if(!ids.length) continue;
			if(fd.isConsumedCapture(capture)) continue;
			import ast.semantic_:typeForDecl;
			auto type=typeForDecl(capture);
			if(type&&type.isClassical()&&ids.any!(id=>!id.constLookup)&&!capture.isConst()){ // (a `const` variable is not consumed by a capture)
				fd.consumingCaptures.insert(decl.name.id);
				fd.captureReanalysis=true;
				static FunctionDef enclosing(FunctionDef fd){ return fd.scope_?fd.scope_.getFunction():null; } // (a function whose name is taken has no scope)
				for(auto efd=enclosing(fd);efd&&capture.scope_&&!capture.scope_.isNestedIn(efd.fscope_);efd=enclosing(efd)){
					efd.consumingCaptures.insert(decl.name.id);
					efd.captureReanalysis=true;
				}
				return true;
			}
			static if(language==silq) if(fd.erpStage==2) return true; // (the analysis of the function before the rewrite of its early returns checked the definitions of the code, see `ast.looplowering.erpRewrite`: the mentions are of the code that the rewrite adds, e.g., of the type parameter `n` of `f[n:!ℕ](x:𝔹^n)` in the types of the variable for the returned value and of the placeholders for the variables that the returns consume)
			if(!decl.isSemError()){
				error(format("redefinition of captured variable \"%s\"",decl.name),decl.name.loc);
				note("captured here",ids[0].loc);
				decl.setSemError();
			}
			return false;
		}
		return true;
	}
	final bool tryPrepareRedefine(Declaration newDecl,Declaration oldDecl){
		static if(language==silq) if(blockedRedefinitionError(newDecl,oldDecl)) return false;
		static if(language==silq) auto forgotten=forgottenAtDefinition(oldDecl)&&!lastUses.canRedefine(oldDecl)&&lastUses.canForget(oldDecl,false,false);
		else enum forgotten=false;
		if(oldDecl.scope_&&(forgotten||lastUses.canRedefine(oldDecl))){
			static if(language==silq) if(consumesOutsideType(oldDecl,letTypeBoundary())){ // (the previous version is forgotten)
				if(!oldDecl.isSemError()&&!newDecl.isSemError()) error(format("cannot consume `%s` in a type",oldDecl.name),newDecl.name.loc);
				newDecl.setSemError();
				return false;
			}
			lastUses.forget(oldDecl,!forgotten);
			return true;
		}
		if(!oldDecl.isSemError()&&!newDecl.isSemError()) redefinitionError(newDecl, oldDecl);
		newDecl.setSemError();
		return false;
	}
	static if(language==silq) private static bool keptAtLoopExit(Declaration decl,LastUse use,VarDecl replayed=null){ // (the version after a `do`-`while` loop of a variable of its body whose last use in the body is an implicit `dup` that the analysis keeps for the version at the exit, which a definition after the same statements without the loop cancels, e.g., `x` for `do{ x:=vector(m,1:𝔹); w:=measure(x); j+=1; }while j<2;`, also after the lowered loop, where the code after the loop does not use it: `use` is the one at the loop, see `ast.semantic_.anchorLoopConstForgets`, or in the code of the lowered loop, at its location, or the definition after the lowered loop)
		while(decl.splitFrom) decl=decl.splitFrom; // (e.g., in a branch)
		if(auto vd=cast(VarDecl)decl) if(vd.loweredFrom) return keptAtLoopExit(vd.loweredFrom,use,replayed?replayed:vd);
		if(decl.mergedFrom.length!=1) return false;
		auto x=decl.mergedFrom[0];
		auto xsc=cast(BlockScope)x.scope_;
		if(xsc&&xsc.isBranch&&!xsc.isDoWhileExit&&x.splitFrom){ // (also after a conditional whose other branches do not reach its merge, e.g., abort, which merges the version of the branch that reaches it: as before the conditional, if the branch does not use it, e.g., `x` after `if c { m:=move(m); assert(false); }` after the loop, where the type of `x` mentions `m`)
			auto merged=previousUse(use);
			if(!merged||merged.kind!=LastUse.Kind.lazyMerge||merged.decl !is decl) return false; // (nor the code after the conditional, e.g., not after `t:=dup(x);`)
			return keptAtLoopExit(x.splitFrom,xsc.lastUses.get(x,false),replayed);
		}
		if(!xsc||!xsc.isDoWhileExit) return false;
		auto lu=xsc.lastUses.here(x);
		if(!lu||!lu.splitFrom) return false;
		bool kept=false;
		for(auto b=lu.splitFrom;b;b=b.forwardTo) if(b.use&&b.use.implicitDup) kept=true;
		if(!kept) return false;
		use=previousUse(use);
		if(!use) return false;
		if(use.kind==LastUse.Kind.definition||replayed&&use.decl is replayed&&use.kind==LastUse.Kind.constPinned&&!use.use) return true; // (also where a loop around a later use pinned it, see `LastUse.pin`)
		if(!use.use) return false;
		return atLoopOf(use.use,decl);
	}
	static if(language==silq) private static LastUse previousUse(LastUse use){ // (the use of the version at `use`, or before it through the splits into nested scopes and the consumptions that forward, or its definition or merge where there is none)
		while(use){
			if((use.kind==LastUse.Kind.lazySplit||use.kind==LastUse.Kind.constPinned&&!use.use)&&use.splitFrom) use=use.splitFrom; // (also where a consumption in another branch pinned it, see `LastUse.pin`)
			else if(use.forwardTo) use=use.forwardTo;
			else break;
		}
		return use;
	}
	static if(language==silq) private static bool atLoopOf(Identifier use,Declaration decl){ // (a use at the location of a loop, which contains that of the version: the use that the analysis keeps at the loop for the version after it, see `anchoredAtLoop`, or one in the code of the lowered loop)
		auto l=use.loc.rep,at=decl.loc.rep;
		return l.ptr<=at.ptr&&at.ptr+at.length<=l.ptr+l.length;
	}
	static if(language==silq) final bool forgottenAtDefinition(Declaration decl){ // (forgotten after its last use by a definition of its name, as if the implicit `dup` that the exit of a loop keeps had been cancelled, see `keptAtLoopExit`; not after a decay, which does not consume the version, see `ast.semantic_.decayTypeMentions`)
		return keptAtLoopExit(decl,lastUses.get(decl,false));
	}
	static if(language==silq) private LastUse previousOnPath(LastUse lu){ // (the last use of the version before `lu` on the path to this scope, through the splits into nested scopes and the consumptions in other branches, or `null` where `lu` is a use on this path or where the walk cannot continue)
		if(lu.isConsumption()){ // (in another branch: on this path, the version would not be available, but a use before the split that a consumption in a branch marks keeps its identifier, see `LastUse.markConsumed`)
			if(lu.use){
				if(!lu.use.scope_) return null;
				for(Scope s=this;s;s=s.parentScope()) if(s is lu.use.scope_) return null;
			}
			return lu.forwardTo;
		}
		if(lu.use) return null;
		if((lu.kind==LastUse.Kind.lazySplit||lu.kind==LastUse.Kind.constPinned)&&lu.splitFrom) return lu.splitFrom; // (also where a consumption in another branch pinned it, see `LastUse.pin`)
		if(lu.kind==LastUse.Kind.lazySplitSink||lu.kind==LastUse.Kind.constPinned) return lu.forwardTo; // (where it continues into a nested scope, e.g., a nested loop or a conditional)
		return null;
	}
	static if(language==silq) final bool unusedAfterLoweredLoop(Declaration decl){ // (a version after a loop that `--remove-loops` lowers, which the code since the call of its function has not used on the path to this scope, but the code of the lowered loop may, e.g., the `forget` of the copy of the main loop of loop slicing, `forget(x₁=dup(x))`, see `redefinedAtNextIteration`)
		auto source=cast(VarDecl)decl.canonicalSource;
		for(auto lu=lastUses.get(decl,false);lu;lu=previousOnPath(lu)){
			if(lu.use&&!lu.isConsumption()&&source&&lu.time<source.loweredAt) return true; // (a use in the code of the lowered loop)
			if(!lu.use&&!lu.splitFrom&&!lu.forwardTo&&(lu.kind==LastUse.Kind.definition||lu.kind==LastUse.Kind.constPinned)) return lu.decl is decl.canonicalSource; // (also where a loop around a later use pinned it, see `LastUse.pin`)
		}
		return false;
	}
	static if(language==silq) private static bool anchoredAtLoop(LastUse lu,Declaration decl){ // (the use of a version after a loop that the analysis keeps at the loop, see `ast.semantic_.anchorLoopConstForgets`, of the loop that defines the version)
		auto ce=cast(CompoundExp)lu.parent;
		return lu.use&&ce&&lu.use.loc.rep is ce.loc.rep&&atLoopOf(lu.use,decl);
	}
	static if(language==silq) final bool keptAtLoopEntry(Declaration decl){ // (the version at the start of a later iteration of a loop around this scope, which merges the version before the loop with those of the earlier iterations, which the body does not use before this point, where a definition would forget the version before the loop after its last use, see `forgottenAtDefinition` and `ast.semantic_.forgetsBeforeLoopRedefinition`)
		auto root=decl; // (also where a consumption in another branch split it, see `LastUse.removeFromUnusedSiblings`)
		while(root.splitFrom) root=root.splitFrom;
		bool loop=false;
		for(auto lu=lastUses.get(decl,false);;lu=previousOnPath(lu)){
			if(!lu) return false;
			if(lu.scope_ is root.scope_) break;
			if(auto bs=cast(BlockScope)lu.scope_) if(bs.isLoopBody) loop=true;
		}
		if(!loop||root.mergedFrom.length<=1) return false; // (in the first iteration, the definition forgets it, see `tryPrepareRedefine`)
		for(decl=root;;){ // (the state that an iteration starts from merges the one before the previous iteration with the one after it, see `ast.semantic_.FixedPointIterState`)
			Declaration entry=null; // (the version from the path that skips the body)
			Declaration[] ends; // (the versions at the end of the body)
			foreach(d;decl.mergedFrom){
				auto bs=cast(BlockScope)d.scope_;
				if(!bs||!bs.isLoopEntry&&!bs.isLoopBody) return false;
				if(bs.isLoopEntry){
					if(entry) return false;
					entry=d;
				}else ends~=d;
			}
			if(!entry) return false;
			auto source=entry;
			while(source.splitFrom) source=source.splitFrom;
			if(!ends.all!(d=>redefinedAtNextIteration(d,source))) return false;
			if(source.mergedFrom.length<=1) return entry.scope_.forgottenAtDefinition(entry);
			decl=source;
		}
	}
	static if(language==silq) private static bool redefinedAtNextIteration(Declaration decl,Declaration start){ // (the version at the end of the body of an earlier iteration, whose version at its start is `start`, which reaches the definition of `keptAtLoopEntry` in the next one: where a definition after it in straight-line code would forget it, see `tryPrepareRedefine`, e.g., not `x` for `repeat 2 { x:=vector(m+1,0:𝔹); }` after `do{ x:=vector(m,1:𝔹); w:=measure(x); j+=1; }while j<2;`, whose later iterations define again the version of the previous one, which nothing consumes; also where it merges such versions, e.g., of the branches of a conditional, which the code after the merge does not use, or of the iterations of a nested loop, also one that `--remove-loops` lowers, and where it is `start` on a path that does not use it, as the walk of `keptAtLoopEntry` checks the earlier iterations)
		SetX!Declaration visited; // (stops cycles through `VarDecl.loweredFrom`)
		bool rec(Declaration decl){
			auto sc=decl.scope_;
			if(!sc||decl in visited) return false;
			visited.insert(decl);
			if(sc.forgottenAtDefinition(decl)||sc.lastUses.canRedefine(decl)) return true;
			auto lu=sc.lastUses.get(decl,false);
			if(lu&&lu.use&&!lu.isConsumption()&&decl.mergedFrom.length&&anchoredAtLoop(lu,decl)) // (the use that the analysis keeps at the nested loop that defines it, see `ast.semantic_.anchorLoopConstForgets`, which stands for its uses in that loop)
				return decl.mergedFrom.all!(m=>rec(m));
			if(auto source=cast(VarDecl)decl.canonicalSource) if(source.loweredFrom&&sc.unusedAfterLoweredLoop(decl)) // (a version after a nested loop that `--remove-loops` lowers, which stands for the version after the analyzed loop, see `VarDecl.loweredFrom`, and which the code after the call does not use)
				return rec(source.loweredFrom);
			for(auto v=decl;v;v=v.splitFrom){ // (`start` itself, or a version that it is split into, e.g., in a branch or at the entry of a nested loop, which no code uses, also where the iterations of the nested loop consume it)
				if(v is start) return true;
				auto vlu=v.scope_?v.scope_.lastUses.get(v,false):null;
				if(vlu&&vlu.use&&!vlu.isConsumption()) break;
			}
			for(;lu;lu=sc.previousOnPath(lu)){ // (back to its merge or to `start`, without uses)
				if(start.scope_&&lu.scope_ is start.scope_) return true;
				if(lu.kind==LastUse.Kind.lazyMerge&&!lu.use){
					auto merged=lu.decl;
					if(!merged||!merged.mergedFrom.length||!merged.mergedFrom.all!(m=>lu.nestedScopes.canFind!((a,b)=>a is b)(m.scope_))) return false; // (its own merge, not one of a later conditional, whose branches can use it)
					return merged.mergedFrom.all!(m=>rec(m));
				}
			}
			return false;
		}
		return rec(decl);
	}
	private static Location definitionLocation(Declaration decl){ // (for messages)
		static if(language==silq){
			SetX!Declaration visited;
			for(auto d=decl;d&&d !in visited;){
				visited.insert(d);
				auto vd=cast(VarDecl)d.canonicalSource;
				if(vd&&vd.loweredFrom) decl=d=vd.loweredFrom; // (in a loop that `--remove-loops` lowers)
				else d=vd&&vd.mergedFrom.length?vd.mergedFrom[0]:null; // (e.g., in a later loop)
			}
		}
		return decl.name.loc;
	}
	final void redefinitionError(Declaration decl, Declaration prev) in{
		assert(decl&&prev);
		assert(!cast(DeadDecl)decl&&!cast(DeadDecl)prev);
	}do{
		error(format("redefinition of \"%s\"",decl.name), decl.name.loc);
		note("previous definition was here",definitionLocation(prev));
		static if(language==silq){
			import ast.semantic_:explainChangedCapture;
			explainChangedCapture(prev,this);
		}
		decl.setSemError();
	}

	bool insert(Declaration decl,bool force=false)in{assert(!decl.scope_);}do{
		auto prev=symtabLookup(decl.name,false,null);
		Declaration hidden=null; // (a classical variable from outside that a `return` dropped, see `hiddenAfterReturn`: the declaration does not redefine it)
		if(prev&&hiddenAfterReturn(prev)) swap(prev,hidden);
		if(auto d=prev){
			static if(language==silq) if(isConstLocal(d)&&!d.isSemError()){
				if(!decl.isSemError()){
					error(format("redefinition of `const` variable \"%s\"",decl.name),decl.name.loc);
					note("previous definition was here",d.name.loc);
				}
				decl.setSemError();
				return false;
			}
			if(!tryPrepareRedefine(decl,d))
				return false;
			//assert(!symtabLookup(decl.name,false,null));
		}else static if(language==silq){
			for(Scope sc=this;sc;sc=cast(FunctionScope)sc?null:sc.parentScope()){
				auto d=sc.peekSymtab(decl.name.id,false);
				if(!d||hiddenAfterReturn(d)) continue;
				if(auto dd=cast(DeadDecl)d)
					if(dd.reportRedefinition(decl,this))
						return false;
				break;
			}
			if(!checkCaptureRedefinition(decl)) return false;
		}
		rename(decl);
		if(hidden) symtabRemove(hidden);
		symtabInsert(decl);
		decl.scope_=this;
		return true;
	}

	void symtabInsert(Declaration decl)in{
		assert(!toRemove.canFind(decl));
		assert(!!decl);
		assert(decl.getId !in rnsymtab||cast(DeadDecl)rnsymtab[decl.getId]);
	}do{
		if(decl.name.id !in symtab||cast(DeadDecl)symtab[decl.name.id])
			symtab[decl.name.id]=decl;
		if(auto old=rnsymtab.get(decl.getId,null)){
			if(isRenamedDead(old)) numRenamedDead--;
			if(declProps.tracked) leftTable~=old;
			if(sinceMergeLogged&&dependencyTracked(old)) removedTracked~=old;
		}
		rnsymtab[decl.getId]=decl;
		if(isRenamedDead(decl)) numRenamedDead++;
		if(mayMentionInType(decl)) noteTypeMentioning(decl);
		static if(language==silq) noteInserted(decl);
	}
	static if(language==silq) void noteInserted(Declaration decl){} // (see `NestedScope.continuedLog`)
	private static bool isRenamedDead(Declaration decl){ return cast(DeadDecl)decl&&decl.name&&decl.getId!=decl.name.id; }
	private SetX!Declaration typeMentioning_; // (the declarations of `rnsymtab` whose types may mention variables, see `typeMentioning`; and others that are no longer there)
	private size_t numTypeMentioningAtPrune; // (the size of `typeMentioning_` after its last pruning)
	private void noteTypeMentioning(Declaration decl){
		typeMentioning_.insert(decl);
		if(typeMentioning_.length>2*numTypeMentioningAtPrune+16) pruneTypeMentioning();
	}
	private void pruneTypeMentioning(){ // (removes the declarations that are no longer in `rnsymtab` or whose types mention no variable)
		Declaration[] gone;
		foreach(d;typeMentioning_) if(rnsymtab.get(d.getId,null) !is d||!mayMentionInType(d)) gone~=d;
		foreach(d;gone) typeMentioning_.remove(d);
		numTypeMentioningAtPrune=typeMentioning_.length;
	}
	static bool mayMentionInType(Declaration decl){ // (or its type is still to be determined)
		auto type=decl.typeNoAnalyze();
		if(!type) return cast(VarDecl)decl||cast(FunctionDef)decl; // (e.g., `addVariable` determines the type after the insertion)
		return decl.typeWithoutMentions !is type&&!(type.isSemEvaluated()&&!decl.typeIdentifiers(type).any!(id=>isVariableMention(id)));
	}
	final void noteType(Declaration decl){ // (its type changed: it may be in the tables of the nested scopes as well)
		if(!mayMentionInType(decl)) return;
		void add(Scope sc){
			sc.noteTypeMentioning(decl);
			foreach(nsc;sc.activeNestedScopes) add(nsc);
		}
		add(this);
		for(auto nsc=cast(NestedScope)this;nsc&&nsc.parent;nsc=cast(NestedScope)nsc.parent) // (e.g., merged into the enclosing scopes)
			if(nsc.parent.rnsymtab.get(decl.getId,null) is decl) add(nsc.parent);
	}
	final Declaration[] typeMentioning(){ // (the declarations of `rnsymtab` whose types may mention variables, in the order of `rnsymtab`)
		auto r=new Q!(size_t,Declaration)[](typeMentioning_.length); // (not appended one by one, as in `LastUses.orderedCancelCandidates`)
		size_t n=0;
		Declaration[] gone;
		foreach(d;typeMentioning_){
			size_t pos;
			if(rnsymtab.get(d.getId,null) !is d||!mayMentionInType(d)||!rnsymtab.tryGetPosition(d.getId,pos)){ gone~=d; continue; }
			r[n++]=q(pos,d);
		}
		r=r[0..n];
		foreach(d;gone) typeMentioning_.remove(d);
		numTypeMentioningAtPrune=typeMentioning_.length;
		sort!"a[0]<b[0]"(r);
		return r.map!(x=>x[1]).array;
	}
	private void resetTypeMentioning(){ // (after `rnsymtab` was replaced)
		typeMentioning_=typeof(typeMentioning_).init;
		foreach(_,d;rnsymtab) if(mayMentionInType(d)) typeMentioning_.insert(d);
		numTypeMentioningAtPrune=typeMentioning_.length;
	}
	void symtabRemove(Declaration decl)in{
		assert(!!decl);
		assert(rnsymtab.get(decl.getId,null) is decl);
	}do{
		if(symtab.get(decl.name.id,null) is decl)
			symtab.remove(decl.name.id);
		rnsymtab.remove(decl.getId);
		if(isRenamedDead(decl)) numRenamedDead--;
		if(sinceMergeLogged&&dependencyTracked(decl)) removedTracked~=decl;
		if(declProps.tracked) leftTable~=decl;
	}
	private Declaration[] leftTable; // (the declarations that left `rnsymtab` since the last statement, see `afterStatement`)

	static struct DeclProp{
		Identifier[] constBlock;
		static struct ComponentReplacement{
			Expression write; // null for temporary conversion (an index, or a slice, see `ast.semantic_.getIdFromComponent`)
			Id name;
			Expression read;
			Expression constRead;
			IndexExp convertedWrite;
			Expression original; // (the access through slices that `write` stands for, e.g., `x[l..r][i]` for `x[l+i]`, see `ast.semantic_.componentThroughSlices`)
			Expression[] checks; // (the bounds that `original` checks and `write` does not, see `ast.semantic_.throughSliceChecks`)
			Expression location(){ return write?write:convertedWrite; }
			bool inDefinition=false; // (of the left-hand side of a definition, whose right-hand side can read the component before it consumes it, e.g., `(y,x[0]):=(dup(x[0]),X(x[0]));`)
			bool blocksAggregate(){ return !write&&convertedWrite; }
		}
		ComponentReplacement[] componentReplacements;
		void nameIndex(Expression index,Id name,Expression original=null,Expression[] checks=null,bool inDefinition=false){
			auto r=ComponentReplacement(index,name,null);
			r.original=original;
			r.checks=checks;
			r.inDefinition=inDefinition;
			if(index.isSemError()) swap(r.write,r.read);
			componentReplacements~=r;
		}
		/+private+/ Identifier[] accesses;
		/+private+/ Declaration[] capturers;
		size_t seq; // (in the order of recording, see `DeclProps.inOrder`)
		size_t activated; // (in the order of `DeclProps.props`, see `DeclProps.set`)
		static DeclProp default_(){
			return DeclProp.init;
		}
		DeclProp dup(){
			return DeclProp(constBlock,componentReplacements.dup,accesses.dup,capturers.dup,seq);
		}
		DeclProp move(){
			auto r=DeclProp(constBlock,componentReplacements,accesses,capturers,seq);
			this=typeof(this).init;
			return r;
		}
		DeclProp inherit(){ return default_(); }
		enum inheritIsDefault=true; // set to false if inherit becomes nontrivial
		DeclProp merged()in{
			//assert(!constBlock);
			assert(!componentReplacements.length);
		}do{
			constBlock=[]; // TODO: ok?
			return this;
		}
		void merge(DeclProp nested)in{
			//assert(!nested.constBlock);
			assert(!nested.componentReplacements.length);
		}do{
			accesses~=nested.accesses;
			capturers~=nested.capturers;
		}
		void replaceDecl(Declaration splitFrom,Declaration splitInto){
			foreach(id;accesses){ // TODO: avoid considering the same access multiple times in different scopes
				// foreach(id,decl;declProps.accesses.map!(x=>x)) hangs the compiler
				//imported!"util.io".writeln("ADJUSTING: ",id.loc," ",id.meaning is splitFrom," ",id.meaning is splitInto);
				if(id.meaning&&id.meaning !is splitInto&&id.meaning.isSplitFrom(splitInto)) continue; // (already a split of it into a nested scope, e.g., after a lazy consumption there, see `LastUse.consume`, when a loop updates the snapshot of its state, see `updateStateSnapshot`)
				id.meaning=splitInto;
				//if(id.scope_) id.scope_.lastUses.replaceDecl(splitFrom,splitInto);
			}
			foreach(capturer;capturers){
				void doIt(T)(T capturer){
					if(splitFrom !in capturer.captures) return;
					capturer.captures[splitInto]=capturer.captures[splitFrom];
					capturer.captures.remove(splitFrom);
					foreach(ref oldDecl;capturer.capturedDecls){
						if(oldDecl is splitFrom){
							oldDecl=splitInto;
							break;
						}
					}
					foreach(id;capturer.captures[splitInto])
						id.meaning=splitInto;
				}
				if(auto fd=cast(FunctionDef)capturer) doIt(fd);
				else if(auto dat=cast(DatDecl)capturer) doIt(dat);
				else assert(0,text(typeid(capturer)));
			}
		}
	}
	static final class RetiredDeclProps{ // (of the declarations that are no longer live in a scope, see `afterStatement`)
		MapSX!(Declaration,DeclProp) props;
		MapX!(Declaration,Declaration[]) typeMentions; // (by the variables that their types mention, see `Scope.replaceDecl`)
		size_t numRecorded; // (see `DeclProp.seq`)
	}
	static struct DeclProps{
		private MapSX!(Declaration,DeclProp) props; // (the properties that statements change, e.g., `const` blocks, are only those of live declarations)
		private RetiredDeclProps retired; // (snapshots share it without changing it, see `resetDeclProps`)
		private bool snapshot;
		private size_t numRemoved; // (from `props` since it was compacted)
		private Declaration[] blocked; // (the declarations whose `const` blocks may be nonempty, see `noteBlocked`)
		private size_t numBlockedAtPrune;
		private Declaration[] replaced; // (the declarations whose component replacements may be nonempty, see `noteReplaced`)
		private size_t numReplacedAtPrune;
		private Declaration[] added; // (those whose properties became active since the last retirement, or are not retired because of nonempty `const` blocks or component replacements, see `retire`)
		private bool tracked; // (whether `added` is maintained, otherwise each retirement considers all properties)
		private bool retireAll; // (whether the next retirement considers all properties)
		private size_t numActivated; // (see `DeclProp.activated`)
		private Q!(Declaration,size_t)[] removedLog; // (from `props`, with `DeclProp.activated`, while component replacements are moved, see `ComponentReplacementContext`)
		private size_t numMoves;
		DeclProps dup(){
			auto r=DeclProps(props.dup,retired,true,numRemoved);
			r.blocked=blocked.dup;
			r.numBlockedAtPrune=numBlockedAtPrune;
			r.replaced=replaced.dup;
			r.numReplacedAtPrune=numReplacedAtPrune;
			r.retireAll=true;
			r.tracked=tracked;
			r.numActivated=numActivated;
			return r;
		}
		void noteAdded(Declaration decl){ if(tracked) added~=decl; } // (see `retire`)
		void noteReplaced(Declaration decl){ // (its component replacements may be nonempty)
			replaced~=decl;
			if(replaced.length>2*numReplacedAtPrune+16){
				replaced=ordered(replaced,(ref DeclProp p)=>p.componentReplacements.length!=0);
				numReplacedAtPrune=replaced.length;
			}
		}
		private Declaration[] ordered(Declaration[] decls,scope bool delegate(ref DeclProp) has){ // (the declarations with active properties that `has`, without repetitions, in the order of `props`)
			if(!decls.length) return null;
			Q!(size_t,Declaration)[] r;
			SetX!Declaration seen;
			foreach(d;decls){
				if(d in seen) continue;
				seen.insert(d);
				if(auto p=tryGet(d)) if(has(*p)) r~=q(p.activated,d);
			}
			sort!"a[0]<b[0]"(r);
			return r.map!(x=>x[1]).array;
		}
		Declaration[] withConstBlocks(){ // (in the order of `props`)
			if(!blocked.length) return null;
			blocked=ordered(blocked,(ref DeclProp p)=>p.constBlock.length!=0);
			numBlockedAtPrune=blocked.length;
			return blocked.dup;
		}
		Declaration[] withReplacements(){ // (in the order of `props`)
			if(!replaced.length) return null;
			replaced=ordered(replaced,(ref DeclProp p)=>p.componentReplacements.length!=0);
			numReplacedAtPrune=replaced.length;
			return replaced.dup;
		}
		void noteBlocked(Declaration decl){ // (its `const` block may be nonempty)
			blocked~=decl;
			if(blocked.length>2*numBlockedAtPrune+16){
				blocked=ordered(blocked,(ref DeclProp p)=>p.constBlock.length!=0);
				numBlockedAtPrune=blocked.length;
			}
		}
		private size_t nextSeq(){
			if(!retired) retired=new RetiredDeclProps;
			return retired.numRecorded++;
		}
		DeclProp* tryGet(Declaration decl){ return props.getPtr(decl); }
		private DeclProp* tryGetRetired(Declaration decl){
			if(snapshot||!retired) return null;
			return retired.props.getPtr(decl);
		}
		DeclProp* tryGetAny(Declaration decl){ // (also of a declaration that is no longer live, e.g., its accesses)
			if(auto r=tryGet(decl)) return r;
			return tryGetRetired(decl);
		}
		ref DeclProp set(Declaration decl,DeclProp prop){
			if(auto p=tryGet(decl)){
				prop.seq=p.seq;
				prop.activated=p.activated;
			}else{
				if(auto p=tryGetRetired(decl)) prop.seq=p.seq;
				else prop.seq=nextSeq();
				prop.activated=++numActivated;
				noteAdded(decl);
			}
			auto r=&(props[decl]=prop);
			if(prop.constBlock.length) noteBlocked(decl); // (after it is stored, which a pruning keeps)
			if(prop.componentReplacements.length) noteReplaced(decl);
			return *r;
		}
		DeclProp* active(Declaration decl){
			if(auto r=tryGet(decl)) return r;
			if(auto r=tryGetRetired(decl)) return &set(decl,*r); // (e.g., a `const` block of a version that a statement consumes)
			return &set(decl,DeclProp.default_());
		}
		DeclProp* history(Declaration decl){ // (for accesses and capturers)
			if(auto r=tryGetAny(decl)) return r;
			return &set(decl,DeclProp.default_());
		}
		Q!(Declaration,DeclProp*)[] inOrder(){ // (also the retired properties)
			Q!(Declaration,DeclProp*)[] r;
			foreach(decl,ref prop;props) r~=q(decl,&prop);
			if(!snapshot&&retired) foreach(decl,ref prop;retired.props) if(decl !in props) r~=q(decl,&prop);
			sort!"a[1].seq<b[1].seq"(r);
			return r;
		}
		void merge(ref DeclProps nested){
			foreach(e;nested.inOrder){
				if(auto prop=tryGetAny(e[0])) prop.merge(*e[1]);
				else set(e[0],e[1].merged());
			}
		}
		void replaceDecl(Declaration splitFrom,Declaration splitInto){
			if(auto declProp=tryGet(splitFrom)){
				declProp.replaceDecl(splitFrom,splitInto);
				auto activated=declProp.activated;
				set(splitInto,declProp.move());
				if(numMoves) removedLog~=q(splitFrom,activated);
				props.remove(splitFrom);
				numRemoved++;
				if(tryGetRetired(splitFrom)) retired.props.remove(splitFrom); // (from before it was active again, see `active`)
			}else if(auto declProp=tryGetRetired(splitFrom)){
				declProp.replaceDecl(splitFrom,splitInto);
				auto moved=declProp.move();
				if(tryGet(splitInto)) set(splitInto,moved);
				else{
					if(auto p=tryGetRetired(splitInto)) moved.seq=p.seq;
					else moved.seq=nextSeq();
					retired.props[splitInto]=moved;
					indexRetired(splitInto);
				}
				retired.props.remove(splitFrom);
			}
		}
		void moveComponentReplacements(Declaration prev,Declaration new_){
			if(auto prevProp=tryGetAny(prev)){
				auto newProp=active(new_);
				assert(newProp&&!newProp.componentReplacements.length);
				newProp.componentReplacements=prevProp.componentReplacements;
				prevProp.componentReplacements=[];
				if(newProp.componentReplacements.length) noteReplaced(new_);
				noteAdded(prev);
			}
		}
		private void retire(scope bool delegate(Declaration) live,Declaration[] left){ // (`left`: the declarations that left the table since the last retirement)
			Declaration[] gone,pending;
			if(retireAll||!tracked){
				foreach(decl,ref prop;props){
					if(live(decl)) continue;
					if(!prop.constBlock.length&&!prop.componentReplacements.length) gone~=decl;
					else pending~=decl;
				}
			}else foreach(decl;ordered(added~left,(ref DeclProp p)=>true)){
				auto prop=tryGet(decl);
				if(live(decl)) continue;
				if(!prop.constBlock.length&&!prop.componentReplacements.length) gone~=decl;
				else pending~=decl;
			}
			added=pending;
			retireAll=false;
			if(!gone.length) return;
			if(!retired) retired=new RetiredDeclProps;
			foreach(decl;gone){
				retired.props[decl]=*tryGet(decl);
				indexRetired(decl);
				if(numMoves) removedLog~=q(decl,tryGet(decl).activated);
				props.remove(decl);
			}
			numRemoved+=gone.length;
			if(numRemoved>props.length+16){ // (the entries of a stable map stay where they are)
				MapSX!(Declaration,DeclProp) nprops;
				foreach(decl,ref prop;props) nprops[decl]=prop;
				props=nprops;
				numRemoved=0;
			}
		}
		private void indexRetired(Declaration decl){
			auto vd=cast(VarDecl)decl;
			if(!vd||!vd.vtype) return;
			foreach(id;vd.vtype.freeIdentifiers)
				if(id.meaning&&!retired.typeMentions.get(id.meaning,null).canFind!(d=>d is decl))
					retired.typeMentions[id.meaning]~=decl;
		}
		private Declaration[] retiredMentioning(Declaration decl){
			if(snapshot||!retired) return null;
			return retired.typeMentions.get(decl,null).filter!(d=>tryGetRetired(d)&&!tryGet(d)).array;
		}
	}
	final DeclProps saveDeclProps(){ return declProps.dup; }
	final void resetDeclProps(DeclProps previous){
		auto retired=declProps.retired;
		declProps=previous;
		declProps.retireAll=true;
		declProps.retired=retired;
		declProps.snapshot=false;
		if(retired) foreach(decl,ref _;declProps.props) retired.props.remove(decl); // (retired after the snapshot)
	}
	final void afterStatement(){
		// (the properties of a declaration that is no longer live only matter when its accesses are renamed or retyped, or when a use of a version that it derives from is cancelled)
		auto tracked=restrictsToChanges();
		if(tracked&&!declProps.tracked) declProps.retireAll=true;
		declProps.tracked=tracked;
		declProps.retire((Declaration decl)=>!decl.scope_||(decl.scope_ is this?rnsymtab.get(decl.getId,null) is decl:!decl.scope_.isNestedIn(this)),leftTable);
		leftTable=null;
		// (no later statement refers to a temporary that the statement consumed)
		foreach(cd;consumedTemporaries){
			if(symtab.get(cd.name.id,null) is cd) symtab.remove(cd.name.id);
			if(rnsymtab.get(cd.getId,null) is cd){
				rnsymtab.remove(cd.getId);
				if(isRenamedDead(cd)) numRenamedDead--;
				if(sinceMergeLogged&&dependencyTracked(cd)) removedTracked~=cd;
				if(declProps.tracked) leftTable~=cd;
			}
		}
		consumedTemporaries=[];
	}
	final void mergeDeclProps(ref DeclProps nested,ComponentConstBlock[] nestedComponentConstBlocks){
		foreach(decl,ref prop;nested.props){
			if(!prop.constBlock.length) continue;
			if(!decl.scope_||!this.isNestedIn(decl.scope_)) continue;
			foreach(read;prop.constBlock){
				Expression.CopyArgs cargs={preserveSemantic: true};
				auto nread=read.copy(cargs);
				nread.scope_=this;
				blockConst(decl,nread);
				recordAccess(nread,decl);
				foreach(ccb;nestedComponentConstBlocks)
					if(ccb.read is read)
						componentConstBlocks~=ComponentConstBlock(decl,ccb.component,nread);
			}
			prop.constBlock=[];
		}
		declProps.merge(nested);
	}
	final int nestedDeclProps(scope int delegate(ref DeclProps) dg){
		if(auto r=dg(declProps)) return r;
		return outerDeclProps(dg);
	}
	int outerDeclProps(scope int delegate(ref DeclProps) dg){
		return 0;
	}
	final nestedDeclProp(Declaration decl){
		static struct NestedDeclProps{
			Scope sc;
			Declaration decl;
			int opApply(scope int delegate(ref DeclProp) dg){
				foreach(ref props;&sc.nestedDeclProps){
					if(auto prop=props.tryGet(decl)){
						if(auto r=dg(*prop))
							return r;
					}
				}
				return 0;
			}
		}
		return NestedDeclProps(this,decl);
	}
	// DMD/LDC bug: if this function returns ref DeclProp,
	// memory corruption occurs
	final DeclProp* updateDeclProps(Declaration decl){
		if(auto r=declProps.tryGet(decl)) return r;
		static if(!DeclProp.inheritIsDefault){
			foreach(ref prop;nestedDeclProp(decl)){
				return &declProps.set(decl,prop.inherit);
			}
		}
		return declProps.active(decl);
	}
	final void recordAccess(Identifier id,Declaration meaning){
		if(id.typeofSuppressedCapture) return;
		if(!meaning.isToplevelDeclaration()&&!meaning.isAggregateMember()){
			lastUses.pin(meaning,false); // previous last use cannot be used to forget anymore
			static if(language==silq) pinTypeMentions(meaning); // (as are the variables that its type mentions)
			if(!id.constLookup&&!id.implicitDup&&!(id.erroneousUse&&!meaning.isSemError()&&!lastUses.here(meaning))) // (error recovery: not a variable that an erroneous use moves without tracking it here, e.g., the capture `t` that the erroneous `let` expression of the operand `move(t[0])` in `def q()⇒move(t[0])+1;` captures, see `moveSemantic`)
				lastUses.consumption(meaning,id,this); // TODO: ok?
			declProps.history(meaning).accesses~=id;
		}
	}
	static if(language==silq)
	final void pinTypeMentions(Declaration meaning){ // (the variables that the type of `meaning` mentions are live where it is used)
		if(auto type=meaning.typeNoAnalyze()) pinMentions(type);
	}
	static if(language==silq)
	final void pinMentions(Expression type){ // (the variables that `type` mentions are live here, also through the values of type variables, e.g., `n` for `x:a` after `a:=𝔹^n`, see `unfoldTypeVariables`)
		void pin(Expression t){
			foreach(fid;t.freeIdentifiers){
				auto decl=fid.meaning;
				if(!decl||decl.isToplevelDeclaration()||decl.isAggregateMember()) continue;
				lastUses.pin(getSplit(decl),false);
				if(auto cur=sameValueVersion(decl)) lastUses.pin(getSplit(cur),false); // (e.g., `n` for `x` after `do{ n:=dup(m); b:=𝔹^n; a:=b; x:=x coerce a; }while c;`: the value of the version of `b` after the loop mentions the version of `n` in the body)
			}
		}
		pin(type);
		auto unfolded=unfoldTypeVariables(type);
		if(unfolded !is type) pin(unfolded);
	}
	static if(language==silq)
	private final Declaration sameValueVersion(Declaration decl){ // (the version of the variable of `decl` here, if it has the same value, see `unavailableAt`)
		for(Scope c=this;c;c=c.parentScope()){
			if(auto cur=c.rnsymtab.get(decl.getId,null)) return cast(DeadDecl)cur||cur.canonicalSource !is decl.canonicalSource?null:cur;
			if(c is decl.scope_) return null;
		}
		return null;
	}
	final void recordCapturer(Declaration capturer,Declaration meaning){
		if(!meaning.isToplevelDeclaration){
			declProps.history(meaning).capturers~=capturer;
		}
	}
	final void recordCapturers(Expression type){ // (the closures in a type whose uses are recorded as accesses: their captures are renamed with the uses, e.g., to later splits)
		foreach(se;type.subexpressions){
			FunctionDef fd;
			if(auto le=cast(LambdaExp)se) fd=le.fd;
			else fd=cast(FunctionDef)se;
			if(!fd) continue;
			foreach(decl;fd.capturedDecls) recordCapturer(fd,decl);
			if(fd.body_) recordCapturers(fd.body_);
		}
	}
	private final Identifier isConstHere(Declaration decl){
		if(auto r=declProps.tryGet(decl))
			if(r.constBlock.length)
				return r.constBlock[$-1];
		return null;
	}
	final void registerConstCapture(Declaration decl,Location loc,Expression type){
		if(decl.isToplevelDeclaration()||decl.isPinned()) return;
		if(!type||type.isClassical()) return; // TODO: why needed?
		if(auto prev=isConstHere(decl)) if(prev.meaning is decl&&prev.loc==loc) return;
		auto cid=mk!Identifier(loc,decl.getId);
		cid.scope_=this;
		cid.meaning=decl;
		cid.type=type;
		cid.constLookup=true;
		cid.setSemCompleted();
		blockConst(decl,cid);
		recordAccess(cid,decl); // (renamed with the other accesses, e.g., to a split of `decl`, as for the const blocks of `mergeDeclProps`)
	}
	final void blockConst(Declaration decl,Identifier constBlock){
		if(!decl.isToplevelDeclaration){
			if(auto props=updateDeclProps(decl))
				props.constBlock~=constBlock;
			declProps.noteBlocked(decl);
		}
	}
	static struct ComponentConstBlock{
		Declaration decl;
		Expression component; // (an index, or a slice, see `ast.semantic_.getIdFromComponent`)
		Identifier read;
	}
	private ComponentConstBlock[] componentConstBlocks;
	final void recordComponentConstBlock(Declaration decl,Identifier read,Expression component)in{
		assert(decl&&!decl.isToplevelDeclaration);
		assert(!!read);
		assert(!!component);
	}do{
		if(auto props=declProps.tryGet(decl))
			if(props.constBlock.length&&props.constBlock[$-1] is read)
				componentConstBlocks~=ComponentConstBlock(decl,component,read);
	}
	int outerComponentConstBlocks(scope int delegate(ComponentConstBlock) dg){
		return 0;
	}
	final int nestedComponentConstBlocks(scope int delegate(ComponentConstBlock) dg){
		foreach(ccb;componentConstBlocks)
			if(auto r=dg(ccb)) return r;
		return outerComponentConstBlocks(dg);
	}
	final bool isComponentConstBlock(Identifier read){
		bool result=false;
		nestedComponentConstBlocks((ComponentConstBlock ccb){
			if(ccb.read is read) result=true;
			return result;
		});
		return result;
	}
	final Expression constComponent(Identifier read){ // (the component that a `const` block for the read `read` of its aggregate is for, if any)
		Expression result=null;
		nestedComponentConstBlocks((ComponentConstBlock ccb){
			if(ccb.read !is read) return 0;
			result=ccb.component;
			return 1;
		});
		return result;
	}
	final bool hasNonComponentConstBlock(Declaration decl){
		for(auto d=decl;d;d=d.splitFrom)
			foreach(ref prop;nestedDeclProp(d))
				foreach(read;prop.constBlock)
					if(!isComponentConstBlock(read)) return true;
		return false;
	}
	static if(language==psi)
	final bool componentConstBlocksAllow(Declaration decl,Expression write,Location loc){ return false; }
	else
	final bool componentConstBlocksAllow(Declaration decl,Expression write,Location loc){
		import ast.semantic_:guaranteedDisjointAccesses,InType;
		bool any=false,result=true;
		for(auto d=decl;d;d=d.splitFrom)
			foreach(ref prop;nestedDeclProp(d)){
				foreach(read;prop.constBlock){
					any=true;
					bool component=false;
					nestedComponentConstBlocks((ComponentConstBlock ccb){
						if(ccb.read !is read) return 0;
						component=true;
						if(!guaranteedDisjointAccesses(ccb.component,write,loc,this,InType.no)) // (also within the bounds of slices, e.g., `x[0..2][k]` and `x[3]`)
							result=false;
						return 1;
					});
					if(!component||!result) return false;
				}
			}
		return any&&result;
	}
	final bool componentConstBlocksOnly(Declaration decl){ // (the `const` blocks of `decl` and the versions that it is split from are those of components, see `componentConstBlocksAllow`)
		bool any=false;
		for(auto d=decl;d;d=d.splitFrom)
			foreach(ref prop;nestedDeclProp(d)){
				foreach(read;prop.constBlock){
					any=true;
					bool component=false;
					nestedComponentConstBlocks((ComponentConstBlock ccb){
						if(ccb.read !is read) return 0;
						component=true;
						return 1;
					});
					if(!component) return false;
				}
			}
		return any;
	}
	final bool isRedefined(Declaration decl){
		auto current=peekSymtab(decl.getId,true);
		if(!current&&decl.scope_&&decl.scope_.getFunction() !is getFunction()) return false; // (a capture, which the function cannot change, e.g., `xs` for `if xs[i]{ … }` in a local function)
		return current !is decl;
	}
	final bool componentConstBlockRedefined(ConstBlockContext context){
		foreach(ccb;componentConstBlocks[context.numComponentConstBlocks..$])
			if(isRedefined(ccb.decl))
				return true;
		return false;
	}
	static if(language==silq)
	final bool derivesConditionAgain(ConstBlockContext context,Expression cond,ref SetX!Declaration kept,ref MapX!(Declaration,Dependency) dependenciesBefore){ // (whether the branches of the quantum condition `cond`, whose analysis started at `context`, change components of a variable of which it only reads others, so that it is evaluated again after them with the new version to uncompute it, e.g., `w` for `if w[0]&&z { w[1]:=H(w[1]); } else { z=true:𝔹; }`; `kept`: the other variables that it reads and whose values the branches change, e.g., `z`; `dependenciesBefore`: see `conditionDependencies`)
		import ast.semantic_:readComponent;
		SetX!Declaration changed;
		IdMapSX!(Expression,bool) classical; // (the variables of which it reads a classical component, whose value is kept in any case, see `ast.semantic_.keepConditionReads`)
		foreach(x;cond.subexpressions) if(auto id=readComponent(x,true)) classical[id]=true;
		foreach(x;cond.subexpressions){
			auto id=cast(Identifier)x;
			auto decl=id&&id !in classical?id.meaning:null;
			if(!decl||decl.isToplevelDeclaration()||decl.scope_&&decl.scope_ !is this&&decl.scope_.isNestedIn(this)||!isRedefined(decl)) continue; // (not a variable of a `let` in the condition)
			auto current=peekSymtab(decl.getId,true);
			bool component=false,consumed=id.consumedDuringBorrow;
			foreach(ccb;componentConstBlocks[context.numComponentConstBlocks..$]) if(ccb.read is id||ccb.read.id==id.id&&ccb.read.loc.rep is id.loc.rep){ // (a copy for a read in a nested scope, e.g., of `x[0]` in `a&&x[0]`, see `mergeDeclProps`)
				component=true;
				consumed|=ccb.read.consumedDuringBorrow;
			}
			if(!current||cast(DeadDecl)current||current.canonicalSource !is decl.canonicalSource&&(!component||consumed)) kept.insert(decl);
			else if(component) changed.insert(decl);
		}
		import ast.semantic_:typeForDecl,readsComponentsPartially;
		bool derives=false,recomputes=true;
		foreach(decl;changed) if(decl !in kept){
			derives=true;
			auto type=typeForDecl(decl);
			auto dep=dependenciesBefore.get(decl,Dependency(!(type&&type.isClassical())));
			if(dep.isTop) recomputes=false;
			else foreach(x;dep.dependencies) if(isRedefined(x)) recomputes=false;
		}
		if(!derives||!kept.length||!recomputes) return derives;
		return !readsComponentsPartially(cond,kept); // (otherwise, whole aggregates would have to be kept: the backend computes the condition from the versions before the branches again, which it can compute from their dependencies)
	}
	final bool componentConstBlockConsumedDuringBorrow(ConstBlockContext context){
		foreach(ccb;componentConstBlocks[context.numComponentConstBlocks..$])
			if(isRedefined(ccb.decl)&&ccb.read.consumedDuringBorrow)
				return true;
		return false;
	}
	static struct TrackedTemporary{
		Expression expr;
		Dependency dep;
		Identifier read; // for recordConstBlockedConsumption
		Expression component; // (that the use replaces, if any, whose aggregate it only borrows, e.g., `x[0]` for `x[0]=true;`)
		TrackedTemporary dup(){
			return TrackedTemporary(expr,dep.dup,read,component);
		}
	}
	final bool trackTemporary(Expression expr){
		//imported!"util.io".writeln("TRACKING: ",expr," ",expr.loc);
		import ast.semantic_:getDependency;
		auto implicitDup=expr.implicitDup;
		expr.implicitDup=false;
		auto dep=getDependency(expr,this);
		expr.implicitDup=implicitDup;
		if(dep.isTop) return false;
		trackedTemporaries~=TrackedTemporary(expr,dep);
		if(auto id=cast(Identifier)expr){
			if(id.implicitDup&&id.meaning) {
				recordImplicitDup(id);
			}
		}
		return true;
	}
	void pinLastUse(Declaration decl){
		lastUses.pin(decl,true);
	}
	private struct TypeConstBlockEntry{
		Declaration decl;
	}
	private TypeConstBlockEntry[] typeConstBlockLog;
	private static void releaseTypeConstBlockEntry(TypeConstBlockEntry entry){
		auto decl=entry.decl;
		assert(decl.typeConstBlockDepth>0);
		if(--decl.typeConstBlockDepth==0) decl.typeConstBlocker=null;
	}
	final void recordTypeConstBlock(Declaration decl)in{
		assert(!!decl);
	}do{
		typeConstBlockLog~=TypeConstBlockEntry(decl);
		decl.typeConstBlockDepth++;
	}
	final size_t saveTypeConstBlocks(){
		return typeConstBlockLog.length;
	}
	final void releaseTypeConstBlocks(size_t save,bool doRelease)in{
		assert(save<=typeConstBlockLog.length);
	}do{
		foreach_reverse(i;save..typeConstBlockLog.length){
			auto entry=typeConstBlockLog[i];
			if(doRelease) releaseTypeConstBlockEntry(entry);
		}
		typeConstBlockLog.length=save;
	}
	final void filterTypeConstBlocks(size_t save,Expression type)in{
		assert(save<=typeConstBlockLog.length);
	}do{
		filterTypeConstBlocks(save,(Declaration decl){
			if(!type) return false;
			foreach(id;type.freeIdentifiers){
				if(id.meaning&&id.meaning.canonicalSource is decl.canonicalSource)
					return true;
			}
			return false;
		});
	}
	final void filterTypeConstBlocks(size_t save,scope bool delegate(Declaration) keep)in{
		assert(save<=typeConstBlockLog.length);
	}do{
		size_t j=save;
		foreach(i;save..typeConstBlockLog.length){
			auto entry=typeConstBlockLog[i];
			if(keep(entry.decl)) typeConstBlockLog[j++]=entry;
			else releaseTypeConstBlockEntry(entry);
		}
		typeConstBlockLog.length=j;
	}
	final void recordConstBlockedConsumption(Identifier read,Identifier use,Expression component=null)in{
		assert(!!read.meaning);
		assert(read.scope_);
	}do{
		if(read.meaning.isSemError()) return;
		import ast.semantic_:getDependency;
		auto dep=getDependency(read,read.scope_); // can already be top, will cause an error later
		substituteConsumed(dep,read.scope_.consumedDepLog); // (that of a version which the scope has already split into the branches, e.g., `t` for the lazy consumption in `if t { a:=X(a); } else { if c { x:=X(t); } }` after `t:=dup(a);`, which the merge of the inner branches performs when `a` is gone)
		read.scope_.trackedTemporaries~=TrackedTemporary(use,dep,read,component);
	}
	final void recordImplicitDup(Identifier id)in{
		assert(!!id);
		assert(id.implicitDup);
		assert(!id.constLookup);
		assert(!!id.meaning);
		assert(id.scope_ is this);
	}do{
		if(!id.meaning.isToplevelDeclaration()&&!id.typeofSuppressedCapture){
			if(isConsumable(id)) lastUses.implicitDup(id);
		}
	}

	final bool checkImplicitDupCancel(Identifier id)in{
		assert(id&&id.meaning);
	}do{
		return checkDeclarationCancel(id.meaning,id);
	}
	final bool checkDeclarationCancel(Declaration decl,Identifier use)in{
		assert(!!decl);
	}do{
		if(use&&use.isSemError()) return false;
		bool ok=true;
		Identifier[] accesses; // TODO: use ranges?
		if(auto declProp=declProps.tryGetAny(decl)) accesses=declProp.accesses;
		if(use&&use.scope_ !is this) // (all accesses here are after `use`, also those of versions split from `decl` in nested scopes)
			foreach(e;declProps.inOrder) if(e[0] !is decl&&e[0].isDerivedFrom(decl)) accesses~=e[1].accesses;
		if(accesses.length){
			bool seen=false;
			DeadDecl[] failures;
			foreach(access;accesses){
				if((!use||use.scope_!is this||seen)&&access !is use){
					if(ok&&use){
						if(auto cd=recordConsumption(decl,use))
							failures~=cd;
					}
					ok=false;
					if(use) use.setSemForceError();
					decl.setSemForceError();
					access.setSemForceError();
					import ast.semantic_:undefinedIdentifierError;
					undefinedIdentifierError(access,failures,this);
				}
				if(use&&access is use) seen=true;
			}
			// TODO: can we have `use.sstate != SemState.error` here?
		}
		static if(language==silq) if(ok&&use&&use.scope_ is this) ok=checkDeclarationCancelOuter(decl,use);
		return ok;
	}
	static if(language==silq)
	private bool checkDeclarationCancelOuter(Declaration decl,Identifier use){ // (accesses after the enclosing branches were analyzed before the cancellation)
		bool ok=true;
		DeadDecl[] failures;
		void reportLater(Identifier access,Scope sc){
			if(ok) if(auto cd=recordConsumption(decl,use)) failures~=cd;
			ok=false;
			use.setSemForceError();
			decl.setSemForceError();
			access.setSemForceError();
			import ast.semantic_:undefinedIdentifierError;
			undefinedIdentifierError(access,failures,sc);
		}
		static Declaration origin(Declaration d){ while(d.splitFrom) d=d.splitFrom; return d; }
		void visitActive(Scope sc){ // (accesses in nested scopes after the use that are still being analyzed)
			foreach(nsc;sc.activeNestedScopes){
				foreach(e;nsc.declProps.inOrder){
					if(origin(e[0]) !is origin(decl)) continue;
					foreach(access;e[1].accesses) if(!access.isSemError()) reportLater(access,nsc);
				}
				visitActive(nsc);
			}
		}
		for(auto inner=cast(NestedScope)this;inner;inner=cast(NestedScope)inner.parent){
			auto outer=inner.parent;
			if(!outer||outer.getFunction() !is getFunction()) break;
			if(!outer.activeNestedScopes.canFind(inner)) visitActive(outer);
			DeclProp* prop=null;
			for(auto d=decl;d&&!prop;d=d.splitFrom) prop=outer.declProps.tryGetAny(d);
			if(!prop) continue;
			auto siblings=inner.getSiblingScopes();
			bool seen=false;
			foreach(access;prop.accesses){
				if(access is use){
					seen=true;
					continue;
				}
				if(!seen||!access.scope_||access.scope_.isNestedIn(inner)) continue;
				if(siblings.any!(sib=>sib !is inner&&access.scope_.isNestedIn(sib))) continue; // (on another path)
				reportLater(access,outer);
			}
		}
		return ok;
	}

	final bool cancelImplicitDup(Identifier id)in{
		assert(!!id.implicitDup);
		assert(!!id.meaning);
		assert(!id.constLookup);
	}do{
		if(id.typeofSuppressedCapture) return true;
		bool ok=true;
		if(!checkConsumable(id)){
			ok=false;
			id.setSemForceError();
			id.meaning.setSemForceError();
		}
		lastUses.cancelImplicitDup(id.meaning); // TOOD: what if this fails?
		return ok;
	}
	final void pushTrackedTemporaryDependencies(Declaration decl,Identifier consumedAt){
		foreach(ref tt;trackedTemporaries){
			if(tt.dep.isTop) continue;
			auto ownLoss=tt.read&&tt.read.meaning&&tt.read.meaning.getId==decl.getId&&getDependency(decl).lostVar; // (for notes: why the variable that it reads cannot be computed again, not its consumption)
			this.pushUp(tt.dep,decl,ownLoss?null:consumedAt);
			if(!tt.dep.isTop) continue;
			if(auto id=cast(Identifier)tt.expr){
				if(!tt.read){
					if(id.implicitDup&&id.meaning){ // implicit dup no longer recomputable
						if(!cancelImplicitDup(id)){
							decl.setSemForceError();
						}
					}
				}
			}
		}
	}
	final bool checkTrackedTemporaries(TrackedTemporary[] trackedTemporaries,Expression parent){
		//imported!"util.io".writeln("CHECKING TEMPORARIES: ",trackedTemporaries," ",parent);
		bool success=true;
		foreach(ref tt;trackedTemporaries){
			if(!tt.dep.isTop){ // nothing to do for recomputable temporaries
				if(!cast(Identifier)tt.expr){
					noteRecomputedTemporary(tt.dep);
					lastUses.temporary(tt.expr,tt.dep,this);
				}
				continue;
			}
			if(auto id=cast(Identifier)tt.expr){
				if(tt.read){ // non-recomputable const-blocked consumption
					if(id.meaning&&(tt.component||!id.constLookup&&!id.implicitDup)){
						success=false;
						assert(tt.read.meaning);
						if(!id.isSemError()){ // (otherwise it is reported, also for the read of another enclosing condition)
							blockConst(tt.read.meaning,tt.read); // TODO: why needed?
							auto reported=tt.read.meaning.isSemError();
							import ast.semantic_:checkNonConstDecl;
							if(tt.component&&!reported&&!checkNonConstDecl("assign to",tt.read.meaning,id.loc,tt.read.scope_,false,false,true,tt.component)) tt.read.meaning.setSemForceError();
							if(tt.read.scope_.checkConsumable(id,tt.read.meaning))
								assert(tt.read.meaning.isSemError);
							else if(!reported) explainUnknownDependency(tt.read.meaning,tt.dep);
						}
						id.setSemForceError();
						id.meaning.setSemForceError();
						parent.setSemForceError();
					}
				}
			}
		}
		foreach(ref tt;trackedTemporaries){
			//imported!"util.io".writeln("CHECKING TRACKED TEMPORARY: ",tt);
			if(!tt.dep.isTop) continue;
			if(auto id=cast(Identifier)tt.expr){
				if(id.isSemError()) parent.setSemForceError();
				continue;
			}
			success=false;
			import ast.semantic_:nonLiftedError;
			bool reported=false; // (e.g., for `X(b)` in `X(b)&c`)
			foreach(e;tt.expr.subexpressions) if(e.isSemError()) reported=true;
			static if(language==silq) if(!reported) imported!"ast.semantic_".refreshOperands(tt.expr,this);
			if(!reported) nonLiftedError(tt.expr,this,tt.dep);
			else tt.expr.setSemForceError();
			tt.expr.setSemError();
			parent.setSemForceError();
		}
		return success;
	}
	final Identifier isConst(Declaration decl){
		foreach(ref prop;nestedDeclProp(decl)){
			auto r=prop.constBlock;
			if(r.length) return r[$-1];
		}
		return null;
	}
	final bool isConstBesides(Declaration decl,scope bool delegate(Identifier) ignored){ // (`isConst` by other reads than the `ignored` ones, see `ast.semantic_.openExitArrays`)
		foreach(ref prop;nestedDeclProp(decl)) foreach(read;prop.constBlock) if(!ignored(read)) return true;
		return false;
	}
	final Declaration[] constBlocked(){ // (a superset of the declarations that `isConst` holds for)
		Declaration[] r;
		foreach(ref props;&nestedDeclProps) r~=props.blocked;
		return r;
	}
	final void inheritConstBlocks(Declaration prev,Declaration new_){ // new_ replaces prev, so it inherits prev's active const blocks
		inheritConstBlocks(prev,new_,&nestedDeclProps);
	}
	final void inheritOuterConstBlocks(Declaration prev,Declaration new_){ // (only those of the enclosing scopes, not the ones of this scope, which the statement that ends them resets, e.g., the `const` block of the condition of a conditional for the version that its merge defines, see `mergeSym`)
		inheritConstBlocks(prev,new_,&outerDeclProps);
	}
	private void inheritConstBlocks(Declaration prev,Declaration new_,scope int delegate(scope int delegate(ref DeclProps)) declPropsLevels){
		foreach(ref props;declPropsLevels){
			bool done=false;
			for(auto d=prev;d&&!done;d=d.splitFrom)
				if(auto prop=props.tryGet(d))
					if(prop.constBlock.length){
						auto reads=prop.constBlock;
						auto nprop=props.active(new_);
						foreach(read;reads) if(!nprop.constBlock.canFind!"a is b"(read)) nprop.constBlock~=read; // (once, also for the versions of several branches, see `merge`)
						props.noteBlocked(new_);
						done=true;
					}
		}
	}
	static struct ConstBlockContext{
		private MapX!(Declaration,Identifier[]) constBlock;
		private size_t numTrackedTemporaries;
		private size_t numComponentConstBlocks;
	}
	final ConstBlockContext saveConst(){
		MapX!(Declaration,Identifier[]) constBlock;
		foreach(decl;declProps.withConstBlocks()) constBlock[decl]=declProps.tryGet(decl).constBlock;
		return ConstBlockContext(constBlock,trackedTemporaries.length,componentConstBlocks.length);
	}
	private void recordResetConst(Declaration decl,Identifier[] ended,ref Expression parent,bool isStatement,bool inType){ // (`ended`: the reads of `decl` that end)
		if(auto lu=lastUses.get(decl,true)) if(lu.isConsumption()) lastUses.constReadsEnd(ended);
		recordResetConst(decl,ended[$-1],parent,isStatement,inType);
	}
	private void recordResetConst(Declaration decl,Identifier constBlock,ref Expression parent,bool isStatement,bool inType)in{
		assert(decl&&constBlock);
	}do{
		if(constBlock is parent&&!(!constBlock.type||constBlock.type.isClassical())) return; // TODO: would be nice if we would not need this, can happen e.g. in consumeArray
		if(auto lu=lastUses.get(decl,true)){
			if(lu.isConsumption()){
				if(constBlock.meaning){
					if(dependencyTracked(constBlock.meaning)&&!getDependency(constBlock.meaning).isTop){ // TODO: make this condition unnecessary?
						if(lu.kind==LastUse.Kind.consumption){
							lastUses.synthesizedForget(constBlock.meaning,null,this,parent);
						}
					}
				}
				return;
			}
			if(lu.kind==LastUse.Kind.implicitDup) return;
		}
		if(constBlock.scope_&&constBlock.meaning&&!constBlock.meaning.isToplevelDeclaration()){
			if(constBlock.meaning.isSemError()&&!constBlock.scope_.dependencyTracked(constBlock.meaning)) return; // (replaced after an error)
			if(constBlock.meaning !is decl) if(auto lu=lastUses.get(constBlock.meaning,true)) if(lu.isConsumption()) return; // (`decl` replaces the version that was read, whose last use is its consumption, e.g., `w` before `if a&&w[0]{ w[1]:=H(w[1]); }`)
			lastUses.constUse(constBlock,parent,isStatement,inType);
		}
	}
	final bool resetConst(ConstBlockContext context,ref Expression parent,bool isStatement,bool inType){
		Identifier[] lookupSnapshot(Declaration decl){
			for(auto d=decl; d; d=d.splitFrom){
				if(auto r=context.constBlock.get(d,null)) return r;
			}
			return null;
		}
		Declaration[] versions(Declaration decl){ // (with properties, also those split from it, in the order of the properties)
			Declaration[] r;
			SetX!Declaration seen;
			void visit(Declaration d){
				if(d in seen) return;
				seen.insert(d);
				r~=d;
				foreach(s;d.splitInto) visit(s);
			}
			visit(decl);
			return declProps.ordered(r,(ref DeclProp p)=>true);
		}
		Declaration lookupCurrent(Declaration decl){
			if(declProps.tryGet(decl)) return decl;
			auto r=versions(decl);
			return r.length?r[0]:null;
		}
		auto affected=declProps.withConstBlocks(); // (the others keep their empty `const` blocks)
		foreach(decl,_;context.constBlock) affected~=versions(decl);
		foreach(decl;declProps.ordered(affected,(ref DeclProp p)=>true)){
			auto prop=declProps.tryGet(decl);
			auto nconstBlock=lookupSnapshot(decl);
			if(prop.constBlock.length&&prop.constBlock!=nconstBlock){
				auto reads=prop.constBlock;
				static Identifier[] ended(Identifier[] reads,Identifier[] nconstBlock){ Identifier[] r; foreach(read;reads) if(!nconstBlock.canFind(read)) r~=read; return r; } // (not a closure: this function would allocate its frame for each expression that the analysis resets, e.g., for each entry of a large table)
				auto endedReads=ended(reads,nconstBlock);
				recordOuterConstReads(decl,endedReads);
				prop.constBlock=nconstBlock; // (the forget after the last use follows the reads that end here, e.g., both in `t⊕t`)
				if(nconstBlock.length) declProps.noteBlocked(decl);
				recordResetConst(decl,endedReads.length?endedReads:reads[$-1..$],parent,isStatement,inType);
			}
			prop.constBlock=nconstBlock;
			if(nconstBlock.length) declProps.noteBlocked(decl);
			else declProps.noteAdded(decl);
		}
		foreach(decl,constBlock;context.constBlock){
			auto current=lookupCurrent(decl);
			if(!current) continue; // declaration was consumed/removed entirely
			auto prop=declProps.tryGet(current);
			assert(prop&&prop.constBlock==constBlock,text(prop is null," ",prop?prop.constBlock:null," ",constBlock));
		}
		auto success=checkTrackedTemporaries(trackedTemporaries[context.numTrackedTemporaries..$],parent);
		trackedTemporaries=trackedTemporaries[0..context.numTrackedTemporaries];
		componentConstBlocks=componentConstBlocks[0..context.numComponentConstBlocks];
		return success;
	}
	static struct OuterConstRead{
		Declaration decl;
		Identifier read;
		Expression component;
	}
	OuterConstRead[]* outerConstReads=null; // (const reads of outer variables that are reset, e.g., within a `let` expression in a `const` position)
	private void recordOuterConstReads(R)(Declaration decl,R reads){
		Scope owner=this; // (the body of the `let` expression, also for the reads in the blocks of its statements, e.g., of a `with` statement, which its result can depend on)
		while(owner&&!owner.outerConstReads){
			auto ns=cast(NestedScope)owner;
			if(!ns||cast(FunctionScope)owner) return;
			owner=ns.parent;
		}
		if(!owner||decl.scope_&&decl.scope_.isNestedIn(owner)&&!decl.splitFrom) return;
		foreach(read;reads){
			Expression component=null;
			foreach(ccb;componentConstBlocks) if(ccb.read is read) component=ccb.component;
			*owner.outerConstReads~=OuterConstRead(decl,read,component);
		}
	}
	final bool resetConst(ref Expression parent,bool isStatement,bool inType){
		foreach(decl;declProps.withConstBlocks()){
			auto prop=declProps.tryGet(decl);
			if(prop.constBlock.length){
				auto reads=prop.constBlock;
				recordOuterConstReads(decl,reads);
				prop.constBlock=[];
				declProps.noteAdded(decl);
				recordResetConst(decl,reads,parent,isStatement,inType);
			}
		}
		auto success=checkTrackedTemporaries(trackedTemporaries,parent);
		trackedTemporaries=[];
		componentConstBlocks=[];
		return success;
	}
	final void resetLocalComponentReplacements(){
		foreach(decl;declProps.withReplacements()){
			declProps.tryGet(decl).componentReplacements=[];
			declProps.noteAdded(decl);
		}
	}
	final DeclProp.ComponentReplacement[] localComponentReplacements(){
		typeof(return) r;
		foreach(decl;declProps.withReplacements())
			r~=declProps.tryGet(decl).componentReplacements;
		return r;
	}
	final DeclProp.ComponentReplacement[][] localComponentReplacementsByDecl(){
		Declaration[] decls;
		typeof(return) r;
		foreach(decl;declProps.withReplacements()){
			decls~=decl;
			r~=declProps.tryGet(decl).componentReplacements;
		}
		sort!"a[0].getName<b[0].getName"(zip(decls,r));
		return r;
	}
	DeclProp.ComponentReplacement*[] allComponentReplacements(){ // TODO: get rid of this?
		typeof(return) r=[];
		foreach(ref props;&nestedDeclProps){
			foreach(decl;props.withReplacements()){
				auto prop=props.tryGet(decl);
				r~=iota(prop.componentReplacements.length).map!(i=>&prop.componentReplacements[i]).array;
			}
		}
		return r;
	}
	final DeclProp.ComponentReplacement*[] componentReplacements(Declaration decl){ // TODO: get rid of this?
		typeof(return) r=[];
		foreach(ref prop;nestedDeclProp(decl))
			r~=iota(prop.componentReplacements.length).map!(i=>&prop.componentReplacements[i]).array;
		return r;
	}
	// the component replacements of the versions of the aggregate that `decl` derives from, which also apply to it (through
	// splits, merges, promotions and writes of other components, e.g., to `x` after `x[2]:=X(x[2]);` in the body of
	// `with{ t:=x[1]; }do{ … }`), with the versions they are registered for
	final bool mayHaveComponentReplacements(){ // (some declaration here or in an enclosing scope, see `DeclProps.noteReplaced`)
		foreach(ref props;&nestedDeclProps) if(props.replaced.length) return true;
		return false;
	}
	final Q!(Declaration,DeclProp.ComponentReplacement*)[] versionComponentReplacements(Declaration decl){
		typeof(return) r=[];
		if(!mayHaveComponentReplacements()) return r; // (usually: otherwise, each version would look for its properties in each scope)
		if(!decl.replacementVersions.length){ // (the versions of one chain of splits are distinct)
			for(auto d=decl;d;d=d.splitFrom) foreach(crepl;componentReplacements(d)) r~=q(d,crepl);
			return r;
		}
		Declaration[] visited;
		void add(Declaration version_){
			for(auto d=version_;d;d=d.splitFrom){ // (the replacements may move to a split, see `DeclProps.replaceDecl`)
				if(visited.canFind(d)) continue;
				visited~=d;
				foreach(crepl;componentReplacements(d)) r~=q(d,crepl);
			}
		}
		add(decl);
		foreach(version_;decl.replacementVersions) add(version_);
		return r;
	}
	final void deriveVersion(Declaration from,Declaration into){ // (`into` is a version of the aggregate `from`, see `versionComponentReplacements`)
		void add(Declaration version_){
			if(componentReplacements(version_).length&&!into.replacementVersions.canFind(version_)) into.replacementVersions~=version_; // (e.g., not the versions of the earlier writes of components that have completed)
		}
		foreach(version_;from.replacementVersions) add(version_);
		add(from);
	}
	final DeclProp.ComponentReplacement* blockingComponentReplacement(Declaration decl){
		auto blocking=versionComponentReplacements(decl).find!(vcrepl=>vcrepl[1].blocksAggregate);
		return blocking.empty?null:blocking.front[1];
	}
	final bool blockedRedefinitionError(Declaration newDecl,Declaration oldDecl){
		auto blocking=blockingComponentReplacement(oldDecl);
		if(!blocking) return false;
		if(!oldDecl.isSemError()&&!newDecl.isSemError()){
			redefinitionError(newDecl,oldDecl);
			note("replaced component is here",blocking.location.loc);
		}
		newDecl.setSemError();
		return true;
	}
	static struct ComponentReplacementContext{ // (of the declarations whose properties were active, in the order of the properties: only the nonempty ones, see `restoreLocalComponentReplacements`)
		private MapX!(Declaration,Q!(size_t,DeclProp.ComponentReplacement[])) componentReplacements; // (with `DeclProp.activated`)
		private size_t numActivated,numRetired; // (at the move; `numRetired`: the length of `DeclProps.removedLog`)
		bool empty(){ return !componentReplacements.length; }
	}
	final ComponentReplacementContext moveLocalComponentReplacements(){ // TODO: get rid of this
		MapX!(Declaration,Q!(size_t,DeclProp.ComponentReplacement[])) r;
		foreach(decl;declProps.withReplacements()){
			auto prop=declProps.tryGet(decl);
			r[decl]=q(prop.activated,prop.componentReplacements);
			prop.componentReplacements=[];
			declProps.noteAdded(decl);
		}
		if(!declProps.numMoves++) declProps.removedLog=null;
		return typeof(return)(r,declProps.numActivated,declProps.removedLog.length);
	}
	final void isolateComponentReplacements(){ // TODO: this is a bit hacky
		foreach(decl;declProps.withReplacements()){
			auto prop=declProps.tryGet(decl);
			prop.componentReplacements=prop.componentReplacements.dup;
		}
	}
	final void restoreLocalComponentReplacements(ComponentReplacementContext previous){ // TODO: get rid of this
		// (as for all properties that were active at the move, in their order: those with replacements then, and those that are empty now or still retired are not changed)
		Q!(size_t,Declaration,DeclProp.ComponentReplacement[])[] todo;
		foreach(decl,e;previous.componentReplacements) todo~=q(e[0],decl,e[1]);
		auto log=declProps.removedLog;
		if(previous.numRetired<=log.length) foreach(e;log[previous.numRetired..$]){ // (active at the move, then retired or renamed: activated again or recorded anew, or emptied)
			if(e[0] in previous.componentReplacements||e[1]>previous.numActivated) continue;
			todo~=q(e[1],e[0],cast(DeclProp.ComponentReplacement[])null);
		}
		foreach(d;declProps.withReplacements()){ // (emptied)
			if(d in previous.componentReplacements) continue;
			if(auto p=declProps.tryGet(d)) if(p.activated<=previous.numActivated) todo~=q(p.activated,d,cast(DeclProp.ComponentReplacement[])null);
		}
		sort!"a[0]<b[0]"(todo);
		SetX!Declaration seen;
		foreach(t;todo){
			if(t[1] in seen) continue;
			seen.insert(t[1]);
			updateDeclProps(t[1]).componentReplacements=t[2];
			if(t[2].length) declProps.noteReplaced(t[1]);
			else declProps.noteAdded(t[1]);
		}
		if(declProps.numMoves) declProps.numMoves--;
	}
	Q!(Declaration,Identifier)[] pendingConsumptions;
	final bool consumesOnlyAt(Id id,Scope path){ // (of a variable from outside this scope that this scope or a nested one consumed: so far, only on the path of `path`, a nested scope whose analysis is in progress, e.g., one that returns, or on other paths that do not reach the end of this scope, so that the others keep its value)
		if(!path||!path.isNestedIn(this)) return false;
		bool keeps(Declaration d){ // (the value from outside)
			auto source=d.canonicalSource;
			return source.scope_&&!source.scope_.isNestedIn(this);
		}
		if(auto cur=rnsymtab.get(id,null)) return !cast(DeadDecl)cur&&keeps(cur);
		bool leaves(Scope s){ // (in a branch that returns, see `BlockScope.leavesByReturn`, e.g., the first one of `if c { x:=X(x); return x; } else if d { return x; }`)
			static if(language==silq)
				for(auto nsc=cast(NestedScope)s;nsc&&nsc !is this&&nsc.isNestedIn(this);nsc=cast(NestedScope)nsc.parent)
					if(auto bs=cast(BlockScope)nsc) if(bs.leavesByReturn) return true;
			return false;
		}
		bool found=false;
		foreach(p;pendingConsumptions) if(p[0].getId==id){
			if(!keeps(p[0])||!p[1].scope_||!p[1].scope_.isNestedIn(path)&&!leaves(p[1].scope_)) return false;
			found=true;
		}
		if(auto nsc=cast(NestedScope)this){ // (a variable that is forgotten where a branch returns, e.g., `t` for `if c { x:=X(x); return (x,u); }` after `t:=!x; u:=y⊕t;`)
			if(id in nsc.forgottenOtherwise) return false;
			if(id in nsc.forgottenByReturns) return true;
		}
		return found;
	}
	final ConsumedDecl recordConsumption(Declaration decl,Identifier use){
		if(allowMerge){
			if(use) pendingConsumptions~=q(decl,use);
			return null;
		}
		if(!use) return null;
		static if(language==silq){
			auto earlyForgotten=decl.earlyForgotten;
			decl.earlyForgotten=null;
			ConsumedDecl cd;
			auto earlyReturn=decl.forgottenBeforeEarlyReturn;
			if(earlyForgotten){
				cd=new IllegalConsumedDecl(decl,use,earlyForgotten);
			}else if(earlyReturn){
				cd=new EarlyReturnForgottenDecl(decl,use,earlyReturn);
			}else if(auto vd=cast(VarDecl)decl){
				auto cvd=vd;
				for(auto svd=cast(VarDecl)vd.splitFrom;!cvd.outOfScopeCause&&svd;svd=cast(VarDecl)svd.splitFrom) if(svd.outOfScopeCause&&svd.outOfScopeUse is use) cvd=svd; // (consumed with the version that it was split from)
				if(cvd.outOfScopeCause){
					cd=new OutOfScopeDecl(decl,use,cvd.outOfScopeCause,cvd.outOfScopeDup,cvd.outOfScopeMerged,cvd.outOfScopeDiverged,cvd.outOfScopeKeptValue,cvd.outOfScopeKeptAfterAbort);
					vd.outOfScopeUse=use;
				}
			}
			if(!cd) cd=new ConsumedDecl(decl,use);
		}else auto cd=new ConsumedDecl(decl,use);
		if(decl.rename){
			cd.rename=new Identifier(decl.rename.id);
			cd.rename.loc=decl.rename.loc;
		}
		cd.scope_=decl.scope_;
		cd.setSemCompleted();
		if(canInsert(cd.name.id)){
			symtabInsert(cd);
			if(decl.scope_ is this){
				auto vd=cast(VarDecl)decl;
				if(vd&&vd.isTemporary||consumedTemporaries.any!(t=>t.name.id==decl.name.id)) consumedTemporaries~=cd; // (also a later version, e.g., the component of an index replacement)
			}
		}
		return cd;
	}
	private ConsumedDecl[] consumedTemporaries; // (in the current statement, see `afterStatement`)
	final Identifier isConstThroughSplits(Declaration decl){ // (as `isConst` for `decl`, and then for each version that it is split from)
		// one walk over the scopes instead of one for each version: each scope lists the declarations whose `const` blocks may be nonempty
		Identifier read=null;
		auto distance=size_t.max; // (the number of splits from `decl` to the version that `read` blocks)
		foreach(ref props;&nestedDeclProps){
			foreach(d;props.blocked){
				auto prop=props.tryGet(d);
				if(!prop||!prop.constBlock.length) continue;
				size_t n=0;
				auto x=decl;
				for(;x&&x !is d&&n<distance;x=x.splitFrom) n++;
				if(x is d&&n<distance){ // (for the same version, the first scope has it)
					distance=n;
					read=prop.constBlock[$-1];
				}
			}
		}
		return read;
	}
	private Identifier[] constReadsThroughSplits(Declaration decl){ // (the last read in each scope whose `const` blocks keep `decl` or a version that it is split from, the innermost scope first, e.g., both conditions for `t` in `if t { if t { forget(t); } }`)
		Identifier[] r;
		foreach(ref props;&nestedDeclProps){
			foreach(d;props.blocked){
				auto prop=props.tryGet(d);
				if(!prop||!prop.constBlock.length) continue;
				auto x=decl;
				while(x&&x !is d) x=x.splitFrom;
				if(x&&!r.canFind!"a is b"(prop.constBlock[$-1])) r~=prop.constBlock[$-1];
			}
		}
		return r;
	}
	final Identifier isConstForUpdate(Declaration decl,bool component){ // (as `isConst`; if the update consumes or defines a component, also for reads of the versions that `decl` is split from, e.g., `v[1]` for the version of `v` in the `else` branch of `if v[1] { v[0]:=X(v[0]); } else { v[1]:=X(v[1]); }`, which exists because the other branch replaces a component; the consumption of a whole variable is recorded, see `recordConstBlockedUse`)
		static if(language==silq) if(component) return isConstThroughSplits(decl);
		return isConst(decl);
	}
	private void recordConstBlockedUse(Declaration decl,Identifier use,Expression consumedComponent,bool splitting,bool constBlockEnded){ // (see `consume`)
		if(auto read=isConstThroughSplits(decl)){
			auto csc=use.scope_&&use.scope_.isNestedIn(this)?use.scope_:this; // (where the component is consumed, e.g., in a branch, where facts can show that it is not borrowed: `k<2` for `x[k]` in `if x[3] { assert(k<2); x[k]:=X(x[k]); }`, also when the consumption reaches the scope of the `const` block)
			static if(language==silq) bool loopArgument=use.loopArgument&&componentConstBlocksOnly(decl); // (the function of the loop consumes the aggregate, but only changes the components that the analysis of the loop allowed, e.g., `x` for `x[i]` in `if x[3] { for i in 0..2 { x[i]:=X(x[i]); } }`: the condition is evaluated again after the branch to uncompute it, see `IteExp.condForget`)
			else enum loopArgument=false;
			if(!(consumedComponent&&csc.componentConstBlocksAllow(decl,consumedComponent,use.loc))&&!loopArgument){
				if(!splitting){
					for(auto d=decl;d;d=d.splitFrom){
						foreach(prop;nestedDeclProp(d)){
							foreach(block;prop.constBlock)
								block.consumedDuringBorrow=true;
						}
					}
				}
				if(!constBlockEnded) foreach(r;constReadsThroughSplits(decl)) recordConstBlockedConsumption(r,use,consumedComponent); // (after the end of the `const` block, `LastUse.checkConsumable` checks the dependency as it was there, e.g., `x` for `y:=dup(x); z:=cnot(y,y); return (x,z);`, whose consumption processes the last use of `y` first)
			}
		}
	}
	static if(language==silq) private void noteConsumption(Declaration decl,Identifier use,Expression component){ // (see `ast.semantic_.refreshAfterChange`)
		import ast.semantic_:activeRefreshes,noteRefreshConsumption;
		if(activeRefreshes.length&&use) noteRefreshConsumption(decl,use,component,this,forgetting is decl);
	}
	final void consumeFurtherComponent(Declaration decl,Identifier use,Expression component){ // (that a definition replaces, after `consume` for the first one, e.g., `x[1]` for `(x[0],x[1]):=(x[1],x[0]);`: the values that read the component before cannot be computed again from the new version of the aggregate, e.g., the condition of `if x[1]⊕1 { (x[0],x[1]):=(x[1],x[0]); }`)
		if(!decl.isSemError&&!use.isSemError) recordConstBlockedUse(decl,use,component,false,false);
		static if(language==silq) noteConsumption(decl,use,component);
	}
	final Declaration consume(Declaration decl,Identifier use,Expression consumedComponent=null,bool splitting=false,bool constBlockEnded=false){ // (`constBlockEnded`: a lazy consumption at a use where `decl` was `const`, see `LastUse.consume`)
		if(use&&!decl.isSemError&&!use.isSemError) recordConstBlockedUse(decl,use,consumedComponent,splitting,constBlockEnded);
		static if(language==silq) if(!splitting) noteConsumption(decl,use,consumedComponent);
		if(rnsymtab.get(decl.getId,null) !is decl) return null;
		if(cast(DeadDecl)decl) return null;
		if(auto fsc=providedCapture(decl)){ // (consumed or split through the function, as by a lookup that captures it by consumption: then its version of the function is consumed or split here)
			if(!use) return null;
			auto captured=fsc.addCapture(use,decl,Lookup.consuming,this);
			if(!captured||!captured.scope_||!captured.scope_.isNestedIn(fsc)) return null;
			return consume(captured,use,consumedComponent,splitting,constBlockEnded);
		}
		Expression type;
		return consumeImpl(decl,decl,type,true,use,consumedComponent,splitting); // TODO: separate splitting and consuming
	}
	final FunctionScope providedCapture(Declaration decl){ // (a variable from outside the function in the table of a nested scope, which the scope of the function does not have: a capture of which the function has no version that a restored state provides, see `updateStateSnapshot`, e.g., a classical capture that a redefinition makes consuming)
		if(!decl.scope_||decl.isToplevelDeclaration()||cast(FunctionScope)this) return null;
		Scope s=this;
		while(s&&!cast(FunctionScope)s) s=s.parentScope();
		auto fsc=cast(FunctionScope)s;
		if(!fsc||decl.scope_.isNestedIn(fsc)||fsc.rnsymtab.get(decl.getId,null) is decl) return null;
		return fsc;
	}
	final bool canSplit(Declaration decl)in{
		if(!decl.isToplevelDeclaration()&&!decl.isSemError)
			assert(decl.scope_&&this.isNestedIn(decl.scope_));
	}do{
		if(decl.scope_ is this) return true;
		if(decl.isToplevelDeclaration()) return false;
		import ast.semantic_:typeConstBlocked;
		if(decl.isPinned||typeConstBlocked(decl,this)) return false;
		if(isConst(decl)){
			if(!canRecompute(decl)) return false;
			noteDependencyResolved(getDependency(decl));
		}
		return true;
	}
	final Declaration split(Declaration decl,Identifier use)in{
		if(!decl.isToplevelDeclaration()&&!decl.isSemError)
			assert(decl.scope_&&this.isNestedIn(decl.scope_),text(decl));
	}do{
		if(decl.scope_ is this) return decl;
		if(!canSplit(decl)) return decl;
		Expression type;
		auto result=consume(decl,use,null,true);
		if(!result) return decl;
		unconsume(result);
		return result;
	}
	private bool forking=false; // (during `forkSplit`: the variables of this scope that depend on the version from the enclosing scope depend on its split here)
	final Declaration forkSplit(Declaration decl)in{ // (into sibling scopes that do not rejoin, e.g., the exit of a `do`-`while` loop: declarations whose types depend on `decl` are split as well)
		assert(decl.scope_&&this.isNestedIn(decl.scope_));
	}do{
		if(decl.scope_ is this) return decl;
		auto blocker=decl.typeConstBlocker;
		forking=true;
		scope(exit) forking=false;
		auto result=consume(decl,null,null,true);
		if(!result) return decl;
		unconsume(result);
		if(blocker) foreach(d;decl.splitInto) d.typeConstBlocker=blocker;
		return result;
	}
	final void unsplit(Declaration decl)in{
		assert(this is decl.scope_);
	}do{
		foreach(split;decl.splitInto){
			// assert(split !in split.scope_.lastUses.lastUses,text(split," ",split.scope_.lastUses.lastUses[split]));
			split.scope_.unsplit(split);
			split.scope_.lastUses.dropForgetAtSplit(split);
			if(split.scope_.consumedOuter.canFind(decl)){
				split.scope_.consumedOuter=split.scope_.consumedOuter.filter!(d=>d!is decl).array; // TODO: make more efficient
			}
			if(split.scope_.splitVars.canFind(split)){
				split.scope_.splitVars=split.scope_.splitVars.filter!(d=>d!is split).array; // TODO: make more efficient
			}
			if(split.scope_.forgottenVarsOnEntry.canFind(split)){
				split.scope_.forgottenVarsOnEntry=split.scope_.forgottenVarsOnEntry.filter!(d=>d!is split).array; // TODO: make more efficient
			}
			if(split.scope_.forgottenVars.canFind(split)){
				split.scope_.forgottenVars=split.scope_.forgottenVars.filter!(d=>d!is split).array; // TODO: make more efficient
			}
			if(split.scope_.mergedVars.canFind(split)){
				split.scope_.mergedVars=split.scope_.mergedVars.filter!(d=>d!is split).array; // TODO: make more efficient
				if(split.mergedInto&&split.mergedInto.scope_){
					split.mergedInto.scope_.unsplit(split.mergedInto);
					split.mergedInto.scope_.consume(split.mergedInto,null);
				}
			}
			split.scope_.consume(split,null);
		}
		decl.splitInto=[];
	}
	final void reinsert(Declaration decl){
		if(toRemove.canFind(decl))
			toRemove=toRemove.filter!(pdecl=>pdecl!is decl).array; // TODO: make more efficient
		symtabInsert(decl);
	}
	final void unconsume(Declaration decl)in{
		assert(decl.scope_ is null||decl.scope_ is this||decl.isSemError(),text(decl," ",decl.loc));
	}do{
		reinsert(decl);
		decl.scope_=this;
	}
	Declaration[] consumedOuter;
	SetX!Id forgottenByReturns,forgottenOtherwise; // (the names of those that are forgotten without a use, in nested branches that return, see `BlockScope.leavesByReturn`, or in other code)
	Declaration[] splitVars;
	final void splitVar(Declaration splitFrom,Declaration splitInto){
		if(splitFrom.isSemError())
			splitInto.setSemForceError();
		assert(splitFrom.scope_ !is splitInto.scope_);
		splitFrom.splitInto~=splitInto;
		splitInto.splitFrom=splitFrom;
		deriveVersion(splitFrom,splitInto);
		splitVars~=splitInto;
	}
	final void resetSplits(Declaration decl){
		void rec(Declaration cdecl){
			foreach(split;cdecl.splitInto){
				if(split.isSemError())
					decl.setSemForceError();
				replaceNested(split,decl);
				rec(split);
			}
			cdecl.splitInto=[];
		}
		rec(decl);
	}
	private void replaceNested(Declaration splitFrom,Declaration splitInto){ // (in the merged nested scopes: a scope mentions its own versions, those of the scopes that enclose it, and those of the scopes nested in it, e.g., with their accesses, but not, e.g., those of the other branch)
		foreach(scopes;mergedNestedScopes)
			foreach(sc;scopes)
				if(!splitFrom.scope_||sc.isNestedIn(splitFrom.scope_)||splitFrom.scope_.isNestedIn(sc))
					sc.replaceDecl(splitFrom,splitInto);
	}
	final void replaceDecl(Declaration splitFrom,Declaration splitInto,bool nested=true)in{
		assert(splitFrom !is splitInto);
	}do{
		lastUses.prepareChange(splitFrom);
		if(splitFrom.isSemError())
			splitInto.setSemForceError();
		if(nested) replaceNested(splitFrom,splitInto);
		if(dependencyTracked(splitFrom)){
			static if(language==silq) bool merge=dependencyTracked(splitInto); // (another version of the same variable, e.g., a capture that is also tracked through its declaration outside of the function)
			else enum merge=false;
			if(merge) dependencies.merge(splitFrom,splitInto);
			else replaceDependencies(splitFrom,splitInto);
		}
		declProps.replaceDecl(splitFrom,splitInto);
		foreach(ref oldDecl;forgottenVarsOnEntry){
			if(oldDecl is splitFrom)
				oldDecl=splitInto;
		}
		foreach(ref e;deadOnPaths) if(e[0] is splitFrom) e[0]=splitInto; // (the version that replaces it on the path is unavailable after the consumption too, e.g., `v1` in the branch of `l` for `t1:=measure(v1); if k { a:=X(a); u:=!v0; t3:=measure(v1); } else { if l { a:=X(a); t5:=measure(v0); t6:=measure(v1); } return (a,ms); }` with `v0:=X(dup(a)); v1:=!v0;`, when the consumption of `v1` in the `then` branch splits it into the branch again)
		foreach(ref e;deferredDupCancels) if(e[0] is splitFrom) e[0]=splitInto;
		lastUses.replaceDecl(splitFrom,splitInto);
		void retype(Declaration d){
			if(d.scope_ !is this) return;
			retypeDeclaration(d,(Declaration m)=>m is splitFrom?splitInto:m);
		}
		foreach(d;typeMentioning()) retype(d); // (the others have types without variables)
		foreach(d,ref prop;declProps.props) retype(d);
		foreach(d;declProps.retiredMentioning(splitFrom)){
			retype(d);
			declProps.indexRetired(d);
		}
	}
	// (the types of the declarations of a scope mention the versions of the variables in that scope)
	private void retypeDeclaration(Declaration decl,scope Declaration delegate(Declaration) current){
		auto vd=cast(VarDecl)decl;
		if(!vd||!vd.vtype) return;
		MapSX!(Id,Declaration) meanings;
		MapSX!(Id,Expression) subst;
		foreach(id;vd.vtype.freeIdentifiers){
			if(!id.meaning) continue;
			if(auto m=meanings.get(id.id,null)){
				if(m !is id.meaning) subst.remove(id.id); // (different versions of the same name are not distinguished by substitution)
				continue;
			}
			meanings[id.id]=id.meaning;
			auto cur=current(id.meaning);
			if(cur is id.meaning) continue;
			import ast.semantic_: typeForDecl;
			auto nid=new Identifier(cur.getId);
			nid.meaning=cur;
			nid.scope_=this;
			nid.loc=id.loc;
			nid.type=typeForDecl(cur);
			nid.constLookup=true;
			nid.setSemCompleted();
			subst[id.id]=nid;
		}
		if(!subst.length) return;
		vd.vtype=vd.vtype.substitute(subst);
		updateType(vd);
	}

	final void updateType(Declaration decl){
		if(auto prop=declProps.tryGetAny(decl)){
			foreach(id;prop.accesses){
				if(auto ty=id.typeFromMeaning)
					id.type=ty;
			}
		}
	}

	protected bool consumedOnDivergingPath=false; // (by a nested scope, on a path that does not reach the end of a branch, see `NestedScope.consumeImpl`)
	protected bool consumedOnReturningPath=false; // (such a path in a branch that returns on some path, see `BlockScope.leavesByReturn`)
	protected Declaration consumeImpl(Declaration odecl,Declaration ndecl,ref Expression type,bool remove,Identifier use,Expression consumedComponent=null,bool splitting=false)in{
		assert(odecl is ndecl||!remove);
	}do{
		assert(odecl.scope_ is this&&ndecl.scope_ is this);
		auto onDivergingPath=consumedOnDivergingPath; // (by a nested scope, see `NestedScope.consumeImpl`)
		consumedOnDivergingPath=consumedOnReturningPath=false;
		lastUses.prepareChange(odecl);
		if(rnsymtab.get(odecl.getId,null) !is odecl) return null;
		if(remove){
			symtabRemove(odecl);
			if(odecl !is ndecl)
				replaceDecl(odecl,ndecl);
			static if(language==silq) if(!splitting&&!dependencyTracked(ndecl)) addDefaultDependency(ndecl); // (consumed like a tracked declaration, such that its dependency is not tracked again afterwards)
			if(!forking&&dependencyTracked(ndecl)){
				auto prevConsumingUse=consumingUse;
				consumingUse=use;
				scope(exit) consumingUse=prevConsumingUse;
				pushDependencies(ndecl,true,use,false,onDivergingPath);
			}
			recordConsumption(odecl,use);
		}else if(odecl !is ndecl){
			assert(odecl.name.id == ndecl.name.id);
			symtabRemove(odecl);
			symtabInsert(ndecl);
			replaceDecl(odecl,ndecl);
		}
		return ndecl;
	}
	private Declaration[] toRemove;
	private TrackedTemporary[] trackedTemporaries;
	final void pushUp(ref Dependency dependency,Declaration removed,Identifier consumedAt=null){
		static if(language==psi) return; // (in PSI, all data is classical: dependencies are not tracked)
		if(!dependencyTracked(removed)) return; // TODO: ideally can be removed
		dependency.replace(removed,dependencies.get(removed),consumedAt);
	}
	final void clearConsumed(){
		foreach(removed;toRemove)
			removeDependency(removed);
		toRemove=[];
	}

	final Declaration symtabLookup(Identifier ident,bool rnsym,DeadDecl[]* failures){
		return symtabLookup(ident.id,rnsym,failures);
	}
	protected final Declaration symtabLookup(Id id,bool rnsym,DeadDecl[]* failures){
		if(allowMerge) return null;
		auto r=rnsym?rnsymtab.get(id,null):symtab.get(id,null);
		if(auto dd=cast(DeadDecl)r){
			if(failures) *failures~=dd;
			r=null;
		}
		return r;
	}
	final Declaration peekSymtab(Id name,bool rnsym){
		return rnsym?rnsymtab.get(name,null):symtab.get(name,null);
	}

	final bool isConsumable(Identifier id,Declaration meaning=null,Expression consumedComponent=null)in{
		assert(id.isSemError||id.meaning||meaning);
	}do{
		if(!meaning) meaning=id.meaning;
		if(!meaning) return true;
		import ast.semantic_:typeConstBlocked;
		if(typeConstBlocked(meaning,this)) return false;
		if(canRecompute(meaning)) return true;
		static if(language==silq)
			if(consumedComponent&&componentConstBlocksAllow(meaning,consumedComponent,id.loc))
				return true; // consumption only affects components that are not borrowed
		if(isConstForUpdate(meaning,!!consumedComponent)) return false;
		if(meaning.isPinned) return false;
		return true;
	}
	static if(language==silq) final Scope letTypeBoundary(){ // (of the innermost `let` expression within a type that contains this scope in the same function)
		for(auto bs=cast(BlockScope)this;bs;bs=cast(BlockScope)bs.parent)
			if(bs.typeBoundary) return bs.typeBoundary;
		return null;
	}
	static if(language==silq) final Scope typeBoundary(){ // (also of a closure within a type, e.g., for a variable that it captures after the first consumption in it failed)
		if(auto r=letTypeBoundary()) return r;
		if(auto fd=getFunction()) return fd.typeBoundary;
		return null;
	}
	static if(language==silq) static bool isCopiedConstLocal(Declaration meaning){ // (see `DefineExp.constLocal`; also a version that a split or a merge derives from it, e.g., after a `with` statement, which merges the scope of its transformation)
		auto vd=cast(VarDecl)meaning.canonicalSource;
		return vd&&vd.definition&&vd.definition.constLocal;
	}
	final bool checkConsumable(Identifier id,Declaration meaning=null,Expression consumedComponent=null,bool forget=false,bool synthesized=false)in{
		assert(id.isSemError||id.meaning||meaning);
	}do{
		if(!meaning) meaning=id.meaning;
		if(!meaning) return true;
		assert(!!meaning);
		if(meaning.isToplevelDeclaration()){
			if(!meaning.isSemError()){
				error(format("cannot consume top-level %s `%s`",meaning.kind,id), id.loc);
				note("declared here",meaning.loc);
				id.setSemForceError();
			}
			return false;
		}
		static if(language==silq) if(consumesOutsideType(meaning,typeBoundary())){ // (e.g., `forget(x)` in a `let` expression within a type)
			if(!id.isSemError()) error(format("cannot consume `%s` in a type",meaning.name),id.loc);
			meaning.setSemForceError(); // (as below, e.g., for a parameter that its own type consumes, whose last uses are not tracked yet)
			id.setSemForceError();
			return false;
		}
		import ast.semantic_:typeConstBlocked,typeConstBlockNote;
		if(!meaning.isConst&&typeConstBlocked(meaning,this)){ // (`const` declarations cannot be consumed even if their type dependents can be uncomputed, see below)
			static if(language==silq){
				if(!meaning.typeConstBlocker&&tryUncomputeTypeDependents(meaning,id)){
					if(forget) meaning.earlyForgotten=null; // (the program forgets it: a later use is a use after the `forget`, not a sign that the early forget of its dependents was wrong, see `IllegalConsumedDecl`)
					return true;
				}
				import ast.semantic_:openBeforeDependents,copyForTypes,liveTypeDependents;
				if(!meaning.isSemError()){
					auto dependents=liveTypeDependents(meaning,this);
					if(!openBeforeDependents(meaning,dependents,this)) copyForTypes(meaning,id.loc,dependents,this);
				}
			}
			if(!meaning.isSemError()){
				error(format("cannot consume `const` %s `%s`",meaning.kind,id.displayName), id.loc);
				meaning.setSemForceError();
			}
			typeConstBlockNote(meaning,this);
			id.setSemForceError();
			return false;
		}
		static if(language==silq) auto forgetsWitness=forget&&(isUnionWitness(meaning)||synthesized&&isCopiedConstLocal(meaning)); // (a `forget` that the analysis synthesized at its last use, which a later analysis of a copy of the analyzed code repeats, e.g., for the lowering of a loop, see `ast.lastuse.addForget`, also of a `const` local of a `let` expression or of a `with` transformation, which the copy defines as `const` again, see `DefineExp.constLocal`)
		else enum forgetsWitness=false;
		if(meaning.isConst&&!forgetsWitness){
			if(!meaning.isSemError()){
				error(format("cannot consume `const` %s `%s`",meaning.kind,id.displayName), id.loc);
				note("declared `const` here", meaning.loc);
				meaning.setSemForceError();
			}
			id.setSemForceError();
			return false;
		}
		if(auto read=isConstForUpdate(meaning,!!consumedComponent)){
			if(canRecompute(meaning))
				return true;
			static if(language==silq) if(auto fd=getFunction()) if(fd.movedCaptures.canFind(meaning)) return true; // (the closure's own copy, which it consumed where it was created, see `addCapture`)
			static if(language==silq)
				if(consumedComponent&&componentConstBlocksAllow(meaning,consumedComponent,id.loc))
					return true; // consumption only affects components that are not borrowed
			static if(language==silq)
				if(id.loopArgument&&componentConstBlocksOnly(meaning))
					return true; // (as in `consume`: the function of the loop only changes the components that the analysis of the loop allowed, e.g., `a` for `a[2]` in `if a[0] { a[1]:=X(a[1]); repeat 2 { a[2]:=Z(a[2]); } }`)
			if(!meaning.isSemError()){
				if(read !is id){
					error(format("cannot consume `const` %s `%s`",meaning.kind,id.displayName), id.loc);
					note(format("%s was made `const` here", meaning.kind), read.loc);
				}else{
					import ast.semantic_:nonLiftedError;
					nonLiftedError(id,this); // TODO: would be better to locate this around the enclosing `const` expression
				}
				meaning.setSemForceError();
			}
			id.setSemForceError();
			return false;
		}
		return true;
	}

	private Declaration postprocessLookup(Identifier id,Declaration meaning,Lookup kind){
		//imported!"util.io".writeln("POSTPROCESSING: ",id.loc," ",meaning," ",kind);
		static if(language==silq) enum performConsume=true;
		else auto performConsume=id.byRef&&!(meaning&&meaning.isAggregateMember()); // (fields are accessed through `this`)
		auto typeofSuppressedCapture=id.typeofSuppressedCapture;
		if(performConsume){
			if(!meaning) return meaning;
			if(kind==Lookup.consuming&&!typeofSuppressedCapture){
				bool doConsume=true;
				if(doConsume){
					if(!checkConsumable(id,meaning))
						doConsume=false;
					if(doConsume&&meaning.scope_){
						assert(!meaning.isPinned);
						if(auto nmeaning=consume(meaning,id))
							meaning=nmeaning;
					}
				}
			}
		}
		static if(language==silq) enum blocksConst=true;
		else auto blocksConst=!(meaning&&meaning.isAggregateMember()); // (fields are accessed through `this`)
		if(blocksConst&&kind==Lookup.constant&&meaning&&!meaning.isPinned&&!meaning.isToplevelDeclaration()&&!typeofSuppressedCapture)
			blockConst(meaning,id);
		if(kind!=Lookup.probing&&meaning&&!typeofSuppressedCapture){
			static if(language==silq) keepForAbort(meaning);
			recordAccess(id,meaning);
		}
		return meaning;
	}
	static if(language==silq) private void keepForAbort(Declaration meaning){ // (a value that a branch that aborts on every path uses after its implicit `dup` stays recomputable from the variables from before the conditional that it depends on, as on the straight-line path, where they are never forgotten: if the branch consumed what they depend on, it pins its versions, which it drops at its abort, and the other branch forgets its own, rather than the code before the conditional at their last uses there, e.g., `v0` for `v1:=!v0; t1:=measure(v1); if m { x2:=(a,true); t5:=measure(v1); assert(false); }`)
		if(!meaning.scope_||meaning.scope_ is this||!this.isNestedIn(meaning.scope_)||!dependencyTracked(meaning)) return;
		LastUse last=null;
		for(Scope sc=this;sc&&!last;sc=sc.parentScope()){
			last=sc.lastUses.peek(meaning);
			if(sc is meaning.scope_) break;
		}
		while(last&&last.forwardTo) last=last.forwardTo;
		if(!last||!(last.use&&last.use.implicitDup||last.prevImplicitDup)) return;
		auto dep=getDependency(meaning);
		if(dep.isTop) return;
		static bool outer(BlockScope bs,Declaration x){ return x.scope_&&x.scope_ !is bs&&bs.isNestedIn(x.scope_)&&bs.rnsymtab.get(x.getId,null) is x&&bs.dependencyTracked(x); }
		static bool consumedBefore(BlockScope bs,Declaration x){ // (by an implicit `dup`, which keeps it only for later uses, e.g., `v0` for `t1:=h(v0);` with `def h(x:𝔹){ return measure(x); }`, which consumes it on the straight-line path through the branch if no other use there follows)
			for(Scope sc=bs;sc;sc=sc.parentScope()){
				if(auto prop=sc.declProps.tryGetAny(x)) foreach(id;prop.accesses) if(!id.constLookup) return true;
				if(sc is x.scope_) break;
			}
			return false;
		}
		static bool lost(BlockScope bs,Declaration x,ref SetX!Declaration seen){ // (not recomputable there through the variables from outside, e.g., `v1` for `v1:=dup(v0)` with `v0:=dup(a)` after the branch consumed `a`)
			if(x in seen) return false;
			seen.insert(x);
			auto d=bs.getDependency(x);
			if(d.isTop) return true;
			foreach(y;d.dependencies) if(outer(bs,y)&&lost(bs,y,seen)) return true;
			return false;
		}
		foreach(x;dep.dependencies){
			if(!x.scope_||x.scope_ is this||!this.isNestedIn(x.scope_)) continue;
			for(Scope sc=this;sc&&sc !is x.scope_;sc=sc.parentScope()){
				auto bs=cast(BlockScope)sc;
				if(!bs||!bs.abortsOnEveryPath||!outer(bs,x)||consumedBefore(bs,x)) continue;
				SetX!Declaration seen;
				if(!lost(bs,x,seen)||bs.lastUses.dependencyAtNesting(x).isTop) continue; // (it is recomputable there, or it was not before the conditional)
				bs.lastUses.pin(x,true);
			}
		}
	}

	final Declaration lookup(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,DeadDecl[]* failures){
		auto meaning=lookupImpl(ident,rnsym,lookupImports,kind,this,failures);
		if(typeofOperand&&meaning&&kind!=Lookup.probing) meaning=typeofOperandUse(ident,meaning,kind,failures);
		return postprocessLookup(ident,meaning,kind);
	}
	private Declaration typeofOperandUse(Identifier ident,Declaration meaning,Lookup kind,DeadDecl[]* failures){ // (uses of values from outside the operand have no effect)
		if(ident.typeofSuppressedCapture||meaning.isToplevelDeclaration()||!meaning.scope_) return meaning;
		auto fsc=typeofFrame();
		if(!fsc||!fsc.isNestedIn(meaning.scope_)) return meaning; // (declared within the operand)
		ident.typeofSuppressedCapture=true;
		static if(language==silq) if(kind==Lookup.consuming&&consumesOutsideType(meaning,letTypeBoundary())){ // (as outside of the operand)
			error(format("cannot consume `%s` in a type",meaning.name),ident.loc);
			ident.setSemError();
			return meaning;
		}
		static if(language==silq) if(!fsc.simulateTypeofConsumption(ident,meaning,kind,this,failures)) return null;
		return meaning;
	}
	final Scope typeofFrame(){
		for(auto sc=this;sc;sc=sc.parentScope())
			if(sc.typeofConsumed.length) return sc;
		return null;
	}
	static if(language==silq)
	final bool simulateTypeofConsumption(Identifier ident,Declaration meaning,Lookup kind,Scope origin,DeadDecl[]* failures){
		auto uses=typeofConsumed[$-1].get(meaning,null);
		foreach(use;uses){
			if(origin.isNestedIn(use[1])){ // (consumed earlier in this `typeof` operand)
				if(failures) *failures~=new ConsumedDecl(meaning,use[0]);
				return false;
			}
		}
		if(kind==Lookup.consuming) typeofConsumed[$-1][meaning]=uses~q(ident,origin);
		return true;
	}
	Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		return lookupHereFrom(ident,rnsym,origin,failures);
	}
	Identifier getRenamed(Identifier cname,Id name){ // (`name`: of the declaration, whose earlier rename `cname` may be, e.g., of a parameter of a local function that a reversal at run time analyzes again: a consumed variable of that name does not take it, as for the versions that the body of the function defines)
		bool takenByConsumed(){ // (by a consumed variable with a different name that was renamed to `cname`)
			for(Scope sc=this;sc;sc=sc.parentScope())
				if(auto dd=cast(DeadDecl)sc.peekSymtab(cname.id,true))
					if(dd.name.id!=name) return true;
			return false;
		}
		for(;;){ // TODO: quite hacky
			auto d=lookup(cname,true,true,Lookup.probing,null);
			import ast.semantic_: isBuiltIn;
			if(!d&&!isBuiltIn(cname)&&!takenByConsumed()) break;
			auto loc=cname.loc;
			cname=new Identifier(cname.id.apos);
			cname.loc=loc;
		}
		return cname;
	}
	protected final void rename(Declaration decl){
		auto cname=decl.rename?decl.rename:decl.name;
		decl.rename=getRenamed(cname,decl.name?decl.name.id:cname.id);
	}
	final Declaration lookupHere(Identifier ident,bool rnsym,Lookup kind,DeadDecl[]* failures){
		auto meaning=lookupHereImpl(ident,rnsym,failures);
		return postprocessLookup(ident,meaning,kind);
	}
	final Declaration lookupHereImpl(Identifier ident,bool rnsym,DeadDecl[]* failures){
		auto r=symtabLookup(ident,rnsym,failures);
		if(auto fd=cast(FunctionDef)r){
			import ast.semantic_:isInDataScope;
			if(auto asc=isInDataScope(fd.scope_))
				if(fd.name.id==asc.decl.name.id)
					r=asc.decl;
		}
		return r;
	}
	protected final Declaration lookupHereFrom(Identifier ident,bool rnsym,Scope origin,DeadDecl[]* failures){
		auto r=lookupHereImpl(ident,rnsym,failures);
		if(r&&!rnsym&&origin&&r.scope_&&!r.isSemError()){
			for(Scope sc=origin;sc;sc=sc.parentScope()){ // (the consumption can be in a scope nested in the declaring one: it records them, see `noteDeadOnPath`)
				foreach(e;sc.deadOnPaths){
					if(e[0] !is r) continue;
					auto csc=e[3].scope_;
					if(!origin.isNestedIn(csc)&&!csc.isNestedIn(origin)||origin is sc&&csc !is sc&&!e[4]||csc !is origin&&csc.isNestedIn(origin)&&divergesWithin(csc,origin)) continue; // (after the consumption on its path, not after a nested conditional whose branch returns or aborts after it; the merge decides about the variables of this scope)
					if(failures){
						auto dd=new OutOfScopeDecl(r,e[1],e[3],e[2]);
						dd.scope_=r.scope_;
						dd.setSemCompleted();
						*failures~=dd;
					}
					return null;
				}
				if(sc is r.scope_) break;
			}
		}
		return r;
	}

	bool isNestedIn(Scope rhs){ return rhs is this; }

	static if(language==silq){
		Q!(string,string)[] copyNames; // (the copies that the `with` statements in this scope use of variables from outside, with the names of the variables, see `ast.semantic_.copyChangedVariables`; or those in the bodies of functions, see `ast.semantic_.copyInClosure`)
		private string sourceNames(string msg){ // (the messages use the names of the source)
			import std.string: indexOf;
			import std.uni: isAlphaNum;
			import std.range: front,back,empty;
			static bool part(string before,string after){ return !before.empty&&(isAlphaNum(before.back)||before.back=='_')||!after.empty&&(isAlphaNum(after.front)||after.front=='_'||after.front=='₍'||after[0..1]=="'"); } // (of another name)
			static bool mentions(string msg,string name){
				for(ptrdiff_t i;(i=msg.indexOf(name))!=-1;){
					auto before=msg[0..i],after=msg[i+name.length..$];
					if(!part(before,after)) return true;
					msg=after;
				}
				return false;
			}
			for(auto s=this;s;s=s.parentScope()) foreach_reverse(c;s.copyNames){
				if(mentions(msg,c[1])) continue; // (both have to stay distinct, e.g., in `cannot convert from type `!ℕ^n` to `!ℕ^n₍₁₎``)
				string r;
				for(ptrdiff_t i;(i=msg.indexOf(c[0]))!=-1;){
					auto before=msg[0..i],after=msg[i+c[0].length..$];
					r~=before~(part(before,after)?c[0]:c[1]);
					msg=after;
				}
				msg=r~msg;
			}
			return withoutPrimes(msg);
		}
	}else private static string sourceNames(string msg){ return withoutPrimes(msg); }
	void error(lazy string err, Location loc){
		static if(language==silq) imported!"ast.semantic_".postponeReturns(this);
		handler.error(sourceNames(err),loc);
	}
	void note(lazy string err, Location loc){handler.note(sourceNames(err),loc);}
	void message(lazy string msg, Location loc){handler.message(sourceNames(msg),loc);}

	static if(language==silq)
	private Declaration[] unavailableFirst(Declaration[] decls){ // (those that depend on something that is not available any more come first, each after the ones that it depends on: they are forgotten where it was available, after the variables that depend on them, e.g., first `v`, then `w` for `v:=!y; w:=!v; …; y:=X(y); if c{ return y; }`)
		SetX!Declaration checked,unavailable;
		Declaration[] first;
		bool check(Declaration d){
			if(d in checked||cast(DeadDecl)d||!dependencyTracked(d)) return d in unavailable;
			checked.insert(d);
			auto dep=getDependency(d);
			bool r=dep.isTop;
			foreach(e;dep.dependencies) if(check(e)) r=true;
			auto lu=dep.isTop?lastUses.get(d,false):null;
			while(lu&&(lu.forwardTo||lu.kind==LastUse.Kind.lazySplit&&lu.dep.isTop)) lu=lu.forwardTo?lu.forwardTo:lu.splitFrom;
			if(lu) foreach(e;lu.dep.dependencies){ // (as for the dependency where it is forgotten, e.g., first `v`, then `w` for `v:=!y; w:=v⊕x; if c{ forget(v); }else{ y:=X(y); if d{ return (x,y); } }`, where the `return` consumes `x`)
				auto version_=rnsymtab.get(e.getId,null);
				if(version_&&version_ !is d&&(version_ is e||version_.isSplitFrom(e))) check(version_);
			}
			if(!r) return false;
			unavailable.insert(d);
			first~=d;
			return true;
		}
		foreach(d;decls) check(d);
		if(!first.length) return decls;
		SetX!Declaration all;
		foreach(d;decls) all.insert(d);
		return first.filter!(d=>d in all).array~decls.filter!(d=>d !in unavailable).array;
	}
	final bool close(T)(T loc)if(is(T==Scope)||is(T==ReturnExp)){
		import ast.semantic_: unrealizable,typeConstBlocked;
		bool errors=false;
		Declaration[] pending,hidden; // (`hidden`: splits forgotten here, which do not block the variables that their types mention; still visible to the code after a return)
		static if(is(T==ReturnExp)) Id[] unknown; // (consumed by an erroneous `return` with code after it, see below)
		static if(is(T==ReturnExp)){
			auto erroneous=loc.isSemError(); // (it consumes the variables that it cannot forget without errors, as its expression may have, see `returnExpSemantic`)
			auto unreachable=!erroneous&&inUnreachableCode(); // (it does not run: without errors, as the code after it, which does not run either, may use the variables that it cannot forget, e.g., `y` for `assert(false); y:=H(1:𝔹); return 0; measure(y);`)
			erroneous|=unreachable;
			auto dropsClassical=!codeAfterStatement&&dropsClassicalAtReturn(); // (the unreachable code after the `return` sees the variables that it does not consume, see `hiddenAfterReturn`)
			SetX!Declaration kept; // (see `blockedList`)
			bool dropped(Declaration d){ return dropsClassical&&d.scope_ !is this&&isClassicalValue(d)&&d !in kept; } // (forgetting it has no effect, while consuming it would split it into the other branches; dropping it does not change what blocks the others, unless its type mentions them, see `blockedList`)
			if(dropsClassical) returnDropped=true;
			if(dropsClassical&&logSinceNesting&&rnsymtab.isLogging) pending=rnsymtab.liveValues(SymbolProperty.notFixedClassical,rnsymtab.changeLog,SymbolProperty.live); // (the others are classical variables from outside, which are dropped: those of this scope are among its changes)
			else pending=rnsymtab.liveValues();
		}else{
			static bool dropped(Declaration d){ return false; }
			pending=rnsymtab.liveValues();
		}
		static if(language==silq) pending=unavailableFirst(pending);
		SetX!Declaration blockedAtStart; // (forgotten after the live variables whose types mention them, e.g., `n` after `y:=vector(n,0:!𝔹)`)
		Declaration[] blockedList;
		foreach(d;pending) if(!cast(DeadDecl)d&&!d.isSemError()&&!dropped(d)&&typeConstBlocked(d,this)){ blockedAtStart.insert(d); blockedList~=d; }
		static if(is(T==ReturnExp)&&language==silq) if(dropsClassical){ // (the classical variables from outside whose types mention them are consumed rather than dropped, as they would block forgetting them, e.g., `z` for `t` in `z:=vector(t.length,0:!𝔹); if c { return (t,z:!𝔹[]); }`, where the value copies `t`)
			import ast.semantic_: liveTypeDependents;
			for(size_t i=0;i<blockedList.length;i++){
				foreach(e;liveTypeDependents(blockedList[i],this)){
					if(!dropped(e)||rnsymtab.get(e.getId,null) !is e) continue;
					kept.insert(e);
					if(!pending.canFind(e)) pending~=e;
					if(typeConstBlocked(e,this)){ blockedAtStart.insert(e); blockedList~=e; }
				}
			}
		}
		for(bool deferBlocked=true,firstPass=true;pending.length;firstPass=false){
			Declaration[] blocked;
			bool forgot=false;
			foreach(d;pending){
				if(cast(DeadDecl)d) continue;
				if(d.isSemError()) continue;
				if(auto cur=rnsymtab.get(d.getId,null)) if(cur !is d&&!cast(DeadDecl)cur&&!cur.isSemError()&&cur.isSplitFrom(d)){ // (split into this scope while the others were forgotten, e.g., `v1` at the `return` for `v0:=dup(a); v1:=dup(v0); a:=X(a); if c { t:=measure(v1); } else { return a; }`: the forget of `v0` before the conditional cancels the implicit `dup` in the other branch, whose consumption splits `v1` into the branches)
					if(d.splitInto.any!(s=>s.isSemError())) continue; // (after an error with the version of another branch)
					d=cur;
				}
				if(rnsymtab.get(d.getId,null) !is d) continue;
				//if(d.scope_ !is this && !d.isLinear()) continue;
				//imported!"util.io".writeln("REMOVING: ",d," ",getDependency(d)," ",canSplit(d)," ",canForget(d)," ",lastUses.canForget(d,true,false)," ",rnsymtab," ",isConst(d)," ",lastUses.lastUses);
				if(d.scope_.getFunction() !is getFunction()) continue;
				//d=split(d,null);
				//assert(d.scope_ is this);
				if(auto vd=cast(VarDecl)d) if(!vd.vtype||unrealizable(vd.vtype)) {
					d.setSemForceError();
					continue;
				}
				if(dropped(d)) continue;
				if(deferBlocked&&(firstPass&&d in blockedAtStart||typeConstBlocked(d,this))){
					blocked~=d;
					continue;
				}
				// (a blocked variable is forgotten here, after the variables whose types mention it, rather than at its last use,
				// which may precede their forgets, e.g., `n` at the end in `x:=vector(n,0:𝔹); if c { return 0; } else { m:=x.length;
				// for i in 0..2 { y:=vector(n,0:𝔹); } } return 1;`, which forgets `x`)
				if(!(d in blockedAtStart?canForgetAppend(loc,d,false)||canForgetAppend(loc,d):canForgetAppend(loc,d))){
					if(!d.isSemError()){
						static if(is(T==ReturnExp)) if(erroneous){
							if(unreachable) continue; // (the code after it sees it)
							if(!isConst(d)&&canSplit(d)){
								forgot=true;
								consume(d,null);
								clearConsumed();
								if(codeAfterStatement) unknown~=d.name.id; // (the code after it does not see it, but its uses are not reported, as after the error at a `return` without errors that does not consume it)
							}
							continue;
						}
						bool done=false;
						if(!canSplit(d)){
							if(auto read=isConst(d)){
								error(format("cannot forget `const` variable `%s`",d), d.loc);
								note("variable was made `const` here", read.loc);
								errors=true;
								done=true;
							}else continue; // TODO: catch this early
						}
						if(!done) done=lastUses.betterUnforgettableError(d,this)||dependencyLostByError(d);
						if(!done) if(auto lu=lastUses.get(d,true)) if(lu.kind==LastUse.Kind.constPinned&&lu.parent&&lu.parent.isSemError()) done=true; // (error recovery: a `const` capture of an erroneous function, whose consumption is not known, e.g., `d` for `g:=λ(const x:𝔹)⇒(x⊕d,tqx)[0];`)
						if(!done){
							static if(language==silq) if(!imported!"ast.semantic_".readVector(d.canonicalSource,this)) imported!"ast.semantic_".refreshAfterChange(d,this);
							error(notConsumedMessage(d),d.loc);
							explainUnforgettable(d);
							errors=true;
							done=true;
						}
						d.setSemForceError();
					}else symtabRemove(d);
					static if(is(typeof(loc):Expression)) loc.setSemForceError();
				}else{
					forgot=true;
					if(auto split=rnsymtab.get(d.getId,null)) for(auto s=split.splitFrom;s;s=s.splitFrom) if(s is d){ symtabRemove(split); hidden~=split; break; }
					Identifier use=null;
					if(isConst(d)){
						use=new Identifier(d.getName);
						use.constLookup=false;
						static if(is(T==Scope)) use.loc=d.loc;
						else use.loc=loc.loc;
						use.sstate=SemState.completed;
					}
					consume(d,use);
					clearConsumed();
				}
			}
			pending=blocked;
			deferBlocked=forgot;
		}
		foreach(split;hidden) symtabInsert(split);
		static if(is(T==ReturnExp)) foreach(id;unknown){
			import ast.semantic_: addVar;
			if(canInsert(id)) insert(addVar(id,null,loc.loc,null));
		}
		return errors;
	}

	final bool close(){
		return Scope.close(this);
	}
	bool returnDropped=false; // (a `return` dropped the classical variables from outside, which the unreachable code after it cannot use, see `hiddenAfterReturn`)
	bool codeAfterStatement=false; // (other statements follow the statement that is being analyzed in this scope, see `compoundExpSemantic`)
	final bool returnEndsBranch(){ return !codeAfterStatement&&dropsClassicalAtReturn(); } // (a `return` here ends a branch outside of loops and other nested scopes)
	final bool hiddenAfterReturn(Declaration d){
		return returnDropped&&!d.revealedAfterReturn&&d.scope_&&d.scope_ !is this&&d.scope_.getFunction() is getFunction()&&isClassicalValue(d);
	}
	private bool dropsClassicalAtReturn(){ // (a `return` in a branch outside of loops and other nested scopes: the branch diverges)
		for(Scope s=this;;){
			auto bs=cast(BlockScope)s;
			if(!bs) return false;
			auto p=bs.parentScope();
			if(cast(FunctionScope)p) return s !is this;
			if(!bs.isBranch||bs.returningConditional) return false;
			s=p;
		}
	}
	static if(language==silq) int replacingComponents=0; // (the analysis is within the body of a replacement of components, e.g., the inverse of `y[0]:=if c then X(y[0]) else y[0];`, which has no scope of its own: the code after a conditional in it does not continue its branches after the replacement)
	final bool returnInBodyBlocks(){ // (a `return` in the block of the function, or in branches and loop bodies within it, not, e.g., in a `with` transformation)
		for(Scope s=this;;){
			static if(language==silq) if(s.replacingComponents) return false;
			auto bs=cast(BlockScope)s;
			if(!bs) return false;
			auto p=bs.parentScope();
			if(auto fsc=cast(FunctionScope)p) return fsc.fd&&fsc.fd.body_&&fsc.fd.body_.blscope_ is bs; // (not, e.g., the block of a `let` expression in a type that is analyzed in the scope of the function)
			if(!bs.isBranch&&!bs.isLoopBody&&!bs.isLoopReset) return false;
			s=p;
		}
	}
	static bool isClassicalValue(Declaration d){
		if(!cast(VarDecl)d) return false;
		import ast.semantic_: typeForDecl;
		auto type=typeForDecl(d);
		return type&&!hasQuantumComponent(type);
	}

	bool diverges=false;
	bool quantumControlled=false;
	static if(language==silq) Q!(CompoundExp,size_t)[] positions; // (the statements under analysis in this scope: their blocks and indices, the innermost last, see `ast.semantic_.mentionedAfter`)
	bool allowMerge=false;
	private bool sinceMergeLogged; // (whether `removedTracked`, `consumedLogged` and the log of `dependencies` from `depsMark` hold all changes since the last merge, also of the enclosing scopes before the nestings, see `MergeKeys`)
	private bool logSinceNesting; // (whether the logs of `rnsymtab` and `dependencies` hold all changes since the nesting, see `MergeKeys`)
	bool dependenciesMerged=false; // (after a merge, the dependencies of a nested scope are those of the scope it was merged into)
	final bool closeUnreachable(Scope mergeScope,Scope consumptionScope=null,Mentions mentions=null,bool continued=false){ // (`mentions`: the variables from outside that the branch mentions, the others are not split into it, e.g., for `if c { assert(false); }`; `continued`: the code after the conditional continues the other branch, as after a `return`, see `ast.semantic_.statementSemanticImpl(IteExp)`: the variables from outside that it only reads are not split into it either, e.g., `x` for `if c { y:=x&o; forget(y); assert(false); }`)
		bool dropped(Declaration d){ return mentions&&d.scope_&&d.scope_ !is this&&!mentions(d); }
		Id[] candidates; // (the variables that it does not drop: those that it mentions, and its own, which are among its changes)
		auto restricted=mentions&&logSinceNesting&&rnsymtab.isLogging;
		if(restricted){
			SetX!Id seen;
			foreach(id;chain(mentions.ids,rnsymtab.changeLog)) if(id !in seen){ seen.insert(id); candidates~=id; }
		}
		lastUses.createDeferred((Declaration d)=>!dropped(d),candidates,restricted); // (the last uses of the variables that it drops cannot be observed: they are not split into it)
		clearConsumed();
		activeNestedScopes=[];
		allowMerge=false;
		diverges=true;
		if(!consumptionScope) consumptionScope=mergeScope;
		CloseAction action(Declaration d){
			if(dropped(d)) return CloseAction.remove; // (the conditional abort leaves it unsplit, as `assert` does, so that the backend can still uncompute values that depend on it at their last uses, e.g., `o:=dup(x)` in `if c { assert(false); } forget(o);`)
			if(d.isLinear()&&(!consumptionScope||!d.scope_||d.scope_.isNestedIn(consumptionScope))||d.scope_ is this){ // (variables of scopes that enclose the merge are not split into the branch, e.g., through the scope of a `let` expression)
				if(auto p=cast(Parameter)d) if(p.isConst) return CloseAction.keep;
				if(continued&&d.scope_ !is this&&!(lastUses.canCancelImplicitDup(d)&&lastUses.canForget(d,true,false))) return CloseAction.remove;
				return CloseAction.consume;
			}
			return CloseAction.remove;
		}
		if(!mentions||!closeChanged(mentions,&action)){
			// (a variable is consumed before the variables that its dependency mentions: consuming a variable from outside of the
			// branch splits it into the other branches, where the variables that are not split yet would lose their dependency on it)
			Declaration[] decls;
			IdMapSX!(Declaration,size_t) index;
			foreach(d;rnsymtab.liveValues()){
				index[d]=decls.length;
				decls~=d;
			}
			size_t[] mentioned(Declaration d){ // (the variables of the scope that the dependency of `d` mentions)
				// PSI does not populate the dependency table.
				static if(language==silq) for(Scope sc=this;sc;sc=sc.parentScope()){
					if(!sc.dependencyTracked(d)) continue;
					auto dep=sc.dependencies.get(d);
					size_t[] r;
					if(!dep.isTop) foreach(x;dep.dependencies) if(auto j=index.getPtr(x)) if(decls[*j] !is d) r~=*j;
					return r;
				}
				return null;
			}
			auto dependents=new size_t[](decls.length);
			foreach(d;decls) foreach(j;mentioned(d)) dependents[j]++;
			Declaration[] ordered;
			auto done=new bool[](decls.length);
			for(bool progress=true;progress;){
				progress=false;
				foreach(i,d;decls){
					if(done[i]||dependents[i]) continue;
					done[i]=true;
					progress=true;
					ordered~=d;
					foreach(j;mentioned(d)) dependents[j]--;
				}
			}
			foreach(i,d;decls) if(!done[i]) ordered~=d;
			foreach(d;ordered){
				final switch(action(d)){
					case CloseAction.remove: symtabRemove(d); break;
					case CloseAction.keep: break;
					case CloseAction.consume:
						static if(language==silq) if(lastUses.consumedByImplicitDup(d)&&lastUses.canCancelImplicitDup(d)&&lastUses.canForget(d,true,false)) lastUses.forget(d,false); // (the implicit `dup` at its last use keeps no value that the code after it needs, as at a `return`, e.g., `measure(a)` in `a:=0:𝔹; measure(a); assert(false);`; not a forget after a last use that is not a consumption, which the abort deallocates)
						consume(d,null);
						clearConsumed();
						break;
				}
			}
		}
		if(mergeScope){
			if(auto fsc=cast(FunctionScope)this) foreach(decl;fsc.fd.capturedDecls) mergeScope.recordCapturer(fsc.fd,decl); // (the merged uses of the captured variables are renamed with the captures, e.g., uses with meanings from a copy)
			mergeScope.mergeDeclProps(this.declProps,this.componentConstBlocks);
		}
		return false;
	}
	private enum CloseAction{ remove, keep, consume }
	private bool closeChanged(Mentions mentions,scope CloseAction delegate(Declaration) action){ // (as `closeUnreachable` for a branch, if it consumes nothing: only the entries that changed since the nesting or that the branch mentions stay, the others are dropped at once; `false` if it would consume something, or if the changes are not known)
		auto bs=cast(BlockScope)this;
		if(!bs||!bs.isBranch||!logSinceNesting||!rnsymtab.isLogging) return false;
		Id[] ids;
		SetX!Id seen;
		foreach(id;chain(rnsymtab.changeLog,mentions.ids)) if(id !in seen){ seen.insert(id); ids~=id; }
		Declaration[] removed;
		foreach(id;ids){
			auto d=rnsymtab.get(id,null);
			if(!d||cast(DeadDecl)d) continue;
			final switch(action(d)){
				case CloseAction.remove: removed~=d; break;
				case CloseAction.keep: break;
				case CloseAction.consume: return false;
			}
		}
		foreach(d;removed) symtabRemove(d);
		Q!(size_t,Id)[] kept;
		foreach(id;ids){
			size_t pos;
			if(rnsymtab.tryGetPosition(id,pos)) kept~=q(pos,id);
		}
		sort!"a[0]<b[0]"(kept);
		SymbolTable nrnsymtab,nsymtab;
		numRenamedDead=0;
		foreach(k;kept){
			auto d=rnsymtab[k[1]];
			nrnsymtab[k[1]]=d;
			if(d.name&&symtab.get(d.name.id,null) is d) nsymtab[d.name.id]=d;
			if(isRenamedDead(d)) numRenamedDead++;
		}
		nrnsymtab.startLog(rnsymtab.changeLog);
		rnsymtab=nrnsymtab;
		symtab=nsymtab;
		return true;
	}

	// TODO: clean up
	private DummyWitnessContext[] dummyWitnessContexts_; // populated on the root scope only
	final ref DummyWitnessContext[] dummyWitnessContexts(){
		if(auto p=parentScope()) return p.dummyWitnessContexts;
		return dummyWitnessContexts_;
	}
	final void pushDummyWitnessContext(MapX!(Declaration,Declaration) dummies){
		dummyWitnessContexts~=DummyWitnessContext(dummies);
	}
	final DummyWitnessContext popDummyWitnessContext()in{
		assert(dummyWitnessContexts.length);
	}do{
		auto result=dummyWitnessContexts[$-1];
		dummyWitnessContexts=dummyWitnessContexts[0..$-1];
		return result;
	}
	final bool dummyWitnessActive(){ return dummyWitnessContexts.length!=0; }
	final void noteDependencyResolved(Dependency dep){
		if(dep.isTop||!dummyWitnessActive) return;
		foreach(ref context;dummyWitnessContexts){
			foreach(v,vprime;context.dummies)
				if(vprime in dep.dependencies)
					context.results[v]=v;
		}
	}
	final void noteDependencyConsumed(Declaration decl,Dependency dep){
		if(!dummyWitnessActive) return;
		foreach(ref context;dummyWitnessContexts)
			if(decl !in context.consumedDeps)
				context.consumedDeps[decl]=dep.dup;
	}
	final Dependency expandDependency(Dependency dep){
		if(dep.isTop) return dep;
		SetX!Declaration seen;
		Declaration[] worklist;
		foreach(x;dep.dependencies) worklist~=x;
		while(worklist.length){
			auto decl=worklist[$-1];
			worklist=worklist[0..$-1];
			if(decl in seen) continue;
			seen.insert(decl);
			if(!dependencyTracked(decl)) continue;
			auto d=dependencies.get(decl);
			if(!d.isTop) foreach(x;d.dependencies) worklist~=x;
		}
		auto all=Dependency(false);
		foreach(x;seen) all.dependencies.insert(x);
		return all;
	}
	final void noteReconstructed(Dependency dep){
		if(dep.isTop||!dummyWitnessActive) return;
		foreach(ref context;dummyWitnessContexts)
			context.reconstructed~=dep.dup;
	}
	// (a temporary is forgotten using its dependencies, also those of the variables it depends on whose earlier implicit
	// duplications are cancelled later, which consumes them before, e.g., `b` in `X(b)` for `(X(b),)` in `b:=(X(b),)[0]` under
	// quantum control, or in `t:=X(b)` before `b:=(X(move(t)),)[0]`)
	final void noteImplicitDup(Identifier use){
		if(!dummyWitnessActive) return;
		foreach(ref context;dummyWitnessContexts) context.dupOrder[use]=++context.order;
	}
	final void noteRecomputedTemporary(Dependency dep){
		if(dep.isTop||!dummyWitnessActive) return;
		noteDependencyResolved(dep);
		SetX!Id ids;
		foreach(decl;dep.dependencies) ids.insert(decl.getId);
		foreach(ref context;dummyWitnessContexts) context.recomputed~=q(++context.order,ids);
	}
	final void noteImplicitDupCancelled(Identifier use,Dependency dep){
		if(!dummyWitnessActive||!use.meaning) return;
		foreach(ref context;dummyWitnessContexts){
			auto order=context.dupOrder.get(use,size_t.max);
			if(context.recomputed.any!(r=>r[0]>order&&use.meaning.getId in r[1])){
				noteReconstructed(dep); // (resolved through the variables consumed later, e.g., `t` for the dependency `{t}` of `b` after `b:=X(t)`)
				return;
			}
		}
	}
	final void noteNestedLoopCarried(SetX!Id ids,Q!(Id,Dependency)[] entries){
		if(!dummyWitnessActive||!ids.length) return;
		foreach(ref context;dummyWitnessContexts){
			context.nestedLoopCarried~=ids;
			context.nestedLoopEntries~=entries;
		}
	}

	auto controlDependency=Dependency(false,SetX!Declaration.init); // (of the condition whose branch this scope is, not of those around it: like the versions that a branch defines, those that it merges only depend on them after the enclosing merge)
	void addControlDependency(Dependency dep){
		static if(language==silq){ // (the versions of the variables that are visible in this scope, e.g., the split of `b` into a branch of `if b`, whose analysis splits it before the control is added, and which the condition of a nested `if b` mentions: a dependency has one version of each variable, see `Dependency.getIds`)
			Declaration[2][] splits;
			foreach(d;dep.dependencies) if(auto s=trackingDecl(getSplit(d))) if(s !is d) splits~=[d,s]; // (not a version in an enclosing closure that captures the variable by consuming it)
			if(splits.length){
				dep=dep.dup;
				foreach(x;splits) dep.replace(x[0],x[1]);
			}
		}
		controlDependency.joinWith(dep);
		quantumControlled=true;
	}
	static if(language==silq) final void splitControlDependency(Declaration split){ // (as above, for a split after the control was added)
		Declaration[] old;
		foreach(d;controlDependency.dependencies) if(d !is split&&split.isSplitFrom(d)) old~=d;
		foreach(d;old) controlDependency.replace(d,split);
	}

	static Dependency getDefaultDependency(Declaration decl){
		return Dependency(!decl.isSemError()&&decl.isLinear);
	}
	void addDefaultDependency(Declaration decl)in{
		static if(language==silq) assert(!dependencyTracked(decl));
	}do{
		addDependency(decl,getDefaultDependency(decl));
		//imported!"util.io".writeln("ADDED DEFAULT: ",decl," ",dependencies," ",cast(void*)decl);
		//imported!"util.io".writeln(dependencies.getIds());
		//assert(decl.getName!="rrr");
	}

	void addDependency(Declaration decl, Dependency dep){
		addDependencies([q(decl,dep)]);
	}
	void removeDependency(Declaration decl){
		//imported!"util.io".writeln("REMOVING: ",decl," ",cast(void*)decl);
		static int counter=0;
		dependencies.remove(decl);
	}
	void addDependencies(scope Q!(Declaration,Dependency)[] deps,bool sourcesTracked=false){
		static if(language==psi) return; // (in PSI, all data is classical: dependencies are not tracked)
		//imported!"util.io".writeln("ADDING: ",deps);
		foreach(i,ref dep;deps){
			assert(!!dep[0]);
			substituteConsumed(dep[1],consumedDepLog);
			if(dependencies.tracked(dep[0])){
				//writeln(dep[0]," ",toRemove," ",dependencies)
				dep[1].remove(dep[0]); // (its previous value is joined, e.g., a replaced component computed from other components)
				dep[1].joinWith(dependencies.get(dep[0]));
				if(!sourcesTracked) dep[0].definitionSources=DefinitionSources.init;
			}
		}
		foreach(decl,dep;deps.map!(x=>x)){
			assert(decl&&!cast(DeadDecl)decl);
			dependencies.set(decl,dep);
		}
	}
	final bool dependencyTracked(Declaration decl){
		static if(language==psi) return true; // (in PSI, all data is classical: dependencies are not tracked)
		return dependencies.tracked(decl);
	}
	final Scope dependencyScope(Declaration decl){ // (the dependencies of a merged scope are those of the scope it was merged into, e.g., for its last uses)
		for(Scope sc=this;sc&&sc.dependenciesMerged;sc=sc.parentScope())
			if(sc.parentScope()&&sc.parentScope().dependencyTracked(decl)) return sc.parentScope();
		return this;
	}
	final Declaration trackingDecl(Declaration decl){ // (a variable of an enclosing function is tracked through its declaration outside of the function, as in `dependencyDecl`)
		while(decl.splitFrom&&decl.scope_&&decl.scope_.getFunction()!is getFunction())
			decl=decl.splitFrom;
		return decl;
	}
	final Dependency getDependency(Identifier id)in{
		assert(id.isSemCompleted()||id.isSemError());
		assert(!!id.meaning);
	}do{
		return getDependency(id.meaning);
	}
	final Dependency getDependency(Declaration decl,bool pushed=false)in{
		assert(decl.isSemCompleted()||decl.isSemError()||cast(FunctionDef)decl||cast(Parameter)decl,text(decl," ",decl.sstate));
	}do{
		static if(language==psi) return Dependency(false); // (in PSI, all data is classical: dependencies are not tracked)
		if(!dependencyTracked(decl)){
			if(auto dsc=dependencyScope(decl)) if(dsc !is this) return dsc.dependencies.get(decl);
			auto cur=rnsymtab.get(decl.getId,null);
			if(cur&&cur !is decl&&!cast(DeadDecl)cur) return getDefaultDependency(decl);
			static if(language==silq) if(cast(DeadDecl)cur){ // (the variable was consumed here: its dependency is not tracked again)
				if(auto pd=consumedDepLog.getPtr(decl)) return pd.dup;
				return getDefaultDependency(decl);
			}
			addDefaultDependency(decl); // TODO: ideally can be removed
		}
		return dependencies.get(decl);
	}
	final void replaceDependencies(Declaration decl,Declaration rhs){
		static if(language==psi) return; // (in PSI, all data is classical: dependencies are not tracked)
		dependencies.replace(decl,rhs);
	}
	final void substituteDependency(Declaration decl,Dependency dep){
		static if(language==psi) return; // (in PSI, all data is classical: dependencies are not tracked)
		dependencies.substitute(decl,dep);
		lastUses.substituteDependency(decl,dep);
	}
	MapSX!(Declaration,Dependency) consumedDepLog; // dependency each declaration consumed in this scope had at its consumption
	static void substituteConsumed(ref Dependency dep,ref MapSX!(Declaration,Dependency) consumedDepLog){
		if(dep.isTop) return;
		SetX!Declaration substituted; // stale sets can mention consumed declarations in cycles
		for(bool changed=true;changed;){
			changed=false;
			foreach(m;dep.dependencies){
				if(m in substituted) continue;
				if(auto pd = consumedDepLog.getPtr(m)){
					substituted[m]=[];
					dep.replace(m,*pd);
					changed=true;
					break;
				}
			}
			if(dep.isTop) break;
		}
	}
	static if(language==silq)
	final void replacesComponents(Declaration decl,Declaration version_,Identifier use){ // (a statement replaces components of `decl`, which takes them out before it evaluates its right-hand side and puts the new ones in afterwards: the values that depend on `decl` cannot be computed again in between, e.g., `t` for `t:=dup(x[0]); x[0]:=f(t,x[0]);`, although the consumption of `decl` is only recorded at the end, where the new version is defined, see `ArrayConsumer`)
		if(!dependencyTracked(decl)) return;
		lastUses.taken(version_,use,this);
		auto prevConsumingUse=consumingUse;
		consumingUse=use;
		scope(exit) consumingUse=prevConsumingUse;
		pushDependencies(decl,true,use,false,false,false,true);
	}
	Identifier consumingUse;
	final void continueDependencies(Declaration decl,Declaration ndecl){ // (`ndecl` has the value of `decl`, which it replaces)
		static if(language==psi) return; // (in PSI, all data is classical: dependencies are not tracked)
		consumedDepLog[decl]=getDependency(decl).dup;
		if(sinceMergeLogged) consumedLogged~=decl;
		dependencies.remove(decl);
		dependencies.replaceInDependencies(decl,ndecl,ndecl);
		controlDependency.replace(decl,ndecl);
		foreach(ref tt;trackedTemporaries) tt.dep.replace(decl,ndecl);
	}
	private static Identifier returnConsumption(Expression conditional,Declaration decl){ // (a use of the variable that a `return` in the branches of the conditional consumes, which explains the merged dependencies, see `BlockScope.loweredReturns`)
		static if(language==silq){
			import ast.looplowering:visitStm;
			Identifier r=null;
			if(conditional) visitStm(conditional,(Expression x){
				if(auto ret=cast(ReturnExp)x) if(!r) visitStm(ret.e,(Expression y){
					if(auto id=cast(Identifier)y) if(!r&&id.meaning&&id.meaning.getId==decl.getId&&!id.constLookup&&!id.implicitDup) r=id;
				});
			});
			return r;
		}else return null;
	}
	private static Identifier divergedConsumption(NestedScope[] diverged,Declaration decl){ // (a use of the variable that a branch that diverges under quantum control consumes, which explains the merged dependencies, see `continuedAfterDivergence`)
		static if(language==silq){
			import ast.looplowering:visitStm;
			Identifier r=null;
			foreach(sc;diverged) if(auto bs=cast(BlockScope)sc) if(!continuedAfterDivergence(bs)) visitStm(bs.block,(Expression y){
				if(auto id=cast(Identifier)y) if(!r&&id.meaning&&id.meaning.getId==decl.getId&&!id.constLookup&&!id.implicitDup) r=id;
			});
			return r;
		}else return null;
	}
	final void pushDependencies(Declaration decl,bool keep,Identifier consumedAt=null,bool mergesBranches=false,bool onDivergingPath=false,bool notesOnly=false,bool replacesComponents=false){ // (`replacesComponents`: `decl` remains available, see `Scope.replacesComponents`; `mergesBranches`: the merge of several branches pushes their versions, also of one branch whose merged versions do not depend on each other, see `unknownAfterMerge` in `merge`; `onDivergingPath`: a nested scope consumed it on a path that does not reach the end of this scope, see `NestedScope.consumeImpl`: it only notes the versions that it makes unavailable on that path, without cancelling their implicit `dup`s for the paths that continue; `notesOnly`: without changing the dependencies, see `NestedScope.consumeImpl`)
		static if(language==psi) return; // (in PSI, all data is classical: dependencies are not tracked)
		if(!notesOnly&&!replacesComponents){
			consumedDepLog[decl]=getDependency(decl).dup;
			if(sinceMergeLogged) consumedLogged~=decl;
			noteDependencyConsumed(decl,getDependency(decl));
		}
		bool forgotten=decl is forgetting;
		if(getDependency(decl).isTop&&!(forgotten&&activeNestedScopes.length)){ // (not for a forget before the split into nested scopes that are being analyzed or merged, see `forgetting`)
			auto explanation=forgotten?getDependency(decl).lostAt:null; // (see `forgetting`)
			bool done=false;
			do{ // TODO: improve
				done=true;
				foreach(mdecl;dependencies.mentioning(decl)){
					auto v=getDependency(mdecl);
					//imported!"util.io".writeln("CHECKING: ",decl," ",mdecl," ",v.dependencies," ",decl in v.dependencies);
					if(decl in v.dependencies){
						static if(language==silq) if(keptOnConsumingPath(mdecl,decl)) continue;
						auto ndecl=mdecl;
						auto lu=lastUses.get(ndecl,true);
						if(!lu&&mergesBranches) foreach(d;mergedVars) if(d.mergedInto is mdecl){ // (merged before `decl` at the merge in progress: its version in this branch)
							ndecl=d;
							lu=lastUses.get(d,true);
							break;
						}
						if(lu){
							auto last=lu;
							while(last.forwardTo) last=last.forwardTo;
							auto keptBy=last.use&&(last.use.implicitDup||last.prevImplicitDup&&(last.kind==LastUse.Kind.constUse||last.kind==LastUse.Kind.constPinned))?last:last.keepsMergeOfImplicitDup()?last.prevImplicitDup:null; // (also after a `const` use that follows the implicit `dup`, and through the merge of an earlier conditional whose branches do not use it, see `unusedSplitOfImplicitDup`)
							if(lu.forwardTo&&(lu.kind==LastUse.Kind.lazySplitSink||lu.kind==LastUse.Kind.constPinned)&&keptBy&&deferDupCancels()){ // (the value continues into the branches (lazy splitting), which may use it before they consume `decl`, e.g., `y0` for `y1:=y0; if c { z:=H(x); } else { w:=!y0; forget(w); z:=H(x); }`: decided at the merge, see `cancelDeferredDups`; not after a `const` use, e.g., `t:=dup(y0)`, where it is forgotten, as before)
								if(!onDivergingPath) deferredDupCancels~=q(ndecl,consumingUse);
								noteDeadOnPath(ndecl,keptBy,consumingUse);
								continue;
							}
							if(lu.forwardTo&&deferDupCancels()||last.kind==LastUse.Kind.lazySplit){ // (e.g., after a `const` use that follows the implicit `dup`, which a branch that uses the variable pins; or the version that a branch has not used yet when it consumes its own version of what it depends on, e.g., when the other branch consumed it before)
								if(noteDeadOnPath(ndecl,splitBasis(last),consumingUse)&&!onDivergingPath&&last.kind==LastUse.Kind.lazySplit&&!last.use&&last.scope_ is this&&LastUse.isBranch(this)&&dependencies.mentioning(ndecl).length){ // (the branch forgets its version at the split, see `forgetDeadSplits`: the variables that depend on it depend on what it depends on, e.g., `v1` in the `else` branch of `v0:=dup(a); v1:=dup(v0); t:=measure(v0); if k { s:=measure(v0); } else { a:=X(a); m:=measure(v1); }`, whose dependency is unknown after `a:=X(a)`)
									dependencies.pushUp(ndecl,true,consumingUse);
									done=false; // (they depend on `decl` now)
								}
							}
							if(lu.forwardTo&&(lu.kind==LastUse.Kind.consumption||lu.kind==LastUse.Kind.constPinned)&&activeNestedScopes.length&&activeNestedScopes.all!(LastUse.isBranch)) continue; // (a branch consumed or uses the version, which continued into the branches, e.g., `p` for `m:=measure(p); if c { p:=X(p); } else { w:=X(w); }` with `p:=dup(w)`, or `v1` for `m1:=measure(v1); m0:=measure(v0); if k { a:=X(a); } else { u:=!v1; forget(u); }` with `v0:=!a; v1:=X(dup(v0));` when the merge cancels the implicit `dup` of `v0` at `measure(v0)`: they decide about their versions, see `cancelDeferredDups`)
							if(mergingScopes.length&&lu.forwardTo&&lu.kind==LastUse.Kind.constPinned) continue; // (a branch of the merge in progress uses it, e.g., `d` for `d:=dup(b); m:=measure(d); if c { a:=X(a); } else { u:=!d; forget(u); t:=measure(b); }` when the merge of `a` cancels the `dup` of `b` at `measure(b)`: the branches forget their versions before they consume what it depends on, see `noteDeadOnPath`)
							//imported!"util.io".writeln("CHECKING PUSH: ",last," ",last.use?last.use.implicitDup:false);
							if(onDivergingPath) continue;
							if(cancelDup(ndecl,last,consumingUse,decl,mergesBranches,explanation)) done=false;
						}
					}
				}
			}while(!done);
		}
		if(notesOnly) return;
		dependencies.pushUp(decl,keep,consumedAt);
		if(replacesComponents) return;
		if(keep) toRemove~=decl;
		this.pushUp(controlDependency,decl);
		pushTrackedTemporaryDependencies(decl,consumedAt?consumedAt:consumingUse);
	}

	static if(language==silq) private bool keptOnConsumingPath(Declaration mdecl,Declaration decl){ // (the nested scope that contains the consumption has its own dependency of `mdecl`, which does not mention `decl`: it decides about `mdecl` on its path, e.g., `v1` in the `else` branch of `v0:=dup(a); v1:=!v0; t1:=h(v1); if c { forget(v0); assert(false); } else { x:=X(a); t:=measure(v1); }`, which keeps its dependency on its version of `v0` (see `splitForDivergingSibling`), while the consumption of `v0` on the path that aborts made `v1` depend on `a` here)
		auto use=consumingUse;
		if(!use||!use.scope_||use.scope_ is this||!use.scope_.isNestedIn(this)) return false;
		auto n=cast(NestedScope)use.scope_;
		while(n&&n.parent !is this) n=cast(NestedScope)n.parent;
		if(!n||!n.dependencyTracked(mdecl)) return false;
		auto dep=n.getDependency(mdecl);
		if(dep.isTop) return false;
		foreach(x;dep.dependencies) if(x is decl||x.isSplitFrom(decl)||decl.isSplitFrom(x)) return false;
		return true;
	}
	static bool reportUncomputableCondition(Declaration decl,Identifier dupUse,Identifier cause){ // (the merge of a quantum conditional uncomputes its condition, which needs the variables it reads: if a branch consumes a dependency of one of them that an implicit `dup` keeps, it cannot go out of scope there, e.g., `p` for `m:=measure(p); if p { w:=X(w); }` with `p:=dup(w)`: the error is at the condition, not at the uses after the conditional)
		if(!cause||!cause.scope_) return false;
		bool diverged=false;
		for(auto nsc=cast(NestedScope)cause.scope_;nsc;nsc=cast(NestedScope)nsc.parent){
			auto continued=nsc.diverges&&continuedAfterDivergence(nsc);
			if(diverged&&nsc.quantumControlled&&!continued&&!passesThrough(nsc)) diverged=false; // (see `divergesWithin`)
			if(continued) diverged=true;
			if(diverged) continue; // (the path of the consumption does not reach the merge)
			auto bsc=cast(BlockScope)nsc;
			auto ite=bsc&&bsc.isBranch?cast(IteExp)bsc.conditional:null;
			if(!ite||!ite.cond||!ite.cond.type||ite.cond.type.isClassical()) continue;
			foreach(id;ite.cond.freeVars){
				if(!id.meaning||id.meaning !is decl&&!id.meaning.isDerivedFrom(decl)&&!decl.isDerivedFrom(id.meaning)) continue;
				if(decl.isSemError()) return true; // (reported)
				if(ite.cond.isSemError()||!id.constLookup||dupUse&&dupUse.scope_&&only(ite.then,ite.othw).any!(b=>b&&b.blscope_&&dupUse.scope_.isNestedIn(b.blscope_))) return false; // (other errors, e.g., a condition that consumes it, or its consumption in a branch, where it is `const`)
				bsc.parent.error(format("`%s` is needed to uncompute the condition, but it goes out of scope in a branch",id.name),id.loc);
				if(dupUse) bsc.parent.note(format("`%s` was used in a consuming position here",id.name),dupUse.loc);
				bsc.parent.note(format("`%s` not recomputable after dependency `%s` was consumed here",id.name,cause.name),cause.loc);
				decl.setSemForceError();
				return true;
			}
		}
		return false;
	}
	private Expression mergedConditional(bool mergesBranches,out bool diverged,Declaration dependency,out bool keptValue,out bool keptAfterAbort){ // (the conditional whose merge is in progress, of the branches or of this scope)
		Scope sc=this;
		if(mergingScopes.length) sc=mergingScopes[0];
		auto bsc=cast(BlockScope)sc;
		if(!bsc||!bsc.isBranch||!bsc.parent.mergingScopes.canFind(bsc)) return null;
		diverged=bsc.parent.mergingScopes.count!(b=>!b.diverges)<2;
		if(diverged&&!mergesBranches) return null; // (where the other branches return and the code after the conditional continues the branch, the merge does not join the paths)
		keptValue=dependency&&dependency.getId in bsc.keptValues;
		keptAfterAbort=keptValue&&bsc.keptAfterAbort;
		return bsc.conditional;
	}
	private bool cancelDup(Declaration ndecl,LastUse lu,Identifier consumingUse,Declaration dependency=null,bool mergesBranches=false,Identifier explanation=null){ // (`explanation`: the consumption that made `dependency` not recomputable, if it is only forgotten at `consumingUse`)
		auto unusedSplit=lu.kind==LastUse.Kind.lazySplit&&!lu.use&&lu.prevImplicitDup&&lu.prevImplicitDup.kind==LastUse.Kind.constPinned&&lu.scope_ is this; // (a version that this branch has not used, whose value an implicit `dup` before the split keeps, which a use in another branch pins, so that `pushDependencies` leaves the cancellation to the branches)
		if(!unusedSplit&&!lu.canCancelImplicitDup()) return false;
		bool merged=false,diverged=false,keptValue=false,keptAfterAbort=false;
		if(!consumingUse&&dependency) if(auto conditional=mergedConditional(mergesBranches,diverged,dependency,keptValue,keptAfterAbort)){ // (the merge of a conditional, which makes the dependency unknown: explained by the conditional)
			consumingUse=new Identifier(dependency.getId);
			consumingUse.loc=conditional.loc;
			merged=true;
		}
		if(unusedSplit&&!(merged&&diverged&&lastUses.canForget(ndecl,false,false))) return false; // (forgotten at the split if the merge after branches that diverge makes its dependency unknown, as after a `const` use, e.g., `v0` in the `else` branch of `t2:=measure(v0); if k { u3:=!v0; forget(u3); x5:=(a,ms); assert(false); }`)
		void record(VarDecl vd){
			vd.outOfScopeCause=explanation?explanation:consumingUse;
			vd.outOfScopeMerged=merged;
			vd.outOfScopeDiverged=merged&&diverged;
			vd.outOfScopeKeptValue=merged&&keptValue;
			vd.outOfScopeKeptAfterAbort=merged&&keptAfterAbort;
		}
		if(consumingUse) if(auto vd=cast(VarDecl)ndecl) if(!vd.outOfScopeCause){
			record(vd);
			if(!isConstLocal(vd)){
				auto uses=lu.implicitDupUses();
				if(uses[1]) vd.outOfScopeDup=uses[0];
			}
		}
		if(consumingUse&&lu.kind==LastUse.Kind.lazyMerge&&lu.prevImplicitDup) if(auto vd=cast(VarDecl)lu.prevImplicitDup.decl) if(!vd.outOfScopeCause) record(vd); // (cancelled if all branches forget their versions at the split)
		if(unusedSplit){
			lastUses.forget(ndecl,false);
			if(!rnsymtab.get(ndecl.getId,null)) recordConsumption(ndecl,lu.prevImplicitDup.use); // (explained by the implicit `dup` and the merge)
			return true;
		}
		if(!lu.cancelImplicitDup(!!consumingUse)) return false; // TODO
		assert(lu.isConsumption(),text(lu));
		return true;
	}
	private Q!(Declaration,Identifier)[] deferredDupCancels; // (the variables live at a conditional whose implicit `dup`s a consumption in one of its branches would cancel)
	private Q!(Declaration,Identifier,Identifier,Identifier,bool)[] deadOnPaths; // (the variables that a consumption in a nested scope makes unavailable on its path, also through the variables that depend on them, with the uses whose implicit `dup`s it would cancel, as in straight-line code, e.g., `y0` after `x:=H(x)` in `y1:=y0; if c { x:=H(x); w:=!y0; }`)
	static if(language==silq) private void forgetDeadSplits(){ // (the versions that this branch does not use and that its consumptions make unavailable on its path: forgotten at the split, also when the other branches return, e.g., `v` for `e:=v; if c { a:=X(a); } else { return (a,e); }`)
		import ast.semantic_:dependsOnForgotten; // (e.g., for `v` in `if k=2{ w:=X(w); }` after `u:=!z; v:=u⊕w; t:=v; z:=X(z);`: `u` is forgotten before `z` changes, so `v` is as well)
		bool returned(Scope sc){ // (the consumption is on a path that returns before the end of this branch)
			return divergesWithin(sc,this);
		}
		SetX!Declaration kept; // (those that it cannot forget at the split, whose implicit `dup`s the merge of an enclosing conditional or loop cancels)
		bool dependsOnKept(ref Dependency dep){ // (then its value is not recomputable at the split either, e.g., of `v` for `u:=!a; v:=u; w:=v; if c { for i in 0..n { if d { a:=X(a); } } }`, where `v:=u` and `w:=v` consume `u` and `v`)
			if(dep.isTop) return false;
			foreach(x;dep.dependencies) foreach(k;kept) if(x is k||x.isSplitFrom(k)||k.isSplitFrom(x)) return true;
			return false;
		}
		foreach(e;deadOnPaths){
			if(returned(e[3].scope_)) continue;
			auto cur=rnsymtab.get(e[0].getId,null);
			if(!cur||cast(DeadDecl)cur||cur !is e[0]&&!cur.isSplitFrom(e[0])) continue;
			auto lu=lastUses.here(cur);
			while(lu&&lu.forwardTo&&lu.kind==LastUse.Kind.lazySplitSink) lu=lu.forwardTo; // (also after nested conditionals that do not use it)
			if(!lu||lu.forwardTo||lu.kind!=LastUse.Kind.lazySplit&&lu.kind!=LastUse.Kind.lazyMerge||lu.use) continue;
			if(dependsOnKept(lu.dep)||parentScope()&&dependsOnForgotten(lu.dep,this,parentScope())||!lastUses.canForget(cur,false,false)){
				kept.insert(cur);
				continue;
			}
			foreach(d;only(e[0],cur)) if(auto vd=cast(VarDecl)d) if(!vd.outOfScopeCause) vd.outOfScopeCause=e[3];
			lastUses.forget(cur,false);
			if(!rnsymtab.get(cur.getId,null)) recordConsumption(cur,e[1]); // (explained by the implicit `dup` and the consumption on this path)
		}
	}
	private void keepDeadOnPaths(Q!(Declaration,Identifier,Identifier,Identifier,bool)[] entries){ // (those of the variables that the merge keeps, as it did not cancel their implicit `dup`s: unavailable after the consumption on its path, e.g., `p` for `m:=measure(p); if c { u:=!p; forget(u); } if p { w:=X(w); }`)
		bool continues(Scope sc){
			return !divergesWithin(sc,this);
		}
		foreach(e;entries){
			if(e[4]||e[3].scope_ is this||!continues(e[3].scope_)||e[0].isSemError()||rnsymtab.get(e[0].getId,null) !is e[0]) continue;
			if(!deadOnPaths.any!(f=>f[0] is e[0]&&f[3] is e[3])) deadOnPaths~=q(e[0],e[1],e[2],e[3],true);
		}
	}
	private void dropDeadOnPaths(){ // (those of the nested scopes, at their merge: the merge decides about the variables, see `cancelDeferredDups`)
		if(deadOnPaths.length) deadOnPaths=deadOnPaths.filter!(e=>(e[3].scope_ is this||e[4])&&!e[0].isSemError()).array; // (a version whose implicit `dup` is in an enclosing scope stays unavailable)
	}
	private static LastUse splitBasis(LastUse lu){ // (the last use before the split, for a version that the nested scope has not used yet)
		for(;;){
			while(lu.forwardTo) lu=lu.forwardTo;
			if(lu.keepsMergeOfImplicitDup()) return lu.prevImplicitDup; // (the merge of an earlier conditional whose branches do not use it, see `unusedSplitOfImplicitDup`)
			if(lu.kind!=LastUse.Kind.lazySplit&&lu.kind!=LastUse.Kind.constPinned||!lu.splitFrom) return lu; // (also when only nested scopes use it, which pin it)
			lu=lu.splitFrom;
		}
	}
	private bool noteDeadOnPath(Declaration decl,LastUse last,Identifier consumingUse){ // (whether it is unavailable on the path of the consumption)
		if(!consumingUse||!consumingUse.scope_||!consumingUse.scope_.isNestedIn(this)||!last.use) return false;
		if(deadOnPaths.any!(e=>e[0] is decl&&e[3] is consumingUse)) return true;
		Identifier dupUse=null;
		if(!last.use.implicitDup){
			if(!last.prevImplicitDup||last.kind!=LastUse.Kind.constUse&&last.kind!=LastUse.Kind.constPinned) return false; // (a `const` use after an implicit `dup`)
			if(auto vd=cast(VarDecl)decl) if(!isConstLocal(vd)) dupUse=last.prevImplicitDup.use;
		}
		deadOnPaths~=q(decl,last.use,dupUse,consumingUse,last.scope_ !is this);
		foreach(d;dependencies.mentioning(decl)){
			if(decl !in getDependency(d).dependencies) continue;
			auto lu=lastUses.get(d,true);
			if(!lu) continue;
			noteDeadOnPath(d,splitBasis(lu),consumingUse);
		}
		return true;
	}
	private bool cancellingDeferredDups;
	private bool reachesMerge(Identifier use){ // (the consumption is not in a nested scope that returns or aborts on all of its paths)
		return !use||!divergesWithin(use.scope_,this);
	}
	static bool divergesWithin(Scope sc,Scope outer){ // (a scope nested in `outer` that contains `sc` returns or aborts on all of its paths, which do not reach the code after it)
		bool diverged=false;
		for(;sc&&sc !is outer;sc=sc.parentScope()) if(auto nsc=cast(NestedScope)sc){
			auto continued=nsc.diverges&&continuedAfterDivergence(nsc);
			if(diverged&&nsc.quantumControlled&&!continued&&!passesThrough(nsc)) diverged=false; // (the code generator splits the variables that the scopes under quantum control consume on all of their paths, see `continuedAfterDivergence`, unless only paths that abort consume them, see `passesThrough`)
			if(continued) diverged=true;
		}
		return diverged;
	}
	static bool continuedAfterDivergence(Scope sc){ // (where `sc` returns or aborts on all of its paths, the code after it continues the other paths, which its consumptions do not change: under quantum control, the code generator splits the variables that a conditional consumes on all of its paths, and merges them after it, see `implStmt(IteExp)` in hqir.d, unless `sc` is a branch of a quantum conditional, which then returns or aborts as a whole, a branch of a classical conditional that returns on all of its paths, after which it continues the other branch, see `ItePartialReturn`, or a branch that aborts, see `passesThrough`)
		static if(language==silq){
			if(!sc.quantumControlled) return true;
			auto bs=cast(BlockScope)sc;
			auto ite=bs&&bs.isBranch?cast(IteExp)bs.conditional:null;
			if(!ite||!ite.cond||!ite.cond.type) return false;
			return !ite.cond.type.isClassical()||bs.returns||passesThrough(bs);
		}else return true;
	}
	final Fact[] visibleFacts(size_t[]* ends=null){ // (`ends`: gets the numbers of the facts up to each scope, the innermost first; of this scope and of the enclosing ones in the same function, also around loop bodies, but not those that mention the variables that the loops may change, whose versions in the bodies count as those before the loops, see `BlockScope.loopChanged`; the function of a loop of `--remove-loops` gets the facts at the loop for the variables that it captures or passes on unchanged, see `ast.semantic_.loopFunctionFacts`)
		import ast.semantic_:factMentions;
		Fact[] r;
		auto numFacts=size_t.max; // (of `s`)
		bool first=true;
		SetX!Id changed; // (by the loops whose bodies are around this scope, below `s`)
		for(Scope s=this;s;s=s.parentScope()){
			if(cast(RawProductScope)s) continue;
			auto bs=cast(BlockScope)s;
			if(!bs) break;
			if(first&&BlockScope.outerFactsOnly) numFacts=bs.numCurrentFacts;
			first=false;
			foreach(f;bs.facts[0..min($,numFacts)]) if(!changed.length||!factMentions(f,changed)) r~=f;
			if(ends) *ends~=r.length;
			if(BlockScope.outerFactsOnly) numFacts=bs.numOuterFacts;
			static if(language==silq) if(bs.isReturnFacts) break;
			if(bs.isLoopBody||bs.isLoopEntry) foreach(n;bs.loopChanged) changed.insert(n);
		}
		return r;
	}
	final Fact[] visibleEqualities(){ // (the visible facts that equate values, which the comparisons use, see `ast.semantic_.factSubstitution`; the others only serve the alias analysis, see `ast.semantic_.factsDistinct`, also the equalities `Fact.aliasOnly`)
		static bool equality(ref Fact f){ return f.equal&&!f.aliasOnly; }
		for(Scope s=this;;s=s.parentScope()){ // (usually, there is none: then nothing is allocated)
			if(!s) return null;
			if(cast(RawProductScope)s) continue;
			auto bs=cast(BlockScope)s;
			if(!bs) return null;
			if(bs.facts.any!equality) break;
			static if(language==silq) if(bs.isReturnFacts) return null;
		}
		return visibleFacts().filter!equality.array;
	}
	static bool passesThrough(Scope sc){ // (`sc` is a branch of a conditional under quantum control whose branches do not return: the code generator does not split the variables that all of its branches keep on their paths that do not abort, as the paths that abort do not need their values, see `ScopeWriter.genSplit` in hqir.d, so that consumptions on those paths do not change the dependencies, as without quantum control)
		static if(language==silq){
			auto bs=cast(BlockScope)sc;
			auto ite=bs&&bs.isBranch&&bs.quantumControlled?cast(IteExp)bs.conditional:null;
			return ite&&ite.then&&ite.othw&&ite.then.blscope_&&ite.othw.blscope_&&!ite.then.blscope_.returnsOnSomePath&&!ite.othw.blscope_.returnsOnSomePath;
		}else return false;
	}
	Declaration forgetting; // (a variable that is forgotten at a last use, see `LastUse.consume`: before the split into nested scopes that are being analyzed or merged, its dependency there does not include their consumptions, which the table already does, so they do not cancel the implicit `dup`s of the variables that depend on it; the nested scopes and the code after them check those, e.g., `e:=v1` for `v0:=X(dup(a)); t:=measure(v0); v1:=!v0; e:=v1; if k { a:=X(a); } else { u:=!v1; forget(u); }`; otherwise, if it is not recomputable, the variables that depend on it are not recomputable after the consumption that made it so, not after the forget, e.g., `v2` for `v1:=X(dup(v0)); v2:=dup(v1); x:=X(x); m1:=measure(v2); m2:=measure(v2);` with `v0:=X(dup(x))`)
	private bool deferDupCancels(){
		return !cancellingDeferredDups&&activeNestedScopes.length&&activeNestedScopes.all!(LastUse.isBranch);
	}
	private void cancelDeferredDups(NestedScope continued=null,NestedScope[] branches=null){ // (those of the variables that no branch used, and of the variables that depend on them; `continued`: the branch that the code after the conditional continues; `branches`: those of the merge in progress)
		auto todo=deferredDupCancels;
		deferredDupCancels=[];
		dropDeadOnPaths();
		cancellingDeferredDups=true;
		scope(exit) cancellingDeferredDups=false;
		for(size_t i=0;i<todo.length;i++){
			auto ndecl=todo[i][0];
			auto lu=lastUses.get(ndecl,true);
			if(!lu||lu.kind!=LastUse.Kind.lazySplitSink||!lu.forwardTo||ndecl.isSemError()) continue; // (a branch uses it: the branches forget their versions before their consumptions)
			if(continued){ // (the merge keeps the dependency of its version there, see `continueDependencies`: a consumption on the path of the other branch does not make it unavailable, e.g., `v1` for `v0:=!a; v1:=dup(v0); e:=v1; if c { a:=X(a); } else { t:=measure(v0); assert(false); } m:=measure(v1);`)
				auto v=LastUse.versionIn(ndecl,continued);
				if(continued.rnsymtab.get(v.getId,null) is v&&continued.dependencyTracked(v)&&!continued.getDependency(v).isTop) continue;
			}else if(branches.length&&!reachesMerge(todo[i][1])){ // (a consumption on a path that returns or aborts in a nested conditional of a branch: if the merge keeps the dependencies of the versions of the branches that reach it, it does not make the version unavailable, e.g., `v0` for `v0:=dup(a); t0:=measure(v0); if k { if l { x:=(a,true); assert(false); } } t1:=measure(v0);`; otherwise, a consumption on a path that reaches the merge explains it)
				Identifier cause=null;
				bool known=true;
				foreach(b;branches){
					if(b.diverges) continue;
					auto v=LastUse.versionIn(ndecl,b);
					if(b.rnsymtab.get(v.getId,null) is v&&b.dependencyTracked(v)&&!b.getDependency(v).isTop) continue;
					known=false;
					if(!cause&&b.dependencyTracked(v)) cause=b.getDependency(v).lostAt;
				}
				if(known) continue;
				if(cause) todo[i][1]=cause;
			}
			auto dependents=dependencies.mentioning(ndecl).dup;
			while(lu.forwardTo) lu=lu.forwardTo;
			auto forgets=lu.kind==LastUse.Kind.constUse&&!lu.cancelsInMerge(); // (a `const` use after the implicit `dup`: forgotten there, before the conditional, see `forgetting`)
			if(cancelDup(ndecl,lu,todo[i][1])&&!forgets)
				foreach(d;dependents) todo~=q(d,todo[i][1]);
		}
	}

	bool canForget(Declaration decl,bool forceHere=false){
		if(decl.isSemError()) return true;
		import ast.semantic_:typeForDecl;
		auto type=typeForDecl(decl);
		if(type&&type.isClassical) return true; // TODO: ensure classical variables have dependency `{}` instead?
		if(decl.isToplevelDeclaration()) return true;
		assert(decl.isSemCompleted()||cast(FunctionDef)decl&&type,text(decl," ",decl.sstate," ",type));
		auto dsc=dependencyScope(decl);
		if(!dsc.dependencyTracked(decl)){
			if(decl.scope_&&decl.scope_.getFunction() !is getFunction()) // (a declaration of an enclosing function is tracked through its capture)
				return !forceHere&&lastUses.canForget(decl,true,false)||!getDefaultDependency(decl).isTop;
			addDefaultDependency(decl); // TODO: ideally can be removed
		}
		return !forceHere&&lastUses.canForget(decl,true,false)||dsc.dependencies.canForget(decl);
	}
	final bool forgettableUnderFacts(Declaration decl){ // (a variable whose type the facts visible here make classical, e.g., `x:𝔹^n` in the branch of `if n=0`: it can be forgotten where it is not consumed, as can a `forget` that the program states, without an uncomputation, see `ast.semantic_.classicalUnderFacts`; its uses still consume it, rather than reading it with an implicit `dup`)
		static if(language==silq){
			import ast.semantic_:typeForDecl,classicalUnderFacts;
			return !decl.isSemError()&&classicalUnderFacts(typeForDecl(decl),this);
		}else return false;
	}
	final bool canRecompute(Declaration decl){
		if(decl.isSemError()) return false;
		return canForget(decl,true);
	}

	Declaration[] forgottenVarsOnEntry;
	final Declaration forgetOnEntry(Declaration decl)in{
		assert(canSplit(decl));
	}do{
		decl=split(decl,null);
		forgottenVarsOnEntry~=decl;
		return decl;
	}
	Declaration[] forgottenVars;
	final bool canForgetAppend(T)(T cause,Declaration decl,bool atLastUse=true)if(is(T==Scope)||is(T==ReturnExp))in{
		//assert(decl.scope_ is this,text(decl," ",decl.scope_," ",typeid(decl)));
	}do{
		if(cast(DeadDecl)decl) return true;
		static if(is(T==ReturnExp)) auto earlyReturn=cause;
		else ReturnExp earlyReturn=null;
		bool atLoopGuard(){ // (a classical variable stays available on the path that exits the loop)
			import ast.semantic_:typeForDecl;
			auto type=typeForDecl(decl);
			if(!type||!type.isClassical()) return false;
			for(auto lu=lastUses.get(decl,true);lu;lu=lu.forwardTo?lu.forwardTo:lu.splitFrom)
				if(lu.loopGuard) return true;
			return false;
		}
		// In PSI, drop classical values at scope exit. Moving a forget into
		// the branches of a merge requires Silq's dependency tracking.
		static if(language==silq) if(atLastUse&&lastUses.canForget(decl,true,false,earlyReturn)&&!(earlyReturn&&atLoopGuard())){
			lastUses.forget(decl,false,earlyReturn);
			return true;
		}
		if(!canSplit(decl)) return false;
		if(canForget(decl)||forgettableUnderFacts(decl)){
			decl=split(decl,null);
			assert(decl.scope_ is this);
			static if(is(T==Scope)) if(cause.forgottenVars.canFind(decl)) return true; // (e.g., `const` locals are forgotten before merging; a `return` forgets each variable once)
			cause.forgottenVars~=decl;
			static if(is(T:Expression)) lastUses.synthesizedForget(decl,null,this,cause);
			else lastUses.synthesizedForget(decl,null,this,null);
			return true;
		}
		return false;
	}
	final bool canForgetAppend(Declaration decl){
		return canForgetAppend(this,decl);
	}
	final void explainUnknownDependency(Declaration decl,Dependency dep){
		static if(language==silq) if(dep.isTop&&!dep.lostVar){
			import ast.semantic_:explainChangedCapture;
			if(explainChangedCapture(decl,this)) return;
		}
		if(!dep.isTop||!dep.lostVar||!dep.lostAt||dep.lostVar.getId==decl.getId) return;
		note(format("`%s` depends on `%s`, which is consumed here",displayName(decl),displayName(dep.lostVar)),dep.lostAt.loc);
		if(dep.lostAt.sstate==SemState.started) dep.lostAt.setSemError(); // (being looked up: no additional note that the lookup caused the error)
	}
	final bool dependencyLostByError(Declaration decl){ // (error recovery: e.g., of `v` after `v:=dup(q); w:=dup(tqx(q));`, as for `explainUnforgettable`)
		if(auto lu=lastUses.get(decl,true))
			if(auto llu=LastUse.lostDependency(lu)) return llu.dep.lostByError();
		return dependencyTracked(decl)&&getDependency(decl).lostByError();
	}
	final void explainUnforgettable(Declaration decl){
		if(auto lu=lastUses.get(decl,true))
			if(auto llu=LastUse.lostDependency(lu)) return explainUnknownDependency(decl,llu.dep);
		if(dependencyTracked(decl)) explainUnknownDependency(decl,getDependency(decl));
	}
	static if(language==silq)
	final bool tryUncomputeTypeDependents(Declaration decl,Identifier use,string action="consume"){
		import ast.semantic_:liveTypeDependents,typeConstBlocked;
		if(allowMerge) return false;
		auto dependents=liveTypeDependents(decl,rnsymtab);
		if(!dependents.length) return false;
		foreach(d;dependents)
			if(!lastUses.canForget(d,true,false))
				return false;
		import ast.semantic_:neededByInverse,copyForTypes;
		if(dependents.any!(d=>neededByInverse(d,this))&&copyForTypes(decl,use.loc,dependents,this)) return false; // (the inverse of a `with` transformation uses them, e.g., `y` for `n+=1` in `with{ const y:=dup(x); }do{ n+=1; }`)
		Q!(BlockScope,CompoundExp[])[] continued;
		foreach(d;dependents)
			for(auto s=cast(NestedScope)this;s&&!cast(FunctionScope)s;s=cast(NestedScope)s.parent)
				if(auto bs=cast(BlockScope)s) if(bs.isLoopReset){
					if(d.scope_&&d.scope_.isNestedIn(bs.parent)) break;
					CompoundExp[] blocks;
					if(bs.restrictOuterForgets||!continuesToNextIteration(bs,blocks)) return false; // (the exit of a `do`-`while` loop follows the resets of the earlier iterations: a variable from outside the loop has to be forgotten before it, which the analysis of the loop does only through a reset that continues with the next iteration; also where an enclosing loop keeps the variable, which that loop then forgets before it as well)
					continued~=q(bs,blocks);
				}
		foreach(x;continued) x[0].outerForgetBlocks~=x[1];
		EarlyForgottenDecl firstEFD=null;
		foreach(d;dependents){
			lastUses.forget(d,false);
			auto ed=new EarlyForgottenDecl(d,decl,use);
			ed.action=action;
			if(!firstEFD) firstEFD=ed;
			else ed.reportVia=firstEFD;
			if(d.rename){
				ed.rename=new Identifier(d.rename.id);
				ed.rename.loc=d.rename.loc;
			}
			ed.setSemCompleted();
			if(auto dsc=d.scope_)
				dsc.consume(d,null); // remove from the home scope, if still there
			if(rnsymtab.get(d.getId,null) is d){
				symtabRemove(d);
				if(dependencyTracked(d))
					pushDependencies(d,false);
			}
			ed.scope_=this;
			if(canInsert(ed.name.id))
				symtabInsert(ed);
		}
		auto result=!typeConstBlocked(decl,this);
		if(result) decl.earlyForgotten=firstEFD;
		return result;
	}
	static bool endsUnreachably(Scope sc){ // (its end does not run, e.g., that of a block whose last statement is a conditional whose branches all return or abort, after which the analysis continues the branches that abort, with their `const` locals, see `ast.semantic_.continueAbortingBranches`)
		import ast.semantic_: definitelyReturns;
		if(sc.inUnreachableCode()) return true;
		auto bs=cast(BlockScope)sc;
		return bs&&bs.block&&definitelyReturns(bs.block);
	}
	final bool continuesToNextIteration(BlockScope reset,ref CompoundExp[] blocks){ // (the blocks from here to the reset do not return on every path, as far as known before their analysis)
		import ast.semantic_: definitelyReturns;
		for(auto s=cast(NestedScope)this;s;s=cast(NestedScope)s.parent){
			if(auto bs=cast(BlockScope)s) if(bs.block){
				if(definitelyReturns(bs.block)) return false;
				blocks~=bs.block;
			}
			if(s is reset) return true;
		}
		return false;
	}
	Declaration[] mergedVars;
	Declaration[] producedOuter;
	final void mergeVar(Declaration mergedFrom,Declaration mergedInto){
		if(mergedFrom.isSemError())
			mergedInto.setSemForceError();
		mergedInto.mergedFrom~=mergedFrom;
		mergedFrom.mergedInto=mergedInto;
		mergedInto.resetCanonicalSource();
		deriveVersion(mergedFrom,mergedInto);
		mergedVars~=mergedFrom;
	}

	NestedScope[] activeNestedScopes;
	NestedScope[] mergingScopes; // (the branches of the merge in progress, until it merges their tables: they hold copies of the variables of this scope, see `LastUse.consume`)
	final bool restrictsToChanges(){ return rnsymtab.length>=64; } // (whether the nestings and merges only consider the variables that change, see `MergeKeys` and `LastUses.prepareNesting`: in a small scope, visiting all of them costs less)
	private size_t nestChanges,nestDepsChanges,nestRenamedDead; // (of the enclosing scope at the nesting, see `MergeKeys`)
	private size_t numRenamedDead; // (of the dead declarations in `rnsymtab` whose identifiers are renamed, see `MergeKeys`)
	private size_t nestLogMark; // (the length of the log of `rnsymtab` at the latest nesting)
	private size_t depsMark;
	private Declaration[] removedTracked; // (variables with tracked dependencies that may not be the entries of their identifiers in `rnsymtab`: removed, replaced, merged, or changed in an enclosing scope since its last merge, see `merge`)
	private Declaration[] consumedLogged; // (the variables added to `consumedDepLog`)
	void nest(NestedScope r)in{
		static if(language==silq) assert(allowsLinear());
		assert(r.parent is this);
	}do{
		static if(language==silq) if(auto ns=cast(NestedScope)this) if(auto log=ns.continuedLog) if(r !in log.scopeCreatedAt) log.scopeCreatedAt[r]=log.branches.length;
		r.quantumControlled|=quantumControlled;
		r.dependencies=dependencies.dup;
		r.symtab=symtab.dup;
		r.rnsymtab=rnsymtab.dup;
		if(restrictsToChanges()){ // (the nested scope logs its changes, see `MergeKeys`)
			r.dependencies.startLog();
			r.rnsymtab.startLog();
			r.logSinceNesting=true;
			r.sinceMergeLogged=sinceMergeLogged;
			if(sinceMergeLogged) r.removedTracked=removedTracked~dependencies.changeLog[depsMark..$];
		}
		r.numRenamedDead=r.nestRenamedDead=numRenamedDead;
		r.nestChanges=rnsymtab.numChanges;
		r.nestDepsChanges=dependencies.numChanges;
		r.typeMentioning_=typeMentioning_.dup;
		r.numTypeMentioningAtPrune=numTypeMentioningAtPrune;
		if(!allowMerge){
			if(deferredDupCancels.length) cancelDeferredDups(); // (of nested scopes that were not merged)
			dropDeadOnPaths();
			lastUses.prepareNesting(this);
			nestLogMark=rnsymtab.changeLog.length;
		}
		allowMerge=true;
		activeNestedScopes~=r;
		lastUses.nest(r);
	}

	NestedScope[][] mergedNestedScopes;

	private static final class MergeKeys{ // (the variables that the loops of a merge visit: all, or those whose entries in the tables of the nested scopes changed since the nesting, also during the merge, in the order of the table that a loop visits; the merge does not change the others, except for the positions of dead entries that no nested scope changed)
		bool all;
		private Id[] ids;
		private SetX!Id seen;
		private Q!(SymbolTable*,size_t)[] logs;
		this(Scope sc,NestedScope[] scopes){
			all=sc.handler.failed||!sc.restrictsToChanges()||!sc.sinceMergeLogged||scopes.any!(s=>s.parent !is sc||!s.logSinceNesting||!s.rnsymtab.isLogging||!s.dependencies.isLogging||s.nestChanges!=scopes[0].nestChanges||s.nestDepsChanges!=scopes[0].nestDepsChanges||s.nestRenamedDead);
			if(!all) foreach(s;scopes) watch(&s.rnsymtab,true);
		}
		void watch(SymbolTable* table,bool logged){ // (`logged`: also the changes so far)
			auto log=(*table).changeLog;
			if(logged) add(log);
			logs~=q(table,log.length);
		}
		void add(Id[] changed){
			foreach(id;changed) if(id !in seen){ seen.insert(id); ids~=id; }
		}
		bool has(Id id){ return all||id in seen; }
		private void poll(){
			foreach(ref l;logs){
				auto log=(*l[0]).changeLog;
				if(log.length>l[1]) add(log[l[1]..$]);
				l[1]=log.length;
			}
		}
		Id[] changed(){ poll(); return ids; }
		void forEach(SymbolTable order,scope void delegate(Declaration) dg){ // (the entries of `order` whose variables changed so far, also those that change before their turns)
			if(all){ foreach(_,d;order) dg(d); return; }
			poll();
			import std.container.binaryheap: heapify;
			Q!(size_t,Id)[] entries;
			foreach(id;ids){ size_t pos; if(order.tryGetPosition(id,pos)) entries~=q(pos,id); }
			auto queue=heapify!"a[0]>b[0]"(entries); // (by position)
			while(!queue.empty){
				auto cur=queue.front;
				queue.removeFront();
				dg(order[cur[1]]);
				auto n=ids.length;
				poll();
				foreach(id;ids[n..$]){
					size_t pos;
					if(order.tryGetPosition(id,pos)&&pos>cur[0]) queue.insert(q(pos,id));
				}
			}
		}
	}
	private static NestedScope continuedBranch(NestedScope[] scopes){ // (the branch that the code after the conditional continues, see `continued` in `merge`)
		static if(language==silq){
			if(!scopes.any!((sc){ auto bs=cast(BlockScope)sc; return bs&&bs.diverges&&bs.returningBeforeContinuation; })) return null;
			auto rest=scopes.filter!(sc=>!sc.diverges).array;
			return rest.length==1?rest[0]:null;
		}else return null;
	}
	final bool merge(bool quantumControl,NestedScope[] scopes...)in{
		assert(scopes.length);
	}do{
		return merge(quantumControl,false,scopes);
	}
	final bool mergeLoop(bool returns,NestedScope forgetScope,NestedScope loopScope,Mentions mentions=null)in{
		assert(equal(activeNestedScopes,only(forgetScope,loopScope)));
	}do{
		if(returns){
			auto bs=cast(BlockScope)loopScope;
			loopScope.closeUnreachable(this,null,mentions,bs&&bs.returningBeforeContinuation);
		}
		return merge(false,!returns,forgetScope,loopScope);
	}
	final bool mergeLoopExit(BlockScope exitScope)in{ // (the exit scope is nested in the loop scope of the last iteration)
		assert(activeNestedScopes.empty);
		assert(exitScope.isNestedIn(this)&&exitScope !is this);
	}do{
		activeNestedScopes=[exitScope];
		return merge(false,exitScope);
	}

	struct Unconsumed{ // (a variable that the last merge into this scope reported)
		Declaration decl;
		bool missing; // (on another path, which consumes it or does not declare it)
	}
	Unconsumed[] unconsumed;
	private void reportUnconsumed(Declaration sym,bool missing){
		static if(language==silq) imported!"ast.semantic_".readVector(sym.canonicalSource,this);
		error(describe(sym)~" is not consumed", sym.loc);
		unconsumed~=Unconsumed(sym,missing);
	}
	final bool declaredBeforeMerge(Declaration decl){ // (before the statement whose paths the last merge into this scope joined)
		auto d=peekSymtab(decl.name.id,false);
		auto dm=cast(DeadMerge)d;
		return d&&(!dm||dm.declaredBefore);
	}
	bool merge(bool quantumControl,bool isLoop,NestedScope[] scopes...)in{
		assert(scopes.length);
		//debug assert(allowMerge);
	}do{
		// scope(exit) writeln("MERGING\n",this,"\n",scopes.map!(sc=>text("nested: ",sc,"\nconsumed: ",sc.consumedOuter,"\nsplit: ",sc.splitVars,"\nmergedVars: ",sc.mergedVars,"\nproducedOuter: ",producedOuter)).join("\n"),"\nEND MERGE\n");
		// imported!"util.io".writeln("MERGING: ",scopes.map!(sc=>sc.rnsymtab));
		// imported!"util.io".writeln("MERGING: ",scopes.map!(sc=>sc.dependencies));
		unconsumed=[];
		if(!allowsLinear()){
			assert(activeNestedScopes.empty);
			return false; // (no nesting, so no merge)
		}
		auto entries=deadOnPaths;
		static if(language==silq) foreach(e;entries) if(e[3].scope_&&scopes.any!(sc=>e[3].scope_.isNestedIn(sc))) reportUncomputableCondition(e[0],e[2]?e[2]:e[1].implicitDup?e[1]:null,e[3]);
		if(deferredDupCancels.length) cancelDeferredDups(continuedBranch(scopes),scopes);
		dropDeadOnPaths();
		keepDeadOnPaths(entries);
		static if(language==silq) if(!isLoop&&activeNestedScopes.all!(LastUse.isBranch)) foreach(sc;scopes) if(!sc.diverges) sc.forgetDeadSplits();
		bool allUsed;
		auto used=LastUses.prepareMerge(scopes,allUsed);
		clearConsumed(); // TODO: why needed?
		foreach(sc;scopes) sc.clearConsumed();
		assert(scopes==activeNestedScopes,text(scopes," ",activeNestedScopes));
		foreach(sc;scopes){
			sc.siblingScopes=activeNestedScopes;
			sc.siblingsFinal=true;
		}
		mergedNestedScopes~=activeNestedScopes;
		if(activeNestedScopes.all!(LastUse.isBranch)) mergingScopes=activeNestedScopes; // (the branches of a conditional, e.g., not the paths of a loop)
		activeNestedScopes=[];
		allowMerge=false;
		static if(language==silq) foreach(sc;scopes){ // (released after the enclosing statement, e.g., for branches of an `if` expression whose types mention variables)
			typeConstBlockLog~=sc.typeConstBlockLog;
			sc.typeConstBlockLog=[];
		}
		scope(exit){
			auto pending=pendingConsumptions;
			pendingConsumptions=[];
			foreach(p;pending)
				if(!symtabLookup(p[0].getId,false,null)&&!rnsymtab.get(p[0].getId,null))
					recordConsumption(p[0],p[1]);
		}
		scope(exit) mergingScopes=[];
		static if(language==silq) bool continued=scopes.any!((sc){ auto bs=cast(BlockScope)sc; return bs&&bs.diverges&&bs.returningBeforeContinuation; }); // (the code after the conditional continues the other branch, see `NestedScope.continuedLog`)
		static if(language==silq) bool loweredReturns=scopes.any!((sc){ auto bs=cast(BlockScope)sc; return bs&&bs.loweredReturns; }); // (the branches that return reach the merge after `--remove-loops`, see `BlockScope.loweredReturns`)
		else enum loweredReturns=false;
		Expression loweredConditional=null; // (for the explanations, see `returnConsumption`)
		static if(language==silq) if(loweredReturns) loweredConditional=scopes.map!(sc=>cast(BlockScope)sc).filter!(bs=>bs&&bs.loweredReturns).front.conditional;
		static if(language==silq) auto uncontinued=scopes.any!(sc=>sc.diverges&&!continuedAfterDivergence(sc)); // (a branch that diverges under quantum control: the code after the conditional does not continue the other branch, see `continuedAfterDivergence`)
		else enum uncontinued=false;
		auto diverged=scopes.filter!(sc=>sc.diverges).array;
		Identifier lossCause(Declaration d){ return loweredReturns?returnConsumption(loweredConditional,d):uncontinued?divergedConsumption(diverged,d):null; } // (for the explanations)
		if(diverged.length)
			scopes=scopes.filter!(sc=>!sc.diverges).array;
		if(!scopes.length) return false;
		static if(language==silq) bool unknownAfterMerge=scopes.length>1||!continued&&!((sc){ auto bs=cast(BlockScope)sc; return bs&&bs.isDoWhileExit; })(scopes[0]); // (the merged versions do not depend on each other: the merge of several branches, and of one branch after branches that diverge, unless the code after the conditional continues it, see below; but the versions at the exit of a `do`-`while` loop do, e.g., `u` on `x` after `do { x:=H(x); u:=X(dup(x)); c+=1; } while c<3;`)
		else bool unknownAfterMerge=scopes.length>1;
		SetX!Id keptLost; // (kept values whose own dependency a branch lost, as a value that it depends on was consumed there)
		bool keptContinuation(NestedScope sc,Declaration sym,ref Dependencies deps){ // (the merged version has the value of the version from before the conditional, as all branches keep it, see `BlockScope.keptValues`, e.g., `a` for `if k { if l { x:=(a,true); assert(false); } }`: the values that depend on the versions of the branches depend on it, unless the uncomputations of the values that depend on it report a consumption, see `keptLost`)
			auto bs=cast(BlockScope)sc;
			if(!bs||quantumControl&&!passesThrough(bs)||scopes.length<2||sym.getId !in bs.keptValues||sym.getId in keptLost) return false; // (not for a quantum conditional, whose branches the code generator does not continue with the code after it, see `continuesBoth` in hqir.d, unless it does not split the variable, see `passesThrough`)
			if(deps.mentioning(sym).length) foreach(m;mergingScopes) if(auto mb=cast(BlockScope)m) mb.keptContinued=true;
			return true;
		}
		bool passesUnchanged(NestedScope sc,Declaration sym){ // (the merged version has the value of the version of `sc`, the only branch that reaches the merge, for a classical condition, or for a quantum one if it keeps the version from before the conditional, which the code generator does not split, see `passesThrough`: it does not depend on the condition, e.g., `j` for `if x { y:=X(y); } else { j-=2; assert(false); }`)
			if(scopes.length>1) return false;
			if(!quantumControl) return true;
			static if(language==silq){
				auto bs=cast(BlockScope)sc;
				return bs&&passesThrough(bs)&&sym.getId in bs.keptValues;
			}else return false;
		}
		auto unreachableMerge=inUnreachableCode(); // (the branches do not need to forget their variables)
		auto keys=new MergeKeys(this,scopes);
		auto numErrors=handler.errorsHere;
		SetX!Declaration goneConstLocals; // (the types of the merged variables do not mention them)
		SetX!Declaration goneLocals; // (the other classical locals of the branches that the merge does not keep, which unions keep in the types of the merged variables, as the `const` ones, see `packs`)
		static Declaration originOf(Declaration d){
			for(;;){
				if(d.splitFrom) d=d.splitFrom;
				else if(d.mergedFrom.length&&d.mergedFrom.all!(m=>m.canonicalSource is d.mergedFrom[0].canonicalSource)) d=d.mergedFrom[0]; // (a version that a loop merges, e.g., in a loop with a `return`)
				else break;
			}
			return d;
		}
		foreach(sc;scopes){
			keys.forEach(sc.rnsymtab.dup,(Declaration d){
				if(cast(DeadDecl)d||d.isSemError()||isConstLocal(d)||cast(Parameter)d||!isPackable(d)||sc.rnsymtab.get(d.getId,null) !is d) return;
				auto o=originOf(d);
				if(!o.scope_||!o.scope_.isNestedIn(sc)) return;
				if(scopes.all!((t){ auto td=t.rnsymtab.get(d.getId,null); return td&&!cast(DeadDecl)td; })) return; // (merged)
				for(auto x=d;x;x=x.splitFrom) goneLocals.insert(x);
			});
		}
		foreach(sc;scopes){
			if(auto bsc=cast(BlockScope)sc) if(bsc.keepConstLocals) continue;
			static if(language==silq) auto unreachableEnd=endsUnreachably(sc);
			keys.forEach(sc.rnsymtab.dup,(Declaration d){
				if(cast(DeadDecl)d||d.isSemError()||!isConstLocal(d)) return;
				if(sc.rnsymtab.get(d.getId,null) !is d) return;
				auto origin=originOf(d);
				if(!origin.scope_||!origin.scope_.isNestedIn(sc)) return;
				static if(language==silq){
					if(!sc.canForgetAppend(d)&&!unreachableEnd){ // (code that does not run need not forget it, see `inUnreachableCode`)
						if(!sc.lastUses.betterUnforgettableError(d,sc))
							sc.error(format("`const` variable `%s` cannot be forgotten at the end of its scope",d.getName),d.loc);
						d.setSemForceError();
						return;
					}
					sc.consume(d,null); // (not merged, e.g., with a variable of the same name in another branch)
					sc.clearConsumed();
				}else if(scopes.all!((t){ auto td=t.rnsymtab.get(d.getId,null); return td&&!cast(DeadDecl)td; })) return; // (merged, as for `goneLocals`)
				for(auto x=d;x;x=x.splitFrom) goneConstLocals.insert(x);
			});
		}
		auto oldNames=symtab;
		bool declaredBefore(Id name){ // (before the statement whose paths this merge joins, see `DeadMerge.declaredBefore`)
			if(scopes.any!(sc=>sc.consumedOuter.any!(d=>d.name&&d.name.id==name))) return true;
			for(Scope s=this;s&&!cast(TopScope)s;s=s.parentScope()) if(auto d=s is this?oldNames.get(name,null):s.symtab.get(name,null)){
				auto dm=cast(DeadMerge)d;
				return !dm||dm.declaredBefore; // (or by an earlier statement on some path, or in an earlier iteration of the analysis of a loop)
			}
			return false;
		}
		symtab=scopes[0].symtab.dup;
		auto log=rnsymtab.changeLog,logged=logSinceNesting&&rnsymtab.isLogging&&scopes[0].logSinceNesting;
		auto oldTable=rnsymtab;
		Id[] changedHere=rnsymtab.isLogging&&nestLogMark<=log.length?log[nestLogMark..$]:null; // (while the nested scopes were analyzed)
		bool leftLogged=rnsymtab.isLogging&&nestLogMark<=log.length;
		if(logged) log~=scopes[0].rnsymtab.changeLog;
		rnsymtab=scopes[0].rnsymtab.dup;
		auto logs=logged||!keys.all||restrictsToChanges(); // (for the enclosing scope or for the next merge)
		if(logs) rnsymtab.startLog(logged?log:null);
		keys.watch(&rnsymtab,false);
		numRenamedDead=scopes[0].numRenamedDead;
		typeMentioning_=scopes[0].typeMentioning_.dup;
		numTypeMentioningAtPrune=scopes[0].numTypeMentioningAtPrune;
		//imported!"util.io".writeln("TO REMOVE: ",toRemove," DEPS: ",dependencies," ",toRemove.map!(t=>!!(t in dependencies.dependencies)));
		MapX!(Declaration,Dependency) carryOverDependencies;
		static if(language==silq) foreach(decl;toRemove) if(dependencyTracked(decl)) carryOverDependencies[decl]=getDependency(decl); // TODO: this is a bit hacky
		Declaration[] depKeys; // (whose entries may change in the loops over the entries of the dependencies below: those that changed since the nesting or the last merge, see `MergeKeys`)
		if(!keys.all){
			depKeys=dependencies.changeLog[depsMark..$]~removedTracked;
			foreach(sc;scopes) depKeys~=sc.dependencies.changeLog~sc.removedTracked;
		}
		auto depLog=dependencies.changeLog;
		if(logged) depLog~=scopes[0].dependencies.changeLog;
		dependencies=scopes[0].dependencies.dup;
		if(logs) dependencies.startLog(logged?depLog:null);
		auto depLogStart=dependencies.changeLog.length;
		logSinceNesting=logged;
		auto nestedControlDependency=scopes[0].controlDependency.dup;
		bool errors=false;
		bool consumedByError(Id id){ // (by an erroneous expression in a branch: not reported again)
			foreach(sc;scopes) if(auto dd=cast(DeadDecl)sc.rnsymtab.get(id,null)) if(dd.consumedByError()) return true;
			return false;
		}
		MapSX!(Id,DeadMerge) deadMerges;
		DeadMerge addDeadMerge(Declaration sym){
			if(auto dm = deadMerges.getPtr(sym.name.id))
				return *dm;
			auto dm=new DeadMerge(sym.name);
			if(sym.rename){
				dm.rename=new Identifier(sym.rename.id);
				dm.rename.loc=sym.rename.loc;
			}
			dm.scope_=this;
			dm.quantumControl=quantumControl;
			dm.numBranches=scopes.length;
			dm.declaredBefore=declaredBefore(sym.name.id);
			dm.loc=sym.loc;
			dm.setSemCompleted();
			deadMerges[sym.name.id]=dm;
			return dm;
		}
		MapSX!(Id,Expression) mergeTypeSubst;
		auto numProducedOuter=producedOuter.length;
		Declaration goneMention(Expression type){ // (a `const` local of a branch that `type` mentions)
			if(type&&goneConstLocals.length)
				foreach(id;type.freeIdentifiers) if(id.meaning&&id.meaning in goneConstLocals) return id.meaning;
			return null;
		}
		auto unfolded=scopes.map!((NestedScope sc){ // (the scopes nested in this one that contain those of the merge: the exit of a `do`-`while` loop is nested in the scope of the body, whose locals are not visible after the loop either, e.g., `w` for `with { const w:=uint[n]; } do { t:=w; } x:=6:t;` in the body, see `mergeLoopExit`)
			Scope s=sc;
			while(s.parentScope()&&s.parentScope() !is this) s=s.parentScope();
			return s.parentScope() is this?s:cast(Scope)sc;
		}).array;
		Expression unfoldBranchTypeVariables(Expression type){ // (the type variables of the branches stand for their values, which their merged versions do not keep, see `typeVariableValue`)
			if(type) return unfoldTypeVariables(type,(Declaration d)=>d.scope_&&unfolded.any!(sc=>d.scope_.isNestedIn(sc)));
			return type;
		}
		foreach(sc;scopes) if(auto bs=cast(BlockScope)sc){ bs.eagerMerges=null; bs.readsMerged=false; bs.keptValues=SetX!Id.init; bs.keptAfterAbort=false; bs.mergeWitnesses=null; } // (of an earlier analysis)
		foreach(sc;mergingScopes) if(auto bs=cast(BlockScope)sc) bs.keptContinued=false;
		static if(language==silq) if(isLoop&&scopes.length==2||scopes.all!(s=>LastUse.isBranch(s))){ // (see `BlockScope.keptValues`; also the start and the body of a loop that returns on some path)
			SetX!Id keptValues;
			keys.forEach(scopes[0].rnsymtab,(Declaration d0){
				Declaration source=null;
				foreach(s;scopes){
					auto d=s.rnsymtab.get(d0.getId,null);
					if(!d||cast(DeadDecl)d) return;
					auto c=d.canonicalSource;
					if(!c||c.scope_&&scopes.any!(t=>c.scope_.isNestedIn(t))||source&&c !is source) return;
					source=c;
				}
				if(source&&scopes.any!(s=>s.rnsymtab.get(d0.getId,null) !is source)) keptValues.insert(d0.getId);
			});
			foreach(id;keptValues) foreach(s;scopes){
				auto d=s.rnsymtab.get(id,null);
				if(d&&s.dependencyTracked(d)){
					auto dep=s.getDependency(d);
					if(dep.isTop&&dep.lostVar&&(!dep.lostAt||!dep.lostAt.scope_||dep.lostAt.scope_.isNestedIn(s))) keptLost.insert(id); // (not if it was lost before, e.g., that of `t` for `t:=!w[1]; w[3]:=X(w[3]); u:=!t; for i in 0..k{ v:=!u; if i=k{ return w; } }`)
				}
			}
			auto keptAfterAbort=!scopes.any!((s){ auto bs=cast(BlockScope)s; return bs&&bs.returnsOnSomePath; });
			foreach(sc;scopes) if(auto bs=cast(BlockScope)sc){ bs.keptValues=keptValues; bs.keptAfterAbort=keptAfterAbort; }
		}
		static bool staysKnown(Scope s,Declaration d){ // (the dependency of the version `d` is known and only mentions `const` parameters, which are always available: values computed from it keep that dependency)
			auto dep=s.getDependency(d);
			if(dep.isTop) return false;
			foreach(x;dep.dependencies){
				while(x.splitFrom) x=x.splitFrom;
				auto p=cast(Parameter)x;
				if(!p||!p.isConst) return false;
			}
			return true;
		}
		static bool hasDependents(Scope s,Declaration d){ return s.dependencies.mentioning(d).any!(k=>k !is d); }
		static bool readsMerged(Scope s){ auto bs=cast(BlockScope)s; return bs&&bs.readsMerged; }
		SetX!Id eagerIds; // (variables whose versions in the branches have no known dependency in some branch, but values that are merged as well depend on them: those depend on the merged versions instead, which the code generator merges first, see `genEagerMerges` in hqir.d)
		static if(language==silq) if(!isLoop&&scopes.length>1&&scopes.all!(s=>LastUse.interleavable(s)&&!(cast(BlockScope)s).returnsOnSomePath)){
			import ast.semantic_:typeForDecl;
			Q!(Id,Declaration[])[] candidates;
			keys.forEach(scopes[0].rnsymtab,(Declaration d0){
				auto id=d0.getId;
				Declaration[] versions;
				bool dependents=false; // (on a version without a known dependency)
				foreach(s;scopes){
					auto d=s.rnsymtab.get(id,null);
					if(!d||cast(DeadDecl)d||d.isSemError()||!s.dependencyTracked(d)){ versions=null; break; }
					auto ty=typeForDecl(d);
					if(!ty||!isQuantum(ty)||versions.length&&ty!=typeForDecl(versions[0])){ versions=null; break; }
					bool readsOnly=true; // (the values computed from `d` only read it, so they can be recomputed from the merged version, whose reads replace those of `d`, see `genEagerMerges`)
					foreach(k;s.dependencies.mentioning(d)){
						if(k is d) continue;
						auto v=s.dependencies.get(k);
						if(!LastUse.readsSplitAtDefinition(s,d,k,v,false,null,true)) readsOnly=false;
						else if(s.getDependency(d).isTop&&scopes.all!((t){ auto tk=t.rnsymtab.get(k.getId,null); return tk&&!cast(DeadDecl)tk&&!(t.dependencyTracked(tk)&&t.getDependency(tk).isTop); })) dependents=true; // (merged as well, with a known dependency)
					}
					if(!readsOnly){ versions=null; break; }
					versions~=d;
				}
				if(versions.length&&dependents&&!versions.all!(v=>v is versions[0])) candidates~=q(id,versions);
			});
			if(candidates.length) eagerIds=eagerMergeOrder(this,scopes,candidates,iota(scopes.length).map!(i=>candidates.any!(c=>!staysKnown(scopes[i],c[1][i])&&hasDependents(scopes[i],c[1][i]))).array);
			foreach(i,s;scopes){
				if(!candidates.any!(c=>c[0] in eagerIds&&!staysKnown(s,c[1][i])&&hasDependents(s,c[1][i]))) continue;
				(cast(BlockScope)s).readsMerged=true;
				Declaration[] versions;
				keys.forEach(s.rnsymtab,(Declaration k){ if(!cast(DeadDecl)k&&s.dependencyTracked(k)&&!s.getDependency(k).isTop) versions~=k; });
				auto sources=BranchSources(s);
				foreach(k;versions){ // (those whose known dependency does not mention a version of `eagerIds` that they are computed from depend on its merged version, e.g., `z` for `w:=0:𝔹; if q { if r&&w { z:=X(z); } } else { w:=H(w); if w { z:=X(z); r:=H(r); } }`)
					SetX!Declaration available;
					foreach(x;s.getDependency(k).dependencies) available.insert(BranchSources.unsplit(x));
					auto from=sources.of(k,(Declaration x)=>!!(x in available));
					auto dep=Dependency(false);
					foreach(c;candidates){
						if(c[0] !in eagerIds||c[1][i] is k) continue;
						if(BranchSources.unsplit(c[1][i]) !in available&&from.contains(c[1][i])) dep.dependencies.insert(c[1][i]);
					}
					if(!dep.dependencies.length) continue;
					s.addDependencies([q(k,dep)],true);
					if(!i) addDependencies([q(k,dep.dup)],true);
				}
			}
		}
		bool packs(Expression type){ // (`type` mentions a local of a branch whose values a union keeps, e.g., the witness of a union, see `isPackable`)
			if(type) foreach(id;type.freeIdentifiers) if(id.meaning&&(id.meaning in goneConstLocals&&isPackable(id.meaning)||id.meaning in goneLocals)) return true;
			return false;
		}
		Expression visibleType(Expression type){ // (a supertype of `type` that does not mention the `const` locals of the branches, nor their other classical locals that are not merged, as the join with a type in another branch, or `null`)
			type=unfoldBranchTypeVariables(type);
			bool gone(Declaration d){ return d in goneConstLocals||d in goneLocals; }
			return goneConstLocals.length||goneLocals.length?eliminateVariables(type,&gone,&gone):type;
		}
		MapSX!(Id,Expression) commonTypes; // (of the variables whose versions have different types that are the same under the facts of the branches, see `ast.semantic_.commonBranchType`)
		MapSX!(Id,Expression) knownTypes; // (of the other variables whose versions have different types that are the same by the known values of the variables that they mention, e.g., of locals of the branches, which the merge does not keep, see `ast.semantic_.knownBranchType`)
		bool mergedVersion(Declaration d){ // (the version of a branch of a variable that the merge merges, not a local of a branch; not a type variable, which stands for its value, see `unfoldBranchTypeVariables`)
			if(!d.name||d in goneLocals||d in goneConstLocals||typeVariableValue(d)) return false;
			return scopes.any!(s=>s.rnsymtab.get(d.getId,null) is d)&&scopes.all!((s){ auto sd=s.rnsymtab.get(d.getId,null); return sd&&!cast(DeadDecl)sd&&!isConstLocal(sd); });
		}
		if(scopes.length==2){
			import ast.semantic_:commonBranchType,knownBranchType,typeForDecl;
			auto facts=conditionalTypes||scopes.any!(s=>s.visibleEqualities().length);
			keys.forEach(scopes[0].rnsymtab.dup,(Declaration d0){
				auto id=d0.getId;
				Expression[] types;
				Scope[] branches;
				foreach(s;scopes){
					auto d=s.rnsymtab.get(id,null);
					if(!d||cast(DeadDecl)d||d.isSemError()) return;
					auto t=typeForDecl(d);
					if(!t) return;
					auto defined=d.scope_ is s&&!d.splitFrom;
					types=defined?types~t:t~types; // (the type of a version that the branch does not define comes first)
					branches=defined?branches~cast(Scope)s:cast(Scope)s~branches;
				}
				if(types[0]==types[1]) return;
				if(auto c=facts?commonBranchType(types,branches,this):null) commonTypes[id]=c;
				else if(auto k=knownBranchType(types,branches,this,(Declaration d)=>d in goneLocals||d in goneConstLocals,&mergedVersion)) knownTypes[id]=k;
			});
		}
		// (the locals of the branches that the types of several merged variables mention become `const` locals of this scope, witnesses whose values each branch gives, so that the merge keeps the relations between the variables, e.g., the same length of `x:!ℕ^n` and `y:!ℕ^n` for a local `n` of a branch; also the lengths of vectors that differ between the branches, e.g., of `x:!ℕ^2` and `y:!ℕ^2` in one branch and `x:!ℕ^3` and `y:!ℕ^3` in the other)
		MapSX!(Id,Expression) jointTypes;
		VarDecl[] jointWitnesses;
		import ast.semantic_:hasConditionalJoin;
		if(!isLoop&&!quantumControl&&scopes.length<=2&&scopes.all!(sc=>LastUse.isBranch(sc)&&cast(BlockScope)sc))
			jointTypes=mergeWitnesses(scopes,keys,&packs,&visibleType,&unfoldBranchTypeVariables,(Id id)=>!!(id in eagerIds)||!!(id in commonTypes)||!!(id in knownTypes)||hasConditionalJoin(id,[cast(Scope)scopes[0],cast(Scope)scopes[$-1]]),jointWitnesses);
		SetX!Id mergedIds; // (the variables merged so far, see `mergedLater`)
		auto byMentions=!isLoop&&scopes.all!(s=>LastUse.isBranch(s)); // (not the iterations of a loop, whose analysis compares the types of its states, which would mention the versions of its merges, see `ScopeState`)
		bool mergedLater(Declaration psym){ // (the types of the versions of `psym` in the branches mention versions of other variables that are merged as well, but after it, whose merged versions the type of its merged version mentions instead, see `mergeTypeSubst`, which only joins the types where those are merged first, e.g., `v` for `if c { forget(v); n+=1; v:=vector(n,1:!𝔹); } else { forget(v); n+=2; v:=vector(n,1:!𝔹); }`, which has the type `!𝔹^n` after the conditional, not `!𝔹[]`)
			import ast.semantic_: typeForDecl;
			if(!byMentions) return false;
			foreach(sc;scopes){
				auto d=sc.rnsymtab.get(psym.getId,null);
				auto type=d&&!cast(DeadDecl)d?typeForDecl(d):null;
				if(type) foreach(id;type.freeIdentifiers){
					auto m=id.meaning;
					if(!m||!m.name||m.getId==psym.getId||m.getId in mergedIds||!keys.has(m.getId)) continue;
					auto versions=scopes.map!(s=>s.rnsymtab.get(m.getId,null));
					if(versions.any!(v=>v is m)&&versions.all!(v=>v&&!cast(DeadDecl)v)&&versions.any!(v=>v !is versions.front)) return true;
				}
			}
			return false;
		}
		void mergeSym(Declaration psym){
			mergedIds.insert(psym.getId);
			auto sym=psym;
			import ast.semantic_: typeForDecl;
			bool symExists=true,needMerge=sym.scope_ is scopes[0];
			void removeOSym(Scope sc,Declaration osym){
				if(sc !is this)
					if(auto dm = deadMerges.getPtr(osym.name.id))
						dm.mergedFrom~=osym;
				if(sc.rnsymtab.get(osym.getId,null) is osym)
					sc.symtabRemove(osym);
				if(sc.dependencyTracked(osym))
					sc.pushDependencies(osym,false,null,unknownAfterMerge);
			}
			void splitSym(){
				auto nsym=scopes[0].split(sym,null);
				if(nsym is sym) return;
				pushUp(nestedControlDependency,sym); // TODO: needed?
				if(rnsymtab.get(sym.getId,null) is sym) symtabRemove(sym); // (otherwise already consumed by the split, after an error in another branch)
				symtabInsert(nsym);
				sym=nsym;
			}
			void removeSym(){
				addDeadMerge(sym);
				removeOSym(this,sym);
				removeOSym(scopes[0],psym);
				pushUp(nestedControlDependency,psym); // TODO: needed?
				symExists=false;
			}
			void promoteSym(Expression ntype){
				symtabRemove(sym);
				static if(language==silq){
					import ast.semantic_:sanitize;
					ntype=sanitize(ntype,this); // (see `BlockScope.facts`)
				}
				auto var=addVariable(sym,ntype,true);
				if(!dependencyTracked(sym))
					addDefaultDependency(sym); // TODO: ideally can be removed
				//dependencies.replace(sym,var); // reverse-inherit dependencies
				pushUp(nestedControlDependency,sym); // TODO: needed?
				auto dep=getDependency(sym);
				auto continues=keptContinuation(scopes[0],sym,dependencies);
				if(!continues&&!passesUnchanged(scopes[0],sym)) dep.joinWith(nestedControlDependency); // (e.g., not for `y` in `if y>1 { x+=y; if x>1 { if false { y=dup(n); } } }`, on which the condition `x>1` depends)
				addDependency(var,dep);
				if(scopes.length==1&&!loweredReturns&&!uncontinued||sym.getId in eagerIds&&readsMerged(scopes[0])) continueDependencies(sym,var); // (the only branch that reaches the merge, e.g., `o` in `o:=dup(x); if n>0 { assert(false); } forget(o);`, or values computed from it depend on the merged version, see `eagerIds`)
				else if(continues) continueDependencies(sym,var);
				else pushDependencies(sym,false,lossCause(sym));
				if(sym.isSemError())
					var.setSemForceError();
				sym=var;
				needMerge=true;
			}
			if(cast(DeadDecl)sym){
				removeOSym(this,sym);
				return;
			}
			auto cur=scopes[0].rnsymtab.get(sym.getId,null);
			if(!cur||cast(DeadDecl)cur){ // (consumed when merging the dependencies of another variable)
				removeOSym(this,sym);
				return;
			}
			foreach(sc;scopes[1..$]){
				auto osym=sc.rnsymtab.get(sym.getId,null);
				if(!osym||cast(DeadDecl)osym){
					splitSym();
					if(!scopes[0].canForgetAppend(sym)&&!consumedByError(sym.getId)&&!scopes[0].dependencyLostByError(sym)&&!unreachableMerge){
						static if(language==silq) imported!"ast.semantic_".refreshAfterChange(sym,scopes[0]);
						reportUnconsumed(sym,true);
						scopes[0].explainUnforgettable(sym);
						errors=true;
					}
					removeSym();
				}else{
					if(sym!=osym){
						auto ot=typeForDecl(osym),st=typeForDecl(sym);
						if(!ot) ot=st;
						if(!st) st=ot;
						auto uot=unfoldBranchTypeVariables(ot),ust=unfoldBranchTypeVariables(st);
						if(mergeTypeSubst.length){ // compare types after, not before, merging the variables they mention
							if(ot) ot=ot.substitute(mergeTypeSubst);
							if(st) st=st.substitute(mergeTypeSubst);
							if(uot) uot=uot.substitute(mergeTypeSubst);
							if(ust) ust=ust.substitute(mergeTypeSubst);
						}
						if(uot&&ust&&(uot !is ot||ust !is st)&&joinTypes(uot,ust)){ // (the type variables of the branches stand for their values if that joins the types, e.g., `x:w` after `w:=𝔹^3` in one branch and `w:=𝔹^n` in the other, whose merged version does not keep a value, see `typeVariableValue`; otherwise, the merged version keeps them apart, e.g., `a:T` after `T:=!𝔹` in one branch and `T:=!ℚ` in the other)
							ot=uot;
							st=ust;
						}
						bool trivialSplit=sym.canonicalSource is osym.canonicalSource;
						if(ot&&st){
							if(auto kt=knownTypes.get(sym.getId,null)) ot=st=mergeTypeSubst.length?kt.substitute(mergeTypeSubst):kt; // (promoted as the types of the versions, with the merged versions of the variables that they mention, see `mergedVersion`)
							static if(language==silq) if(quantumControl&&!trivialSplit&&conditionalTypes){ // (the types that the values have here, e.g., `𝔹^2` for `if c then 𝔹^2 else !ℕ` in the branch of `if c`)
								import ast.semantic_:rescope;
								ot=withKnownConditions(rescope(ot,this));
								st=withKnownConditions(rescope(st,this));
							}
							if(quantumControl&&!trivialSplit){ // automatically promote to quantum if possible
								if(auto qt=ot.getQuantum)
									ot=qt;
								if(isEmpty(ot)) if(auto qt=st.getQuantum) st=qt; // (e.g., the version after an erroneous assignment)
							}
							if(auto ct=commonTypes.get(sym.getId,null)){
								ot=st=ct;
								static if(language==silq) if(quantumControl&&!trivialSplit&&conditionalTypes){
									import ast.semantic_:rescope;
									ot=st=withKnownConditions(rescope(ct,this));
								}
							}
							Expression join(Expression ot,Expression st){ // (the type of each branch is a subtype under the facts of its own branch, e.g., not `!ℕ^n` for `!ℕ^n` in the branch of `if n=0` and `⋃[m:!ℕ]. !ℕ^0` in the other one)
								import ast.semantic_:sanitize,rescope;
								auto r=joinTypes(ot,st);
								if(!r||scopes.length!=2) return r;
								auto p=sanitize(r,this);
								if(p is r||isSubtype(ot,rescope(p,sc))&&isSubtype(st,rescope(p,scopes[0]))) return r;
								return joinTypes(sanitize(ot,this),sanitize(st,this));
							}
							import ast.semantic_:conditionalJoin;
							Expression nt=null;
							if(!isLoop&&!quantumControl&&ot&&st&&scopes.length==2){
								auto vst=visibleType(st),vot=visibleType(ot); // (without the locals of the branches, e.g., `!ℕ[]` for an array with a witness)
								nt=conditionalJoin(sym.getId,[vst?vst:st,vot?vot:ot],[cast(Scope)scopes[0],cast(Scope)sc],this);
							}
							auto conditional=!!nt;
							if(!conditional) nt=ot&&st?join(ot,st):null;
							if(!conditional&&(goneConstLocals.length||goneLocals.length)&&(packs(ot)||packs(st))) // (the join of the types without the locals of the branches keeps the relations between their components, which the locals are packed into unions for, see `ast.type.eliminateVariables`)
								if(auto vot=visibleType(ot)) if(auto vst=visibleType(st)) if(auto vnt=join(vot,vst)) nt=vnt;
							static if(language==silq) if(!nt&&ot&&st){ // (e.g., for values of the type `⋃[k:!ℕ]. !uint[k]`, or for `!uint[n]` in a loop that changes `n`)
								import ast.type:joinMembers;
								import ast.semantic_:sanitize;
								bool changes(Declaration d){ return isLoop&&d.name&&scopes.any!(s=>s.rnsymtab.get(d.getId,null) is d)&&!scopes.all!(s=>s.rnsymtab.get(d.getId,null) is d); }
								nt=joinMembers(sanitize(ot,this),sanitize(st,this),null,&changes);
							}
							if(isLoop) nt=widenUnions(nt,st); // (`st`: at the start of the iteration)
							if(auto jt=jointTypes.get(sym.getId,null)) nt=jt;
							if(!nt||quantumControl&&!trivialSplit&&nt.hasClassicalComponent()){
								splitSym(), sc.split(osym,null);
								if(sym.isSemCompleted()&&osym.isSemCompleted()){
									auto symOk=scopes[0].canForgetAppend(sym)||scopes[0].dependencyLostByError(sym),osymOk=sc.canForgetAppend(osym)||sc.dependencyLostByError(osym);
									if((!symOk||!osymOk)&&!unreachableMerge){
										reportUnconsumed(sym,false);
										if(!nt) note(format("declared with incompatible types `%s` and `%s` %s",ot,st,isLoop?"after and before an iteration":"in different branches"), osym.loc);
										else if(!symOk) scopes[0].explainUnforgettable(sym);
										else sc.explainUnforgettable(osym);
										errors=true;
									}
								}
								removeSym();
								removeOSym(sc,osym);
							}else{
								auto vt=visibleType(nt);
								promoteSym(vt?vt:nt);
							}
						}
					}
				}
			}
			auto jointType=jointTypes.get(sym.getId,null);
			if(symExists&&needMerge&&sym.scope_ is scopes[0]&&!jointType){
				auto type=typeForDecl(sym);
				if(auto gone=goneMention(type)) if(!visibleType(type)){ // (not merged, as for incompatible types on different paths)
					splitSym();
					if(!scopes[0].canForgetAppend(sym)&&!consumedByError(sym.getId)&&!scopes[0].dependencyLostByError(sym)&&!unreachableMerge){
						reportUnconsumed(sym,false);
						scopes[0].explainUnforgettable(sym);
						note(format("its type `%s` mentions `const` variable `%s`, which is not visible after its block",type,gone.getName),gone.loc);
						errors=true;
					}
					removeSym();
					deadMerges[sym.name.id].goneMention=gone;
				}
			}
			if(symExists&&needMerge){
				if(auto ntype=typeForDecl(sym)){
					if(sym.scope_ is scopes[0]) promoteSym(jointType?jointType:visibleType(ntype));
					auto sources=DefinitionSources.empty;
					if(nestedControlDependency.isTop) sources=DefinitionSources.init;
					else foreach(d;nestedControlDependency.dependencies) sources.reads.insert(d);
					scope(success) sym.definitionSources=sources;
					foreach(sc;scopes){
						assert(sym.getId in sc.rnsymtab);
						auto osym=sc.rnsymtab[sym.getId];
						if(cast(DeadDecl)osym){ // TODO: why needed?
							removeSym();
							break;
						}
						sc.mergeVar(osym,sym);
						static if(language==silq) inheritOuterConstBlocks(osym,sym); // (the `const` blocks of the enclosing scopes, which the version in the branch has, also on the merged version, e.g., on `a` for `if a[0] { if c { a[2]:=Z(a[2]); } a[0]:=X(a[0]); }`, as on `a` for `if a[0] { a[2]:=Z(a[2]); a[0]:=X(a[0]); }`)
						if(sources.known) sources.consume(osym,sc.dependencyTracked(osym)?sc.getDependency(osym):Dependency(true));
						if(osym.loc.rep.ptr>sym.loc.rep.ptr) sym.loc=osym.loc; // TODO: this is a bit hacky
						//imported!"util.io".writeln("MAKING MERGE: ",osym," ",sym," ",cast(void*)osym," ",cast(void*)sym);
						if(!sc.dependencyTracked(osym))
							sc.addDefaultDependency(osym); // TODO: ideally can be removed
						//sc.dependencies.replace(osym,sym); // reverse-inherit dependencies
						auto dep=sc.getDependency(osym);
						// dep.joinWith(sc.controlDependency); // TODO
						auto continues=unknownAfterMerge&&keptContinuation(sc,osym,sc.dependencies);
						if(!continues&&!passesUnchanged(sc,osym)) dep.joinWith(nestedControlDependency);
						sc.addDependency(sym,dep);
						if(sym.getId in eagerIds) if(auto bs=cast(BlockScope)sc) bs.eagerMerges~=sym;
						if(sym.getId in eagerIds&&readsMerged(sc)){
							sc.continueDependencies(osym,sym);
						}else if(!unknownAfterMerge||continues) sc.continueDependencies(osym,sym); // (the code after the conditional continues the branch: the merged version has the value of the version of the branch, e.g., `a` for `v:=dup(a); if k { return a; } else { t:=measure(v); } forget(v);`)
						else sc.pushDependencies(osym,false,lossCause(osym),unknownAfterMerge);
					}
					if(!cast(DeadDecl)sym){
						if(auto mtype=typeForDecl(sym)){
							auto nid=new Identifier(sym.getId);
							nid.meaning=sym;
							nid.scope_=this;
							nid.loc=sym.loc;
							nid.type=mtype;
							nid.constLookup=true;
							nid.setSemCompleted();
							mergeTypeSubst[sym.getId]=nid;
						}
					}
				}else{
					//auto dep=sym.scope_.getDependency(sym);
					sym.scope_=this;
					//addDependency(sym,dep);
				}
				if(symExists) producedOuter~=sym;
			}
		}
		Declaration[] deferred; // (see `mergedLater`)
		keys.forEach(rnsymtab.dup,(Declaration psym){
			if(mergedLater(psym)) deferred~=psym;
			else mergeSym(psym);
		});
		while(deferred.length){ // (in the order of the table, each after the variables that its types mention, as far as they do not mention each other)
			auto i=deferred.countUntil!(d=>!mergedLater(d));
			if(i<0) i=0;
			auto psym=deferred[i];
			deferred=deferred[0..i]~deferred[i+1..$];
			mergeSym(psym);
		}
		if(mergeTypeSubst.length) foreach(sym;producedOuter[numProducedOuter..$]){ // (the types of the merged variables mention the merged versions, independently of the order of merging)
			auto vd=cast(VarDecl)sym;
			if(vd&&vd.vtype&&vd.scope_ is this) vd.vtype=vd.vtype.substitute(mergeTypeSubst);
		}
		static if(language==silq) if(scopes.length==1&&unknownAfterMerge){ // (versions merged after branches that diverge do not depend on each other, as for merges of several branches: the backend uncomputes a value right after its last use, here its merge, which comes after the splits of the others, e.g., of `x` for `o:=dup(x)` in `if c { y:=x&o; forget(y); assert(false); } forget(o);`; not the versions that the code generator does not split, see `passesThrough`)
			auto bs0=cast(BlockScope)scopes[0];
			auto merged=producedOuter[numProducedOuter..$].filter!(m=>!(bs0&&passesThrough(bs0)&&m.getId in bs0.keptValues)).array;
			foreach(m;merged) if(dependencyTracked(m)){
				auto dep=getDependency(m).dup;
				foreach(i;0..merged.length){
					if(dep.isTop||!merged.any!(n=>n !is m&&n in dep.dependencies)) break;
					foreach(n;merged) if(n !is m&&n in dep.dependencies) dep.replace(n,getDependency(n));
				}
				if(merged.any!(n=>n in dep.dependencies)) dep=Dependency(true);
				dependencies.set(m,dep);
			}
		}
		SetX!Declaration forgotten; // (or not consumed, after an error)
		DeadDecl[] consumedBeforeSplit;
		if(handler.errorsHere!=numErrors) keys.all=true;
		for(bool changed=true;changed;){ // (consumed in a branch when merging the dependencies of another variable, after it was merged, or when forgetting another variable)
			changed=false;
			keys.forEach(rnsymtab.dup,(Declaration sym){
				if(rnsymtab.get(sym.getId,null) !is sym) return; // (replaced when pushing the dependencies of another variable, e.g., the marker of `v2` for its forget after `u4:=!v2` by the one for its consumption at `t1:=measure(v2)` when the merge cancels the implicit `dup` there, for `v0:=dup(a); v1:=!v0; v2:=X(dup(v1)); t1:=measure(v2); if k { t3:=measure(v1); u4:=!v2; forget(u4); } else { a:=X(a); u5:=!v0; forget(u5); u6:=!v1; forget(u6); assert(false); }`)
				if(auto dd=cast(DeadDecl)sym){ // (before it was split into the branches: its versions in the other branches are forgotten below)
					symtabRemove(sym);
					consumedBeforeSplit~=dd;
					return;
				}
				if(!scopes.any!(sc=>!!cast(DeadDecl)sc.rnsymtab.get(sym.getId,null))) return;
				addDeadMerge(sym);
				symtabRemove(sym);
				foreach(sc;scopes) if(sc.mergedVars.any!(d=>d.mergedInto is sym)) sc.mergedVars=sc.mergedVars.filter!(d=>d.mergedInto !is sym).array; // (not merged after all: the versions that are not consumed are forgotten below)
				if(dependencyTracked(sym)) pushDependencies(sym,false);
				changed=true;
			});
			foreach(sc;scopes){
				keys.forEach(sc.rnsymtab.dup,(Declaration sym){
					if(sc.rnsymtab.get(sym.getId,null) !is sym) return; // (consumed when pushing the dependencies of another variable)
					if(cast(DeadDecl)sym||sym.getId in rnsymtab||sym in forgotten) return;
					if(sym.isSemError()&&(!sym.scope_||!isNestedIn(sym.scope_))) return; // (see below)
					if(sym.scope_ !is sc&&sym.isSemError()){ // (not split into `sc` after an error in another branch)
						sc.symtabRemove(sym);
						return;
					}
					if(sym.scope_ !is this&&sym.scope_ !is sc) if(auto cur=getSplit(sym)) if(cur.scope_ is this){ // (split into this scope after the branches started, e.g., when a branch of an enclosing conditional consumed it while merging, see `LastUse.consume`)
						sc.symtabRemove(sym);
						sc.reinsert(cur);
						sc.replaceDecl(sym,cur);
						sym=cur;
					}
					sym=sc.split(sym,null);
					forgotten.insert(sym);
					if(!sc.canForgetAppend(sym)&&!consumedByError(sym.getId)&&!sc.dependencyLostByError(sym)&&!unreachableMerge){
						static if(language==silq) imported!"ast.semantic_".refreshAfterChange(sym,sc);
						reportUnconsumed(sym,true);
						sc.explainUnforgettable(sym);
						errors=true;
					}
					if(sc.dependencyTracked(sym))
						sc.pushDependencies(sym,false);
					changed=true;
				});
			}
		}
		if(handler.errorsHere!=numErrors) keys.all=true;
		if(!keys.all) foreach(id;deadMergeIds(keys,scopes,deadMerges)) keys.add([id]);
		foreach(sc;scopes){
			keys.forEach(sc.rnsymtab.dup,(Declaration sym){
				if(sc.rnsymtab.get(sym.getId,null) !is sym) return; // (consumed when pushing the dependencies of another variable)
				if(sym.isSemError()&&(!sym.scope_||!isNestedIn(sym.scope_))){
					// TODO: why needed?
					if(!sym.mergedInto||rnsymtab.get(sym.getId,null) is sym||symtab.get(sym.name.id,null) is sym) sym.scope_=this; // (not a merged version that is not in this scope, whose merge looks it up in its branch, see `LastUse.versionIn`)
					return;
				}
				if(auto dd=cast(DeadDecl)sym){
					auto dm=addDeadMerge(sym);
					static if(language==silq) bool force=!!cast(EarlyForgottenDecl)dd||!!cast(IllegalConsumedDecl)dd;
					else bool force=false;
					if(force||dm.mergedFrom.all!(d=>cast(DeadDecl)d||d.canonicalSource.scope_&&this.isNestedIn(d.canonicalSource.scope_))) // (not declared on only one path: also the versions of a variable from before the conditional that the other branches keep)
					   dm.mergedFrom~=dd;
					assert(sym.getId !in rnsymtab||cast(DeadDecl)rnsymtab[sym.getId]);
				}
			});
		}
		Declaration[] changedDeps;
		MapX!(void*,bool) changedDepsSeen;
		size_t[] depCursors; // (in the logs below)
		Declaration[] changedDependencies(){ // (the variables whose entries in the dependencies may differ from those at the nesting or after the last merge, see `MergeKeys`)
			void add(Declaration[] ds){
				foreach(d;ds){
					auto k=cast(void*)d;
					if(k in changedDepsSeen) continue;
					changedDepsSeen[k]=true;
					changedDeps~=d;
				}
			}
			if(!depCursors.length){
				add(depKeys);
				depCursors=new size_t[](2+2*scopes.length);
				depCursors[0]=depLogStart;
			}
			void poll(size_t i,Declaration[] log){
				if(log.length>depCursors[i]) add(log[depCursors[i]..$]);
				depCursors[i]=log.length;
			}
			poll(0,dependencies.changeLog);
			poll(1,removedTracked);
			foreach(j,sc;scopes){
				poll(2+2*j,sc.dependencies.changeLog);
				poll(3+2*j,sc.removedTracked);
			}
			return changedDeps;
		}
		foreach(sc;scopes[1..$]){
			if(keys.all) dependencies.joinWith(sc.dependencies);
			else dependencies.joinWithKeys(sc.dependencies,changedDependencies());
		}
		foreach(sc;scopes){ // TODO: needed?
			foreach(decl,ref dep;sc.consumedDepLog){
				if(decl !in consumedDepLog){
					consumedDepLog[decl]=dep;
					if(!keys.all) consumedLogged~=decl;
				}
			}
		}
		void substituteAllConsumed(){
			if(keys.all) dependencies.update((Declaration k,ref Dependency v){ substituteConsumed(v,consumedDepLog); });
			else{
				auto ks=changedDependencies().dup;
				foreach(x;consumedLogged) ks~=dependencies.mentioning(x);
				dependencies.updateKeys((Declaration k,ref Dependency v){ substituteConsumed(v,consumedDepLog); },ks);
			}
		}
		substituteAllConsumed();
		Declaration[] nonCurrent;
		foreach(k;keys.all?dependencies.keys:changedDependencies()){
			if(k.getId !in rnsymtab){
				if(dependencyTracked(k))
					removeDependency(k);
			}else if(dependencies.isLogging&&dependencyTracked(k)&&rnsymtab[k.getId] !is k) nonCurrent~=k; // (stale when its identifier is removed)
		}
		depsMark=dependencies.changeLog.length;
		removedTracked=nonCurrent;
		sinceMergeLogged=dependencies.isLogging;
		foreach(sc;scopes){
			mergeDeclProps(sc.declProps,sc.componentConstBlocks);
		}
		foreach(u;unconsumed) if(auto dm=deadMerges.getPtr(u.decl.name.id)) dm.unconsumed=true;
		foreach(_,dm;deadMerges){
			if(dm.mergedFrom.empty) continue;
			if(cast(DeadDecl)dm.mergedFrom[0]&&this.isNestedIn(dm.mergedFrom[0].scope_)&&dm.mergedFrom.all!(d=>d is dm.mergedFrom[0])){ // TODO: avoid making dm in the first place?
				symtabInsert(dm.mergedFrom[0]);
			}else symtabInsert(dm);
		}
		foreach(dd;consumedBeforeSplit){ // (for diagnostics, e.g., when the merge of a dependency cancels an implicit `dup` before the conditional)
			if(dd.scope_&&!this.isNestedIn(dd.scope_)) continue; // (promoted from a nested scope, e.g., by the merge of a conditional whose other branches return)
			auto cur=rnsymtab.get(dd.getId,null);
			auto dm=cast(DeadMerge)cur;
			if(dm&&dm.mergedFrom.length==1&&!cast(DeadDecl)dm.mergedFrom[0]) symtabRemove(dm); // (not declared on only one path)
			else if(cur||symtabLookup(dd.getId,false,null)) continue;
			symtabInsert(dd);
		}
		mergingScopes=[];
		foreach(sc;scopes){
			sc.rnsymtab.stopLog();
			sc.dependencies.stopLog();
			sc.dependencies.clear();
			sc.dependenciesMerged=true;
		}
		if(keys.all){
			foreach(k,v;symtab) assert(this.isNestedIn(v.scope_),text(v));
			foreach(k,v;rnsymtab) assert(this.isNestedIn(v.scope_),text(v));
		}else foreach(id;keys.changed) if(auto v=rnsymtab.get(id,null)){
			assert(this.isNestedIn(v.scope_),text(v));
			if(auto w=symtab.get(v.name.id,null)) assert(this.isNestedIn(w.scope_),text(w));
		}
		foreach(decl,ref dep;carryOverDependencies){
			if(!dependencies.tracked(decl))
				dependencies.set(decl,dep);
		}
		if(keys.all||allUsed) lastUses.merge(isLoop,this,scopes);
		else{
			Q!(size_t,Declaration)[] ordered;
			SetX!Declaration seen;
			void consider(Id id){
				size_t pos;
				auto d=rnsymtab.get(id,null);
				if(!d||d in seen||!rnsymtab.tryGetPosition(id,pos)) return;
				seen.insert(d);
				ordered~=q(pos,d);
			}
			foreach(id;keys.changed) consider(id);
			foreach(d;used) consider(d.getId);
			sort!"a[0]<b[0]"(ordered);
			lastUses.merge(isLoop,this,scopes,ordered.map!(x=>x[1]).array,false);
		}
		// TODO: needed?
		substituteAllConsumed();
		consumedLogged=null;
		if(keys.all||!leftLogged) declProps.retireAll=true;
		else if(declProps.tracked) foreach(id;keys.changed~changedHere) if(auto o=oldTable.get(id,null)) if(rnsymtab.get(id,null) !is o) leftTable~=o; // (see `afterStatement`)
		foreach(w;jointWitnesses){
			import ast.semantic_:varDeclSemantic;
			varDeclSemantic(w,this);
			static if(language==silq) if(!w.isSemError()&&!dependencyTracked(w)) addDefaultDependency(w); // (as in `ast.semantic_.declareWitness`)
		}
		return errors;
	}
	private MapSX!(Id,Expression) mergeWitnesses(NestedScope[] scopes,MergeKeys keys,scope bool delegate(Expression) packs,scope Expression delegate(Expression) visibleType,scope Expression delegate(Expression) unfold,scope bool delegate(Id) eager,out VarDecl[] witnesses){ // (the members of the joined union of the types of the merged variables that mention the locals of the branches, for its witnesses, `const` locals of this scope: the values of the witnesses in each branch are its `mergeWitnesses`; not for the variables that are merged before the others, see `eagerIds`; also the lengths of vectors that differ between the branches, see `vectors`)
		import ast.semantic_:typeForDecl,witnessName,witnessUse,temporaryIdentifier,sanitize;
		MapSX!(Id,Expression) r;
		bool local(Expression t){ // (mentions a local of a branch)
			foreach(id;t.freeIdentifiers) if(id.meaning&&id.meaning.scope_&&scopes.any!(sc=>id.meaning.scope_.isNestedIn(sc))) return true;
			return false;
		}
		static bool lengthsDiffer(Expression a,Expression b){ // (vectors at the same position whose lengths differ, which the join makes an array, e.g., `!𝔹^2` and `!𝔹^3`, also inside vectors and tuples)
			auto va=cast(VectorTy)a,vb=cast(VectorTy)b;
			if(va&&vb) return va.num!=vb.num||lengthsDiffer(va.next,vb.next);
			auto ta=a.isTupleTy(),tb=b.isTupleTy();
			return ta&&tb&&ta.length==tb.length&&componentPairs(ta,tb).any!(pair=>lengthsDiffer(pair.a,pair.b));
		}
		bool inLet=false; // (as before in `let` expressions, as their copies, e.g., in the types that mention their values, do not keep the witnesses of their merges consistent)
		for(Scope s=this;s&&!cast(FunctionScope)s;s=cast(NestedScope)s?(cast(NestedScope)s).parent:null)
			if(auto bs=cast(BlockScope)s) if(bs.isLetBody){ inLet=true; break; }
		Id[] names,others; // (the variables whose types mention the locals of the branches, and the others whose types have vectors whose lengths differ between the branches)
		keys.forEach(scopes[0].rnsymtab.dup,(Declaration d0){
			auto id=d0.getId;
			if(eager(id)) return;
			bool mentions=false;
			Expression[] ts;
			foreach(sc;scopes){
				auto d=sc.rnsymtab.get(id,null);
				if(!d||cast(DeadDecl)d||d.isSemError()||!typeForDecl(d)) return;
				mentions|=packs(typeForDecl(d));
				ts~=unfold(typeForDecl(d));
			}
			if(mentions) names~=id;
			else if(!inLet&&ts.length==2&&ts.all!(t=>t&&!local(t))&&lengthsDiffer(ts[0],ts[1])) others~=id;
		});
		names.sort!((a,b)=>a.str<b.str); // (the same order in every analysis of the conditional, e.g., in the copies of a loop body, where the order of the symbol table can differ: they reuse the witnesses of the first of their merged variables, see `givenName`)
		if(auto bs0=cast(BlockScope)scopes[0]){ // (first the variables for which the analysis that this one is a copy of declares the witnesses, also where the copy renames others, e.g., in the main loop of a sliced loop, see `ast.looplowering.sliceLoop`: the others reuse those witnesses, see `givenName`)
			auto gv=bs0.mergeWitnessVars;
			if(gv.length){
				size_t rank(Id v){ auto k=gv.countUntil(v); return k<0?gv.length:k; }
				names.sort!((a,b)=>rank(a)<rank(b)||rank(a)==rank(b)&&a.str<b.str);
			}
		}
		others.sort!((a,b)=>a.str<b.str);
		Expression[] branchTypes; // (of the tuple of the types of `names`)
		Expression joined=null;
		Expression[][] layerValues; // (of the witnesses of the layers of the union in each branch)
		bool joinNames(){
			Expression combined(NestedScope sc){
				auto types=names.map!(id=>unfold(typeForDecl(sc.rnsymtab.get(id,null)))).array;
				return types.length==1?types[0]:tupleTy(types);
			}
			foreach(i,sc;scopes){
				auto t=combined(sc),p=visibleType(t);
				if(!p) return false;
				branchTypes~=t;
				joined=i?joinTypes(joined,p):p;
				if(!joined) return false;
			}
			if(!cast(UnionTy)joined) if(auto jt=names.length==1?null:joined.isTupleTy()){
				if(jt.length!=names.length) return false;
				foreach(j;0..jt.length) if(cast(UnionTy)jt[j]) return false;
			}
			if(local(joined)) return false;
			joined=sanitize(joined,this); // (the facts of a branch do not hold for the witnesses in the others, e.g., `m=0` for `n+2·m+2·k` and `n+2·m`, where the witness for `k` is `0` in the other branch, not `m`)
			foreach(i,sc;scopes){
				Expression[] ws;
				for(Expression cur=joined;cast(UnionTy)cur;){
					UnionTy u;
					auto w=unionWitness(branchTypes[i],cast(UnionTy)cur,u);
					if(!w) return false;
					ws~=w;
					cur=u.name?u.cod.substitute(u.name,w):u.cod;
				}
				layerValues~=ws;
			}
			return true;
		}
		if(names.length&&!joinNames()){ names=null; branchTypes=null; joined=null; layerValues=null; } // (merged as the others, without the partial results of `joinNames`)
		Expression[] otherTypes; // (the joins of the types of `others`)
		Expression[][] otherBranchTypes;
		foreach(id;others){
			Expression jt=null;
			Expression[] ts;
			foreach(i,sc;scopes){
				ts~=unfold(typeForDecl(sc.rnsymtab.get(id,null)));
				jt=i?joinTypes(jt,ts[i]):ts[i];
				if(!jt) break;
			}
			otherTypes~=jt;
			otherBranchTypes~=ts;
		}
		if(!names.length&&!otherTypes.any!(t=>!!t)) return r;
		auto loc=scopes[0].rnsymtab.get(names.length?names[0]:others[0],null).loc;
		VarDecl[] decls;
		auto values=new Expression[][](scopes.length); // (of the witnesses in each branch)
		auto given=(cast(BlockScope)scopes[0]).mergeWitnessNames,givenVars=(cast(BlockScope)scopes[0]).mergeWitnessVars;
		Id[] declVars; // (the merged variable of each witness: the one that is an array, or `Id.init` for the layers of a union)
		auto used=new bool[](given.length);
		Id givenName(ref Id[] vars){ // (`vars`: the merged variables whose types mention the witness, then only the one of the result; the witness of the same variable in the analysis that this one is a copy of, also where the copy merges other variables, e.g., the copies of a loop body that start from more precise types, see `ast.semantic_.openedAsArray`)
			if(givenVars.length!=given.length) return decls.length<given.length?given[decls.length]:Id.init;
			foreach(k,v;givenVars) if(!used[k]&&(vars.canFind(v)||!vars.length&&v==Id.init)){
				used[k]=true;
				vars=[v];
				return given[k];
			}
			return Id.init;
		}
		VarDecl declare(Id name,Expression dom,Id[] vars,Expression[] ws){ // (with the values `ws` in the branches)
			auto g=givenName(vars);
			auto vd=mk!VarDecl(loc,temporaryIdentifier(g!=Id.init?g:witnessName(name),loc));
			vd.setTemporary(true);
			vd.vtype=dom;
			vd.isConst_=true;
			vd.mergeWitness=true;
			decls~=vd;
			declVars~=vars.length?vars[0]:Id.init;
			foreach(i,w;ws) values[i]~=w;
			return vd;
		}
		VarDecl sameWitness(Expression dom,Expression[] ws){ // (an earlier witness whose values the type system considers equal to `ws` in every branch, e.g., for the lengths `n` and `m` after `n:=2; m:=2;` in one branch and `3` and `3` in the other)
			foreach(k,d;decls) if(isEqual(d.vtype,dom,null)&&iota(ws.length).all!(i=>isEqual(values[i][k],ws[i],null))) return d;
			return null;
		}
		Id varName(Id id){
			if(id==Id.init) return id;
			auto d=scopes[0].rnsymtab.get(id,null);
			return d&&d.name?d.name.id:id;
		}
		Id[] layerVars(UnionTy ut){ // (the merged variables whose types mention the bound variable of the layer)
			if(names.length==1) return [varName(names[0])];
			Expression t=ut.cod;
			while(auto u=cast(UnionTy)t) t=u.cod;
			Id[] r;
			if(auto tt=t.isTupleTy()) if(tt.length==names.length) foreach(j;0..tt.length) if(ut.name&&tt[j].freeIdentifiers.any!(id=>id.id==ut.name)) r~=varName(names[j]);
			return r;
		}
		Expression type=joined; // (with the witnesses of its layers)
		for(size_t l=0;cast(UnionTy)type;l++){
			auto ut=cast(UnionTy)type;
			if(layerValues.any!(ws=>ws.length<=l)) return r;
			auto ws=layerValues.map!(ws=>ws[l]).array;
			auto vd=inLet?null:sameWitness(ut.dom,ws);
			if(!vd) vd=declare(ut.name,ut.dom,layerVars(ut),ws);
			type=ut.name?ut.cod.substitute(ut.name,witnessUse(vd,this)).eval():ut.cod;
		}
		if(names.length>1){
			auto tt=type.isTupleTy();
			if(!tt||tt.length!=names.length) return r;
		}
		Expression[][] positions; // (the values in each branch of the lengths of the arrays of the joined types where each branch has a vector)
		size_t[] weights; // (2 for an array inside a vector or an array, whose witness is the length of each element)
		bool[] firm; // (the arrays that are the types of variables that mention locals of the branches, or the components of the tuple of their types, which have witnesses also where they are the only ones)
		Id[] posVars;
		VarDecl[] chosen; // (the witness of each array, or `null`)
		bool rebuild=false;
		size_t cur=0;
		Expression vectors(Expression t,Expression[] bts,Id var,bool top,bool many){ // (the arrays of `t` where each branch has a vector, whose lengths can be witnesses, as an array is a value of `⋃[n:!ℕ]. τ^n`, see `ast.semantic_.declareWitnesses`: those that relate several lengths, e.g., `(!𝔹^n₍k₎)^2` for `!𝔹[]^2` after `(!𝔹^2)^2` in one branch and `(!𝔹^3)^2` in the other; also inside vectors and tuples)
			if(auto at=cast(ArrayTy)t){
				auto vts=bts.map!(bt=>cast(VectorTy)bt).array;
				if(vts.any!(vt=>!vt)) return t;
				auto k=cur++;
				if(!rebuild){
					positions~=vts.map!(vt=>vt.num).array;
					weights~=many?2:1;
					firm~=top;
					posVars~=var;
				}
				auto next=vectors(at.next,vts.map!(vt=>vt.next).array,var,false,true);
				if(rebuild&&chosen[k]) return vectorTy(next,witnessUse(chosen[k],this).eval());
				return next is at.next?t:arrayTy(next);
			}
			if(auto vt=cast(VectorTy)t){
				auto vts=bts.map!(bt=>cast(VectorTy)bt).array;
				if(vts.all!(x=>!!x)){
					auto len=vt.num.asIntegerConstant();
					auto next=vectors(vt.next,vts.map!(x=>x.next).array,var,false,many||!len||len.get()>1);
					return next is vt.next?t:vectorTy(next,vt.num);
				}
			}
			if(auto tt=t.isTupleTy()){
				auto tts=bts.map!(bt=>bt.isTupleTy()).array;
				if(tts.any!(x=>!x||x.length!=tt.length)) return t;
				auto types=iota(tt.length).map!(j=>vectors(tt[j],tts.map!(x=>x[j]).array,var,false,many)).array;
				return iota(tt.length).all!(j=>types[j] is tt[j])?t:tupleTy(types);
			}
			return t;
		}
		Expression namesType(){
			auto top=!cast(UnionTy)joined;
			if(names.length==1) return vectors(type,branchTypes,names[0],top,false);
			auto tt=type.isTupleTy();
			auto types=iota(tt.length).map!(j=>vectors(tt[j],branchTypes.map!(bt=>bt.isTupleTy()[j]).array,names[j],top,false)).array;
			return iota(tt.length).all!(j=>types[j] is tt[j])?type:tupleTy(types);
		}
		if(names.length>1&&branchTypes.any!(bt=>!bt.isTupleTy()||bt.isTupleTy().length!=names.length)) return r;
		void witnessArrays(){
			cur=0;
			if(names.length) type=namesType();
			foreach(k,id;others) if(otherTypes[k]){
				auto t=vectors(otherTypes[k],otherBranchTypes[k],id,false,false);
				if(t !is otherTypes[k]) r[id]=t;
			}
		}
		auto original=type;
		witnessArrays();
		auto leaders=iota(positions.length).array;
		chosen=new VarDecl[](positions.length);
		foreach(p;0..positions.length){
			chosen[p]=inLet?null:sameWitness(ℕt(true),positions[p]);
			if(!chosen[p]&&!inLet) foreach(q;0..p) if(!chosen[q]&&leaders[q]==q&&iota(scopes.length).all!(i=>isEqual(positions[q][i],positions[p][i],null))){ leaders[p]=q; break; }
		}
		auto weight=new size_t[](positions.length);
		auto isFirm=new bool[](positions.length);
		foreach(p;0..positions.length) if(!chosen[p]){ weight[leaders[p]]+=weights[p]; isFirm[leaders[p]]|=firm[p]; }
		foreach(p;0..positions.length) if(!chosen[p]&&(!inLet&&weight[leaders[p]]>1||isFirm[leaders[p]])) // (a witness of only one length is not more precise than the array)
			chosen[p]=leaders[p]==p?declare(Id.s!"n",ℕt(true),iota(p,positions.length).filter!(q=>leaders[q]==p).map!(q=>varName(posVars[q])).array,positions[p]):chosen[leaders[p]];
		if(!decls.length) return r;
		rebuild=true;
		type=original;
		witnessArrays();
		if(names.length&&(layerValues.any!(ws=>ws.length)||type !is original)){
			auto tt=names.length==1?null:type.isTupleTy();
			foreach(i,id;names) r[id]=tt?tt[i]:type;
		}
		foreach(i,sc;scopes){
			(cast(BlockScope)sc).mergeWitnesses=iota(decls.length).map!(k=>q(decls[k],values[i][k])).array;
			(cast(BlockScope)sc).mergeWitnessOf=declVars;
		}
		witnesses=decls;
		return r;
	}
	private Id[] deadMergeIds(MergeKeys keys,NestedScope[] scopes,ref MapSX!(Id,DeadMerge) deadMerges){ // (the dead entries that no nested scope changed, but whose names merged dead entries have: their merges are not trivial, see `MergeKeys`)
		SetX!Id names;
		foreach(name,_;deadMerges) names.insert(name);
		foreach(id;keys.changed) foreach(sc;scopes) if(auto d=cast(DeadDecl)sc.rnsymtab.get(id,null)) names.insert(d.name.id);
		Id[] r;
		foreach(name;names){
			if(keys.has(name)) continue;
			auto dd=cast(DeadDecl)scopes[0].rnsymtab.get(name,null);
			if(!dd) continue;
			if(rnsymtab.get(name,null) is dd) symtabRemove(dd); // (as the loop over the merged entries does)
			r~=name;
		}
		return r;
	}

	final Declaration addVariable(Declaration decl,Expression type,bool isFirstDef=false)in{
		assert(decl&&!cast(DeadDecl)decl);
	}do{
		auto id=mk!Identifier(decl.name.loc,decl.name.id);
		auto var=mk!VarDecl(decl.loc,id);
		if(decl.rename){
			var.rename=new Identifier(decl.rename.id);
			var.rename.loc=decl.rename.loc;
		}
		if(auto d=symtabLookup(var.rename,true,null)){
			bool ok;
			if(isFirstDef) ok=tryPrepareRedefine(d,var);
			else ok=tryPrepareRedefine(var,d);
			if(!ok) return null;
		}
		symtabInsert(var);
		var.vtype=type;
		var.scope_=this;
		var.isConst_=isConstLocal(decl); // (splits and merges of `const` local variables; not of `const` parameters)
		if(auto vd=cast(VarDecl)decl) var.setTemporary(vd.isTemporary);
		import ast.semantic_:varDeclSemantic;
		varDeclSemantic(var,this);
		return var;
	}

	Annotation restriction(ref FunctionDef reason){
		return Annotation.none;
	}
	/// innermost construct that imposes a restriction of at least `annotation` (for diagnostics)
	RestrictionCause restrictionCause(Annotation annotation){
		return RestrictionCause.init;
	}

	private bool insertCapture(Identifier id,Declaration meaning,Scope outermost,bool consumedClassical=false){
		if(!meaning) return false;
		if(!meaning.isLinear()&&!id.byRef&&!consumedClassical) return true;
		auto type=id.typeFromMeaning(meaning);
		if(!type) return false;
		return insertCaptureImpl(id,meaning,type,outermost);
	}

	protected bool insertCaptureImpl(Identifier id,Declaration meaning,Expression type,Scope outermost){ return true; }

	protected void captureTypeDependencyImpl(Identifier id,Declaration meaning,Scope origin){}
	protected void captureTypeCapturersImpl(Expression type){}
	final void captureTypeDependencies(Expression type){ // (e.g., the type of a `typeof` operand, whose uses of outer variables do not capture)
		Scope[] capturing;
		foreach(free;type.freeVars){
			auto meaning=free.meaning;
			if(!meaning||!meaning.scope_||meaning.isToplevelDeclaration()||!isNestedIn(meaning.scope_)) continue;
			Scope[] chain;
			for(Scope s=this;s&&s !is meaning.scope_;s=s.parentScope()) chain~=s;
			foreach_reverse(s;chain) s.captureTypeDependencyImpl(free,meaning,this);
			foreach(s;chain) if(!capturing.canFind(s)) capturing~=s;
		}
		foreach(s;capturing) s.captureTypeCapturersImpl(type);
	}

	abstract FunctionDef getFunction();
	abstract DatDecl getDatDecl();
	final int all(T)(int delegate(T) dg){
		foreach(_,v;rnsymtab){
			auto t=cast(T)v;
			if(!t) continue;
			if(auto r=dg(t)) return r;
		}
		return 0;
	}

	static if(language==silq)
	void nameIndex(Expression index,Id name,Expression original=null,Expression[] checks=null,bool inDefinition=false){ // semantic checks that those do not alias
		import ast.semantic_:getIdFromComponent;
		auto id=getIdFromComponent(index);
		assert(id&&id.meaning);
		updateDeclProps(id.meaning).nameIndex(index,name,original,checks,inDefinition);
		declProps.noteReplaced(id.meaning);
	}
	static if(language==silq)
	void reregisterComponentReplacement(Expression write,Id name,Expression read){
		import ast.semantic_:getIdFromComponent;
		auto id=getIdFromComponent(write);
		assert(id&&id.meaning);
		updateDeclProps(id.meaning).componentReplacements~=DeclProp.ComponentReplacement(write,name,read);
		declProps.noteReplaced(id.meaning);
	}
	static if(language==silq)
	void blockConvertedAggregate(Declaration decl,IndexExp convertedWrite,Id name){
		updateDeclProps(decl).componentReplacements~=DeclProp.ComponentReplacement(null,name,null,null,convertedWrite);
		declProps.noteReplaced(decl);
	}

	struct ScopeState{
		Dependency loopEntryDependency(Id id){ // (of the variable at loop entry)
			auto decl=rnsymtab.get(id,null);
			return decl?dependencyOf(decl):Dependency(true);
		}
		bool loopEntryCanForget(Id id){ // whether the variable was forgettable at loop entry
			auto decl=rnsymtab.get(id,null);
			if(!decl) return false;
			return dependencies.canForget(decl);
		}
		bool opEquals(ref ScopeState rhs){
			if(!dependencies.matches(rhs.dependencies))
				return false;
			import ast.semantic_: typeForDecl;
			bool checkDecl(Declaration decl,Declaration rdecl){
				if(!rdecl) return false;
				import ast.semantic_: typeForDecl;
				if(typeForDecl(decl)!=typeForDecl(rdecl))
					return false;
				return true;
			}
			bool compareTables(SymbolTable symtab,SymbolTable rsymtab){ // (the entries that the tables share are equal)
				bool equal=true;
				symtab.eachDifference(rsymtab,(Id name){
					if(!equal) return;
					auto decl=symtab.get(name,null),rdecl=rsymtab.get(name,null);
					if(rdecl&&!cast(DeadDecl)rdecl&&name !in symtab) equal=false;
					else if(decl&&!cast(DeadDecl)decl&&!checkDecl(decl,rdecl)) equal=false;
				});
				return equal;
			}
			if(!compareTables(symtab,rhs.symtab))
				return false;
			if(!compareTables(rnsymtab,rhs.rnsymtab))
				return false;
			return true;
		}
		string toString(){
			string r;
			r~=text("dependencies: ",dependencies,"\n");
			import ast.semantic_: typeForDecl;
			import std.array: join;
			r~=text("{",symtab.values.map!text.join(", "),"}");
			return r;
		}
		private Identifier isConst(Declaration decl)in{
			assert(restoreable);
		}do{
			if(auto dprop=declProps.tryGet(decl))
				if(dprop.constBlock.length)
					return dprop.constBlock[$-1];
			return null;
		}
		private bool isNonConstDecl(Declaration decl){ // TODO: get rid of code duplication?
			if(!decl) return false;
			import ast.semantic_:typeConstBlocked,typeConstBlockedInState;
			if(!decl||decl.isConst||(rnsymtab.get(decl.getId,null) is decl?typeConstBlockedInState(decl,rnsymtab):typeConstBlocked(decl,rnsymtab))||isConst(decl))
				return false;
			return true;
		}
		Q!(Id,Declaration,Expression,bool)[][2] loopParams(NestedScope loopScope, scope MapX!(Declaration,Declaration)* mustBeConstFromDummies=null, bool separateConstParams=true, scope SetX!Declaration* accessedDecls=null, scope SetX!Id* namesInLoop=null, scope SetX!Id* unchangedConst=null, scope SetX!Id* consumedAfter=null, scope SetX!Id* freed=null, scope Declaration[]* forgetBefore=null, NestedScope exitScope=null)in{
			assert(!!loopScope);
		}do{ // (name,decl,type,mayChange)
			typeof(return) r;
			SetX!Id mustBeConst;
			if(mustBeConstFromDummies)
				foreach(v;(*mustBeConstFromDummies).byValue)
					mustBeConst.insert(v.getId);
			import ast.semantic_: typeForDecl;
			Expression typeCopy(Expression type){ // (a free identifier whose name denotes another declaration at the loop keeps its meaning, e.g., the generic parameter `n` in the type of `x` after `n:=3`, which the lowered loop then captures)
				SetX!Identifier free; // (not those that the type binds, e.g., `r` in `𝔹^(let { r:=dup(n); } in r)`)
				foreach(id;type.freeIdentifiers) free.insert(id);
				Expression.CopyArgs cargs;
				cargs.mapExp=(Expression e,ref Expression.CopyArgs args){
					auto id=cast(Identifier)e;
					if(!id||id !in free||!id.meaning||!id.meaning.name||id.meaning.isToplevelDeclaration()) return null;
					auto probe=mk!Identifier(id.loc,id.meaning.name.id);
					auto cur=loopScope.lookup(probe,false,true,Lookup.probing,null);
					if(!cur||cur.canonicalSource is id.meaning.canonicalSource) return null;
					Expression.CopyArgs keep={preserveMeanings:true};
					return id.copy(keep);
				};
				return type.copy(cargs);
			}
			Scope letScope=null; // (variables declared outside of a `let` expression are captured, such that its lowering does not depend on where it is analyzed)
			for(Scope s=loopScope;s&&!cast(FunctionScope)s;s=cast(NestedScope)s?(cast(NestedScope)s).parent:null)
				if(auto bs=cast(BlockScope)s) if(bs.isLetBody){ letScope=bs; break; }
			SetX!Declaration inTypes; // (types of parameters cannot depend on other parameters)
			if(separateConstParams) foreach(id,decl;rnsymtab)
				if(auto type=typeForDecl(decl)){
					foreach(tid;type.freeIdentifiers) if(tid.meaning) inTypes.insert(tid.meaning.canonicalSource);
					static if(language==silq){ // (nor on the variables that the values of type variables mention, e.g., `n` for `x:t` after `t:=𝔹^n`, or for `t` itself, see `unfoldTypeVariables`)
						import ast.semantic_: typeVariableDependency;
						foreach(e;only(unfoldTypeVariables(type),typeVariableDependency(decl)))
							if(e) foreach(tid;e.freeIdentifiers) if(tid.meaning) inTypes.insert(tid.meaning.canonicalSource);
					}
				}
			foreach(id,decl;rnsymtab){
				auto type=typeForDecl(decl);
				if(!type) continue;
				// variables whose names do not occur in the loop cannot change in it (they may still be split into the
				// loop scope, e.g. by an early `return` that has to forget them); they are not loop parameters
				if(namesInLoop&&id !in *namesInLoop&&(!decl.name||decl.name.id !in *namesInLoop)) continue;
				bool splitIntoLoop=decl.splitInto.any!(d=>d.scope_ is loopScope); // (otherwise, it does not change in the loop)
				bool mayChange=splitIntoLoop&&(isNonConstDecl(decl)||decl.isLinear());
				if(!mayChange&&forgetBefore&&namesInLoop&&type.isClassical()&&!decl.isConst&&!isConst(decl)&&decl.typeConstBlocker is null&&rnsymtab.get(decl.getId,null) is decl&&splitIntoLoop&&!unchangedOnContinuingPaths(decl,loopScope,exitScope)){
					// (changed on paths that continue the loop, blocked by live variables that the loop and its continuation do not
					// mention, e.g., `x` in `x:=vector(n,…); for i in 0..2 { forget(n); n:=i; }`: they are forgotten before the loop,
					// as by the first change, which makes them unavailable after it)
					import ast.semantic_:liveTypeDependentsInState;
					auto deps=liveTypeDependentsInState(decl,rnsymtab);
					if(deps.length&&deps.all!((d){
						auto dtype=typeForDecl(d);
						return d.name&&d.name.id !in *namesInLoop&&dtype&&(dtype.isClassical()||dependencies.canForget(d));
					})){
						foreach(d;deps) if(!(*forgetBefore).canFind(d)) *forgetBefore~=d;
						mayChange=true;
					}else static if(language==silq) if(freed&&deps.length&&deps.all!((d){ auto dtype=typeForDecl(d); return dtype&&dtype.isClassical(); })){
						// (blocked by classical variables that the loop mentions, whose types decay before the change, e.g., `x` in
						// `x:=vector(n,…); do{ forget(n); … }while …;`, see `ast.semantic_.decayTypeMentions`: as for the variables that
						// the code after the loop consumes, the types of the parameters that mention it are weakened, see `lowerLoop`)
						r[1]~=q(id,decl,typeCopy(type),true);
						freed.insert(decl.name.id);
						continue;
					}
				}
				if(mayChange) mayChange=splitIntoLoop;
				if(!mayChange){
					if(consumedAfter&&decl.name&&decl.name.id in *consumedAfter&&type.isClassical()&&!decl.isConst&&(cast(VarDecl)decl||cast(Parameter)decl)&&!decl.isToplevelDeclaration()&&!isTypeTy(type)&&!cast(FunTy)type){
						// (consumed by the code after the loop, which becomes part of the function, e.g., `n` in `forget(x); forget(n);` with
						// `x:𝔹^n`: the types of the parameters that mention it are weakened, see `lowerLoop`)
						r[1]~=q(id,decl,typeCopy(type),true);
						if(freed) freed.insert(decl.name.id);
						continue;
					}
					if(!separateConstParams) continue;
					if(!accessedDecls||decl.canonicalSource !in *accessedDecls) continue; // not captured
					// (classical variables are passed as well: a function without captures is analyzed only once)
					if(type.isClassical()&&(!cast(VarDecl)decl&&!cast(Parameter)decl||decl.isToplevelDeclaration()||isTypeTy(type)||cast(FunTy)type||decl.canonicalSource in inTypes)) continue; // (const capture)
					static if(language==silq){
						import ast.semantic_: viewsArrayLength;
						if(viewsArrayLength(cast(Parameter)decl.canonicalSource)) continue; // (const capture: the uses in the loop view the length of the array, see `ast.semantic_.arrayLengthView`)
					}
					if(type.isClassical()&&letScope&&!(decl.canonicalSource.scope_&&decl.canonicalSource.scope_.isNestedIn(letScope))) continue; // (const capture)
					r[0]~=q(id,decl,typeCopy(type),false); // separate const parameter
					continue;
				}
				bool canForget=type.isClassical()||dependencies.tracked(decl)&&dependencies.canForget(decl); // (not a variable that the function captures only in the loop, after this state, e.g., `x` in `f:=(){ for i in 0..2 { x:=X(x); assert(false); } return x; };`, whose body does not continue the loop)
				bool isConstParamDecl=false;
				if(canForget&&!type.isClassical())
					isConstParamDecl=mustBeConstFromDummies?decl.getId in mustBeConst:true;
				if(canForget&&mayChange&&unchangedConst&&unchangedOnContinuingPaths(decl,loopScope,exitScope)){ // (also a classical variable, e.g., `s` in `if j>=10 { s+=1; assert(false); }`: the loop does not return it, which it could not do under a quantum `if`)
					isConstParamDecl=true;
					unchangedConst.insert(id);
				}
				r[isConstParamDecl?0:1]~=q(id,decl,typeCopy(type),mayChange);
			}
			bool dependsOnMoved(Declaration decl){ // (also through other variables, e.g., `v1` on `a` for `v0:=dup(a); v1:=dup(v0);`)
				SetX!Declaration seen;
				bool visit(Declaration x){
					if(x in seen||!dependencies.tracked(x)) return false;
					seen.insert(x);
					auto dep=dependencies.get(x);
					return dep.isTop?x is decl:dep.dependencies.any!(d=>r[1].any!(m=>m[1] is d)||visit(d));
				}
				return visit(decl);
			}
			if(unchangedConst) for(bool changed=true;changed;){ // (a variable that the call would forget after it, but whose dependency the call consumes, is consumed as well, e.g., `t` for `t:=!a; for i in 0..3{ c⊕=t; if i=k{ forget(t=!a); return (c,a); } }`)
				changed=false;
				foreach(i,ref v;r[0]){
					if(v[0] !in *unchangedConst||v[2].isClassical()||!dependsOnMoved(v[1])) continue;
					(*unchangedConst).remove(v[0]);
					r[1]~=v;
					r[0]=r[0][0..i]~r[0][i+1..$];
					changed=true;
					break;
				}
			}
			foreach(i;0..2) sort!"a[0].str<b[0].str"(r[i]);
			return r;
		}
		Expression typeOf(Id id){
			import ast.semantic_: typeForDecl;
			if(auto decl=rnsymtab.get(id,null)) return typeForDecl(decl);
			return null;
		}
		Expression typeOfName(Id name){
			import ast.semantic_: typeForDecl;
			foreach(_,decl;rnsymtab) if(!cast(DeadDecl)decl&&decl.name&&decl.name.id==name) return typeForDecl(decl);
			return null;
		}
		Declaration[] declarations(){
			Declaration[] r;
			foreach(_,decl;rnsymtab) if(!cast(DeadDecl)decl) r~=decl;
			return r;
		}
		Declaration entry(Id id,bool rnsym){ // (of the name or the renamed identifier `id`)
			return (rnsym?rnsymtab:symtab).get(id,null);
		}
		// (the order in which a call consumes the variables: a variable comes after the variables whose types mention it in this
		// state, and after the variables whose values depend on it, e.g., `a` after `v0` in `v0:=dup(a)`: the consumption of `a`
		// cancels the implicit `dup`s that keep `v0` for its later uses, which do not include its consumption by the call yet,
		// e.g., at `measure(v0)` in `t:=measure(v0); s:=g(v0); while true { if k { u:=measure(v0); return a; } }`, after which
		// `g(v0)` would have to recompute `v0` from `a`)
		Q!(Id,Declaration,Expression,bool)[] orderedForConsumption(Q!(Id,Declaration,Expression,bool)[] params){
			import ast.semantic_: typeForDecl;
			bool comesBefore(Q!(Id,Declaration,Expression,bool) p,Q!(Id,Declaration,Expression,bool) q){
				auto decl=rnsymtab.get(p[0],null);
				auto type=decl?typeForDecl(decl):null;
				if(type&&type.freeIdentifiers.any!(id=>id.meaning&&id.meaning.getId==q[0])) return true;
				static if(language==silq) if(decl){ // (also through other values, e.g., `a` for `v1` in `v0:=dup(a); v1:=dup(v0);`)
					SetX!Declaration seen;
					Declaration[] todo=[decl];
					while(todo.length){
						auto d=todo[$-1];
						todo=todo[0..$-1];
						if(d in seen||!dependencies.tracked(d)) continue;
						seen.insert(d);
						auto dep=dependencies.get(d);
						if(dep.isTop) continue;
						foreach(x;dep.dependencies){
							if(x.getId==q[0]) return true;
							todo~=x;
						}
					}
				}
				return false;
			}
			typeof(params) ordered,rest=params;
			while(rest.length){
				auto i=rest.countUntil!(p=>!rest.any!(q=>q[0]!=p[0]&&comesBefore(q,p)));
				if(i<0) i=0;
				ordered~=rest[i];
				rest=rest[0..i]~rest[i+1..$];
			}
			return ordered;
		}
		static bool unchangedOnContinuingPaths(Declaration decl,NestedScope loopScope,NestedScope exitScope){
			Declaration split=null;
			foreach(d;decl.splitInto) if(d.scope_ is loopScope) split=d;
			if(!split) return false;
			if(loopScope.diverges){ // (no path continues the loop, e.g., the reset of a `do`-`while` loop returns: its exit follows the body)
				if(!exitScope) return true;
				auto atExit=exitScope.rnsymtab.get(split.getId,null);
				return atExit&&atExit.isDerivedFrom(split);
			}
			auto current=loopScope.rnsymtab.get(split.getId,null);
			return current&&current.isDerivedFrom(split);
		}
		Dependency dependencyOf(Declaration decl){
			if(!dependencies.tracked(decl)){
				if(auto p=cast(Parameter)decl) if(p.isConst) return getDefaultDependency(p); // (of an enclosing function, which a closure captures: it stays available, although a merge removes its entry, as it is not in the tables of the closure, e.g., `b` in `λ(q:𝔹){ t:=dup(b); for i in 0..n{ q:=H(q); t:=X(t); } return q; }`)
				return Dependency(true);
			}
			return dependencies.get(decl).dup;
		}
	private:
		Dependencies dependencies;
		DeclProps declProps;
		Declaration[] toRemove;
		TrackedTemporary[] trackedTemporaries;
		SymbolTable symtab;
		SymbolTable rnsymtab;
		MapX!(Declaration,LastUse) lastUses;
		size_t numCapturedDecls; // (their declarations change when they are split, see `DeclProp.replaceDecl`)
		bool restoreable=false;
		size_t numMergedNestedScopes;
		size_t numLastUses;
		size_t numMovedCaptures;
		SetX!Declaration consumedBefore; // (in the tables, although their last uses before the snapshot consume them: the splits that a `return` hides and inserts again, see `close`)
		bool returnDropped; // (see `Scope.returnDropped`)
		size_t numFacts; // (see `BlockScope.facts`)
	}
	ScopeState getStateSnapshot(bool restoreable=false){
		SymbolTable nsymtab=symtab.dup;
		SymbolTable nrnsymtab=rnsymtab.dup;
		MapX!(Declaration,LastUse) nlastUses;
		DeclProps declProps;
		TrackedTemporary[] trackedTemporaries;
		size_t numCapturedDecls;
		size_t numMovedCaptures;
		SetX!Declaration consumedBefore;
		if(restoreable){
			declProps=saveDeclProps();
			trackedTemporaries=trackedTemporaries.map!(x=>x.dup).array;
			nlastUses=lastUses.getSnapshot(this);
			foreach(d,lu;nlastUses) if(lu&&lu.isConsumption()) consumedBefore.insert(d);
		}
		if(auto fd=getFunction()){ // (also of a snapshot that is not restored: `updateStateSnapshot` adds the captures since then)
			numCapturedDecls=fd.capturedDecls.length;
			numMovedCaptures=fd.movedCaptures.length;
		}
		auto r=ScopeState(dependencies.dup,declProps,toRemove,trackedTemporaries,nsymtab,nrnsymtab,nlastUses,numCapturedDecls,restoreable);
		r.consumedBefore=consumedBefore;
		r.numMergedNestedScopes=mergedNestedScopes.length;
		r.numLastUses=lastUses.numAdded;
		r.numMovedCaptures=numMovedCaptures;
		r.returnDropped=returnDropped;
		if(auto bs=cast(BlockScope)this) r.numFacts=bs.facts.length;
		return r;
	}
	Declaration getSplit(Declaration decl,bool clearSplitInto=false){
		if(decl.scope_ is this){
			if(clearSplitInto)
				resetSplits(decl);
			return decl;
		}
		if(decl.splitInto.length==0)
			return decl;
		foreach(ndecl;decl.splitInto){
			if(this.isNestedIn(ndecl.scope_))
				return getSplit(ndecl,clearSplitInto);
		}
		return decl;
	}

	void updateStateSnapshot(ref ScopeState state){
		if(auto fd=getFunction()){
			assert(state.numCapturedDecls<=fd.capturedDecls.length);
			assert(state.numMovedCaptures<=fd.movedCaptures.length);
			void provide(Declaration decl){
				if(decl.getId !in state.rnsymtab||cast(DeadDecl)state.rnsymtab[decl.getId]){
					if(decl.name.id !in state.symtab||cast(DeadDecl)state.symtab[decl.name.id])
						state.symtab[decl.name.id]=decl;
					state.rnsymtab[decl.getId]=decl;
					auto tracked=trackingDecl(decl);
					if(tracked !is decl&&!state.dependencies.tracked(decl)){
						if(state.dependencies.tracked(tracked)) state.dependencies.replace(tracked,decl);
						else if(state.dependencies.mentioning(tracked).length){ // (values depend on it, but it has no entry, e.g., as a merge removed it: it is not in the tables of the function, see `merge`)
							state.dependencies.replaceInDependencies(tracked,decl);
							state.dependencies.set(decl,getDefaultDependency(decl));
						}
					}
				}
			}
			foreach(decl;fd.capturedDecls[state.numCapturedDecls..$])
				if(fd.isConsumedCapture(decl)) provide(decl);
			foreach(decl;fd.movedCaptures[state.numMovedCaptures..$]) // (also a capture from before the snapshot)
				provide(decl);
			state.numCapturedDecls=fd.capturedDecls.length;
			state.numMovedCaptures=fd.movedCaptures.length;
		}
		void splitSymtab(ref SymbolTable symtab,ref SymbolTable current,bool replace){ // (only the entries that differ from those of the table of this scope can be stale: a split into this scope replaces the entry there)
			Q!(size_t,Id)[] ids;
			symtab.eachDifference(current,(Id id){
				size_t pos;
				if(symtab.tryGetPosition(id,pos)) ids~=q(pos,id);
			});
			sort!"a[0]<b[0]"(ids);
			foreach(i,e;ids){
				if(i&&ids[i-1][1]==e[1]) continue;
				auto decl=symtab[e[1]];
				auto splt=getSplit(decl);
				if(splt is decl) continue;
				if(replace){
					if(state.dependencies.tracked(decl))
						state.dependencies.replace(decl,splt);
					state.declProps.replaceDecl(decl,splt);
					if(auto lu=state.lastUses.get(decl,null)){ // (e.g., forgotten on entry)
						state.lastUses.remove(decl);
						state.lastUses[splt]=lu;
					}
				}
				symtab[e[1]]=splt;
			}
		}
		splitSymtab(state.rnsymtab,rnsymtab,true);
		splitSymtab(state.symtab,symtab,false);
	}

	Declaration updateDecl(Declaration decl){
		auto split=getSplit(decl,true);
		if(decl !is split)
			replaceDecl(decl,split);
		return split;
	}

	static if(language==silq) private static bool forgottenBeforeEarlyReturn(Declaration decl){
		for(auto d=decl.splitFrom;d;d=d.splitFrom)
			if(d.forgottenBeforeEarlyReturn) return true;
		return false;
	}
	static if(language==silq) private bool consumedOutside(Declaration decl){ // (in an enclosing scope, which is not restored)
		if(!decl.scope_||decl.scope_ is this||decl.scope_.rnsymtab.get(decl.getId,null) is decl) return false;
		auto lu=lastUses.here(decl);
		return lu&&lu.isConsumption();
	}
	void restoreStateSnapshot(ref ScopeState state,bool forWithTransTrial=false)in{
		assert(state.restoreable);
	}do{
		lastUses.createDeferred();
		logSinceNesting=sinceMergeLogged=false; // (see `MergeKeys`)
		rnsymtab.stopLog();
		updateStateSnapshot(state);
		dependencies=state.dependencies;
		returnDropped=state.returnDropped; // (e.g., set by the code after a loop that does not exit normally, which is analyzed before the lowered loop, see `ast.looplowering.restoreBeforeLoop`)
		if(auto bs=cast(BlockScope)this) if(bs.facts.length>state.numFacts) bs.facts=bs.facts[0..state.numFacts]; // (established after the snapshot)
		resetDeclProps(state.declProps);
		toRemove=state.toRemove;
		symtab.clear();
		foreach(_,decl;state.symtab){
			if(auto lu=state.lastUses.get(decl,null))
				if(lu.isConsumption()&&!forWithTransTrial&&decl !in state.consumedBefore) // (consumed after the snapshot was taken)
					continue;
			static if(language==silq) if(!forWithTransTrial&&consumedOutside(decl)) continue;
			symtab[decl.name.id]=updateDecl(decl);
		}
		rnsymtab.clear();
		foreach(_,decl;state.rnsymtab){
			if(auto lu=state.lastUses.get(decl,null)){
				if(lu.isConsumption()&&!forWithTransTrial&&decl !in state.consumedBefore){
					if(!toRemove.canFind(lu.decl)){ // TODO: make more efficient
						toRemove~=lu.decl;
						if(dependencyTracked(lu.decl)) pushDependencies(lu.decl,true); // (consumed after the snapshot was taken)
					}
					recordConsumption(lu.decl,lu.use);
					continue;
				}
			}
			static if(language==silq) if(!forWithTransTrial){
				if(auto lu=lastUses.here(decl)){
					if(lu.isConsumption()&&(forgottenBeforeEarlyReturn(decl)||consumedOutside(decl))){
						if(!toRemove.canFind(lu.decl)){
							toRemove~=lu.decl;
							if(dependencyTracked(lu.decl)) pushDependencies(lu.decl,true);
						}
						recordConsumption(lu.decl,lu.use);
						continue;
					}
				}
			}
			rnsymtab[decl.getId]=updateDecl(decl);
		}
		foreach(_,decl;rnsymtab) consumedDepLog.remove(decl); // (logged after the snapshot, e.g., the version before a loop that the merge of the loop replaced)
		resetTypeMentioning();
		lastUses.restoreSnapshot(state.lastUses,state.numLastUses,this);
		foreach(scopes;mergedNestedScopes[state.numMergedNestedScopes..$])
			foreach(sc;scopes) sc.lastUses.discarded=true;
		state=ScopeState.init;
	}
	void fixLoopSplitMergeGraph( // skip subgraph generated during fixed-point iteration
		BlockScope loopScope,   // scope for non-zero-iterations path
		BlockScope forgetScope, // scope for zero-iterations path
		ref ScopeState origStateSnapshot, // declarations before loop
		ref ScopeState prevStateSnapshot, // declarations before last fixed-point iteration
	)in{
		assert(!!loopScope);
		assert(!!forgetScope); // TODO: repeat ... until loop?
		assert(loopScope.parent is this);
		assert(forgetScope.parent is this);
	}do{
		Declaration adaptOuter(Declaration decl){
			return getSplit(decl);
		}
		foreach(ref outer;loopScope.consumedOuter){
			if(outer.isSemError()) continue;
			assert(outer.scope_ is this);
			if(outer.splitInto.any!(s=>s.isSemError())) continue; // (after an error, it can also be split into the scope of an earlier branch, which consumes it lazily)
			assert(outer.splitInto.length==2,text(outer," ",outer.splitInto," ",outer.loc," ",outer.splitInto.map!(x=>x.loc)));
			auto nonZeroIters=outer.splitInto[1];
			auto zeroIters=outer.splitInto[0];
			assert(nonZeroIters&&zeroIters);
			assert(nonZeroIters.splitFrom is outer);
			assert(zeroIters.splitFrom is outer);
			assert(!nonZeroIters.scope_||nonZeroIters.scope_ is loopScope);
			assert(!zeroIters.scope_||zeroIters.scope_ is forgetScope);
			Declaration newOuter=null;
			if(outer.getId !in origStateSnapshot.rnsymtab){
				// declaration captured from outer scope
				auto fd=getFunction();
				assert(!!fd);
				foreach(decl;fd.capturedDecls){
					if(decl.name.id == outer.name.id){
						newOuter=adaptOuter(decl);
						break;
					}
				}
			}else newOuter=adaptOuter(origStateSnapshot.rnsymtab[outer.getId]);
			assert(!!newOuter);
			assert(newOuter.splitInto.length==2);
			assert(!newOuter.scope_||newOuter.scope_ is this);
			if(outer.getId in prevStateSnapshot.rnsymtab){ // TODO: make this always hold, even if there are errors?
				auto prevOuter=adaptOuter(prevStateSnapshot.rnsymtab[nonZeroIters.getId]);
				assert(prevOuter.splitInto.length==2);
				foreach(k;0..2){
					newOuter.splitInto[k]=prevOuter.splitInto[k];
					newOuter.splitInto[k].splitFrom=newOuter;
					newOuter.splitInto[k].resetCanonicalSource();
					lastUses.noteSplitFromChanged(newOuter.splitInto[k]);
				}
				if(prevOuter !is newOuter) prevOuter.supersededBy=newOuter; // (the types of the analyzed body can mention the version of the last iteration, e.g., `m` in `𝔹^(n+m)` for `q:=vector(n+m,dup(a))`, also with the splits, e.g., in the type of a closure that captures them, see `DeclProp.replaceDecl`: the same value)
				outer=newOuter;
			}
		}
	}
	MapX!(Declaration,Q!(Identifier,Scope)[])[] typeofConsumed; // simulate consumption while analyzing `typeof`
	static if(language==silq){ // support component replacement within `with` transformations
		Scope withTransConsumption=null;
		final Scope getWithTransConsumption(){
			for(auto sc=this;sc;sc=sc.parentScope())
				if(sc.withTransConsumption) return sc.withTransConsumption;
			return null;
		}
		WithTransTrial withTransTrial=null; // the `with` transformation trial analysis this scope belongs to, if any (trial effects on scopes not belonging to the trial are rolled back)
		final WithTransTrial getWithTransTrial(){ // innermost active trial on this scope's chain, if any (tags persist on scopes that outlive the trial, so skip inactive tokens)
			for(auto sc=this;sc;sc=sc.parentScope())
				if(sc.withTransTrial&&sc.withTransTrial.active)
					return sc.withTransTrial;
			return null;
		}
		Scope withTransBody=null;
		final Scope getWithTransBody(){
			for(auto sc=this;sc;sc=sc.parentScope())
				if(sc.withTransBody) return sc.withTransBody;
			return null;
		}
		Scope withTransTransformation=null;
		final Scope getWithTransTransformation(){
			for(auto sc=this;sc;sc=sc.parentScope())
				if(sc.withTransTransformation) return sc.withTransTransformation;
			return null;
		}
		static if(language==silq){ // hoisting of recomputable aliased const lookups (TODO: replace with more general solution)
			static struct AliasedConstReads{
				Expression stmt; // the statement the lookups were hoisted for
				MapX!(Expression,Id) temps; // lookup ↦ name of the temporary holding its value
				CompoundExp analyzedDefs; // the analyzed `__tmp := dup(lookup)` definitions
				bool defsWrapped;
			}
			AliasedConstReads[] aliasedConstReads; // stack, innermost statement last
			final bool lookupAliasedConstReadTemp(Expression e,ref Id name){
				for(auto sc=this;sc;sc=sc.parentScope())
					foreach_reverse(ref acr;sc.aliasedConstReads)
						if(e in acr.temps){
							name=acr.temps[e];
							return true;
						}
				return false;
			}
			Q!(Id,Declaration)[] withErroneousRedefinitions; // (variables from outside that a `with` transformation analyzed in this scope defines again with an error, with their versions from before, see `declareVariable`)
			final bool erroneouslyRedefined(Declaration d){ // (a version of a variable that an enclosing `with` transformation defines again with an error, which the rest of the statement treats as erroneous)
				for(auto sc=this;sc;sc=sc.parentScope())
					foreach(r;sc.withErroneousRedefinitions)
						if(d is r[1]||d.isDerivedFrom(r[1])) return true;
				return false;
			}
			bool withTransInverse=false; // analyzing the inverse transformation of a `with` (the write-back machinery)
			final Scope getWithTransInverse(){
				for(auto sc=this;sc;sc=sc.parentScope())
					if(sc.withTransInverse) return sc;
				return null;
			}
			// immediate hoisting (see hoistAliasedConstRead in semantic_.d):
			bool aliasedConstReadHoisting=false; // armed for the current statement
			Expression aliasedConstReadStmt; // the statement being analyzed
			int aliasedConstReadFlags; // the StmFlags at the start of the statement
			bool analyzingAliasedConstReadDef=false; // analyzing a temporary definition
			final Scope getAliasedConstReadHoistingScope(){
				for(auto sc=this;sc;sc=sc.parentScope())
					if(sc.aliasedConstReadHoisting) return sc;
				return null;
			}
		}
	}
	LastUses lastUses;
//private: // TODO
	Dependencies dependencies;
	DeclProps declProps;
	SymbolTable symtab;
	SymbolTable rnsymtab;
}

struct RestrictionCause{
	Expression cause; // e.g., quantum `if`, quantum-controlled `return`, `with`, annotated function
	Expression control; // (quantum `if` controlling a `return`)
	bool laterIterations; // (restriction applies to loop iterations after the one containing the `return`)
	bool opCast(T:bool)(){ return !!cause; }
}

class TopScope: Scope{
	private ErrorHandler handler_;
	override @property ErrorHandler handler(){ return handler_; }
	this(string moduleName,ErrorHandler handler){
		this.moduleName=moduleName;
		this.handler_=handler;
	}
	override bool allowsLinear(){
		return false;
	}
	final void import_(Scope sc){
		imports~=sc;
		// TODO: store a location for better error messages
		// TODO: allow symbol lookup by full path
	}
	final Scope[] importedScopes(){ return imports; }
	void declareNamesLike(string name){} // (the declarations whose names equal `name` up to case, where they are only made when they are asked for, see `ast.modules.LibraryScope`)
	override Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		if(auto decl=super.lookupImpl(ident,rnsym,lookupImports,kind,origin,failures)) return decl;
		if(lookupImports){
			Declaration first=null;
			Declaration[] ds; // (if there are several)
			foreach(sc;imports){
				if(auto d=sc.lookupImpl(ident,rnsym,false,kind,origin,failures)){
					if(!first) first=d;
					else{
						if(!ds.length) ds~=first;
						ds~=d;
					}
				}
			}
			if(first&&(!ds.length||rnsym)) return first;
			if(ds.length>1){
				error(format("multiple imports of %s",ident.name),ident.loc);
				foreach(d;ds) note("declaration here",d.loc);
				// TODO: return error
			}
		}
		return null;
	}
	override FunctionDef getFunction(){ return null; }
	override DatDecl getDatDecl(){ return null; }

	string moduleName;

	ToplevelDefinition[] analyzingDefinitions;
	final ToplevelDefinition analyzingDefinition(){
		return analyzingDefinitions.length?analyzingDefinitions[$-1]:null;
	}
private:
	Scope[] imports; // TODO: local imports, import declarations
}

class WithTransTrial{ // silq: token identifying one activation of the trial analysis of a `with` transformation (whose effects on scopes not belonging to the trial are rolled back)
	Scope scope_; // (of the `with` statement)
	bool active=true;
	this(Scope scope_){ this.scope_=scope_; }
	SetX!Declaration accessedAggregates; // variables accessed as a whole (not only through components) in the transformation (see `accessRoot`)
	Expression[] accessedComponents; // components accessed as a whole in the transformation (e.g., `x[1]` in `dup(x[1])`, but not in `x[1][0]`; also slices)
	SetX!Id liftedComponents; // replacement candidates for consumed components of lifted aggregates (which could be duplicated)
	SetX!Id rereadComponents; // replacement candidates whose component is read again in the transformation
	SetX!Id loopComponents; // replacement candidates that a loop of the transformation consumes
	SetX!Id written; // the variables that the inverse may change (see `ast.semantic_.changedBy`)
	int movedArguments=0; // (the arguments under analysis that calls consume)
	bool copiesComponents(Identifier aggregate){ // (the components of a classical aggregate that the inverse would only write back unchanged are copied, not replaced, so that the body can read the aggregate, e.g., in `with { t:=x[0]; } do { y:=(x,t); }`)
		if(movedArguments) return false; // (the inverse of a call defines the arguments that the call consumes, unless they are explicitly copied, e.g., `r[0]` for `q:=f(q,r[0]);`, where `f` has a parameter `b:!𝔹`: this is an error as long as functions cannot be reversed in classical arguments)
		import ast.semantic_:typeForDecl;
		auto type=typeForDecl(aggregate.meaning);
		return type&&type.isClassical()&&!(aggregate.meaning.name&&aggregate.meaning.name.id in written);
	}
	void borrow(Id name,Scope sc,Scope outer,bool lifted){ // a new replacement candidate that the transformation consumes in `sc` (`outer`: the scope of the `with` statement)
		if(lifted) liftedComponents.insert(name);
		for(auto s=sc;s&&s !is outer;s=s.parentScope())
			if(auto bs=cast(BlockScope)s) if(bs.isLoopBody) return loopComponents.insert(name);
	}
}

class NestedScope: Scope{
	Scope parent;
	private bool splitForDivergingSibling=false; // (a sibling that diverges consumes a variable from outside, see `closeUnreachable`: the variables of this scope keep depending on its split here, as merges ignore the sibling)
	private bool splitForSibling=false; // (another branch consumes a variable from outside: without a known dependency, the variables of this branch keep depending on its version from before the split, see `checkBranchOrder`)
	private bool splitForClassicalSibling=false; // (as `splitForSibling`, but under classical control: the variables of this branch also keep depending on its version if that one has a known dependency on other variables, which this branch can still consume before it consumes the version, e.g., `t2` on `t1` for `t1:=!d; t2:=!t1; if k=0{ return (d,t2); }else{ d:=X(d); y⊕=t2; return (d,t1); }`)
	static if(language==silq) ContinuedLog continuedLog; // (of the conditionals in this scope whose other branch returns: the code after them runs as part of them, see `checkBranchOrder`)
	static if(language==silq) override void noteInserted(Declaration decl){
		if(continuedLog&&decl !in continuedLog.createdAt&&continuedLog.initial.get(decl.getId,null) !is decl) continuedLog.createdAt[decl]=continuedLog.branches.length;
	}
	static if(language==silq) final void addContinuedBranch(BlockScope bs)in{
		assert(bs.parent is this);
	}do{
		if(!continuedLog){
			continuedLog=new ContinuedLog;
			continuedLog.initial=rnsymtab.dup;
		}
		if(bs !in continuedLog.numbers) continuedLog.numbers[bs]=continuedLog.branches.length;
		continuedLog.branches~=bs;
		continuedLog.starts[bs]=continuedLog.starts.get(bs,null)~continuedLog.events.length;
	}
	Q!(Declaration,LastUse)[] forgottenAtSplit; // (versions that are uncomputed at their split, with the last uses that keep their dependencies there, see `dependenciesAtSplit`)
	Declaration[] uncomputedAtSplitByForget; // (those of them that a `forget` after the merges of this branch uncomputes, which the code generator forgets on entry, see `ast.semantic_.expressionSemanticImpl(ForgetExp)`)
	final Q!(Declaration,Dependency)[] dependenciesAtSplit(){ // (they are split before the variables that those mention)
		return forgottenAtSplit.map!(f=>q(f[0],f[1].kind==LastUse.Kind.lazySplit?f[1].depAtSplit:f[1].dep)).array;
	}
	override @property ErrorHandler handler(){ return parent.handler; }
	this(Scope parent){
		this.parent=parent;
		static if(language==silq) if(parent) withTransTrial=parent.getWithTransTrial(); // scopes created while a `with` transformation trial analysis is active belong to the trial (`parent` is null for a `TypeScope`)
		if(parent) typeofOperand=parent.typeofOperand; // (scopes created within a `typeof` operand belong to it)
	}
	override Scope parentScope(){ return parent; }
	override @property bool inferenceMode(){
		return parent.inferenceMode;
	}

	private void splitIntoActiveNestedScopes(Declaration odecl,Declaration ndecl,Identifier use,Expression consumedComponent,bool splitting){ // (`ndecl` replaced `odecl` in this scope while it has active nested scopes)
		foreach(nsc;activeNestedScopes){
			Expression type;
			if(auto cdecl=nsc.consumeImpl(odecl,ndecl,type,false,use,consumedComponent,splitting)){
				if(getFunction() is nsc.getFunction()){
					if(nsc.dependencyTracked(odecl))
						nsc.removeDependency(odecl);
					nsc.addDependency(odecl,getDependency(ndecl,true).dup);
				}
				if(odecl !is cdecl)
					nsc.replaceDecl(odecl,cdecl);
				nsc.splitIntoActiveNestedScopes(odecl,cdecl,use,consumedComponent,splitting);
			}
		}
	}
	override Declaration consumeImpl(Declaration odecl,Declaration ndecl,ref Expression type,bool remove,Identifier use,Expression consumedComponent=null,bool splitting=false)in{
		assert(odecl is ndecl||!remove);
	}do{
		if(this is odecl.scope_) return super.consumeImpl(odecl,ndecl,type,remove,use,consumedComponent,splitting);
		auto onDivergingPath=consumedOnDivergingPath,onReturningPath=consumedOnReturningPath; // (not for the consumptions that its analysis triggers)
		consumedOnDivergingPath=consumedOnReturningPath=false;
		if(rnsymtab.get(odecl.getId,null) !is odecl) return null;
		lastUses.prepareChange(odecl);
		import ast.semantic_: typeForDecl;
		if(!type) type=typeForDecl(ndecl);
		auto pdep=getDefaultDependency(ndecl);
		bool merged(NestedScope sc){ return sc.siblingsFinal; } // (see `merge`)
		Declaration oldVersion(NestedScope sc){ // (the version that `sc` refers to: the split in the enclosing scope already replaced `odecl` in its merged nested scopes, see `replaceDecl`)
			return ndecl !is odecl&&merged(sc)?ndecl:odecl;
		}
		Dependency splitDependency(NestedScope sc,bool divergingPath=false){ // (without a known dependency in the enclosing scope, a branch keeps the one it has there: a sibling consumed something it depends on, see `checkBranchOrder`; a branch that already ended keeps the one it has at its end, as the enclosing scope continues another branch while merging; `divergingPath`: also another sibling, where the consumptions are on a path that does not reach the end of this scope, e.g., the path that skips a loop body that aborts or returns on every path, see `BlockScope.completesNoIteration`)
			auto old=oldVersion(sc);
			if(merged(sc)&&sc.dependencyTracked(old)) return sc.getDependency(old).dup;
			if(!pdep.isTop||!LastUse.interleavable(sc)&&!divergingPath&&!sc.forking||!sc.dependencyTracked(old)) return pdep.dup;
			auto own=sc.getDependency(old);
			return own.isTop?pdep.dup:own.dup;
		}
		Declaration result=ndecl;
		void processCurrent(){
			result=ndecl;
			if(type){
				auto old=oldVersion(this);
				symtabRemove(odecl);
				if(dependencyTracked(old)&&!forking&&!splitForDivergingSibling&&!(splitForSibling&&(getDependency(old).isTop||splitForClassicalSibling&&getDependency(old).dependencies.length))){
					// if(odecl !is ndecl) dependencies.replace(odecl,ndecl); // reverse-inherit dependencies through split
					auto prevConsumingUse=consumingUse;
					consumingUse=use;
					scope(exit) consumingUse=prevConsumingUse;
					pushDependencies(old,true,use,false,onDivergingPath,onDivergingPath); // (on a path that diverges in a nested scope, only the versions that it makes unavailable there: the split keeps the dependencies on its version, as for `splitForDivergingSibling`)
				}
				// TODO: backtrace forgets and last usages
				if(auto added=addVariable(ndecl,type,true)){
					if(ndecl.isSemError()) added.setSemForceError();
					result=added;
					assert(result.scope_ is this,text(ndecl));
					if(ndecl.scope_ !is parent){ // (error recovery: the enclosing scope does not have it any more, e.g., `t` in the body of a `with` statement whose transformation reads it, after a branch consumed it)
						assert(handler.nerrors||handler.failed,text(ndecl));
						result.setSemForceError();
					}
					splitVar(ndecl,result);
					static if(language==silq) splitControlDependency(result);
					retypeDeclaration(result,(Declaration m)=>getSplit(m));
					import ast.semantic_:propErr;
					propErr(ndecl,result);
					//imported!"util.io".writeln("MAKING SPLIT: ",ndecl," ",result," ",cast(void*)ndecl," ",cast(void*)result);
					if(remove){ // TODO: can we get rid of this?
						if(parent.getFunction() is getFunction()){
							auto ndep=splitDependency(this);
							if(dependencyTracked(old))
								removeDependency(old);
							//imported!"util.io".writeln("DEPS: ",dependencies);
							//imported!"util.io".writeln("ADDING DEP: ",odecl," ",result," ",pdep," ",cast(void*)this);
							addDependency(old,ndep);
							//imported!"util.io".writeln("DEP IS NOW: ",getDependency(odecl));
						}
						assert(old !is result);
						replaceDecl(old,result);
					}
				}
			}
		}
		if(remove){
			assert(odecl is ndecl);
			static if(language==silq) if(!splitting&&LastUse.isBranch(this)) if(auto nparent=cast(NestedScope)parent){ // (a `const` local of the enclosing scope that depends on `odecl` goes out of scope as its dependency becomes top, see `constLocal2`, but only on the paths through this branch: it is split into the branches and forgotten in this one, so that the others keep it, e.g., `a` in `const a:=dup(y); if c { y:=X(y); } else { s:=dup(a); forget(s=a); }`)
				foreach(cl;nparent.dependencies.mentioning(odecl)){
					if(!isConstLocal(cl)||cl.scope_ !is nparent||nparent.rnsymtab.get(cl.getId,null) !is cl) continue;
					if(!nparent.lastUses.canForget(cl,false,false)) continue;
					if(auto vd=cast(VarDecl)cl) if(!vd.outOfScopeCause) vd.outOfScopeCause=use; // (explains why it is not available after the conditional, if no other branch keeps it)
					auto ncl=split(cl,null);
					if(ncl is cl||ncl.scope_ !is this) continue;
					if(!lastUses.canForget(ncl,false,false)) continue;
					if(auto vd=cast(VarDecl)ncl) if(!vd.outOfScopeCause) vd.outOfScopeCause=use;
					lastUses.forget(ncl,false);
				}
			}
			auto bs=cast(BlockScope)this;
			auto divergingPath=(diverges||bs&&bs.completesNoIteration||LastUse.isBranch(this)&&(bs&&(bs.abortsOnEveryPath||bs.returnsBeforeContinuation)||onDivergingPath)||bs&&bs.isLoopBody&&onReturningPath)&&(!quantumControlled||diverges&&continuedAfterDivergence(this)||passesThrough(this)); // (the consumption is on a path that does not reach the end of this branch, also in a nested conditional, e.g., `x:=(a,true)` in `if l { if m { x:=(a,true); assert(false); } }`, nor of this iteration of a loop if the path is in a branch that returns)
			auto returningPath=divergingPath&&(onReturningPath||bs&&bs.leavesByReturn);
			Declaration consumeInParent(){
				auto prev=parent.consumedOnDivergingPath;
				auto prevReturning=parent.consumedOnReturningPath;
				parent.consumedOnDivergingPath=divergingPath;
				parent.consumedOnReturningPath=returningPath;
				scope(exit){ parent.consumedOnDivergingPath=prev; parent.consumedOnReturningPath=prevReturning; }
				return parent.consumeImpl(odecl,ndecl,type,true,use,consumedComponent,splitting);
			}
			if(auto nndecl=consumeInParent()){
				pdep=parent.getDependency(nndecl,true);
				ndecl=nndecl;
				consumedOuter~=ndecl;
				if(!use) (onReturningPath?forgottenByReturns:forgottenOtherwise).insert(odecl.getId);
				auto siblings=getSiblingScopes();
				if(!siblings.length) processCurrent(); // TODO: get rid of this
				foreach(sc;siblings){
					if(this is sc){
						processCurrent();
						continue;
					}
					static if(language==silq)
					if(auto wtt=getWithTransTrial())
						if(sc.withTransTrial !is wtt)
							continue; // trial analysis of a `with` transformation: its effects are rolled back, so do not propagate consumption into sibling scopes that do not belong to the trial
					if(sc.diverges&&!sc.rnsymtab.get(odecl.getId,null)){ // (dropped by `closeUnreachable`, but the split is still part of the branch)
						if(type) if(auto added=sc.addVariable(ndecl,type,true)){
							sc.splitVar(ndecl,added);
							sc.symtabRemove(added);
							sc.replaceDecl(oldVersion(sc),added);
						}
						continue;
					}
					sc.splitForDivergingSibling=divergingPath;
					sc.splitForSibling=LastUse.interleavable(sc);
					sc.splitForClassicalSibling=!quantumControlled;
					auto cdecl=sc.consumeImpl(odecl,ndecl,type,false,use,consumedComponent,splitting);
					sc.splitForDivergingSibling=sc.splitForSibling=sc.splitForClassicalSibling=false;
					if(cdecl){
						auto old=oldVersion(sc);
						if(parent.getFunction() is sc.getFunction()){
							auto ndep=splitDependency(sc,divergingPath);
							if(sc.dependencyTracked(old)) // TODO: can we get rid of this?
								sc.removeDependency(old);
							//imported!"util.io".writeln("DEPS: ",sc.dependencies);
							//imported!"util.io".writeln("ADDING DEP: ",odecl," ",result," ",pdep," ",cast(void*)sc);
							sc.addDependency(old,ndep);
							//imported!"util.io".writeln("DEP IS NOW: ",sc.getDependency(odecl));
						}
						if(old !is cdecl)
							sc.replaceDecl(old,cdecl);
						sc.splitIntoActiveNestedScopes(odecl,cdecl,use,consumedComponent,splitting);
					}
				}
			}else processCurrent();
		}else{
			consumedOuter~=ndecl;
			processCurrent();
		}
		if(!type&&remove){
			auto old=oldVersion(this);
			symtabRemove(odecl);
			if(dependencyTracked(old))
				pushDependencies(old,true,use,false,onDivergingPath);
			if(old !is result)
				replaceDecl(old,result);
			return result;
		}
		if(!remove) return result;
		if(onReturningPath) consumedOnDivergingPath=consumedOnReturningPath=true; // (also for the split in this scope, e.g., of a parameter)
		scope(exit) consumedOnDivergingPath=consumedOnReturningPath=false;
		return consume(result,use,consumedComponent,splitting);
	}

	override Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		if(auto decl=lookupHereFrom(ident,rnsym,origin,failures)) return hiddenAfterReturn(decl)?null:decl;
		auto decl=parent.lookupImpl(ident,rnsym,lookupImports,kind,origin,failures);
		return decl&&hiddenAfterReturn(decl)?null:decl;
	}

	override Annotation restriction(ref FunctionDef reason){ return parent.restriction(reason); }
	override RestrictionCause restrictionCause(Annotation annotation){ return parent.restrictionCause(annotation); }
	override int outerDeclProps(scope int delegate(ref DeclProps) dg){
		return parent.nestedDeclProps(dg);
	}
	override int outerComponentConstBlocks(scope int delegate(ComponentConstBlock) dg){
		return parent.nestedComponentConstBlocks(dg);
	}

	override bool isNestedIn(Scope rhs){ return rhs is this || parent.isNestedIn(rhs); }

	protected override bool insertCaptureImpl(Identifier id,Declaration meaning,Expression type,Scope outermost){
		if(this is outermost){
			if(!lastUses.get(meaning,true))
				lastUses.definition(meaning,null);
			return true;
		}
		foreach(sc;getSiblingScopes()){
			static if(language==silq)
			if(sc !is this)
				if(auto wtt=getWithTransTrial())
					if(sc.withTransTrial !is wtt) continue; // do not leak trial state into sibling scopes that do not belong to the trial
			if(meaning.getId in sc.rnsymtab) // TODO: make sure captures are inserted only once, remove this
				sc.symtabRemove(sc.rnsymtab[meaning.getId]);
			sc.symtabInsert(meaning);
			sc.lastUses.definition(meaning,null);
		}
		lastUses.definition(meaning,null);
		//if(rnsymtab.get(meaning.getId,null) !is meaning) lastUses.consumption(meaning,id,this);
		return parent.insertCaptureImpl(id,meaning,type,outermost);
	}

	override FunctionDef getFunction(){ return parent.getFunction(); }
	override DatDecl getDatDecl(){ return parent.getDatDecl(); }

	NestedScope[] siblingScopes;
	LastUse[] mergeLastUses; // (the last uses of the merges of this scope, see `LastUses.lazyMerge`)
	bool siblingsFinal;
	NestedScope[] getSiblingScopes(){
		if(siblingsFinal) return siblingScopes;
		return parent.activeNestedScopes;
	}
}

class RawProductScope: NestedScope{
	Annotation annotation;
	Expression productTy;
	this(Scope parent,Annotation annotation,Expression productTy=null){
		super(parent);
		this.annotation=annotation;
		this.productTy=productTy;
	}
	override Annotation restriction(ref FunctionDef reason){
		return annotation;
	}
	override RestrictionCause restrictionCause(Annotation annotation){
		return RestrictionCause(this.annotation>=annotation?productTy:null);
	}
	void forceClose(){}
	override Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		if(auto decl=lookupHereFrom(ident,rnsym,origin,failures)) return decl;
		auto decl=parent.lookupImpl(ident,rnsym,lookupImports,kind,origin,failures);
		if(decl&&kind==Lookup.consuming&&!decl.isToplevelDeclaration()&&!ident.typeofSuppressedCapture){
			error(format("cannot consume `%s` in a type",ident),ident.loc);
			ident.typeofSuppressedCapture=true;
			ident.setSemError();
		}
		return decl;
	}
}

class CapturingScope(T): NestedScope{
	T decl;
	this(Scope parent,T decl){
		super(parent);
		this.decl=decl;
		typeofOperand=0; // (a closure within a `typeof` operand captures as usual)
	}
	protected override void captureTypeDependencyImpl(Identifier id,Declaration meaning,Scope origin){
		if(!typeofOperand) addCapture(id,meaning,Lookup.constant,origin);
	}
	protected override void captureTypeCapturersImpl(Expression type){
		if(!typeofOperand) parent.recordCapturers(type);
	}
	static if(language==silq&&is(T==FunctionDef)) private bool isLoopParameter(Id name,Scope origin){ // (whether the variable called `name` at `origin` is a parameter of a function that the lowering of a loop generates)
		for(auto fd=origin.getFunction();fd&&fd !is decl;fd=fd.scope_?fd.scope_.getFunction():null)
			if(fd.params.any!(p=>p.name&&p.name.id==name)) return Id.s!"silq-loop" in fd.attributes||Id.s!"silq-join" in fd.attributes;
		return false;
	}
	protected Declaration addCapture(Identifier id,Declaration meaning,Lookup kind,Scope origin){
		if(kind==Lookup.probing) return null;
		if(!meaning) return null;
		auto type=id.typeFromMeaning(meaning);
		/+if(type&&type.isClassical()&&id.byRef){
			origin.error("cannot consume classical variable from outer scope", id.loc);
			id.setSemError();
		}+/
		if(!meaning.scope_||!meaning.scope_.getFunction()) return null; // no need to capture global declarations
		if(meaning.isAggregateMember()) return null; // (members are accessed through `this`)
		if(id.isSemError()) return null;
		//imported!"util.io".writeln("capturing ",meaning," into ",decl);
		static if(is(T==FunctionDef)){
			// for recursive nested closures
			if(meaning.isSplitFrom(decl)){
				decl.seal();
				static if(language==silq) decl.numRecaptured=min(decl.numRecaptured,decl.capturedDecls.length);
				id.lazyCapture=true;
				Identifier[] recaptures;
				Q!(Declaration,DeadDecl[])[] missing; // (the captures that are not available, with the reasons)
				foreach(i;0..decl.capturedDecls.length){
					auto capture=decl.capturedDecls[i]; // (its declaration changes when the lookup splits it, see `DeclProp.replaceDecl`)
					if(capture.isSplitFrom(decl)) continue;
					static if(language==silq) auto redefined=capture.name&&(decl.captureReanalysis&&capture.name.id in decl.consumingCaptures||isLoopParameter(capture.name.id,origin)); // (a variable that a lowered loop around the call changes, which is a parameter of its function, or (a classical variable that the current analysis did not consume before the function defined it again, so that the new version has another name until the next analysis, see `Scope.checkCaptureRedefinition`)
					else enum redefined=false;
					auto recapture=mk!Identifier(id.loc,redefined?capture.name.id:capture.getId);
					recapture.scope_=origin;
					//imported!"util.io".writeln("RECAPTURING: ",capture," ",decl.isConsumedCapture(capture)," ",kind);
					bool isConsuming=decl.isConsumedCapture(capture)&&kind==Lookup.consuming;
					enum classicalUse=language==silq;
					bool copies=false; // (a classical variable that the function changes: the call uses its value, as other uses that consume it, so that it remains available, unless the code defines it again, e.g., `k` for `l:=f(n-1); return l+k;` or `k:=f(n-1); return k;`)
					static if(language==silq) if(decl.isConsumedCapture(capture)){ // (a classical variable that the function makes quantum, so that the function is not classical either, see `ast.semantic_.captureChanged`, e.g., `b` in `b:=0; def f(n:!ℕ){ if n==0 { return b; } b:=H(b); return f(n-1); }`)
						import ast.semantic_:typeForDecl;
						auto current=origin.lookup(mk!Identifier(id.loc,recapture.id),!redefined,false,Lookup.probing,null);
						auto ctype=current&&!cast(DeadDecl)current?typeForDecl(current):null,ptype=typeForDecl(capture);
						if(ctype&&ctype.hasQuantumComponent()&&ptype&&!ptype.hasQuantumComponent()) isConsuming=true;
						copies=ctype&&ctype.isClassical();
						if(copies) isConsuming=false;
					}
					static if(language==silq) recapture.moved=isConsuming; // (also a classical capture, e.g., for an enclosing closure)
					DeadDecl[] failures;
					if(copies) recapture.constLookup=false, recapture.implicitDup=true;
					recapture.meaning=origin.lookup(recapture,!redefined,false,isConsuming?Lookup.consuming:copies?Lookup.probingWithCapture:Lookup.constant,&failures);
					capture=decl.capturedDecls[i];
					if(!recapture.meaning){
						bool reported=false; // (error recovery, as for other uses, see `ast.semantic_.undefinedIdentifierError`)
						foreach(f;failures) reported=f.reportUndefinedIdentifier(recapture,origin)||reported;
						if(!reported) missing~=q(capture,failures);
						recapture.setSemError();
					}else if(recapture.meaning.isSemError()) recapture.setSemError(); // (e.g., the capture was redefined erroneously)
					recapture.type=recapture.typeFromMeaning;
					assert(recapture.type||recapture.isSemError());
					if(!recapture.isSemError()){
						recapture.setSemCompleted();
						if(copies) origin.recordImplicitDup(recapture);
						/+import ast.semantic_:typeForDecl;
						auto oldType=typeForDecl(capture);
						if(!isSubtype(recapture.type,oldType)){
							if(!recapture.isSemError()){
								callError();
								origin.note(format("capture `%s` changed type from `%s` to `%s`",capture.name,oldType,recapture.type),capture.loc);
								if(recapture.meaning)
									origin.note("capture is redeclared here",recapture.meaning.loc);
								recapture.setSemError();
							}
						}+/
						static if(language==silq){
							import ast.semantic_:captureChanged,typeForDecl;
							auto accepted=decl.isConsumedCapture(capture)&&captureChanged(decl,capture,recapture,id);
						}else enum accepted=false;
						if(!accepted&&!recapture.meaning.isDerivedFrom(capture)){
							static if(language==silq){
								auto expected=decl.startType(capture);
								if(!expected) expected=typeForDecl(capture);
								auto retyped=expected&&recapture.type!=expected;
							}else enum retyped=false;
							if(retyped){
								static if(language==silq){
									origin.error(format("cannot call `%s` recursively here, as the type of its capture `%s` changes from `%s` to `%s`",decl.name,capture.name,expected,recapture.type),id.loc);
									origin.note(format("`%s` is defined here",capture),capture.loc);
									origin.note(format("new type `%s` of `%s` is from here",recapture.type,capture.name),recapture.meaning.loc);
								}
							}else{
								origin.error(format("cannot call `%s` recursively here, as its capture `%s` was modified",decl.name,capture.name),id.loc);
								origin.note(format("`%s` is defined here",capture),capture.loc);
								origin.note("last modification is here",recapture.meaning.loc);
							}
							id.setSemError();
						}
					}
					if(recapture.isSemError())
						id.setSemError();
					recaptures~=recapture;
				}
				if(missing.length){
					origin.error(format("cannot call `%s` recursively here, as %-(`%s`%|, %) %s not available",decl.name,missing.map!(m=>m[0].name),missing.length==1?"is":"are"),id.loc);
					foreach(m;missing){
						if(m[1].length) m[1][0].explain("capture",origin);
						else origin.note(format("`%s` is not available on every path to the call",m[0]),m[0].loc);
					}
					static if(language==silq) auto rule="uses their current values";
					else auto rule="captures them";
					origin.note(format("`%s` captures %-(`%s`%|, %), and a recursive call %s",decl.name,missing.map!(m=>m[0].name),missing.length==1?rule.replace("their current values","its current value").replace("them","it"):rule),decl.captures[missing[0][0]][0].loc);
					id.setSemError();
				}
				id.recaptures=recaptures;
			}else if(decl.sealed&&meaning.isLinear()&&meaning !in decl.captures){
				/+if(!id.isSemError()){
					origin.error("capturing additional quantum variables after a recursive call is not supported yet", id.loc);
					id.setSemError();
				}+/
				decl.unseal();
			}
		}
		if(!type) return null;
		void captureMention(Identifier free){ // (through a copy: types share identifiers with expressions, which the renamings of the capture must not change, e.g., `n` of `vector(n,0:𝔹)` in the type of its result, or of `a:=𝔹^n` in the value of `a`, for a closure in a branch that splits `n`)
			if(!free.meaning) return;
			auto mentioned=free.meaning;
			for(Scope c=parent;c;c=c.parentScope()){ // (the version with the same value that is current here, e.g., of `n` after a loop body that defines `n` and `a:=𝔹^n`, as for the uses of `n` in the closure, see `unavailableAt`)
				if(auto cur=c.rnsymtab.get(mentioned.getId,null)){
					if(!cast(DeadDecl)cur&&cur.canonicalSource is mentioned.canonicalSource) mentioned=cur;
					break;
				}
				if(c is mentioned.scope_) break;
			}
			Expression.CopyArgs cargs={preserveSemantic:true};
			auto mention=free.copy(cargs);
			mention.meaning=mentioned;
			mention.typeofSuppressedCapture=free.typeofSuppressedCapture;
			addCapture(mention,mentioned,Lookup.constant,origin);
		}
		foreach(free;type.freeVars) captureMention(free);
		static if(language==silq){ // (and the variables that the values of type variables mention, through which the closure can look, see `unfoldTypeVariables`)
			import ast.semantic_:typeVariableDependency,typeVariableValueUnavailable;
			auto utype=unfoldTypeVariables(type);
			auto value=typeVariableValueUnavailable(meaning,origin)?null:typeVariableDependency(meaning);
			foreach(e;only(utype !is type?utype:null,value))
				if(e) foreach(free;e.freeVars) captureMention(free);
		}
		parent.recordCapturers(type);
		import ast.semantic_:typeConstBlocked;
		static if(language==silq&&is(T==FunctionDef)) if(kind!=Lookup.constant&&!id.isSemError()&&!meaning.isLinear()&&!meaning.typeConstBlocker&&(id.byRef||id.moved||meaning.name&&meaning.name.id in decl.consumingCaptures)&&meaning.scope_&&meaning.scope_.getFunction() is parent.getFunction()&&typeConstBlocked(meaning,parent))
			parent.tryUncomputeTypeDependents(meaning,id); // (an update of the variable: its dependents that do not decay before the statement are forgotten early, as for an update there, see `ast.semantic_.closureUpdates` and `checkConsumable`)
		static if(language==silq&&is(T==FunctionDef)) if(kind!=Lookup.constant&&!id.isSemError()&&(meaning.isLinear()||id.byRef||id.moved||meaning.name&&meaning.name.id in decl.consumingCaptures)){
			if(auto mention=signatureMention(decl,meaning)){ // (the type of the function would mention the consumed variable, e.g., `t` for `λ(x:!𝔹^t){ t=3; return t; }`)
				import ast.semantic_:copyInClosure,copyForTypes;
				if(!copyInClosure(meaning,id.loc,decl,origin)) copyForTypes(meaning,id.loc,cast(Parameter)mention?[cast(Declaration)mention]:null,origin);
				origin.error(format("cannot consume `const` %s `%s`",meaning.kind,id.displayName),id.loc);
				import ast.semantic_:typeDependency;
				if(auto p=cast(Parameter)mention) origin.note(format("`%s` cannot be consumed because the %s of parameter `%s` depends on it",meaning.name,typeDependency(p,meaning),p.getName),p.loc);
				else origin.note(format("`%s` cannot be consumed because the return type `%s` depends on it",meaning.name,decl.rret),decl.rret.loc);
				id.typeofSuppressedCapture=true; // (as within a product type)
				id.setSemError();
				return null;
			}
			if(!meaning.isConst&&!meaning.typeConstBlocker&&typeConstBlocked(meaning,origin)&&!origin.isConst(meaning))
				origin.tryUncomputeTypeDependents(meaning,id); // (its dependents in the function as well, as `checkConsumable` would after the lookup: otherwise, the capture is `const`, and the consumption does not consume it, e.g., `t` for `move(t)` after `z:=vector(t,0:𝔹)`)
		}
		bool isConstDecl=meaning.isConst||typeConstBlocked(meaning,origin)||origin.isConst(meaning);
		static if(language==silq) if(isConstDecl&&kind==Lookup.consuming&&!meaning.isConst&&!typeConstBlocked(meaning,origin)&&parent.canRecompute(meaning)) isConstDecl=false; // (a variable that an enclosing `const` block reads, e.g., the condition of a quantum conditional, which the closure consumes where it is created, where it is recomputable, as for a consumption there, e.g., `c` for `c:=(λ()⇒X(c))();` in `if b&&c { … }`)
		bool isConstLookup=kind==Lookup.constant||isConstDecl;
		static if(language==silq&&is(T==FunctionDef)){
			auto captureAnnotation=decl.ftype?decl.ftype.captureAnnotation:CaptureAnnotation.const_; // TODO: store in function def
			bool recomputeType=isConstLookup?captureAnnotation==CaptureAnnotation.moved:captureAnnotation==CaptureAnnotation.const_;
		}
		static if(language==silq)
		if(type.hasQuantumComponent()){
			if(origin.versionComponentReplacements(meaning).length&&!id.componentCapture){ // (but the aggregate of a component that the closure accesses, disjoint from them, see `ast.semantic_.captureComponentAggregate`)
				origin.lastUses.definition(meaning,null);
				return null; // not captured, will be replaced (TODO: ok?)
			}
			/+if(isConstLookup&&!astopt.allowUnsafeCaptureConst){
				if(isConstDecl){
					origin.error(text("cannot capture `const` quantum ",meaning.kind), id.loc);
					if(meaning.typeConstBlocker){
						import ast.semantic_:typeConstBlockNote;
						typeConstBlockNote(meaning,this);
					}
					if(auto read=origin.isConst(meaning))
						origin.note(text(meaning.kind,"variable was made `const` here"), read.loc);
					id.setSemError();
					return null;
				}else{
					if(kind==Lookup.constant){
						origin.error(text("cannot capture quantum ",meaning.kind," as constant"), id.loc);
						id.setSemError();
					}
				}
			}+/
			static if(is(T==FunctionDef)){
				auto fd=decl;
				if(fd&&fd.context&&fd.context.vtype==contextTy(true)&&!id.lazyCapture){ // (not for a recursive call of an enclosing function: the captures that it uses are captures of `fd` themselves, unless they are variables of `fd`, e.g., the parameters of the function of a lowered loop)
					if(fd.ftype&&fd.ftypeFinal){
						assert(fd.ftype.isClassical_);
						if(!id.isSemError()){
							origin.error(text("cannot capture quantum ",meaning.kind," in classical function"), id.loc);
							id.setSemError();
						}
					}else{
						if(fd.sealed) fd.unseal();
						fd.context.vtype=contextTy(false);
						recomputeType=true;
					}
				}
			}
		}
		auto meaningBefore=meaning,pmeaning=meaning;
		if(!id.lazyCapture){
			bool consumed=!isConstLookup&&(meaning.isLinear()||id.byRef);
			bool consumedClassical=false;
			static if(language==silq&&is(T==FunctionDef)) if(!isConstLookup&&meaning.name&&(meaning.name.id in decl.consumingCaptures||id.moved)) consumed=consumedClassical=true;
			static if(language==silq&&is(T==FunctionDef)) if(consumed&&consumesOutsideType(meaning,decl.typeBoundary?decl.typeBoundary:parent.letTypeBoundary())){
				origin.error(format("cannot consume `%s` in a type",meaning.name),id.loc);
				id.typeofSuppressedCapture=true; // (as within a product type)
				id.setSemError();
				return null;
			}
			static if(language==silq&&is(T==FunctionDef)) if(consumed&&id.typeofSuppressedCapture){ // (an enclosing `typeof` operand only simulates the capture)
				if(!id.isSemError) decl.addCapture(meaning,id);
				if(meaning.name) decl.consumingCaptures.insert(meaning.name.id);
				return meaning;
			}
			if(!id.isSemError){
				if(consumed) meaning=parent.split(meaning,id);
				decl.addCapture(meaning,id);
				pmeaning=meaning;
			}
			if(consumed){
				static if(is(T==FunctionDef)) decl.movedCaptures~=meaning;
				symtabInsert(meaning);
				meaning=consume(meaning,id);
				origin.insertCapture(id,meaning,this,consumedClassical);
				static if(language==silq&&is(T==FunctionDef)) if(consumedClassical&&!meaningBefore.isLinear()&&decl.fscope_.returnAnalyzed) decl.captureReanalysis=true; // (the returns analyzed before did not forget it)
				auto tracked=trackingDecl(meaningBefore);
				void replace(Scope csc){ // TODO: this is a bit hacky
					foreach(sc;csc.activeNestedScopes){
						sc.replaceDecl(meaningBefore,meaning);
						if(tracked !is meaningBefore) sc.replaceDecl(tracked,meaning);
						replace(sc);
					}
				}
				replace(this);
				static if(is(T==FunctionDef)){
					// (the scopes of nested functions that are being analyzed, e.g., of a closure in a closure that takes over the
					// capture, use the new version as well, but they keep tracking it through the declaration outside of their function)
					void replaceNested(Scope csc){
						csc.replaceDecl(meaningBefore,meaning);
						foreach(sc;csc.activeNestedScopes) replaceNested(sc);
					}
					if(meaning) for(Scope sc=origin;sc&&sc !is this;sc=sc.parentScope())
						if(cast(FunctionScope)sc) replaceNested(sc);
				}
				if(meaning) foreach(cid;decl.captures.get(pmeaning,null)) // (e.g., earlier constant captures, renamed when an enclosing function consumed its own capture)
					if(cid !is id&&cid.meaning is pmeaning) cid.meaning=meaning;
			}
			if(!id.isSemError()){
				static if(is(T==FunctionDef)){
					import ast.semantic_:updateFunctionDependency;
					auto origMeaning=id.meaning; // TODO: this is a hack
					id.meaning=meaning;// TODO: this is a hack
					updateFunctionDependency(decl);
					id.meaning=origMeaning; // TODO: this is a hack
				}
			}
		}else origin.lastUses.definition(meaning,null);
		parent.lastUses.capture(pmeaning,id,parent,decl);
		parent.recordAccess(id,pmeaning);
		if(!id.lazyCapture) parent.recordCapturer(decl,pmeaning);
		static if(language==silq&&is(T==FunctionDef)){
			auto fd=decl;
			if(recomputeType){
				fd.ftype=null;
				auto origMeaning=id.meaning; // TODO: this is a hack
				id.meaning=meaning;// TODO: this is a hack
				import ast.semantic_:setFtype;
				setFtype(fd,true);
				id.meaning=origMeaning; // TODO: this is a hack
			}
		}
		return meaning;
	}
	override Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		if(auto decl=lookupHereFrom(ident,rnsym,origin,failures)) return decl;
		static if(language==silq&&is(T==FunctionDef)) if(!rnsym&&decl.lowersLoop&&ident.id in decl.loweredOwnIds) return null; // (the function of a lowered loop has its own versions of the variables of the loop: the variable from outside is not available after the function consumed its version, as without the lowering, e.g., `x` in `forget(x); y:=dup(x);` in the code after the loop that the function takes; a lookup of a renamed identifier is for a given declaration, e.g., a type parameter that a variable of the loop shadows, which the type of another one mentions)
		static if(language==silq&&is(T==FunctionDef)) if(!rnsym&&ident.id in decl.reversedOwnIds) return null; // (in a function that the reversal at run time defines, a name that the code of the reversed function binds to its own parameter or variable, which the reversed function may not define yet, e.g., a `moved` parameter that a nested lambda captures, does not denote a variable from outside of the same name, see `ast.reverse.reverseFunction`)
		if(auto pdecl=parent.lookupImpl(ident,rnsym,lookupImports,kind,origin,failures)){
			if(typeofOperand){
				if(kind==Lookup.probing) return pdecl; // tentative lookup: no side effects
				static if(language==silq&&is(T==FunctionDef)) if(!pdecl.isToplevelDeclaration()&&!decl.typeofMentions.canFind!((a,b)=>a is b)(pdecl)) decl.typeofMentions~=pdecl;
				if(!ident.typeofSuppressedCapture){
					ident.typeofSuppressedCapture=true;
					static if(language==silq)
					if(auto fsc=origin.typeofFrame())
						if(!fsc.simulateTypeofConsumption(ident,pdecl,kind,origin,failures))
							return null;
				}
				return pdecl;
			}
			if(auto r=addCapture(ident,pdecl,kind,origin))
				return r;
			return pdecl;
		}
		return null;
	}
}

static if(language==silq) Node signatureMention(FunctionDef fd,Declaration decl){ // (a parameter of `fd` whose type mentions a version of `decl`, a variable from outside that `fd` captures, or the declared return type if it does)
	static bool mentions(Expression type,Declaration decl){
		return only(type,unfoldTypeVariables(type)).any!(e=>e.freeIdentifiers.any!(id=>id.meaning&&id.meaning.canonicalSource is decl.canonicalSource));
	}
	foreach(p;fd.params) if(p.vtype&&mentions(p.vtype,decl)) return p;
	if(fd.rret&&fd.ret&&mentions(fd.ret,decl)) return fd.ret;
	return null;
}
static if(language==silq) struct ReturnedValue{ // (of a `return`, for the return type that the analysis infers, see `ast.semantic_.returnExpSemantic`)
	Expression type; // (at `facts`)
	Expression visible; // (without local variables and facts, if it can be written like that)
	BlockScope facts; // (those visible at the `return`)
	Declaration[] gone; // (the parameters and captures that are not available there)
}
class FunctionScope: CapturingScope!FunctionDef{
	alias fd=decl;
	static if(language==silq) bool returnAnalyzed=false; // (a capture consumed afterwards requires another analysis)
	bool erroneousReturn=false; // (a `return` whose value has an error, which the inferred return type does not include, see `returnTypeUnknown`)
	bool valueReturned=false; // (a `return` whose value has no error)
	bool endByError=false; // (the inferred return type `𝟙` is only from the end of the body, which it may not reach but for an error, see `returnTypeUnknown`)
	static if(language==silq) Q!(Scope,BlockScope[])[] pendingBranchOrders; // (of the conditionals of the function, see `checkBranchOrder`)
	static if(language==silq) ReturnedValue[] returned; // (if the analysis started without a return type)
	static if(language==silq) Expression[2][] uncheckedDifferences; // (`n` and `4` for the length `n sub 4` of `[i for i in 4..n]`, see `ast.semantic_.lengthMayFail`)
	this(Scope parent,FunctionDef fd){
		super(parent,fd);
	}
	override Annotation restriction(ref FunctionDef reason){
		reason=fd;
		return fd.annotation;
	}
	override RestrictionCause restrictionCause(Annotation annotation){
		return RestrictionCause(fd.annotation>=annotation?fd:null);
	}
	void forceClose(){}
	override FunctionDef getFunction(){ return fd; }
	override @property bool inferenceMode(){
		if(fd.finalPassDone) return false;
		if(fd.inferringReturnType && !fd.ftypeFinal) return true;
		if(fd.tainted) return true;
		return parent.inferenceMode;
	}
}
class DataScope: CapturingScope!DatDecl{
	override bool allowsLinear(){
		return false; // TODO!
	}
	this(Scope parent,DatDecl decl){
		super(parent,decl);
	}
	override DatDecl getDatDecl(){ return decl; }
}
struct Fact{ // (`sides[0]=sides[1]`, or `sides[0]≠sides[1]` if `!equal`, or, with an `order`, `sides[0]<sides[1]` or `sides[0]≤sides[1]`: each side is a classical integer variable without a known value, an integer constant, or another deterministic expression in such variables, e.g., `m+1` or `f(m)`, see `ast.semantic_.conditionFacts` and `BlockScope.facts`)
	Expression[2] sides;
	bool equal;
	enum Order:ubyte{ none, less, lessEqual } // (`less` implies `≠`, `lessEqual` does not; neither is `equal`)
	Order order=Order.none;
	bool aliasOnly=false; // (an equality that only the alias analysis uses, as the facts that are not equalities, not the comparisons of types, see `Scope.visibleEqualities`: of the variable of a `for` loop and the parameter of the function of the loop of `--remove-loops` that defines it, see `ast.semantic_.loopVariableFact`)
}
class BlockScope: NestedScope{
	this(Scope parent,Annotation restriction_=Annotation.none,RestrictionCause restrictionCause_=RestrictionCause.init){
		super(parent);
		if(parent&&parent.allowsLinear()) parent.nest(this);
		if(auto bs=enclosingBlock()) numOuterFacts=bs.facts.length;
		this.restriction_=restriction_;
		this.restrictionCause_=restrictionCause_;
	}
	size_t numOuterFacts=0; // (the facts of the enclosing block that hold at the start of this one, which come before those that it establishes later, see `outerFactsOnly`)
	BlockScope enclosingBlock(){
		auto s=parentScope();
		while(cast(RawProductScope)s) s=s.parentScope();
		return cast(BlockScope)s;
	}
	static bool outerFactsOnly=false; // (after the analysis: the blocks have the facts of all of their statements, also of those after the current one, e.g., that `x` is false after `if x { return y; }`)
	size_t numEntryFacts=size_t.max; // (those that hold before its first statement)
	size_t numCurrentFacts=size_t.max; // (and at its current statement, for the code generator, see `outerFactsOnly`)
	static if(language==silq){
		private IdMapSX!(Expression,Q!(size_t,size_t)) factPositions; // (the numbers of the facts before and after its statements, from the first one with new facts)
		final void startAnalysis(){
			numEntryFacts=facts.length;
			factPositions=typeof(factPositions).init;
		}
		final void recordPosition(Expression statement,size_t numBefore){ // (just analyzed; `numBefore`: the facts before it)
			if(facts.length==numEntryFacts&&!factPositions.length) return;
			size_t record(Expression statement,size_t numAfter){ // (returns the number before it)
				auto ce=cast(CompoundExp)statement;
				if(!ce||ce.blscope_){
					factPositions[statement]=q(numBefore,numAfter);
					return numBefore;
				}
				foreach_reverse(s;ce.s){ // (statements of this block, most of which were analyzed on their own)
					auto p=factPositions.getPtr(s);
					numAfter=p?(*p)[0]:record(s,numAfter);
				}
				return numAfter;
			}
			record(statement,facts.length);
		}
		final void enter(Expression statement){ // (the code generator reaches it)
			if(!factPositions.length) return;
			auto later=cast(IteExp)statement||cast(AssertExp)statement||cast(ObserveExp)statement||cast(ForExp)statement||cast(WhileExp)statement||cast(RepeatExp)statement||cast(DoWhileExp)statement; // (the facts that it establishes only hold after it; a definition uses them, e.g., the lengths of the arrays that it opens)
			if(auto p=factPositions.getPtr(statement)) numCurrentFacts=later?(*p)[0]:(*p)[1];
		}
		final void leave(Expression statement){
			if(!factPositions.length) return;
			if(auto p=factPositions.getPtr(statement)) numCurrentFacts=(*p)[1];
		}
	}
	Annotation restriction_;
	RestrictionCause restrictionCause_;
	bool isLoopBody=false;
	bool isLoopEntry=false; // (merged with the loop body for the state at the start of an iteration: its forgets happen before the loop)
	bool isLetBody=false;
	Expression letResult=null; // (of the body of a `let` expression: its result while it is analyzed)
	bool isWithTransformation=false; // (the copies of the definitions of its `const` locals, which the inverse does not consume, define them as `const` again, see `DefineExp.constLocal`)
	LetExp letExp; // (of a let body: its `let` expression while it is analyzed, see `ast.semantic_.generalLetExpSemantic`)
	bool isLoopReset=false; // (of a `do`-`while` loop)
	bool isDoWhileBody=false;
	bool isDoWhileExit=false; // (the scope of the exit of a `do`-`while` loop, see `statementSemanticImpl(DoWhileExp)`)
	CompoundExp block; // (its statements, see `continuesToNextIteration`)
	CompoundExp[] outerForgetBlocks; // (of a reset: the blocks from the forgets of variables from outside the loop to the reset, see `statementSemanticImpl(DoWhileExp)`)
	bool restrictOuterForgets=false; // (of a reset, see `tryUncomputeTypeDependents`)
	BlockScope firstIteration=null; // (of the analysis of the body of a loop: the scope of the first iteration, see `ast.declaration.loopWithBody`)
	bool supersededIteration=false; // (of an iteration of the analysis of a loop body before the last one, see `LastUse.fromDiscardedAnalysis`)
	bool isBranch=false; // (of a conditional, see `LastUses.dependencyAtSplit`)
	Expression conditional; // (of a branch, for diagnostics, see `cancelDup`)
	Q!(LastUse,size_t)[] uncomputations; // (in the branch and its nested scopes, with the numbers of the events of the code after the conditional at them, see `checkBranchOrder` and `LastUse.noteBranchEvent`)
	bool readsMerged=false; // (the reads of the last versions of the variables of `eagerMerges` that values merged after them are computed from become reads of the merged versions, on which those values depend; otherwise, the values keep the known dependencies of those versions, e.g., `x` for `w:=0:𝔹; if q { if w { x:=X(x); } } else { w:=H(w); if w { y:=X(y); } }`)
	Declaration[] eagerMerges; // (merged versions of variables whose versions in the branch have no known dependency, which values merged after them depend on instead, see `Scope.merge`)
	static if(language==silq) Q!(Declaration,Expression,Expression)[] entryConversions; // (of a loop body: the variables from outside whose types the loop weakens at its start, with their types before the loop and in it, which the interpreter converts before the first iteration, see `ast.semantic_.recordLoopEntryConversions`)
	Q!(VarDecl,Expression)[] mergeWitnesses; // (the `const` locals that the merge declares in the enclosing scope for the locals of the branches that the types of the merged variables mention, with their values in this branch, see `Scope.merge`)
	Id[] mergeWitnessNames; // (the names of those of the analysis that this one is a copy of, see `ast.semantic_.mergeBranches`)
	Id[] mergeWitnessVars; // (the merged variables of those witnesses, see `Scope.mergeWitnesses`)
	Id[] mergeWitnessOf; // (the merged variables of the `mergeWitnesses`)
	SetX!Id keptValues; // (the variables whose versions the merge of this branch merges although they all keep the value from before the conditional: a `return` on another path consumed it, which gives the branches new versions, e.g., `a` for `if k { } else { if l { return a; } }`; the merged versions do not depend on each other all the same, see `unknownAfterMerge` in `Scope.merge`)
	bool keptAfterAbort=false; // (no branch returns: an abort on some path consumed them, whose conditional the code after it continues, e.g., `a` for `if k { } else { if l { x:=(a,b); assert(false); } }`, see `ast.semantic_.statementSemanticImpl(IteExp)`)
	Q!(Declaration,LastUse,size_t)[] outerConsumptions; // (of versions of variables of the enclosing scope, with the same numbers)
	bool interleave=false; // (the code generator interleaves the statements of the branches, see `checkBranchOrder`)
	bool keptContinued=false; // (the merge continued dependencies on versions of variables that all branches keep, see `keptValues`: the code generator interleaves the code after the conditional with the branches, where the uncomputations recompute values from their versions from before the split, see `interleaveBranches` in hqir.d)
	bool returningConditional=false; // (in a loop body, a branch of the conditional returns on some path, and the code after the conditional does not continue the other branch: a `return` does not end the branch, see `dropsClassicalAtReturn`)
	bool loweredReturns=false; // (`returningConditional`, but not in the body of a `do`-`while` loop: `--remove-loops` lowers the returns to assignments of the result, of a flag and of dummy values for what they consume, so that the branches reach the merge, see `erpLoopExplicit`)
	bool returnsOnSomePath=false; // (no eager merges, see `eagerIds` in `Scope.merge`)
	@property bool leavesByReturn(){ return (isBranch&&returnsBeforeContinuation||completesNoIteration)&&returnsOnSomePath||abortsInLoop; } // (also a loop body; it never reaches its end, and returns on some path, or aborts in a loop, as decided before its analysis: in a loop, its consumptions do not come before the later iterations nor the code after the loop)
	bool abortsInLoop=false; // (`abortsOnEveryPath` for a branch in a loop body)
	bool abortsOnEveryPath=false; // (by `assert(false)`, decided before its analysis, where the code after the conditional continues the other branch, see `ast.semantic_.statementSemanticImpl(IteExp)`, or under quantum control, where the code generator does not split what only it consumes, see `Scope.passesThrough`: its consumptions of variables from outside do not change the dependencies in the other branch, as at its abort, see `splitForDivergingSibling`)
	bool returnsBeforeContinuation=false; // (on every path, under classical control, decided before its analysis, where the code after the conditional continues the other branch, see `ast.semantic_.statementSemanticImpl(IteExp)`: as for `abortsOnEveryPath`, its consumptions of variables from outside do not change the dependencies in the other branch)
	bool completesNoIteration=false; // (a loop body that aborts or returns on every path, decided before its analysis, not of a `do`-`while` loop, see `ast.semantic_.FixedPointIterState.makeScopes`: the loop runs it at most once, as the conditional for the first iteration that `--remove-loops` lowers it to; as for `abortsOnEveryPath`, its consumptions of variables from outside do not change the dependencies for the code after the loop, which only runs where the loop does not run its body, and a return in it forgets the variables from outside on entry of the body, as in a branch, see `LastUse.forgettableAtSplit`)
	bool returningBeforeContinuation=false; // (it returns on every path, or aborts on every path, see `ast.semantic_.statementSemanticImpl(IteExp)`, and the code after the conditional continues the other branch, see `NestedScope.continuedLog`; or a loop body that aborts on every path, see `ast.semantic_.finalizeLoopIteration`)
	bool returns=false; // (on every path, see `returnsOnEveryPath`)
	static if(language==silq) AbortingBranchEnd loweredLoopEnd; // (the end of the branch after a loop that does not exit normally, as without its lowering, see `restoreBeforeLoop` and `abortingBranchEnd`)
	bool keepConstLocals=false; // (not forgotten when merging, e.g., for a `with` transformation)
	static if(language==silq) bool isReturnFacts=false; // (without code: `facts` are all facts that are visible at a `return`, see `ReturnedValue`)
	Fact[] facts; // (established for the code of this scope from where they are added on: by the condition of a branch or of the body of a `while` loop, by `assert`, or by the condition of a conditional in this scope whose other branch diverges, see `ast.semantic_.conditionFacts`; the types of the expressions analyzed in a scope where facts are visible have their uses of the variables that those facts relate at that scope, see `ast.semantic_.rescope`, and comparisons of types replace those variables by the representatives of their classes and compare the other values that the facts equate through their classes, see `ast.semantic_.factSubstitution`; where paths join, the types do not keep such uses, see `ast.semantic_.sanitize`)
	Object factClasses; // (the classes of the facts that the last comparison at this scope used, for the next ones with the same facts, see `ast.semantic_.factClasses`)
	SetX!Id loopChanged; // (of the body of a loop and of its entry scope: the names of the variables that the loop may change, see `ast.semantic_.loopChangedNames`, whose facts from outside of the loop do not hold in it, as its body sees the versions that it changes as those from before the loop, see `visibleFacts`)
	static if(language==silq) SetX!Id loopRefreshed; // (of the body of a loop: those of `loopChanged` whose variables the loop only computes again with the same values, see `ast.expression.ComponentRefresh`)
	bool loopFinalPass=false;
	bool speculative=false,cutShort=false;
	bool skipsNeverTaken=false,skippedNeverTaken=false,dropsNeverTaken=false; // (an iteration of the analysis of a loop body that can skip, or has skipped, branches that cannot run in it, see `ast.semantic_.skipNeverTaken`; one after those that analyze all branches, see `ast.semantic_.LoopIterations`)
	bool neverTaken=false; // (it has branches that cannot run in it, which it did not skip)
	bool loopDeferredSpecificityCheck=false;
	override @property bool inferenceMode(){
		if(isLoopBody && !loopFinalPass) return true;
		return parent.inferenceMode;
	}
	override Annotation restriction(ref FunctionDef reason){
		FunctionDef parentReason=null;
		auto parentRestriction=super.restriction(parentReason);
		if(restriction_<parentRestriction){
			reason=parentReason;
			return parentRestriction;
		}
		return restriction_;
	}
	override RestrictionCause restrictionCause(Annotation annotation){
		if(restrictionCause_&&restriction_>=annotation) return restrictionCause_;
		return super.restrictionCause(annotation);
	}
	static if(language==silq) Scope typeBoundary=null; // (of a `let` expression within a type: the scope in which the analysis of the type started)
	BlockScope substitutedFrom=null; // (a copy that a substitution made to remap the declarations in the lists of the scope that still declares them, see substituteBlockCompound)
}

static if(language==silq)
bool consumesOutsideType(Declaration decl,Scope boundary){ // (a type cannot consume variables declared outside of it, also through the versions that splits and merges derive from them)
	if(!boundary||!decl||decl.isToplevelDeclaration()) return false;
	bool outside(Declaration d){
		auto cs=d.canonicalSource.scope_;
		if(cs&&(cs is boundary||!cs.isNestedIn(boundary))) return true;
		if(d.splitFrom&&outside(d.splitFrom)) return true;
		foreach(m;d.mergedFrom) if(outside(m)) return true; // (e.g., after a branch that consumed it)
		return false;
	}
	return outside(decl);
}

class TypeScope: BlockScope{
	Scope origin; // the scope at the call site
	LetExp reanalyzed; // (the substituted `let` expression analyzed in this scope, see ast.substitute.reanalyzeLet)
	MapSX!(Id,Declaration) freeDecls; // (the free variables of an analyzed copy, for parts that the analysis copies without meanings)
	this(Scope origin){
		super(null);
		this.origin=origin;
	}
	override @property ErrorHandler handler(){ assert(origin,"TypeScope without origin"); return origin.handler; }
	override @property bool inferenceMode(){ return false; }
	override Annotation restriction(ref FunctionDef reason){
		if(origin) return origin.restriction(reason);
		return restriction_;
	}
	override RestrictionCause restrictionCause(Annotation annotation){
		if(origin) return origin.restrictionCause(annotation);
		return RestrictionCause.init;
	}
	override Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		if(auto decl=lookupHereFrom(ident,rnsym,origin,failures)) return decl;
		if(auto decl=freeDecls.get(ident.id,null)) return decl;
		if(this.origin) if(auto top=this.origin.getTopScope()) return top.lookupImpl(ident,rnsym,lookupImports,kind,origin,failures); // (e.g., a prelude function used by a reversed `with` transformation)
		return null; // note: free identifiers carry their own scopes
	}
	override bool isNestedIn(Scope rhs){ return rhs is this || (parent && parent.isNestedIn(rhs)); }
	override FunctionDef getFunction(){ return origin?origin.getFunction():null; } // TODO: ok?
	override DatDecl getDatDecl(){ return origin?origin.getDatDecl():null; } // TODO: ok?
	override NestedScope[] getSiblingScopes(){ return siblingScopes; }
	override int outerDeclProps(scope int delegate(ref DeclProps) dg){ return 0; }
	override Declaration consumeImpl(Declaration odecl,Declaration ndecl,ref Expression type,bool remove,Identifier use,Expression consumedComponent=null,bool splitting=false)in{
		assert(odecl is ndecl||!remove);
	}do{
		if(this is odecl.scope_) return super.consumeImpl(odecl,ndecl,type,remove,use,consumedComponent,splitting);
		return null;
	}
	protected override bool insertCaptureImpl(Identifier id,Declaration meaning,Expression type,Scope outermost){
		if(this is outermost){
			if(!lastUses.get(meaning,true))
				lastUses.definition(meaning,null);
			return true;
		}
		lastUses.definition(meaning,null);
		return parent?parent.insertCaptureImpl(id,meaning,type,outermost):false;
	}
}

struct TypeTransition{
	Scope target;
	Scope localRoot;
	SetX!Id taken;
	MapSX!(Declaration,Declaration) declMap;
	SetX!Scope codScopes;
	MapSX!(Declaration,Scope) declRegion;
	MapSX!(Scope,TypeScope) scopes;

	Id freshName(Id b){
		auto nb=b;
		do nb=nb.apos; while(nb in taken);
		taken[nb]=[];
		return nb;
	}

	TypeScope mapScope(Scope sc){
		if(auto p = scopes.getPtr(sc)) return *p;
		auto ts=new TypeScope(target);
		scopes[sc]=ts;
		if(auto parent=sc.parentScope())
			if(parent in codScopes)
				ts.parent=mapScope(parent);
		return ts;
	}
}
class AggregateScope: NestedScope{
	this(Scope parent){ super(parent); }
	override bool allowsLinear(){
		return false; // TODO!
	}
}
