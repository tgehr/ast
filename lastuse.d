// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.lastuse;
import astopt;
import util: SetX, MapX, MapSX, IdMapSX;
import util.tuple:Q=Tuple,q=tuple;

import std.range, std.algorithm, std.conv, std.format;
import ast.expression,ast.type,ast.declaration,ast.scope_;

private bool isWritten(Expression parent){ // (a `forget` that the program states, see `ForgetExp.written`)
	auto fe=cast(ForgetExp)parent;
	return fe&&fe.written;
}
bool canAddForget(Expression e){
	if(auto le=cast(LetExp)e)
		return !!le.isForward(true);
	if(auto ce=cast(CompoundExp)e) // (`[stmt]` or `[stmt, forget(...)]`)
		return !ce.blscope_&&(ce.s.length==1||ce.s.length==2&&cast(ForgetExp)ce.s[1]&&!(cast(ForgetExp)ce.s[1]).val);
	return false;
}

Identifier addForget(Expression e,Declaration decl,Scope sc){
	Identifier addToCompound(CompoundExp ce){
		assert(!ce.blscope_);
		if(ce.s.length==1){
			ForgetExp makeForget(){
				auto tpl=new TupleExp([]);
				tpl.loc=e.loc;
				tpl.constLookup=false;
				tpl.type=unit;
				tpl.setSemCompleted();
				auto fe=mk!ForgetExp(e.loc,tpl,null);
				fe.constLookup=true;
				fe.type=unit;
				fe.setSemCompleted();
				return fe;
			}
			ce.s~=makeForget();
		}
		assert(ce.s.length==2);
		auto fe=cast(ForgetExp)ce.s[1];
		assert(fe&&!fe.val);
		auto id=mk!Identifier(e.loc,decl.getId);
		id.scope_=sc;
		id.meaning=decl;
		id.byRef=true;
		id.constLookup=false;
		id.type=id.typeFromMeaning;
		import ast.semantic_:propErr;
		propErr(decl,id);
		id.setSemCompleted();
		auto tpl=cast(TupleExp)fe.var;
		if(!tpl){ // (`forget` in the source, e.g., `let{ x:=e; forget(y); } in x`)
			tpl=new TupleExp([fe.var]);
			tpl.loc=fe.var.loc;
			tpl.constLookup=false;
			tpl.type=fe.var.type?tupleTy([fe.var.type]):null;
			if(fe.var.isSemError()||!tpl.type) tpl.setSemForceError();
			else tpl.setSemCompleted();
			fe.var=tpl;
		}
		tpl.e~=id;
		if(id.type&&tpl.type){
			tpl.type=tupleTy(tpl.e.map!(e=>e.type).array); // TODO: avoid quadratic scaling
        }else tpl.type=null;
		assert(id.type||id.isSemError());
		if(id.isSemError())
			tpl.setSemForceError();
		if(tpl.isSemError())
			fe.setSemForceError();
		if(fe.isSemError())
			e.setSemForceError();
		return id;
	}
	if(auto le=cast(LetExp)e){
		assert(!!le.isForward(true));
		return addToCompound(le.s);
	}
	if(auto ce=cast(CompoundExp)e)
		return addToCompound(ce);
	return null;
}

struct ContinuedEvent{ // (of the code after a conditional whose other branch returns, which runs as part of its branch, see `LastUse.noteContinued`)
	LastUse lu;
	Declaration consumed; // (of a consumption: the version that it consumes, whose version in the enclosing scope of the branches can differ for each of them, see `LastUse.outerVersion`)
	bool uncomputation;
}
final class ContinuedLog{ // (of the conditionals of a scope whose other branch returns: the code after them runs as part of the branches that continue, see `checkBranchOrder`)
	BlockScope[] branches;
	MapX!(BlockScope,size_t[]) starts; // (of the branches: the numbers of `events` before the code after their conditionals)
	ContinuedEvent[] events;
	size_t[] uncomputations; // (the indices of the uncomputations in `events`)
	MapX!(LastUse,size_t[]) indices; // (of the events of each last use)
	MapX!(BlockScope,size_t) numbers; // (of the branches, in the order in which they were added)
	SymbolTable initial; // (the table of the scope when the log was created)
	MapX!(Declaration,size_t) createdAt; // (the number of branches when a version of a variable of the scope that is not in `initial` was added to its table: a version added after a branch is part of the code after its conditional, see `checkBranchOrder`)
	MapX!(NestedScope,size_t) scopeCreatedAt; // (the number of branches when a nested scope of the scope was opened, as for `createdAt`)
	size_t[] startsOf(Scope b){ // (of a branch that the code after its conditional continues, or none)
		auto bs=cast(BlockScope)b;
		return bs?starts.get(bs,null):null;
	}
	private size_t[] horizons; // (by the numbers of the branches, see `window`)
	private size_t horizonsAt=size_t.max; // (the number of events for `horizons`)
	Q!(size_t,size_t) window(BlockScope b){ // (of the events that can mention a version from before the split of `b`: the later events consume, and their uncomputations depend on, versions that the code after the conditional creates)
		if(horizonsAt!=events.length||horizons.length!=branches.length) computeHorizons(cast(NestedScope)b.parent);
		auto start=starts[b][0];
		return q(start,max(start,horizons[numbers[b]]));
	}
	private void computeHorizons(NestedScope nsc){
		horizons=new size_t[](branches.length);
		static Declaration generic(Declaration d,NestedScope nsc){ // (`LastUse.outerVersion` for the branches that do not contain `d` and that its version is not merged from, also through the code after nested conditionals whose other branch returns)
			d=LastUse.climbInto(d,nsc,true);
			if(d&&d.scope_&&d.scope_ !is nsc&&nsc.isNestedIn(d.scope_)) d=nsc.getSplit(d);
			return d&&d.scope_ is nsc?d:null;
		}
		foreach(i,ref e;events){
			auto first=size_t.max; // (the number of the first branch that the event can mention a version from before the split of)
			void note(Declaration v){ if(v) first=min(first,createdAt.get(v,0)); }
			void visit(Declaration d){ // (the version that a consumption consumes, or a dependency of an uncomputation)
				note(generic(d,nsc));
				void special(Scope sc){ // (the branch that contains `sc`, for which the outer version can differ)
					for(;sc&&sc.parentScope() !is nsc;sc=sc.parentScope()){}
					if(auto bs=cast(BlockScope)sc) if(startsOf(bs).length&&LastUse.outerVersion(d,bs,true)) first=min(first,numbers[bs]);
				}
				if(d.scope_&&d.scope_ !is nsc&&d.scope_.isNestedIn(nsc)) special(d.scope_);
				for(auto c=LastUse.climbInto(d,nsc,true);c&&c.scope_ is nsc&&LastUse.continuedMerge(c)&&c.mergedFrom[0].scope_;){ // (also the earlier conditionals whose branches the code after them continues, through the versions before the later ones, see `LastUse.outerVersion`)
					special(c.mergedFrom[0].scope_);
					auto m=c.mergedFrom[0];
					while(m&&m.scope_&&m.scope_ !is nsc&&m.scope_.isNestedIn(nsc)) m=LastUse.sourceVersion(m,true);
					if(!m||m is c||m.scope_ !is nsc) break;
					note(m); // (the version before the later one, which can be from before the splits of earlier conditionals)
					c=m;
				}
			}
			if(!e.uncomputation){ if(e.consumed) visit(e.consumed); }
			else if(!e.lu.dep.isTop) foreach(d;e.lu.dep.dependencies) visit(d);
			if(first<horizons.length) horizons[first]=i+1;
		}
		foreach(k;1..horizons.length) horizons[k]=max(horizons[k],horizons[k-1]);
		horizonsAt=events.length;
	}
}
private alias OutOfScope=Q!(Identifier,Identifier,Identifier,Scope,Scope,Declaration,bool); // (where a variable goes out of scope, the implicit `dup` before that, the consumption that causes it, the scope of the consumption (its path), that of the last use that goes out of scope, the version that goes out of scope, and whether the walk has yet to reach the consumption in its branch, see `LastUse.updateDependenciesOnConsumptionLocal`)
final class LastUse{
	private this(LastUse.Kind kind,Scope scope_,Declaration decl,Identifier use,Expression parent){
		this.kind=kind;
		this.scope_=scope_;
		this.decl=decl;
		this.use=use;
		this.parent=parent;
	}
	private this(LastUse.Kind kind,Scope scope_,Declaration decl,Identifier use,Expression parent,NestedScope[] nestedScopes){
		this(kind,scope_,decl,use,parent);
		this.nestedScopes=nestedScopes;
	}
	override string toString(){
		string r="LastUse(";
		static foreach(i,alias m;this.tupleof){
			static if(!is(typeof(m):LastUse)){
				static if(i) r~=",";
				r~=text(m);
			}
		}
		r~=")";
		return r;
	}
	LastUse dup(){
		// copies all fields; reference fields (decl, scope_, links, nested
		// scopes) still refer to the original graph—callers remap them as
		// needed (see LastUses.remapFrom)
		auto r=new LastUse(kind,scope_,decl,use,parent,nestedScopes.dup);
		r.constBlock=constBlock;
		r.dep=dep;
		r.depAtSplit=depAtSplit;
		r.forwardTo=forwardTo;
		r.constConsume=constConsume;
		r.prevImplicitDup=prevImplicitDup;
		r.splitFrom=splitFrom;
		r.splitSource=splitSource;
		r.prev=prev;
		r.next=next;
		r.index=index;
		r.consumedComponent=consumedComponent;
		r.constBlocksAllow=constBlocksAllow;
		r.loopGuard=loopGuard;
		r.discarded=discarded;
		r.atSplit=atSplit;
		r.time=time;
		r.consumedAt=consumedAt;
		return r;
	}
	enum Kind:ubyte{
		definition,
		constPinned,
		lazySplitSink,
		lazySplit,
		lazyMerge,
		synthesizedForget,
		implicitDup,
		constUse,
		consumption,
		capture,
		marker, // (of a nesting in the list of the last uses, see `LastUses.Batch`)
		temporary, // (the uncomputation of an expression in a `const` position, `parent`, see `LastUses.temporary`)
		taken, // (the transformation of a component replacement takes a component, see `LastUses.taken`)
	}
	Kind kind; // TODO: sum type?
	bool discarded=false; // (from an analysis that was discarded, see `restoreSnapshot`)
	bool fromDiscardedAnalysis(){ // (also in a nested scope of an analysis that was discarded, e.g., of the body of a loop before its lowering, see `Scope.restoreStateSnapshot`, or of an iteration of the analysis of a loop body before the last one)
		if(discarded) return true;
		for(auto nsc=cast(NestedScope)scope_;nsc;nsc=nsc.lastUses.parent?cast(NestedScope)nsc.parent:null){
			if(nsc.lastUses.discarded) return true;
			if(auto bs=cast(BlockScope)nsc) if(bs.supersededIteration) return true;
		}
		return false;
	}
	bool atSplit=false; // (a forget of a version that is not used after its split, which uncomputes it there)
	bool loopGuard=false; // (a use in a `while` condition, which is also evaluated on the path that exits the loop)
	bool cancelableRecorded=false; // (see `recordCancelable`; with the flags together, a `LastUse` fits into the 368-byte size class of the GC)
	import std.bitmanip:bitfields;
	mixin(bitfields!(
		bool,"chainPinned",1, // (`pin` pinned the last uses that it forwards to and is split from, which stay pinned: they need not be visited again)
		bool,"splitsPinned",1, // (`LastUses.pin` pinned the last uses of this version and of the versions that its declaration was split into before it, see there)
		bool,"constBlocksAllow",1, // (see `noteConstBlocksAllow`)
		ubyte,"",5
	));
	bool consuming=false; // (while `consume` consumes it, see `cancelImplicitDup`)
	size_t time,consumedAt; // (in the order of the analysis, see `LastUses.tick`)
	size_t walkMark; // (the walk of `updateDependenciesOnConsumptionLocal` that visited it last, see there)
	static bool isBranch(Scope sc){ auto bs=cast(BlockScope)sc; return bs&&bs.isBranch; }
	static bool inBranch(Scope sc){ // (or nested in one)
		for(auto nsc=cast(NestedScope)sc;nsc;nsc=cast(NestedScope)nsc.parent) if(isBranch(nsc)) return true;
		return false;
	}
	static bool interleavable(Scope sc){ auto bs=cast(BlockScope)sc; return bs&&bs.isBranch; } // (the code generator can interleave the statements of the branches of its conditional, see `checkBranchOrder`; also in a loop body where a branch returns on some paths, whose returns `--remove-loops` lowers, see `erpLoopExplicit`)
	Scope scope_;
	Declaration decl=null;
	Identifier use=null;
	Identifier[] constBlock;
	Expression parent=null;
	auto dep=Dependency(true);
	auto depAtSplit=Dependency(true); // (of a version in a branch: its dependency at the split, which the consumptions in the branches do not change)
	LastUse forwardTo=null;
	LastUse constConsume=null;
	LastUse prevImplicitDup=null;
	BlockScope[] noted; // (the branches that record it as an event, see `noteBranchEvent`)
	LastUse splitFrom=null;
	LastUse splitSource=null;
	NestedScope[] nestedScopes;
	NestedScope[] nestedAfter;
	LastUse prev=null,next=null;
	size_t index; // (in the order the last uses of the scope were added)
	Expression consumedComponent=null; // (a consumption allowed because this specific component is not borrowed)

	private bool mentions(Declaration x,bool below){ // (whether the walks of `updateDependenciesOnConsumptionLocal` substitute `x`, or a version split from `x`, here, see `LastUses.mayReceive`)
		bool has(ref Dependency d){
			if(!below) return x in d.dependencies;
			foreach(y;d.dependencies) if(y !is x&&y.isSplitFrom(x)) return true;
			return false;
		}
		if(has(dep)||has(depAtSplit)) return true;
		foreach(ref c;cancelable) if(has(c[1])) return true;
		return false;
	}
	bool isConsumption(){
		if(!!kind.among(Kind.consumption,Kind.synthesizedForget)) return true;
		if(forwardTo) return forwardTo.isConsumption();
		return false;
	}

	LastUse getSplitFrom()in{
		assert(kind==Kind.lazySplit);
	}do{
		if(splitFrom) return splitFrom;
		auto nsc=cast(NestedScope)scope_;
		assert(!!nsc);
		auto ndecl=nsc.parent.getSplit(decl);
		while(ndecl.splitFrom&&ndecl.splitFrom.scope_.isNestedIn(nsc.parent))
			ndecl=ndecl.splitFrom;
		auto plu=nsc.parent.lastUses.here(ndecl);
		assert(!!plu,text(ndecl," ",decl," ",nsc.parent.lastUses.lastUses," ",nsc.parent.lastUses.here(decl)," ",cast(void*)decl," ",cast(void*)ndecl));
		return splitFrom=plu;
	}

	static Declaration versionIn(Declaration decl,NestedScope nsc){
		foreach(d;decl.mergedFrom) if(d.scope_ is nsc) return d;
		foreach(d;decl.splitInto) if(d.scope_ is nsc) return d;
		return decl;
	}
	static bool isNontrivialMerge(Declaration decl,scope NestedScope[] nestedScopes){
		if(decl.isLinear()&&nestedScopes.length&&nestedScopes[0].siblingScopes.any!((s){ // (a branch that diverges used it, which pinned the version before the split, e.g., `v0` for `if k { if l { u:=!v0; forget(u); assert(false); } }`: the merge of the remaining branches decides where to forget it)
			if(!s.diverges||!isBranch(s)) return false;
			auto slu=s.lastUses.peek(versionIn(decl,s));
			while(slu&&slu.forwardTo) slu=slu.forwardTo;
			return slu&&slu.kind!=Kind.lazySplit;
		})) return true;
		return iota(nestedScopes.length).any!((i){
			auto nsc=nestedScopes[i];
			auto cdecl=decl;
			foreach(d;decl.mergedFrom) if(d.scope_ is nsc) cdecl=d;
			if(decl !is cdecl) return true;
			auto nlu=nsc.lastUses.peek(cdecl);
			if(!nlu) return false;
			while(nlu.forwardTo) nlu=nlu.forwardTo;
			if(nlu.kind!=Kind.lazySplit) return true;
			return false;
		});
	}
	static Forgettability getMergeForgettability(Declaration decl,scope NestedScope[] nestedScopes,bool forceHere,bool forceConsumed=false){
		//imported!"util.io".writeln("CAN FORGET MERGE: ",decl," ",cast(void*)decl.scope_," ",decl.mergedFrom," ",nestedScopes.map!(sc=>cast(void*)sc));
		return iota(nestedScopes.length).map!((i){
			auto nsc=nestedScopes[i];
			auto cdecl=versionIn(decl,nestedScopes[i]);
			//imported!"util.io".writeln("CHECKING: ",decl," ",nsc.lastUses.getForgettability(cdecl,forceHere,false)," ",nsc.lastUses.getForgettability(decl,forceHere,false)," ",nsc.lastUses.here(cdecl)," ",cdecl is decl);
			return nsc.lastUses.getForgettability(cdecl,forceHere,forceConsumed);
		}).fold!((a,b){
			auto r=min(a,b);
			if(r==Forgettability.none) return r;
			if(a==Forgettability.consumable||b==Forgettability.consumable) return Forgettability.consumable;
			return r;
		})(Forgettability.forgettable);
	}
	static bool canForgetMerge(Declaration decl,scope NestedScope[] nestedScopes,bool forceHere,bool forceConsumed){
		return getMergeForgettability(decl,nestedScopes,forceHere,forceConsumed)>=(forceConsumed?Forgettability.consumable:Forgettability.forgettable);
	}
	static bool mergesSameValue(Declaration decl,NestedScope nsc){ // (as `decl.isDerivedFrom(versionIn(decl,nsc).canonicalSource)`, but without going through the merges of the same value of all earlier conditionals)
		return decl.canonicalSource is versionIn(decl,nsc).canonicalSource;
	}
	static bool canCancelImplicitDupMerge(Declaration decl,scope NestedScope[] nestedScopes,bool unusedSplits=true){
		return iota(nestedScopes.length).map!((i){
			auto nsc=nestedScopes[i];
			if(!mergesSameValue(decl,nsc)) return false;
			auto cdecl=versionIn(decl,nestedScopes[i]);
			return nsc.lastUses.canCancelImplicitDup(cdecl)||unusedSplits&&nsc.lastUses.unusedSplitOfImplicitDup(cdecl); // (forgotten at the split)
		}).any;
	}

	void remove(){
		assert(!prev||prev.next is this);
		assert(!next||next.prev is this);
		if(prev) prev.next=next;
		if(next) next.prev=prev;
		if(prev) prev.nestedAfter~=nestedAfter;
		nestedAfter=[];
		prev=next=null;
	}
	void append(LastUse next)in{
		assert(!this.next);
		assert(!next.prev);
	}do{
		this.next=next;
		next.prev=this;
		// TODO: perform necessary updates
		//imported!"util.io".writeln("APPENDING: ",this," ⇒ ",next);
	}

	void pin(){
		if(chainPinned) return;
		if(forwardTo) forwardTo.pin();
		if(splitFrom) splitFrom.pin();
		chainPinned=true;
		if(isConsumption()) return;
		//imported!"util.io".writeln("PINNING: ",this);
		kind=Kind.constPinned;
	}
	void pinHere(){ // (not the versions it is split from)
		if(forwardTo) forwardTo.pinHere();
		if(isConsumption()) return;
		kind=Kind.constPinned;
	}

	private void removeFromUnusedSiblings(){
		auto nsc=cast(NestedScope)scope_;
		if(!nsc) return;
		foreach(sib;nsc.getSiblingScopes()){
			if(sib is nsc) continue;
			if(sib.rnsymtab.get(decl.getId,null) !is decl) continue;
			auto slu=sib.lastUses.here(decl);
			while(slu&&slu.kind==Kind.lazySplitSink) slu=slu.forwardTo;
			if(!slu||slu.kind!=Kind.lazySplit||slu.forwardTo) continue;
			sib.symtabRemove(decl);
			slu.markConsumed(null,false);
		}
	}
	private void markConsumed(Identifier theUse,bool isForget,bool fromNested=false,Expression component=null,bool copy=false,Scope from=null){ // (`copy`: of a version that an enclosing scope consumes; `from`: the nested scope that consumes it)
		if(!use) use=theUse;
		if(!consumedComponent&&use is theUse) consumedComponent=component; // (consumed by the same use)
		//imported!"util.io".writeln("MARKING CONSUMED: ",this," ",use?text(use.loc):"<?>");
		if(isConsumption()) return;
		auto unread=kind==Kind.definition&&!splitFrom&&!splitSource&&!decl.splitInto.length; // (no other dependency mentions the variable, see `updateDependenciesOnConsumptionLocal`)
		if(!from) from=scope_;
		if(splitSource&&splitSource.splitFrom)
			splitSource.splitFrom.markConsumed(theUse,false,true,component,false,from);
		if(splitFrom) splitFrom.markConsumed(theUse,false,true,component,false,from);
		if(isForget){
			assert(!dep.isTop);
			kind=Kind.synthesizedForget;
			scope_.noteDependencyResolved(dep);
		}else{
			kind=Kind.consumption;
			noteConstBlocksAllow();
			scope_.lastUses.noteConsumed(decl,scope_);
		}
		consumedAt=fromNested?scope_.lastUses.tick():time; // (a nested scope consumes it now)
		static if(language==silq) if(!fromNested&&!copy) noteBranchEvent();
		recordCancelable();
		if(fromNested&&isBranchSplit()) updateDependenciesOnConsumption(from); // (consumed in the nested scope `from`)
		else if(!unread||fromNested) updateDependenciesOnConsumptionLocal(!fromNested);
	}
	static if(language==silq)
	private void noteBranchEvent(){ // (for the order of the branches of the enclosing conditionals, see `checkBranchOrder`)
		auto outside=decl; // (the first version that `decl` derives from that is not in the branches noted so far, where the search for its outer version resumes for the next one, see `versionOutside`)
		void note(BlockScope bs){
			if(!isBranch(bs)) return;
			noted~=bs;
			auto p=cast(NestedScope)bs.parent;
			auto at=p&&p.continuedLog?p.continuedLog.events.length:0; // (the order with the events of the code after the conditional, if `bs` is continued there)
			if(kind==Kind.synthesizedForget) bs.uncomputations~=q(this,at);
			else{
				outside=versionOutside(outside,bs,true);
				if(auto outer=outerVersionFrom(outside,bs,true)) bs.outerConsumptions~=q(outer,this,at); // (also of the version that the code after a nested conditional whose other branch returns continues)
			}
		}
		for(auto nsc=cast(NestedScope)scope_;nsc;nsc=nsc.lastUses.parent?cast(NestedScope)nsc.parent:null){ // (not the scopes around a nested function, e.g., a lambda, whose analysis has its own order: its captures are their events)
			note(cast(BlockScope)nsc);
			if(nsc.continuedLog) noteContinued(nsc);
		}
	}
	static if(language==silq)
	private void noteContinued(NestedScope nsc){ // (as `note` of `noteBranchEvent` for each branch of `nsc.continuedLog`, at once: the outer version of a consumption for each of them is the one of the version that it consumes, see `checkBranchOrder`)
		auto log=nsc.continuedLog;
		ContinuedEvent e;
		e.lu=this;
		e.uncomputation=kind==Kind.synthesizedForget;
		if(!e.uncomputation) e.consumed=decl;
		auto i=log.events.length;
		log.indices[this]=log.indices.get(this,null)~i;
		if(e.uncomputation) log.uncomputations~=i;
		log.events~=e;
	}
	static bool continuedMerge(Declaration x){ // (of the code after a conditional whose other branches return, or whose branches all keep the version from before it, see `BlockScope.keptValues`)
		if(x.mergedFrom.length==1) return true;
		if(x.mergedFrom.length<2) return false;
		auto c=x.canonicalSource;
		return c !is x&&x.mergedFrom.all!(m=>m.canonicalSource is c);
	}
	private static bool leavesDoWhile(Declaration x){ // (the version after a `do`-`while` loop, which has the value of the one at the end of the last iteration)
		static if(language==silq){
			auto bs=x.mergedFrom.length==1?cast(BlockScope)x.mergedFrom[0].scope_:null;
			return bs&&bs.isDoWhileExit;
		}else return false;
	}
	private static Declaration sourceVersion(Declaration x,bool continued){ // (`continued`: also the version of the branch that the code after a nested conditional whose other branch returns continues, and a version of a branch of a nested conditional whose branches all keep it, see `continuedMerge`)
		return x.splitFrom?x.splitFrom:continued&&continuedMerge(x)?x.mergedFrom[0]:null;
	}
	private static Declaration climbInto(Declaration d,Scope parent,bool continued=false){ // (the version of the variable in `parent` that `d` is split from, if `d` is in a nested scope; `continued`: also through the code after nested conditionals whose other branch returns, see `sourceVersion`)
		while(d&&d.scope_&&d.scope_ !is parent&&d.scope_.isNestedIn(parent)) d=continued?sourceVersion(d,true):d.splitFrom;
		return d;
	}
	private static bool splitByConditional(Declaration d,NestedScope sc){ // (`d` is the version from before the split of the conditional of the branch `sc`)
		return d.splitInto.any!(x=>x.scope_&&sc.getSiblingScopes().any!(s=>x.scope_.isNestedIn(s)));
	}
	private static Declaration versionOutside(Declaration d,Scope sc,bool continued){ // (the first version that `d` derives from that is not in `sc`, see `sourceVersion`; the versions before it are in the scopes around `sc` as well)
		while(d&&d.scope_&&d.scope_.isNestedIn(sc)) d=sourceVersion(d,continued);
		return d;
	}
	static Declaration outerVersion(Declaration d,NestedScope sc,bool continued=false){ // (the version of a variable of the enclosing scope of `sc` that `d` is split from, or that is split from `d`; `continued`: also through the code after nested conditionals whose other branch returns)
		return outerVersionFrom(versionOutside(d,sc,continued),sc,continued);
	}
	private static Declaration outerVersionFrom(Declaration d,NestedScope sc,bool continued){ // (`outerVersion` for a version that is not in `sc`, see `versionOutside`)
		d=climbInto(d,sc.parent,continued); // (in the code after the conditional, see `NestedScope.continuedLog`, also after a nested conditional there whose other branch returns, e.g., `a` for the forget of `v0` in `if k { if m { x:=(a,true); assert(false); } w:=dup(v0); assert(false); }` after `if !k { y:=(a,true); assert(false); }`)
		while(continued&&d&&d.scope_ is sc.parent&&continuedMerge(d)&&d.mergedFrom[0].scope_ !is sc&&d.mergedFrom[0].scope_&&d.mergedFrom[0].scope_.isNestedIn(sc.parent)&&!splitByConditional(d,sc)){ // (merged after a later conditional whose other branch returns, which the code after the conditional of `sc` continues as well: the version before it, e.g., `a` for `forget(v0)` in `if k { … assert(false); } if l { … assert(false); } forget(v0);`; not through the merge of an earlier conditional, e.g., `a` for an uncomputation in a branch of `if !k { … } else { … }` after `if k { … assert(false); }`)
			auto m=d.mergedFrom[0];
			while(m&&m.scope_&&m.scope_ !is sc.parent&&m.scope_.isNestedIn(sc.parent)) m=sourceVersion(m,continued);
			if(!m||m is d||m.scope_ !is sc.parent) break;
			d=m;
		}
		if(d&&d.scope_ is sc.parent&&d.mergedFrom.length==1&&d.mergedFrom[0].scope_ is sc){ // (the version of the branch, which the code after the conditional continues)
			d=d.mergedFrom[0];
			d=versionOutside(d,sc,continued); // (also through a nested conditional that the branch continues, e.g., `a` for `v0` in `if k { if l { x:=(a,true); assert(false); } } else { a:=X(a); … assert(false); } forget(v0);` after `v0:=dup(a);`)
		}
		if(d&&d.scope_&&d.scope_ !is sc.parent&&sc.parent.isNestedIn(d.scope_)) d=sc.parent.getSplit(d); // (a version from further out)
		return d&&d.scope_ is sc.parent?d:null;
	}
	static bool leavingBody(Scope sc){ // (of a loop that runs at most once: it returns on some path and never reaches its end)
		static if(language==silq){
			auto bs=cast(BlockScope)sc;
			return bs&&bs.isLoopBody&&bs.leavesByReturn;
		}else return false;
	}
	static BlockScope splitBranch(LastUse lu){ // (the innermost branch that splits the variable from its enclosing scope, through blocks that run once; or a loop body that runs at most once)
		for(auto nsc=cast(NestedScope)lu.scope_;nsc;nsc=cast(NestedScope)nsc.parent){
			auto bs=cast(BlockScope)nsc;
			auto leaving=leavingBody(nsc);
			if(!bs||bs.isLoopBody&&!leaving||bs.isLoopEntry||bs.isLoopReset) return null;
			if((bs.isBranch||leaving)&&outerVersion(lu.decl,bs)) return bs;
		}
		return null;
	}
	Q!(LastUse,Dependency)[] cancelable; // (last uses that could have been cancelled when this consumption happened, with their dependencies at that time)
	private void recordCancelable(){ // (only those that depend on `decl` indirectly, the others are cancelled directly)
		if(cancelableRecorded) return; // (an implicit `dup` that is cancelled later consumes at the time of the `dup`)
		cancelableRecorded=true;
		static bool version_(Declaration x,Declaration y){ return x is y||x.isSplitFrom(y)||y.isSplitFrom(x)||mergedVersion(y,x)||mergedVersion(x,y); } // (also a version that a merge has on one of its paths, e.g., the version of `w` before `if k { w:=X(w); }` for the merged one: through the `else` branch)
		// the versions `x` with `version_(x,y)` for some reached `y`, by the cases of `version_`:
		SetX!Declaration reached,reachedSplits,reachedMerged,reachedMergedSplits; // (the reached `y`, the versions they are split from, the versions `m` their merges have on their paths, and the versions those are split from)
		void reach(Declaration y){
			reached.insert(y);
			foreach(a;y.splitSequence) reachedSplits.insert(a);
			foreach(m;y.mergedFrom){
				reachedMerged.insert(m);
				foreach(a;m.splitSequence) reachedMergedSplits.insert(a);
			}
		}
		bool versionOfReached(Declaration x){
			if(x in reachedSplits||x in reachedMergedSplits) return true; // (`y.isSplitFrom(x)`, or `m.isSplitFrom(x)` for `mergedVersion(y,x)`)
			foreach(a;x.splitSequence) if(a in reached||a in reachedMerged) return true; // (`x.isSplitFrom(y)`, or `x.isSplitFrom(m)` for `mergedVersion(y,x)`)
			foreach(m;x.mergedFrom){ // (`mergedVersion(x,y)`)
				if(m in reachedSplits) return true; // (`y.isSplitFrom(m)`)
				foreach(a;m.splitSequence) if(a in reached) return true; // (`m.isSplitFrom(y)`)
			}
			return false;
		}
		reach(decl);
		LastUse[] indirect;
		auto candidates=scope_.lastUses.orderedCancelCandidates(scope_);
		for(bool changed=true;changed;){
			changed=false;
			foreach(d;candidates){
				auto lu=scope_.lastUses.here(d);
				while(lu.forwardTo) lu=lu.forwardTo;
				if(lu is this||lu.dep.isTop||d in reached) continue;
				bool viaReached=false,direct=false;
				foreach(x;lu.dep.dependencies) if(versionOfReached(x)){ viaReached=true; break; }
				if(!viaReached) continue;
				foreach(x;lu.dep.dependencies) if(version_(x,decl)){ direct=true; break; }
				if(!direct) indirect~=lu;
				reach(d);
				changed=true;
			}
		}
		foreach(lu;indirect) if(lu.canCancelImplicitDup()||lu.keepsMergeOfImplicitDup()||lu.kind==Kind.lazySplit&&lu.prevImplicitDup&&isBranch(lu.scope_)){ // (also the merge of a conditional with the implicit `dup` in a branch that a later use pins, e.g., `p` for `if c { m:=measure(p); } if p { w:=X(w); }`: cancelled on the path of that branch; and a version that the branch does not use yet, whose value an implicit `dup` before the split keeps, also one in a branch of an earlier conditional whose merge keeps it, e.g., `p` for `if c { m:=measure(p); } u:=!p; forget(u); if p { w:=X(w); }`: cancelled on the path of the branch)
			cancelable~=q(lu,lu.dep.dup);
			scope_.lastUses.noteMentions(this,lu.dep);
		}
	}
	static bool mergedVersion(Declaration d,Declaration x){ // (`x` is the version of `d` on one of the paths of the merge that defines `d`)
		return d.mergedFrom.any!(m=>m is x||m.isSplitFrom(x)||x.isSplitFrom(m));
	}
	private static bool onOtherPath(Scope a,Scope b){ // (in different branches of the same conditional)
		for(auto x=cast(NestedScope)a;x;x=cast(NestedScope)x.parent)
			for(auto y=cast(NestedScope)b;y;y=cast(NestedScope)y.parent)
				if(x.parent is y.parent) return x !is y&&x.getSiblingScopes().canFind(y);
		return false;
	}
	private void continueAfterBranches(ref MapX!(Id,OutOfScope[]) outOfScope){ // (the code after a conditional continues the paths of its branches: the uses there of versions that went out of scope in the branch, e.g., `v1` for `if c { if d { } else { a:=X(a); } t:=measure(v1); }` when the inner `else` branch forgets `v0` at the split)
		for(auto nsc=cast(NestedScope)scope_;nsc&&outOfScope.length;nsc=cast(NestedScope)nsc.parent){
			if(!isBranch(nsc)||nsc.diverges||!nsc.lastUses.nestedAt) return;
			auto par=nsc.parent;
			auto after=nsc.lastUses.lastLastUse?nsc.lastUses.lastLastUse.time:nsc.lastUses.nestedAt.time;
			void visit(LastUse start){
				for(auto lu=start;lu&&outOfScope.length;lu=lu.next){
					if(lu.time>after&&lu.decl&&lu.use&&!lu.use.isSemError()&&!(lu.use.scope_&&nsc.getSiblingScopes().any!(s=>lu.use.scope_.isNestedIn(s)))){ // (not the consumptions in the branches, which the enclosing scope records at the merge)
						auto id=lu.decl.getId;
						foreach(oos;outOfScope.get(id,null)){
							if(onOtherPath(lu.scope_,oos[3])) continue; // (not in another branch of the conditional of the consumption)
							if(Scope.divergesWithin(oos[3],nsc)) continue; // (not on a path that returns or aborts in the branch, which does not reach the code after the conditional, e.g., `x2:=(a,true)` in `if m { if l { x2:=(a,true); assert(false); } } t:=measure(v1);`)
							auto origin=oos[5];
							while(origin.splitFrom&&!(origin.scope_&&par.isNestedIn(origin.scope_))) origin=origin.splitFrom;
							if(lu.decl is origin||lu.decl.isDerivedFrom(origin)){
								import ast.semantic_:undefinedIdentifierError;
								lu.use.setSemForceError();
								lu.decl.setSemForceError();
								undefinedIdentifierError(lu.use,[new OutOfScopeDecl(lu.decl,oos[0],oos[2],oos[1])],lu.scope_);
								outOfScope.remove(id);
								break;
							}
						}
					}
					foreach(n;lu.nestedAfter){
						if(n.lastUses.discarded) continue;
						auto head=n.lastUses.lastLastUse;
						if(!head||head.time<=after) continue;
						while(head.prev) head=head.prev;
						visit(head);
					}
				}
			}
			auto at=nsc.lastUses.nestedAt;
			if(!at.prev&&!at.next&&at !is par.lastUses.lastLastUse) // (removed: `remove` moves the nested scopes to the last use before it)
				for(at=par.lastUses.lastLastUse;at&&!at.nestedAfter.canFind(nsc);at=at.prev){}
			if(at) visit(at.next);
		}
	}
	private static Identifier cancelUse(LastUse lu){ // (where `lu` goes out of scope if cancelled)
		if(lu.use) return lu.use;
		if(lu.splitFrom&&lu.prevImplicitDup) return lu.prevImplicitDup.use; // (a version in a branch, see `recordCancelable`)
		if(lu.constConsume) return cancelUse(lu.constConsume);
		foreach(nsc;lu.nestedScopes)
			if(auto nlu=nsc.lastUses.get(versionIn(lu.decl,nsc),true))
				if(auto r=cancelUse(nlu)) return r;
		return null;
	}
	static LastUse lostDependency(LastUse lu){ // (a last use, also of a version in a branch of a merge, whose dependency was lost through a known consumption, e.g., `x⊕=y` in `t:=x⊕c; if k==1 { u:=dup(t); x⊕=y; }`)
		while(lu.forwardTo) lu=lu.forwardTo;
		if(lu.dep.isTop&&lu.dep.lostVar) return lu;
		foreach(nsc;lu.nestedScopes)
			if(auto nlu=nsc.lastUses.get(versionIn(lu.decl,nsc),true))
				if(auto r=lostDependency(nlu)) return r;
		return null;
	}
	private bool forgottenOutside(){ // (by the same forget in an enclosing scope)
		if(!use) return false;
		for(auto lu=this;;){
			while(lu.forwardTo) lu=lu.forwardTo;
			if(!lu.splitFrom) return false;
			lu=lu.splitFrom;
			if(lu.isConsumption()&&lu.use is use) return true;
		}
	}
	private bool isBranchSplit(){
		return decl.splitFrom&&decl.splitFrom.splitInto.length>1&&decl.splitFrom.splitInto.canFind(decl);
	}
	private static bool leavesLoop(Scope from,Scope sc){ // (the code of `from` is in a branch in `sc` that never reaches its end, but returns on some path, see `BlockScope.leavesByReturn`: a loop with the body `sc` does not continue after it; or `sc` itself is such a body)
		static if(language==silq) if(leavingBody(sc)) return true;
		static if(language==silq)
			for(auto nsc=cast(NestedScope)from;nsc&&nsc !is sc&&nsc.isNestedIn(sc);nsc=cast(NestedScope)nsc.parent)
				if(auto bs=cast(BlockScope)nsc) if(bs.leavesByReturn) return true;
		return false;
	}
	private void updateDependenciesOnConsumption(Scope from=null){
		//imported!"util.io".writeln("UPDATING ALL: ",this);
		if(auto parent=decl.splitFrom){
			assert(parent.splitInto.canFind(decl));
			foreach(split;parent.splitInto){
				if(split !is decl&&(interleavable(split.scope_)||leavesLoop(from,scope_))&&(dep.isTop||dep.dependencies.length)) continue; // (the other branches keep the version from before the split, also where its dependency is known, as on their paths, see `checkBranchOrder`, unless it depends on no variable, which holds on every path; and so does the start of a loop whose body consumes the variable only on a path that returns)
				if(auto lu=split.scope_.lastUses.get(split,true)){
					if(auto source=lu.splitSource)
						lu=source;
					lu.updateDependenciesOnConsumptionLocal(true,parent.splitInto.length>1,this,from); // (including forgets in nested scopes of the branches)
				}
			}
		}else updateDependenciesOnConsumptionLocal();
	}
	private static bool isClassicalDecl(Declaration d){ // (it depends on quantum values only through control)
		import ast.semantic_:typeForDecl;
		auto ty=typeForDecl(d);
		return ty&&ty.isClassical();
	}
	private bool definedInScope(Declaration d){ // (also the versions that it is derived from, see `Declaration.derivedSequence`)
		SetX!Declaration visited;
		bool visit(Declaration x){ // (stops at the first one that is not, e.g., a version from before the split)
			if(!x.scope_||!x.scope_.isNestedIn(scope_)) return false;
			if(x in visited) return true;
			visited.insert(x);
			if(x.splitFrom&&!visit(x.splitFrom)) return false;
			return x.mergedFrom.all!visit;
		}
		return visit(d);
	}
	private bool readSplitAtDefinition(Declaration d,ref Dependency forgetDep){
		return readsSplitAtDefinition(scope_,decl,d,forgetDep);
	}
	static bool readsSplitAtDefinition(Scope scope_,Declaration decl,Declaration d,ref Dependency forgetDep,bool continued=false,scope bool delegate(Declaration) inContinuation=null,bool atMerge=false){ // (`atMerge`: at the merge of the branch `scope_`, which has the last versions of all variables; whether the definition of `d` in `scope_` reads a version of `decl` in it, and depends on it only that way; `continued`: see `outerVersion`; `inContinuation`: also the versions of the code after the conditional that continues `scope_`)
		bool version_(Declaration x,Declaration y){
			static bool derived(Declaration x,Declaration y,bool continued){
				for(;x;x=sourceVersion(x,continued||leavesDoWhile(x))) if(x is y) return true;
				return false;
			}
			return derived(x,y,continued)||derived(y,x,continued);
		}
		bool inScope(Declaration x){ return x.scope_&&x.scope_.isNestedIn(scope_)||inContinuation&&inContinuation(x); }
		SetX!Declaration visited;
		bool reads=false;
		bool present(Declaration x){ // (not consumed before the forget)
			if(forgetDep.isTop) return false;
			foreach(y;forgetDep.dependencies) if(version_(y,x)) return true;
			return false;
		}
		bool isOuter(Declaration x){ // (a value from before the split, possibly split further)
			for(;x;x=x.splitFrom) if(!inScope(x)) return true;
			return false;
		}
		static Declaration current(Declaration x){ // (a merged version from an earlier fixed-point iteration of a loop stands for the one its splits were moved to, see `fixLoopSplitMergeGraph`)
			while(x.splitInto.length&&x.splitInto[0].splitFrom&&x.splitInto[0].splitFrom !is x) x=x.splitInto[0].splitFrom;
			return x;
		}
		bool ok(Declaration x){ // (read by the definitions)
			x=current(x);
			if(atMerge) x=BranchSources.readVersion(x);
			if(isClassicalDecl(x)) return true;
			if(version_(x,decl)){
				reads=true;
				return true;
			}
			if(present(x)) return true; // (read at the forget, its definition is not undone)
			if(isOuter(x)){ // (only if it was consumed with a known dependency, which has to be read instead, e.g., `f` for `t:=dup(x)&f; forget(f); forget(t);` in a branch)
				if(x in visited) return true;
				visited.insert(x);
				if(atMerge) if(auto y=scope_.rnsymtab.get(x.getId,null)) if(!cast(DeadDecl)y&&BranchSources.unsplit(y) is BranchSources.unsplit(x)&&scope_.dependencyTracked(y)){ // (the branch has not changed it)
					auto dep=scope_.getDependency(y);
					if(!dep.isTop){
						foreach(z;dep.dependencies) if(version_(z,decl)||!ok(z)) return false;
						return true;
					}
				}
				auto lu=x.scope_?x.scope_.lastUses.get(x,true):null;
				while(lu&&lu.forwardTo&&!lu.kind.among(Kind.consumption,Kind.synthesizedForget)) lu=lu.forwardTo; // (e.g., the last use before a conditional, consumed in a branch)
				if(!lu||!lu.isConsumption()||lu.dep.isTop) return false;
				foreach(y;lu.dep.dependencies) if(version_(y,decl)||!ok(y)) return false;
				return true;
			}
			if(x in visited) return true;
			visited.insert(x);
			if(x.splitFrom) return ok(x.splitFrom);
			auto s=x.definitionSources;
			if(!s.known) return false;
			foreach(r;s.reads) if(!ok(r)) return false;
			foreach(c;s.consumes){ // (re-created by undoing the definition)
				if(isClassicalDecl(c[0])) continue;
				if(version_(current(c[0]),decl)) return false;
				if(isOuter(current(c[0]))){ // (its dependency has to be read instead)
					if(c[1].isTop) return false;
					foreach(y;c[1].dependencies) if(version_(y,decl)||!ok(y)) return false;
				}else if(!ok(c[0])) return false;
			}
			return true;
		}
		return ok(d)&&reads;
	}
	private void updateDependenciesOnConsumptionLocal(bool descend=true,bool fromBranch=false,LastUse consumption=null,Scope from=null){ // (`from`: the nested scope that consumes it, whose conditional updates the last uses in its branches with the dependency there)
		//imported!"util.io".writeln("UPDATING DEPENDENCIES FROM: ",this);
		// TODO: perform necessary updates
		auto cdep=dep.dup;
		if(!consumption) consumption=this;
		if(cdep.isTop&&consumption.use) cdep.lose(consumption.decl,consumption.use);
		auto start=next;
		if(splitFrom){
			if(fromBranch){ // (all last uses in the branch, including those merged from nested scopes)
				start=scope_.lastUses.lastLastUse;
				while(start&&start.prev) start=start.prev;
				if(!start) start=this;
			}else for(start=this;start&&start.prev&&start.prev.splitFrom;)
				start=start.prev; // TODO: this is a hack, would be better to insert lazy splits in dependency order
		}
		auto branch=cdep.isTop||consumption.dep.isTop?splitBranch(consumption):null; // (the uncomputations before the consumption keep their dependencies, see `checkBranchOrder`; also if the dependency was lost between the split and the consumption, e.g., of `t2` at `e⊕=t2` for the consumption of `t1` in `t1:=!d; t2:=!t1; if k=1{ d:=X(d); e⊕=t2; return (d,e,t1); }`)
		auto fromConditional=from&&(splitBranch(consumption)||leavesLoop(from,scope_))?from:null; // (not in loop bodies, whose next iterations come after the consumption, unless its branch returns)
		bool before(LastUse lu){ return branch&&lu.time<consumption.consumedAt&&lu.scope_.isNestedIn(branch)&&!(lu.kind==Kind.consumption&&(lu.consumedAt>=consumption.consumedAt||lu.consumesConst(consumption.consumedAt)))&&!(lu.use&&lu.use.implicitDup); } // (not consumptions of `const` variables and implicit `dup`s, whose variables are forgotten later, and not consumptions in nested scopes after the consumption)
		auto inNestedBranch=from&&(leavesLoop(from,scope_)||scope_.activeNestedScopes.any!(n=>isBranch(n)&&from.isNestedIn(n))); // (the consumption is in a branch of a nested conditional that is being analyzed, after the last uses of this scope and of its earlier nested scopes, or in a branch in a nested loop that returns)
		LastUse endAfterMerges(Declaration d,Scope sc){ // (the forget or consumption of the version `d` of `sc` after the merges of the branches around it, in the scope of the walk)
			for(auto nsc=cast(NestedScope)sc;nsc&&nsc !is scope_&&nsc.isNestedIn(scope_)&&isBranch(nsc)&&!nsc.diverges;nsc=cast(NestedScope)nsc.parent){
				auto merges=nsc.mergeLastUses.find!(m=>versionIn(m.decl,nsc) is d);
				if(merges.empty) return null;
				auto merge=merges.front;
				auto last=nsc.parent.lastUses.peek(merge.decl);
				if(!last) return null;
				if(last.isConsumption()) return !last.forwardTo&&last.time>=merge.time?last:null; // (not one that stands for one in a nested scope after it)
				if(last !is merge) return null; // (used after the merge)
				d=merge.decl;
			}
			return null;
		}
		bool goneBefore(LastUse lu){ // (the variable of an implicit `dup` is consumed or forgotten later, but before the consumption, e.g., `o` in `t:=(measure(o),measure(o)); y:=H(x);` for `o:=dup(x)`, also in another branch; or it continues into the conditional of the consumption, where the scope decides at the split into the branch, see `Scope.pushDependencies`, e.g., `p` for `t:=measure(p); if c { s:=measure(p); } else { x:=H(x); }` with `p:=dup(x)` in a branch)
			if(!(lu.use&&lu.use.implicitDup)) return false;
			if(inNestedBranch&&lu.time<consumption.consumedAt) return true;
			auto last=lu.scope_.lastUses.here(lu.decl);
			if(last&&!last.isConsumption()){ // (the version continues after the branch: through its merges, e.g., `v0` for `if l { u1:=!v0; forget(u1); } else { t2:=measure(v0); } u3:=!v0; forget(u3); a:=X(a);`)
				auto end=endAfterMerges(lu.decl,lu.scope_);
				return end&&end.consumedAt<consumption.time;
			}
			return last&&last !is lu&&last.isConsumption()&&last.time<consumption.consumedAt;
		}
		bool consumedBefore(LastUse prev){ // (the version of a last use that the walk could cancel is consumed later, but before the consumption, as for `goneBefore`, e.g., `v1` in the branch of `if c { t:=g(v1); x:=X(a); r:=measure(v1); s:=measure(v0); … }` with `v0:=dup(a); v1:=dup(v0); t1:=h(v1);`: its value does not depend on `a` through `v0` before its consumption)
			auto last=prev.scope_.lastUses.here(prev.decl);
			return last&&last !is prev&&!last.forwardTo&&last.isConsumption()&&last.time<consumption.consumedAt;
		}
		auto root=scope_.lastUses.root();
		auto mark=++root.numWalks,undoBase=root.walkUndo.length,endsBase=root.branchEnds.length; // (the last uses that this walk visited have `walkMark==mark`; a walk that starts during it restores the marks of the last uses that it visits when it ends)
		scope(exit){
			foreach_reverse(ref u;root.walkUndo[undoBase..$]) u[0].walkMark=u[1];
			root.walkUndo.length=undoBase;
			root.walkUndo.assumeSafeAppend();
			root.branchEnds.length=endsBase;
			root.branchEnds.assumeSafeAppend();
		}
		static bool splitRelated(Declaration x,Declaration d,Id id){ return x is d||x.getId==id&&(x.isSplitFrom(d)||d.isSplitFrom(x)); } // (`id`: the name of `d`, which its splits share)
		static void replaceVersions(ref Dependency dep,Declaration d,Dependency by,Identifier consumedAt=null){
			if(dep.isTop) return;
			Declaration[] xs;
			auto id=d.getId;
			foreach(x;dep.dependencies) if(splitRelated(x,d,id)) xs~=x;
			foreach(x;xs) dep.replace(x,by,consumedAt);
		}
		static bool hasVersion(ref Dependency dep,Declaration d){
			if(dep.isTop) return false;
			auto id=d.getId;
			foreach(x;dep.dependencies) if(splitRelated(x,d,id)) return true;
			return false;
		}
		MapX!(Id,OutOfScope[]) outOfScope; // (on each path where a variable goes out of scope)
		SetX!Id splitOutOfScope; // (those of versions in branches, see `recordCancelable`: also after the conditional of the consumption, which continues its path)
		size_t numPending; // (of the entries recorded at a last use that stands for a consumption in a branch of a nested conditional: not for the uses in that branch before the consumption, which the walk visits later)
		bool outOfScopeOnPath(Id id,Scope sc){ // (a consumption on the path of `sc` already made it unavailable)
			foreach(oos;outOfScope.get(id,null)) if(sc.isNestedIn(oos[3])) return true;
			return false;
		}
		static Scope enclosing(Scope a,Scope b){ // (the innermost scope that encloses both)
			for(auto sc=a;sc;sc=sc.parentScope()) if(b.isNestedIn(sc)) return sc;
			return null;
		}
		bool continues(Scope inner,Scope outer){ // (the path of `inner` continues in `outer`)
			for(auto sc=inner;sc&&sc !is outer;sc=sc.parentScope()) if(sc.diverges) return false;
			return true;
		}
		static bool mirrorsConsumption(LastUse lu){ // (a last use that only stands for the consumption of the one it forwards to or is split from, which the walk checks at its own position, e.g., the versions in a nested conditional of a variable forgotten at its last use before it)
			return lu.forwardTo?lu.forwardTo.isConsumption():lu.kind==Kind.consumption&&lu.splitFrom&&lu.splitFrom.isConsumption();
		}
		static Scope pathScope(LastUse lu){ // (for a last use that stands for a use in a branch of a nested conditional, that branch)
			return lu.forwardTo&&lu.use&&lu.use.scope_?lu.use.scope_:lu.scope_;
		}
		static LastUse endBefore(Declaration x,LastUse lu){ // (the forget or consumption of the version of `x` on the path of `lu`, before it)
			LastUse f=null;
			for(Scope sc=lu.scope_;sc&&!f;){ // (also of a version from before the nested scope)
				f=sc.lastUses.peek(sc.getSplit(x));
				auto nsc=cast(NestedScope)sc;
				sc=nsc&&sc.lastUses.parent?nsc.parent:null;
			}
			while(f&&f.kind==Kind.lazySplit&&f.splitFrom) for(f=f.splitFrom;f.forwardTo;f=f.forwardTo){} // (a version that continues into the nested scope: its last use before it)
			while(f&&f.kind==Kind.lazySplitSink&&f.forwardTo) f=f.forwardTo; // (also one that continues into later conditionals that do not use it: the last use that it stands for, e.g., `v1` for `m:=measure(v1); if k { } else { } a:=X(a); t:=measure(v2);`, as in straight-line code, see `throughEnds`)
			return f&&(!f.forwardTo||f.kind==Kind.consumption&&f.consumedAt<lu.time)&&f.kind.among(Kind.synthesizedForget,Kind.consumption)&&f.time<lu.time?f:null; // (also one that stands for the consumptions in the branches of a nested conditional before it, whose other branches forget their versions at their splits, e.g., `v1` for `if k { v1:=move(v1); assert(false); }` before `a:=X(a)`: the version ends there on every path that continues after the conditional)
		}
		Dependency throughEnds(Dependency d,LastUse lu){ // (through the forgets and consumptions on the path of `lu` before it, which can be decided after it records the dependencies, e.g., for `v2` in `v1:=X(dup(v0)); v2:=!v1; e:=v2; if k { a:=X(a); t:=measure(v2); } else { m:=measure(v1); }` with `v0:=!a`: its dependency at `a:=X(a)` is `v1`, which the branch forgets at the split; or with `m:=measure(v1);` instead of the conditional, which consumes `v1` when the forget of `v0` cancels the implicit `dup` there)
			if(d.isTop) return d;
			auto r=d.dup;
			SetX!Declaration seen;
			for(bool changed=true;changed&&!r.isTop&&!hasVersion(r,decl)&&!hasVersion(r,lu.decl);){
				changed=false;
				foreach(x;r.dependencies){
					if(x in seen) continue;
					seen.insert(x);
					auto f=endBefore(x,lu);
					if(!f) continue;
					replaceVersions(r,x,f.dep);
					changed=true;
					break;
				}
			}
			return r;
		}
		static LastUse onPath(LastUse lu){ // (for a last use that stands for a consumption in a branch of a nested conditional, that consumption: its dependency is the one on the path of the branch, which the walks of the consumptions in the other branches do not change, e.g., `v0` for `if k { t:=measure(v0); } else { a:=X(a); }` with `v0:=X(dup(a))`)
			if(pathScope(lu) is lu.scope_) return lu;
			auto clu=lu.use.scope_.lastUses.peek(lu.use.meaning);
			while(clu&&clu.use !is lu.use) clu=clu.forwardTo; // (through the splits into the nested scopes after it)
			return clu&&clu.isConsumption()?clu:lu;
		}
		static bool onPathOf(Declaration d,Declaration x){ // (`d` is `x` on one of the paths of its merges)
			return d is x||d.derivedSequence.canFind(x);
		}
		void cancelAtMerge(LastUse lu,Dependency prior){ // (the merge of a conditional makes the dependency unknown, while it is known at the end of the branch with the implicit `dup` that keeps the variable: the merge cancels the implicit `dup`, as for a dependency known before, see `Scope.cancelDup`, e.g., `p` for `if k { w:=X(w); } else { t:=measure(p); } ms+=measure(p);` with `p:=dup(cp)`)
			auto dup=lu.prevImplicitDup;
			if(!dup.use||lu.use.isSemError()||lu.decl.isSemError()||lu.decl.getId in outOfScope||lu.nestedScopes.length) return; // (not a merge, whose uses are in its branches)
			for(auto nsc=cast(NestedScope)dup.scope_;nsc&&!lu.scope_.isNestedIn(nsc);nsc=cast(NestedScope)nsc.parent){
				if(!isBranch(nsc)) continue;
				if(lu.use.scope_&&nsc.getSiblingScopes().any!(b=>lu.use.scope_.isNestedIn(b))) return;
				Q!(NestedScope,Dependency,Dependency)* end=null;
				foreach_reverse(ref e;root.branchEnds[endsBase..$]) if(e[0] is nsc){ end=&e; break; }
				Q!(NestedScope,Dependency,Dependency) atMerge;
				if(!end){ // (this walk starts at the merge, which the forget of `decl` cancels, so it does not visit the branches: the dependency at the end of the branch is the one at its last use there, unless the branch consumes what it depends on, and the one after the merge is the merged one, e.g., `v0` for `v0:=dup(a); v1:=dup(v0); if k { t:=measure(v1); } else { u:=!v0; forget(u); a:=X(a); } m:=measure(v1);`; or it starts after the conditional, where the dependency after the merge is the one at its start, e.g., the forget of `cp` at the split into the `else` branch of `if c { assert(false); } else { m:=measure(p); … }` after `if k { w:=X(w); } else { t:=measure(p); }` with `p:=dup(cp)`, as in straight-line code)
					if(nestedScopes.length){
						if(!nestedScopes.canFind(nsc)){
							if(nestedScopes.any!(b=>nsc.isNestedIn(b))) continue; // (a branch of a conditional in a branch of the merge: decided by the enclosing branch)
							return;
						}
					}else{
						if(nsc.getSiblingScopes().any!(b=>scope_.isNestedIn(b))) return; // (in a branch of the conditional, before its merge)
						if(dep.isTop&&dep.lostAt&&dep.lostAt.scope_&&!nsc.getSiblingScopes().any!(b=>dep.lostAt.scope_.isNestedIn(b))) continue; // (the dependency at the start is unknown by a consumption after the merge, not by the merge, e.g., of `a` in `if c { a:=move(a); assert(false); } else { m:=measure(v1); … }` after `if k { t:=measure(v1); } else { a:=X(a); return …; }` with `v0:=dup(a); v1:=dup(v0);`, which is not on the path of the use)
					}
					auto blu=nsc.lastUses.here(versionIn(decl,nsc));
					while(blu&&blu.forwardTo) blu=blu.forwardTo;
					if(!blu||blu.dep.isTop||blu.time>time) return;
					foreach(x;blu.dep.dependencies){ // (not consumed in the branch after the last use of `decl` there)
						auto cur=nsc.rnsymtab.get(x.getId,null);
						if(!cur) continue; // (not split into the branch)
						if(cast(DeadDecl)cur||cur !is x&&!cur.isSplitFrom(x)) return;
					}
					atMerge=q(nsc,blu.dep.dup,dep.dup);
					end=&atMerge;
				}
				if(!end) return;
				auto atEnd=prior.dup,afterMerge=prior.dup;
				replaceVersions(atEnd,decl,(*end)[1]);
				if(atEnd.isTop) return; // (on the path of the branch: see its consumptions)
				replaceVersions(afterMerge,decl,(*end)[2]);
				if(!afterMerge.isTop) continue; // (e.g., through the merge of an enclosing conditional)
				auto last=dup.scope_.lastUses.peek(dup.decl);
				while(last&&last.forwardTo) last=last.forwardTo;
				auto at=last?cancelUse(last):null;
				if(!at) at=dup.use;
				auto cause=mk!Identifier((cast(BlockScope)nsc).conditional.loc,(afterMerge.lostVar?afterMerge.lostVar:decl).getId);
				import ast.semantic_:undefinedIdentifierError;
				lu.use.setSemForceError();
				lu.decl.setSemForceError();
				auto kept=cause.id in (cast(BlockScope)nsc).keptValues;
				undefinedIdentifierError(lu.use,[new OutOfScopeDecl(lu.decl,at,cause,at is dup.use?null:dup.use,true,false,kept,kept&&(cast(BlockScope)nsc).keptAfterAbort)],lu.scope_);
				return;
			}
		}
		static Declaration continuedByMerge(LastUse c,NestedScope[] branches){ // (the merged version that has the value of the version of `c` on all paths that reach the merge of `branches`, which consume it only on paths that diverge, e.g., `a` for `if k { x:=(a,ms); assert(false); }`)
			foreach(s;c.decl.splitInto){
				auto nsc=cast(NestedScope)s.scope_;
				if(!nsc||nsc.diverges||!branches.canFind(nsc)) continue;
				if(auto m=s.mergedInto) if(m.isDerivedFrom(c.decl)) return m;
				if(branches.count!(b=>!b.diverges)==1) if(auto m=nsc.rnsymtab.get(c.decl.getId,null)) if(!cast(DeadDecl)m&&m.isDerivedFrom(c.decl)) return m.mergedInto&&m.mergedInto.isDerivedFrom(c.decl)?m.mergedInto:m; // (the version that the enclosing scope merges from the version of the only branch that reaches the merge, see `Scope.merge`, e.g., `a` for `if l { if m { a:=X(a); assert(false); } } else { x:=(a,true); assert(false); }`, whose consumptions after the merge make it unavailable, e.g., `a:=X(a)` before `forget(v1)`)
			}
			return null;
		}
		void walk(LastUse start,Dependency cdep,bool nested,Dependency atSplit,NestedScope level,Dependency ccont){ // (`atSplit`: the dependency at the split into `level`, for the forgets there; `ccont`: as `cdep`, but through the merges after branches that diverge, which make the dependency unknown, see `continuedByMerge`: for the implicit `dup`s that a consumption on the path would cancel)
		auto byVersion=nested||cast(NestedScope)start.scope_; // (the dependencies in a nested scope mention its versions and the ones before the split, e.g., `v1` in the dependency of `v2` at `t:=measure(v2)` for the forget of the version of `v1` at `u:=!v1` in `if k { u:=!v1; a:=X(a); t:=measure(v2); }` with `v2:=!v1`)
		Dependency beforeSplits; // (`cdep` before the splits into the next nested scopes, if it changed since)
		bool unchangedSinceSplits=true;
		void changesDep(){ // (`cdep`)
			if(!unchangedSinceSplits) return;
			beforeSplits=cdep.dup;
			unchangedSinceSplits=false;
		}
		LastUse[] consumedInNested; // (splits that the nested scopes after them consume: on one of their paths, so after their walks)
		void consumeDep(LastUse c){
			changesDep();
			if(byVersion){
				replaceVersions(cdep,c.decl,c.dep,c.use);
				replaceVersions(ccont,c.decl,c.dep,c.use);
			}else{
				cdep.replace(c.decl,c.dep,c.use);
				ccont.replace(c.decl,c.dep,c.use);
			}
		}
		void consumeAfterNested(NestedScope[] branches=null){
			foreach(c;consumedInNested){
				if(auto m=branches.length?continuedByMerge(c,branches):null){
					changesDep();
					if(byVersion) replaceVersions(cdep,c.decl,c.dep,c.use);
					else cdep.replace(c.decl,c.dep,c.use);
					auto by=Dependency(false);
					by.dependencies.insert(m);
					if(byVersion) replaceVersions(ccont,c.decl,by);
					else ccont.replace(c.decl,by);
					continue;
				}
				consumeDep(c);
			}
			if(consumedInNested.length) unchangedSinceSplits=true; // (also at the splits into the scopes nested after them, e.g., of a later conditional)
			consumedInNested=[];
		}
		for(auto lu=start;lu;lu=lu.next){
			if(consumedInNested.length&&!lu.forwardTo&&lu.kind!=Kind.marker) consumeAfterNested();
			scope(success){
				if(!lu.forwardTo&&lu.kind!=Kind.marker) unchangedSinceSplits=true; // (not one of the splits, which precede the nested scopes)
				if(consumedInNested.length&&!lu.nestedAfter.all!isBranch) consumeAfterNested(); // (e.g., a loop body, whose next iterations come after the consumption)
				auto endsAt=root.branchEnds.length;
				if(descend) foreach(nsc;lu.nestedAfter){
					if(nsc.lastUses.discarded) continue;
					if(fromConditional&&nsc.getSiblingScopes().any!(s=>fromConditional.isNestedIn(s))) continue;
					if(fromBranch&&nsc.diverges&&lu.time<consumption.consumedAt&&!consumption.scope_.isNestedIn(nsc)) continue; // (a branch before the consumption that returns or aborts on all of its paths, which do not reach it, e.g., the `then` branch of `if k { x:=(a,true); t:=g(v1); assert(false); }` for the consumption of `v0` after it, with `v1:=!v0` and `v0:=dup(a)`)
					auto head=nsc.lastUses.lastLastUse;
					if(!head) continue;
					while(head.prev) head=head.prev;
					walk(head,cdep.dup,true,unchangedSinceSplits?cdep.dup:beforeSplits.dup,nsc,ccont.dup);
				}
				if(lu.nestedAfter.length){
					consumeAfterNested(lu.nestedAfter.all!isBranch?lu.nestedAfter:null);
					if(lu.nestedAfter.count!(b=>!b.diverges)>=2) foreach(ref e;root.branchEnds[endsAt..$]) if(lu.nestedAfter.canFind(e[0])) e[2]=cdep.dup; // (the merge of the branches; not where the other branches return, see `Scope.mergedConditional`)
				}
			}
			if(lu is this||lu.discarded||before(lu)||goneBefore(lu)) continue;
			if(lu.kind==Kind.temporary&&lu.time<consumption.consumedAt) continue; // (uncomputed before the consumption, e.g., in a loop body that consumes the variable afterwards)
			if(splitFrom&&!fromBranch&&lu.kind==Kind.synthesizedForget&&lu.time<consumption.consumedAt) continue; // (forgotten before the consumption, e.g., in a block whose lazy splits come before it: the walk starts at them)
			if(lu.walkMark!=mark){
				root.walkUndo~=q(lu,lu.walkMark);
				lu.walkMark=mark;
			}
			if(numPending&&lu.use&&!lu.forwardTo) foreach(ref oes;outOfScope) foreach(ref oos;oes) if(oos[6]&&oos[2] is lu.use){ // (the consumption itself, not a last use that stands for it)
				oos[6]=false;
				numPending--;
			}
			if(lu.decl&&lu.use&&!lu.use.isSemError()&&!lu.nestedScopes.length&&!mirrorsConsumption(lu)) foreach(oos;outOfScope.get(lu.decl.getId,null)){ // (not a merge, whose uses are in its branches)
				auto usc=pathScope(lu);
				bool after=!usc.isNestedIn(oos[3])&&!onOtherPath(usc,oos[3])&&continues(oos[3],enclosing(usc,oos[3])); // (after the conditional of the consumption, which continues its path, also in a later conditional, e.g., `t3:=measure(v1)` for `v0:=dup(a); v1:=dup(v0); if k { t2:=measure(v1); a:=X(a); } if j { t3:=measure(v1); }`)
				if(!oos[6]&&(usc.isNestedIn(oos[3])||after&&(lu.decl.getId in splitOutOfScope||onPathOf(lu.decl,oos[5])))&&!onOtherPath(usc,oos[4])&&lu.use !is oos[0]&&lu.use !is oos[1]&&(lu.decl is oos[5]||lu.decl.isDerivedFrom(oos[5])||after&&onPathOf(lu.decl,oos[5]))){ // (used after it went out of scope; after the conditional also through the merges of the versions of its branches)
					import ast.semantic_:undefinedIdentifierError;
					lu.use.setSemForceError();
					lu.decl.setSemForceError();
					undefinedIdentifierError(lu.use,[new OutOfScopeDecl(lu.decl,oos[0],oos[2],oos[1])],lu.scope_);
					outOfScope.remove(lu.decl.getId);
					break;
				}
			}
			if(lu.forwardTo&&lu.forwardTo.isConsumption()&&lu.forwardTo !is this&&lu.forwardTo.walkMark!=mark) continue;
			if(lu.kind==Kind.synthesizedForget&&lu.forgottenOutside()) continue; // (checked where it is forgotten)
			if(lu.isConsumption()&&lu.splitFrom&&lu.splitFrom.isConsumption()&&lu.splitFrom !is this&&lu.splitFrom.walkMark!=mark&&lu.kind!=Kind.synthesizedForget&&(fromBranch||lu.scope_ !is scope_)) continue; // (a forget in the branch itself is checked here; not a consumption in the scope where the walk starts, which comes after its start, e.g., `a:=X(a)` for the forget of `v1` at `u:=!v1` in `if k { u:=!v1; a:=X(a); t:=measure(v2); }` with `v2:=!v1`: the walk does not visit the version in the enclosing scope)
			bool mentionsDecl=byVersion?hasVersion(lu.dep,decl):decl in lu.dep.dependencies;
			bool endsOrCopies=lu.kind.among(Kind.consumption,Kind.synthesizedForget,Kind.taken)||lu.use&&lu.use.implicitDup;
			if(!mentionsDecl&&!endsOrCopies&&!lu.atSplit&&lu.kind!=Kind.lazySplit) continue; // (the walk does not change it, nor what follows)
			if(splitFrom&&(fromBranch||!isConsumption())&&lu.decl&&definedInScope(lu.decl)&&(isClassicalDecl(lu.decl)||readSplitAtDefinition(lu.decl,lu.dep))) continue;
			bool hoisted=lu.atSplit&&!isWritten(lu.parent)&&!(cdep.isTop&&(nested?hasVersion(lu.dep,decl):decl in lu.dep.dependencies)&&(!cdep.lostAt||!cdep.lostAt.scope_||cdep.lostAt.scope_.isNestedIn(lu.scope_))); // (uncomputed at the split, unless what it depends on is consumed in the branch before it, as for the forgets that `forget` checks directly, see `LastUses.dependencyAtSplit`; not where it is consumed in another branch, after the split; not a `forget` that the program states, which is checked where it is, although the code generator uncomputes it at the split, e.g., `forget(w)` after `x:=X(x)` for `w:=dup(x)` before the conditional)
			if(!nested&&hoisted){ // (its dependency is the one at the split, which comes before the consumption)
				changesDep();
				cdep.replace(lu.decl,lu.dep,lu.use);
				ccont.replace(lu.decl,lu.dep,lu.use);
				continue;
			}
			auto byAtSplit=nested&&lu.scope_ is level&&isBranch(level)?atSplit:cdep; // (for the forgets at the split: `decl` is consumed before the split)
			if((nested||this.atSplit&&byVersion)&&lu.kind==Kind.lazySplit&&hasVersion(lu.depAtSplit,decl)){ // (also the versions that a branch forgets at the split, when the walk of a forget there starts in the branch, e.g., `v1` in the `else` branch of `ms+=measure(v2); if k { t:=measure(v0); } else { a:=X(a); s:=measure(v2); }` with `v1:=!v0; v2:=!v1;`, for the forget of `v0` at the split)
				replaceVersions(lu.depAtSplit,decl,byAtSplit);
				lu.scope_.lastUses.noteMentions(lu,byAtSplit); // (the other variables that it mentions are already noted)
			}
			//imported!"util.io".writeln("VISITING: ",lu," ",decl," ",cdep," ",use?text(use.loc):"<?>");
			if(mentionsDecl&&!(isWritten(lu.parent)&&lu.time<consumption.consumedAt)){ // (not a `forget` that the program states before the consumption, which is checked where it is)
				auto prior=lu.prevImplicitDup&&lu.use?lu.dep.dup:Dependency.init;
				if(byVersion) replaceVersions(lu.dep,decl,hoisted?byAtSplit:ccont); // (after the merges of conditionals whose branches consume what it depends on only on paths that diverge, through the merged versions, see `continuedByMerge`, e.g., the forget of `v1` for `v1:=dup(v0); t1:=measure(v0); if l { if m { a:=X(a); assert(false); } } forget(v1);` with `v0:=dup(a)`, when the consumption of `a` after it cancels the implicit `dup` of `v0`)
				else lu.dep.replace(decl,ccont);
				lu.scope_.lastUses.noteMentions(lu,byVersion&&hoisted?byAtSplit:ccont); // (the other variables that it mentions are already noted)
				if(lu.dep.isTop&&lu.prevImplicitDup&&lu.use) cancelAtMerge(lu,prior);
				if(lu.dep.isTop&&lu.kind==Kind.temporary) lu.reportUncomputable();
			}
			//imported!"util.io".writeln("REPLACED: ",lu," ",decl," ",cdep);
			if(endsOrCopies){
				if(lu.kind==Kind.synthesizedForget) lu.scope_.noteDependencyResolved(lu.dep);
				if(lu.use) foreach(c;lu.cancelable){ // (a last use that would have been cancelled here if the dependency through `decl` had been known)
					auto prev=c[0],id=prev.decl.getId;
					if(consumedBefore(prev)) continue;
					auto atConsumption=hasVersion(c[1],decl)?c[1]:throughEnds(c[1],lu);
					if(id==lu.decl.getId||outOfScopeOnPath(id,pathScope(lu))||!hasVersion(atConsumption,decl)&&!hasVersion(atConsumption,lu.decl)) continue;
					auto by=ccont; // (the dependency of `decl` where its version on this path ends)
					if(prev.splitFrom){ // (a version in a branch, see `recordCancelable`: it keeps the value while the version of `decl` on this path is available)
						auto end=consumption.consumedAt;
						if(lu.scope_ !is consumption.scope_){ // (e.g., a branch of a nested conditional that does not use it, which forgets it at the split)
							auto dv=lu.scope_.lastUses.peek(lu.scope_.getSplit(decl));
							while(dv&&dv.forwardTo&&dv.kind==Kind.lazySplitSink) dv=dv.forwardTo;
							if(!dv||dv.kind==Kind.lazySplit){
								end=0;
								by=nested&&lu.scope_ is level?ccont:dv?dv.depAtSplit:atSplit; // (where the walk enters the branch at its split: through the consumptions after the split)
							}else end=dv.isConsumption()?dv.consumedAt:dv.time;
						}
						if(lu.time<end) continue;
						splitOutOfScope.insert(id);
					}
					auto ndep=atConsumption.dup;
					replaceVersions(ndep,decl,by);
					if(!hasVersion(ndep,lu.decl)) continue;
					replaceVersions(ndep,lu.decl,onPath(lu).dep,lu.use);
					if(!ndep.isTop) continue;
					auto at=cancelUse(prev);
					auto dupUse=prev.prevImplicitDup?prev.prevImplicitDup.use:null;
					if(Scope.reportUncomputableCondition(prev.decl,dupUse?dupUse:at,lu.use)) continue;
					auto pending=pathScope(lu) !is lu.scope_;
					outOfScope[id]=outOfScope.get(id,null)~q(at?at:lu.use,dupUse,lu.use,pathScope(lu),prev.scope_,prev.decl,pending);
					if(pending) numPending++;
				}
				if(lu.forwardTo&&lu.consumedAt>lu.time) consumedInNested~=lu;
				else consumeDep(lu);
				if(!lu.decl.isSemError()&&lu.isConsumption()){
					//imported!"util.io".writeln("CHECKING: ",lu," ",lu.use?text(lu.use.loc):"<?>"," ",lu.constBlock);
					lu.checkConsumable();
				}
				if(!lu.decl.isSemError()&&lu.dep.isTop){
					if(lu.kind==Kind.synthesizedForget){
						lu.reportUnforgettable();
					}else if(!lu.decl.isSemError()&&lu.use&&lu.use.implicitDup&&lu.kind!=Kind.consumption&&!lu.dropped()){ // (not one that is already consumed, e.g., cancelled through a walk of this one)
						//imported!"util.io".writeln("FOUND CANCELABLE DUP AT: ",lu.use.loc);
						if(auto vd=cast(VarDecl)lu.decl) if(!vd.outOfScopeCause) vd.outOfScopeCause=lu.dep.lostAt;
						if(lu.dep.lostAt&&lu.decl.getId !in outOfScope) outOfScope[lu.decl.getId]=[q(lu.use,Identifier.init,lu.dep.lostAt,scope_,lu.scope_,lu.decl,false)]; // (the `dup` would not have been implicit if the dependency through `decl` had been known)
						lu.cancelImplicitDup();
					}
				}
			}
		}
		if(level&&isBranch(level)) root.branchEnds~=q(level,cdep,cdep);
		}
		if(!scope_.lastUses.mayReceive(splitFrom?start:this,this,descend)) return; // (the walk would not change anything)
		walk(splitFrom?start:this,cdep,false,cdep,null,cdep.dup);
		static if(language==silq) if(outOfScope.length&&isBranch(scope_)) continueAfterBranches(outOfScope);
	}

	private void reportUncomputable(){ // (a temporary whose dependency is unknown)
		if(scope_.inUnreachableCode()||dep.lostByError()) return;
		foreach(e;parent.subexpressions) if(e.isSemError()) return; // (reported, e.g., for `X(s)` in `X(s)&c`)
		import ast.semantic_:nonLiftedError;
		static if(language==silq) imported!"ast.semantic_".refreshOperands(parent,scope_);
		nonLiftedError(parent,scope_,dep);
	}

	private void reportUnforgettable(){ // (a forget whose dependency is unknown)
		if(scope_&&scope_.inUnreachableCode()) return; // (it does not run, see `Scope.inUnreachableCode`)
		static if(language==silq) if(!dep.lostByError()&&!(use&&use.isSemError())) imported!"ast.semantic_".refreshAfterChange(decl,scope_);
		if(dep.lostByError()){
			// (error recovery, see `Scope.dependencyLostByError`)
		}else if(use&&use.scope_&&cast(ForgetExp)parent){
			scope_.error(format("cannot synthesize forget expression for `%s`",use),use.loc);
			scope_.explainUnknownDependency(decl,dep);
			if(auto fd=scope_.getFunction()) if(fd.body_) fd.body_.setSemForceError(); // (as for the forgets that the analysis of the `forget` rejects: e.g., the final pass of the function does not report it again)
		}else if(use && use.isSemError()){
			// already reported
		}else if(decl.scope_){
			auto d=decl,sc=decl.scope_;
			static if(language==silq) imported!"ast.semantic_".readVector(d.canonicalSource,sc);
			sc.error(notConsumedMessage(d),d.loc);
			if(cast(ReturnExp)parent) sc.note("at function return",parent.loc);
			else if(use) sc.note("cannot be forgotten after its last use here",use.loc);
			sc.explainUnknownDependency(d,dep);
		}else if(use && use.scope_){
			scope_.error(format("cannot synthesize forget expression for `%s`",use),use.loc);
		}
		decl.setSemForceError();
		if(use) use.setSemForceError();
		if(parent) parent.setSemForceError();
		// TODO: the error has to be propagated out further
	}

	private bool consumesConst(size_t at){ // (a consumption of a variable that is `const` there, which is not forgotten before the time `at`, see `checkConsumable`)
		if(constBlock.length&&!scope_.lastUses.constReadsEndedBefore(constBlock,at)) return true;
		auto nsc=cast(NestedScope)scope_;
		return nsc&&nsc.parent.isConst(decl);
	}
	private void noteConstBlocksAllow(){ // (the consumption only changes components that are not borrowed where it happens: the `const` blocks can end before a later consumption updates its dependency, e.g., the one of `w[0]` for `if a&&w[0]{ w[1]:=H(w[1]); }`, see `checkConsumable`)
		static if(language==silq) if(use){
			auto sc=use.scope_&&use.scope_.isNestedIn(scope_)?use.scope_:scope_;
			constBlocksAllow=consumedComponent?sc.componentConstBlocksAllow(decl,consumedComponent,use.loc):use.loopArgument&&sc.componentConstBlocksOnly(decl);
		}
	}
	bool checkConsumable(){
		//imported!"util.io".writeln(constBlock.map!(id=>id.loc)," ",use?text(use.loc):"<?>");
		auto nconstBlock=constBlock.length?constBlock[$-1]:null;
		if(!nconstBlock){
			if(auto nsc=cast(NestedScope)scope_){
				nconstBlock=nsc.parent.isConst(decl); // TODO: should not be needed
				//imported!"util.io".writeln("???? ",decl," ",use?text(use.loc):"<?>",nconstBlock is decl," ",scope_ is decl.scope_," ",nsc.parent is decl.scope_," ",this);
			}
		}
		if(nconstBlock) scope_.noteDependencyResolved(dep);
		if(constBlocksAllow) nconstBlock=null;
		static if(language==silq)
			if(nconstBlock&&consumedComponent&&(use&&use.scope_&&use.scope_.isNestedIn(scope_)?use.scope_:scope_).componentConstBlocksAllow(decl,consumedComponent,use.loc)) // (where the component is consumed, as in `Scope.consume`)
				nconstBlock=null;
		static if(language==silq)
			if(nconstBlock&&!consumedComponent&&use&&use.loopArgument&&(use.scope_&&use.scope_.isNestedIn(scope_)?use.scope_:scope_).componentConstBlocksOnly(decl)) // (as in `Scope.checkConsumable`, e.g., `m` for `while j<2 { j+=1; m[1]:=X(m[1]); p[1]:=X(p[1]); }` within `if m[0] { … }`, when the consumption of `p` updates the last uses)
				nconstBlock=null;
		if(nconstBlock&&dep.isTop){
			if(!use){
				scope_.error(describe(decl)~" is not consumed",decl.loc);
				// TODO: needs a note indicating the end of scope
			}else if(use.erroneousUse){
				// (error recovery: whether the erroneous call consumes it is not known, see `argSemanticWithoutFunction`)
			}else if(nconstBlock !is use){
				static if(language==silq){
					import ast.semantic_:constComponentError;
					auto reported=consumedComponent&&constComponentError(nconstBlock,consumedComponent,use.loc,scope_);
				}else enum reported=false;
				if(!reported){
					scope_.error(format("cannot consume `const` %s `%s`",decl.kind,use.displayName), use.loc);
					scope_.note(format("%s was made `const` here", decl.kind), nconstBlock.loc);
				}
				scope_.explainUnknownDependency(decl,dep);
			}else{
				import ast.semantic_:nonLiftedError;
				nonLiftedError(use,scope_); // TODO: would be better to locate this around the enclosing `const` expression
			}
			decl.setSemForceError();
			if(use) use.setSemForceError();
			return false;
		}
		return true;
	}
	bool consume(bool isForget){
		assert(!forwardTo);
		if(kind==Kind.synthesizedForget) return false;
		if(kind==Kind.consumption) return false;
		consuming=true;
		scope(exit) consuming=false;
		bool ok=checkConsumable();
		if(kind==Kind.lazySplit){
			auto lu=getSplitFrom();
			assert(!!lu);
		}
		/+imported!"util.io".writeln("CONSUMING: ",this);
		scope(exit) imported!"util.io".writeln("CONSUMED: ",this);+/
		assert(!use||use.meaning is decl);
		auto csc=cast(NestedScope)scope_;
		assert(csc&&csc.isNestedIn(decl.scope_));
		for(;csc;csc=cast(NestedScope)csc.parent){
			auto cdecl=csc.getSplit(decl);
			if(auto d=csc.rnsymtab.get(decl.getId,null)){
				if(d !is cdecl){
					csc.symtabRemove(d);
					csc.reinsert(cdecl);
					if(!cast(DeadDecl)d) // (a marker of a consumption is only in the tables, see `recordConsumption`)
						csc.replaceDecl(d,cdecl,!(d.scope_&&d.scope_ !is csc&&d.scope_.isNestedIn(csc))); // (while merging, the table holds a branch's version, which stays in the branch)
				}
			}else csc.reinsert(cdecl);
			if(csc is decl.scope_) break;
		}
		Declaration result=scope_.getSplit(decl);
		Identifier[] oldConstBlock;
		bool constBlockEnded=false;
		if(constBlock.length){
			if(auto prop=scope_.updateDeclProps(decl)){
				oldConstBlock=prop.constBlock;
				constBlockEnded=!oldConstBlock.canFind(constBlock[$-1]);
				prop.constBlock=constBlock;
				scope_.declProps.noteBlocked(decl);
			}
		}
		auto prevForgetting=scope_.forgetting;
		scope_.forgetting=isForget?result:null; // (see `Scope.forgetting`)
		result=scope_.consume(result,use,null,false,constBlockEnded);
		scope_.forgetting=prevForgetting;
		if(!use&&explanationUse) scope_.recordConsumption(result,explanationUse);
		if(constBlock.length){
			scope_.updateDeclProps(decl).constBlock=oldConstBlock;
			if(oldConstBlock.length) scope_.declProps.noteBlocked(decl);
		}
		assert(!!result);
		scope_.unsplit(result);
		assert(scope_.getSplit(decl) is result);
		if(use&&use.meaning is decl) use.meaning=result; // TODO: this is a bit hacky
		assert(!use||use.meaning is result);
		void removeCopies(Scope sc){
			foreach(nested;chain(sc.activeNestedScopes,sc.mergingScopes)){ // TODO: need to consider nested scopes at correct time
				if(nested.forgottenVarsOnEntry.canFind(result)){
					nested.forgottenVarsOnEntry=nested.forgottenVarsOnEntry.filter!(d=>d!is result).array; // TODO: make more efficient
				}
				auto copy=nested.rnsymtab.get(result.getId,null);
				if(copy&&copy !is result&&!result.isSplitFrom(copy)&&!copy.isSplitFrom(result)) copy=null;
				if(copy){
					nested.symtabRemove(copy);
					if(copy is result||nested.dependencyTracked(copy))
						nested.pushDependencies(copy,false);
					if(use?!use.constLookup&&!use.implicitDup:!!explanationUse){
						auto earlyReturn=copy.forgottenBeforeEarlyReturn;
						if(!earlyReturn) copy.forgottenBeforeEarlyReturn=result.forgottenBeforeEarlyReturn;
						nested.recordConsumption(copy,use?use:explanationUse);
						copy.forgottenBeforeEarlyReturn=earlyReturn;
					}
					if(auto lu=nested.lastUses.get(copy,true))
						lu.markConsumed(use,isForget&&!lu.dep.isTop,false,null,true);
				}
				if(nested.forgottenVars.canFind(result)){
					nested.forgottenVars=nested.forgottenVars.filter!(d=>d!is result).array; // TODO: make more efficient
				}
				nested.checkDeclarationCancel(copy?copy:result,use);
				removeCopies(nested);
			}
		}
		removeCopies(scope_);
		for(auto inner=cast(NestedScope)scope_;inner&&inner !is decl.scope_;inner=cast(NestedScope)inner.parent)
			if(!inner.parent.activeNestedScopes.canFind(inner)) removeCopies(inner.parent); // (nested scopes after `inner` that are still being analyzed)
		markConsumed(use,isForget);
		return ok;
	}

	static enum Forgettability{
		none,
		forgettable,
		consumable,
	}

	bool canForget(bool forceConsumed,ReturnExp earlyReturn=null,bool enclosing=false){
		return getForgettability(forceConsumed,earlyReturn,enclosing)>=(forceConsumed?Forgettability.consumable:Forgettability.forgettable);
	}

	bool canForgetBeforeLoops(bool forceConsumed,ReturnExp earlyReturn){ // (a forget on entry of a loop body has to be moved before the loop)
		for(auto lu=this;lu&&lu.kind==Kind.lazySplit;lu=lu.splitFrom){
			if(earlyReturn&&leavingBody(lu.scope_)) return true; // (it stays there, also if an enclosing loop runs that loop several times, e.g., for `for i in 0..3{ for j in 0..n{ return (a,X(b)); } }` after `t:=!a;`)
			if(auto bs=cast(BlockScope)lu.scope_) if(bs.isLoopBody)
				if(lu.splitFrom.getForgettability(forceConsumed,earlyReturn)==Forgettability.none) return false;
		}
		return true;
	}
	bool loopConsumesDependency(ReturnExp earlyReturn){ // (a version of a variable from outside a loop around it that depends on what the loop consumes, not only on the path of the early return: there, it is forgotten outside the loop where it can be, as the later iterations of the loop do not keep its dependency)
		if(dep.isTop) return false;
		auto origin=decl;
		while(origin.splitFrom) origin=origin.splitFrom;
		for(Scope s=scope_;s&&s !is origin.scope_;s=s.parentScope()){
			if(cast(FunctionScope)s) break;
			if(auto bs=cast(BlockScope)s) if(bs.isLoopBody&&!bs.completesNoIteration) // (not a body that the loop runs at most once: no later iteration)
				foreach(d;dep.dependencies) if(bs.consumedOuter.any!(c=>c.getId==d.getId)&&!bs.consumesOnlyAt(d.getId,earlyReturn.scope_)) return true;
		}
		return false;
	}
	bool atLoopEntry(){
		auto bs=cast(BlockScope)scope_;
		return bs&&bs.isLoopEntry;
	}
	bool forgettableAtSplit(ReturnExp earlyReturn,bool enclosing,LastUse[] checking=null){ // (a version in a branch, e.g., at an early return after the branch consumed what it depends on, rather than before the split, as it may be used after the conditional; not at an early return in a nested scope (`enclosing`), after which the branch may continue on another path, e.g., `u` for `if c { if d { return x; } forget(u); }`)
		static if(language==silq) auto once=cast(BlockScope)scope_&&(cast(BlockScope)scope_).completesNoIteration; // (a loop body that the loop runs at most once, as a branch)
		else enum once=false;
		if(kind!=Kind.lazySplit||!isBranch(scope_)&&!once||depAtSplit.isTop||earlyReturn&&enclosing) return false;
		if(earlyReturn&&!checking.any!(lu=>lu is this)){ // (not if the path that returns forgets a version that it depends on there before the split, e.g., `t` for `w` in `if c { forget(t); } else { x:=X(x); if d { return (x,y); } … }` after `t:=dup(x); u:=dup(t); w:=dup(u);`: the `else` branch forgets `t` on entry, before `x:=X(x)`, so it forgets `w` there as well)
			foreach(d;depAtSplit.dependencies){
				auto dlu=scope_.lastUses.here(d);
				if(dlu&&dlu.kind==Kind.lazySplit&&!dlu.forwardTo&&dlu.dep.isTop&&!dlu.forgettableAtSplit(earlyReturn,enclosing,checking~this)) return false;
			}
		}
		return true;
	}
	bool isLastSplitSibling(ReturnExp earlyReturn=null){
		auto nsc=cast(NestedScope)scope_;
		assert(!!nsc);
		if(earlyReturn&&leavingBody(scope_)) return false; // (the code after a loop that surely runs once and returns still has the variable, e.g., `t` for `t:=!a; repeat 3{ return a; } b⊕=t;`, as it has `a`)
		auto siblings=nsc.getSiblingScopes();
		foreach(ssc;siblings){
			if(ssc is nsc) continue;
			auto ndecl=decl;
			if(decl.scope_ is scope_ && decl.splitFrom && decl.splitFrom.scope_ is nsc.parent)
				ndecl=decl.splitFrom;
			ndecl=ssc.getSplit(ndecl);
			//imported!"util.io".writeln("CHECKING SIBLINGS: ",ssc.forgottenVarsOnEntry," ",decl," ",ndecl," ",ssc.forgottenVarsOnEntry.canFind(ndecl)," ",ssc.forgottenVarsOnEntry.canFind(decl)," ",decl.scope_ is this," ",decl.splitFrom," ",decl.splitFrom&&decl.splitFrom.scope_ is nsc.parent);
			if(ssc.forgottenVarsOnEntry.canFind(ndecl)) continue;
			if(auto bs=cast(BlockScope)ssc) if(bs.isLoopBody&&bs.diverges){ // (a loop body that diverges without using the variable, which `closeUnreachable` only drops)
				auto slu=ssc.lastUses.here(ndecl);
				if(slu&&slu.kind==Kind.lazySplit&&!slu.forwardTo&&!slu.use) continue;
			}
			return false;
		}
		return true;
	}

	private bool dropsClassicalVersion(){ // (a classical version in a branch that merges with a quantum version: it needs no uncomputation, and the branch can drop it at its end, e.g., `d` for `if c { d=dup(a); } else { t:=dup(d); }` after `d:=0:!𝔹;`)
		import ast.semantic_:typeForDecl;
		if(!cast(BlockScope)scope_||decl.scope_ !is scope_||!decl.mergedInto) return false;
		auto type=typeForDecl(decl),merged=typeForDecl(decl.mergedInto);
		return type&&type.isClassical()&&merged&&!merged.isClassical();
	}
	private bool keptByLoop(){ // (whether a loop around it does not define the variable again: the variable is from before the loop, and a later iteration or the code after the loop needs it, as it would have been forgotten before the loop otherwise)
		static if(language==silq) if(decl.name) for(Scope s=scope_;s&&!cast(FunctionScope)s;s=s.parentScope())
			if(auto bs=cast(BlockScope)s){
				if(bs.leavesByReturn) return false; // (no later iterations come after it)
				if(bs.isLoopBody&&(decl.name.id !in bs.loopChanged||decl.name.id in bs.loopRefreshed)) return true;
			}
		return false;
	}
	Forgettability getForgettability(bool forceConsumed,ReturnExp earlyReturn=null,bool enclosing=false){
		import ast.semantic_:typeConstBlocked;
		if(typeConstBlocked(decl,scope_)) return Forgettability.none;
		if(forwardTo) return forwardTo.getForgettability(forceConsumed,earlyReturn,enclosing);
		//imported!"util.io".writeln("GETTING FORGETTABILITY: ",this);
		if(kind.among(Kind.consumption,Kind.capture)) return Forgettability.none; // (their uses can be in nested scopes, e.g., the consumption of the version in a loop body)
		if(use&&!scope_.canSplit(use.meaning)) return Forgettability.none;
		if(earlyReturn&&enclosing&&kind!=Kind.lazySplit&&keptByLoop()) return Forgettability.none; // (e.g., for `t` after `t:=!w[0];` in `for i in 0..3{ if i=l{ return w; } w[1]:=X(w[1]); if i=k{ return w; } }`: the second `return` cannot forget it before the change)
		final switch(kind)with(Kind){
			case definition:
				goto case constUse;
			case constPinned: // (e.g., by the capture of a local function)
				static if(language==silq) if(dropsClassicalVersion()) return Forgettability.forgettable;
				return Forgettability.none;
			case lazySplitSink:
				return Forgettability.none;
			case lazySplit:
				assert(!!splitFrom);
				auto r=Forgettability.none;
				if(forceConsumed||isLastSplitSibling(earlyReturn)||earlyReturn&&(dep.isTop&&!forgettableAtSplit(earlyReturn,enclosing)||loopConsumesDependency(earlyReturn))||atLoopEntry())
					r=max(r,splitFrom.getForgettability(forceConsumed,earlyReturn,!!earlyReturn));
				if(r==Forgettability.none&&(!dep.isTop||forgettableAtSplit(earlyReturn,enclosing))&&scope_.canSplit(decl)&&canForgetBeforeLoops(forceConsumed,earlyReturn))
					r=Forgettability.forgettable; // (on entry, also at the split if the branch consumes what it depends on)
				//imported!"util.io".writeln("RESULT: ",r);
				return r;
			case lazyMerge:
				auto r=getMergeForgettability(decl,nestedScopes,true,forceConsumed);
				foreach(nsc;nestedScopes){
					foreach(ssc;nsc.siblingScopes){
						if(auto bs=cast(BlockScope)ssc){
							if(bs.isLoopBody&&bs.diverges){ // (forgets in the scope of the path that skips such a loop are not generated: the variable can only be forgotten before the loop)
								auto nlu=nsc.lastUses.here(versionIn(decl,nsc));
								if(!nlu||nlu.forwardTo||nlu.kind!=Kind.lazySplit||!nlu.isLastSplitSibling()||!nlu.splitFrom.canForget(false))
									return Forgettability.none;
							}
						}
					}
				}
				return r;
			case synthesizedForget:
				return Forgettability.none; // TODO
			case implicitDup:
				return Forgettability.consumable;
			case constUse:
				if(dep.isTop) return Forgettability.none;
				if(constConsume&&constConsume.canForget(true))
					return Forgettability.consumable;
				if(canAddForget(parent)){
					import ast.semantic_:typeForDecl;
					if(auto ft=cast(ProductTy)typeForDecl(decl)){
						if(ft.captureAnnotation==CaptureAnnotation.spent){
							return Forgettability.consumable;
						}
					}
					return Forgettability.forgettable;
				}
				if(parent&&!parent.type&&parent.isSemError()&&!decl.isSemError()) return Forgettability.forgettable; // (error recovery: an erroneous expression that ends the `const` block, e.g., the condition `tqx(w)`, see `forget`)
				static if(language==silq) if(dropsClassicalVersion()) return Forgettability.forgettable;
				return Forgettability.none;
			case consumption:
				return Forgettability.none;
			case capture:
				return Forgettability.none; // TODO
			case marker,temporary,taken:
				assert(0);
		}
	}
	bool canRedefine(){
		if(forwardTo) return forwardTo.canRedefine();
		final switch(kind)with(Kind){
			case definition,constPinned:
				return false;
			case lazySplitSink:
				return false;
			case lazySplit:
				return canForget(true);
			case lazyMerge:
				return canForget(true);
			case implicitDup:
				return canForget(true);
			case constUse:
				return canForget(true);
			case synthesizedForget,consumption:
				return false; // (not handled by `forget`)
			case capture:
				return false; // TODO?
			case marker,temporary,taken:
				assert(0);
		}
	}

	bool betterUnforgettableError(Scope sc){
		if(forwardTo) return forwardTo.betterUnforgettableError(sc);
		final switch(kind)with(Kind){
			case definition,constPinned:
				return false;
			case lazySplitSink:
				return false;
			case lazySplit:
				return false; // TODO
			case lazyMerge:
				return false; // TODO
			case implicitDup:
				return false; // TODO
			case constUse:
				return false;
			case synthesizedForget,consumption: // (error recovery: consumed already, e.g., by an erroneous use after its consumption in a branch, whose error the analysis reported, as the merges of later conditionals can still find it)
				assert(sc.handler.nerrors||sc.handler.suppress,text(this," ",sc.getFunction()));
				return true;
			case capture:
				return false;
			case marker,temporary,taken:
				assert(0);
		}
	}

	void forget(bool forceConsumed,ReturnExp earlyReturn=null,bool enclosing=false){
		bool isForget=false;
		if(forwardTo){
			forwardTo.forget(forceConsumed,earlyReturn,enclosing);
			while(forwardTo.forwardTo) forwardTo=forwardTo.forwardTo;
			assert(isConsumption()||decl.isSemError()||forwardTo.use&&forwardTo.use.isSemError()||scope_.handler.nerrors||scope_.handler.suppress,text(this," ",forwardTo," ",forwardTo.splitFrom," ",isConsumption())); // (error recovery: an implicit `dup` that cannot be cancelled, as the variable is used after it, see `Scope.checkDeclarationCancel`; also one whose use is reported as unavailable, e.g., `t:=measure(p)` after `if k { } else { if j { w:=X(w); t:=measure(p); } }` with `p:=dup(cp)`, where `p` continues into a later conditional)
			if(scope_.lastUses.here(decl) is this)
				scope_.lastUses.lastUses[decl]=forwardTo;
			return;
		}
		//imported!"util.io".writeln("FORGETTING: ",this," ",canForget(forceConsumed)," ",use?text(use.loc):"?");
		//imported!"util.io".writeln("FORGETTING: ",use);
		final switch(kind)with(Kind){
			case definition:
				goto case constUse;
			case constPinned:
				assert(dropsClassicalVersion());
				goto case constUse;
			case lazySplitSink:
				assert(0); // always forwarded
			case lazySplit:
				assert(!!splitFrom);
				if(forceConsumed||isLastSplitSibling(earlyReturn)||earlyReturn&&(dep.isTop&&!forgettableAtSplit(earlyReturn,enclosing)||loopConsumesDependency(earlyReturn))||atLoopEntry()){
					if(splitFrom.canForget(forceConsumed,earlyReturn,!!earlyReturn)){
						if(earlyReturn&&dep.isTop){ // (forgotten before the split because of the early return)
							splitFrom.decl.forgottenBeforeEarlyReturn=earlyReturn;
							static if(language==silq) if(dep.lostVar&&dep.lostAt) earlyReturn.lostDependencies~=q(decl.getId,dep.lostVar,dep.lostAt);
						}
						splitFrom.forget(forceConsumed,earlyReturn,!!earlyReturn);
						if(scope_.rnsymtab.get(decl.getId,null) is decl){
							scope_.symtabRemove(decl);
							scope_.pushDependencies(decl,false);
						}
						markConsumed(use,false);
						if(forceConsumed||earlyReturn) removeFromUnusedSiblings(); // (forgotten before the split)
						return;
					}
				}
				if(dep.isTop&&forgettableAtSplit(earlyReturn,enclosing)){ // (forgotten at the split, before the branch consumes what it depends on)
					dep=depAtSplit.dup;
					scope_.lastUses.noteCancelCandidate(decl);
				}
				assert(!dep.isTop);
				assert(!forceConsumed);
				//imported!"util.io".writeln("FORGETTING ON ENTRY: ",decl," ",splitFrom," ",splitFrom.canForget(forceConsumed));
				auto before=decl;
				auto forgotten=scope_.forgetOnEntry(decl);
				if(earlyReturn&&enclosing&&before.forgottenBeforeEarlyReturn is earlyReturn){ // (a nested branch returns where it cannot forget it: forgotten on entry of this branch instead of before its split, so a later use in this branch is explained as for a version forgotten before the conditional)
					before.forgottenBeforeEarlyReturn=null;
					forgotten.forgottenBeforeEarlyReturn=earlyReturn;
					explanationUse=useAtDeclaration(forgotten);
				}
				if(isBranch(scope_)){
					atSplit=true;
					(cast(NestedScope)scope_).forgottenAtSplit~=q(decl,this);
				}
				isForget=true;
				break;
			case lazyMerge:
				useFromMergedScopes();
				if(!use&&!explanationUse&&decl.forgottenBeforeEarlyReturn) explanationUse=useAtDeclaration(decl);
				consume(false);
				foreach(i,nsc;nestedScopes){
					auto cdecl=versionIn(decl,nestedScopes[i]);
					//imported!"util.io".writeln("MERGED FROM: ",nsc.lastUses.here(cdecl)," ",decl.mergedFrom," ",nsc.lastUses.lastUses," ",nsc.lastUses.here(decl));
					auto forgettable=nsc.lastUses.canForget(cdecl,false,false);
					assert(forgettable||nsc.handler.failed||scope_.inUnreachableCode()); // (error recovery: the versions of a merge of branches with errors, e.g., one whose implicit `dup` in a branch the consumption of the merged version cancels, see `consume`, after the branch failed to consume another variable; also a merge in code that never runs, whose branches need not forget their variables, see `Scope.merge`)
					auto declBefore=decl;
					if(!use){
						if(auto lu=nsc.lastUses.get(cdecl,true))
							use=lu.use;
					}
					if(forgettable) nsc.lastUses.forget(cdecl,false);
					//imported!"util.io".writeln("AFTER FORGET: ",declBefore," ",decl," ",declBefore is decl," ",decl.splitInto);
					if(nsc.mergedVars.any!(d=>d.mergedInto is decl))
						nsc.mergedVars=nsc.mergedVars.filter!(d=>d.mergedInto !is decl).array; // TODO: make more efficient
				}
				//imported!"util.io".writeln("AFTER LMERGE: ",scope_.rnsymtab);
				return;
			case synthesizedForget:
				assert(0);
			case implicitDup:
				assert(use.implicitDup);
				assert(!use.constLookup);
				cancelImplicitDup();
				//assert(!scope_.isConst(decl));
				return;
			case constUse:
				assert(!dep.isTop);
				if(constConsume&&constConsume.canForget(true)){
					constConsume.forget(true);
					markConsumed(use,false);
					return;
				}
				if(parent&&!parent.type&&parent.isSemError()&&!canAddForget(parent)){ // (error recovery: forgotten after the erroneous expression, without a forget in the code)
					use=null;
					isForget=true;
					break;
				}
				static if(language==silq) if((kind==Kind.constPinned||!canAddForget(parent))&&dropsClassicalVersion()){
					(cast(BlockScope)scope_).forgottenVars~=decl;
					use=null;
					isForget=true;
					break;
				}
				assert(canAddForget(parent));
				use=addForget(parent,decl,scope_);
				assert(!!use);
				scope_.declProps.history(decl).accesses~=use; // TODO: this is out of order, ok?
				isForget=true;
				break;
			case consumption:
				assert(0);
			case capture:
				assert(0); // TODO
				break;
			case marker,temporary,taken:
				assert(0);
		}
		consume(isForget);
	}
	bool keepsMergeOfImplicitDup(){ // (the merge of a conditional after an implicit `dup` that the branches allow to cancel, also when a later use pins it, e.g., `p` for `if c { m:=measure(p); } if p { w:=X(w); }`)
		if(!prevImplicitDup||!nestedScopes.length) return false;
		if(kind!=Kind.lazyMerge&&kind!=Kind.constPinned) return false;
		return canCancelImplicitDupMerge(decl,nestedScopes);
	}
	bool consumedByImplicitDup(){ // (a consumption with an implicit `dup`, also in the branches of a merge, which forget their versions at their splits if they do not use them, see `Scope.closeUnreachable`)
		if(forwardTo) return forwardTo.consumedByImplicitDup();
		if(kind==Kind.implicitDup) return true;
		if(kind!=Kind.lazyMerge) return false;
		foreach(nsc;nestedScopes){
			auto lu=nsc.lastUses.get(versionIn(decl,nsc),true);
			if(!lu||!lu.consumedByImplicitDup()&&!(lu.kind==Kind.lazySplit&&!lu.use&&!lu.forwardTo)) return false;
		}
		return true;
	}
	static if(language==silq) private bool precedesTrial(){ // (in the code before a `with` statement whose transformation is analyzed on trial, which does not change that code)
		auto trial=scope_.getWithTransTrial();
		return trial&&(scope_ is trial.scope_||!scope_.isNestedIn(trial.scope_));
	}
	bool canCancelImplicitDup(){
		if(forwardTo) return forwardTo.canCancelImplicitDup();
		static if(language==silq) if(precedesTrial()) return false;
		if(splitFrom) return false;
		if(dropped()) return false;
		final switch(kind)with(Kind){
			case definition,lazySplitSink,lazySplit,marker,temporary,taken:
				return false;
			case lazyMerge:
				return canCancelImplicitDupMerge(decl,nestedScopes);
			case synthesizedForget:
				return false;
			case implicitDup,constPinned:
				return use&&use.implicitDup;
			case constUse:
				if(constConsume&&constConsume.canCancelImplicitDup())
					return true;
				if(prevImplicitDup||isConstLocal(decl))
					return canForget(false);
				return false;
			case consumption:
				return false;
			case capture:
				return false; // TODO
		}
		return true;
	}
	bool cancelsInMerge(){ // (of a `const` use after a conditional in the same expression: whether a branch consumed the variable with an implicit `dup`, or it cannot be forgotten after the expression, e.g., not for `t` in `s:=!(a&&t);` after `y:=X(t);`, which is forgotten after that statement)
		if(!constConsume||!constConsume.canCancelImplicitDup()) return false;
		if(constConsume.kind!=Kind.lazyMerge||canCancelImplicitDupMerge(constConsume.decl,constConsume.nestedScopes,false)) return true;
		return !((prevImplicitDup||isConstLocal(decl))&&canForget(false));
	}
	bool dropped(){ // (the last use of a version that a scope that diverges drops at its end, e.g., at an abort, so that no forget follows it on its path: the dependency is not needed there, e.g., `e` in `x:=(a,e)` for `v0:=dup(a); e:=v0; if k { if l { x:=(a,e); assert(false); } } return (a,e);`, see `Scope.closeUnreachable`)
		if(forwardTo||!decl||!decl.scope_) return false;
		for(auto nsc=cast(NestedScope)scope_;nsc&&nsc !is decl.scope_&&nsc.isNestedIn(decl.scope_);nsc=cast(NestedScope)nsc.parent)
			if(nsc.diverges) return !nsc.rnsymtab.get(decl.getId,null);
		return false;
	}
	Q!(Identifier,Identifier) implicitDupUses(){ // (the use in a consuming position whose implicit `dup` the cancellation of this last use turns into a consumption, also in a branch of a merge, and the last use of the variable after it, if any, where it goes out of scope, e.g., `v` in `t:=v` and in `u:=!v` for `if c { t:=v; u:=!v; }`)
		if(forwardTo) return forwardTo.implicitDupUses();
		if(use&&use.implicitDup) return q(use,Identifier.init);
		auto dup=prevImplicitDup?prevImplicitDup.use:null;
		if(use) return q(dup?dup:constConsume?constConsume.implicitDupUses()[0]:null,use);
		Q!(Identifier,Identifier) r;
		foreach(nsc;nestedScopes) if(auto lu=nsc.lastUses.get(versionIn(decl,nsc),true)){
			auto uses=lu.implicitDupUses();
			if(uses[0]&&(!r[0]||!r[1]&&uses[1])) r=uses;
		}
		return r[0]?r:q(dup,Identifier.init);
	}
	Identifier explanationUse;
	private void useFromMergedScopes(){
		if(use||explanationUse) return;
		auto uses=implicitDupUses();
		if(uses[0]){
			explanationUse=uses[1]?uses[1]:uses[0];
			return;
		}
		foreach(nsc;nestedScopes){
			if(auto lu=nsc.lastUses.get(versionIn(decl,nsc),true)){
				if(!lu.use&&lu.kind==Kind.lazyMerge) lu.useFromMergedScopes(); // (nested conditionals)
				if(lu.use||lu.explanationUse){
					explanationUse=lu.use?lu.use:lu.explanationUse;
					return;
				}
			}
		}
	}
	private static Identifier useAtDeclaration(Declaration decl){
		auto r=new Identifier(decl.getId);
		r.loc=decl.loc;
		r.meaning=decl;
		return r;
	}
	private LastUse mergedLazily(){ // (the lazy merge in the enclosing scope of the version of `decl` in the branch of this last use, if this is its last use there)
		auto nsc=cast(NestedScope)scope_;
		if(!nsc||!decl||!nsc.parent) return null;
		foreach(p;[decl.mergedInto,decl.splitFrom,decl]){
			if(!p) continue;
			auto lu=nsc.parent.lastUses.here(p);
			while(lu&&lu.forwardTo) lu=lu.forwardTo;
			if(lu&&lu.kind==Kind.lazyMerge&&lu.nestedScopes.canFind(nsc)&&versionIn(lu.decl,nsc) is decl) return lu;
		}
		return null;
	}
	bool cancelImplicitDup(bool explained=false){ // (`explained`: the reason recorded for the variable also explains the cancellations in the branches of a merge, see `Scope.cancelDup`)
		//imported!"util.io".writeln("CANCELING: ",use.loc," ",dep);
		if(forwardTo) return forwardTo.cancelImplicitDup();
		static if(language==silq) if(precedesTrial()) return false;
		if(consuming) return false; // (the walks of its consumption reach it again, e.g., through the implicit `dup` of a variable that depends on it: it is consumed already)
		if(splitFrom) return false;
		if(auto merge=mergedLazily()) return merge.cancelImplicitDup(); // (consumed after the merge, e.g., when the walk of a later consumption loses its dependency: the merge is cancelled, so that the other branches forget their versions; also the merges of enclosing conditionals)
		final switch(kind)with(Kind){
			case definition,lazySplitSink,lazySplit,marker,temporary,taken:
				return assert(0);
			case lazyMerge:
				bool ok=true;
				auto mvd=explained?cast(VarDecl)decl:null; // (before the consumption, which replaces the versions)
				useFromMergedScopes();
				ok&=consume(false);
				auto consumedAt=use?use:explanationUse;
				foreach(i,nsc;nestedScopes){
					auto cdecl=versionIn(decl,nestedScopes[i]);
					//imported!"util.io".writeln("MERGED FROM: ",nsc.lastUses.here(cdecl)," ",decl.mergedFrom," ",nsc.lastUses.lastUses," ",nsc.lastUses.here(decl));
					if(!use){
						if(auto lu=nsc.lastUses.get(cdecl,true))
							use=lu.use;
					}
					if(nsc.mergedVars.any!(d=>d.mergedInto is decl))
						nsc.mergedVars=nsc.mergedVars.filter!(d=>d.mergedInto !is decl).array; // (before the cancellation in the branch, see `mergedLazily`) TODO: make more efficient
					if(auto clu=nsc.lastUses.peek(cdecl)) if(clu.isConsumption()) continue; // (consumed already: the walk of the consumption of the merge can reach the implicit `dup` in the branch, which cancels the merge first, e.g., `p` for `if k { if j { u:=!p; forget(u); t:=measure(p); } if l { w:=H(w); } }` with `p:=dup(w)`)
					if(nsc.lastUses.canCancelImplicitDup(cdecl)){
						if(mvd&&mvd.outOfScopeCause) for(auto clu=nsc.lastUses.here(cdecl);clu;clu=clu.forwardTo) if(auto cvd=cast(VarDecl)clu.decl) if(!cvd.outOfScopeCause){
							cvd.outOfScopeCause=mvd.outOfScopeCause;
							cvd.outOfScopeMerged=mvd.outOfScopeMerged;
							cvd.outOfScopeDiverged=mvd.outOfScopeDiverged;
							cvd.outOfScopeKeptValue=mvd.outOfScopeKeptValue;
							cvd.outOfScopeKeptAfterAbort=mvd.outOfScopeKeptAfterAbort;
						}
						nsc.lastUses.cancelImplicitDup(cdecl);
					}else if(nsc.lastUses.canForget(cdecl,false,false)){
						nsc.lastUses.forget(cdecl,false);
						//imported!"util.io".writeln("AFTER FORGET: ",declBefore," ",decl," ",declBefore is decl," ",decl.splitInto);
					}else if(nsc.inUnreachableCode()){
						// (code that does not run does not need to forget it, see `Scope.inUnreachableCode`)
					}else{
						ok=false;
						if(!nsc.lastUses.betterUnforgettableError(cdecl,nsc)&&!nsc.dependencyLostByError(cdecl)){
							nsc.error(describe(decl)~" is not consumed",decl.loc);
							nsc.explainUnforgettable(cdecl);
						}
					}
				}
				if(consumedAt){ // (the cancellations in the branches replace the marker of the consumption here, e.g., of `v0` at the merge of `if k { if l { u:=!v0; forget(u); } }` after `t:=measure(v0)`)
					auto marker=scope_.rnsymtab.get(decl.getId,null);
					auto cd=cast(ConsumedDecl)marker;
					if(!marker||cd&&cd.use !is consumedAt&&(typeid(cd) is typeid(ConsumedDecl)||typeid(cd) is typeid(OutOfScopeDecl))) scope_.recordConsumption(decl,consumedAt);
				}
				return ok;
			case synthesizedForget:
				assert(0);
			case implicitDup,constPinned:
				if(!(use&&use.implicitDup)) return false;
				use.implicitDup=false;
				auto ok=scope_.checkImplicitDupCancel(use);
				if(!ok){ // (used afterwards, already reported)
					use.implicitDup=true;
					return false;
				}
				//imported!"util.io".writeln("CONSUMING: ",this," ",use.loc," ",constBlock," ",dep);
				scope_.noteImplicitDupCancelled(use,dep);
				ok&=consume(false);
				if(isBranchSplit()) updateDependenciesOnConsumption(); // (as for a consumption recorded in this branch)
				return ok;
			case constUse:
				if(cancelsInMerge()){
					constConsume.cancelImplicitDup();
					markConsumed(use,false);
					return true;
				}
				if((prevImplicitDup||isConstLocal(decl))&&canForget(false)){
					forget(false);
					return true;
				}
				return false;
			case consumption:
				assert(0);
			case capture:
				assert(0); // TODO
		}
	}

	void replaceDecl(Declaration splitFrom,Declaration splitInto){
		//imported!"util.io".writeln("REPLACING: ",this," ",splitFrom," ",splitInto);
		if(forwardTo) forwardTo.replaceDecl(splitFrom,splitInto);
		if(constConsume) constConsume.replaceDecl(splitFrom,splitInto); // (the merge before a `const` use, which is not in the table, e.g., of `v` for `with { } do { if v { t:=v; forget(t=v); } } return x;` after `v:=dup(x);`, see `cancelImplicitDup`)
		if(decl is splitFrom) decl=splitInto;
		if(splitFrom in dep.dependencies) dep.replace(splitFrom,splitInto);
		if(splitFrom in depAtSplit.dependencies) depAtSplit.replace(splitFrom,splitInto);
		if(splitInto in dep.dependencies||splitInto in depAtSplit.dependencies) scope_.lastUses.noteMention(splitInto,this);
	}
}

struct LastUses{
	LastUses* parent;
	private MapX!(Declaration,LastUse) lastUses; // (see `here`)
	MapX!(Declaration,LastUse[]) retired;
	SetX!Declaration cancelCandidates; // (the declarations whose last uses `LastUse.recordCancelable` considers: those that depend on something known, unless it does not need them, see `pruneCancelCandidates`)
	SetX!Declaration prunedCandidates;
	MapX!(Declaration,Declaration[]) prunedByVersion; // (by the versions they are split from, see `includeCancelCandidate`)
	size_t numCancelCandidates; // (after the last pruning)
	LastUse lastLastUse;
	size_t numAdded=0;
	bool discarded=false;
	LastUse here(Declaration decl){ // (the last use of `decl` in this scope)
		pragma(inline,true);
		if(!sinks&&!splits) return lastUses.get(decl,null);
		return hereNested(decl);
	}
	private LastUse hereNested(Declaration decl){
		auto lu=hereSplit(decl);
		if(sinks&&(!lu||lu.time<sinks.time)&&sinks.isDeferred(decl)){
			lazySplitSink(decl,sinks.sc,sinks,true);
			return lastUses.get(decl,null);
		}
		return lu;
	}
	private LastUse hereSplit(Declaration decl){ // (as `here`, but without the sinks of the latest nesting)
		auto lu=lastUses.get(decl,null);
		if(!lu&&splits&&splits.isDeferred(decl)){
			createSplit(decl);
			return lastUses.get(decl,null);
		}
		return lu;
	}
	private void createSplit(Declaration decl){ // (as `nest` does, from the sink of the nesting, which the enclosing scope may have changed since)
		auto b=splits;
		if(decl.sstate!=SemState.completed){
			b.created[decl]=null;
			return;
		}
		auto from=b.source.created.get(decl,null);
		if(!from){
			assert(parent.sinks is b.source);
			from=parent.here(decl);
			assert(from&&from is b.source.created.get(decl,null));
		}
		lazySplit(decl,cast(NestedScope)b.sc,b,true,from);
	}
	void prepareChange(Declaration decl){ // (before the scope changes the variable: its last uses as at the nestings, see `createSplit`)
		here(decl);
	}
	LastUse peek(Declaration decl){ // (as `here`, but without creating the last uses of the nestings, whose variables are not used in their scopes: their sinks forward to the last uses that this returns, and their splits are lazy splits that remain such)
		return lastUses.get(decl,null);
	}
	Dependency dependencyAtNesting(Declaration decl){ // (of a variable from outside that this scope has not used yet, at its nesting)
		auto lu=peek(decl);
		while(lu&&lu.kind==LastUse.Kind.lazySplitSink&&lu.forwardTo) lu=lu.forwardTo; // (also when only nested scopes use it)
		if(lu) return lu.kind==LastUse.Kind.lazySplit?lu.depAtSplit.dup:Dependency(true);
		if(splits&&splits.isDeferred(decl)&&splits.deps.tracked(decl)) return splits.deps.getCopy(decl);
		return Dependency(true);
	}
	void createDeferred(scope bool delegate(Declaration) observable=null,Id[] candidates=null,bool restricted=false){ // (all last uses of the nestings, while the scope is as at the nestings, e.g., before a scope that diverges drops its variables; `observable`: only those of these variables; `restricted`: the identifiers of all of them are among `candidates`)
		foreach(b;only(splits,sinks)) if(b&&b.deferred){
			if(!restricted){
				foreach(k,d;b.order) if(!observable||observable(d)) here(d);
				continue;
			}
			Q!(size_t,Declaration)[] found; // (in the order of the table)
			foreach(id;candidates){
				size_t pos;
				if(!b.order.tryGetPosition(id,pos)) continue;
				auto d=b.order[id];
				if(!observable||observable(d)) found~=q(pos,d);
			}
			sort!"a[0]<b[0]"(found);
			foreach(f;found) here(f[1]);
		}
		release();
	}
	private void release(){ // (the last uses of the variables that the nestings did not use are not observable any more, e.g., after the merge)
		createDependents();
		foreach(b;only(splits,sinks)) if(b){
			b.deferred=false;
			b.order=SymbolTable.init;
			b.created=b.created.init;
			b.deps=Dependencies.init;
			b.source=null;
		}
	}
	static Declaration[] prepareMerge(scope NestedScope[] nestedScopes,out bool all){ // (before the merge changes the scopes: in each of them, the last uses of the variables that one of them uses; those, unless `all`)
		Declaration[] used;
		foreach(nsc;nestedScopes){
			if(nsc.diverges) continue; // (see `Scope.closeUnreachable`)
			auto b=nsc.lastUses.splits;
			if(!b||!b.deferred){ all=true; break; }
			foreach(d,lu;b.created) if(lu) used~=d;
		}
		foreach(nsc;nestedScopes){
			if(all) nsc.lastUses.createDeferred();
			else foreach(d;used) nsc.lastUses.prepareChange(d);
		}
		return all?null:used;
	}
	private static bool deferNesting(Scope sc){ // (the variables that a nesting does not use have no observable last uses in it, only those of the nestings of blocks of functions that analyze without errors, see `prepareNesting`)
		static if(language==silq) if(sc.getWithTransTrial()) return false;
		return cast(BlockScope)sc&&!sc.handler.failed&&sc.restrictsToChanges();
	}
	@property size_t numEntries(){ return lastUses.length; }
	@property MapX!(Declaration,LastUse) entries(){ return lastUses; } // (those that exist, see `here`)

	static final class Batch{ // (the last uses of a nesting, in the order of the table of the variables at the nesting, see `prepareNesting` and `nest`)
		Scope sc;
		SymbolTable order;
		size_t time,index,size; // (reserved, see `slot`)
		bool sinks; // (or splits)
		LastUse marker; // (in the list of the last uses of `sc`: after the sinks, which precede the nested scopes, or before the splits)
		bool deferred; // (the last uses of the variables that are not in `created` are only created when needed, see `here`)
		MapX!(Declaration,LastUse) created; // (`null` for a variable that the nesting does not split, see `nest`)
		Batch source; // (of deferred splits: the sinks of the nesting in the enclosing scope)
		Batch[] dependents; // (of sinks: the deferred splits whose source they are, see `createDependents`)
		Dependencies deps; // (of the deferred last uses: those of the scope at the nesting)
		size_t depsChanges;
		bool isDeferred(Declaration decl){
			return deferred&&decl !in created&&order.get(decl.getId,null) is decl&&!cast(DeadDecl)decl;
		}
		size_t slot(Declaration decl){ // (the position of the variable in the table at the nesting)
			size_t pos;
			auto ok=order.tryGetPosition(decl.getId,pos);
			assert(ok&&order.get(decl.getId,null) is decl);
			return pos;
		}
		bool inRegion(LastUse lu){ return lu.kind!=LastUse.Kind.marker&&lu.time>=time&&lu.time<time+size; }
	}
	Batch sinks,splits; // (of the latest nesting into the nested scopes of this scope, and of the nesting of this scope)
	private size_t reserveTime(size_t n){
		auto root=&this;
		while(root.parent) root=root.parent;
		auto r=root.clock;
		root.clock+=n;
		return r;
	}
	private Batch newBatch(Scope sc,SymbolTable order,bool sinks_){
		auto b=new Batch;
		b.sc=sc;
		b.order=order;
		b.size=order.positionLimit;
		b.sinks=sinks_;
		b.time=reserveTime(b.size+1);
		b.index=numAdded;
		numAdded+=b.size+1;
		return b;
	}
	private void addMarker(Batch b){
		auto lu=new LastUse(LastUse.Kind.marker,b.sc,null,null,null);
		lu.discarded=true; // (the walks only descend into the nested scopes after it, see `updateDependenciesOnConsumptionLocal`)
		lu.time=lu.consumedAt=b.sinks?b.time+b.size:b.time;
		lu.index=b.sinks?b.index+b.size:b.index;
		if(lastLastUse) lastLastUse.append(lu);
		lastLastUse=lu;
		b.marker=lu;
	}
	private void place(LastUse lu,Batch b){ // (in the order of the slots)
		auto at=b.marker;
		if(b.sinks){
			while(at.prev&&b.inRegion(at.prev)&&at.prev.time>lu.time) at=at.prev;
			lu.prev=at.prev;
			lu.next=at;
			if(at.prev) at.prev.next=lu;
			at.prev=lu;
		}else{
			while(at.next&&b.inRegion(at.next)&&at.next.time<lu.time) at=at.next;
			lu.next=at.next;
			lu.prev=at;
			if(at.next) at.next.prev=lu;
			at.next=lu;
			if(lastLastUse is at) lastLastUse=lu;
		}
	}
	private LastUse[] temporaries; // (those that depend on variables that may still be forgotten before them, see `temporary`)
	private size_t numTemporariesAtPrune;
	void temporary(Expression expr,Dependency dep,Scope sc)in{
		assert(!dep.isTop);
	}do{ // (an expression in a `const` position is uncomputed here, at the end of its statement, e.g., `X(s)` for `q⊕=X(s);`: a variable that is forgotten before is replaced by what it depends on, which has to be available here, e.g., not if `s:=dup(t);` follows `t:=q⊕1;` and neither `s` nor `t` is used after the statement)
		if(!dep.dependencies.length) return;
		auto lu=new LastUse(LastUse.Kind.temporary,sc,null,null,expr);
		lu.time=lu.consumedAt=tick();
		lu.index=numAdded++;
		lu.dep=dep.dup;
		noteMentions(lu,lu.dep);
		if(lastLastUse) lastLastUse.append(lu);
		lastLastUse=lu;
		temporaries~=lu;
		if(temporaries.length>2*numTemporariesAtPrune+16){
			bool forgettable(LastUse x){
				foreach(d;x.dep.dependencies) if(auto last=target(get(d,false))) if(!last.isConsumption()&&last.time<x.time) return true;
				return false;
			}
			temporaries=temporaries.filter!(x=>!x.discarded&&forgettable(x)).array;
			numTemporariesAtPrune=temporaries.length;
		}
	}
	static if(language==silq)
	void taken(Declaration decl,Identifier use,Scope sc){ // (until its inverse consumes `decl`, a variable that depends on it cannot be uncomputed either, e.g., `u` in `w[0]:=cnot(u,w[0]);` after `t:=dup(w[0]); u:=dup(t);`, where `t` is forgotten after its last use)
		auto lu=new LastUse(LastUse.Kind.taken,sc,decl,use,null);
		lu.time=lu.consumedAt=tick();
		lu.index=numAdded++;
		lu.dep=sc.getDependency(sc.trackingDecl(decl)).dup;
		noteMentions(lu,lu.dep);
		if(lastLastUse) lastLastUse.append(lu);
		lastLastUse=lu;
	}
	LastUse nestingPoint;
	private LastUse nestedAt; // (the last use of the enclosing scope that the walks descend into this scope after, at the nesting: `LastUse.remove` only moves it to an earlier one, see `mayReceive`)
	private MapSX!(Declaration,LastUse[]) mentions,mentionsBelow; // (in the outermost scope of the nestings: for each variable, the last uses that may mention it or a version split from it, see `mayReceive`)
	private bool unindexed; // (the walks always visit all last uses, e.g., of a copy for an instantiation, whose dependencies may share their sets with the original ones)
	private LastUses* root(){
		auto r=&this;
		while(r.parent) r=r.parent;
		return r;
	}
	private static void note(ref MapSX!(Declaration,LastUse[]) m,Declaration decl,LastUse lu){
		if(auto p=m.getPtr(decl)){
			if(!p.length||(*p)[$-1] !is lu) *p~=lu;
		}else m[decl]=[lu];
	}
	void noteMention(Declaration decl,LastUse lu){ // (`lu` may mention `decl`, see `LastUse.mentions`)
		auto r=root();
		note(r.mentions,decl,lu);
		for(auto d=decl.splitFrom;d;d=d.splitFrom) note(r.mentionsBelow,d,lu);
	}
	void noteSplitFromChanged(Declaration decl){ // (the last uses that may mention `decl` or a version split from it, for the new versions it is split from)
		auto r=root();
		foreach(m;only(r.mentions.get(decl,null),r.mentionsBelow.get(decl,null)))
			foreach(lu;m)
				for(auto d=decl.splitFrom;d;d=d.splitFrom) note(r.mentionsBelow,d,lu);
	}
	void noteMentions(LastUse lu,ref Dependency dep){
		if(!dep.isTop) foreach(x;dep.dependencies) noteMention(x,lu);
	}
	bool mayReceive(LastUse start,LastUse consumed,bool descend){ // (whether the walk of `LastUse.updateDependenciesOnConsumptionLocal` from `start` in this scope visits a last use other than `consumed` whose dependencies mention a version of the consumed variable: the others are not changed, as their checks give the same results again)
		if(unindexed||root().unindexed) return true;
		auto r=root();
		bool inRegion(LastUse lu){
			if(lu is consumed||lu.discarded) return false;
			if(!lu.prev&&!lu.next&&lu !is lu.scope_.lastUses.lastLastUse) return false; // (removed)
			if(lu.scope_ is start.scope_) return lu.index>=start.index;
			if(!descend) return false;
			auto lus=&lu.scope_.lastUses;
			while(lus.parent&&lus.parent !is &start.scope_.lastUses) lus=lus.parent;
			return lus.parent&&lus.nestedAt&&lus.nestedAt.index>=start.index;
		}
		bool visit(ref MapSX!(Declaration,LastUse[]) m,Declaration x,bool below){
			auto p=m.getPtr(x);
			if(!p) return false;
			bool found=false;
			size_t j=0;
			foreach(lu;*p){
				if(!lu.mentions(x,below)) continue; // (stale)
				(*p)[j++]=lu;
				if(!found&&inRegion(lu)) found=true;
			}
			*p=(*p)[0..j];
			return found;
		}
		auto decl=consumed.decl;
		if(visit(r.mentionsBelow,decl,true)) return true;
		for(auto x=decl;x;x=x.splitFrom) if(visit(r.mentions,x,false)) return true;
		return false;
	}
	private Declaration[] consumedLive; // (whose last uses may be consumptions, e.g., temporaries until the end of their statements)
	private size_t numConsumedLiveAtPrune;
	private void noteConsumed(Declaration decl,Scope sc){
		consumedLive~=decl;
		if(consumedLive.length>2*numConsumedLiveAtPrune+16){
			consumedLive=consumedLive.filter!(d=>sc.rnsymtab.get(d.getId,null) is d).array;
			numConsumedLiveAtPrune=consumedLive.length;
		}
	}
	private Declaration[] prunedLive; // (the pruned candidates that may be in the table, see `pruneCancelCandidates`)
	private size_t numPrunedLiveAtPrune;
	private void notePruned(Declaration decl,Scope sc){
		prunedLive~=decl;
		if(prunedLive.length>2*numPrunedLiveAtPrune+16){
			prunedLive=prunedLive.filter!(d=>d in prunedCandidates&&sc.rnsymtab.get(d.getId,null) is d).array;
			numPrunedLiveAtPrune=prunedLive.length;
		}
	}
	private Declaration[] eagerNesting(Batch b,Scope sc){ // (the variables whose last uses a nesting creates at once: those whose dependencies or the dependencies at their last uses mention variables, those that are `const`, and those whose last uses are consumptions, in the order of the table)
		Declaration[] candidates=cancelCandidates.dup.array~prunedLive~sc.dependencies.nontrivialKeys()~consumedLive;
		foreach(d;sc.constBlocked()) if(sc.isConst(d)) candidates~=d;
		Q!(size_t,Declaration)[] r;
		SetX!Declaration seen;
		foreach(d;candidates){
			if(d in seen||!b.isDeferred(d)) continue;
			seen.insert(d);
			r~=q(b.slot(d),d);
		}
		sort!"a[0]<b[0]"(r);
		return r.map!(x=>x[1]).array;
	}
	private void createDependents(){ // (before the sinks of the latest nesting are released or replaced: the deferred last uses of its nested scopes that were not merged, e.g., of an analysis that is discarded, which a later renaming can still reach)
		if(!sinks) return;
		foreach(c;sinks.dependents) if(c.deferred) c.sc.lastUses.createDeferred();
		sinks.dependents=null;
	}
	void prepareNesting(Scope parent)do{
		createDependents();
		if(!deferNesting(parent)){
			foreach(k,d;parent.rnsymtab){
				if(cast(DeadDecl)d) continue;
				lazySplitSink(d,parent,null);
			}
			nestingPoint=lastLastUse;
			sinks=null;
			return;
		}
		auto b=newBatch(parent,parent.rnsymtab.dup,true);
		bool any=!!lastLastUse;
		if(!any) foreach(k,d;b.order) if(!cast(DeadDecl)d){ any=true; break; }
		if(any) addMarker(b);
		b.deferred=true;
		b.deps=parent.dependencies.dup;
		b.depsChanges=parent.dependencies.numChanges;
		auto eager=eagerNesting(b,parent);
		foreach(d;eager) lazySplitSink(d,parent,b);
		nestingPoint=b.marker;
		sinks=b;
	}
	void nest(NestedScope r)in{
		with(r.lastUses){
			assert(!parent);
			assert(!lastUses.length);
			assert(!lastLastUse);
		}
	}do{
		//imported!"util.io".writeln("NESTING IN: ",lastUses);
		//imported!"util.io".writeln("NESTING IN: ",r.parent.dependencies," ",r.dependencies);
		r.lastUses.parent=&this;
		r.lastUses.nestedAt=nestingPoint;
		if(nestingPoint) nestingPoint.nestedAfter~=r;
		Batch b=null;
		void split(Declaration d){
			if(cast(DeadDecl)d) return;
			if(d.sstate!=SemState.completed) return;
			auto lu=here(d);
			if(!lu) return; // TODO: ok?
			while(lu.forwardTo) lu=lu.forwardTo;
			if(lu.kind==LastUse.Kind.consumption) return;
			if((r.parent.handler.nerrors||r.parent.handler.failed)&&!hasSplitSource(d,r.parent)) return; // (error recovery: e.g., after the error for a use of `t` that the transformation of a `with` statement consumed)
			//imported!"util.io".writeln("SPLITTING: ",d," ",d.mergedFrom," ",d.splitInto);
			r.lastUses.lazySplit(d,r,b);
		}
		if(!sinks||!sinks.deferred){ // (as the sinks, see `prepareNesting`)
			foreach(k,d;r.parent.rnsymtab) split(d);
			return;
		}
		b=r.lastUses.newBatch(r,r.parent.rnsymtab.dup,false);
		r.lastUses.addMarker(b);
		if(sinks.sc is r.parent&&sinks.order.numChanges==r.parent.rnsymtab.numChanges&&sinks.depsChanges==r.parent.dependencies.numChanges){ // (the variables whose sinks were created, see `prepareNesting`)
			b.deferred=true;
			b.source=sinks;
			sinks.dependents~=b;
			b.deps=sinks.deps;
			Declaration[] eager;
			foreach(d,_;sinks.created) if(b.isDeferred(d)) eager~=d;
			eager~=eagerNesting(b,r.parent);
			Q!(size_t,Declaration)[] ordered;
			SetX!Declaration seen;
			foreach(d;eager){
				if(d in seen) continue;
				seen.insert(d);
				ordered~=q(b.slot(d),d);
			}
			sort!"a[0]<b[0]"(ordered);
			foreach(x;ordered) split(x[1]);
		}else foreach(k,d;r.parent.rnsymtab) split(d);
		r.lastUses.splits=b;
	}
	private void retire(LastUse lastUse){
		if(!LastUse.inBranch(lastUse.scope_)) return; // (only the checks of the branch order read the history, see `checkBranchOrder`)
		retired[lastUse.decl]~=lastUse;
	}
	private void add(LastUse lastUse,Dependency* atSplit=null,Batch batch=null,bool deferred=false)in{
		assert(!!lastUse.scope_);
		with(LastUse.Kind){
			assert(lastUse.kind!=constUse||lastUse.parent);
		}
		if(lastUse.use&&lastUse.kind!=LastUse.Kind.capture){
			//assert(lastUse.use.scope_ is lastUse.scope_);
			assert(!lastUse.use.meaning||lastUse.use.meaning is lastUse.decl);
		}else{
			with(LastUse.Kind){
				assert(lastUse.kind.among(definition,lazySplitSink,lazySplit,lazyMerge,capture,constPinned,synthesizedForget));
			}
		}
		assert(!lastUse.prev&&!lastUse.next);
	}do{
		//imported!"util.io".writeln("ADDING LU: ",lastUse);
		lastUse.time=lastUse.consumedAt=batch?batch.time+batch.slot(lastUse.decl):tick();
		if(atSplit) lastUse.dep=atSplit.dup;
		else if(deferred&&lastUse.scope_.trackingDecl(lastUse.decl) is lastUse.decl&&batch.deps.tracked(lastUse.decl)) lastUse.dep=batch.deps.getCopy(lastUse.decl); // (as at the nesting)
		else lastUse.dep=lastUse.scope_.getDependency(lastUse.scope_.trackingDecl(lastUse.decl)).dup;
		lastUse.atSplit=!!atSplit;
		if(lastUse.dep.isTop){
			// TODO: make sure classical variables have dependency ∅ instead?
			import ast.semantic_:typeForDecl;
			auto type=typeForDecl(lastUse.decl);
			if(type&&type.isClassical) lastUse.dep=Dependency(false);
			else static if(language==silq){
				import ast.semantic_:classicalUnderFacts;
				if(lastUse.kind==LastUse.Kind.synthesizedForget&&classicalUnderFacts(type,lastUse.scope_)) lastUse.dep=Dependency(false); // (its value has no quantum components, e.g., `x:𝔹^n` in the branch of `if n=0`, see `Scope.canForget`)
			}
		}
		assert(lastUse.kind!=LastUse.kind.synthesizedForget||!lastUse.dep.isTop||lastUse.decl.isSemError());
		noteMentions(lastUse,lastUse.dep);
		if(lastUse.kind==LastUse.Kind.synthesizedForget)
			lastUse.scope_.noteDependencyResolved(lastUse.dep);
		if(deferred){} // (not `const` at the nesting, see `eagerNesting`)
		else if(auto read=lastUse.scope_.isConst(lastUse.decl)){
			//imported!"util.io".writeln("ADDING CONST BLOCK: ",lastUse," ",read," ",read.loc);
			if(auto prop=lastUse.scope_.declProps.tryGet(lastUse.decl)){
				//imported!"util.io".writeln(read," ",prop.constBlock," ",lastUse.dep);
				assert(!lastUse.constBlock,text(lastUse," ",lastUse.constBlock));
				lastUse.constBlock=prop.constBlock;
				if(lastUse.constBlock.length&&lastUse.constBlock.back is lastUse.use)
					lastUse.constBlock.popBack(); // TODO: ok?
			}
		}
		if(auto prevLastUse=batch?lastUses.get(lastUse.decl,null):here(lastUse.decl)){
			//imported!"util.io".writeln("PREVIOUS: ",prevLastUse);
			bool keep=lastUse.kind==LastUse.Kind.lazySplitSink;
			auto prev=prevLastUse; // (the last use that a `lazySplitSink` stands for)
			while(prev.forwardTo) prev=prev.forwardTo;
			if(lastUse.kind==LastUse.Kind.constUse&&prev.kind==LastUse.kind.lazyMerge){
				//imported!"util.io".writeln("ATTACHING CONSTCONSUME: ",lastUse);
				lastUse.constConsume=prev;
				keep=true;
			}
			if(prev.prevImplicitDup){
				lastUse.prevImplicitDup=prev.prevImplicitDup;
			}
			if(prev.kind==LastUse.Kind.constPinned){
				if(prev.use&&prev.use.implicitDup){
					lastUse.prevImplicitDup=prev;
					keep=true;
				}
			}
			if(lastUse.kind==LastUse.Kind.synthesizedForget&&prev.splitFrom&&prev.kind==LastUse.Kind.lazySplit&&LastUse.isBranch(lastUse.scope_)){
				lastUse.atSplit=true;
				(cast(NestedScope)lastUse.scope_).forgottenAtSplit~=q(lastUse.decl,lastUse);
			}
			if(prevLastUse.splitFrom){
				//imported!"util.io".writeln("PINNING SPLITS: ",lastUse," ",prevLastUse);
				if(lastUse.kind!=LastUse.Kind.lazySplitSink)
					prevLastUse.pin();
				lastUse.splitSource=prevLastUse;
				keep=true;
			}else if(prevLastUse.splitSource){
				assert(!!prevLastUse.splitSource.splitFrom);
				if(lastUse.kind!=LastUse.Kind.lazySplitSink) prevLastUse.splitSource.pin(); // (as without a nested statement before it that does not use the variable, e.g., for the capture of `k` in `if c { if p { } g:=(){ return k; }; return 0; }`)
				lastUse.splitSource=prevLastUse.splitSource;
			}
			if(!keep){
				if(prevLastUse.forwardTo){
					assert(prevLastUse.forwardTo !is lastLastUse);
					prevLastUse.forwardTo.remove();
				}
				if(prevLastUse.constConsume){
					assert(prevLastUse.constConsume !is lastLastUse);
					prevLastUse.constConsume.remove();
				}
				if(prevLastUse.splitSource){
					assert(prevLastUse.splitSource !is lastLastUse);
					prevLastUse.splitSource.remove();
				}
				if(lastLastUse is prevLastUse)
					lastLastUse=prevLastUse.prev;
				prevLastUse.remove();
			}
			lastUses.remove(lastUse.decl);
			retire(prevLastUse); // TODO: needed?
		}
		lastUse.index=batch?batch.index+batch.slot(lastUse.decl)+!batch.sinks:numAdded++;
		lastUses[lastUse.decl]=lastUse;
		if(lastUse.kind==LastUse.Kind.consumption) noteConsumed(lastUse.decl,lastUse.scope_);
		noteCancelCandidate(lastUse.decl);
		if(batch){
			batch.created[lastUse.decl]=lastUse;
			place(lastUse,batch);
		}else{
			if(lastLastUse) lastLastUse.append(lastUse);
			lastLastUse=lastUse;
		}
		if(lastUse.isConsumption()||lastUse.use&&lastUse.use.implicitDup) lastUse.recordCancelable();
		if(lastUse.isConsumption()){
			static if(language==silq) lastUse.noteBranchEvent();
			if(lastUse.splitSource&&lastUse.splitSource.splitFrom)
				lastUse.splitSource.splitFrom.markConsumed(lastUse.use,false,true,lastUse.consumedComponent,false,lastUse.scope_);
			lastUse.updateDependenciesOnConsumption();
		}
	}
	size_t clock=0;
	private size_t numWalks; // (see `LastUse.updateDependenciesOnConsumptionLocal`)
	private Q!(LastUse,size_t)[] walkUndo;
	private Q!(NestedScope,Dependency,Dependency)[] branchEnds; // (the dependencies of the variables of the walks at the ends of the branches that they visited and after the merges of their conditionals, see `LastUse.updateDependenciesOnConsumptionLocal`)
	private IdMapSX!(Identifier,size_t) constReadEnds; // (in the outermost scope of the nestings: when the `const` reads of variables that are consumed during them end, see `LastUse.consumesConst`)
	void constReadsEnd(Identifier[] reads){
		auto time=tick(),r=root();
		foreach(x;reads) r.constReadEnds[x]=time;
	}
	private bool constReadsEndedBefore(Identifier[] reads,size_t at){
		auto r=root();
		foreach(x;reads){
			auto p=r.constReadEnds.getPtr(x);
			if(!p||*p>=at) return false;
		}
		return true;
	}
	size_t tick(){ // (the analysis of a function adds the last uses of its scopes in program order)
		auto root=&this;
		while(root.parent) root=root.parent;
		return root.clock++;
	}
	void definition(Declaration decl,Expression defExp)in{
		assert(!!decl.scope_);
	}do{
		if(decl.isSemError()&&decl.scope_.rnsymtab.get(decl.getId,null) !is decl) return; // (not declared)
		Identifier use=null;
		add(new LastUse(LastUse.Kind.definition,decl.scope_,decl,use,defExp));
	}
	private void lazySplitSink(Declaration decl,Scope sc,Batch batch,bool deferred=false)in{
		assert(decl.scope_&&sc);
	}do{
		auto lu=new LastUse(LastUse.Kind.lazySplitSink,sc,decl,null,null);
		lu.forwardTo=sc.lastUses.hereSplit(decl);
		while(lu.forwardTo&&lu.forwardTo.kind==LastUse.Kind.lazySplitSink&&lu.forwardTo.forwardTo) // (an earlier sink stands for the same last use, e.g., where the variable is not used between two conditionals; a pinned one stays, see `removeFromUnusedSiblings`)
			lu.forwardTo=lu.forwardTo.forwardTo;
		if(auto p=lu.forwardTo) while(p.forwardTo&&p.forwardTo.kind==LastUse.Kind.constPinned&&p.forwardTo.forwardTo) // (behind the pinned one, the pinned sinks before it stand for the same last use, e.g., where a condition reads a `const` variable)
			p.forwardTo=p.forwardTo.forwardTo;
		add(lu,null,batch,deferred);
	}
	private bool hasSplitSource(Declaration decl,Scope parent){ // (see `LastUse.getSplitFrom`)
		auto source=parent.getSplit(decl);
		while(source.splitFrom&&source.splitFrom.scope_.isNestedIn(parent)) source=source.splitFrom;
		return !!here(source);
	}
	private void lazySplit(Declaration decl,NestedScope sc,Batch batch,bool deferred=false,LastUse from=null)in{
		assert(decl.scope_&&sc);
		assert(sc.isNestedIn(decl.scope_));
	}do{
		auto lu=new LastUse(LastUse.Kind.lazySplit,sc,decl,null,null);
		lu.splitFrom=from;
		auto splitFrom=lu.getSplitFrom();
		//assert(splitFrom.kind==LastUse.Kind.lazySplitSink,text(splitFrom)); // TODO (fails in nested scopes in lowerings e.g. && and ||)
		add(lu,null,batch,deferred);
		lu.depAtSplit=lu.dep.dup;
		if(splitFrom){
			auto p=splitFrom;
			while(p.forwardTo) p=p.forwardTo;
			if(p.kind.among(LastUse.Kind.implicitDup,LastUse.Kind.constPinned)&&p.use&&p.use.implicitDup) lu.prevImplicitDup=p;
			else if(p.prevImplicitDup) lu.prevImplicitDup=p.prevImplicitDup;
		}
		//imported!"util.io".writeln("SPLITTED: ",lu.getSplitFrom()," ",lu);
	}
	void lazyMerge(Declaration decl,Scope sc,NestedScope[] nestedScopes)in{
		assert(sc&&nestedScopes.length);
	}do{
		auto lu=new LastUse(LastUse.Kind.lazyMerge,sc,decl,null,null,nestedScopes);
		foreach(nsc;nestedScopes) nsc.mergeLastUses~=lu;
		add(lu);
		LastUse inBranch=null; // (the last one, if an implicit `dup` also precedes the conditional)
		foreach(nsc;nestedScopes){
			if(!LastUse.mergesSameValue(decl,nsc)) continue;
			auto nlu=nsc.lastUses.here(LastUse.versionIn(decl,nsc));
			while(nlu&&nlu.forwardTo) nlu=nlu.forwardTo;
			if(!nlu) continue;
			auto dup=nlu.kind.among(LastUse.Kind.implicitDup,LastUse.Kind.constPinned)&&nlu.use&&nlu.use.implicitDup?nlu:nlu.prevImplicitDup;
			if(dup&&dup !is lu.prevImplicitDup){
				inBranch=dup;
				break;
			}
		}
		if(inBranch) lu.prevImplicitDup=inBranch;
	}
	void synthesizedForget(Declaration decl,Identifier use,Scope sc,Expression parent,Dependency* atSplit=null)in{
		if(use){
			assert(use.byRef);
			assert(!use.constLookup);
			assert(use.meaning is decl);
			assert(use.scope_ is sc);
		}
	}do{
		//imported!"util.io".writeln("SYNTHESIZEDFORGET: ",use?text(use.loc):"<?>");
		add(new LastUse(LastUse.Kind.synthesizedForget,sc,decl,use,parent),atSplit);
	}
	bool dependencyAtSplit(Declaration decl,Scope sc,ref Dependency result,ref LastUse split){ // (of a version that is not used after its split: the dependency there, after the forgets since then; `split`: its last use in the branch)
		if(!splitDependency(decl,result,split)) return false;
		Scope.substituteConsumed(result,sc.consumedDepLog);
		return !result.isTop||split.scope_ is sc&&enclosingSplitDependency(split,result);
	}
	private static bool enclosingSplitDependency(LastUse lu,ref Dependency result){ // (of a version in a branch that the enclosing branches did not use before either: what it depended on at the split of one of them, whose siblings can have consumed that since then, e.g., `t` for `u` in `t:=dup(x); u:=dup(t); if c { return t; } else if d { x:=X(x); forget(u); return t; } …`, where `u` depends on `x` after the first branch)
		auto sc=cast(NestedScope)lu.scope_;
		bool available(){ // (as the versions in `sc`)
			SetX!Declaration seen;
			for(bool changed=true;changed&&!result.isTop;){
				changed=false;
				foreach(d;result.dependencies.dup){
					if(d in seen) continue;
					seen.insert(d);
					auto s=sc.getSplit(d);
					if(s !is d) result.replace(d,s);
					else if(sc.rnsymtab.get(d.getId,null) is d||sc.consumedDepLog.getPtr(d)) continue;
					else{
						Dependency* dep=null; // (consumed before a split)
						for(auto p=cast(NestedScope)sc.parent;p&&!dep;p=cast(NestedScope)p.parent) dep=p.consumedDepLog.getPtr(d);
						if(!dep) return false;
						result.replace(d,*dep);
					}
					changed=true;
					break;
				}
			}
			Scope.substituteConsumed(result,sc.consumedDepLog);
			return !result.isTop;
		}
		for(auto nsc=sc;nsc;){
			auto outer=cast(NestedScope)nsc.parent;
			if(!outer||!lu.splitFrom||!LastUse.isBranch(outer)||nsc.getFunction() !is outer.getFunction()) return false;
			lu=outer.lastUses.here(lu.splitFrom.decl);
			while(lu&&lu.forwardTo) lu=lu.forwardTo;
			if(!lu||!lu.splitFrom||!(lu.kind==LastUse.Kind.lazySplit||lu.kind==LastUse.Kind.constPinned&&!lu.use)) return false; // (pinned by a sibling of `nsc`)
			if(!lu.depAtSplit.isTop){
				result=lu.depAtSplit.dup;
				if(available()) return true;
			}
			nsc=outer;
		}
		return false;
	}
	private bool splitDependency(Declaration decl,ref Dependency result,ref LastUse split){ // (in terms of the versions here)
		static bool isLoop(NestedScope nsc){ return nsc.getSiblingScopes().any!(s=>cast(BlockScope)s&&((cast(BlockScope)s).isLoopBody||(cast(BlockScope)s).isLoopEntry)); }
		auto lu=here(decl);
		if(!lu) return false;
		while(lu.forwardTo) lu=lu.forwardTo;
		if(lu.kind==LastUse.Kind.lazyMerge){ // (continues the version of the only branch that reaches the merge, e.g., after the other one returns)
			if(lu.nestedScopes.length!=1||!LastUse.isBranch(lu.nestedScopes[0])) return false;
			auto nsc=lu.nestedScopes[0];
			if(nsc.getSiblingScopes().any!(s=>s !is nsc&&!(cast(BlockScope)s&&(cast(BlockScope)s).returns&&!(cast(BlockScope)s).loweredReturns))) return false; // (the HQIR merges the versions after a branch that aborts, after the splits; also after a branch whose returns `--remove-loops` lowers, which then reaches the merge, see `BlockScope.loweredReturns`)
			auto cdecl=LastUse.versionIn(decl,nsc);
			if(cdecl is decl||!nsc.lastUses.splitDependency(cdecl,result,split)) return false;
			foreach(d;result.dependencies.dup){
				if(d.scope_ !is nsc) continue;
				if(!d.mergedInto) return false; // (consumed in the branch)
				result.replace(d,d.mergedInto);
			}
			return true;
		}
		if(!lu.splitFrom||lu.kind!=LastUse.Kind.lazySplit) return false;
		auto nsc=cast(NestedScope)lu.scope_;
		if(!nsc) return false;
		if(LastUse.isBranch(nsc)){
			if(lu.depAtSplit.isTop) return false;
			split=lu;
			result=lu.depAtSplit.dup;
			return true;
		}
		if(!lu.dep.isTop||nsc.getSiblingScopes().length!=1||isLoop(nsc)) return false; // (a block that does not split the version, e.g., the continuation of a `return` under quantum control)
		if(!nsc.parent.lastUses.splitDependency(lu.splitFrom.decl,result,split)) return false;
		Scope.substituteConsumed(result,nsc.parent.consumedDepLog);
		if(result.isTop) return false;
		foreach(d;result.dependencies.dup){
			auto s=nsc.getSplit(d);
			if(s !is d) result.replace(d,s);
		}
		return true;
	}
	void implicitDup(Identifier use)in{
		assert(!!use);
		assert(use.implicitDup);
		assert(!use.constLookup);
		assert(!!use.meaning);
		assert(!!use.scope_);
	}do{
		add(new LastUse(LastUse.Kind.implicitDup,use.scope_,use.meaning,use,null));
		use.scope_.noteImplicitDup(use);
		//imported!"util.io".writeln("IMPLICIT DUP: ",use," ",use.loc," ",lastUses);
	}
	void constUse(Identifier use,ref Expression parent,bool isStatement,bool inType)in{
		assert(use&&use.meaning);
		assert(use.constLookup||use.implicitDup);
		assert(!!use.scope_,text(use.loc," ",parent));
		assert(!!parent&&(parent.isSemError()||parent.isSemCompleted()),text(parent));
	}do{
		//imported!"util.io".writeln("CONST USE: ",use.loc," ",parent," ",use.meaning);
		void finish(Expression e){
			if(parent.isSemError()) e.setSemError();
			else e.setSemCompleted();
		}
		LetExp getLet(){
			if(auto le=cast(LetExp) parent) if(canAddForget(le)) return le; // (not a `let` with a block, e.g., in a `const` position, see `generalLetExpSemantic`)
			import ast.type:unit;
			import ast.semantic_:freshName;
			auto name=new Identifier(freshName());
			auto var=mk!VarDecl(parent.loc,name);
			var.scope_=use.scope_;
			var.vtype=parent.type;
			finish(var);
			auto makeId(){
				auto id=name.copy();
				id.loc=parent.loc;
				id.scope_=use.scope_;
				id.byRef=true;
				id.constLookup=false;
				id.meaning=var;
				id.type=parent.type;
				finish(id);
				return id;
			}
			auto def=mk!DefineExp(parent.loc,makeId,parent);
			def.type=unit;
			finish(def);
			auto s=new CompoundExp([def]);
			s.loc=def.loc;
			s.type=unit;
			finish(s);
			auto le=mk!LetExp(parent.loc,s,makeId);
			le.forgetWrapper=true;
			le.type=parent.type;
			le.constLookup=parent.constLookup; // (it takes the place of `parent`, which can be a `const` result, see below)
			finish(le);
			return le;
		}
		auto depOk=!use.scope_.getDependency(use.scope_.trackingDecl(use.meaning)).isTop;
		if(!inType&&depOk){
			if(isStatement){
				auto ce=cast(CompoundExp)parent;
				if(!ce||!canAddForget(ce)){
					import ast.semantic_:definitelyReturns;
					if(!definitelyReturns(parent)){
						auto s=new CompoundExp([parent]);
						s.loc=parent.loc;
						s.type=unit;
						finish(s);
						if(parent.isSemError()) s.setSemError();
						else s.setSemCompleted();
						parent=s;
					}
				}
			}else if((!parent.constLookup||parent.type&&parent.type.isClassical())&&!cast(Identifier)parent) // (a classical value does not borrow from the variable)
				parent=getLet();
		}
		//imported!"util.io".writeln("MADE: ",parent);
		add(new LastUse(LastUse.Kind.constUse,use.scope_,use.meaning,use,parent));
	}
	void consumption(Declaration decl,Identifier use,Scope sc,Expression consumedComponent=null)in{
		assert(here(decl)||decl.isSemError(),text(decl," ",lastUses," ",cast(void*)decl," ",lastUses.keys.filter!(d=>d.getName is decl.getName).map!(d=>cast(void*)d)));
		assert(!!sc);
		if(use){
			assert(!use.meaning||use.meaning is decl,text(use," ",decl," ",use.meaning));
			assert(!use.constLookup);
			assert(!use.implicitDup);
			//assert(use.scope_ is sc);
		}
	}do{
		//imported!"util.io".writeln("CONSUMPTION: ",decl," ",use);
		auto lu=new LastUse(LastUse.Kind.consumption,sc,decl,use,null);
		lu.consumedComponent=consumedComponent;
		lu.noteConstBlocksAllow();
		add(lu);
	}
	void capture(Declaration decl,Identifier use,Scope sc,Declaration parent){
		add(new LastUse(LastUse.Kind.capture,sc,decl,use,parent));
	}

	// copy another scope's final state, translating declarations and scopes
	// (used to give independently scoped instantiation twins their own state)
	void remapFrom(ref LastUses src,Declaration delegate(Declaration) mapDecl,Scope delegate(Scope) mapScope){
		src.createDeferred();
		unindexed=true;
		MapSX!(LastUse,LastUse) nmap;
		LastUse remap(LastUse lu){
			if(!lu) return null;
			if(auto p = nmap.getPtr(lu)) return *p;
			auto ndecl=lu.decl?mapDecl(lu.decl):null;
			if(lu.decl&&!ndecl) return null;
			auto r=lu.dup;
			nmap[lu]=r;
			r.decl=ndecl;
			r.scope_=lu.scope_?mapScope(lu.scope_):null;
			r.forwardTo=remap(lu.forwardTo);
			r.constConsume=remap(lu.constConsume);
			r.prevImplicitDup=remap(lu.prevImplicitDup);
			r.splitFrom=remap(lu.splitFrom);
			r.splitSource=remap(lu.splitSource);
			r.nestedScopes=null;
			foreach(nsc;lu.nestedScopes){
				if(auto nnsc=cast(NestedScope)mapScope(nsc)){
					r.nestedScopes~=nnsc;
					nnsc.mergeLastUses~=r;
				}
			}
			r.prev=remap(lu.prev);
			r.next=remap(lu.next);
			return r;
		}
		foreach(d,lu;src.lastUses)
			if(auto nd=mapDecl(d)) if(auto r=remap(lu)) lastUses[nd]=r;
		foreach(d,_;lastUses) noteCancelCandidate(d);
		foreach(d,lus;src.retired)
			if(auto nd=mapDecl(d)) foreach(lu;lus) if(auto r=remap(lu)) retired[nd]~=r;
		lastLastUse=remap(src.lastLastUse);
		temporaries=src.temporaries.map!remap.array;
		numAdded=src.numAdded;
		clock=src.clock;
	}

	LastUse get(Declaration decl,bool forceHere){
		if(auto lu=here(decl))
			return lu;
		if(forceHere||!parent) return null;
		return parent.get(decl,false);
	}

	bool canForget(Declaration decl,bool forceHere,bool forceConsumed,ReturnExp earlyReturn=null){
		return getForgettability(decl,forceHere,forceConsumed,earlyReturn)>=(forceConsumed?LastUse.Forgettability.consumable:LastUse.Forgettability.forgettable);
	}
	private LastUse.Forgettability getForgettability(Declaration decl,bool forceHere,bool forceConsumed,ReturnExp earlyReturn=null){
		auto lastUse=here(decl);
		if(!lastUse&&!forceHere&&parent)
			return parent.getForgettability(decl,false,forceConsumed,earlyReturn);
		return lastUse?lastUse.getForgettability(forceConsumed,earlyReturn):LastUse.Forgettability.none;
	}
	bool canRedefine(Declaration decl){
		//imported!"util.io".writeln("CAN REDEFINE: ",decl," ",lastUses," ",lastUses.get(decl,null));
		if(auto lastUse=here(decl))
			return lastUse.canRedefine();
		return parent&&parent.canRedefine(decl);
	}
	bool betterUnforgettableError(Declaration decl,Scope sc){
		auto lastUse=here(decl);
		if(!lastUse&&parent)
			return parent.betterUnforgettableError(decl,sc);
		return lastUse&&lastUse.betterUnforgettableError(sc);
	}
	void dropForgetAtSplit(Declaration decl){ // (the version from before the split is forgotten earlier now, after all branches have forgotten theirs at the split: the forget of `decl` there does not happen any more, so the variables that it depends on do not need to be available there, e.g., `u` for `v` in `u:=!z; v:=u⊕w; t:=v; if k=1{ z:=X(z); if k=2{ w:=X(w); } }`)
		auto lu=here(decl);
		if(lu&&lu.kind==LastUse.Kind.synthesizedForget&&lu.atSplit&&!lu.use&&!lu.forwardTo) lu.discarded=true;
	}
	void forget(Declaration decl,bool forceConsumed,ReturnExp earlyReturn=null)in{
		assert(canForget(decl,false,forceConsumed,earlyReturn));
	}do{
		auto lastUse=here(decl);
		if(!lastUse){
			assert(!!parent);
			return parent.forget(decl,forceConsumed,earlyReturn);
		}
		lastUse.forget(forceConsumed,earlyReturn);
	}
	void pin(Declaration decl,bool forceHere){
		if(!decl.scope_) return;
		if(auto lastUse=here(decl)) lastUse.pin();
		else if(!forceHere&&parent) parent.pin(decl,false);
		//decl.scope_.lastUses.lastUses.remove(decl);
		foreach_reverse(split;decl.splitInto){ // (from the latest one: those before one that this pinned are pinned already, as their scopes ended)
			assert(!!split.scope_);
			auto lus=split.scope_.lastUses;
			if(auto lu=lus.here(split)) if(lu.splitsPinned) break;
			lus.pin(split,true);
			if(auto lu=lus.here(split)) lu.splitsPinned=true;
		}
	}
	bool canCancelImplicitDup(Declaration decl){
		if(auto lastUse=here(decl))
			return lastUse.canCancelImplicitDup();
		return false;
	}
	bool consumedByImplicitDup(Declaration decl){
		if(auto lastUse=here(decl))
			return lastUse.consumedByImplicitDup();
		return false;
	}
	bool cancelImplicitDup(Declaration decl){
		if(auto lastUse=here(decl))
			return !lastUse.isConsumption()&&lastUse.cancelImplicitDup(); // (consumed already, e.g., `t` in `g(X(t),a)` for `if X(t) { a:=g(X(t),a); }` after `t:=dup(a);`, where the condition consumes it: reported)
		return false;
	}
	bool unusedSplitOfImplicitDup(Declaration decl){ // (a version that the branch does not use, whose value an implicit `dup` before the split keeps, e.g., `b` for `t:=measure(b); if c { } else { return a; }`)
		auto lastUse=here(decl);
		while(lastUse&&lastUse.forwardTo&&lastUse.kind==LastUse.Kind.lazySplitSink) lastUse=lastUse.forwardTo; // (also after nested conditionals that do not use it, e.g., `if d { }` in that branch)
		return lastUse&&!lastUse.forwardTo&&lastUse.kind==LastUse.Kind.lazySplit&&lastUse.prevImplicitDup&&canForget(decl,false,false);
	}

	void replaceDecl(Declaration splitFrom,Declaration splitInto)in{
		// assert(splitInto !in lastUses); // TODO
	}do{
		//imported!"util.io".writeln("REPLACING: ",splitFrom," ",splitInto);
		if(splitFrom in lastUses){
			lastUses[splitInto]=lastUses[splitFrom];
			lastUses.remove(splitFrom);
			if(auto t=target(lastUses[splitInto])) if(t.kind==LastUse.Kind.consumption&&t.scope_) noteConsumed(splitInto,t.scope_);
			cancelCandidates.remove(splitFrom);
			prunedCandidates.remove(splitFrom);
			noteCancelCandidate(splitInto);
		}
		foreach(lu;lastUses) lu.replaceDecl(splitFrom,splitInto);
		if(splitFrom in retired){
			retired[splitInto]=retired[splitFrom];
			retired.remove(splitFrom);
		}
		foreach(lus;retired)
			foreach(lu;lus)
				lu.replaceDecl(splitFrom,splitInto);
		foreach(lu;temporaries) lu.replaceDecl(splitFrom,splitInto);
	}

	void merge(bool isLoop,Scope parent,scope NestedScope[] nestedScopes,Declaration[] candidates=null,bool all=true){ // (`candidates`: unless `all`, the variables of `parent` whose merges may not be trivial, in the order of its table)
		//imported!"util.io".writeln("MERGING: ",parent," ",nestedScopes);
		void mergeVariable(Declaration decl){
			if(cast(DeadDecl)decl) return;
			//imported!"util.io".writeln("CHECKING MERGE: ",decl," ",decl.mergedFrom," ",decl.splitInto," ",lastUses," ",nestedScopes," ",LastUse.isNontrivialMerge(decl,nestedScopes)," ",LastUse.canForgetMerge(decl,nestedScopes,true,false));
			if(!LastUse.isNontrivialMerge(decl,nestedScopes)) return;
			foreach(nsc;nestedScopes) if(nsc.lastUses.splits) nsc.lastUses.here(LastUse.versionIn(decl,nsc)); // (while the sinks of the nesting are those of the enclosing scope)
			if(isLoop) pin(decl,true);
			//if(!LastUse.canForgetMerge(decl,nestedScopes,true,false)) continue;
			lazyMerge(decl,parent,nestedScopes.dup);
			if(isLoop) pin(decl,true);
			//imported!"util.io".writeln("MERGED: ",decl," ",decl.mergedFrom," ",nestedScopes.map!(sc=>cast(void*)sc));
		}
		if(all) foreach(k,decl;parent.rnsymtab) mergeVariable(decl);
		else foreach(decl;candidates) mergeVariable(decl);
		foreach(nsc;nestedScopes) nsc.lastUses.release(); // (the variables whose merges are trivial are not used in the nested scopes)
	}

	// TODO: snapshotting is a bit hacky
	void substituteDependency(Declaration decl,Dependency dep){
		void substitute(LastUse lu){
			if(decl !in lu.dep.dependencies&&decl !in lu.depAtSplit.dependencies) return;
			lu.dep.replace(decl,dep);
			lu.depAtSplit.replace(decl,dep);
			noteMentions(lu,dep);
		}
		foreach(_,lu;lastUses) substitute(lu);
		foreach(_,lus;retired)
			foreach(lu;lus)
				if(lu) substitute(lu);
		foreach(lu;temporaries) substitute(lu);
	}
	MapX!(Declaration,LastUse) getSnapshot(Scope sc){
		MapX!(Declaration,LastUse) nlastUses;
		foreach(k,decl;sc.rnsymtab){
			if(auto lu=get(decl,false))
				nlastUses[decl]=lu;
			//if(restoreable) imported!"util.io".writeln("RECORDED: ",nlastUses);
		}
		return nlastUses;
	}
	void restoreSnapshot(MapX!(Declaration,LastUse) snapshot,size_t numAdded,Scope sc){
		createDeferred();
		for(auto lu=lastLastUse;lu&&lu.index>=numAdded;lu=lu.prev){
			lu.use=null; // (from the discarded analysis, cannot be consumed)
			lu.discarded=true; // (does not constrain later consumptions either)
		}
		foreach(_,d;sc.rnsymtab){
			if(auto nlu=here(d)){
				if(nlu.isConsumption()||nlu!is snapshot.get(d,null)){
					nlu.kind=LastUse.Kind.constPinned;
				}
			}
			noteCancelCandidate(d); // (e.g., consumed after the snapshot, see `pruneCancelCandidates`)
		}
	}
	private static LastUse target(LastUse lu){
		while(lu&&lu.forwardTo) lu=lu.forwardTo;
		return lu;
	}
	private void noteCancelCandidate(Declaration decl){ // (when its last use changes: a dependency that is unknown or empty stays that way)
		prunedCandidates.remove(decl);
		auto lu=target(lastUses.get(decl,null));
		if(lu&&!lu.dep.isTop&&lu.dep.dependencies.length) includeCancelCandidate(decl);
		else cancelCandidates.remove(decl);
	}
	private void includeCancelCandidate(Declaration decl){ // (and the pruned candidates that one of its dependencies is a version of, see `pruneCancelCandidates`)
		cancelCandidates.insert(decl);
		void include(Declaration d){
			if(d !in prunedCandidates) return;
			prunedCandidates.remove(d);
			if(d in lastUses) includeCancelCandidate(d);
		}
		foreach(x;target(lastUses.get(decl,null)).dep.dependencies){
			foreach(y;x.splitSequence) include(y);
			foreach(d;prunedByVersion.get(x,null)) include(d);
		}
	}
	Declaration[] orderedCancelCandidates(Scope sc){ // (in the order of `lastUses`; `sc`: the scope of these last uses)
		if(cancelCandidates.length>2*numCancelCandidates+16){
			pruneCancelCandidates(sc);
			numCancelCandidates=cancelCandidates.length;
		}
		auto r=new Q!(size_t,Declaration)[](cancelCandidates.length); // (not appended one by one: each append asks the garbage collector for the capacity of the array)
		size_t n=0;
		foreach(d;cancelCandidates){
			size_t pos;
			if(lastUses.tryGetPosition(d,pos)) r[n++]=q(pos,d);
		}
		r=r[0..n];
		sort!"a[0]<b[0]"(r);
		return r.map!(x=>x[1]).array;
	}
	private void pruneCancelCandidates(Scope sc){ // (one that consumes its variable only matters while the dependency of another candidate mentions a version of it: it is included again when one does)
		for(bool changed=true;changed;){
			SetX!Declaration mentioned,versions; // (`versions`: also those that they were split from)
			foreach(d;cancelCandidates){
				auto lu=target(lastUses.get(d,null));
				if(!lu||lu.dep.isTop) continue;
				foreach(x;lu.dep.dependencies){
					mentioned.insert(x);
					foreach(y;x.splitSequence) versions.insert(y);
				}
			}
			Declaration[] stale,gone;
			foreach(d;cancelCandidates){
				auto lu=target(lastUses.get(d,null));
				if(!lu||lu.dep.isTop||!lu.dep.dependencies.length) stale~=d; // (see `noteCancelCandidate`)
				else if((lu.isConsumption()||lastUses.get(d,null).kind.among(LastUse.Kind.consumption,LastUse.Kind.synthesizedForget))&&d !in versions&&!d.splitSequence.any!(y=>y in mentioned)) gone~=d; // (also one whose last use is forwarded to the one before a nested scope consumed it, e.g., a sink of a variable that a branch consumes)
			}
			foreach(d;stale) cancelCandidates.remove(d);
			foreach(d;gone){
				cancelCandidates.remove(d);
				prunedCandidates.insert(d);
				notePruned(d,sc);
				foreach(y;d.splitSequence) prunedByVersion[y]~=d;
			}
			changed=gone.length!=0;
		}
	}
}

static if(language==silq)
void queueBranchOrder(Scope sc,BlockScope[] branches){ // (the forgets in the branches are only known after the analysis of the function)
	if(!branches.all!(b=>LastUse.isBranch(b))) return;
	if(auto fd=sc.getFunction()) if(fd.fscope_){
		fd.fscope_.pendingBranchOrders~=q(sc,branches);
		return;
	}
	checkBranchOrder(sc,branches);
}
private bool uncomputedAtSplit(LastUse lu,Scope b){ // (a forget of the version from the split of the branch `b`, which uncomputes it there, see `LastUse.atSplit`; not one in the code after a nested conditional whose other branch returns or aborts, which continues that conditional, see `NestedScope.continuedLog`: the code generator splits the version into the branches of that conditional, e.g., `v` for `forget(v)` in `else { if c { x:=X(x); assert(false); } forget(v); }` after `v:=dup(x);`)
	if(!lu.atSplit||lu.scope_ !is b) return false;
	static if(language==silq){
		auto nsc=cast(NestedScope)b;
		if(nsc&&nsc.continuedLog&&nsc.continuedLog.indices.get(lu,null).length) return false;
	}
	return true;
}
static if(language==silq)
void checkBranchOrder(Scope sc,BlockScope[] branches){ // (the code generator splits a variable that a branch consumes after the uncomputations in the branches that recompute values from its version from before the split, and before the consumptions of its versions: without such an order, those cannot be forgotten, see `interleaveBranches` in hqir.d)
	auto fixed=!branches.all!(b=>LastUse.interleavable(b)); // (the code generator does not interleave the branches: it splits the variables before them)
	static struct Event{
		size_t branch,time,var;
		LastUse lu; // (the consumption or the uncomputation)
		bool need,active; // (the uncomputation needs the version from before the split if it is active, e.g., once its definition reads the version of the branch before the split)
		size_t def=size_t.max; // (the event of that definition)
		BlockScope[] around; // (for the event of a definition: the branches around it, as `LastUse.noted` for the others)
		Scope at; // (for the event of a definition: the scope of its first version)
		size_t group=size_t.max; // (the alternatives for an uncomputation that needs a version from before the split of a variable of `knownIndex`)
		bool keep; // (the alternative that keeps that version until the uncomputation, rather than recomputing it from its dependency)
	}
	static ContinuedLog logOf(BlockScope b){ // (of the scope where the code after the conditional of `b` continues it, if it does)
		auto p=cast(NestedScope)b.parent;
		return p&&p.continuedLog&&p.continuedLog.startsOf(b).length?p.continuedLog:null;
	}
	static bool hasUncomputations(BlockScope b){
		if(b.uncomputations.length) return true;
		auto log=logOf(b);
		return log&&log.uncomputations.length&&log.uncomputations[$-1]>=log.startsOf(b)[0];
	}
	if(!branches.any!hasUncomputations) return; // (only the uncomputations are reported or interleaved)
	static size_t timesNoted(size_t[] starts,size_t i){ // (the event `i` of the log in a branch that starts there at `starts`, see `LastUse.noteContinued`)
		size_t r=0;
		foreach(s;starts) if(s<=i) r++;
		return r;
	}
	static Q!(Declaration,LastUse,size_t)[] outerConsumptions(BlockScope b){ // (also of the code after the conditional, if `b` is continued there, in the order of the events; not of the versions that the code after the conditional creates, which are versions in `b`)
		auto log=logOf(b);
		if(!log) return b.outerConsumptions;
		auto starts=log.startsOf(b);
		auto number=log.numbers[b];
		Q!(Declaration,LastUse,size_t)[] r;
		size_t j=0;
		auto w=log.window(b);
		foreach(i;w[0]..w[1]){
			for(;j<b.outerConsumptions.length&&b.outerConsumptions[j][2]<=i;j++) r~=b.outerConsumptions[j];
			auto e=&log.events[i];
			if(e.uncomputation||!e.consumed) continue;
			auto outer=LastUse.outerVersion(e.consumed,b,true); // (as for the dependencies of the uncomputations, e.g., through the code after a nested conditional whose other branch returns)
			if(!outer||log.createdAt.get(outer,0)>number) continue;
			foreach(_;0..timesNoted(starts,i)) r~=q(outer,e.lu,i);
		}
		return r~b.outerConsumptions[j..$];
	}
	static Q!(LastUse,size_t)[] uncomputations(BlockScope b,size_t end){ // (also of the code after the conditional, if `b` is continued there, in the order of the events before `end`)
		auto log=logOf(b);
		if(!log) return b.uncomputations;
		auto starts=log.startsOf(b);
		Q!(LastUse,size_t)[] r;
		size_t j=0;
		foreach(i;log.uncomputations[log.uncomputations.assumeSorted.lowerBound(starts[0]).length..$]){
			if(i>=end) break;
			for(;j<b.uncomputations.length&&b.uncomputations[j][1]<=i;j++) r~=b.uncomputations[j];
			foreach(_;0..timesNoted(starts,i)) r~=q(log.events[i].lu,i);
		}
		return r~b.uncomputations[j..$];
	}
	MapX!(Declaration,size_t) varIndex;
	SetX!Declaration consumedKnown; // (with a known dependency: an uncomputation that needs its version from before the split recomputes it from that dependency, or keeps it until then where its dependency is consumed as well, see `interleaveBranches` in hqir.d)
	MapX!(Declaration,Declaration[]) knownDeps; // (the versions from before the split of the variables that the known dependencies of the variables that the branches consume or uncompute mention)
	Declaration[] known; // (those variables, in order)
	void addKnown(Declaration d,Dependency dep,BlockScope b){
		if(d !in knownDeps) known~=d;
		auto ds=knownDeps.get(d,null);
		foreach(x;dep.dependencies) if(auto od=LastUse.outerVersion(x,b,true)) if(!ds.canFind(od)) ds~=od;
		knownDeps[d]=ds;
	}
	Event[] events; // (first the splits of the variables)
	foreach(b;branches) foreach(c;outerConsumptions(b)){
		if(c[1].fromDiscardedAnalysis()||c[1].kind!=LastUse.Kind.consumption||c[0].scope_ !is sc) continue;
		if(!c[1].dep.isTop){
			consumedKnown.insert(c[0]);
			addKnown(c[0],c[1].dep,b);
			continue;
		}
		if(c[0] in varIndex) continue;
		varIndex[c[0]]=events.length;
		events~=Event(size_t.max,0,events.length);
	}
	auto ends=new size_t[](branches.length); // (of the uncomputations of the code after the conditional that can depend on the variables, see `ContinuedLog.window`)
	foreach(i,b;branches){
		ends[i]=size_t.max;
		auto log=logOf(b);
		if(!log) continue;
		auto number=log.numbers[b];
		bool after(Declaration d){ return log.createdAt.get(d,0)>number; }
		bool any=false;
		foreach(d,_;varIndex) any|=after(d);
		foreach(d;consumedKnown) any|=after(d);
		if(!any) ends[i]=log.window(b)[1];
	}
	bool needsKnown(size_t i){ // (an uncomputation in `branches[i]` that may need the version from before the split of a variable of `consumedKnown`)
		auto b=branches[i];
		foreach(u;uncomputations(b,ends[i])){
			auto lu=u[0];
			if(lu.fromDiscardedAnalysis()||uncomputedAtSplit(lu,b)||lu.kind!=LastUse.Kind.synthesizedForget||!lu.decl||lu.decl.isSemError()||lu.dep.isTop) continue;
			foreach(d;lu.dep.dependencies) if(auto outer=LastUse.outerVersion(d,b,true)) if(outer in consumedKnown) return true;
		}
		return false;
	}
	auto reorder=!fixed&&consumedKnown.length&&iota(branches.length).any!needsKnown; // (the code generator orders those uncomputations, see `interleaveBranches` in hqir.d)
	if(varIndex.length) foreach(i,b;branches) foreach(u;uncomputations(b,ends[i])){
		auto lu=u[0];
		if(lu.fromDiscardedAnalysis()||lu.kind!=LastUse.Kind.synthesizedForget||!lu.decl||lu.decl.isSemError()||lu.dep.isTop) continue;
		if(auto outer=LastUse.outerVersion(lu.decl,b,true)) if(outer.scope_ is sc&&outer !in varIndex) addKnown(outer,lu.dep,b);
	}
	MapX!(Declaration,size_t) knownIndex; // (the splits of the variables that the branches consume or uncompute with known dependencies on variables of `varIndex`: an uncomputation that needs the version from before such a split recomputes it from those, unless the split of one of them comes before it, and otherwise keeps it until then, see `interleaveBranches` in hqir.d)
	foreach(d;known) if(d !in varIndex&&knownDeps[d].any!(x=>x in varIndex)){
		knownIndex[d]=events.length;
		events~=Event(size_t.max,0,events.length);
	}
	if(!events.length){
		if(reorder) foreach(b;branches) b.interleave=true;
		return;
	}
	auto numVars=events.length;
	static bool reported(Declaration d){ // (an error about a version of the variable, e.g., for the forgets of a version in both branches of a nested conditional)
		while(d.splitFrom) d=d.splitFrom;
		SetX!Declaration visited;
		bool visit(Declaration x){
			if(!x||x in visited) return false;
			visited.insert(x);
			return x.isSemError()||x.splitInto.any!(y=>visit(y))||visit(x.mergedInto);
		}
		return visit(d);
	}
	static Event definitionEvent(size_t i,Declaration d,Scope b,size_t p,scope bool delegate(Declaration) inContinuation){ // (of the first version in `b` (or in the code after its conditional, which continues it) that it is derived or updated from)
		size_t r=size_t.max;
		Scope at=null;
		SetX!Declaration visited;
		void visit(Declaration x){
			if(x in visited||!x.scope_||!x.scope_.isNestedIn(b)&&!inContinuation(x)) return;
			visited.insert(x);
			auto lus=x.scope_.lastUses.retired.get(x,null);
			if(auto lu=lus.length?lus[0]:x.scope_.lastUses.here(x)) if(lu.time<r) r=lu.time, at=x.scope_;
			foreach(y;x.derivedSequence) visit(y);
			foreach(c;x.definitionSources.consumes) visit(c[0]);
		}
		visit(d);
		auto e=Event(i,r==size_t.max?0:r,p);
		e.at=at;
		for(auto nsc=cast(NestedScope)at;nsc;nsc=nsc.lastUses.parent?cast(NestedScope)nsc.parent:null) if(auto bs=cast(BlockScope)nsc) if(LastUse.isBranch(bs)) e.around~=bs; // (see `LastUse.noteBranchEvent`)
		return e;
	}
	foreach(i,b;branches){
		foreach(c;outerConsumptions(b)){
			if(c[1].fromDiscardedAnalysis()||c[1].kind!=LastUse.Kind.consumption) continue;
			auto p=varIndex.get(c[0],knownIndex.get(c[0],size_t.max));
			if(p!=size_t.max) events~=Event(i,c[1].consumedAt,p,c[1]);
		}
		auto log=logOf(b);
		bool inContinuation(Declaration x){ // (a version that the code after the conditional of `b` defines, which continues `b`, see `ContinuedLog.createdAt`)
			if(!log||!x.scope_) return false;
			if(x.scope_ is b.parent) return log.createdAt.get(x,0)>log.numbers[b];
			for(auto s=cast(NestedScope)x.scope_;s;s=cast(NestedScope)s.parent) // (also in a scope that the code after the conditional opens, e.g., `t` in `if d { t:=dup(o); forget(t); }`)
				if(s.parent is b.parent) return log.scopeCreatedAt.get(s,0)>log.numbers[b];
			return false;
		}
		MapX!(Declaration,Dependency*) atSplit; // (the versions that the branch forgets at the split, with their dependencies there: an uncomputation that depends on one of them recomputes it from those)
		foreach(u;uncomputations(b,ends[i])){
			auto lu=u[0];
			if(lu.fromDiscardedAnalysis()||!uncomputedAtSplit(lu,b)||lu.kind!=LastUse.Kind.synthesizedForget||!lu.decl||lu.dep.isTop) continue;
			if(auto outer=LastUse.outerVersion(lu.decl,b,true)){
				auto dep=new Dependency;
				*dep=lu.dep.dup();
				atSplit[outer]=dep;
			}
		}
		Declaration[] needed(Dependency dep){ // (the versions from outside that an uncomputation reads, also through the versions that the branch forgets at the split)
			Declaration[] r;
			SetX!Declaration visited;
			void visit(Declaration d){
				auto outer=LastUse.outerVersion(d,b,true);
				if(!outer||outer in visited) return;
				visited.insert(outer);
				if(auto ds=atSplit.get(outer,null)) foreach(e;ds.dependencies) visit(e);
				else r~=d;
			}
			foreach(d;dep.dependencies) visit(d);
			return r;
		}
		foreach(u;uncomputations(b,ends[i])){
			auto lu=u[0];
			if(lu.fromDiscardedAnalysis()||uncomputedAtSplit(lu,b)||lu.kind!=LastUse.Kind.synthesizedForget||!lu.decl||lu.decl.isSemError()||lu.dep.isTop) continue;
			foreach(d;needed(lu.dep)){
				auto outer=LastUse.outerVersion(d,b,true);
				auto p=outer?varIndex.get(outer,size_t.max):size_t.max;
				if(p==size_t.max){
					auto q=outer?knownIndex.get(outer,size_t.max):size_t.max;
					if(q==size_t.max||lu.decl.derivedSequence.all!(x=>x.scope_&&(x.scope_.isNestedIn(b)||inContinuation(x)))) continue; // TODO: also an uncomputation of a value that the branch defines
					auto g=events.length;
					events~=Event(i,lu.time,q,lu,true,false,size_t.max,null,null,g,true);
					foreach(x;knownDeps[outer]){
						auto r=varIndex.get(x,size_t.max);
						if(r!=size_t.max) events~=Event(i,lu.time,r,lu,true,false,size_t.max,null,null,g,false);
					}
					continue;
				}
				if(lu.decl.derivedSequence.all!(x=>x.scope_&&(x.scope_.isNestedIn(b)||inContinuation(x)))&&LastUse.readsSplitAtDefinition(b,outer,lu.decl,lu.dep,true,&inContinuation)){ // (it reads the version of the branch)
					events~=Event(i,lu.time,p,lu,true,false,events.length+1);
					events~=definitionEvent(i,lu.decl,b,p,&inContinuation);
				}else events~=Event(i,lu.time,p,lu,true,true);
			}
		}
	}
	if(!events[numVars..$].any!(e=>e.need)){ // (only the uncomputations are reported or interleaved)
		if(reorder) foreach(b;branches) b.interleave=true;
		return;
	}
	auto edges=new size_t[][](events.length);
	auto notedSets=new SetX!BlockScope[](events.length);
	auto hasNotedSet=new bool[](events.length);
	BlockScope[] noted(size_t k){ return events[k].lu?events[k].lu.noted:events[k].around; }
	ref SetX!BlockScope notedSet(size_t k){
		if(!hasNotedSet[k]){
			foreach(y;noted(k)) notedSets[k].insert(y);
			hasNotedSet[k]=true;
		}
		return notedSets[k];
	}
	static bool notedContinued(LastUse lu,BlockScope b){ // (`b` continues the code after its conditional, which has the event `lu`, see `LastUse.noteContinued`; also the code after the conditional of the branch that contains that conditional, which the code after it continues in turn, e.g., `forget(v0)` for the `else` branch of `if l { … assert(false); }` in `if k { if l { … assert(false); } } else { … assert(false); } forget(v0);`)
		for(;;){
			auto log=logOf(b);
			if(!log) return false;
			auto start=log.startsOf(b)[0];
			foreach(i;log.indices.get(lu,null)) if(i>=start) return true;
			auto p=cast(BlockScope)b.parent;
			if(!p||!LastUse.isBranch(p)) return false;
			b=p;
		}
	}
	bool siblingsNoted(size_t k,size_t l){ // (a branch that has the event `k`, and another branch of its conditional that has the event `l`; the branches that are continued only have the events of the code after their conditionals, and their siblings return)
		foreach(x;noted(k)){
			if(!LastUse.interleavable(x)) continue;
			foreach(z;x.getSiblingScopes()){
				auto y=cast(BlockScope)z;
				if(y&&y !is x&&LastUse.interleavable(y)&&(y in notedSet(l)||events[l].lu&&notedContinued(events[l].lu,y))) return true;
			}
		}
		return false;
	}
	bool divergesBefore(size_t k,size_t l){ // (`k` is in a branch of a nested conditional that returns or aborts on all of its paths, which does not contain `l`, e.g., a consumption before an `assert(false)` and the code after the conditional, which never runs after it; the code generator does not order them, see `interleaveBranches` in hqir.d)
		static Scope at(ref Event e){ return e.lu?e.lu.scope_:e.at; }
		auto sk=at(events[k]),sl=at(events[l]);
		if(!sk||!sl) return false;
		for(auto nsc=cast(NestedScope)sk;nsc;nsc=cast(NestedScope)nsc.parent){
			auto bs=cast(BlockScope)nsc;
			if(bs&&bs.isBranch&&bs.diverges&&(!bs.quantumControlled||Scope.passesThrough(bs))&&!sl.isNestedIn(bs)) return true;
		}
		return false;
	}
	static VarDecl[] definedBy(Identifier use,Scope sc){ // (the variables of the definition whose right-hand side consumes `use`, if it has no side effects and the operations that consume `use` or their results read no other quantum values)
		VarDecl[] r;
		DefineExp de=null;
		void consider(Declaration d){
			auto vd=cast(VarDecl)d;
			if(!vd||!vd.definition||r.canFind!(x=>x is vd)) return;
			if(de&&vd.definition !is de) return;
			if(!de){
				bool contains=false;
				foreach(x;vd.definition.e2.subexpressions) if(x is use){ contains=true; break; }
				if(!contains) return;
			}
			de=vd.definition;
			r~=vd;
		}
		auto lus=sc.lastUses;
		foreach(d,_;lus.lastUses) consider(d);
		foreach(d,_;lus.retired) consider(d);
		if(!de||de.e2.getAnnotation()<Annotation.mfree) return null;
		bool reads=false;
		bool contains(Expression e){ // (`reads`: an operation that consumes `use` or the result of one that does reads another quantum value, e.g., a `const` argument of a call; the code generator computes the other operands by statements of their own, whose results it consumes, e.g., `dup(v1)` in `(a,dup(v1))`)
			if(e is use) return true;
			bool r=false;
			foreach(x;e.components) r|=contains(x);
			if(r) foreach(x;e.components){
				if(!x.constLookup||!x.type||x.type.isClassical()) continue;
				foreach(y;x.subexpressions) if(auto id=cast(Identifier)y) if(id !is use&&cast(VarDecl)id.meaning&&id.type&&!id.type.isClassical()) reads=true;
			}
			return r;
		}
		if(!contains(de.e2)||reads) return null;
		return r;
	}
	static VarDecl[] definedAt(LastUse lu){ // (`definedBy` in the scopes from the one of the use to the one of the last use, e.g., for a definition in a nested conditional that consumes the version of the branch)
		if(!lu.use.scope_) return definedBy(lu.use,lu.scope_);
		for(Scope s=lu.use.scope_;s;s=cast(NestedScope)s?(cast(NestedScope)s).parent:null){
			if(auto r=definedBy(lu.use,s)) return r;
			if(s is lu.scope_) break;
		}
		return null;
	}
	static bool unusedBefore(Declaration x,size_t t,Scope at,int depth=0){ // (except by forgets, returns and at the end of its scope, and on the paths of branches that diverge without `at`; through the versions of nested conditionals and the variables of definitions without side effects, see `definedBy`)
		static bool elsewhere(Scope s,Scope at){ // (in a branch that diverges, which does not contain `at`: nothing that runs after it on its paths, see `divergesBefore`)
			for(auto nsc=cast(NestedScope)s;nsc;nsc=cast(NestedScope)nsc.parent){
				auto bs=cast(BlockScope)nsc;
				if(bs&&bs.isBranch&&bs.diverges&&(!bs.quantumControlled||Scope.passesThrough(bs))&&!at.isNestedIn(bs)) return true;
			}
			return false;
		}
		if(!x.scope_||depth>8) return false;
		if(elsewhere(x.scope_,at)) return true;
		auto lus=x.scope_.lastUses;
		bool ok(LastUse lu){
			if(!lu||lu.time>t||lu.kind==LastUse.Kind.definition||lu.kind==LastUse.Kind.synthesizedForget) return true;
			if(!lu.use) return !!lu.kind.among(LastUse.Kind.consumption,LastUse.Kind.lazySplit,LastUse.Kind.lazySplitSink,LastUse.Kind.lazyMerge,LastUse.Kind.constPinned); // (at the end of its scope, or where the version continues into nested conditionals)
			if(lu.use.scope_&&(elsewhere(lu.use.scope_,at)||x.splitInto.any!(y=>y.scope_&&lu.use.scope_.isNestedIn(y.scope_)))) return true; // (also a use in a nested conditional, which its version there has as well)
			if(lu.kind!=LastUse.Kind.consumption) return false;
			if(auto fe=cast(ForgetExp)lu.parent) return !fe.val;
			if(cast(ReturnExp)lu.parent) return true;
			auto ys=definedAt(lu);
			return ys.length&&ys.all!(y=>unusedBefore(y,t,at,depth+1));
		}
		foreach(lu;lus.retired.get(x,null)) if(!ok(lu)) return false;
		if(!ok(lus.here(x))) return false;
		return x.splitInto.all!(y=>unusedBefore(y,t,at,depth+1))&&(!x.mergedInto||unusedBefore(x.mergedInto,t,at,depth+1));
	}
	bool delayed(size_t k,size_t l){ // (the consumption of `k` is by a definition without side effects, see `definedBy`, whose variables are not used before the uncomputation or definition of `l`, except as well without side effects: the code generator delays it after that, after the split of the variable, as it orders only the statements of a branch that have effects, see `interleaveBranches` in hqir.d)
		auto c=events[k].lu;
		if(!c||events[k].need||c.kind!=LastUse.Kind.consumption||!c.use||!c.scope_) return false;
		auto u=events[l].lu;
		if(u&&!events[l].need||!u&&events[l].def!=size_t.max) return false; // (an uncomputation, or the definition of one)
		auto at=u?u.scope_:events[l].at;
		if(!at) return false;
		auto xs=definedAt(c);
		return xs.length&&xs.all!(x=>unusedBefore(x,u?u.time:events[l].time,at));
	}
	static bool hoisted(LastUse lu,BlockScope b){ // (an uncomputation after a last use by a definition without side effects that only reads versions from before the split: the code generator computes the definition and places the uncomputation as soon as those are available, before the statements with effects of the branch, see `interleaveBranches` in hqir.d)
		if(!lu||!lu.use||lu.kind!=LastUse.Kind.synthesizedForget) return false;
		DefineExp de=null;
		void consider(Declaration d){
			auto vd=cast(VarDecl)d;
			if(de||!vd||!vd.definition) return;
			foreach(x;vd.definition.e2.subexpressions) if(x is lu.use){ de=vd.definition; return; }
		}
		for(Scope s=lu.use.scope_?lu.use.scope_:lu.scope_;s&&!de;s=cast(NestedScope)s?(cast(NestedScope)s).parent:null){
			foreach(d,_;s.lastUses.lastUses) consider(d);
			foreach(d,_;s.lastUses.retired) consider(d);
			if(s is lu.scope_) break;
		}
		if(!de||de.e2.getAnnotation()<Annotation.mfree) return false;
		bool ok=true;
		void visit(Expression e){
			if(!ok||cast(ForgetExp)e) return; // (the uncomputations after the last uses in the definition, e.g., this one)
			if(auto id=cast(Identifier)e) if(cast(VarDecl)id.meaning&&id.type&&!id.type.isClassical())
				if(!id.constLookup&&!id.implicitDup||!LastUse.outerVersion(id.meaning,b)) ok=false; // (a consumption, or a version that the branch defines)
			foreach(x;e.components) visit(x);
		}
		visit(de.e2);
		return ok;
	}
	bool ordered(size_t k,size_t l){ // (in program order, unless they are in different branches of a nested conditional, which never both run, also where the code after the nested conditional continues one of them, see `NestedScope.continuedLog`: the code generator orders them where it interleaves the nested conditional, see `interleaveBranches` in hqir.d and `ItePartialReturn`; or `k` is in a branch that diverges before `l`)
		return !siblingsNoted(k,l)&&!siblingsNoted(l,k)&&!divergesBefore(k,l);
	}
	auto hoist=new bool[](events.length);
	foreach(k;numVars..events.length) hoist[k]=events[k].need&&hoisted(events[k].lu,branches[events[k].branch]);
	foreach(i;0..branches.length){
		auto inBranch=iota(numVars,events.length).filter!(k=>events[k].branch==i).array;
		inBranch.sort!((k,l)=>events[k].time<events[l].time||events[k].time==events[l].time&&k<l);
		foreach(j;0..inBranch.length) foreach(l;j+1..inBranch.length) if(!hoist[inBranch[l]]&&ordered(inBranch[j],inBranch[l])&&!delayed(inBranch[j],inBranch[l])) edges[inBranch[j]]~=inBranch[l];
	}
	foreach(k;numVars..events.length){
		auto e=events[k];
		if(e.lu&&!e.need) edges[e.var]~=k;
		if(e.need&&e.active) edges[k]~=e.var;
		if(e.need&&knownIndex.length&&e.lu.decl) if(auto outer=LastUse.outerVersion(e.lu.decl,branches[e.branch],true)){ // (an uncomputation of a version of a variable of `knownIndex` comes after its split)
			auto q=knownIndex.get(outer,size_t.max);
			if(q!=size_t.max) edges[q]~=k;
		}
	}
	if(fixed) foreach(p;0..numVars) foreach(k;numVars..events.length) edges[p]~=k;
	foreach(b;branches) foreach(f;b.dependenciesAtSplit()){ // (a version without uses in a branch is uncomputed at its split, before the splits of the variables it depends on)
		auto outer=LastUse.outerVersion(f[0],b);
		auto p=outer?varIndex.get(outer,knownIndex.get(outer,size_t.max)):size_t.max;
		if(p==size_t.max||f[1].isTop) continue;
		foreach(d;f[1].dependencies){
			auto od=LastUse.outerVersion(d,b);
			auto q=od?varIndex.get(od,size_t.max):size_t.max;
			if(q!=size_t.max&&q!=p) edges[p]~=q;
		}
	}
	bool reaches(size_t from,size_t to){
		auto visited=new bool[](events.length);
		bool visit(size_t k){
			if(k==to) return true;
			if(visited[k]) return false;
			visited[k]=true;
			foreach(l;edges[k]) if(visit(l)) return true;
			return false;
		}
		return visit(from);
	}
	for(size_t k=numVars;k<events.length;){ // (the alternatives for an uncomputation that needs a version from before the split of a variable of `knownIndex`, in program order, as in the code generator: recomputed from its dependency unless the split of one of those variables comes before it, and otherwise kept until then)
		auto g=events[k].group;
		if(g==size_t.max){ k++; continue; }
		auto l=k+1;
		while(l<events.length&&events[l].group==g) l++;
		auto recompute=iota(k,l).all!(j=>events[j].keep||!reaches(events[j].var,j));
		foreach(j;k..l) if(events[j].keep!=recompute){
			events[j].active=true;
			edges[j]~=events[j].var;
		}
		k=l;
	}
	for(bool changed=true;changed;){ // (a definition before the split reads the version from before it)
		changed=false;
		foreach(k;numVars..events.length){
			if(!events[k].need||events[k].active||events[k].group!=size_t.max||!reaches(events[k].def,events[k].var)) continue;
			events[k].active=true;
			edges[k]~=events[k].var;
			changed=true;
		}
	}
	bool interleave=false;
	foreach(k;numVars..events.length){
		auto e=events[k];
		if(!e.need||!e.active||reported(e.lu.decl)) continue;
		if(!fixed||!reaches(e.var,k)){
			interleave=true;
			continue;
		}
		LastUse at=null; // (a consumption on the cycle, preferably of the same variable, which it cannot precede)
		bool atSame=false;
		foreach(l;numVars..events.length){
			auto c=events[l];
			if(!c.lu||c.need||!reaches(k,l)||!reaches(l,k)) continue;
			bool same=c.var==e.var;
			if(!at||same>atSame||same==atSame&&c.lu.consumedAt<at.consumedAt) at=c.lu, atSame=same;
		}
		e.lu.dep=Dependency(true);
		if(at){
			e.lu.dep.lostVar=at.decl;
			e.lu.dep.lostAt=at.use;
		}
		e.lu.reportUnforgettable();
	}
	if(interleave||reorder) foreach(b;branches) b.interleave=true;
}
struct BranchSources{ // (what the versions of the variables in a branch are computed from, see `DefinitionSources`)
	Scope branch;
	private static struct Source{ Declaration decl; bool consumed; }
	private MapSX!(Declaration,Source[]) direct; // (`decl` is `null` if they are not known)
	static Declaration unsplit(Declaration x){ // (the versions that are split from it have the same value)
		while(x.splitFrom) x=x.splitFrom;
		return x;
	}
	static Declaration readVersion(Declaration x){ // (a read of the last version of a branch becomes a read of the merged version where that is merged first, see `BlockScope.eagerMerges`)
		while(x.mergedInto){
			auto bs=cast(BlockScope)x.scope_;
			if(!bs||!bs.readsMerged||!bs.eagerMerges.canFind!(m=>m is x.mergedInto)) break;
			x=x.mergedInto;
		}
		return x;
	}
	private Source[] directSources(Declaration x){ // (of `x`, as `unsplit` gives it)
		if(auto p=direct.getPtr(x)) return *p;
		Source[] r;
		if(x.scope_&&x.scope_.isNestedIn(branch)){ // (otherwise, from before the branch)
			auto s=x.definitionSources;
			if(s.known){
				foreach(y;s.reads) r~=Source(unsplit(readVersion(y)),false);
				foreach(c;s.consumes) r~=Source(unsplit(c[0]),true);
			}else{
				auto vd=cast(VarDecl)x;
				if(vd&&vd.definition){
					foreach(e;vd.definition.e2.subexpressions) if(auto id=cast(Identifier)e) if(id.meaning){
						auto consumed=!id.constLookup&&!id.implicitDup||id.byRef;
						r~=Source(unsplit(consumed?id.meaning:readVersion(id.meaning)),consumed);
					}
				}else r=[Source(null,true)];
			}
		}
		direct[x]=r;
		return r;
	}
	static struct Result{
		SetX!Declaration versions; // (as `unsplit` gives them)
		Declaration[] consumed; // (those of them that the computation consumes)
		bool known=true; // (these are all)
		bool contains(Declaration x){ return !known||unsplit(x) in versions; }
	}
	Result of(Declaration version_,scope bool delegate(Declaration) available=null){ // (`version_` and the versions that it is computed from; not through those for which `available` holds)
		Result r;
		auto root=unsplit(version_);
		r.versions.insert(root);
		for(auto todo=[root];todo.length;){
			auto x=todo[$-1];
			todo=todo[0..$-1];
			foreach(y;directSources(x)){
				if(!y.decl){
					r.known=false;
					continue;
				}
				if(y.consumed) r.consumed~=y.decl;
				if(y.decl in r.versions) continue;
				r.versions.insert(y.decl);
				if(!available||!available(y.decl)) todo~=y.decl;
			}
		}
		return r;
	}
	MapX!(Declaration,size_t) lastNeeded(){ // (the times of the last reads of the versions in the branch, and of the last uncomputations of values that depend on them)
		MapX!(Declaration,size_t) r;
		void note(Declaration x,size_t time){
			x=unsplit(x);
			if(r.get(x,0)<time) r[x]=time;
		}
		void visit(Scope s){
			void consider(LastUse lu){
				if(!lu||lu.discarded) return;
				if(lu.kind==LastUse.Kind.capture||lu.use&&lu.kind.among(LastUse.Kind.constUse,LastUse.Kind.implicitDup,LastUse.Kind.constPinned)) note(lu.decl,lu.time);
			}
			foreach(_,lus;s.lastUses.retired) foreach(lu;lus) consider(lu);
			foreach(_,lu;s.lastUses.lastUses) consider(lu);
			foreach(group;s.mergedNestedScopes) foreach(n;group) visit(n);
		}
		visit(branch);
		if(auto bs=cast(BlockScope)branch) foreach(u;bs.uncomputations) if(!u[0].fromDiscardedAnalysis()&&!u[0].dep.isTop) foreach(x;u[0].dep.dependencies) note(x,u[0].time);
		return r;
	}
}
SetX!Id eagerMergeOrder(Scope sc,NestedScope[] branches,Q!(Id,Declaration[])[] candidates,bool[] readsMerged){ // (`readsMerged`: for each branch, whether its reads of the versions become reads of the merged versions; the candidates for eager merges whose merges can come after the last changes of their versions in the branches and before their first reads, which read the merged versions instead, see `genEagerMerges` in hqir.d, in an order with the splits of `checkBranchOrder` for the events known so far)
	enum none=size_t.max;
	static struct Event{ size_t branch,time,node; bool uncomputation=false; }
	Event[] events;
	size_t[][] edges;
	size_t newNode(){ edges~=null; return edges.length-1; }
	void edge(size_t a,size_t b){ if(a!=none&&b!=none&&a!=b) edges[a]~=b; }
	MapX!(Declaration,size_t) varNode;
	foreach(i,b;branches){
		auto bs=cast(BlockScope)b;
		if(!bs) continue;
		foreach(c;bs.outerConsumptions){
			if(c[1].fromDiscardedAnalysis()||c[1].kind!=LastUse.Kind.consumption||!c[1].dep.isTop||c[0].scope_ !is sc) continue;
			auto p=varNode.get(c[0],none);
			if(p==none) varNode[c[0]]=p=newNode();
			auto k=newNode();
			events~=Event(i,c[1].consumedAt,k);
			edge(p,k);
		}
	}
	foreach(i,b;branches){
		auto bs=cast(BlockScope)b;
		if(!bs) continue;
		foreach(u;bs.uncomputations){
			auto lu=u[0];
			if(lu.fromDiscardedAnalysis()||uncomputedAtSplit(lu,b)||lu.kind!=LastUse.Kind.synthesizedForget||!lu.decl||lu.decl.isSemError()||lu.dep.isTop) continue;
			foreach(d;lu.dep.dependencies){
				auto outer=LastUse.outerVersion(d,b,true);
				auto p=outer?varNode.get(outer,none):none;
				if(p==none) continue;
				auto k=newNode();
				events~=Event(i,lu.time,k,true);
				edge(k,p);
			}
		}
		foreach(f;bs.dependenciesAtSplit()){
			auto outer=LastUse.outerVersion(f[0],b);
			auto p=outer?varNode.get(outer,none):none;
			if(p==none||f[1].isTop) continue;
			foreach(d;f[1].dependencies){
				auto od=LastUse.outerVersion(d,b);
				edge(p,od?varNode.get(od,none):none);
			}
		}
	}
	static size_t definitionTime(Declaration d,Scope b){ // (in the branch `b`; 0 for a version from before its split, whose first use there is a read)
		if(!d.scope_||d.splitFrom&&!(d.splitFrom.scope_&&d.splitFrom.scope_.isNestedIn(b))) return 0;
		auto lus=d.scope_.lastUses.retired.get(d,null);
		if(auto lu=lus.length?lus[0]:d.scope_.lastUses.here(d)) return lu.time;
		return 0;
	}
	static size_t readTime(LastUse lu){ // (the last use of a condition comes after the branches of its conditional, but it is read before them)
		auto t=lu.time;
		if(lu.kind==LastUse.Kind.constUse) if(auto ite=cast(IteExp)lu.parent)
			foreach(e;[ite.then,ite.othw]) if(e&&e.blscope_) if(auto at=e.blscope_.lastUses.nestedAt) t=min(t,at.time);
		return t;
	}
	static size_t firstRead(Declaration d,Scope b,size_t after){ // (in `b` and its nested scopes)
		size_t r=none;
		void visit(Scope s){
			void consider(LastUse lu){
				if(lu&&!lu.discarded&&lu.time>after&&lu.kind.among(LastUse.Kind.constUse,LastUse.Kind.implicitDup,LastUse.Kind.constPinned,LastUse.Kind.capture)) r=min(r,max(readTime(lu),after+1));
			}
			foreach(lu;s.lastUses.retired.get(d,null)) consider(lu);
			consider(s.lastUses.here(d));
			foreach(group;s.mergedNestedScopes) foreach(n;group) visit(n);
		}
		visit(b);
		return r;
	}
	size_t[] merges;
	size_t[][] firstReads; // (of the versions in the branches)
	foreach(c;candidates){
		auto m=newNode();
		merges~=m;
		firstReads~=null;
		foreach(i,d;c[1]){
			auto def=definitionTime(d,branches[i]),read=firstRead(d,branches[i],def);
			auto k=newNode();
			events~=Event(i,def,k);
			edge(k,m);
			firstReads[$-1]~=read;
			if(read==none||!readsMerged[i]) continue;
			auto l=newNode();
			events~=Event(i,read,l);
			edge(m,l);
		}
	}
	foreach(i;0..branches.length){
		auto inBranch=events.filter!(e=>e.branch==i).array;
		inBranch.sort!((a,b)=>a.time<b.time||a.time==b.time&&a.node<b.node);
		auto bs=cast(BlockScope)branches[i];
		if(!bs||!bs.quantumControlled){ // (program order)
			foreach(j;1..inBranch.length) edge(inBranch[j-1].node,inBranch[j].node);
			continue;
		}
		size_t[] before; // (without side effects, the statements are ordered by the values that they read, see `interleaveBranches` in hqir.d: the uncomputations can depend on all consumptions and reads before them, and the merges on what the merged versions are computed from)
		foreach(e;inBranch){
			if(e.uncomputation){
				foreach(k;before) edge(k,e.node);
				before=[];
			}
			before~=e.node;
		}
		auto sources=BranchSources(branches[i]);
		auto needed=candidates.length>1?sources.lastNeeded():typeof(sources.lastNeeded()).init;
		foreach(k,d;candidates){
			auto from=sources.of(d[1][i]);
			foreach(x,p;varNode) if(from.contains(x)) edge(p,merges[k]);
			if(readsMerged[i]) foreach(j,c;candidates) if(j!=k&&(from.contains(c[1][i])||from.consumed.any!(x=>needed.get(x,0)>firstReads[j][i]))) edge(merges[j],merges[k]); // (also if it consumes a version that is needed after the first read of the merged one, e.g., `y` for `if x { if y { z:=X(z); } } y:=X(y);`)
		}
	}
	auto active=new bool[](candidates.length);
	active[]=true;
	bool onCycle(size_t m){
		auto visited=new bool[](edges.length);
		bool visit(size_t k){
			foreach(l;edges[k]){
				if(l==m) return true;
				if(visited[l]) continue;
				visited[l]=true;
				auto j=merges.countUntil(l);
				if(j>=0&&!active[j]) continue;
				if(visit(l)) return true;
			}
			return false;
		}
		return visit(m);
	}
	for(bool changed=true;changed;){
		changed=false;
		foreach(j,m;merges){
			if(!active[j]||!onCycle(m)) continue;
			active[j]=false;
			changed=true;
			break;
		}
	}
	SetX!Id r;
	foreach(j,c;candidates) if(active[j]) r.insert(c[0]);
	return r;
}
