// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0

module ast.looplengths; // the lengths of vectors after `for` and `repeat` loops that append to them, e.g., `(n+1) div 2` for `r` after `r:=[]; for i in 0..n{ if i%2=0{ r~=[i]; } }`: the analysis of the loop only keeps that `r` is an array
import astopt;
static if(language==silq):

import std.algorithm,std.range,std.array;
import util.tuple:Q=Tuple,q=tuple;
import util,util.math;
import ast.lexer,ast.expression,ast.type,ast.declaration,ast.scope_,ast.semantic_;
import ast.semantic_:Arithmetic;

private alias Polynomial=Arithmetic.Polynomial;
private alias Monomial=Arithmetic.Monomial;

struct AppendedVector{
	Id name;
	Expression length; // (before the loop)
}
AppendedVector[] appendedVectors(CompoundExp bdy,Scope sc){ // (the variables with vector types to which the body `bdy` of a loop, which is not analyzed yet, may append)
	SetX!Id names;
	foreach(x;bdy.subexpressions){
		if(auto ce=cast(CatAssignExp)x){ if(auto id=cast(Identifier)ce.e1) names.insert(id.id); }
		else if(cast(DefineExp)x||cast(AssignExp)x){
			auto be=cast(ABinaryExp)x;
			if(cast(CatExp)be.e2) if(auto id=cast(Identifier)be.e1) names.insert(id.id);
		}
	}
	AppendedVector[] r;
	foreach(n;names){
		auto d=cast(VarDecl)sc.lookup(mk!Identifier(bdy.loc,n),false,true,Lookup.probing,null);
		if(!d||d.isSemError()||d.isToplevelDeclaration()) continue;
		auto vt=cast(VectorTy)unfoldTypeVariable(typeForDecl(d));
		if(!vt||!vt.num.isSemCompleted()||lengthMayFail(vt.num,sc)||vt.num.freeIdentifiers.any!(id=>id.meaning&&isUnionWitness(id.meaning))) continue; // (the latter for an array whose length the analysis opens, e.g., `r` after `r:=[]:!ℕ[];`)
		r~=AppendedVector(n,vt.num);
	}
	return r;
}

private struct Guard{ // (a condition of the loop body, with the value that it has)
	Expression condition;
	bool holds;
}
private struct Term{ // (`weight` elements where all of the guards hold)
	Guard[] guards;
	Polynomial weight;
}
private struct Range{ // (values of a loop variable: `lows[k]≤i<highs[k]` for all `k`, where the remainder of `i` by `residues.length` is one of `residues`)
	Polynomial[] lows,highs;
	bool[] residues=[true];
	Expression stride; // (if it is not `null`: every such value from the first or from the last one, whose remainder is not known)
	bool aligned; // (the values before another one of the range, whose distance is a multiple of the step, see `LengthAnalysis.atIteration`)
	Range dup(){ return Range(lows.dup,highs.dup,residues.dup,stride,aligned); }
}

Expression lengthAfterLoop(Expression loop,AppendedVector v,ref SetX!Id changed,Scope sc){ // (the length of `v` after the analyzed `loop`, which changes the variables `changed`, in terms of other variables, or `null` if it is not known)
	return (new LengthAnalysis(v,changed,sc)).result(loop);
}

Expression lengthInLoop(ForExp loop,AppendedVector v,ref SetX!Id changed,Scope sc,bool end){ // (the length of `v` at the start (or at the `end`) of an iteration of the analyzed `loop`, in terms of its variable and of other variables from outside, or `null` if it is not known, e.g., `i` for `v` in `v:=[]; for i in 0..n{ v~=[i]; }`)
	return (new LengthAnalysis(v,changed,sc)).atIteration(loop,end);
}

private final class LengthAnalysis{
	enum maxPeriod=64,maxDegree=6,maxDepth=24,maxIterations=1024,maxCounted=4096;
	AppendedVector vector;
	SetX!Id changed;
	Scope sc;
	EqualityContext ctx;
	Arithmetic ar;
	VarDecl[] variables; // (of the loops around the current statement)
	Fact[] facts;
	int numSteps=0;
	bool appends=false; // (some statement of the loop appends to the vector)
	this(AppendedVector vector,ref SetX!Id changed,Scope sc){
		this.vector=vector;
		this.changed=changed.dup;
		this.sc=sc;
		ctx.syntactic=true;
		ar.ctx=&ctx;
		facts=sc.visibleFacts();
	}
	Expression result(Expression loop){
		if(!known(vector.length)) return null;
		auto total=polynomial(vector.length);
		if(ar.failed) return null;
		Term[] terms;
		if(!appended(loop,terms)||ar.failed||terms.any!(t=>t.guards.length!=0)){
			ar.failed=false;
			variables=[];
			numSteps=0;
			ℤ n;
			if(!counted(loop,n)) return null;
			terms=[Term(null,constant(n))];
		}
		if(!appends) return null; // (something else changed the type)
		foreach(t;terms) Arithmetic.add(total,t.weight,ℚ(1));
		if(ar.failed) return null;
		auto r=natural(total);
		return r&&known(r)&&!r.freeIdentifiers.any!(id=>id.name.startsWith("__"))?r:null;
	}

	Expression atIteration(ForExp fe,bool end){ // (the sum over the earlier iterations, and over the current one if `end`)
		auto range=fe.aggr.isRange;
		auto var=fe.loopVar;
		if(!range||!var||!var.name||!fe.bdy||var.name.name=="_"||var.name.name.startsWith("__")||!known(vector.length)) return null;
		auto total=polynomial(vector.length);
		auto current=new VarDecl(new Identifier(Id.intern("__current")));
		current.loc=var.loc;
		current.vtype=typeForDecl(var);
		current.scope_=var.scope_;
		current.setSemCompleted();
		variables~=current;
		facts~=forRangeFacts(range,use(current));
		Range earlier;
		if(ar.failed||!bounds(range,earlier)) return null;
		ℤ step=1;
		if(range.step){
			auto s=simplified(range.step).asIntegerConstant(true);
			if(s) step=s.get();
		}
		auto position=polynomial(use(current));
		earlier.aligned=!end;
		auto next=sum(position,constant(ℤ(1)));
		if(step>0) earlier.highs=[end?next:position];
		else earlier.lows=[end?position:next];
		auto numFacts=facts.length;
		variables~=var;
		facts~=forRangeFacts(range,use(var));
		Term[] inner,terms;
		auto ok=appended(fe.bdy,inner);
		variables=variables[0..$-1];
		facts=facts[0..numFacts];
		if(!ok||ar.failed||!appends) return null;
		foreach(e;only(range.left,range.right)) facts~=naturalFact(e);
		variables~=var;
		foreach(t;inner) if(!summed(var,earlier.dup,t.guards,null,t.weight,0,terms)) return null;
		variables=variables[0..$-1];
		if(ar.failed||terms.any!(t=>t.guards.length!=0)) return null;
		foreach(t;terms) Arithmetic.add(total,t.weight,ℚ(1));
		auto r=natural(total);
		if(ar.failed||!r||!known(r)||r.freeIdentifiers.any!(id=>id.id!=current.getId&&id.name.startsWith("__"))) return null;
		MapSX!(Id,Expression) subst;
		subst[current.getId]=mk!Identifier(var.loc,var.name.id);
		Expression.CopyArgs args;
		r=r.copy(args); // (without the analysis)
		args.mapExp=(Expression x,ref Expression.CopyArgs args){
			auto id=cast(Identifier)x;
			return id&&id.id==current.getId?cast(Expression)mk!Identifier(id.loc,var.name.id):null;
		};
		return r.copy(args);
	}

	// constant ranges
	private MapSX!(Id,Expression) values; // (of the variables)
	private Expression value(Expression e){
		if(!e||!e.isSemCompleted()||!e.isDeterministic()) return null;
		auto r=values.length?e.substitute(values):e;
		return simplified(r.eval());
	}
	private bool constantValue(Expression e,out ℤ r){
		auto v=value(e);
		if(!v) return false;
		auto c=v.asIntegerConstant(true);
		if(!c) return false;
		r=c.get();
		return true;
	}
	private bool counted(Expression s,ref ℤ n){ // (as `appended`, for each value of the variables of loops over constant ranges)
		if(++numSteps>maxCounted) return false;
		if(auto ce=cast(CompoundExp)s){
			if(ce.loweredFrom) return counted(ce.loweredFrom,n);
			foreach(x;ce.s) if(!counted(x,n)) return false;
			return true;
		}
		if(auto fe=cast(ForExp)s){
			if(!changesVector(fe.bdy)) return true;
			auto range=fe.aggr.isRange;
			ℤ left,right,step=1;
			if(!range||!fe.loopVar||!constantValue(range.left,left)||!constantValue(range.right,right)||range.step&&!constantValue(range.step,step)||step==0) return false;
			auto aligned=range.leftExclusive==range.rightExclusive?floordiv(left+right,ℤ(2)):range.leftExclusive?right:left; // (as in the simulator)
			auto offset=floormod(aligned-left,step);
			if(range.leftExclusive&&offset==0) offset=step;
			auto id=fe.loopVar.getId;
			if(id in values) return false;
			scope(exit) values.remove(id);
			auto last=range.rightExclusive?right-(step>0?1:-1):right;
			for(auto i=left+offset;step>0?i<=last:i>=last;i+=step){
				values[id]=makeIntConstant(i,typeForDecl(fe.loopVar));
				if(!counted(fe.bdy,n)) return false;
			}
			return true;
		}
		if(auto re=cast(RepeatExp)s){
			if(!changesVector(re.bdy)) return true;
			ℤ times,once_=0;
			if(!constantValue(re.num,times)||!counted(re.bdy,once_)) return false;
			if(times>0) n+=times*once_;
			return true;
		}
		if(auto ite=cast(IteExp)s){
			if(!changesVector(ite)) return true;
			ℤ c;
			if(!constantValue(ite.cond,c)) return false;
			auto branch=c!=0?ite.then:ite.othw;
			return !branch||counted(branch,n);
		}
		ℤ length;
		if(auto ce=cast(CatAssignExp)s) if(isVector(ce.e1)){
			if(changesVector(ce.e2)) return false;
			auto ty=unfoldTypeVariable(ce.e2.type);
			if(auto tt=cast(TupleTy)ty) length=ℤ(tt.length);
			else if(auto vt=cast(VectorTy)ty){ if(!constantValue(vt.num,length)) return false; }
			else return false;
			appends=true;
			n+=length;
			return true;
		}
		return keepsVector(s)||!changesVector(s);
	}

	private Expression simplified(Expression e){ // (with the known values of variables, e.g., of the length of a container)
		if(!e||!Arithmetic.integral(e)) return e;
		auto k=factAtom(e);
		if(!k||!Arithmetic.integral(k)||!known(k)) return e;
		if(Arithmetic.nonNegative(e)&&!Arithmetic.nonNegative(k)&&!facts.any!(f=>f.order==Fact.Order.lessEqual&&f.sides[1]==k)) facts~=Fact([makeIntConstant(ℤ(0),ℕt(true)),k],false,Fact.Order.lessEqual); // (e.g., for `n` after `n:=k coerce !ℕ;`)
		return k;
	}
	private Polynomial polynomial(Expression e){ return ar.polynomial(simplified(e),0); }
	private Polynomial constant(ℤ c){ return c==0?Polynomial.init:Arithmetic.term(Monomial.init,ℚ(c)); }
	private Polynomial sum(Polynomial a,Polynomial b,ℚ factor=ℚ(1)){
		auto r=a.dup;
		Arithmetic.add(r,b,factor);
		return r;
	}
	private static bool asConstant(Polynomial p,out ℚ c){
		c=ℚ(0);
		if(!p.length) return true;
		if(p.length!=1||Monomial.init !in p) return false;
		c=p[Monomial.init];
		return true;
	}
	private bool isVariable(Identifier id,VarDecl var){ return id.meaning&&id.meaning.canonicalSource is var.canonicalSource; }
	private bool known(Expression e){ // (it only depends on variables of the loops around the current statement and on classical variables from outside that the outermost loop does not change)
		if(!e||!e.isSemCompleted()||e.isSemError()||!e.isDeterministic()) return false;
		foreach(id;e.freeIdentifiers){
			if(!id.meaning) return false;
			if(variables.any!(v=>isVariable(id,v))) continue;
			if(!id.type||!id.type.isClassical()&&!isType(id)||sourceName(id) in changed) return false;
			auto current=sc.lookup(mk!Identifier(id.loc,sourceName(id)),false,true,Lookup.probing,null); // (not an earlier version, e.g., `m` in the known value of `n` after `n:=m+1; m=5;`)
			if(!current||cast(DeadDecl)current||current.canonicalSource !is id.meaning.canonicalSource) return false;
		}
		return true;
	}
	private bool mentions(Expression e,VarDecl var){ return e.freeIdentifiers.any!(id=>isVariable(id,var)); }
	private bool mentions(Polynomial p,VarDecl var){
		foreach(m,_;p) foreach(i;m) if(mentions(ar.atoms[i],var)) return true;
		return false;
	}

	// the statements of the body
	private static Id sourceName(Identifier id){ return id.meaning&&id.meaning.name?id.meaning.name.id:id.id; } // (declarations can be renamed)
	private bool isVector(Expression e){
		auto id=cast(Identifier)e;
		return id&&sourceName(id)==vector.name;
	}
	private bool definesVector(Expression lhs){ // (not a component of the vector, e.g., in `r[0]=1;`)
		if(isVector(lhs)) return true;
		if(cast(IndexExp)lhs||cast(SliceExp)lhs) return false;
		if(auto tae=cast(TypeAnnotationExp)lhs) return definesVector(tae.e);
		if(auto tpl=cast(TupleExp)lhs) return tpl.e.any!(e=>definesVector(e));
		if(auto vec=cast(VectorExp)lhs) return vec.e.any!(e=>definesVector(e));
		if(auto ce=cast(CatExp)lhs) return definesVector(ce.e1)||definesVector(ce.e2);
		return lhs.subexpressions.any!(x=>isVector(x)); // (e.g., of a reversed call)
	}
	private bool sameVector(Expression e){ // (e.g., `dup(r)` in `r=dup(r);`, which opens `r`, or `r coerce _^(n+1)` after a nested loop)
		if(isVector(e)) return true;
		if(auto tae=cast(TypeAnnotationExp)e) return sameVector(tae.e);
		if(auto oe=cast(OpenExp)e) return sameVector(oe.e);
		auto ce=cast(CallExp)e;
		if(!ce) return false;
		auto callee=cast(CallExp)ce.e; // (e.g., `dup[!ℕ^n]`)
		auto function_=callee&&callee.isSquare?callee.e:ce.e;
		auto f=cast(Identifier)function_;
		return f&&util.among(isPreludeSymbol(f),"dup","move")&&sameVector(ce.arg);
	}
	private bool keepsVector(Expression s){
		auto be=cast(DefineExp)s||cast(AssignExp)s?cast(ABinaryExp)s:null;
		return be&&isVector(be.e1)&&sameVector(be.e2);
	}
	private bool changesVector(Expression s){
		foreach(x;s.subexpressions){
			if(auto fe=cast(ForgetExp)x){ if(definesVector(fe.var)) return true; }
			else if(cast(DefineExp)x||cast(AssignExp)x||isOpAssignExp(x)){ if(definesVector((cast(ABinaryExp)x).e1)) return true; }
			else if(cast(LambdaExp)x||cast(FunctionDef)x) foreach(id;closureUpdates(x)) if(isVector(id)) return true;
		}
		return false;
	}
	private bool lengthOf(Expression type,out Polynomial r){
		if(!type) return false;
		auto ty=unfoldTypeVariable(type);
		if(auto vt=cast(VectorTy)ty){
			if(!known(simplified(vt.num))) return false;
			r=polynomial(vt.num);
			return !ar.failed;
		}
		if(auto tt=cast(TupleTy)ty){
			r=constant(ℤ(tt.length));
			return true;
		}
		return false;
	}
	private bool lengthAdded(Expression e,ref Polynomial r,ref int uses){ // (in the elements of `e` without those of the vector, which it contains `uses` times, e.g., `1` for `r~[x]`)
		if(isVector(e)){ uses++; return true; }
		if(auto ce=cast(CatExp)e) return lengthAdded(ce.e1,r,uses)&&lengthAdded(ce.e2,r,uses);
		Polynomial l;
		if(e.subexpressions.any!(x=>isVector(x)&&!x.constLookup)||!lengthOf(e.type,l)) return false;
		Arithmetic.add(r,l,ℚ(1));
		return true;
	}
	private static void addTerm(ref Term[] terms,Term t){ // (one without guards comes first)
		if(!t.weight.length) return;
		if(!t.guards.length&&terms.length&&!terms[0].guards.length){
			Arithmetic.add(terms[0].weight,t.weight,ℚ(1));
			if(!terms[0].weight.length) terms=terms[1..$];
		}else if(!t.guards.length) terms=[Term(null,t.weight.dup)]~terms;
		else terms~=t;
	}
	private bool appended(Expression s,ref Term[] terms){ // (the number of elements that the analyzed statement `s` appends, or false if it is not known)
		if(ar.failed) return false;
		if(auto ce=cast(CompoundExp)s){
			if(ce.loweredFrom) return appended(ce.loweredFrom,terms);
			foreach(x;ce.s) if(!appended(x,terms)) return false;
			return true;
		}
		if(auto fe=cast(ForExp)s) return appendedInLoop(fe,terms);
		if(auto re=cast(RepeatExp)s) return repeated(re,terms);
		if(auto ite=cast(IteExp)s){
			Term[] a,b;
			if(!appended(ite.then,a)||ite.othw&&!appended(ite.othw,b)) return false;
			if(definitelyReturns(ite.then)) a=b; // (an iteration that ends normally does not run it)
			else if(ite.othw&&definitelyReturns(ite.othw)) b=a;
			if(!a.length&&!b.length) return true;
			auto always=b.length&&!b[0].guards.length?b[0].weight:Polynomial.init,first=a.length&&!a[0].guards.length?a[0].weight:Polynomial.init;
			addTerm(terms,Term(null,always));
			if(a is b){ foreach(t;b) if(t.guards.length) addTerm(terms,t); return true; }
			if(!ite.cond.type||!ite.cond.type.isClassical()) return false;
			addTerm(terms,Term([Guard(ite.cond,true)],sum(first,always,ℚ(-1))));
			foreach(t;a) if(t.guards.length) addTerm(terms,Term(Guard(ite.cond,true)~t.guards,t.weight));
			foreach(t;b) if(t.guards.length) addTerm(terms,Term(Guard(ite.cond,false)~t.guards,t.weight));
			return true;
		}
		Polynomial length;
		if(auto ce=cast(CatAssignExp)s) if(isVector(ce.e1)){
			if(changesVector(ce.e2)||!lengthOf(ce.e2.type,length)) return false;
			appends=true;
			addTerm(terms,Term(null,length));
			return true;
		}
		if(cast(DefineExp)s||cast(AssignExp)s){
			auto be=cast(ABinaryExp)s;
			int uses=0;
			if(isVector(be.e1)&&cast(CatExp)be.e2&&!changesVector(be.e2)&&lengthAdded(be.e2,length,uses)&&uses==1){
				appends=true;
				addTerm(terms,Term(null,length));
				return true;
			}
		}
		return keepsVector(s)||!changesVector(s);
	}
	private bool bounds(ForRange range,out Range r){ // (the values of the variable)
		foreach(e;only(range.left,range.right)) if(!Arithmetic.integral(e)||!known(simplified(e))) return false;
		auto left=polynomial(range.left),right=polynomial(range.right),one=constant(ℤ(1));
		auto step=ℤ(1);
		if(range.step){
			auto s=simplified(range.step);
			if(auto c=s.asIntegerConstant(true)){
				if(c.get()==0) return false;
				step=c.get();
			}else if(known(s)&&isSubtype(s.type,ℕt(true))) r.stride=s; // (an iteration does not end if it is `0`)
			else return false;
		}
		if(step>0){
			r.lows=[range.leftExclusive?sum(left,one):left];
			r.highs=[range.rightExclusive?right:sum(right,one)];
		}else{
			r.lows=[range.rightExclusive?sum(right,one):right];
			r.highs=[range.leftExclusive?left:sum(left,one)];
			step=-step;
		}
		if(step!=1||r.stride){
			if(range.leftExclusive==range.rightExclusive) return false; // (the values are aligned to the middle)
			ℚ c;
			if(!r.stride&&step<=maxPeriod&&asConstant(range.leftExclusive?right:left,c)&&c.den==1){ // (the bound that is a value, if there is any)
				r.residues=new bool[](cast(size_t)step.toLong());
				r.residues[cast(size_t)floormod(c.num,step).toLong()]=true;
			}else if(!r.stride) r.stride=makeIntConstant(step,ℕt(true));
		}
		return !ar.failed;
	}
	private bool appendedInLoop(ForExp fe,ref Term[] terms){
		auto range=fe.aggr.isRange;
		auto var=fe.loopVar;
		if(!range||!var||!fe.bdy||variables.length>=8) return !changesVector(fe.bdy);
		Range values;
		auto known_=bounds(range,values);
		auto numFacts=facts.length;
		variables~=var;
		scope(exit) variables=variables[0..$-1];
		Term[] inner;
		facts~=forRangeFacts(range,use(var));
		auto ok=appended(fe.bdy,inner);
		facts=facts[0..numFacts]; // (which only hold in the body: the range can be empty, e.g., `0<n` follows from `0≤i` and `i<n`)
		if(!ok) return false;
		if(!inner.length) return true;
		if(!known_) return false;
		scope(exit) facts=facts[0..numFacts];
		foreach(e;only(range.left,range.right)) facts~=naturalFact(e);
		foreach(t;inner) if(!summed(var,values.dup,t.guards,null,t.weight,0,terms)) return false;
		return !ar.failed;
	}
	private Fact[] naturalFact(Expression e){ // (`0≤e`, e.g., for `n sub 1`, which has been evaluated)
		if(!isSubtype(e.type,ℕt(true))||cast(Identifier)e||cast(LiteralExp)e) return null;
		auto atom=factAtom(simplified(e));
		return atom?[Fact([makeIntConstant(ℤ(0),ℕt(true)),atom],false,Fact.Order.lessEqual)]:null;
	}
	private bool repeated(RepeatExp re,ref Term[] terms){
		Term[] inner;
		if(!appended(re.bdy,inner)) return false;
		if(!inner.length) return true;
		if(!Arithmetic.integral(re.num)||!known(simplified(re.num))) return false;
		auto num=polynomial(re.num);
		if(ar.failed||!isSubtype(re.num.type,ℕt(true))&&!nonNegative(num)) return false;
		foreach(t;inner){
			if(t.guards.any!(g=>!known(g.condition))) return false; // (it can differ between the iterations)
			addTerm(terms,Term(t.guards,ar.product(num,t.weight)));
		}
		return !ar.failed;
	}
	private Identifier use(VarDecl var){
		auto r=new Identifier(var.getId);
		r.loc=var.loc;
		r.meaning=var;
		r.type=typeForDecl(var);
		r.scope_=var.scope_;
		r.constLookup=true;
		r.setSemCompleted();
		return r;
	}
	private Monomial atomOf(VarDecl var){
		auto p=polynomial(use(var));
		foreach(m,_;p) return m;
		assert(0);
	}

	// the sums over the values of a loop variable
	private bool summed(VarDecl var,Range r,Guard[] pending,Guard[] outer,Polynomial weight,int depth,ref Term[] terms){ // (of `weight` over the values in `r` for which the guards `pending` hold; `outer`: guards that do not depend on the variable, which remain)
		if(depth>maxDepth||++numSteps>maxIterations) return false;
		while(pending.length){
			auto g=pending[0];
			pending=pending[1..$];
			auto c=unwrapValue(knownForm(g.condition,null));
			if(!known(c)) c=unwrapValue(g.condition);
			if(!c.type||!c.type.isClassical()||!known(c)) return false;
			if(auto v=c.asIntegerConstant(true)){
				if((v.get()!=0)!=g.holds) return true;
				continue;
			}
			if(auto ne=cast(UNotExp)c){
				pending=Guard(ne.e,!g.holds)~pending;
				continue;
			}
			bool both(Guard a,Guard b){ // (the cases `a` and `b`, which exclude each other after the guards in `a` or `b`)
				return summed(var,r.dup,[a]~pending,outer,weight,depth+1,terms)&&summed(var,r.dup,[Guard(a.condition,!a.holds),b]~pending,outer,weight,depth+1,terms);
			}
			auto be=cast(ABinaryExp)c;
			if(cast(AndExp)c||cast(AndThenExp)c||cast(OrExp)c||cast(OrElseExp)c){
				bool conjunction=cast(AndExp)c||cast(AndThenExp)c;
				if(conjunction==g.holds){
					pending=[Guard(be.e1,g.holds),Guard(be.e2,g.holds)]~pending;
					continue;
				}
				return both(Guard(be.e1,g.holds),Guard(be.e2,g.holds));
			}
			if(!mentions(c,var)){
				outer~=Guard(c,g.holds);
				continue;
			}
			if(r.stride) return false;
			bool[] residues;
			if(periodic(c,var,residues)){
				if(!restrict(r.residues,residues,g.holds)) return false;
				r.aligned=false;
				continue;
			}
			bool equality=cast(EqExp)c||cast(NeqExp)c;
			if(equality&&be.e1.type&&be.e2.type&&isBoolean(be.e1)&&isBoolean(be.e2)){ // (e.g., `(i<k)=b`)
				auto same=!!cast(EqExp)c==g.holds;
				return summed(var,r.dup,[Guard(be.e1,true),Guard(be.e2,same)]~pending,outer,weight,depth+1,terms)
					&&summed(var,r.dup,[Guard(be.e1,false),Guard(be.e2,!same)]~pending,outer,weight,depth+1,terms);
			}
			if(!equality&&!cast(LtExp)c&&!cast(LeExp)c&&!cast(GtExp)c&&!cast(GeExp)c) return false;
			if(!Arithmetic.integral(be.e1)||!Arithmetic.integral(be.e2)) return false;
			auto difference=sum(polynomial(be.e1),polynomial(be.e2),ℚ(-1));
			ℚ factor;
			Polynomial rest;
			if(ar.failed||!linear(difference,var,factor,rest)) return false; // (`factor·i+rest`)
			if(equality){
				ℚ constantRest;
				Polynomial value;
				Arithmetic.add(value,rest,ℚ(-1)/factor);
				auto single=(factor==ℚ(1)||factor==ℚ(-1));
				if(!single){
					if(!asConstant(value,constantRest)) return false;
					single=constantRest.den==1;
				}
				if(!!cast(EqExp)c==g.holds) return !single||summedAt(var,value,r,pending,outer,weight,terms);
				if(!single) continue;
				return summed(var,r.dup,pending,outer,weight,depth+1,terms)&&summedAt(var,value,r,pending,outer,negated(weight),terms);
			}
			auto less=cast(LtExp)c||cast(LeExp)c,strict=cast(LtExp)c||cast(GtExp)c;
			if(!g.holds){ less=!less; strict=!strict; }
			if(!less){ factor=-factor; rest=negated(rest); }
			// `factor·i+rest<0`, or `factor·i+rest≤0` if not `strict`
			Polynomial bound; // (of `i`)
			Arithmetic.add(bound,rest,ℚ(-1)/factor);
			if(factor!=ℚ(1)&&factor!=ℚ(-1)){
				ℚ b;
				if(!asConstant(bound,b)) return false;
				if(factor>ℚ(0)) bound=constant(strict?-floordiv(-b.num,b.den):floordiv(b.num,b.den)+1); // (`i<b` or `i≤b`)
				else bound=constant(strict?floordiv(b.num,b.den)+1:-floordiv(-b.num,b.den)); // (`i>b` or `i≥b`)
			}else if(factor>ℚ(0)?!strict:strict) bound=sum(bound,constant(ℤ(1)));
			if(factor>ℚ(0)) r.highs~=bound;
			else r.lows~=bound;
		}
		return summedOver(var,r,outer,weight,terms);
	}
	private static bool isBoolean(Expression e){ return e.type.isClassical()&&isNumericTy(e.type)==NumericType.Bool; }
	private Polynomial negated(Polynomial p){
		Polynomial r;
		Arithmetic.add(r,p,ℚ(-1));
		return r;
	}
	private bool linear(Polynomial p,VarDecl var,out ℚ factor,out Polynomial rest){
		auto i=atomOf(var);
		factor=ℚ(0);
		foreach(m,c;p){
			if(m==i){ factor=c; continue; }
			if(m.any!(a=>mentions(ar.atoms[a],var))) return false;
			rest[m]=c;
		}
		return factor!=ℚ(0);
	}
	private bool restrict(ref bool[] residues,bool[] other,bool holds){ // (to those for which `other` is `holds`)
		auto n=lcm(ℤ(residues.length),ℤ(other.length));
		if(n>maxPeriod) return false;
		auto r=new bool[](cast(size_t)n.toLong());
		foreach(i,ref x;r) x=residues[i%$]&&other[i%$]==holds;
		residues=r;
		return true;
	}
	private bool periodic(Expression c,VarDecl var,out bool[] residues){ // (the values of a condition that only depends on remainders of the variable by constants, e.g., `i%2=0`)
		if(c.freeIdentifiers.any!(id=>!isVariable(id,var))) return false;
		ℤ period=1;
		bool isPolynomial(Expression e){ // (with integer coefficients)
			if(auto id=cast(Identifier)e) return isVariable(id,var);
			if(e.asIntegerConstant()) return true;
			if(!Arithmetic.integral(e)) return false;
			if(cast(AddExp)e||cast(SubExp)e||cast(MulExp)e){
				auto be=cast(ABinaryExp)e;
				return isPolynomial(be.e1)&&isPolynomial(be.e2);
			}
			if(auto pe=cast(PowExp)e){
				auto k=pe.e2.asIntegerConstant();
				return k&&k.get()>=0&&isPolynomial(pe.e1);
			}
			if(auto ue=cast(UMinusExp)e) return isPolynomial(ue.e);
			return false;
		}
		bool visit(Expression e){
			if(cast(Identifier)e&&isVariable(cast(Identifier)e,var)) return false;
			if(auto me=cast(ModExp)e){
				auto n=me.e2.asIntegerConstant();
				if(n&&n.get()>0&&Arithmetic.integral(me)&&isPolynomial(me.e1)){
					period=lcm(period,n.get());
					return period<=maxPeriod;
				}
			}
			if(auto ae=cast(BitAndExp)e) foreach(k;0..2){
				auto n=(k?ae.e1:ae.e2).asIntegerConstant(),x=k?ae.e2:ae.e1;
				if(n&&n.get()>=0&&n.get()<maxPeriod&&Arithmetic.integral(ae)&&isPolynomial(x)){
					auto p=ℤ(1);
					while(p<=n.get()) p*=2;
					period=lcm(period,p);
					return period<=maxPeriod;
				}
			}
			foreach(x;e.components) if(!visit(x)) return false;
			return true;
		}
		if(cast(LambdaExp)c||cast(LetExp)c||!visit(c)) return false;
		residues=new bool[](cast(size_t)period.toLong());
		foreach(i,ref x;residues){
			auto v=valueAt(c,var,constant(ℤ(i)));
			auto k=v?v.asIntegerConstant(true):typeof(v.asIntegerConstant(true)).init;
			if(!k) return false;
			x=k.get()!=0;
		}
		return true;
	}
	private Expression valueAt(Expression e,VarDecl var,Polynomial value){
		auto v=ar.expression(value,e.loc);
		if(!v) return null;
		MapSX!(Id,Expression) subst;
		foreach(id;e.freeIdentifiers) if(isVariable(id,var)) subst[id.id]=v;
		return subst.length?e.substitute(subst).eval():e;
	}
	private Polynomial valueAt(Polynomial p,VarDecl var,Polynomial value){
		auto i=atomOf(var)[0];
		Polynomial r;
		foreach(m,c;p){
			auto t=Arithmetic.term(m.filter!(a=>a!=i).array.idup,c);
			foreach(a;m) if(a==i) t=ar.product(t,value);
			Arithmetic.add(r,t,ℚ(1));
		}
		return r;
	}
	private bool summedAt(VarDecl var,Polynomial value,Range r,Guard[] pending,Guard[] outer,Polynomial weight,ref Term[] terms){ // (the weight at one value of the variable, if it is in the range and the guards hold there)
		foreach(m,_;weight) foreach(a;m) if(mentions(ar.atoms[a],var)&&!cast(Identifier)ar.atoms[a]) return false;
		foreach(k;0..2) foreach(b;k?r.highs:r.lows){
			auto distance=k?sum(b,value,ℚ(-1)):sum(value,b,ℚ(-1)); // (at least `k`)
			if(nonNegative(sum(distance,constant(ℤ(-k))))) continue;
			if(nonNegative(sum(constant(ℤ(k-1)),distance,ℚ(-1)))) return true;
			auto x=ar.expression(value,var.loc),y=ar.expression(b,var.loc);
			if(!x||!y) return false;
			outer~=Guard(k?Arithmetic.analyzedOperation!LtExp(x,y,Bool(true)):Arithmetic.analyzedOperation!LeExp(y,x,Bool(true)),true);
		}
		if(r.residues.length>1){
			ℚ c;
			if(!asConstant(value,c)||c.den!=1) return false;
			if(!r.residues[cast(size_t)floormod(c.num,ℤ(r.residues.length)).toLong()]) return true;
		}
		foreach(g;pending){
			auto c=valueAt(g.condition,var,value);
			if(!c||!c.isSemCompleted()) return false;
			if(auto v=c.asIntegerConstant(true)){
				if((v.get()!=0)!=g.holds) return true;
			}else outer~=Guard(c,g.holds);
		}
		addTerm(terms,Term(outer,valueAt(weight,var,value)));
		return !ar.failed;
	}
	private bool nonNegative(Polynomial p){ // (by the facts)
		ℚ c;
		if(asConstant(p,c)) return c>=ℚ(0);
		auto n=numerator(p);
		Expression[2] sides;
		foreach(k;0..2){
			Polynomial part;
			foreach(m,x;n) if((x<ℚ(0))==!k) part[m]=k?x:-x;
			sides[k]=ar.expression(part,vector.length.loc);
			if(sides[k]) sides[k]=factAtom(sides[k]);
			if(!sides[k]) return false;
		}
		return (new FactClasses(facts)).ordered(sides[0],sides[1],false);
	}
	private static Polynomial numerator(Polynomial p){
		ℤ l=1;
		foreach(_,c;p) l=lcm(l,c.den);
		Polynomial r;
		Arithmetic.add(r,p,ℚ(l));
		return r;
	}
	private bool extreme(Polynomial[] bounds,bool largest,out Polynomial r){
		foreach(i,b;bounds){
			bool ok=true;
			foreach(j,o;bounds) if(i!=j&&!nonNegative(largest?sum(b,o,ℚ(-1)):sum(o,b,ℚ(-1)))){ ok=false; break; }
			if(ok){ r=b; return true; }
		}
		return false;
	}
	private Polynomial powerSum(int k,Polynomial x){ // (`0^k+1^k+…+(x-1)^k`)
		Polynomial r;
		auto power=constant(ℤ(1));
		foreach(_;0..k+1) power=ar.product(power,x);
		Arithmetic.add(r,power,ℚ(1));
		ℤ binomial=1;
		foreach(j;0..k){
			Arithmetic.add(r,powerSum(j,x),-ℚ(binomial));
			binomial=binomial*(k+1-j)/(j+1);
		}
		Polynomial s;
		Arithmetic.add(s,r,ℚ(1)/ℚ(k+1));
		return s;
	}
	private Polynomial quotient(Polynomial p,ℤ n){ // (`p div n`, where `p` is not negative)
		ℚ c;
		if(asConstant(p,c)) return constant(floordiv(c.num,c.den*n));
		auto e=p.byValue.any!(c=>c.den!=1)?null:natural(p);
		if(!e){ ar.failed=true; return p; }
		return ar.polynomial(Arithmetic.analyzedOperation!IDivExp(e,makeIntConstant(n,ℕt(true)),ℕt(true)).eval(),0);
	}
	private bool summedOver(VarDecl var,Range r,Guard[] outer,Polynomial weight,ref Term[] terms){
		Polynomial low,high;
		foreach(x;r.lows) foreach(y;r.highs) if(nonNegative(sum(x,y,ℚ(-1)))) return true; // (no value)
		if(!extreme(r.lows,true,low)||!extreme(r.highs,false,high)||!nonNegative(sum(high,low,ℚ(-1)))) return false;
		auto i=atomOf(var)[0];
		Polynomial total;
		if(r.stride){
			if(mentions(weight,var)) return false;
			auto distance=sum(high,low,ℚ(-1));
			if(auto step=r.stride.asIntegerConstant(true)) total=r.aligned?sum(Polynomial.init,distance,ℚ(1)/ℚ(step.get())):quotient(sum(distance,constant(step.get()-1)),step.get());
			else{ // (as `vectorForLength`)
				auto d=distance.byValue.any!(c=>c.den!=1)?null:natural(distance);
				if(!d) return false;
				auto rest=Arithmetic.analyzedOperation!NSubExp(r.stride,makeIntConstant(ℤ(1),ℕt(true)),ℕt(true));
				total=ar.polynomial(Arithmetic.analyzedOperation!IDivExp(Arithmetic.analyzedOperation!AddExp(d,rest,ℕt(true)),r.stride,ℕt(true)).eval(),0);
			}
			total=ar.product(total,weight);
		}else if(r.residues.all||!r.residues.any){
			if(!r.residues[0]) return true;
			foreach(m,c;weight){
				int k=0;
				foreach(a;m) if(a==i) k++; else if(mentions(ar.atoms[a],var)) return false;
				if(k>maxDegree) return false;
				auto others=Arithmetic.term(m.filter!(a=>a!=i).array.idup,c);
				Arithmetic.add(total,ar.product(others,sum(powerSum(k,high),powerSum(k,low),ℚ(-1))),ℚ(1));
			}
		}else{
			if(mentions(weight,var)||!nonNegative(low)) return false;
			auto n=r.residues.length;
			foreach(p;1..n) if(n%p==0&&iota(n).all!(k=>r.residues[k]==r.residues[k%p])){ n=p; break; }
			Polynomial count;
			ℚ constantLow;
			if(asConstant(low,constantLow)&&constantLow.den==1){ // (`(high+n-1-f) div n` values from the first one, `f`, below `high`)
				foreach(k;0..n){
					auto first=constantLow.num+k;
					if(r.residues[cast(size_t)floormod(first,ℤ(n)).toLong()]) Arithmetic.add(count,r.aligned&&r.highs.length==1&&r.residues[0..n].count!(x=>x)==1?sum(Polynomial.init,sum(high,constant(-first)),ℚ(1)/ℚ(n)):quotient(sum(high,constant(ℤ(n)-1-first)),ℤ(n)),ℚ(1));
				}
			}else foreach(k;0..n) if(r.residues[k]) foreach(s;0..2){ // (`(x+n-1-k) div n` values below `x` for `x=high` and `x=low`)
				Arithmetic.add(count,quotient(sum(s?low:high,constant(ℤ(n-1-k))),ℤ(n)),ℚ(s?-1:1));
			}
			if(ar.failed) return false;
			total=ar.product(count,weight);
		}
		addTerm(terms,Term(outer,total));
		return !ar.failed;
	}
	private Expression natural(Polynomial p){ // (an expression of type `!ℕ` for a polynomial whose values are natural numbers, e.g., `(n·n sub n) div 2`)
		ℤ l=1;
		foreach(_,c;p) l=lcm(l,c.den);
		Expression[2] parts;
		foreach(k;0..2){
			Polynomial part;
			foreach(m,c;p) if((c<ℚ(0))==!!k) part[m]=(k?-c:c)*ℚ(l);
			if(k&&!part.length) continue;
			parts[k]=ar.expression(part,vector.length.loc);
			if(!parts[k]) return null;
		}
		auto r=parts[0];
		if(parts[1]||!isSubtype(r.type,ℕt(true))) r=Arithmetic.analyzedOperation!NSubExp(r,parts[1]?parts[1]:makeIntConstant(ℤ(0),ℕt(true)),ℕt(true)).eval();
		if(l!=1) r=Arithmetic.analyzedOperation!IDivExp(r,makeIntConstant(l,ℕt(true)),ℕt(true)).eval();
		return r;
	}
}
