module ast.modules;

import util.tuple: Q=Tuple, q=tuple;

import astopt;
import ast.parser;
import ast.error: ErrorHandler;
import ast.lexer: Source, Location, Lexer, Tok;
import ast.scope_: Scope, TopScope, Lookup;
import ast.declaration;
import ast.expression: Expression, Identifier;

private TopScope preludeScope=null;
private Source preludeSrc=null;
private TopScope operatorScope=null;
private Source operatorSrc=null;
private static Q!(Expression[],TopScope)[string] modules;
private static Source[] moduleSources; // sources read by parseFile, for clearModuleCache

void clearModuleCache(){
	modules=null;
	foreach(src;moduleSources) src.dispose();
	moduleSources=null;
}

// Forget the prelude and operator scopes too, so the next check builds them
// again, exactly as a fresh compile does. A long-running host that keeps them
// would number its temporaries differently from a fresh compile (the libraries'
// are drawn from the same counter, when the analysis first asks for their
// declarations), and would keep objects from an older check alive in them.
void clearBuiltinScopes(){
	preludeScope=null;
	operatorScope=null;
	if(preludeSrc) preludeSrc.dispose();
	if(operatorSrc) operatorSrc.dispose();
	preludeSrc=null;
	operatorSrc=null;
}

bool delegate(string path,out string code) moduleSourceOverride; // TODO: get rid of global

import util.io;
string readCode(File f){
	// TODO: use memory-mapped file with 4 padding zero bytes
	import std.array: appender;
	auto app=appender!(char[])();
	foreach(r;f.byChunk(1024)){app.put(cast(char[])r);}
	app.put("\0\0\0\0"); // insert 4 padding zero bytes
	return cast(string)app.data;
}
string readCode(string path){
	version(WebAssembly){
		if(path=="/dev/stdin") return readCode(File(path));
		stderr.writeln("error: reading from file `",path,"` not supported in WebAssembly, use `--stdin` flag");
		import std.exception:enforce;
		enforce(0);
		assert(0);
	}else{
		return readCode(File(path));
	}
}

string readBuiltin(string[] paths)(int index){
	string path = paths[index];
	version(WebAssembly) string binPath="/home/silq";
	else{
		import std.file: thisExePath;
		import util.path: dirName;
		string binPath = dirName(thisExePath());
		foreach(tryPath; [
			binPath ~ "/library/" ~ path,
			binPath ~ "/../share/silq/library/" ~ path,
		]) {
			try return readCode(tryPath);
			catch(Exception) {}
		}
	}
	switch(index){
		static foreach(i,p;paths){
			case i:
			// 4 padding bytes required by lexer
			return import(p) ~ "\0\0\0\0";
		}
		default: assert(0);
	}
}

Scope getPreludeScope(ErrorHandler err, Location loc){
	import ast.semantic_: semantic;
	import ast.expression;
	import ast.type;
	if(preludeScope) return preludeScope;
	static if(language==silq) preludeScope = new LibraryScope(".prelude",err);
	else preludeScope = new TopScope(".prelude",err);
	Expression[string] builtinTypes=[
		"𝔹": Bool(false),
		"⊥": bottom(),
		"𝟙": unit(),
		"*": typeTy(),
		"ℕ": ℕt(false),
		"ℤ": ℤt(false),
		"ℚ": ℚt(false),
		"ℝ": ℝ(false),
		"ℂ": ℂ(false),
	];
	static if(language==silq){
		builtinTypes["ctype"]=ctypeTy();
		builtinTypes["etype"]=etypeTy();
		builtinTypes["qtype"]=qtypeTy();
		builtinTypes["utype"]=utypeTy();
		builtinTypes["qnumeric"]=qnumericTy();
	}
	foreach(name,value; builtinTypes){
		auto id = new Identifier(name);
		auto vd = new VarDecl(id);
		id.meaning = vd;
		vd.initializer = value;
		id.type = vd.dtype = vd.vtype = value.type;
		id.sstate = vd.sstate = SemState.completed;
		preludeScope.insert(vd);
	}
	preludeSrc = new Source(".prelude", readBuiltin!preludePaths(preludeIndex));
	int nerr = err.nerrors;
	static if(language==silq) (cast(LibraryScope)preludeScope).load(preludeSrc);
	else{
		auto exprs = parseSource(preludeSrc, err);
		exprs = semantic(exprs, preludeScope);
	}
	if(nerr != err.nerrors) {
		if(loc.line) preludeScope.error("failed to import prelude", loc);
		else stderr.writeln("error: failed to import prelude");
	}
	return preludeScope;
}

bool isInPrelude(Declaration decl){
	if(!preludeScope) return false;
	return decl.scope_.isNestedIn(preludeScope);
}

bool isInPrelude(Scope sc){
	if(!preludeScope) return false;
	return sc.isNestedIn(preludeScope);
}


string getActualPath(string path){
	import util.path;
	import util.io:file;
	auto ext = path.extension;
	import std.string:startsWith;
	if(!path.startsWith("/dev/") && ext=="") path = path.setExtension(astopt.defaultExtension);
	if(file.exists(path)) return path;
	foreach_reverse(p;astopt.importPath){
		auto candidate=buildPath(p,path);
		if(file.exists(candidate))
			return candidate;
	}
	return path;
}

string getShortPath(string filePath){
	import std.path: relativePath;
	string result=filePath;
	foreach_reverse(p;astopt.importPath){
		auto candidate=relativePath(filePath,p);
		if(candidate.length<result.length)
			result=filePath;
	}
	return result;
}

string moduleName(string filePath){
	import std.string:replace;
	import util.path;
	auto moduleName=getShortPath(filePath).setExtension("");
	moduleName=moduleName.replace("../","..");
	moduleName=moduleName.replace("./",".");
	moduleName=moduleName.replace("/",".");
	return moduleName.replace("/",".");
}

int importModule(Source src,ErrorHandler err,out Expression[] exprs,out TopScope sc,Location loc){
	int nerr=err.nerrors;
	exprs=parseSource(src,err);
	if(nerr!=err.nerrors) return 1;
	sc=new TopScope(moduleName(src.name),err);
	sc.import_(getPreludeScope(err, loc));
	import ast.semantic_: semantic;
	exprs=semantic(exprs,sc);
	if(nerr!=err.nerrors){
		if(loc.line) sc.error("errors in imported file",loc);
		return 1;
	}
	return 0;
}

int importModule(string path,ErrorHandler err,out Expression[] exprs,out TopScope sc,Location loc){
	path = getActualPath(path);
	if(path in modules){
		// only the main module doesn't have an import location
		assert(loc.line);
		auto exprssc=modules[path];
		exprs=exprssc[0],sc=exprssc[1];
		if(!sc){
			err.error("circular imports not supported",loc);
			return 1;
		}
		return 0;
	}
	modules[path]=q(Expression[].init,TopScope.init);
	scope(success) modules[path]=q(exprs,sc);
	if(auto r=parseFile(getActualPath(path),err,exprs,loc))
		return r;
	sc=new TopScope(moduleName(path),err);
	sc.import_(getPreludeScope(err, loc));
	int nerr=err.nerrors;
	import ast.semantic_: semantic;
	exprs=semantic(exprs,sc);
	if(nerr!=err.nerrors){
		if(loc.line) sc.error("errors in imported file",loc);
		return 1;
	}
	return 0;
}

int parseFile(string path,ErrorHandler err,ref Expression[] r,Location loc=Location.init){
	string code;
	if(moduleSourceOverride&&moduleSourceOverride(path,code)) code~="\0\0\0\0";
	else try code=readCode(path);
	catch(Exception){
		string error;
		if(!file.exists(path)){
			// bake prelude into binary as a fallback
			void noSuchFile(){ error = path ~ ": no such file"; }
			static if(language==psi){
				if(path=="prelude.psi") code=import("prelude.psi") ~ "\0\0\0\0";
				else if(path=="prelude-nocheck.psi") code=import("prelude-nocheck.psi") ~ "\0\0\0\0";
				else noSuchFile();
			}else noSuchFile();
		}else error = path ~ ": error reading file";
		if(error){
			if(loc.line) err.error(error,loc);
			else stderr.writeln("error: "~error);
			return 1;
		}
	}
	auto src=new Source(path, code);
	moduleSources~=src;
	auto nerr=err.nerrors;
	r=parseSource(src,err);
	return nerr!=err.nerrors;
}

static if(language==silq)
private final class LibraryScope: TopScope{ // (parses and analyzes a declaration of a library when it is first looked up, with the declarations that it mentions; their temporaries take the fresh names that come next, see `ast.semantic_.freshName`)
	static struct Item{
		immutable(char)* begin,end; // (its part of the code, up to the next declaration)
		int line;
		bool pending=true;
	}
	Source src;
	Item[] items;
	size_t[string] index; // (of the declaration of each name)
	size_t[] unnamed; // (the declarations whose names are not known without parsing them: they are analyzed with the first one that is asked for)
	int freshNamesEnd=0; // (the fresh names that the declarations took end here, see `freshNamesOfLibraries`)
	this(string moduleName,ErrorHandler err){ super(moduleName,err); }
	void load(Source src){ // (finds the declarations and their names by their tokens, without parsing them; if the tokens are not a sequence of declarations, e.g., with brackets that do not match, all of them are parsed and analyzed now, which reports the errors)
		this.src=src;
		auto lexer=Lexer(src);
		if(!scan(lexer,false)||lexer.errors.length) analyze(parseRemaining());
	}
	private bool scan(ref Lexer lexer,bool block){ // (the declarations up to the end of the code, or in a block, up to the `}` that ends it, which it consumes; also those of the branch that a conditional on `__arithmetic` selects, see `scanConditional`; false if the tokens are not a sequence of declarations)
		auto prev=Tok!";"; // (a declaration starts after `;`, and after `}` at a token that a declaration can start with)
		int depth=0;
		size_t k=0; // (the index of the token in its declaration)
		string name=null;
		bool open=false,definition=false; // (`open`: the last item continues)
		void finish(immutable(char)* end){
			if(!open) return;
			open=false;
			items[$-1].end=end;
			if(name&&name !in index) index[name]=items.length-1;
			else unnamed~=items.length-1;
		}
		while(!lexer.empty){
			auto t=lexer.front.type;
			if(block&&depth==0&&t==Tok!"}"){
				finish(lexer.front.loc.rep.ptr);
				lexer.popFront();
				return true;
			}
			if(depth==0&&(prev==Tok!";"||prev==Tok!"}"&&(t==Tok!"def"||t==Tok!"dat"||t==Tok!"import"||t==Tok!"i"||t==Tok!"if"))){
				finish(lexer.front.loc.rep.ptr);
				if(t==Tok!"if"){
					if(!scanConditional(lexer,false)) return false;
					prev=Tok!"}";
					continue;
				}
				items~=Item(lexer.front.loc.rep.ptr,null,lexer.front.loc.line);
				open=true;
				k=0,name=null,definition=false;
			}else if(!open||depth==0&&(t==Tok!"def"||t==Tok!"dat"||t==Tok!"import")) return false; // (e.g., after a missing `;`)
			if(k==1){
				if((prev==Tok!"def"||prev==Tok!"dat")&&t==Tok!"i") name=lexer.front.name;
				else if(prev==Tok!"i"&&t==Tok!":=") definition=true;
				else name=null;
			}else if(k==0&&t==Tok!"i") name=lexer.front.name; // (of a definition `name:=…;`, if `:=` follows)
			else if(k>1&&definition&&depth==0&&(t==Tok!":="||t==Tok!",")) name=null; // (it defines several names)
			if(t==Tok!"("||t==Tok!"["||t==Tok!"{") depth++;
			else if(t==Tok!")"||t==Tok!"]"||t==Tok!"}") if(--depth<0) return false;
			prev=t,k++;
			lexer.popFront();
		}
		finish(src.code.ptr+src.code.length);
		return !block&&depth==0;
	}
	private bool scanConditional(ref Lexer lexer,bool skip){ // (at `if`: a conditional on `__arithmetic`, which the parser decides, see `ast.parser.arithmeticSelection`: the declarations of the branch that it selects; `skip`: the conditional of an `else` after the branch that the parser selects, whose branches are skipped)
		immutable(char)* block=null;
		int selected=0;
		if(!skip){
			selected=arithmeticSelection(src,lexer.front.loc.rep.ptr,lexer.front.loc.line,block);
			if(selected<0) return false;
		}
		lexer.popFront();
		for(int depth=0;!lexer.empty&&(depth||lexer.front.type!=Tok!"{");lexer.popFront()){ // (the condition)
			auto t=lexer.front.type;
			if(t==Tok!"("||t==Tok!"[") depth++;
			else if(t==Tok!")"||t==Tok!"]") depth--;
		}
		if(lexer.empty||block&&lexer.front.loc.rep.ptr !is block) return false;
		lexer.popFront();
		if(!(selected>0?scan(lexer,true):skipBlock(lexer))) return false;
		if(lexer.empty||lexer.front.type!=Tok!"else") return true;
		lexer.popFront();
		if(!lexer.empty&&lexer.front.type==Tok!"if") return scanConditional(lexer,skip||selected>0);
		if(lexer.empty||lexer.front.type!=Tok!"{") return false;
		lexer.popFront();
		return !skip&&selected==0?scan(lexer,true):skipBlock(lexer);
	}
	private static bool skipBlock(ref Lexer lexer){ // (after `{`: up to the `}` that ends the block, which it consumes)
		for(int depth=0;!lexer.empty;lexer.popFront()){
			auto t=lexer.front.type;
			if(t==Tok!"("||t==Tok!"["||t==Tok!"{") depth++;
			else if(t==Tok!")"||t==Tok!"]"||t==Tok!"}"){
				if(!depth--){
					lexer.popFront();
					return true;
				}
			}
		}
		return false;
	}
	void require(string name){
		auto p=name in index;
		if(!p||!items[*p].pending) return;
		auto chosen=new bool[](items.length);
		size_t[] todo;
		void choose(size_t i){
			if(!items[i].pending||chosen[i]) return;
			chosen[i]=true;
			todo~=i;
		}
		choose(*p);
		foreach(i;unnamed) choose(i);
		while(todo.length){
			auto i=todo[$-1];
			todo=todo[0..$-1];
			for(auto lexer=Lexer(src,items[i].begin,items[i].end,items[i].line);!lexer.empty;lexer.popFront())
				if(lexer.front.type==Tok!"i") if(auto j=lexer.front.name in index) choose(*j);
		}
		Expression[] exprs;
		foreach(i,c;chosen){
			if(!c) continue;
			if(auto e=parseDeclaration(src,items[i].begin,items[i].end,items[i].line)) exprs~=e;
			else{ // (it has errors: all declarations that are not analyzed yet are parsed from the whole code, which reports them, and analyzed now)
				exprs=parseRemaining();
				break;
			}
		}
		foreach(i,c;chosen) if(c) items[i].pending=false;
		analyze(exprs);
	}
	private void analyze(Expression[] exprs){
		import ast.semantic_: semantic, freshNameCount;
		semantic(exprs,this);
		freshNamesEnd=freshNameCount();
	}
	private Expression[] parseRemaining(){ // (the declarations that are not analyzed yet, from a parse of the whole code)
		Expression[] r;
		size_t j=0;
		foreach(e;parseSource(src,handler)){
			while(j+1<items.length&&items[j+1].begin<=e.loc.rep.ptr) j++;
			if(j>=items.length||items[j].pending) r~=e; // (also if the scan did not get to the first one, see `load`)
		}
		foreach(ref item;items) item.pending=false;
		return r;
	}
	override void declareNamesLike(string name){
		import std.algorithm: sort;
		import std.uni: icmp;
		string[] names;
		foreach(candidate,i;index) if(items[i].pending&&!icmp(candidate,name)) names~=candidate;
		foreach(candidate;names.sort) require(candidate);
	}
	override Declaration lookupImpl(Identifier ident,bool rnsym,bool lookupImports,Lookup kind,Scope origin,DeadDecl[]* failures){
		require(ident.name);
		return super.lookupImpl(ident,rnsym,lookupImports,kind,origin,failures);
	}
}

static if(language==silq)
Scope getOperatorScope(ErrorHandler err, Location loc, string name){ // (with the declaration of `name` analyzed)
	auto osc = cast(LibraryScope)operatorScope;
	int nerr = err.nerrors;
	if(!osc) {
		operatorScope = osc = new LibraryScope(".operators",err);
		osc.import_(getPreludeScope(err, loc));
		nerr = err.nerrors;
		osc.load(operatorSrc = new Source(".operators", readBuiltin!([operatorsPath])(0)));
	}
	osc.require(name);
	if(nerr != err.nerrors) {
		if(loc.line) osc.error("failed to import operators", loc);
		else stderr.writeln("error: failed to import operators");
	}
	return osc;
}

static if(language==silq)
int freshNamesOfLibraries(){ // (the fresh names that the declarations of the libraries took end here, see `LibraryScope`: they are not given out again, e.g., by an analysis that is discarded, see `ast.semantic_.hoistAliasedConstRead`)
	int r=0;
	foreach(sc;[preludeScope,operatorScope]) if(auto lsc=cast(LibraryScope)sc) if(lsc.freshNamesEnd>r) r=lsc.freshNamesEnd;
	return r;
}
