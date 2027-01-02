// Written in the D programming language
// License: http://www.boost.org/LICENSE_1_0.txt, Boost License 1.0
module ast.parser;
import astopt;

import std.array, std.typetuple, std.algorithm, std.conv;
import std.traits: EnumMembers;
import util.tuple: Q=Tuple,q=tuple;
import util: MapX, MapSX;
import ast.foreignsyntax: ForeignSyntax;
import ast.lexer, ast.error, ast.expression, ast.type, ast.declaration, util;
// (re-purposed D parser, a little bit messy for now.)


enum unaryOps = ["&", "*", "+", "-", "++", "--", "+", "!", "~"];
enum postfixOps=[/*".",*/"++", "--","(","["];
//alias canFind!("a==b",TokenType[],TokenType) _canFind;
enum binaryOps=mixin({string r="[";
		foreach(x;EnumMembers!TokenType)if(getLbp(x)!=-1&&!canFind([Tok!"++",Tok!"--",Tok!"(",Tok!"["],x)) r~=`"`~TokenTypeToString(x)~`",`;
		return r~"]";
	}());

enum binaryOpIds=[["div","div"],["sub","sub"],["orb","|"],["xorb","⊕"],["andb","&"],["or","∨"],["xor","⊻"],["and","∧"]];

bool isRelationalOp(TokenType op){
	switch(op){
		// relational operators
		case Tok!"==",Tok!"=",Tok!"!=",Tok!"≠",Tok!">",Tok!"<":
		case Tok!">=",Tok!"≥",Tok!"<=",Tok!"≤",Tok!"!>",Tok!"!<":
		case Tok!"!>=",Tok!"!≥",Tok!"!<=",Tok!"!≤",Tok!"<>",Tok!"!<>":
		case Tok!"<>=", Tok!"!<>=":
			return true;
		default: return false;
	}
}
bool isArrow(TokenType t){ return t==Tok!"→"||t==Tok!"->"; }
bool isCaptureAnnotation(TokenType t){ return util.among(t,Tok!"const",Tok!"moved",Tok!"once",Tok!"spent"); }

static if(language==silq){
	// The built-in constant `__arithmetic` is the arithmetic that was selected on the command line (see `astopt.arithmetic`).
	// A condition that consists only of this constant, integer literals, comparisons and logical connectives, e.g.,
	// `__arithmetic=1` or `__arithmetic≠0&&__arithmetic≠2`, is decided by the parser: the conditional is replaced by
	// the branch that it selects, at the top level of a module, in a block or in an expression. The other branch is
	// parsed, but not analyzed, and no later stage sees the conditional, e.g., the code generator.
	// (Any other use of the constant is replaced by its value, see `ast.semantic_.builtIn`.)
	enum arithmeticName="__arithmetic";
	private bool evalArithmeticCondition(Expression e,out ℤ value,ref bool mentions){
		if(auto id=cast(Identifier)e){
			if(id.name!=arithmeticName) return false;
			mentions=true;
			value=ℤ(cast(int)astopt.arithmetic);
			return true;
		}
		if(auto le=cast(LiteralExp)e){
			auto v=le.asIntegerConstant();
			if(!v) return false;
			value=v.get();
			return true;
		}
		if(auto ne=cast(UNotExp)e){
			ℤ v;
			if(!evalArithmeticCondition(ne.e,v,mentions)) return false;
			value=ℤ(v==0?1:0);
			return true;
		}
		static foreach(op;["=","≠","<","≤",">","≥","&&","||","∧","∨"]){
			if(auto be=cast(BinaryExp!(Tok!op))e){
				ℤ v1,v2;
				if(!evalArithmeticCondition(be.e1,v1,mentions)||!evalArithmeticCondition(be.e2,v2,mentions)) return false;
				static if(op=="=") auto r=v1==v2;
				else static if(op=="≠") auto r=v1!=v2;
				else static if(op=="<") auto r=v1<v2;
				else static if(op=="≤") auto r=v1<=v2;
				else static if(op==">") auto r=v1>v2;
				else static if(op=="≥") auto r=v1>=v2;
				else static if(op=="&&"||op=="∧") auto r=v1!=0&&v2!=0;
				else auto r=v1!=0||v2!=0;
				value=ℤ(r?1:0);
				return true;
			}
		}
		return false;
	}
}

// expression parser:

// left binding power
template lbp(TokenType type){enum lbp=getLbp(type);}
// right binding power: ^^, (op)=, ? bind weaker to the right than to the left, '.' binds only primaryExpressions
template rbp(TokenType type){enum rbp=type==Tok!"."?180:lbp!type-(util.among(lbp!type,20,31)||util.among(type,Tok!"^",Tok!"?",Tok!"->",Tok!"→",Tok!"⇒",Tok!"↦",Tok!"=>"));}

int getLbp(TokenType type) pure{ // operator precedence
	switch(type){
	//case Tok!"..": return 10; // range operator
	case Tok!",":  return 10; // comma operator
	// assignment operators
	case Tok!"←":
	case Tok!"/=",Tok!"div=",Tok!"&=",Tok!"⊕=",Tok!"|=",Tok!"-=",Tok!"sub=":
	case Tok!"/←",Tok!"div←",Tok!"&←",Tok!"⊕←",Tok!"|←",Tok!"-←",Tok!"sub←":
	case Tok!"+=",Tok!"<<=",Tok!">>=", Tok!">>>=":
	case Tok!"+←",Tok!"<<←",Tok!">>←", Tok!">>>←":
	case Tok!"*=",Tok!"%=",Tok!"^=":
	case Tok!"*←",Tok!"·←",Tok!"·=",Tok!"%←",Tok!"^←":
	case Tok!"∧=", Tok!"&&=", Tok!"⊻=", Tok!"∨=", Tok!"||=", Tok!"~=":
	case Tok!"∧←", Tok!"&&←", Tok!"⊻←", Tok!"∨←", Tok!"||←", Tok!"~←":
	case Tok!":=":
		return 20;
	case Tok!"as",Tok!"coerce",Tok!"pun": // statically safe type conversion, unsafe type conversion, type punning
		return 30;
	case Tok!":": // type annotation
		return 31;
	// logical operators
	case Tok!"?":  return 40; // conditional operator
	case Tok!"∨",Tok!"||": return 50; // logical OR
	case Tok!"⊻": return 55;
	case Tok!"∧",Tok!"&&": return 60; // logical AND
	// bitwise operators
	case Tok!"|": return 70;
	case Tok!"⊕": return 80;
	case Tok!"&": return 90;
	// relational operators
	case Tok!"==",Tok!"=",Tok!"!=",Tok!"≠",Tok!">",Tok!"<":
	case Tok!">=",Tok!"≥",Tok!"<=",Tok!"≤",Tok!"!>",Tok!"!<":
	case Tok!"!>=",Tok!"!≥",Tok!"!<=",Tok!"!≤",Tok!"<>",Tok!"!<>":
	case Tok!"<>=", Tok!"!<>=":
		return 100;
	// shift operators
	case Tok!">>", Tok!"<<":
	case Tok!">>>": return 110;
	case Tok!"->",Tok!"→",Tok!"const",Tok!"moved",Tok!"once",Tok!"spent": // exponential type
	static if(language==silq) case Tok!"!",Tok!"classical":{}
	// case Tok!"⇒",Tok!"↦",Tok!"=>": return 115; // goesto
	// additive operators
	case Tok!"+",Tok!"-",Tok!"~",Tok!"sub":
		return 120;
	case Tok!"×": // product type
	// multiplicative operators
	case Tok!"*",Tok!"·",Tok!"/",Tok!"%",Tok!"div":
		return 130;
	/*/ prefix operators
	case Tok!"&",Tok!"++",Tok!"--",Tok!"*":
	case Tok!"-",Tok!"+",Tok!"!",Tok!"~":
		return 140;  */
	case Tok!"^":  return 150; // power
	// postfix operators
	case Tok!".",Tok!"++",Tok!"--":
	case Tok!"(", Tok!"[": // function call and indexing
		return 160;
	//case Tok!"i": return 45; //infix
	default: return -1;
	}
}
// unary exp binding power
enum nbp=140;


alias Code=Lexer;
private alias GCAlloc Alloc;

private template doParseImpl(bool d,T...){
	static if(T.length==0) enum doParseImpl="";
	else static if(is(typeof(T[0]):string)) enum doParseImpl={
			static if(T[0].length>3 && T[0][0..3]=="OPT") return doOptParse!(TTfromStr!(T[0][3..$]))~doParseImpl!(d,T[1..$]);
			else switch(T[0]){
				case "_": return "nextToken();\n"~doParseImpl!(d,T[1..$]);
				default: return "expect(Tok!\""~T[0]~"\");\n"~doParseImpl!(d,T[1..$]);
			}
		}();
	else static if(is(T[0]==Existing)) alias doParseImpl!(d,T[2..$]) doParseImpl;
	else enum doParseImpl=(d?"auto ":"")~T[1]~" = "~getParseProc!T.prc~";\n"~doParseImpl!(d,T[getParseProc!T.off..$]);
}

private template doParse(T...){ alias doParseImpl!(true,T) doParse; }
private template doParseNoDef(T...){ alias doParseImpl!(false,T) doParseNoDef; }

private template parseDefOnly(T...){
	static if(T.length==0) enum parseDefOnly="";
	else static if(is(typeof(T[0]):string)){
		static if(T[0]=="OPT") alias parseDefOnly!(T[1..$]) parseDefOnly;
		else alias parseDefOnly!(T[1..$]) parseDefOnly;
	}else static if(is(T[0]==Existing)) alias parseDefOnly!(T[2..$]) parseDefOnly;
	else enum parseDefOnly="typeof("~getParseProc!T.prc~") "~T[1]~"=typeof("~getParseProc!T.prc~").init;\n"~parseDefOnly!(T[2..$]);
}
private template doOptParse(T...){
	static assert(is(typeof(T[0]):const(char)[]));
	//static assert(is(typeof(T[0]):string)); // TODO: reduce bug
	enum doOptParse=parseDefOnly!T~"if(ttype==Tok!\""~T[0]~"\"){\n"~doParseImpl!(false,"_",T[1..$])~"}\n";
}

enum literals=["``","``c","``w","``d","''","0","0U","0L","0LU",".0f",".0",".0L",".0fi",".0i",".0Li","true","false"];
private string getTTCases(string[] s,string[] excl = []){
	string r="case ";
	foreach(x;s) if(!excl.canFind(x)) r~=`Tok!"`~x~`",`;
	return r[0..$-1]~":";
}

private template getParseProc(T...){
	static if(is(T[0]==AssignExp)) enum prc=`parseExpression(rbp!(Tok!","))`, off=2;
	else static if(is(T[0]==OrOrExp)) enum prc=`parseExpression(rbp!(Tok!"?"))`, off=2;
	else static if(is(T[0]==ArgumentList)){ // ArgumentList, AssocArgumentList can take optional parameters
		enum name = T[0].stringof;
		static if(T[2][0]=='('&&T[2][$-1]==')')
			enum prc=`parse`~name~`!`~T[3].stringof~T[2], off=3;
		else enum prc=`parse`~name~`!`~T[2].stringof~"()", off=2;
	}else enum prc="parse"~T[0].stringof~"()", off=2;
}
private struct Existing{}
private struct OrOrExp{}
private struct ArgumentList{}

private template fillParseNamesImpl(int n,string b,T...){ // val: new TypeTuple, off: that many names have been filled in
	static if(T.length==0){alias T val; enum off=0;}
	else static if(is(typeof(T[0]):const(char)[])){// ==string. TODO: reduce bug
		static if(T[0].length>3 && T[0][0..3]=="OPT"){
			private alias fillParseNamesImpl!(n,b,TTfromStr!(T[0][3..$])) a;
			enum strip = a.val.stringof[0..6]=="tuple(" ? 6 : 1; // workaround for DMDs inconsistent tuple formatting
			alias TypeTuple!("OPT"~a.val.stringof[strip..$-1],fillParseNamesImpl!(n+a.off,b,T[1..$]).val) val;
			alias a.off off;
		}else{
			private alias fillParseNamesImpl!(n,b,T[1..$]) rest;
			alias TypeTuple!(T[0],rest.val) val;enum off=rest.off;
		}
	}else static if(is(T[0]==Existing)){
		private alias fillParseNamesImpl!(n,b,T[2..$]) rest;
		alias TypeTuple!(T[0],T[1],rest.val) val; enum off=rest.off;
	}else{
		private alias fillParseNamesImpl!(n+1,b,T[1..$]) rest;
		alias TypeTuple!(T[0],b~to!string(n),rest.val) val;enum off=rest.off+1;
	}
}

private template fillParseNames(string base,T...){
	alias fillParseNamesImpl!(0,base,T).val fillParseNames;
}
private template getParseNames(T...){
	static if(T.length==0) enum getParseNames=""; // next line: ':' instead of '==string' is workaround
	else static if(!is(typeof(T[0]):const(char)[])) enum getParseNames=T[1]~","~getParseNames!(T[2..$]);
	else{
		static if(T[0].length>3 && T[0][0..3]=="OPT") enum getParseNames=getParseNames!(TTfromStr!(T[0][3..$]))~getParseNames!(T[1..$]);
		else enum getParseNames=getParseNames!(T[1..$]);
	}
}
private template GetStringOf(T){enum GetStringOf=T.stringof;} // Workaround for strange compiler limitations
private template rule(T...){ // applies a grammar rule and returns the result
	enum rule={
		alias fillParseNames!("e",T[1..$]) a;
		return doParse!(a)~"return res=New!("~GetStringOf!(T[0])~")("~getParseNames!a~");";
	}();
}


private template SetLoc(T: Node){
	enum SetLoc=T.stringof~q{
		res=null;
		Location begin=tok.loc;
		scope(success){
			if(res) res.loc=begin.to(code.buffer[code.n-1&code.buffer.length-1].loc);
		}
	};
}

bool isClosingToken(TokenType type){
	return type==Tok!")" || type==Tok!"}" || type==Tok!"]" || type==Tok!";";
}

private immutable arrLbp=mixin({string r="[";foreach(t;EnumMembers!TokenType) r~=to!string(isRelationalOp(t)?-2:getLbp(t))~",";return r~"]";}());

struct Parser{
	alias Alloc.New New;
	alias Alloc.appender appender;
	enum filename = "tt.d";
	Code code;
	ErrorHandler handler;
	int muteerr=0;
	int mutedErrors=0; // (number of errors during speculative parses)
	bool displayExpectErr = true;
	this(Code code, ErrorHandler handler){
		this.code = code;
		//_tok=&code.front();
		ttype=tok.type;
		this.handler = handler;
		flushLexerErrors();
	}
	@property ref Token tok(){return code.buffer[code.n];};
	@property ref const(Token) ptok(){return code.buffer[code.n-1&code.buffer.length-1];};
	TokenType ttype;
	void nextToken(){
		if(ttype==Tok!"EOF") return;
		code.popFront();
		ttype=tok.type;
		flushLexerErrors();
	}
	void flushLexerErrors(){
		if(!code.errors.length || muteerr) return;
		while(code.errors.length&&code.errors[0].loc.rep.ptr<tok.loc.rep.ptr){
			if(displayExpectErr){
				handler.error(code.errors[0].str,code.errors[0].loc);
				noteLexerError(code.errors[0]);
			}
			code.errors.popFront();
		}
	}
	void error(string err, Location loc=Location.init){
		if(muteerr){ mutedErrors++; return; } // speculative parse
		if(code.errors.length&&code.errors[0].loc.rep.ptr==loc.rep.ptr) return; // don't re-report lexer errors
		if(!loc.line) loc=tok.loc;
		handler.error(err,loc);
	}
	mixin ForeignSyntax; // (diagnostics for syntax from other languages)
	immutable(char)* keptToken=null; // (that `missingExpression` did not skip)
	static struct SavedState{ Anchor anchor; bool displayExpectErr; int mutedErrors; immutable(char)* keptToken; }
	auto saveState(){muteerr++; return SavedState(code.pushAnchor(),displayExpectErr,mutedErrors,keptToken);} // saves the state and mutes all error messages until the state is restored
	void restoreState(SavedState state){
		muteerr--; code.popAnchor(state.anchor);
		displayExpectErr=state.displayExpectErr;
		mutedErrors=state.mutedErrors;
		keptToken=state.keptToken;
		ttype=tok.type;
	}
	Token peek(int x=1){
		if(x<code.e-code.s) return code.buffer[code.n+x & code.buffer.length-1]; // breaking encapsulation for efficiency
		auto save = saveState();
		foreach(i;0..x) nextToken();
		auto t=tok;
		restoreState(save);
		return t;
	}
	bool skipToUnmatched(bool skipcomma=true)(){
		int pnest=0, cnest=0, bnest=0; // no local templates >:(
		for(;;nextToken()){
			switch(ttype){
				case Tok!"(": pnest++; continue;
				case Tok!"{": cnest++; continue;
				case Tok!"[": bnest++; continue;
				case Tok!")": if(pnest--) continue; break;
				case Tok!"}": if(cnest--) continue; break;
				case Tok!"]": if(bnest--) continue; break;
				static if(!skipcomma) {
					case Tok!",": if(pnest) continue; break;
				}
				case Tok!"EOF": return false;
				//case Tok!"..": if(bnest) continue; break;
				default: continue;
			}
			break;
		}
		return true;
	}
	static class ParseErrorException: Exception{this(string s){super(s);}} alias ParseErrorException PEE;
	void expect(TokenType type){
		// if(type==Tok!";"){if(ttype==Tok!";") nextToken(); return;} //optional semicolons :)
		if(ttype==type){displayExpectErr=true; nextToken(); return;}
		// employ some bad heuristics to avoid cascading error messages. TODO: make this better
		if(!displayExpectErr) return;
		displayExpectErr=false;
		bool rd=isClosingToken(type);
		Location loc=tok.loc;
		import utf=std.utf;
		// give error for missing ';', '}', ')' etc at the right place:
		if(rd){
			loc=code.buffer[code.n-1&code.buffer.length-1].loc;
			import std.string: representation; // (token may contain invalid utf-8)
			foreach(i,x;loc.rep.representation) if(x=='\n'||x=='\r'&&(i+1>=loc.rep.length||loc.rep[i+1]!='\n')) loc.line++;
			size_t len=1;
			try len=utf.stride(loc.rep.ptr[loc.rep.length..loc.rep.length+4],0); catch(Exception){} // (invalid UTF-8 after the token)
			loc.rep=(loc.rep.ptr+loc.rep.length)[0..len];
		}
		auto tt=peek().type;
		if(tt!=Tok!"i"&&tt==type){
			error("stray \""~tok.toString()~"\" in program",tok.loc);
			noteStrayToken(); // e.g., `1j` from Python
			nextToken(); nextToken();
			return;
		}
		if(rd||ttype==Tok!"__error"){
			error("expected \""~TokenTypeToString(type)~"\"",loc);
			if(rd) noteCommentedOperation(loc); // e.g., `n // 2` from Python
		}else error("found \"" ~ tok.toString() ~ "\" when expecting \"" ~ TokenTypeToString(type) ~"\"",loc);
		if(type!=Tok!";" && type!=Tok!"}"){
			while(ttype != Tok!";" && ttype != Tok!"}" && ttype != Tok!"EOF") nextToken();
			if(ttype == Tok!";") nextToken();
		}//else nextToken(); // TODO: ok?
	}
	void expectErr(string what)(){
		if(!displayExpectErr) return;
		if(ttype==Tok!"__error") error("expected "~what,tok.loc);
		else error("found \"" ~ tok.toString() ~ "\" when expecting " ~ what,tok.loc);
		if(ttype!=Tok!")" && ttype!=Tok!"}" && ttype!=Tok!"]" && ttype!=Tok!";") nextToken();
		displayExpectErr = false;
	}
	Expression missingExpression(){ // (error recovery: a token that ends or separates expressions is left to the code around the missing one, e.g., `]` for `[1,2+]`, but skipped where it is found again)
		bool again=tok.loc.rep.ptr is keptToken;
		if(!again) error("found \""~tok.toString()~"\" when expecting expression");
		if(!again&&util.among(ttype,Tok!")",Tok!"]",Tok!"}",Tok!"{",Tok!",",Tok!";")){
			keptToken=tok.loc.rep.ptr;
			displayExpectErr=false;
		}else nextToken();
		return new ErrorExp();
	}
	bool skip(TokenType type){
		if(ttype != type) return false;
		nextToken(); return true;
	}
	bool skip(){nextToken(); return true;}
	Identifier parseIdentifier(){ // Identifier(null) is the error value
		string name;
		if(ttype==Tok!"i") name=tok.name;
		else if(ttype==Tok!"_"){ import ast.semantic_:freshName; name=freshName().str; } // TODO: remove dependency
		else if(ttype==Tok!"λ") name="λ";
		else{expectErr!"identifier"(); auto e=New!Identifier(string.init); e.loc=tok.loc; return e;}
		displayExpectErr=true;
		if(name.length&&name[$-1]=='\'') Id.primed.insert(Id.intern(name));
		auto e=New!Identifier(name);
		e.loc=tok.loc;
		e.isTemporary=ttype==Tok!"_";
		nextToken();
		return e;
	}

	Parameter parseParameter(bool constDefault){
		mixin(SetLoc!Parameter);
		bool isConst=constDefault;
		static if(language==silq){
			if(ttype==Tok!"const"){
				nextToken();
				isConst=true;
			}else if(ttype==Tok!"moved"){
				nextToken();
				isConst=false;
			}
		}
		auto i=parseIdentifier();
		Expression t=null;
		if(ttype==Tok!":"){
			nextToken();
			t=parseType();
		}else if(isCStyleParameter()) t=parseCStyleParameterType(i); // e.g., `int x` from C
		skipDefaultValue(i); // e.g., `n=3` from Python
		return res=New!Parameter(isConst,i,t);
	}

	static void liftParameters(ref Expression[] params,Location loc)in{
		assert(params.all!(p=>!!cast(Parameter)p)); // TODO: make this unnecessary
	}do{
		if(!params.length){
			enum bool isConst=true;
			import ast.semantic_:freshName; // TODO: rmeove dependency
			auto id=new Identifier(freshName());
			id.loc=loc;
			auto ty=new TupleTy([]);
			ty.loc=loc;
			auto param=New!Parameter(isConst,id,ty);
			param.loc=loc;
			params=[param];
		}else{
			foreach(p;cast(Parameter[])params)
				p.isConst_=true;
		}
	}


	Q!(Expression[],bool) parseArgumentList(bool nonempty=false, Entry=AssignExp, T...)(TokenType delim, T args)if(!is(Entry==Parameter)&&!is(Entry==DatParameter)){
		return parseArgumentList!(nonempty,Entry,T)(false,delim,args);
	}
	Q!(Expression[],bool) parseArgumentList(bool nonempty=false, Entry=Parameter, T...)(bool constDefault,TokenType delim, T args){
		auto e=appender!(Expression[])();
		foreach(x;args) e.put(x); // static foreach
		bool trailingComma=false;
		static if(args.length){if(ttype==Tok!","){ nextToken(); trailingComma=true; }else return q(e.data,trailingComma); }
		static if(!nonempty) if(ttype==delim) return q(e.data,trailingComma);
		do{
			trailingComma=false;
			static if(is(Entry==Parameter)){
				auto e1=parseParameter(constDefault);
			}else static if(is(Entry==DatParameter)){
				auto e1=parseDatParameter(constDefault);
			}else{
				mixin(doParse!(Entry,"e1"));
			}
			e.put(e1);
			if(ttype==Tok!","){ nextToken(); trailingComma=true; }
			else break;
		}while(ttype!=delim && ttype!=Tok!"EOF");
		return q(e.data,trailingComma);
	}

	Expression parseParenthesized(string parens="()")()in{assert(ttype==Tok!(parens[0..1]));}do{
		mixin(SetLoc!Expression);
		nextToken();
		if(ttype==Tok!(parens[1..2])){
			nextToken();
			return res=New!TupleExp(Expression[].init);
		}else{
			res=parseExpression(rbp!(Tok!","));
			return res=parseParenthesized2!parens(res);
		}
	}

	Expression parseParenthesized2(string parens)(Expression res){
		if(ttype==Tok!","){
			auto tpl=[res];
			while(ttype==Tok!","){
				nextToken();
				if(ttype==Tok!(parens[1..2])) break;
				tpl~=parseExpression(rbp!(Tok!","));
			}
			expect(Tok!(parens[1..2]));
			res=New!TupleExp(tpl);
		}else{
			expect(Tok!(parens[1..2]));
			res.brackets++;
		}
		return res;
	}

	bool isLambdaSyntax(){
		auto state=saveState();
		bool allowDot=false,checkParams=true;
		if(util.among(ttype,Tok!"lambda",Tok!"λ")){
			allowDot=true;
			checkParams=false; // explicit lambda keyword: commit to lambda
			nextToken();
		}
		if(!util.among(ttype,Tok!"(",Tok!"[")){
			restoreState(state);
			return false;
		}
		bool sawComprehension=false,validParams=true;
		do{
			nextToken();
			int pnest=0,cnest=0,bnest=0;
			int phase=0; // 0: element start, 1: after const/moved, 2: after name, 3: in type annotation
			loop: for(;;nextToken()){
				if(!pnest&&!cnest&&!bnest){
					switch(ttype){
						case Tok!")": case Tok!"}": case Tok!"]": case Tok!"EOF":
							break loop;
						case Tok!",":
							phase=0;
							continue;
						case Tok!"(": pnest++; goto checkContent;
						case Tok!"{": cnest++; goto checkContent;
						case Tok!"[": bnest++; goto checkContent;
						case Tok!"for": sawComprehension=true; goto checkContent;
						default: goto checkContent;
						checkContent:
							switch(phase){
								case 0:
									static if(language==silq)
									if(util.among(ttype,Tok!"const",Tok!"moved")){ phase=1; continue; }
									if(util.among(ttype,Tok!"i",Tok!"_",Tok!"λ")){ phase=2; continue; }
									validParams=false; break loop;
								case 1:
									if(util.among(ttype,Tok!"i",Tok!"_",Tok!"λ")){ phase=2; continue; }
									validParams=false; break loop;
								case 2:
									if(ttype==Tok!":"){ phase=3; continue; }
									validParams=false; break loop;
								default: continue; // in type annotation
							}
					}
				}else{
					switch(ttype){
						case Tok!"(": pnest++; continue;
						case Tok!"{": cnest++; continue;
						case Tok!"[": bnest++; continue;
						case Tok!")": if(pnest-->0) continue; break loop;
						case Tok!"}": if(cnest-->0) continue; break loop;
						case Tok!"]": if(bnest-->0) continue; break loop;
						case Tok!"EOF": break loop;
						default: continue;
					}
				}
			}
			if(!validParams) break;
			nextToken();
		}while(util.among(ttype,Tok!"(",Tok!"["));
		auto peektt=ttype;
		restoreState(state);
		if(checkParams&&!validParams) return false;
		if(sawComprehension) return false;
		if(!allowDot&&peektt==Tok!".") return false;
		switch(peektt){
			case Tok!"{",Tok!"⇒",Tok!"↦",Tok!"=>",Tok!".":
			static if(language==silq) case Tok!"wild",Tok!"lifted",Tok!"qfree",Tok!"mfree":{}
			static if(language==psi) case Tok!"pure":{}
				return true;
			default: return false;
		}
	}

	// Operator precedence expression parser
	// null denotation
	Expression nud(bool allowLambda){
		mixin(SetLoc!Expression);
		Token t; // DMD 2.072.1: hoisted to satisfy buggy deprecation code
		switch(ttype){
			case Tok!"i":
				if(isPrefixNot()) return res=parsePrefixNot(); // e.g., `not a` from Python
				return parseIdentifier();
			case Tok!"++",Tok!"--":
				if(isPrefixIncrement()) return res=parsePrefixIncrement(); // e.g., `++x` from C
				goto default;
			case Tok!"*",Tok!"⊥",Tok!"⊤":{
				res=New!Identifier(TokenTypeToString(ttype));
				nextToken();
				return res;
			}
			case Tok!"?": nextToken(); return res=New!PlaceholderExp(parseIdentifier());
			case Tok!"_": nextToken(); return res=New!WildcardExp();
			case Tok!"``", Tok!"``c", Tok!"``w", Tok!"``d": // adjacent string tokens get concatenated
				t=tok;
				for(nextToken();;nextToken()){
					if(ttype==t.type||ttype==Tok!"``"){}
					else if(t.type==Tok!"``" && Tok!"``c"<=ttype && ttype<=Tok!"``d") t.type=ttype; // EXTENSION
					else break;
					t.str~=tok.str; // TODO: make more efficient than simple append
				}
				mixin(rule!(LiteralExp,Existing,"t"));
			mixin(getTTCases(literals,["``","``c","``w","``d","true","false"])); {res=New!LiteralExp(tok); nextToken(); return res;}
			case Tok!"assert": return parseAssert();
			case Tok!"forget": return parseForget();
			case Tok!"typeof": return parseTypeof();
			case Tok!"true":{
				nextToken();
				auto tok=Token(Tok!"0");
				tok.str="1";
				res=New!LiteralExp(tok);
				res.type=Bool(true);
				return res;
			}
			case Tok!"false":{
				nextToken();
				auto tok=Token(Tok!"0");
				tok.str="0";
				res=New!LiteralExp(tok);
				res.type=Bool(true);
				return res;
			}
			static if(language==silq){ // TODO: add support in PSI as well?
				case Tok!"lambda":
					return parseLambdaExp();
				case Tok!"λ":
					if(isLambdaSyntax())
						return parseLambdaExp();
					nextToken();
					return res=New!Identifier("λ");
			}
			case Tok!"let":
				return parseLetExp();
			case Tok!"(",Tok!"[":
				if(allowLambda&&isLambdaSyntax())
					return parseLambdaExp();
				if(ttype==Tok!"("){
					return res=parseParenthesized();
				}else{
					assert(ttype==Tok!"[");
					nextToken();
					if(ttype!=Tok!"]"){
						auto ae=parseExpression(rbp!(Tok!","));
						if(ttype==Tok!"for"){
							auto fe=parseForNoBody();
							int clauses=0;
							fe.bdy=parseComprehensionClauses(ae,clauses);
							res=New!VectorForExp(fe,clauses);
						}else if(isMisplacedFilter()){
							res=parseMisplacedFilter(ae);
						}else{
							res=New!VectorExp(parseArgumentList(Tok!"]",ae)[0]);
						}
					}else res=New!VectorExp((Expression[]).init);
					expect(Tok!"]");
					return res;
				}
			case Tok!"Π", Tok!"Pi":
				nextToken();
				Expression parseProduct(){
					bool isSquare=false;
					auto paramLoc=tok.loc;
					if(ttype==Tok!"[") isSquare=true;
					expect(isSquare?Tok!"[":Tok!"(");
					auto params=parseArgumentList!(false,Parameter)(isSquare,isSquare?Tok!"]":Tok!")");
					expect(isSquare?Tok!"]":Tok!")");
					paramLoc=paramLoc.to(ptok.loc);
					Expression cod;
					auto captureAnnotation=CaptureAnnotation.none;
					void parseCaptureAnnotation(){
						if(isCaptureAnnotation(ttype)&&captureAnnotation==CaptureAnnotation.none){
							switch(ttype){
								case Tok!"const": captureAnnotation=CaptureAnnotation.const_; break;
								case Tok!"moved": captureAnnotation=CaptureAnnotation.moved; break;
								case Tok!"once": captureAnnotation=CaptureAnnotation.once; break;
								case Tok!"spent": captureAnnotation=CaptureAnnotation.spent; break;
								default: assert(0);
							}
							nextToken();
						}
					}
					auto annotation=Annotation.none;
					bool isLifted=false;
					if(ttype!=Tok!"["&&ttype!=Tok!"("){
						parseCaptureAnnotation();
						static if(language==silq){
							if(ttype==Tok!"lifted"||ttype==Tok!"qfree"){
								isLifted=ttype==Tok!"lifted";
								nextToken();
								annotation=Annotation.qfree;
							}else if(ttype==Tok!"mfree"){
								nextToken();
								annotation=Annotation.mfree;
							}else if(ttype==Tok!"wild"){
								nextToken();
								annotation=Annotation.none;
							}
							if(isLifted) liftParameters(params[0],paramLoc);
						}else static if(language==psi){
							if(ttype==Tok!"pure"){
								nextToken();
								annotation=Annotation.pure_;
							}
						}
						parseCaptureAnnotation();
						expect(Tok!".");
						cod = parseType();
					}else cod=parseProduct();
					auto isTuple=params[1]||params[0].length!=1;
					if(!captureAnnotation) captureAnnotation=CaptureAnnotation.const_;
					return res=New!ProductTy(cast(Parameter[])params[0],cod,isSquare,isTuple,captureAnnotation,annotation,false);
				}
				return parseProduct();
			case Tok!"∏",Tok!"cprod":
				nextToken();
				return res=New!VariadicTy(parseExpression(nbp,false), false);
			case Tok!"⋃",Tok!"Un":{ // (dependent union type `⋃[x:τ]. ρ`, also with several binders, `⋃[x:τ][y:σ]. ρ` or `⋃[x:τ,y:σ]. ρ`)
				auto ubegin=tok.loc;
				nextToken();
				Parameter[] binders;
				do{
					expect(Tok!"[");
					auto bparams=parseArgumentList!(false,Parameter)(true,Tok!"]");
					expect(Tok!"]");
					binders~=cast(Parameter[])bparams[0];
				}while(ttype==Tok!"[");
				expect(Tok!".");
				Expression ucod=parseType();
				foreach_reverse(b;binders){
					ucod=new UnionTy(b,ucod);
					ucod.loc=ubegin.to(ptok.loc);
				}
				return res=ucod;
			}
			case Tok!"+":
				nextToken();
				return res=New!(UnaryExp!(Tok!"+"))(parseExpression(nbp,false));
			case Tok!"-":
				nextToken();
				return res=New!(UnaryExp!(Tok!"-"))(parseExpression(nbp,false));
			case Tok!"!",Tok!"¬":
			static if(language==silq) case Tok!"classical":{} // TODO: distinguish from ! when used within an expression
				nextToken();
				return res=New!(UnaryExp!(Tok!"¬"))(parseExpression(nbp,false));
			case Tok!"~":
				nextToken();
				return res=New!(UnaryExp!(Tok!"~"))(parseExpression(nbp,false));
			static if(language==silq){
				case Tok!"const":
					nextToken();
					return res=New!(UnaryExp!(Tok!"const"))(parseExpression(nbp));
				case Tok!"moved":
					nextToken();
					return res=New!(UnaryExp!(Tok!"moved"))(parseExpression(nbp));
			}
			case Tok!"__error": mixin(rule!(ErrorExp,"_"));
			//case Tok!"[": mixin(rule!(ArrayLiteralExp,"_","OPT",ArgumentList,"]"));
			//case Tok!"assert": mixin(rule!(AssertExp,"_","(",ArgumentList,")"));
			default: throw new PEE("invalid unary operator \""~tok.toString()~"\"");
		}
	}

	LambdaExp parseLambdaExp(bool semicolon=false)(){
		mixin(SetLoc!LambdaExp);
		static if(language==silq) if(util.among(ttype,Tok!"lambda",Tok!"λ")) nextToken(); // TODO: add support in PSI as well?
		return res=New!LambdaExp(parseFunctionDef!(true,semicolon));
	}

	LetExp parseLetExp(){
		mixin(SetLoc!LetExp);
		expect(Tok!"let");
		CompoundExp s;
		if(ttype!=Tok!"{"){
			auto se=parseExpression();
			s=new CompoundExp([se]);
			s.loc=se.loc;
		}else s=parseCompoundExp();
		expect(Tok!"in");
		auto e=parseExpression(lbp!(Tok!":="));
		return res=New!LetExp(s,e);
	}

	// left denotation
	Expression led(Expression left,bool statement=false){
		Expression res=null;
		//Location loc=tok.loc;
		//scope(success) if(res) res.loc=loc;
		Location loc=left.loc;
		scope(success) if(res) res.loc=loc.to(ptok.loc);
		switch(ttype){
			//case Tok!"i": return New!CallExp(New!BinaryExp!(Tok!".")(left,New!Identifier(self.name)),parseExpression(45));// infix
			//case Tok!"?": mixin(rule!(TernaryExp,"_",Existing,"left",Expression,":",OrOrExp));
			case Tok!"[":
				auto iloc=tok.loc;
				nextToken();
				if(isPythonSlice()) return res=parsePythonSlice(left,iloc); // e.g., `x[:3]`
				if(ttype==Tok!"]"){
					iloc=iloc.to(tok.loc);
					auto empty=New!TupleExp(Expression[].init);
					empty.loc=iloc;
					nextToken();
					scope(success) (cast(IndexExp)res).isArraySyntax=true;
					mixin(rule!(IndexExp,Existing,q{left,empty}));
				}
				if(ttype==Tok!"..") return res=parseOpenSlice(left,iloc,null); // e.g., `x[..2]`
				auto l=parseExpression(rbp!(Tok!","));
				if(ttype==Tok!".."){
					if(peek().type==Tok!"]") return res=parseOpenSlice(left,iloc,l); // e.g., `x[1..]`
					nextToken();
					auto r=parseExpression();
					expect(Tok!"]");
					return res=new SliceExp(left,l,r);
				}
				auto tpl=parseParenthesized2!"[]"(l);
				iloc=iloc.to(ptok.loc);
				tpl.loc=iloc;
				res=New!IndexExp(left,tpl);
				return res;
			case Tok!"(":
				auto a=parseParenthesized();
				if(a.brackets) a.brackets--;
				mixin(rule!(CallExp,Existing,"left,a,false,false"));
			case Tok!".":
				auto r=left;
				while(ttype==Tok!"."){
					nextToken();
					auto f=parseIdentifier();
					r=new FieldExp(r,f);
					r.loc=loc.to(ptok.loc);
				}
				return r;
			case Tok!":",Tok!"as",Tok!"coerce",Tok!"pun":{
				TypeAnnotationType type;
				switch(ttype){
					case Tok!":": type=TypeAnnotationType.annotation; break;
					case Tok!"as": type=TypeAnnotationType.conversion; break;
					case Tok!"coerce": type=TypeAnnotationType.coercion; break;
					case Tok!"pun": type=TypeAnnotationType.punning; break;
					default: assert(0);
				}
				nextToken();
				auto t=parseType(statement);
				res=New!TypeAnnotationExp(left,t,type);
				return res;
			}mixin({string r;
				foreach(x;binaryOps)
					if(!util.among(x,"=>",".","!","classical","const","moved","once","spent","?",":","as","coerce","pun","*","=","==","<=","!<=",">=","!>=","!=","*=","/=","div=","&=","⊕=","|=","-=","sub=","+=","<<=",">>=",">>>=","*=","·=","%=","^=","&&=","||=","~=","&=","∧=","⊻=","|=","∨=")){
						r~=mixin(X!q{case Tok!"@(x)":
							nextToken();
							static if("@(x)"=="->"||"@(x)"=="→"){
								auto annotation=Annotation.none;
								bool isLifted=false;
								static if(language==silq){
									if(ttype==Tok!"lifted"||ttype==Tok!"qfree"){
										isLifted=ttype==Tok!"lifted";
										nextToken();
										annotation=Annotation.qfree;
									}else if(ttype==Tok!"mfree"){
										nextToken();
										annotation=Annotation.mfree;
									}else if(ttype==Tok!"wild"){
										nextToken();
										annotation=Annotation.none;
									}
								}else static if(language==psi){
									if(ttype==Tok!"pure"){
										nextToken();
										annotation=Annotation.pure_;
									}
								}
							}
							auto right=parseExpression(rbp!(Tok!"@(x)"),"@(x)"=="←"||"@(x)"==":=",statement&&"@(x)"==",");
							static if("@(x)"=="->")
								alias BE=BinaryExp!(Tok!"→");
							else alias BE=BinaryExp!(Tok!"@(x)");
							static if(is(typeof(annotation))) return New!BE(left,right,CaptureAnnotation.const_,annotation,isLifted);
							else return res=New!BE(left,right);
						});
					}
				return r;
			}());
			static foreach(x;["/=","div=","&=","⊕=","|=","-=","sub=","+=","<<=",">>=",">>>=","%=","^=","&&=","||=","∧=","∨=","⊻=","~="])
				case Tok!x: goto case Tok!(x[0..$-1]~"←");
			case Tok!"=":
				if(statement) goto case Tok!"←";
				goto case;
			case Tok!"==":
				nextToken();
				auto right=parseExpression(rbp!(Tok!"=="),false);
				return res=New!(BinaryExp!(Tok!"="))(left,right);
			case Tok!"*":
				if(isPythonPower()) return res=parsePythonPower(left); // e.g., `2**3`
				goto case Tok!"·";
			case Tok!"?":
				if(isTernary()) return res=parseTernary(left); // e.g., `c ? a : b` from C
				goto default;
			case Tok!"*=",Tok!"·=": goto case Tok!"·←";
			case Tok!"<=": goto case Tok!"≤";
			case Tok!"!<=": goto case Tok!"!≤";
			case Tok!">=": goto case Tok!"≥";
			case Tok!"!>=": goto case Tok!"!≥";
			case Tok!"!=": goto case Tok!"≠";
			static if(language==silq){
				case Tok!"!",Tok!"classical":
					auto next=peek.type;
					auto nnext=peek(2).type;
					if(isArrow(next)||isCaptureAnnotation(next)&&isArrow(nnext)){
						nextToken();
						return res=New!(UnaryExp!(Tok!"¬"))(led(left,statement));
					}else goto default;
			}
			case Tok!"const",Tok!"moved",Tok!"once",Tok!"spent":
				auto pttype=ttype;
				auto next=peek.type;
				BinaryExp!(Tok!"→") arrow=null;
				static if(language==silq){
					auto nnext=peek(2).type;
					if(next==Tok!"!"||next==Tok!"classical"){
						if(isArrow(nnext)){
							nextToken();
							res=led(left,statement);
							auto classical=cast(UnaryExp!(Tok!"¬"))res;
							assert(!!classical);
							arrow=cast(BinaryExp!(Tok!"→"))classical.e;
						}
					}
				}
				if(!arrow){
					if(isArrow(next)){
						nextToken();
						res=led(left,statement);
						arrow=cast(BinaryExp!(Tok!"→"))res;
					}else goto default;
				}
				assert(!!arrow);
				switch(pttype){
					case Tok!"const": arrow.captureAnnotation=CaptureAnnotation.const_; break;
					case Tok!"moved": arrow.captureAnnotation=CaptureAnnotation.moved; break;
					case Tok!"once": arrow.captureAnnotation=CaptureAnnotation.once; break;
					case Tok!"spent": arrow.captureAnnotation=CaptureAnnotation.spent; break;
					default: assert(0);
				}
				return res;
			case Tok!"i":
				switch(tok.str){
					static foreach(t;binaryOpIds){
						case t[0]:
							auto id=tok;
							nextToken();
							if((ttype==Tok!"←"||ttype==Tok!"=") && id.loc.rep.ptr+id.loc.rep.length==tok.loc.rep.ptr){
								nextToken();
								auto right=parseExpression(rbp!(Tok!(t[1]~"=")),false);
								return res=New!(BinaryExp!(Tok!(t[1]~"←")))(left,right);
							}else{
								auto right=parseExpression(rbp!(Tok!(t[1])),false);
								return res=New!(BinaryExp!(Tok!(t[1])))(left,right);
							}
					}
					case "x":
						nextToken();
						auto right=parseExpression(rbp!(Tok!"×"),false);
						return res=New!(BinaryExp!(Tok!"×"))(left,right);
					default: break;
				}
				goto default;
			//pragma(msg,TokenTypeToString(cast(TokenType)61));
			mixin({string r;
				foreach(x;postfixOps)
					if(x!="(" && x!="[")
						r~=mixin(X!q{case Tok!"@(x)":nextToken();return res=New!(PostfixExp!(Tok!"@(x)"))(left);});
				return r;
			}());
			default:
				auto str="invalid binary operator \""~tok.toString()~"\"";
				nextToken();
				throw new PEE(str);
		}
	}
	Expression parseExpression(int rbp = 0,bool allowLambda=true,bool statement=false){
		switch(ttype){
			case Tok!"def": return parseFunctionDef();
			case Tok!"dat": return parseDatDecl();
			case Tok!"import": return parseImport();
			case Tok!"return": return parseReturn();
			case Tok!"if": return parseIte();
			static if(language==silq) case Tok!"with": return parseWith();
			case Tok!"repeat": return parseRepeat();
			case Tok!"for": return parseFor();
			case Tok!"while": return parseWhile();
			static if(language==silq) case Tok!"do": return parseDoWhile();
			static if(language==psi) case Tok!"observe": return parseObserve();
			static if(language==psi) case Tok!"cobserve": return parseCObserve();
			default: break;
		}
		Expression left;
		try left = nud(allowLambda);catch(PEE err) return missingExpression();
		return parseExpression2(left, rbp, statement);
	}
	auto parseType(bool statement=false){ return parseExpression(rbp!(Tok!":"),false,statement); }
	Expression parseExpression2(Expression left, int rbp = 0, bool statement=false){ // left is already known
		int clbp(){
			if(ttype==Tok!"i"){
				switch(tok.str){
					static foreach(t;binaryOpIds){
						case t[0]:
							return arrLbp[util.among(peek().type,Tok!"←",Tok!"=")?Tok!(t[1]~"←"):Tok!(t[1])];
					}
					case "x": return arrLbp[Tok!"×"];
					default: break;
				}
			}
			if(statement && ttype==Tok!"=")
				return arrLbp[Tok!"←"];
			return arrLbp[ttype];
		}
		while(rbp < clbp())
		loop: try left = led(left,statement); catch(PEE err){error(err.msg);}
		if(clbp() == -2 && rbp<lbp!(Tok!"==")){
			try left = led(left,statement); catch(PEE err){error(err.msg);}
			if(rbp<clbp()) goto loop;
		}
		if(isPythonConditional()) left=parsePythonConditional(left); // e.g., `a if c else b`
		return left;
	}
	void parseExpected(ReturnExp r){
		if(ttype==Tok!"expected"){
			r.expected=tok.str;
			nextToken();
		}
	}
	T parseCompoundExp(T=CompoundExp)(){
		mixin(SetLoc!T);
		expect(Tok!"{");
		auto s=appender!(Expression[])();
		while(ttype!=Tok!"}" && ttype!=Tok!"EOF"){
			auto e=tryParseForeignStatement(); // e.g., `var x = 3;`
			if(!e) e=parseExpression(0,true,true);
			putStatement(s,e);
			if(!e.isCompound()&&ttype!=Tok!"}"||ttype==Tok!";")
			   expect(Tok!";");
			if(auto r=cast(ReturnExp)e) parseExpected(r);
		}
		expect(Tok!"}");
		return res=New!T(s.data);
	}
	FunctionDef parseFunctionDef(bool lambda=false,bool semicolon=!lambda)(bool expectDef=true){
		mixin(SetLoc!FunctionDef);
		static if(!lambda){
			if(expectDef) expect(Tok!"def"); // (not for `fn f(x){ … }`, see `tryParseForeignStatement`)
			auto name=parseIdentifier();
			skipAngleBracketParameters(name); // e.g., `def f<T>(x: T)` from C++ or Rust
		}else Identifier name=null; // TODO
		bool isSquare=false;
		auto paramLoc=tok.loc;
		if(ttype==Tok!"[") isSquare=true;
		expect(isSquare?Tok!"[":Tok!"(");
		auto constDefault=isSquare;
		auto params=parseArgumentList!(false,Parameter)(constDefault,isSquare?Tok!"]":Tok!")");
		expect(isSquare?Tok!"]":Tok!")");
		paramLoc=paramLoc.to(ptok.loc);
		auto annotation=Annotation.none;
		bool inferAnnotation=true;
		Location annotationLoc;
		bool isLifted=false;
		MapSX!(Id,Expression) attributes;
		while(ttype==Tok!"@"){
			import std.stdio: stderr;
			if(tok.name.length) {
				attributes[Id.intern(tok.name)] = LiteralExp.makeBoolean(true);
				nextToken();
				continue;
			}
			nextToken();
			expect(Tok!"[");
			foreach(attr; parseArgumentList(Tok!"]")[0]) {
				if(auto id = cast(Identifier)attr) {
					attributes[id.id] = LiteralExp.makeBoolean(true);
					continue;
				}
				if(auto ae = cast(EqExp)attr) {
					auto id = cast(Identifier)ae.e1;
					if(!id) error("invalid attribute name", ae.e1.loc);
					attributes[id.id] = ae.e2;
					continue;
				}
				error("invalid attribute", attr.loc);
			}
			expect(Tok!"]");
		}
		static if(language==silq){
			if(ttype==Tok!"lifted"||ttype==Tok!"qfree"){
				isLifted=ttype==Tok!"lifted";
				annotationLoc=tok.loc;
				nextToken();
				annotation=Annotation.qfree;
				inferAnnotation=false;
			}else if(ttype==Tok!"mfree"){
				annotationLoc=tok.loc;
				nextToken();
				annotation=Annotation.mfree;
				inferAnnotation=false;
			}else if(ttype==Tok!"wild"){
				annotationLoc=tok.loc;
				nextToken();
				annotation=Annotation.none;
				inferAnnotation=false;
			}
			if(isLifted) liftParameters(params[0],paramLoc);
		}else static if(language==psi){
			if(ttype==Tok!"pure"){
				annotationLoc=tok.loc;
				nextToken();
				annotation=Annotation.pure_;
				inferAnnotation=false;
			}
		}
		Expression ret=null;
		static if(!lambda) skipPythonFunctionBodyColon(name,paramLoc); // e.g., `def f(x):`
		if(ttype==Tok!":"){
			nextToken();
			ret=parseType();
		}
		static if(!lambda) skipArrowReturnType(params[0]); // e.g., `def f(x) -> 𝔹`
		CompoundExp body_;
		if(ttype==Tok!";"){
			nextToken();
			body_=null;
			inferAnnotation=false;
		}else if(util.among(ttype,Tok!"⇒",Tok!"↦",Tok!"=>",Tok!"(",Tok!"[")||lambda&&ttype==Tok!"."&&peek.type!=Tok!"{"){
			Expression e;
			if(ttype==Tok!"("||ttype==Tok!"["){
				if(annotation==Annotation.none){
					annotation=pure_;
					inferAnnotation=false;
				}
				attributes[Id.s!"artificial"] = null;
				e=parseLambdaExp!semicolon();
			}else{
				nextToken();
				e=parseExpression(rbp!(Tok!(",")));
				static if(semicolon) expect(Tok!";");
			}
			auto r=New!ReturnExp(e);
			r.loc=e.loc;
			static if(!lambda) parseExpected(r);
			body_= New!CompoundExp([cast(Expression)r]);
			body_.loc=e.loc;
		}else{
			if(lambda&&ttype==Tok!".") nextToken();
			body_=parseCompoundExp();
		}
		res=New!FunctionDef(name,cast(Parameter[])params[0],params[1]||params[0].length!=1,ret,body_);
		res.isSquare=isSquare;
		if(inferAnnotation) annotation=pure_;
		res.annotation=annotation;
		res.inferAnnotation=inferAnnotation;
		res.annotationLoc=annotationLoc;
		res.attributes=attributes;
		return res;
	}
	DatParameter parseDatParameter(bool constDefault){
		mixin(SetLoc!DatParameter);
		auto variance=Variance.invariant_;
		if(ttype==Tok!"+"){
			nextToken();
			variance=Variance.covariant;
		}else if(ttype==Tok!"-"){
			nextToken();
			variance=Variance.contravariant;
		}
		auto i=parseIdentifier();
		Expression t=null;
		if(ttype==Tok!":"){
			nextToken();
			t=parseType();
		}
		return res=New!DatParameter(variance,i,t);
	}
	DatDecl parseDatDecl(){
		mixin(SetLoc!DatDecl);
		expect(Tok!"dat");
		auto name=parseIdentifier();
		Q!(Expression[],bool) params;
		bool hasParams=false;
		if(ttype==Tok!"["){
			nextToken();
			hasParams=true;
			enum isSquare=true;
			params=parseArgumentList!(false,DatParameter)(isSquare,Tok!"]");
			expect(Tok!"]");
		}
		bool isQuantum=false;
		static if(language==silq){
			if(ttype==Tok!"quantum"){
				nextToken();
				isQuantum=true;
			}
		}
		auto body_=parseCompoundExp!CompoundDecl();
		return res=New!DatDecl(name,hasParams,cast(DatParameter[])params[0],params[1]||params[0].length!=1,isQuantum,body_);
	}
	ImportExp parseImport(){
		mixin(SetLoc!ImportExp);
		expect(Tok!"import");
		Expression parsePath(){
			Expression path=parseIdentifier();
			while(ttype==Tok!"."){
				nextToken();
				auto next=parseIdentifier();
				path=new BinaryExp!(Tok!("."))(path,next);
				path.loc=path.loc.to(next.loc);
			}
			return path;
		}
		Expression[] paths=[parsePath()];
		while(ttype==Tok!","){
			nextToken();
			if(ttype==Tok!";") break;
			paths~=parsePath();
		}
		return res=New!ImportExp(paths);
	}
	ReturnExp parseReturn(){
		mixin(SetLoc!ReturnExp);
		expect(Tok!"return");
		Expression exp;
		if(ttype==Tok!";"||ttype==Tok!"}"||ttype==Tok!")"||ttype==Tok!"]"){
			exp=New!TupleExp(Expression[].init);
			exp.loc=ptok.loc;
		}else exp=parseExpression();
		return res=New!ReturnExp(exp);
	}
	Expression parseCondition(bool optionalBlock=false){ // (with `optionalBlock`, the condition is followed by either `;` or a block)
		mixin(SetLoc!Expression);
		if(ttype==Tok!"("||ttype==Tok!"["){
			auto state=saveState();
			while(ttype==Tok!"("||ttype==Tok!"["){
				nextToken();
				skipToUnmatched();
				nextToken();
			}
			if(ttype==Tok!"{"){
				nextToken();
				skipToUnmatched();
				nextToken();
				bool called=false;
				while(ttype==Tok!"("||ttype==Tok!"["){
					called=true;
					nextToken();
					skipToUnmatched();
					nextToken();
				}
				if(ttype!=Tok!"{"&&!(optionalBlock&&called&&ttype==Tok!";")){ // (e.g., `while (x){ … }(y);` calls a lambda)
					restoreState(state);
					return parseExpression(0,false);
				}
			}
			restoreState(state);
		}
		return parseExpression();
	}
	static if(language==silq){
		CompoundExp arithmeticBranch=null; // (the branch that the last conditional on the arithmetic selection selected, see `evalArithmeticCondition`: its statements replace the conditional in the enclosing block, see `putStatement`)
		Expression selectArithmetic(IteExp ite,bool isExpression){
			ℤ value;
			bool mentions=false;
			if(!evalArithmeticCondition(ite.cond,value,mentions)||!mentions) return ite;
			auto branch=value!=0?ite.then:ite.othw;
			if(isExpression) return branch.s[0];
			if(!branch){
				branch=New!CompoundExp((Expression[]).init);
				branch.loc=ite.cond.loc;
			}
			return arithmeticBranch=branch;
		}
	}
	void putStatement(ref Appender!(Expression[]) s,Expression e){
		static if(language==silq) if(e&&e is arithmeticBranch){
			arithmeticBranch=null;
			foreach(x;(cast(CompoundExp)e).s) s.put(x);
			return;
		}
		s.put(e);
	}
	CompoundExp elseBranch(Expression o){ // (of `else if`)
		static if(language==silq) if(o&&o is arithmeticBranch){
			arithmeticBranch=null;
			return cast(CompoundExp)o;
		}
		auto r=New!CompoundExp([o]);
		r.loc=o.loc;
		return r;
	}
	Expression parseIte(bool foreignKeyword=false){
		mixin(SetLoc!IteExp);
		if(foreignKeyword) nextToken(); // (e.g., `elif`, see `parseElif`)
		else expect(Tok!"if");
		auto cond=isPythonBlockHeader()?parsePythonBlockHeader("if"):parseCondition(); // e.g., `if c:`
		CompoundExp then,othw=null;
		bool isExpression=false;
		if(ttype==Tok!"then"){
			isExpression=true;
			nextToken();
			auto thenExp = parseExpression();
			expect(Tok!"else");
			auto othwExp = parseExpression(rbp!(Tok!","));
			then=New!CompoundExp([thenExp]);
			then.loc=thenExp.loc;
			othw=New!CompoundExp([othwExp]);
			othw.loc=othwExp.loc;
		}else{
			then=parseCompoundExp();
			if(ttype == Tok!"else"){
				nextToken();
				skipPythonElseColon(); // e.g., `else:`
				if(ttype==Tok!"if") othw=elseBranch(parseIte());
				else othw=parseCompoundExp();
			}else if(isElif()) othw=parseElif(); // e.g., `elif c { … }` from Python
		}
		res=New!IteExp(cond,then,othw);
		static if(language==silq) return selectArithmetic(res,isExpression);
		else return res;
	}
	static if(language==silq) WithExp parseWith(){
		mixin(SetLoc!WithExp);
		expect(Tok!"with");
		CompoundExp trans;
		if(ttype!=Tok!"{"){
			auto transExp=parseCondition();
			trans=New!CompoundExp([transExp]);
			trans.loc=transExp.loc;
		}else{
			trans=parseCompoundExp();
		}
		CompoundExp bdy=null;
		if(ttype==Tok!"do"){
			nextToken();
			if(ttype!=Tok!"{"){
				auto bdyExp = parseExpression();
				bdy=New!CompoundExp([bdyExp]);
				bdy.loc=bdyExp.loc;
			}
		}else if(ptok.type==Tok!"}"){
			expect(Tok!"do");
		}
		if(!bdy) bdy=parseCompoundExp();
		return res=New!WithExp(trans,bdy);
	}
	RepeatExp parseRepeat(){
		mixin(SetLoc!RepeatExp);
		expect(Tok!"repeat");
		auto num=parseCondition();
		auto bdy=parseCompoundExp();
		return res=New!RepeatExp(num,bdy);
	}
	static if(language==silq) DoWhileExp parseDoWhile(){
		mixin(SetLoc!DoWhileExp);
		expect(Tok!"do");
		auto bdy=parseCompoundExp();
		expect(Tok!"while");
		auto cond=parseCondition(true);
		CompoundExp reset=null;
		if(ttype==Tok!"{") reset=parseCompoundExp();
		return res=New!DoWhileExp(bdy,cond,reset);
	}
	WhileExp parseWhile(){
		mixin(SetLoc!WhileExp);
		expect(Tok!"while");
		auto num=isPythonBlockHeader()?parsePythonBlockHeader("while"):parseCondition(); // e.g., `while c:`
		auto bdy=parseCompoundExp();
		return res=New!WhileExp(num,bdy);
	}

	CompoundExp parseComprehensionClauses(Expression element,ref int clauses){ // (the further clauses of a vector comprehension, as nested statements around its element, see `VectorForExp.clauses`)
		Expression stm=element;
		if(ttype==Tok!"for"){
			clauses++;
			auto fe=parseForNoBody();
			fe.bdy=parseComprehensionClauses(element,clauses);
			stm=fe;
		}else if(ttype==Tok!"if"){
			clauses++;
			auto begin=tok.loc;
			nextToken();
			auto cond=parseExpression(rbp!(Tok!","));
			auto loc=begin.to(cond.loc);
			auto ite=New!IteExp(cond,parseComprehensionClauses(element,clauses),null);
			ite.filter=true;
			stm=ite;
			stm.loc=loc;
		}
		auto r=new CompoundExp([stm]);
		r.loc=stm.loc;
		return r;
	}
	ForExp parseForNoBody(){
		mixin(SetLoc!ForExp);
		auto pythonHeader=isPythonForHeader(); // e.g., `for i in range(n):`
		expect(Tok!"for");
		if(isCStyleFor()) return res=parseCStyleFor(begin); // e.g., `for(i:=0;i<n;i+=1)`
		auto pattern=parseExpression();
		Identifier var=null;
		if(auto id=cast(Identifier)pattern){
			var=id;
			pattern=null;
		}
		expect(Tok!"in");
		if(pythonHeader) return res=parsePythonForHeader(var,pattern);
		bool leftExclusive=false,rightExclusive=false;
		bool hasLeft=false;
		Expression first=null;
		bool isRange=false;
		if(util.among(tok.type,Tok!"(",Tok!"[")){
			auto save=saveState();
			for(int depth=0;;nextToken()){
				switch(ttype){
					case Tok!"(",Tok!"[",Tok!"{": depth++; break;
					case Tok!")",Tok!"]",Tok!"}": depth--; break;
					case Tok!"..": isRange=depth==1; break;
					default: break;
				}
				if(isRange||depth<=0||ttype==Tok!"EOF") break;
				if(depth==1&&util.among(ttype,Tok!",",Tok!"for")) break;
			}
			restoreState(save);
		}else{
			first=parseExpression();
			isRange=ttype==Tok!"..";
		}
		ForAggregate aggr;
		if(isRange){
			if(tok.type==Tok!"("){ hasLeft=true; leftExclusive=true; nextToken(); }
			else if(tok.type==Tok!"["){ hasLeft=true; nextToken(); }
			auto left=first?first:parseExpression();
			Expression step=null;
			expect(Tok!"..");
			auto right=parseExpression(0,false);
			if(ttype==Tok!".."){
				nextToken();
				step=right;
				right=parseExpression();
			}
			if(hasLeft){
				if(tok.type==Tok!")"){ rightExclusive=true; nextToken(); }
				else expect(Tok!"]");
			}else rightExclusive=true;
			if(leftExclusive == rightExclusive && !muteerr) handler.warning("deprecation: use half-open intervals", begin.to(tok.loc));
			aggr=ForAggregate(ForRange(leftExclusive,left,step,rightExclusive,right));
		}else{
			auto exp=first?first:util.among(tok.type,Tok!"(",Tok!"[")?parseCondition():parseExpression();
			aggr=ForAggregate(ForContainer(exp));
		}
		return res=New!ForExp(var,pattern,aggr,null);
	}

	ForExp parseFor(){
		mixin(SetLoc!ForExp);
		res=parseForNoBody();
		auto bdy=parseCompoundExp();
		res.bdy=bdy;
		return res;
	}
	AssertExp parseAssert(){
		mixin(SetLoc!AssertExp);
		expect(Tok!"assert");
		if(isUnparenthesizedAssert()) return res=parseUnparenthesizedAssert(); // e.g., `assert x == 1` from Python
		expect(Tok!"(");
		auto exp=parseExpression();
		expect(Tok!")");
		return res=New!AssertExp(exp);
	}
	static if(language==psi) ObserveExp parseObserve(){
		mixin(SetLoc!ObserveExp);
		expect(Tok!"observe");
		expect(Tok!"(");
		auto exp=parseExpression();
		expect(Tok!")");
		return res=New!ObserveExp(exp);
	}
	static if(language==psi) CObserveExp parseCObserve(){
		mixin(SetLoc!CObserveExp);
		expect(Tok!"cobserve");
		expect(Tok!"(");
		auto var=parseExpression(rbp!(Tok!","));
		expect(Tok!",");
		auto val=parseExpression(rbp!(Tok!","));
		expect(Tok!")");
		return res=New!CObserveExp(var,val);
	}
	ForgetExp parseForget(){
		mixin(SetLoc!ForgetExp);
		expect(Tok!"forget");
		Location varBegin=tok.loc;
		expect(Tok!"(");
		bool isExplicit=false;
		static if(language==silq){
			auto var=parseExpression(rbp!(Tok!"="));
			Expression val=null;
			if(ttype==Tok!"="){
				nextToken();
				val=parseExpression(rbp!(Tok!"←"));
				isExplicit=true;
			}
		}else{
			auto var=parseExpression(rbp!(Tok!","));
			Expression val=null;
		}
		if(!isExplicit&&ttype==Tok!","){
			auto tpl=[var];
			while(ttype==Tok!","){
				nextToken();
				if(ttype==Tok!")") break;
				tpl~=parseExpression(rbp!(Tok!","));
			}
			var=New!TupleExp(tpl);
			var.loc=varBegin.to(tok.loc);
		}
		expect(Tok!")");
		res=New!ForgetExp(var,val);
		res.written=true;
		return res;
	}
	TypeofExp parseTypeof(){
		mixin(SetLoc!TypeofExp);
		expect(Tok!"typeof");
		Location varBegin=tok.loc;
		if(ttype!=Tok!"(") expect(Tok!"(");
		auto e=parseExpression(rbp!(Tok!","),false);
		return res=New!TypeofExp(e);
	}
};

Expression parseExpression(Source source, ErrorHandler handler){
	return Parser(lex(source),handler).parseExpression();
}

CompoundExp parseCompoundExp(Source source, ErrorHandler handler){
	return Parser(lex(source),handler).parseCompoundExp();
}

Expression parseDeclaration(Source source,immutable(char)* begin,immutable(char)* end,int line){ // (the top-level expression that is the part `begin[0..end-begin]` of the code of `source`, see the constructor of `Lexer`; `null` if that part is not exactly one, e.g., a conditional on `__arithmetic`, see `arithmeticSelection`, or if it has errors, which are not reported: the caller parses the whole code instead)
	auto handler=new class ErrorHandler{};
	auto p=Parser(Lexer(source,begin,end,line),handler);
	auto e=p.tryParseForeignStatement();
	if(!e) e=p.parseExpression();
	static if(language==silq) if(e is p.arithmeticBranch) return null;
	if(!e.isCompound()) p.expect(Tok!";");
	return p.ttype==Tok!"EOF"&&!handler.nerrors?e:null;
}

static if(language==silq)
int arithmeticSelection(Source source,immutable(char)* begin,int line,out immutable(char)* block){ // (for the conditional at `begin`: 1 if the parser selects its first branch, see `Parser.selectArithmetic`, 0 if it selects the other one, -1 if it does not decide it; `block`: where the first branch starts)
	auto handler=new class ErrorHandler{};
	auto p=Parser(Lexer(source,begin,source.code.ptr+source.code.length,line),handler);
	p.expect(Tok!"if");
	auto cond=p.parseCondition();
	if(handler.nerrors||p.ttype!=Tok!"{") return -1;
	block=p.tok.loc.rep.ptr;
	ℤ value;
	bool mentions=false;
	if(!evalArithmeticCondition(cond,value,mentions)||!mentions) return -1;
	return value!=0;
}

Expression[] parseSource(Source source, ErrorHandler handler){
	auto p=Parser(lex(source),handler);
	auto s=appender!(Expression[])();
	while(p.ttype!=Tok!"EOF"){
		auto e=p.tryParseForeignStatement(); // e.g., `fn main(){ … }`
		if(!e) e=p.parseExpression();
		if(!e.isCompound()) p.expect(Tok!";");
		p.putStatement(s,e);
	}
	return s.data;
}
