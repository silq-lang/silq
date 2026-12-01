module astopt;
enum Language{
	psi,
	silq,
}
alias psi=Language.psi;
alias silq=Language.silq;
enum language=silq;

enum defaultExtension="slq";

string[] importPath;

immutable string[] preludePaths=["prelude.slq"];
immutable int preludeIndex=0;

enum operatorLowering=true;
immutable string operatorsPath= "__internal/operators.slq";

int inferenceLimit=30;

bool allowUnsafeCaptureConst=false;

bool dumpReverse=false;

bool removeLoops=false;
bool dumpLoops=false;

bool splitComponents=false;

// the implementations of the built-in arithmetic operators (`--arithmetic-default`, `--arithmetic-mbu`, `--arithmetic-no-mbu`)
// (the value of the built-in constant `__arithmetic`, which the library branches on; conditionals on it are decided by the parser)
enum Arithmetic{
	default_, // the original arithmetic
	mbu,      // the arithmetic library, with measurement-based uncomputation
	noMbu,    // the arithmetic library, with automatic or manual uncomputation in place of measurement-based uncomputation
}
Arithmetic arithmetic=Arithmetic.default_;
