"""Compile the kernel's reverse argument copy and check its unsigned index proofs."""
from compiler_cases import ROOT, encode, run_cases
from directory_names import declaration


def unwind_application():
    kernel = ROOT / "source/subsystems/compiler/math-kernel"
    source = (kernel / "whnf.omg").read_bytes()
    unwind = (b"use term.omg as tm;" + declaration(source, b"public data UnwindRes")
              + declaration(source, b"public machine unwind_app("))
    entry = b"""use {kernel}/unwind.omg; use {kernel}/term.omg;
        machine main()->u8 terminates? {
            let mutable terms:|term|::TermArena;
            terms.tag[1]=|term|::T_APPLY;terms.c0[1]=7;terms.c1[1]=11;
            terms.tag[2]=|term|::T_APPLY;terms.c0[2]=1;terms.c1[2]=22;
            let mutable args:[u32;32];
            let empty:|unwind|::UnwindRes=|unwind|::unwind_app(@terms,7,@mutable args);
            let two:|unwind|::UnwindRes=|unwind|::unwind_app(@terms,2,@mutable args);
            match empty.head==7 && empty.argc==0 && two.head==7 && two.argc==2 &&
                args[0]==11 && args[1]==22 {true->42,_->7}
        }"""
    return encode([("app", 0), ("kernel", 1)], [(0, 1, "kernel")],
                  [(0, entry), (1, unwind), (1, (kernel / "term.omg").read_bytes()),
                   (1, (kernel / "levels.omg").read_bytes())], 0, b"main",
                  paths=["main.omg", "unwind.omg", "term.omg", "levels.omg"])[0]


def reverse_index(condition, index):
    return (f"machine pick(i:u32,n:u32)->u32 requires {condition}{{{index}}}"
            "machine main()->u8{match pick(0,3)==2 {true->42,_->7}}")


def index_call(condition, selector="i", preparation=""):
    return ("machine read(t:@[u8;4],i:u32,n:u32,m:u32)->u8 requires " + condition +
            "{" + preparation + "t[" + selector + "]} machine main()->u8{"
            "let t:[u8;4]=[1,2,42,4];read(@t,2,3,3)}")


programs = [
    ("strict-extent", index_call("i<n,n<=4"), 42),
    ("inclusive-extent", index_call("i<=n,n<4"), 42),
    ("ceiling-listed-first", index_call("n<=4,i<n"), 42),
    ("kernel-unwind", unwind_application(), 42),
    ("reverse-index", reverse_index("i<n", "(n-1)-i"), 42),
]
refusals = [
    ("inclusive-at-capacity", index_call("i<=n,n<=4"), 2),
    ("different-upper-value", index_call("i<n,m<=4"), 2),
    ("stale-lower-value", index_call("i<n,n<=4", "j", "let mutable j:u32=i;j=99;"), 2),
    ("zero-length", reverse_index("i<=n", "(n-1)-i"), 2),
    ("off-by-two", reverse_index("i<n", "((n-1)-i)-1"), 2),
    ("stale-length", "machine walk(i:u32,n:u32)->u32 requires i<n{let mutable m:u32=n;m=0;(m-1)-i}"
                     "machine main()->u8{42}", 2),
    ("wrong-length", "machine walk(i:u32,n:u32,other:u32)->u32 requires i<n{(other-1)-i}"
                     "machine main()->u8{42}", 2),
]
if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
