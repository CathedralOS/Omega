"""Verify three-operand unsigned bounds across calls and state transitions."""
from compiler_cases import encode, run_cases


def product(caller, callee):
    return encode([("app", 0), ("bounds", 0)], [(0, 1, "bounds")],
                  [(0, ("use {bounds}/api.omg;" + caller).encode()), (1, callee.encode())], 0,
                  b"main", paths=["main.omg", "api.omg"])[0]


def accept(relation):
    return "public machine accept(a:u32,b:u32,limit:u32)->u8 requires " + relation + "{42}"


def use(call):
    return "machine main()->u8{" + call + "}"


entry = use("walk(2,3,8)")
guard = ("machine walk(a:u32,b:u32,end:u32)->u8 requires b<=end{let available:u32=end-b;"
         "transition a<=available{true->|api|::accept(a,b,end),_->7}}")
relay = ("machine walk(a:u32,b:u32,end:u32)->u8 requires a+b<=end"
         "{|api|::accept(b,a,end)}")
cancel = ("machine walk(a:u32,b:u32,end:u32)->u8 requires a+b<=end{"
          "let start:u32=end-b;|api|::accept(b,start,end)}")

programs = [
    ("sum-fits", product(use("match |api|::total(30,12,42)==42 {true->42,_->7}"),
                         "public machine total(a:u64,b:u64,end:u64)->u64 requires a+b<=end{a+b}"), 42),
    ("positive-subtrahend", use("index(32,2)") +
     "machine index(end:u32,take:u32)->u8 requires take>0,take<=end,end<=32{"
     "let start:u32=end-take;read(start)}machine read(i:u32)->u8 requires i<32{42}", 42),
    ("literal-equality", product(use("|api|::accept(30,12,42)"), accept("a+b==limit")), 42),
    ("reverse-equality", product(use("|api|::accept(30,12,42)"), accept("limit==b+a")), 42),
    ("residual-guard", product(entry + guard, accept("limit-b>=a")), 42),
    ("forward-permuted", product(entry + relay, accept("a+b<=limit")), 42),
    ("subtract-and-recompose", product(entry + cancel, accept("a+b==limit")), 42),
    ("strict-implies-inclusive", product(entry + relay.replace("a+b<=end", "a+b<end"), accept("a+b<=limit")), 42),
]
refusals = [
    ("different-operands-overflow", product(use("42"), "public machine total(a:u64,b:u64,end:u64)->u64"
     " requires a+b<=end{a+a}"), 2),
    ("subtrahend-may-be-zero", use("index(32,0)") +
     "machine index(end:u32,take:u32)->u8 requires take<=end,end<=32{"
     "let start:u32=end-take;read(start)}machine read(i:u32)->u8 requires i<32{42}", 2),
    ("excessive-sum", product(use("|api|::accept(30,13,42)"), accept("a+b<=limit")), 2),
    ("strict-at-limit", product(use("|api|::accept(30,12,42)"), accept("a+b<limit")), 2),
    ("weak-is-not-equality", product(entry + relay, accept("a+b==limit")), 2),
    ("different-addend", product(entry + guard.replace("accept(a,b,end)", "accept(b,b,end)"), accept("a+b<=limit")), 2),
    ("opaque-actual", product(entry + relay.replace("accept(b,a,end)", "accept(a,other(),end)") +
                              "machine other()->u32{99}", accept("a+b<=limit")), 2),
    ("mutated-limit", product(entry + relay.replace("end:u32", "mutable end:u32").replace(
        "{|api|::accept", "{end=0;|api|::accept"), accept("a+b<=limit")), 2),
]

if __name__ == "__main__":
    run_cases(__doc__, programs, refusals)
