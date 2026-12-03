"""Run the math kernel's budget and check bounded subtraction on unsigned carriers."""
from compiler_cases import ROOT, run_cases


def kernel_budget():
    # Exercise the production declarations verbatim, including their public constants.
    # The subsequent arena and level normalization code is a separate compiler customer.
    source = (ROOT / "source/subsystems/compiler/math-kernel/levels.omg").read_text()
    return source[:source.index("public data LevelArena")]


def difference(width, requirement, larger, smaller):
    return f"""machine difference(high:u{width},low:u{width})->u{width} {requirement} {{high - low}}
        machine main()->u8 {{ match difference({larger},{smaller}) == 42 {{true->42,_->7}} }}"""


def local_difference(guard, result="high - count", definition="let count:u32=identity(low);"):
    return f"""machine identity(n:u32)->u32 {{n}}
        machine pop(n:u32)->u32 requires n<=128 {{n}}
        machine slice(high:u32,low:u32)->u32 {{
            {definition}
            transition {guard} {{true->pop({result}),_->0}}
        }}
        machine main()->u8 {{match slice(46,4)==42 {{true->42,_->7}}}}"""


def compared(guard, arms="true->positive(index),_->0", kind="u32", requirement="index>0"):
    return f"""machine positive(index:{kind})->{kind} requires {requirement} {{index}}
        machine check(index:{kind},cutoff:{kind})->{kind} {{
            transition {guard} {{{arms}}}
        }}
        machine main()->u8 {{match check(42,0)==42 {{true->42,_->7}}}}"""


PROGRAMS = [
    ("strict-unsigned-floor", compared("index>cutoff"), 42),
    ("strict-on-fallback", compared("index<=cutoff", "true->0,_->positive(index)"), 42),
    ("signed-positive-literal", compared("index>0", kind="i32"), 42),
    ("guarded-local-count", local_difference("high>=count && high<=128 && count<=4"), 42),
    ("two-local-counts", local_difference("count<=end && end<=128", "end-count",
        "let count:u32=identity(low);let end:u32=identity(high);"), 42),
    ("kernel-budget", kernel_budget() + """
        machine main()->u8 {
            let mutable budget:Budget=budget_new(1);
            let first:u8=budget_consume(@mutable budget);
            let second:u8=budget_consume(@mutable budget);
            match first==ERR_OK && second==ERR_STEP_CEILING {true->42,_->7}
        }""", 42),
    ("zero-needs-no-bound", "machine keep(x:u16)->u16 {x - 0} "
                           "machine main()->u8 {match keep(65535)==65535 {true->42,_->7}}", 42),
]
REFUSALS = [
    ("equal-unsigned-can-be-zero", compared("index>=cutoff"), 2),
    ("strict-only-gives-one", compared("index>cutoff", requirement="index>1"), 2),
    ("signed-cutoff-can-be-negative", compared("index>cutoff", kind="i32"), 2),
    ("different-local-count", local_difference("high>=low && high<=128", definition="let count:u32=identity(127);"), 2),
    ("reversed-local-order", local_difference("high<=count && high<=128"), 2),
    ("disjunctive-local-order", local_difference("high>=count || high<=128"), 2),
    ("stale-field", """data Budget {remaining:u32;} machine spend(b:@mutable Budget)->u32
        requires b.remaining > 0 {b.remaining=0; b.remaining - 1}
        machine main()->u8 {42}""", 2),
    ("underflow-call", difference(16,"requires low <= high",0,1), 2),
    ("wrong-width", "machine diff(x:u16,y:u8)->u16 {x-y} machine main()->u8 {42}", 1),
]
for width in (8,13,16,32,64):
    PROGRAMS.append((f"ordered-u{width}",difference(width,"requires low <= high",255,213),42))
    REFUSALS.append((f"unproved-u{width}",difference(width,"",0,1),2))

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
