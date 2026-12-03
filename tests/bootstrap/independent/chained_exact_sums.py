"""Prove chained exact sums using the actual widths of their operands."""
from compiler_cases import run_cases


def total(expression, expected, kind="u32"):
    return f"""machine total(a:u8,b:u8,c:u8,d:u8)->{kind} {{
        {expression}
    }}
    machine main()->u8 {{
        match total(255,255,255,255)=={expected} {{true->42,_->7}}
    }}"""


def require_maximum(carrier, expression, maximum):
    return f"""machine bounded(x:{carrier})->u8 requires x<={maximum} {{42}}
    machine check(a:u8,b:u8)->u8 {{
        let result:{carrier}={expression};
        bounded(result)
    }}
    machine main()->u8 {{check(255,255)}}"""


def recursor_index(requirements, expression="base+motives+minors+target"):
    return f"""machine rec(base:u32,motives:u32,minors:u32,target:u32)->u32
        requires {requirements} {{{expression}}}
    machine main()->u8{{match rec(20,10,8,4)==42 {{true->42,_->7}}}}"""


recursor_bounds = "base<=64,motives<=16,minors<=32,target<=16"

PROGRAMS = [
    ("bounded-recursor-index", recursor_index(recursor_bounds), 42),
    ("zero-operand-at-full-width", """machine add(x:u32,y:u32)->u32 requires x<=0 {x+y}
        machine main()->u8{match add(0,4294967295u32)==4294967295u32 {true->42,_->7}}""", 42),
    ("sum-interval", require_maximum("u32", "(a as u32)+(b as u32)", 511), 42),
    ("product-interval", require_maximum("u64", "(a as u64)*(b as u64)", 65535), 42),
    ("zero-product", require_maximum("u64", "(a as u64)*0", 0), 42),
    ("recursor-minor-position", """machine minor(a:u8,b:u8,index:u32)->u32 requires index<32 {
        let params:u32=a as u32;
        let motives:u32=b as u32;
        params+motives+index
    }machine main()->u8{match minor(10,12,20)==42 {true->42,_->7}}""", 42),
    ("four-counters", total("(a as u32)+(b as u32)+(c as u32)+(d as u32)+1", "1021u32"), 42),
    ("wide-counters", total("(a as u64)+(b as u64)+(c as u64)+(d as u64)+1", "1021u64", "u64"), 42),
    ("copied-sum", total("let pair:u32=(a as u32)+(b as u32);pair+pair", "1020u32"), 42),
    ("top-bit-carry", """machine twice(a:u31)->u32 {(a as u32)+(a as u32)}
        machine main()->u8 {match twice(2147483647u31)==4294967294u32 {true->42,_->7}}""", 42),
]
REFUSALS = [
    ("unbounded-prefix", recursor_index(recursor_bounds.replace("base<=64,", "")), 2),
    ("unbounded-tail", recursor_index(recursor_bounds.removesuffix(",target<=16")), 2),
    ("mutated-bounded-copy", recursor_index(recursor_bounds,
        "let mutable x:u32=target;x=4294967295u32;base+motives+minors+x"), 2),
    ("sum-exceeds-eight-bits", require_maximum("u32", "(a as u32)+(b as u32)", 255), 2),
    ("product-exceeds-fifteen-bits", require_maximum("u64", "(a as u64)*(b as u64)", 32767), 2),
    ("overflow-in-third-addend", """machine total(a:u31,b:u31,c:u31)->u32 {
        (a as u32)+(b as u32)+(c as u32)
    }machine main()->u8{42}""", 2),
    ("unknown-high-operand", """machine total(a:u32,b:u8)->u32 {a+(b as u32)}
        machine main()->u8{42}""", 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
