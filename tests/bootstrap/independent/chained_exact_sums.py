"""Prove chained exact sums using the actual widths of their operands."""
from compiler_cases import run_cases


def total(expression, expected, kind="u32"):
    return f"""machine total(a:u8,b:u8,c:u8,d:u8)->{kind} {{
        {expression}
    }}
    machine main()->u8 {{
        match total(255,255,255,255)=={expected} {{true->42,_->7}}
    }}"""


PROGRAMS = [
    ("four-counters", total("(a as u32)+(b as u32)+(c as u32)+(d as u32)+1", "1021u32"), 42),
    ("wide-counters", total("(a as u64)+(b as u64)+(c as u64)+(d as u64)+1", "1021u64", "u64"), 42),
    ("copied-sum", total("let pair:u32=(a as u32)+(b as u32);pair+pair", "1020u32"), 42),
    ("top-bit-carry", """machine twice(a:u31)->u32 {(a as u32)+(a as u32)}
        machine main()->u8 {match twice(2147483647u31)==4294967294u32 {true->42,_->7}}""", 42),
]
REFUSALS = [
    ("overflow-in-third-addend", """machine total(a:u31,b:u31,c:u31)->u32 {
        (a as u32)+(b as u32)+(c as u32)
    }machine main()->u8{42}""", 2),
    ("unknown-high-operand", """machine total(a:u32,b:u8)->u32 {a+(b as u32)}
        machine main()->u8{42}""", 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
