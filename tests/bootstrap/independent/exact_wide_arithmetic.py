#!/usr/bin/env python3
"""Check width proofs for exact u32 and u64 arithmetic across termination modes."""
from compiler_cases import run_cases


def program(declaration, operation, test, other=""):
    return f"""public machine calculate{declaration} {{ {operation} }}
    machine main()->u8 {{match {test} {{ true -> 42, _ -> 1 }} }}
    {other}"""


def unknown(operator, subject="", other=""):
    return program(f"(x:u64)->u64{subject}", f"x {operator} 2", "calculate(5) == 7", other)


PROGRAMS = (
    ("bounded-product", program("(n:u32,m:u32)->u32 requires n<=4,m<=8",
        "(2*n)+m", "calculate(1,2)==4"), 42),
    ("two-widths", program("(n:u32,m:u32)->u32 requires n<=65535,m<=65535",
        "n*m", "calculate(65535,65535)==4294836225u32"), 42),
    ("bounded-left-scale", program("(n:u32)->u32 requires n<=21", "2*n", "calculate(21)==42"), 42),
    ("bounded-right-scale", program("(n:u32)->u32 requires n<=21", "n*2", "calculate(21)==42"), 42),
    ("bounded-zero", program("(n:u32,m:u32)->u32 requires n<=0", "n*m",
        "calculate(0,4294967295u32)==0"), 42),
    ("declared-upper-bound", program("(x:u64)->u64 requires x < 131072 terminates?",
        "x + 1", "calculate(41) == 42"), 42),
    ("declared-lower-bound", program("(x:u64)->u64 requires x >= 2",
        "x - 2", "calculate(44) == 42"), 42),
    ("widened-inputs", program("(x:u32,y:u32)->u64",
        "(x as u64) * (y as u64)", "calculate(4294967295u32, 4294967295u32) == 18446744065119617025u64"), 42),
    ("chained-bounds", program("(x:u8,y:u8)->u64",
        "let v:u64 = (x as u64) * (y as u64);v + 2", "calculate(5,8) == 42"), 42),
    ("full-width-add-zero", program("(x:u64)->u64", "x + 0",
        "calculate(18446744073709551615u64) == 18446744073709551615u64"), 42),
    ("full-width-times-one", program("(x:u64)->u64", "1 * x",
        "calculate(18446744073709551615u64) == 18446744073709551615u64"), 42),
    ("full-width-times-zero", program("(x:u64)->u64", "x * 0",
        "calculate(18446744073709551615u64) == 0"), 42),
)
REFUSALS = tuple(
    (f"{name}-{mode}", unknown(op, signature, unrelated), 2)
    for name, op in (("addition", "+"), ("subtraction", "-"), ("product", "*"))
    for mode, signature, unrelated in (
        ("ordinary", "", ""),
        ("eventual", " terminates?", ""),
        ("unrelated", "", "machine other() terminates? {}"),
    )
) + (
    ("overflowing-word-product", program("(n:u32,m:u32)->u32 requires n<=65536,m<=65536",
        "n*m", "calculate(65536,65536)==0"), 2),
    ("unbounded-word-factor", program("(n:u32,m:u32)->u32 requires n<=65535",
        "n*m", "calculate(2,21)==42"), 2),
    ("stale-word-upper-bound", program("(mutable n:u32)->u32 requires n<=21",
        "n=4294967295u32;n*2", "calculate(21)==42"), 2),
    ("wide-high-word-overflow", program("()->u64 terminates?",
        "9223372036854775808u64 + 9223372036854775808u64", "calculate() == 0"), 2),
    ("zero-minus-one", program("()->u64 terminates?", "0u64 - 1", "calculate() == 0"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
