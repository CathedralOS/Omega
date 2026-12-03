#!/usr/bin/env python3
"""Check that u64 arithmetic requires the same evidence in every termination mode."""
from compiler_cases import run_cases


def program(declaration, operation, test, other=""):
    return f"""public machine calculate{declaration} {{ {operation} }}
    machine main()->u8 {{match {test} {{ true -> 42, _ -> 1 }} }}
    {other}"""


def unknown(operator, subject="", other=""):
    return program(f"(x:u64)->u64{subject}", f"x {operator} 2", "calculate(5) == 7", other)


PROGRAMS = (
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
    ("wide-high-word-overflow", program("()->u64 terminates?",
        "9223372036854775808u64 + 9223372036854775808u64", "calculate() == 0"), 2),
    ("zero-minus-one", program("()->u64 terminates?", "0u64 - 1", "calculate() == 0"), 2),
)


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
