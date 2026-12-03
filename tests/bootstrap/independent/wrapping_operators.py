#!/usr/bin/env python3
"""Exercise explicit wrapping operators at the declared integer width."""
from compiler_cases import run_cases


def arithmetic(width, op, left, right, result):
    kind = f"u{width}"
    return f"""machine apply(left:{kind},right:{kind})->{kind} {{left {op} right}}
    machine main()->u8 {{match apply({left}{kind},{right}{kind})=={result}{kind} {{true->42,_->7}}}}"""

PROGRAMS = []
for width in (1, 8, 13, 31, 32, 64):
    maximum = (1 << width) - 1
    PROGRAMS.extend([
        (f"u{width}-wrap-add", arithmetic(width, "+%", maximum, 1, 0), 42),
        (f"u{width}-wrap-subtract", arithmetic(width, "-%", 0, 1, maximum), 42),
        (f"u{width}-wrap-multiply", arithmetic(width, "*%", maximum, maximum, 1), 42),
    ])
PROGRAMS.extend([
    ("right-call-mutates-left", """data Cell { value:u8; }
    machine replace(cell:@mutable Cell)->u8 {cell.value=1; 2}
    machine main()->u8 {
        let mutable cell:Cell; cell.value=40;
        cell.value +% replace(@mutable cell)
    }""", 42),
    ("untyped-left", "machine main()->u8{1 +% 255u8}", 0),
    ("untyped-right", "machine main()->u8{255u8 +% 43}", 42),
    ("precedence", "machine main()->u8{10u8 +% 16u8 *% 2u8}", 42),
    ("left-associative", "machine main()->u8{0u8 -% 200 -% 14}", 42),
    ("normal-comparison", "machine main()->u8{match 0u32 -% 1u32 > 5u32 {true->42,_->7}}", 42),
])
REFUSALS = [
    ("needs-one-typed-operand", "machine main()->u8{255 +% 1}", 1),
    ("different-carriers", "machine main()->u8{1u8 +% 2u32}", 1),
    ("qualified-operand", "machine f(x:u64 in Wrapping)->u64 {x +% 1} machine main()->u8{0}", 1),
    ("boolean", "machine main()->u8{let x:bool=true +% false;42}", 1),
    ("saturation-needs-lowering", "machine main()->u8{250u8 +| 10}", 2),
    ("trapping-needs-lowering", "machine main()->u8{250u8 +! 10}", 2),
    ("whitespace-breaks-suffix", "machine main()->u8{250u8 + % 10}", 1),
    ("exact-operation-after-wrap", "machine f(n:u32)->u32{(n +% 1u32) + 1u32} machine main()->u8{42}", 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
