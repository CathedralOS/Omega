"""Compile the product term hash and exercise unsigned bitwise operations on Alpha."""
from compiler_cases import ROOT, run_cases


def term_hash():
    source = (ROOT / "source/subsystems/compiler/math-kernel/term.omg").read_text()
    start = source.index("    machine hc_hash5(")
    end = source.index("\n    }", start) + len("\n    }")
    vectors = [
        (0, 0, 0, 0, 0),
        (1, 0, 0, 0, 0),
        (255, 16383, 16383, 16383, 16383),
        (253, 4294967295, 1234567890, 32768, 1073741823),
    ]
    comparisons = []
    for tag, *keys in vectors:
        value = tag * 37
        for key, factor in zip(keys, (17, 31, 13, 7)):
            value ^= (key & 16383) * factor
        arguments = ",".join(map(str, [tag, *keys]))
        comparisons.append(f"hc_hash5({arguments})=={value & 16383}u32")
    return source[start:end] + " machine main()->u8 {match " + " && ".join(comparisons) + " {true->42,_->7}}"


def bitwise(width, left, right):
    ty = f"u{width}"
    args = f"({left},{right})"
    checks = []
    machines = []
    for name, operator, expected in (
        ("intersect", "&", left & right),
        ("combine", "|", left | right),
        ("exclusive", "^", left ^ right),
    ):
        machines.append(f"machine {name}(a:{ty},b:{ty})->{ty} {{a {operator} b}}")
        checks.append(f"{name}{args}=={expected}{ty}")
    return " ".join(machines) + " machine main()->u8 {match " + " && ".join(checks) + " {true->42,_->7}}"


PROGRAMS = [
    ("production-term-hash", term_hash(), 42),
    ("one-bit", bitwise(1, 1, 1), 42),
    ("subword", bitwise(13, 7093, 3121), 42),
    ("full-word", bitwise(32, 0xffffabcd, 0x12349876), 42),
    ("opposite-sign-odd-operands", bitwise(64, 0xffffffffffffffff, 1), 42),
    ("high-bit", bitwise(64, 1 << 63, 1 << 32), 42),
    ("maximum-product-width", """machine scale(a:u32,b:u32)->u32 {(a & 65535) * (b & 65535)}
        machine main()->u8 {match scale(4294967295,65535)==4294836225u32 {true->42,_->7}}""", 42),
]
REFUSALS = [
    ("different-widths", "machine f(a:u16,b:u8)->u16 {a ^ b} machine main()->u8 {42}", 1),
    ("wider-result", "machine f(a:u8,b:u8)->u32 {a | b} machine main()->u8 {42}", 1),
    ("possible-product-overflow", "machine f(a:u32,b:u32)->u32 {(a & 131071) * (b & 65535)} machine main()->u8 {42}", 2),
    ("xor-keeps-unknown-bits", "machine f(a:u32)->u32 {(a ^ 3) * 17} machine main()->u8 {42}", 2),
]


if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
