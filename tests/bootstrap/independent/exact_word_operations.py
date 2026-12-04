"""Check exact narrowing and word operators through the Epsilon producer and Alpha."""
from compiler_cases import run_cases


def convert(body, value, annotation="", contract=""):
    return (f"machine byte(value:u64)->u8 {contract} {annotation} {{ {body} }} "
            f"machine main()->u8 {{ byte({value}u64) }}")


def word(expression, expected, value=42):
    return (f"machine calculate(value:u64)->u64 {{ {expression} }} "
            f"machine main()->u8 {{ match calculate({value}u64) == {expected}u64 "
            "{ true -> 42, _ -> 7 } }")


def comparison(machine, predicate):
    return f"{machine} machine main()->u8 {{ match {predicate} {{ true -> 42, _ -> 7 }} }}"


PROGRAMS = [
    ("u32-byte-index", comparison("machine byte(h:u32)->u32 { h >> 3 }", "byte(336) == 42"), 42),
    ("u32-bit-to-byte", "machine bit(h:u32)->u8 { ((1 as u32) << (h & 7)) as u8 } "
     "machine main()->u8 { bit(15) }", 128),
    ("shift-different-width", comparison("machine one(d:u8)->u17 requires d<17 { 1u17 << d }",
                                         "one(16) == 65536u17"), 42),
    ("signed-count", comparison("machine one(d:i32)->u8 requires d>=0,d<8 { 1u8 << d }",
                                "one(7) == 128u8"), 42),
    ("right-narrows", "machine high(x:u17)->u8 { (x >> 9) as u8 } "
     "machine main()->u8 { high(131071u17) }", 255),
    ("complement-full-width", comparison("machine flip(x:u64)->u64 { ~x }",
                                         "flip(9223372036854775808u64) == 9223372036854775807u64"), 42),
    ("complement-subword", comparison("machine flip(x:u17)->u17 { ~x }", "flip(1u17) == 131070u17"), 42),
    ("exact-upper-limit", "machine main()->u8 { 255u64 as u8 }", 255),
    ("proof-at-entry", convert("value as u8", 255, contract="requires value <= 255u64"), 255),
    ("masked-local", convert("let low:u64 = value & 255u64; low as u8", 298), 42),
    ("combine-masks", convert("((value & 31u64) | 32u64) as u8", 10), 42),
    ("high-bit-right-shift", word("value >> 63u64", 1, 1 << 63), 42),
    ("exact-left-shift", word("(value & 1u64) << 63u64", 1 << 63, 1), 42),
    ("count-mask", word("1u64 << (value & 63u64)", 4, 66), 42),
    ("all-bits-and", word("value & 18446744073709551615u64", (1 << 63) + 42, (1 << 63) + 42), 42),
]
REFUSALS = [
    ("count-equals-width", comparison("machine zero(x:u17)->u17 { 0u17 << 17 }", "zero(0) == 0"), 2),
    ("subword-overflows", "machine main()->u8 { 255u8 << 1 }", 2),
    ("wide-count-before-narrowing", "machine main()->u8 { 0u8 << 4294967296u64 }", 2),
    ("right-dynamic-may-be-zero", "machine narrow(x:u32,d:u32)->u8 { (x >> (d & 7)) as u8 } "
     "machine main()->u8 { narrow(256,0) }", 2),
    ("unproved-signed-count", "machine bit(d:i32)->u8 requires d<8 { 1u8 << d } "
     "machine main()->u8 { 42 }", 2),
    ("out-of-range-literal", "machine main()->u8 { 256u64 as u8 }", 2),
    ("unrestricted-upper-bits", convert("((value & 255u64) | 256u64) as u8", 42), 2),
    ("mutated-local", convert("let mutable copy:u64 = value & 255u64; copy = value; copy as u8", 298), 2),
    ("invalid-left-count", word("0u64 << 64u64", 0), 2),
    ("invalid-right-count", word("value >> 64u64", 0), 2),
    ("wide-count", word("value >> 4294967296u64", 0), 2),
    ("left-shift-overflow", word("value << 1u64", 0, 1 << 63), 2),
    ("unproved-right-count", word("1u64 >> value", 1), 2),
]
for name, annotation in (("ordinary", ""), ("eventual", "terminates?")):
    PROGRAMS.append((name + "-eight-bits", convert("(value & 255u64) as u8", 298, annotation), 42))
    REFUSALS.extend([
        (name + "-nine-bits", convert("(value & 511u64) as u8", 298, annotation), 2),
        (name + "-unproved-byte", convert("value as u8", 298, annotation), 2),
    ])

if __name__ == "__main__":
    run_cases(__doc__, PROGRAMS, REFUSALS)
