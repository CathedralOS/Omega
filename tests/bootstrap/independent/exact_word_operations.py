"""Check exact narrowing and word operators through the Epsilon producer and Alpha."""
from compiler_cases import run_cases


def convert(body, value, annotation="", contract=""):
    return (f"machine byte(value:u64)->u8 {contract} {annotation} {{ {body} }} "
            f"machine main()->u8 {{ byte({value}u64) }}")


def word(expression, expected, value=42):
    return (f"machine calculate(value:u64)->u64 {{ {expression} }} "
            f"machine main()->u8 {{ match calculate({value}u64) == {expected}u64 "
            "{ true -> 42, _ -> 7 } }")


PROGRAMS = [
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
