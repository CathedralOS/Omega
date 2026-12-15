"""Bootstrap BLAKE3 rotations and check wrapping shift counts at their declared widths."""
from compiler_cases import ROOT, run_cases


def rotation():
    source = (ROOT / "source/library/core/cryptography/blake3.omg").read_text()
    start = source.index("machine rotr32(")
    end = source.index("\n}", start) + 2
    return source[start:end] + """
machine main() -> u8 {
    match rotr32(1u32, 1u32) == 2147483648u32 && rotr32(0x12345678u32, 8u32) == 0x78123456u32
        && rotr32(1u32, 31u32) == 2u32 { true -> 42, _ -> 7 }
}
"""


def expression(value):
    return f"machine main() -> u8 {{ match {value} {{ true -> 42, _ -> 7 }} }}"


if __name__ == "__main__":
    checks = [
        ("discard-high-bits", "(129u8 <<% 1u8) == 2u8"),
        ("non-power-of-two", "(1u13 <<% 14u64) == 2u13"),
        ("unsigned-high-bit", "(1u13 <<% 18446744073709551615u64) == 4u13"),
        ("negative-count", "(1u13 <<% (-1i32)) == 4096u13"),
        ("right-reduced-count", "(128u8 >>% 9u64) == 64u8"),
        ("word-high-bit", "(9223372036854775808u64 >>% 63u8) == 1u64"),
        ("anonymous-value", "(1 <<% 33u32) == 2u32"),
        ("anonymous-count", "(1u32 <<% 33) == 2u32"),
    ]
    programs = [(name, expression(check), 42) for name, check in checks]
    programs.append(("production-rotr32", rotation(), 42))
    run_cases(__doc__, programs, [
        ("anonymous-operands", "machine main()->u8 {1 <<% 1}", 1),
        ("destination-mismatch", "machine main()->u8 {1u32 <<% 1u8}", 1),
        ("boolean-count", "machine main()->u8 {1u8 <<% true}", 1),
    ])
