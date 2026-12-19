"""Bootstrap BLAKE3 rotations and check wrapping shift counts at their declared widths."""
from compiler_cases import ROOT, run_cases


def rotation():
    return """
machine rotr32(value: u32, bits: u32) -> u32
    requires bits > 0u32 && bits < 32u32
{
    (value >> bits) | (value <<% (32u32 - bits))
}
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
    programs.append((
        "shift-by-wrapping-mul-product",
        """machine pack(b: u8, lane: u64) -> u64
    requires lane <= 8u64
{
    transition lane == 8u64 {
        true -> 0u64,
        false -> (b as u64) << (lane *% 8u64)
    }
}
machine main() -> u8 {
    match pack(0x2au8, 7u64) == 0x2a00000000000000u64 && pack(0x2au8, 0u64) == 0x2au64 {
        true -> 42,
        _ -> 7
    }
}
""",
        42,
    ))
    programs.append((
        "shift-by-saturating-add-mul",
        """machine shift_sat(b: u8, lane: u64) -> u64
    requires lane <= 6u64
{
    let a: u64 = (b as u64) << (lane *| 8u64);
    let c: u64 = (b as u64) << (lane +| 4u64);
    a | c
}
machine main() -> u8 {
    match shift_sat(1u8, 6u64) == ((1u64 << 48u64) | (1u64 << 10u64)) {
        true -> 42,
        _ -> 7
    }
}
""",
        42,
    ))
    programs.append((
        "shift-by-saturating-sub-and-wrapping-shr",
        """machine shift_sub_shr(b: u8, x: u64) -> u64
    requires x <= 56u64
{
    let a: u64 = (b as u64) << (x -| 1u64);
    let c: u64 = (b as u64) << (x >>% 1u64);
    a | c
}
machine main() -> u8 {
    match shift_sub_shr(1u8, 16u64) == ((1u64 << 15u64) | (1u64 << 8u64)) {
        true -> 42,
        _ -> 7
    }
}
""",
        42,
    ))
    run_cases(__doc__, programs, [
        ("anonymous-operands", "machine main()->u8 {1 <<% 1}", 1),
        ("destination-mismatch", "machine main()->u8 {1u32 <<% 1u8}", 1),
        ("boolean-count", "machine main()->u8 {1u8 <<% true}", 1),
        (
            "shift-by-wrapping-mul-exceeds-width",
            """machine pack(b: u8, lane: u64) -> u64
    requires lane <= 8u64
{
    (b as u64) << (lane *% 8u64)
}
machine main() -> u8 { 42 }
""",
            2,
        ),
        (
            "shift-by-wrapping-sub-underflow",
            """machine bad_sub(b: u8, lane: u64) -> u64
    requires lane <= 7u64
{
    (b as u64) << (lane -% 1u64)
}
machine main() -> u8 { 42 }
""",
            2,
        ),
        (
            "shift-by-wrapping-add-wraps-u8",
            """machine bad_add(b: u8, x: u8, y: u8) -> u64
    requires x <= 200u8 && y <= 100u8
{
    (b as u64) << ((x +% y) as u64)
}
machine main() -> u8 { 42 }
""",
            2,
        ),
        (
            "shift-by-saturating-mul-exceeds-width",
            """machine bad_sat(b: u8, lane: u64) -> u64
    requires lane <= 8u64
{
    (b as u64) << (lane *| 8u64)
}
machine main() -> u8 { 42 }
""",
            2,
        ),
    ])
