"""Bootstrap the production lexer's integer-suffix reader and test its slice bounds."""
from compiler_cases import ROOT, fixture_cases, run_cases
from directory_names import declaration


def suffix_reader():
    directory = ROOT / "source/subsystems/source"
    lexer = (directory / "lexer.omg").read_bytes()
    numbers = (directory / "lexer-literals/numbers.omg").read_bytes()
    constants = [line for line in lexer.splitlines() if line.startswith(b"public const INT_SUF_")]
    declarations = [declaration(lexer, header) for header in (
        b"public data ParsedInt ", b"public data IntegerSuffix ", b"machine no_suffix(",
        b"machine suffix_at(", b"machine compact_suffix(", b"machine acc_radix_byte(",
    )]
    driver = b"""
machine main() -> u8 {
    match compact_suffix(suffix_at("u64", 0, 3)) == INT_SUF_U64
        && compact_suffix(suffix_at("+i8", 1, 3)) == INT_SUF_I8
        && compact_suffix(suffix_at("i16", 0, 3)) == INT_SUF_I16
        && compact_suffix(suffix_at("i12", 0, 3)) == INT_SUF_IW_BASE + 12
        && compact_suffix(suffix_at("i1x", 0, 3)) == INT_SUF_NONE
        && compact_suffix(suffix_at("u", 0, 2)) == INT_SUF_NONE {
        true -> 42, _ -> 7
    }
}
"""
    main = b"\n".join([b"use part1.omg as numbers;", *constants, *declarations, driver])
    return main.decode(), declaration(numbers, b"public machine digit_value(").decode()


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/slice_offset_bounds")
    programs.append(("production-integer-suffixes", suffix_reader(), 42))
    run_cases(__doc__, programs, refusals)
