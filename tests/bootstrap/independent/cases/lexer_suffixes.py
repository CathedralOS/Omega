"""Bootstrap the production lexer's integer-suffix reader and test its slice bounds."""
from compiler_cases import ROOT, fixture_cases, run_cases


def suffix_reader():
    source = (ROOT / "source/subsystems/source/lexer.omg").read_text()
    constants = [line for line in source.splitlines() if line.startswith("public const INT_SUF_")]
    start = source.index("machine parse_suffix_kind(")
    end = source.index("\n}", start) + 2
    return "\n".join(constants) + "\n" + source[start:end] + """
machine main() -> u8 {
    match parse_suffix_kind("u64", 0, 3) == INT_SUF_U64 && parse_suffix_kind("+i8", 1, 2) == INT_SUF_I8
        && parse_suffix_kind("i16", 0, 3) == INT_SUF_I16 && parse_suffix_kind("i12", 0, 3) == INT_SUF_NONE
        && parse_suffix_kind("u", 0, 2) == INT_SUF_NONE {
        true -> 42, _ -> 7
    }
}
"""


if __name__ == "__main__":
    programs, refusals = fixture_cases(ROOT / "tests/fixtures/bootstrap/compiler_cases/slice_offset_bounds")
    programs.append(("production-integer-suffixes", suffix_reader(), 42))
    run_cases(__doc__, programs, refusals)
