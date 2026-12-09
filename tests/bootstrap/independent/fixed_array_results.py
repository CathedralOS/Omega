"""Exercise owned array results across calls, state transfers and source files."""
from compiler_cases import ROOT, run_cases
from file_local_constants import constants


def block_words():
    source = (ROOT / "source/library/core/cryptography/blake3.omg").read_text()
    hasher = source[source.index("public data Hasher {"):source.index("\n}", source.index("public data Hasher {")) + 2]
    start = source.index("machine read_le_u32_hasher(")
    end = source.index("\n}", source.index("machine load_block_words_into(", start)) + 2
    data = bytes(range(64))
    inits = " ".join(f"h.block[{i}] = {byte}u8;" for i, byte in enumerate(data))
    checks = " && ".join(
        f"words[{offset // 4}] == {int.from_bytes(data[offset:offset + 4], 'little')}u32"
        for offset in range(0, len(data), 4)
    )
    return hasher + "\n" + source[start:end] + f"""
machine load_block_words(hasher: @Hasher) -> [u32; 16] {{
    mutable out: [u32; 16];
    load_block_words_into(hasher, @mutable out);
    out
}}
machine main() -> u8 {{
    mutable h: Hasher;
    {inits}
    let words: [u32; 16] = load_block_words(@h);
    match {checks} {{ true -> 42, _ -> 7 }}
}}
"""


pairs = """
machine pair(value: u8) -> [u8; 2] { [value, value] }
machine choose(first: [u8; 2], second: [u8; 2]) -> u8 {
    match first[0] == first[1] && second[1] == 7 { true -> first[0], _ -> 0 }
}
machine main() -> u8 { choose(pair(42), pair(7)) }
"""
transfer = """
machine pair(input: [u8; 2]) -> [u8; 2] {
    transition { _ -> forward(input) }
    machine forward(result: [u8; 2]) -> [u8; 2] { result }
}
machine main() -> u8 {
    let result: [u8; 2] = pair([7, 42]);
    result[1]
}
"""
provider = "public machine pair(value: u8) -> [u8; 2] { [value, 7] }"
caller = """
use part1.omg;
machine main() -> u8 {
    let result: [u8; 2] = |part1|::pair(42);
    result[0]
}
"""
record = """
data Row [copy] { value: u8; }
machine rows() -> [Row; 2] { [Row { value: 7 }, Row { value: 42 }] }
machine main() -> u8 { let result: [Row; 2] = rows(); result[1].value }
"""

if __name__ == "__main__":
    # Cross the source-size threshold and the pooled expression capacity.
    # The caller and the provider then each have their own syntax-row numbers.
    units = (caller + constants(0) + " " * 262144, provider + constants(250))
    run_cases(__doc__, [
        ("production-blake3-block-words", block_words(), 42),
        ("two-live-call-results", pairs, 42),
        ("transfer", transfer, 42),
        ("copy-records", record, 42),
        ("cross-file-result", (caller, provider), 42),
        ("per-file-result", units, 42),
    ], [
        ("wrong-extent", (caller, provider.replace("[u8; 2]", "[u8; 3]").replace("[value, 7]", "[value, 7, 7]")), 1),
        ("wrong-element", (caller, provider.replace("u8", "u32")), 1),
        ("wrong-transfer", transfer.replace("forward(result: [u8; 2]) -> [u8; 2] { result }",
                                            "forward(result: [u8; 2]) -> [u8; 1] { [7] }"), 1),
    ])
