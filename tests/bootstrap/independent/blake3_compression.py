"""Check image-backed table reads and the production BLAKE3 single-block compression."""

from compiler_cases import ROOT, run_cases
from independent.construct import encode


def compression(message, digest):
    source = (ROOT / "source/library/core/cryptography/blake3.omg").read_text()
    ivs = source[source.index("const IV0:"):source.index("\n\n", source.index("const IV7:"))]
    hasher = source[source.index("public data Hasher {"):source.index("\n}", source.index("public data Hasher {")) + 2]
    set_iv = source[source.index("machine set_iv("):source.index("\n}", source.index("machine set_iv(")) + 2]
    rounds = source[source.index("machine rotr32("):source.index("machine compress_parent_into(")]
    padded = message.ljust(64, b"\0")
    inits = " ".join(f"h.block[{i}] = {byte}u8;" for i, byte in enumerate(padded))
    expected = bytes.fromhex(digest)
    checks = " && ".join(
        f"hash[{word}] == {int.from_bytes(expected[4 * word:4 * word + 4], 'little')}u32"
        for word in range(8)
    )
    return ivs + "\n" + hasher + "\n" + set_iv + "\n" + rounds + f"""
machine main() -> u8 {{
    mutable h: Hasher;
    {inits}
    mutable iv: [u32; 8];
    set_iv(@mutable iv);
    mutable words: [u32; 16];
    load_block_words_into(@h, @mutable words);
    mutable hash: [u32; 8];
    compress_into(@iv, @words, 0u64, {len(message)}u32, 11u32, @mutable hash);
    match {checks} {{ true -> 42, _ -> 7 }}
}}
"""


table = "const TABLE: [u8; 3] = [7, 42, 15];\n"
indexed = "machine read(index: u64) -> u8 requires index < 3 { TABLE[index] }\n"


def imported_table(declaration):
    source = b"use {table}/values.omg; machine main() -> u8 { |values|::TABLE[1] }"
    packet, _, _, _ = encode(
        [("app", 0), ("table", 0)], [(0, 1, "table")],
        [(0, source), (1, declaration.encode())], 0, b"main",
        paths=["main.omg", "values.omg"],
    )
    return packet


if __name__ == "__main__":
    run_cases(__doc__, [
        ("blake3-empty", compression(b"", "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"), 42),
        ("blake3-abc", compression(b"abc", "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"), 42),
        ("guarded", table + indexed + "machine main() -> u8 { read(1) }", 42),
        ("array-shadows-table", table + "machine main() -> u8 { let TABLE: [u8; 3] = [42, 7, 15]; TABLE[0] }", 42),
        ("imported", imported_table("public " + table), 42),
    ], [
        ("write", table + "machine main() -> u8 { TABLE[0] = 42; TABLE[0] }", 1),
        ("exclusive", table + "machine set(x: @mutable u8) -> u8 { 42 } machine main() -> u8 { set(@mutable TABLE[0]) }", 1),
        ("past-end", table + "machine main() -> u8 { TABLE[3] }", 1),
        ("unknown-bound", table + indexed.replace(" requires index < 3", "") + "machine main() -> u8 { read(1) }", 2),
        ("scalar-shadows-table", table + "machine main() -> u8 { let TABLE: u8 = 42; TABLE[1] }", 2),
        ("private", imported_table(table), 1),
    ])
