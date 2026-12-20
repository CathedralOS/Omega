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
    return "const BLOCK_LEN: u64 = 64u64;\n" + hasher + "\n" + source[start:end] + f"""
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

disjunctive_field_ok = """
data Summary [copy] {
    ok: bool;
    owned_count: u64;
    required_bytes: u64;
}
machine need_reg(reg: u8) -> u8
    requires reg < 32u8
{ reg + 35u8 }
machine check_summary(summary: Summary, reg: u8, cap: u64) -> u8 {
    let fits: bool = summary.owned_count < 2u64 || (reg < 32u8 && summary.required_bytes <= cap);
    transition !summary.ok || !fits {
        true -> 0u8,
        false -> {
            match {
                summary.owned_count == 0u64 -> 1u8,
                summary.owned_count == 1u64 -> 2u8,
                _ -> need_reg(reg)
            }
        }
    }
}
machine main() -> u8 {
    check_summary(Summary { ok: true, owned_count: 2u64, required_bytes: 8u64 }, 7u8, 16u64)
}
"""
disjunctive_field_bad = disjunctive_field_ok.replace(
    "summary.owned_count == 1u64 -> 2u8,\n", ""
)
sum_sub_shifted_ok = """
const MAX_I: u64 = 16u64;
data Prog { slots: [u8; 16]; }
data Fuse [copy] { new_len: u64; }
machine write_last(block_start: u64, block_len: u64, fused: Fuse, prog: @mutable Prog) -> u8
    requires block_start <= MAX_I && block_len <= MAX_I - block_start
{
    transition fused.new_len <= block_len && fused.new_len > 0u64 {
        true -> {
            let offset: u64 = fused.new_len - 1u64;
            prog.slots[block_start + offset] = 42u8;
            prog.slots[block_start + offset]
        },
        false -> 0u8
    }
}
machine main() -> u8 {
    mutable p: Prog;
    write_last(12u64, 4u64, Fuse { new_len: 4u64 }, @mutable p)
}
"""
sum_sub_shifted_bad = sum_sub_shifted_ok.replace(
    "prog.slots[block_start + offset] = 42u8;\n            prog.slots[block_start + offset]",
    "prog.slots[block_start + fused.new_len] = 42u8;\n            prog.slots[block_start + offset]",
)
mixed_u8_sum_ok = """
data St [copy] { flt_idx: u8; loc_len: u64; }
machine outer(st: St, members: u8) -> u8 {
    transition members >= 1u8 && members <= 2u8 && st.flt_idx <= 8u8 && (8u8 - st.flt_idx) >= members {
        true -> place_hfa(members, st),
        _ -> 0u8
    }
    machine place_hfa(members: u8, st: St) -> u8
        requires members >= 1u8 && members <= 2u8 && st.flt_idx <= 8u8 && (8u8 - st.flt_idx) >= members
    {
        st.flt_idx + members
    }
}
machine main() -> u8 {
    match outer(St { flt_idx: 6u8, loc_len: 0u64 }, 2u8) == 8u8 { true -> 42u8, _ -> 1u8 }
}
"""
mixed_u8_sum_bad = mixed_u8_sum_ok.replace(
    "transition members >= 1u8 && members <= 2u8 && st.flt_idx <= 8u8 && (8u8 - st.flt_idx) >= members {",
    "transition members >= 1u8 && members <= 2u8 && st.flt_idx <= 9u8 && (9u8 - st.flt_idx) >= members {",
)
assigned_place_ok = """
data Table [copy] { next_id: u64; other: u64; }
machine bump(tbl: @mutable Table) {
    tbl.next_id = 18446744073709551615u64;
}
machine push_twice(tbl: @mutable Table, alloc_page: bool) -> u64 {
    match tbl.next_id < 18446744073709551610u64 {
        false -> 0u64,
        _ -> {
            let first: u64 = tbl.next_id;
            tbl.next_id = first + 1u64;
            tbl.other = 7u64;
            match alloc_page {
                true -> {
                    let second: u64 = tbl.next_id;
                    tbl.next_id = second + 1u64;
                    tbl.next_id
                },
                _ -> tbl.next_id
            }
        }
    }
}
machine main() -> u8 {
    mutable t: Table = Table { next_id: 40u64, other: 0u64 };
    match push_twice(@mutable t, true) == 42u64 { true -> 42u8, _ -> 1u8 }
}
"""
assigned_place_overflow_bad = assigned_place_ok.replace(
    "match tbl.next_id < 18446744073709551610u64 {",
    "match tbl.next_id < 18446744073709551615u64 {",
)
assigned_place_call_bad = assigned_place_ok.replace(
    "tbl.other = 7u64;",
    "bump(@mutable tbl);",
)
assigned_place_join_bad = """
data Table [copy] { next_id: u64; }
machine push_after_join(tbl: @mutable Table, flag: bool) -> u64 {
    match flag {
        true -> { tbl.next_id = 10u64; },
        _ -> {}
    };
    let v: u64 = tbl.next_id;
    tbl.next_id = v + 1u64;
    tbl.next_id
}
machine main() -> u8 {
    mutable t: Table = Table { next_id: 0u64 };
    match push_after_join(@mutable t, true) == 11u64 { true -> 42u8, _ -> 1u8 }
}
"""
assigned_place_sibling_bad = """
data Table [copy] { next_id: u64; }
machine push_sibling(tbl: @mutable Table, flag: bool) -> u64 {
    match flag {
        true -> { tbl.next_id = 10u64; 10u64 },
        false -> {
            let v: u64 = tbl.next_id;
            tbl.next_id = v + 1u64;
            tbl.next_id
        }
    }
}
machine main() -> u8 {
    mutable t: Table = Table { next_id: 0u64 };
    match push_sibling(@mutable t, false) == 1u64 { true -> 42u8, _ -> 1u8 }
}
"""
guard_arith_monotone_ok = """
data Span [copy] { start: u64; end: u64; }
machine need_strict(a: u64, b: u64) -> u64 requires a < b { b - a }
machine trailing_sub(span: Span, byte_count: u64) -> u64 {
    match span.start < span.end && byte_count < span.end - span.start {
        true -> need_strict(byte_count, span.end),
        _ -> 0u64
    }
}
machine local_avail(span: Span, byte_count: u64) -> u64 {
    match span.start <= span.end {
        false -> 0u64,
        true -> {
            let avail: u64 = span.end - span.start;
            match byte_count <= avail {
                true -> span.end - byte_count,
                _ -> 0u64
            }
        }
    }
}
machine add_monotone(a: u64, b: u64, c: u64) -> u64 {
    match a < 1000u64 && b < 1000u64 && a + b < c {
        true -> need_strict(a, c),
        _ -> 0u64
    }
}
machine main() -> u8 {
    let s: Span = Span { start: 10u64, end: 50u64 };
    let r1: u64 = trailing_sub(s, 8u64);
    let r2: u64 = local_avail(s, 8u64);
    let r3: u64 = add_monotone(8u64, 5u64, 50u64);
    match r1 == 42u64 && r2 == 42u64 && r3 == 42u64 { true -> 42u8, _ -> 1u8 }
}
"""
guard_arith_wrong_field_bad = guard_arith_monotone_ok.replace(
    "true -> need_strict(byte_count, span.end),",
    "true -> need_strict(byte_count, span.start),",
)
guard_arith_nonstrict_bad = """
data Span [copy] { start: u64; end: u64; }
machine need_strict(a: u64, b: u64) -> u64 requires a < b { b - a }
machine bad_strict(span: Span, byte_count: u64) -> u64 {
    match span.start <= span.end && byte_count <= span.end - span.start {
        true -> need_strict(byte_count, span.end),
        _ -> 0u64
    }
}
machine main() -> u8 {
    match bad_strict(Span { start: 0u64, end: 10u64 }, 10u64) == 0u64 { true -> 42u8, _ -> 1u8 }
}
"""
guard_arith_wrapping_add_bad = """
machine bad_wrap(a: u64, b: u64, c: u64) -> u64 {
    match a +% b <= c {
        true -> c - a,
        _ -> 0u64
    }
}
machine main() -> u8 {
    match bad_wrap(10u64, 1u64, 12u64) == 2u64 { true -> 42u8, _ -> 1u8 }
}
"""
guard_arith_mutated_bad = """
data Span [copy] { start: u64; end: u64; }
machine bad_mut(span: @mutable Span, byte_count: u64) -> u64 {
    match span.start < span.end && byte_count < span.end - span.start {
        true -> {
            span.end = 0u64;
            span.end - byte_count
        },
        _ -> 0u64
    }
}
machine main() -> u8 {
    mutable s: Span = Span { start: 10u64, end: 50u64 };
    match bad_mut(@mutable s, 8u64) == 0u64 { true -> 42u8, _ -> 1u8 }
}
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
        ("disjunctive-field-exclusion", disjunctive_field_ok, 42),
        ("sum-sub-const-shifted-index", sum_sub_shifted_ok, 42),
        ("mixed-field-u8-sum-ceiling", mixed_u8_sum_ok, 42),
        ("assigned-place-double-increment", assigned_place_ok, 42),
        ("guard-arith-monotone-order", guard_arith_monotone_ok, 42),
    ], [
        ("wrong-extent", (caller, provider.replace("[u8; 2]", "[u8; 3]").replace("[value, 7]", "[value, 7, 7]")), 1),
        ("wrong-element", (caller, provider.replace("u8", "u32")), 1),
        ("wrong-transfer", transfer.replace("forward(result: [u8; 2]) -> [u8; 2] { result }",
                                            "forward(result: [u8; 2]) -> [u8; 1] { [7] }"), 1),
        ("disjunctive-field-exclusion-missing-one", disjunctive_field_bad, 2),
        ("sum-sub-const-no-subtract", sum_sub_shifted_bad, 2),
        ("mixed-field-u8-sum-ceiling-weak-guard", mixed_u8_sum_bad, 2),
        ("assigned-place-overflow-second-step", assigned_place_overflow_bad, 2),
        ("assigned-place-intervening-mutating-call", assigned_place_call_bad, 2),
        ("assigned-place-across-join", assigned_place_join_bad, 2),
        ("assigned-place-sibling-arm", assigned_place_sibling_bad, 2),
        ("guard-arith-wrong-field", guard_arith_wrong_field_bad, 2),
        ("guard-arith-nonstrict-for-strict", guard_arith_nonstrict_bad, 2),
        ("guard-arith-wrapping-add", guard_arith_wrapping_add_bad, 2),
        ("guard-arith-mutated-before-sub", guard_arith_mutated_bad, 2),
    ])
