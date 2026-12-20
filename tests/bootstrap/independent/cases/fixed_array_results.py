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

projected_read_ceiling_ok = """
data Body [copy] { def_count: u64; }
machine consume_body(body: @Body, dc: u64) -> u64 requires dc <= 16u64 { dc + dc }
machine check_body(bodies: @[Body], slot: u64) -> u64 requires slot < bodies.length {
    match bodies[slot].def_count > 16u64 {
        true -> 0u64,
        _ -> consume_body(@bodies[slot], bodies[slot].def_count)
    }
}
machine main() -> u8 {
    let arr: [Body; 2] = [Body { def_count: 21u64 }, Body { def_count: 10u64 }];
    match check_body(@arr[..], 1u64) == 20u64 && check_body(@arr[..], 0u64) == 0u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
projected_read_wrong_slice_bad = """
data Body [copy] { def_count: u64; }
machine consume_body(dc: u64) -> u64 requires dc <= 16u64 { dc }
machine check_body(bodies: @[Body], other: @[Body], slot: u64) -> u64
    requires slot < bodies.length && slot < other.length
{
    match other[slot].def_count > 16u64 {
        true -> 0u64,
        _ -> consume_body(bodies[slot].def_count)
    }
}
machine main() -> u8 {
    let a: [Body; 1] = [Body { def_count: 99u64 }];
    let b: [Body; 1] = [Body { def_count: 4u64 }];
    match check_body(@a[..], @b[..], 0u64) == 99u64 { true -> 42u8, _ -> 1u8 }
}
"""
projected_read_mutated_index_bad = """
data Body [copy] { def_count: u64; }
machine consume_body(dc: u64) -> u64 requires dc <= 16u64 { dc }
machine check_body(bodies: @[Body]) -> u64 requires bodies.length >= 2u64 {
    mutable slot: u64 = 0u64;
    match bodies[slot].def_count > 16u64 {
        true -> 0u64,
        _ -> {
            slot = 1u64;
            consume_body(bodies[slot].def_count)
        }
    }
}
machine main() -> u8 {
    let a: [Body; 2] = [Body { def_count: 4u64 }, Body { def_count: 99u64 }];
    match check_body(@a[..]) == 99u64 { true -> 42u8, _ -> 1u8 }
}
"""
projected_read_mutated_slice_bad = """
data Body [copy] { def_count: u64; }
machine consume_body(dc: u64) -> u64 requires dc <= 16u64 { dc }
machine check_body(bodies: @mutable [Body], slot: u64) -> u64 requires slot < bodies.length {
    match bodies[slot].def_count > 16u64 {
        true -> 0u64,
        _ -> {
            bodies[slot].def_count = 99u64;
            consume_body(bodies[slot].def_count)
        }
    }
}
machine main() -> u8 {
    mutable a: [Body; 1] = [Body { def_count: 4u64 }];
    match check_body(@mutable a[..], 0u64) == 99u64 { true -> 42u8, _ -> 1u8 }
}
"""
projected_read_loose_guard_bad = projected_read_ceiling_ok.replace(
    "bodies[slot].def_count > 16u64",
    "bodies[slot].def_count > 17u64",
)

sat_sub_match_ceiling_ok = """
machine accept_params(shapes: @[u64]) -> u64 requires shapes.length <= 536870919u64 { shapes.length }
machine check_bool_match(params: @[u64]) -> u64 {
    let n: u64 = params.length;
    let stack_slots: u64 = match n > 8u64 {
        true -> n - 8u64,
        false -> 0u64
    };
    transition {
        stack_slots > 536870911u64 -> 0u64,
        _ -> accept_params(params)
    }
}
machine check_guarded_match(params: @[u64]) -> u64 {
    let n: u64 = params.length;
    let stack_slots: u64 = match {
        n > 8u64 -> n - 8u64,
        _ -> 0u64
    };
    transition {
        stack_slots > 536870911u64 -> 0u64,
        _ -> accept_params(params)
    }
}
machine main() -> u8 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    match check_bool_match(@a[..]) == 3u64 && check_guarded_match(@a[..]) == 3u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
sat_sub_match_tight_cap_bad = sat_sub_match_ceiling_ok.replace(
    "requires shapes.length <= 536870919u64",
    "requires shapes.length <= 536870918u64",
)
sat_sub_match_unguarded_fallback_bad = """
machine accept_params(shapes: @[u64]) -> u64 requires shapes.length <= 536870919u64 { shapes.length }
machine check_bad(params: @[u64], flag: bool) -> u64 {
    let n: u64 = params.length;
    let stack_slots: u64 = match flag && n > 8u64 {
        true -> n - 8u64,
        false -> 0u64
    };
    transition {
        stack_slots > 536870911u64 -> 0u64,
        _ -> accept_params(params)
    }
}
machine main() -> u8 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    match check_bad(@a[..], false) == 3u64 { true -> 42u8, _ -> 1u8 }
}
"""
sat_sub_match_mutated_bad = """
machine accept_u64(v: u64) -> u64 requires v <= 20u64 { v }
machine check_bad(init: u64) -> u64 {
    mutable x: u64 = init;
    let s: u64 = match x > 8u64 {
        true -> x - 8u64,
        false -> 0u64
    };
    x = 100u64;
    transition {
        s > 12u64 -> 0u64,
        _ -> accept_u64(x)
    }
}
machine main() -> u8 {
    match check_bad(5u64) == 100u64 { true -> 42u8, _ -> 1u8 }
}
"""

exit_not_equal_ok = """
data Input [copy] { function_count: u64; }
data Out [copy] { function_count: u64; }
machine helper(x: u64) -> u8 { match x == 0u64 { true -> 0u8, _ -> 1u8 } }
machine seal(input: @Input, out: @mutable Out) -> u8
    requires input.function_count <= 16u64
    ensures result != 0u8 || out.function_count <= 16u64
{
    let status: u8 = helper(input.function_count);
    transition status == 0u8 {
        true -> {
            out.function_count = input.function_count;
            0u8
        },
        _ -> status
    }
}
machine not_three(x: u8) -> u8
    ensures result != 3u8
{
    transition x == 3u8 {
        true -> 4u8,
        _ -> x
    }
}
machine main() -> u8 {
    let i0: Input = Input { function_count: 0u64 };
    let i1: Input = Input { function_count: 9u64 };
    mutable out: Out = Out { function_count: 99u64 };
    let r0: u8 = seal(@i0, @mutable out);
    let r1: u8 = seal(@i1, @mutable out);
    let r2: u8 = not_three(3u8);
    let r3: u8 = not_three(7u8);
    match r0 == 0u8 && out.function_count == 0u64 && r1 == 1u8 && r2 == 4u8 && r3 == 7u8 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
exit_not_equal_unbounded_field_bad = exit_not_equal_ok.replace(
    "requires input.function_count <= 16u64",
    "requires input.function_count <= 17u64",
)
exit_not_equal_wrong_sentinel_bad = exit_not_equal_ok.replace(
    "transition status == 0u8 {",
    "transition status == 1u8 {",
)
exit_not_equal_overwritten_field_bad = exit_not_equal_ok.replace(
    "out.function_count = input.function_count;",
    "out.function_count = 99u64;",
)

result_field_diff_slice_ok = """
data Meta [copy] { type_count: u64; dense_count: u64; }
machine extend_meta(meta: Meta, total_len: u64, next_dense: u64, sparse: @[u64]) -> Meta
    requires meta.dense_count <= meta.type_count
    requires meta.type_count - meta.dense_count <= sparse.length
    ensures result.dense_count <= result.type_count
    ensures result.type_count - result.dense_count <= sparse.length
{
    let capacity_available: bool = next_dense <= total_len && total_len - next_dense <= sparse.length;
    match capacity_available {
        false -> Meta { type_count: meta.type_count, dense_count: meta.dense_count },
        true -> Meta { type_count: total_len, dense_count: next_dense }
    }
}
machine main() -> u8 {
    let sp: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    let s: @[u64] = @sp[..];
    let m0: Meta = Meta { type_count: 5u64, dense_count: 3u64 };
    match m0.dense_count <= m0.type_count && m0.type_count - m0.dense_count <= s.length {
        true -> {
            let r1: Meta = extend_meta(m0, 10u64, 7u64, s);
            let r2: Meta = extend_meta(m0, 20u64, 2u64, s);
            match r1.type_count == 10u64 && r1.dense_count == 7u64 && r2.type_count == 5u64 && r2.dense_count == 3u64 {
                true -> 42u8,
                _ -> 1u8
            }
        },
        _ -> 1u8
    }
}
"""
result_field_diff_missing_req_bad = result_field_diff_slice_ok.replace(
    "requires meta.type_count - meta.dense_count <= sparse.length",
    "",
)
result_field_diff_swapped_bad = result_field_diff_slice_ok.replace(
    "true -> Meta { type_count: total_len, dense_count: next_dense }",
    "true -> Meta { type_count: next_dense, dense_count: total_len }",
)
result_field_diff_nonstrict_bad = result_field_diff_slice_ok.replace(
    "ensures result.type_count - result.dense_count <= sparse.length",
    "ensures result.type_count - result.dense_count < sparse.length",
)
result_field_diff_wrong_slice_bad = """
data Meta [copy] { type_count: u64; dense_count: u64; }
machine extend_bad(meta: Meta, total_len: u64, next_dense: u64, sparse: @[u64], other: @[u64]) -> Meta
    requires meta.dense_count <= meta.type_count
    requires meta.type_count - meta.dense_count <= sparse.length
    ensures result.type_count - result.dense_count <= sparse.length
{
    let ok: bool = next_dense <= total_len && total_len - next_dense <= other.length;
    match ok {
        false -> Meta { type_count: meta.type_count, dense_count: meta.dense_count },
        true -> Meta { type_count: total_len, dense_count: next_dense }
    }
}
machine main() -> u8 {
    let sp: [u64; 1] = [1u64];
    let ot: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    let s: @[u64] = @sp[..];
    let m0: Meta = Meta { type_count: 1u64, dense_count: 1u64 };
    match m0.dense_count <= m0.type_count && m0.type_count - m0.dense_count <= s.length {
        true -> {
            let r: Meta = extend_bad(m0, 5u64, 1u64, s, @ot[..]);
            match r.type_count == 5u64 { true -> 42u8, _ -> 1u8 }
        },
        _ -> 1u8
    }
}
"""

equation_add_const_slice_ok = """
machine record_next(fs: @[u64], i: u64, seen: @mutable [u64], seen_len: u64) -> u64
    requires i <= fs.length && seen_len <= seen.length
{ seen_len }
machine walk(fs: @[u64], i: u64, seen: @mutable [u64], seen_len: u64) -> u64
    requires i <= fs.length && fs.length <= 32u64 && seen_len <= seen.length && seen.length == 33u64 && seen_len == i + 1u64
{
    transition i < fs.length {
        true -> {
            seen[seen_len] = fs[i];
            record_next(fs, i + 1u64, seen, seen_len + 1u64)
        },
        _ -> seen_len
    }
}
machine main() -> u8 {
    let fs: [u64; 3] = [10u64, 20u64, 30u64];
    mutable seen: [u64; 33] = [
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64
    ];
    let count: u64 = walk(@fs[..], 0u64, @mutable seen[..], 1u64);
    match count == 2u64 && seen[1] == 10u64 { true -> 42u8, _ -> 1u8 }
}
"""
equation_add_const_short_slice_bad = equation_add_const_slice_ok.replace(
    "seen.length == 33u64",
    "seen.length == 32u64",
)
equation_add_const_missing_guard_bad = """
machine bad_walk(fs: @[u64], i: u64, seen: @mutable [u64], seen_len: u64) -> u64
    requires i <= fs.length && fs.length <= 32u64 && seen_len <= seen.length && seen.length == 33u64 && seen_len == i + 1u64
{
    seen[seen_len] = 1u64;
    seen_len
}
machine main() -> u8 {
    let fs: [u64; 3] = [1u64, 2u64, 3u64];
    mutable seen: [u64; 33] = [
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64,
        0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64
    ];
    match bad_walk(@fs[..], 0u64, @mutable seen[..], 1u64) == 1u64 { true -> 42u8, _ -> 1u8 }
}
"""
equation_add_const_larger_offset_bad = equation_add_const_slice_ok.replace(
    "seen_len == i + 1u64",
    "seen_len == i + 2u64",
)

zero_local_record_ok = """
data Header {
    count: u64;
    limit: u64;
    tag: u64;
}
machine check_header(input: @Header) -> u8
    requires input.count <= 16u64 && input.limit <= 32u64
{
    match input.count == 0u64 && input.limit == 0u64 && input.tag == 7u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
machine main() -> u8 {
    mutable empty_in: Header;
    empty_in.tag = 7u64;
    check_header(@empty_in)
}
"""
zero_local_record_mutated_field_bad = zero_local_record_ok.replace(
    "empty_in.tag = 7u64;",
    "empty_in.count = 99u64;",
)
zero_local_record_mutated_call_bad = """
data Header {
    count: u64;
    limit: u64;
    tag: u64;
}
machine clobber(h: @mutable Header) {
    h.count = 99u64;
}
machine check_header(input: @Header) -> u8
    requires input.count <= 16u64 && input.limit <= 32u64
{ 42u8 }
machine main() -> u8 {
    mutable empty_in: Header;
    clobber(@mutable empty_in);
    check_header(@empty_in)
}
"""
zero_local_record_positive_min_bad = """
data Header {
    count: u64;
    limit: u64;
}
machine check_pos(input: @Header) -> u8
    requires input.count >= 1u64
{ 42u8 }
machine main() -> u8 {
    mutable empty_in: Header;
    check_pos(@empty_in)
}
"""

call_upper_ne_slice_ok = """
data Meta {
    type_count: u64;
    other_count: u64;
}
machine find_index(count: u64, target: u64) -> u64
    ensures result <= count
{
    transition target < count {
        true -> target,
        _ -> count
    }
}
machine query(meta: Meta, flags: @[bool], target: u64) -> u8
    requires meta.type_count <= flags.length
{
    let index: u64 = find_index(meta.type_count, target);
    transition {
        index == meta.type_count -> 1u8,
        flags[index] -> 42u8,
        _ -> 2u8
    }
}
machine main() -> u8 {
    let flags: [bool; 3] = [false, true, false];
    let meta: Meta = Meta { type_count: 3u64, other_count: 2u64 };
    query(meta, @flags[..], 1u64)
}
"""
call_upper_ne_missing_guard_bad = call_upper_ne_slice_ok.replace(
    "index == meta.type_count -> 1u8,\n        ",
    "",
)
call_upper_ne_wrong_field_bad = call_upper_ne_slice_ok.replace(
    "index == meta.type_count -> 1u8,",
    "index == meta.other_count -> 1u8,",
)
call_upper_ne_missing_req_bad = call_upper_ne_slice_ok.replace(
    "requires meta.type_count <= flags.length",
    "",
)

equation_inc_shift_ok = """
machine walk_rec(fs: @[u64], i: u64, seen: @mutable [u64], seen_len: u64) -> u64
    requires i <= fs.length && fs.length <= 32u64 && seen_len <= seen.length && seen.length == 33u64 && seen_len == i + 1u64
    terminates by fs.length - i
{
    transition i < fs.length {
        true -> {
            seen[seen_len] = fs[i];
            walk_rec(fs, i + 1u64, seen, seen_len + 1u64)
        },
        _ -> seen_len
    }
}
machine main() -> u8 {
    let fs: [u64; 3] = [10u64, 20u64, 30u64];
    mutable seen: [u64; 33];
    let total: u64 = walk_rec(@fs[..], 0u64, @mutable seen[..], 1u64);
    match total == 4u64 && seen[1] == 10u64 && seen[2] == 20u64 && seen[3] == 30u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
equation_inc_wrong_step_bad = equation_inc_shift_ok.replace(
    "walk_rec(fs, i + 1u64, seen, seen_len + 1u64)",
    "walk_rec(fs, i + 1u64, seen, seen_len + 2u64)",
)
equation_inc_wrapping_bad = equation_inc_shift_ok.replace(
    "walk_rec(fs, i + 1u64, seen, seen_len + 1u64)",
    "walk_rec(fs, i +% 1u64, seen, seen_len + 1u64)",
)
equation_inc_mutated_lhs_bad = """
machine walk_rec(fs: @[u64], i: u64, seen: @mutable [u64], seen_len: u64) -> u64
    requires i <= fs.length && fs.length <= 32u64 && seen_len <= seen.length && seen.length == 33u64 && seen_len == i + 1u64
    terminates by fs.length - i
{
    transition i < fs.length {
        true -> {
            mutable cur: u64 = seen_len;
            cur = 0u64;
            walk_rec(fs, i + 1u64, seen, cur + 1u64)
        },
        _ -> seen_len
    }
}
machine main() -> u8 {
    let fs: [u64; 3] = [10u64, 20u64, 30u64];
    mutable seen: [u64; 33];
    match walk_rec(@fs[..], 0u64, @mutable seen[..], 1u64) == 4u64 { true -> 42u8, _ -> 1u8 }
}
"""

signed_neg_add_pos_ok = """
machine abs_m1_if_neg(v: i64) -> u64 {
    match v < 0i64 {
        true -> {
            let neg_m1: i64 = -(v + 1i64);
            neg_m1 as u64
        },
        false -> v as u64
    }
}
machine main() -> u8 {
    let min_i64: i64 = -9223372036854775807i64 - 1i64;
    let a: u64 = abs_m1_if_neg(min_i64);
    let b: u64 = abs_m1_if_neg(-5i64);
    let c: u64 = abs_m1_if_neg(7i64);
    match a == 9223372036854775807u64 && b == 4u64 && c == 7u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
signed_neg_add_zero_bad = signed_neg_add_pos_ok.replace(
    "-(v + 1i64)",
    "-(v + 0i64)",
)
signed_neg_wrapping_add_bad = signed_neg_add_pos_ok.replace(
    "-(v + 1i64)",
    "-(v +% 1i64)",
)
signed_neg_direct_bad = signed_neg_add_pos_ok.replace(
    "-(v + 1i64)",
    "-v",
)

cond_entry_slice_floor_ok = """
machine hosted_fill(out: @mutable [u64]) -> u64
    requires out.length >= 4u64
    ensures result <= 4u64
{
    out[0] = 10u64;
    4u64
}
machine fill_clobbers(policy: u8, out: @mutable [u64]) -> u64
    requires out.length >= 4u64 && (policy != 1u8 || out.length >= 8u64)
    ensures result <= out.length
{
    transition policy == 1u8 {
        true -> {
            out[7] = 42u64;
            8u64
        },
        false -> hosted_fill(out)
    }
}
machine main() -> u8 {
    mutable buf: [u64; 8];
    let n: u64 = fill_clobbers(1u8, @mutable buf[..]);
    let m: u64 = fill_clobbers(0u8, @mutable buf[0u64..4u64]);
    match n == 8u64 && m == 4u64 && buf[7] == 42u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
cond_entry_slice_floor_wrong_branch_bad = cond_entry_slice_floor_ok.replace(
    "false -> hosted_fill(out)",
    "false -> 8u64",
)
cond_entry_slice_floor_too_large_bad = cond_entry_slice_floor_ok.replace(
    "out[7] = 42u64;\n            8u64",
    "out[7] = 42u64;\n            9u64",
)
cond_entry_slice_floor_wrong_flag_bad = cond_entry_slice_floor_ok.replace(
    "transition policy == 1u8 {",
    "transition policy == 2u8 {",
)
cond_entry_slice_floor_strict_bad = cond_entry_slice_floor_ok.replace(
    "ensures result <= out.length",
    "ensures result < out.length",
)
cond_entry_slice_floor_call_too_large_bad = cond_entry_slice_floor_ok.replace(
    "ensures result <= 4u64",
    "ensures result <= 5u64",
)

result_param_diff_clamp_ok = """
const PAGE_CAP: u64 = 4u64;
machine clamp_len(raw: u64) -> u64
    ensures result <= PAGE_CAP
{
    match raw <= PAGE_CAP { true -> raw, _ -> PAGE_CAP }
}
machine clamp_span(raw: u64, base: u64, slice_len: u64) -> u64
    requires base <= slice_len
    ensures result <= PAGE_CAP && result <= slice_len - base
{
    let clamped: u64 = clamp_len(raw);
    let rem: u64 = slice_len - base;
    match clamped <= rem {
        true -> clamped,
        _ -> rem
    }
}
machine sum_span(entries: @[u64], base: u64, span: u64, i: u64, acc: u64) -> u64
    requires i <= span && base <= entries.length && span <= entries.length - base
    terminates by span - i
{
    transition i < span {
        true -> sum_span(entries, base, span, i + 1u64, acc +| entries[base + i]),
        _ -> acc
    }
}
machine run_sum(entries: @[u64], base: u64) -> u64
    requires base <= entries.length
{
    let span: u64 = clamp_span(10u64, base, entries.length);
    sum_span(entries, base, span, 0u64, 0u64)
}
machine main() -> u8 {
    let entries: [u64; 5] = [1u64, 2u64, 10u64, 12u64, 20u64];
    let total: u64 = run_sum(@entries[..], 2u64);
    match total == 42u64 {
        true -> 42u8,
        _ -> 1u8
    }
}
"""
result_param_diff_missing_req_bad = result_param_diff_clamp_ok.replace(
    "requires base <= slice_len\n    ",
    "",
)
result_param_diff_strict_bad = result_param_diff_clamp_ok.replace(
    "ensures result <= PAGE_CAP && result <= slice_len - base",
    "ensures result <= PAGE_CAP && result < slice_len - base",
)
result_param_diff_swapped_bad = result_param_diff_clamp_ok.replace(
    "let rem: u64 = slice_len - base;",
    "let rem: u64 = base;",
)
result_param_diff_wrong_arg_bad = result_param_diff_clamp_ok.replace(
    "sum_span(entries, base, span, 0u64, 0u64)",
    "match base < entries.length { true -> sum_span(entries, base + 1u64, span, 0u64, 0u64), _ -> 0u64 }",
)
result_param_diff_unclamped_arm_bad = result_param_diff_clamp_ok.replace(
    "true -> clamped,\n        _ -> rem",
    "true -> clamped,\n        _ -> clamped",
)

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
        ("projected-read-ceiling", projected_read_ceiling_ok, 42),
        ("sat-sub-match-ceiling", sat_sub_match_ceiling_ok, 42),
        ("exit-not-equal-disjunction", exit_not_equal_ok, 42),
        ("result-field-diff-slice-ensures", result_field_diff_slice_ok, 42),
        ("equation-add-const-slice-index", equation_add_const_slice_ok, 42),
        ("zero-local-record-arg", zero_local_record_ok, 42),
        ("call-upper-ne-slice-index", call_upper_ne_slice_ok, 42),
        ("equation-increment-shift-rec", equation_inc_shift_ok, 42),
        ("signed-neg-add-pos", signed_neg_add_pos_ok, 42),
        ("cond-entry-slice-floor-exit", cond_entry_slice_floor_ok, 42),
        ("result-param-diff-clamp", result_param_diff_clamp_ok, 42),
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
        ("projected-read-wrong-slice", projected_read_wrong_slice_bad, 2),
        ("projected-read-mutated-index", projected_read_mutated_index_bad, 2),
        ("projected-read-mutated-slice", projected_read_mutated_slice_bad, 2),
        ("projected-read-loose-guard", projected_read_loose_guard_bad, 2),
        ("sat-sub-match-tight-cap", sat_sub_match_tight_cap_bad, 2),
        ("sat-sub-match-unguarded-fallback", sat_sub_match_unguarded_fallback_bad, 2),
        ("sat-sub-match-mutated-var", sat_sub_match_mutated_bad, 2),
        ("exit-not-equal-unbounded-field", exit_not_equal_unbounded_field_bad, 2),
        ("exit-not-equal-wrong-sentinel", exit_not_equal_wrong_sentinel_bad, 2),
        ("exit-not-equal-overwritten-field", exit_not_equal_overwritten_field_bad, 1),
        ("result-field-diff-missing-req", result_field_diff_missing_req_bad, 2),
        ("result-field-diff-swapped-fields", result_field_diff_swapped_bad, 2),
        ("result-field-diff-nonstrict-for-strict", result_field_diff_nonstrict_bad, 2),
        ("result-field-diff-wrong-slice", result_field_diff_wrong_slice_bad, 2),
        ("equation-add-const-short-slice", equation_add_const_short_slice_bad, 2),
        ("equation-add-const-missing-guard", equation_add_const_missing_guard_bad, 2),
        ("equation-add-const-larger-offset", equation_add_const_larger_offset_bad, 2),
        ("zero-local-record-mutated-field", zero_local_record_mutated_field_bad, 2),
        ("zero-local-record-mutated-call", zero_local_record_mutated_call_bad, 2),
        ("zero-local-record-positive-min", zero_local_record_positive_min_bad, 2),
        ("call-upper-ne-missing-guard", call_upper_ne_missing_guard_bad, 2),
        ("call-upper-ne-wrong-field", call_upper_ne_wrong_field_bad, 2),
        ("call-upper-ne-missing-req", call_upper_ne_missing_req_bad, 2),
        ("equation-inc-wrong-step", equation_inc_wrong_step_bad, 2),
        ("equation-inc-wrapping", equation_inc_wrapping_bad, 2),
        ("equation-inc-mutated-lhs", equation_inc_mutated_lhs_bad, 2),
        ("signed-neg-add-zero", signed_neg_add_zero_bad, 2),
        ("signed-neg-wrapping-add", signed_neg_wrapping_add_bad, 2),
        ("signed-neg-direct", signed_neg_direct_bad, 2),
        ("cond-entry-slice-floor-wrong-branch", cond_entry_slice_floor_wrong_branch_bad, 2),
        ("cond-entry-slice-floor-too-large", cond_entry_slice_floor_too_large_bad, 2),
        ("cond-entry-slice-floor-wrong-flag", cond_entry_slice_floor_wrong_flag_bad, 2),
        ("cond-entry-slice-floor-strict", cond_entry_slice_floor_strict_bad, 2),
        ("cond-entry-slice-floor-call-too-large", cond_entry_slice_floor_call_too_large_bad, 2),
        ("result-param-diff-missing-req", result_param_diff_missing_req_bad, 2),
        ("result-param-diff-strict", result_param_diff_strict_bad, 2),
        ("result-param-diff-swapped", result_param_diff_swapped_bad, 2),
        ("result-param-diff-wrong-arg", result_param_diff_wrong_arg_bad, 2),
        ("result-param-diff-unclamped-arm", result_param_diff_unclamped_arm_bad, 2),
    ])
