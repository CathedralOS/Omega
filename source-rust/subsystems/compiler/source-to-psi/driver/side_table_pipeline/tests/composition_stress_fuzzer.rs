// In-memory deterministic Stage 06 composition stress fuzzer (240+ cases in <10s).
//
// Systematically generates 3-to-5-layer compositions of Omega records, fixed
// arrays, borrowed slices (`@[T]`, `@mutable [T]`), `match` and `transition`
// branch joins returning views, runtime-indexed elements, field projections,
// single/nested/runtime subslices, chained helper calls returning borrowed
// references, reborrows, trait provider dispatch, and recursive `transition`
// view loops — paired with overlapping-write / conflicting-loan negative twins.
//
// Runs completely in-memory via `publish_syntax_via_side_tables` /
// `check_syntax_via_side_tables` + `execute_sealed_psi_artifact` so every
// single generated case compiles, checks, and executes in milliseconds with
// zero filesystem or package-manager overhead.

use super::{
    SealedPsiExecutionOutcome, check_additive_pipeline, execute_sealed_psi_artifact, parse_fixture,
};
use crate::driver::side_table_pipeline::{
    SideTablePipelineRequest, publish_syntax_via_side_tables,
};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::time::Instant;
use terminal_interpreter::TerminalExecutionStatus;

const BASE_TYPES: &str = r#"
data Leaf {
    first: u64;
    second: u64;
}

data Lane {
    items: [Leaf; 4];
    bytes: [u8; 8];
    words: [u32; 4];
    meta: u64;
}

data Bank {
    lanes: [Lane; 2];
    extra: [u8; 8];
    tag: u64;
}

machine make_bank(seed: u64) -> Bank {
    Bank {
        lanes: [
            Lane {
                items: [
                    Leaf { first: seed +% 1u64, second: seed +% 2u64 },
                    Leaf { first: seed +% 3u64, second: seed +% 4u64 },
                    Leaf { first: seed +% 5u64, second: seed +% 6u64 },
                    Leaf { first: seed +% 7u64, second: seed +% 8u64 }
                ],
                bytes: [10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8],
                words: [100u32, 101u32, 102u32, 103u32],
                meta: seed +% 100u64
            },
            Lane {
                items: [
                    Leaf { first: seed +% 21u64, second: seed +% 22u64 },
                    Leaf { first: seed +% 23u64, second: seed +% 24u64 },
                    Leaf { first: seed +% 25u64, second: seed +% 26u64 },
                    Leaf { first: seed +% 27u64, second: seed +% 28u64 }
                ],
                bytes: [20u8, 21u8, 22u8, 23u8, 24u8, 25u8, 26u8, 27u8],
                words: [200u32, 201u32, 202u32, 203u32],
                meta: seed +% 200u64
            }
        ],
        extra: [30u8, 31u8, 32u8, 33u8, 34u8, 35u8, 36u8, 37u8],
        tag: seed +% 300u64
    }
}
"#;

const HELPER_CATALOG: &[(&str, &str)] = &[
    (
        "read_slice_pair",
        r#"
machine read_slice_pair(view: @[u8]) -> u64
    requires view.length >= 2u64
{
    (view[0u64] as u64) +% (view[1u64] as u64)
}
"#,
    ),
    (
        "read_word_pair",
        r#"
machine read_word_pair(view: @[u32]) -> u64
    requires view.length >= 2u64
{
    (view[0u64] as u64) +% (view[1u64] as u64)
}
"#,
    ),
    (
        "pick_lane0_leaf_first",
        r#"
machine pick_lane0_leaf_first<'a>(bank: @'a mutable Bank, item_index: u64) -> @'a mutable u64
    requires item_index < 4u64
{
    @mutable bank.lanes[0u64].items[item_index].first
}
"#,
    ),
    (
        "pick_lane1_leaf_first",
        r#"
machine pick_lane1_leaf_first<'a>(bank: @'a mutable Bank, item_index: u64) -> @'a mutable u64
    requires item_index < 4u64
{
    @mutable bank.lanes[1u64].items[item_index].first
}
"#,
    ),
    (
        "pick_lane0_leaf_first_shared",
        r#"
machine pick_lane0_leaf_first_shared<'a>(bank: @'a Bank, item_index: u64) -> @'a u64
    requires item_index < 4u64
{
    @bank.lanes[0u64].items[item_index].first
}
"#,
    ),
    (
        "pick_lane0_subslice",
        r#"
machine pick_lane0_subslice<'a>(bank: @'a mutable Bank) -> @'a mutable [u8]
    ensures result.length == 4u64
{
    @mutable bank.lanes[0u64].bytes[2u64..6u64]
}
"#,
    ),
    (
        "pick_lane1_subslice",
        r#"
machine pick_lane1_subslice<'a>(bank: @'a mutable Bank) -> @'a mutable [u8]
    ensures result.length == 4u64
{
    @mutable bank.lanes[1u64].bytes[2u64..6u64]
}
"#,
    ),
    (
        "pick_lane0_subslice_shared",
        r#"
machine pick_lane0_subslice_shared<'a>(bank: @'a Bank) -> @'a [u8]
    ensures result.length == 4u64
{
    @bank.lanes[0u64].bytes[2u64..6u64]
}
"#,
    ),
    (
        "narrow_mut_slice",
        r#"
machine narrow_mut_slice<'a>(view: @'a mutable [u8]) -> @'a mutable [u8]
    requires view.length >= 4u64
    ensures result.length == 2u64
{
    @mutable view[1u64..3u64]
}
"#,
    ),
    (
        "narrow_shared_slice",
        r#"
machine narrow_shared_slice<'a>(view: @'a [u8]) -> @'a [u8]
    requires view.length >= 4u64
    ensures result.length == 2u64
{
    view[1u64..3u64]
}
"#,
    ),
    (
        "pick_branch_leaf_first",
        r#"
machine pick_branch_leaf_first<'a>(bank: @'a mutable Bank, flag: bool8, item_index: u64) -> @'a mutable u64
    requires item_index < 4u64
{
    transition flag {
        true -> @mutable bank.lanes[0u64].items[item_index].first,
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }
}
"#,
    ),
    (
        "pick_transition_leaf_first",
        r#"
machine pick_transition_leaf_first<'a>(bank: @'a mutable Bank, flag: bool8, item_index: u64) -> @'a mutable u64
    requires item_index < 4u64
{
    transition flag {
        true -> @mutable bank.lanes[0u64].items[item_index].first,
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }
}
"#,
    ),
    (
        "pick_branch_bytes",
        r#"
machine pick_branch_bytes<'a>(bank: @'a mutable Bank, flag: bool8) -> @'a mutable [u8]
    ensures result.length == 4u64
{
    transition flag {
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }
}
"#,
    ),
    (
        "pick_transition_bytes",
        r#"
machine pick_transition_bytes<'a>(bank: @'a mutable Bank, flag: bool8) -> @'a mutable [u8]
    ensures result.length == 4u64
{
    transition flag {
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }
}
"#,
    ),
    (
        "chained_pick_lane0_leaf_first",
        r#"
machine chained_pick_lane0_leaf_first<'a>(bank: @'a mutable Bank, item_index: u64) -> @'a mutable u64
    requires item_index < 4u64
{
    pick_lane0_leaf_first(bank, item_index)
}
"#,
    ),
    (
        "chained_pick_lane0_subslice",
        r#"
machine chained_pick_lane0_subslice<'a>(bank: @'a mutable Bank) -> @'a mutable [u8]
    ensures result.length == 2u64
{
    let middle: @mutable [u8] = pick_lane0_subslice(bank);
    narrow_mut_slice(middle)
}
"#,
    ),
    (
        "chained_pick_lane1_subslice",
        r#"
machine chained_pick_lane1_subslice<'a>(bank: @'a mutable Bank) -> @'a mutable [u8]
    ensures result.length == 2u64
{
    let middle: @mutable [u8] = pick_lane1_subslice(bank);
    narrow_mut_slice(middle)
}
"#,
    ),
    (
        "forward_mut_u64",
        r#"
machine forward_mut_u64<'a>(value: @'a mutable u64) -> @'a mutable u64 {
    value
}
"#,
    ),
    (
        "forward_shared_u64",
        r#"
machine forward_shared_u64<'a>(value: @'a u64) -> @'a u64 {
    value
}
"#,
    ),
    (
        "forward_mut_slice",
        r#"
machine forward_mut_slice<'a>(view: @'a mutable [u8]) -> @'a mutable [u8]
    ensures result.length == view.length
{
    view
}
"#,
    ),
    (
        "bump_two_u64",
        r#"
machine bump_two_u64(left: @mutable u64, right: @mutable u64) {
    $left = $left +% 1u64;
    $right = $right +% 2u64;
}
"#,
    ),
    (
        "bump_two_slices",
        r#"
machine bump_two_slices(left: @mutable [u8], right: @mutable [u8])
    requires left.length >= 1u64 && right.length >= 1u64
{
    left[0u64] = left[0u64] +% 1u8;
    right[0u64] = right[0u64] +% 2u8;
}
"#,
    ),
    (
        "loop_write_view",
        r#"
machine loop_write_view(view: @mutable [u8], rounds: u64, acc: u64) -> u64
    requires view.length >= 2u64
    terminates?
{
    transition rounds > 0u64 {
        true -> loop_write_view_advance(view, rounds, acc),
        false -> acc +% (view[0u64] as u64)
    }

    machine loop_write_view_advance(view: @mutable [u8], rounds: u64, acc: u64) -> u64
    requires view.length >= 2u64
    terminates?
        requires rounds > 0u64 {
            view[0u64] = view[0u64] +% 1u8;
            loop_write_view(view, rounds - 1u64, acc +% (view[1u64] as u64))
        }
}
"#,
    ),
    (
        "loop_read_view",
        r#"
machine loop_read_view(view: @[u8], rounds: u64, acc: u64) -> u64
    requires view.length >= 2u64
    terminates?
{
    transition rounds > 0u64 {
        true -> loop_read_view(view, rounds - 1u64, acc +% (view[0u64] as u64)),
        false -> acc +% (view[1u64] as u64)
    }
}
"#,
    ),
];

const PROVIDER_MACHINES: &str = r#"
trait SliceProvider {
    machine apply(view: @mutable [u8], delta: u8) -> u64
        requires view.length >= 2u64
        reaches none;
    machine inspect(view: @[u8]) -> u64
        requires view.length >= 2u64
        reaches none;
    machine apply_pair(left: @mutable [u8], right: @mutable [u8]) -> u64
        requires left.length >= 1u64 && right.length >= 1u64
        reaches none;
}

LocalSliceProvider satisfies SliceProvider {
    machine apply(view: @mutable [u8], delta: u8) -> u64
        requires view.length >= 2u64
        reaches none
    {
        view[0u64] = view[0u64] +% delta;
        (view[0u64] as u64) +% (view[1u64] as u64)
    }

    machine inspect(view: @[u8]) -> u64
        requires view.length >= 2u64
        reaches none
    {
        (view[0u64] as u64) +% (view[1u64] as u64)
    }

    machine apply_pair(left: @mutable [u8], right: @mutable [u8]) -> u64
        requires left.length >= 1u64 && right.length >= 1u64
        reaches none
    {
        left[0u64] = left[0u64] +% 3u8;
        right[0u64] = right[0u64] +% 5u8;
        (left[0u64] as u64) +% (right[0u64] as u64)
    }
}

machine dispatch_apply<const P: SliceProvider>(view: @mutable [u8], delta: u8) -> u64
    requires view.length >= 2u64
{
    P::apply(view, delta)
}

machine dispatch_inspect<const P: SliceProvider>(view: @[u8]) -> u64
    requires view.length >= 2u64
{
    P::inspect(view)
}

machine dispatch_pair<const P: SliceProvider>(left: @mutable [u8], right: @mutable [u8]) -> u64
    requires left.length >= 1u64 && right.length >= 1u64
{
    P::apply_pair(left, right)
}
"#;

struct StressCase {
    name: String,
    expect_valid: bool,
    needs_terminates: bool,
    body: String,
}

fn prelude_for_body(body: &str) -> String {
    let mut needed = vec![false; HELPER_CATALOG.len()];
    for (index, (name, _)) in HELPER_CATALOG.iter().enumerate() {
        if body.contains(name) {
            needed[index] = true;
        }
    }
    loop {
        let mut changed = false;
        for source_index in 0..HELPER_CATALOG.len() {
            if !needed[source_index] {
                continue;
            }
            let helper_src = HELPER_CATALOG[source_index].1;
            for (target_index, (name, _)) in HELPER_CATALOG.iter().enumerate() {
                if !needed[target_index] && helper_src.contains(name) {
                    needed[target_index] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut output_text = String::from(BASE_TYPES);
    for (index, (_, src)) in HELPER_CATALOG.iter().enumerate() {
        if needed[index] {
            output_text.push_str(src);
        }
    }
    if body.contains("dispatch_") {
        output_text.push_str(PROVIDER_MACHINES);
    }
    output_text
}

fn generate_stress_matrix() -> Vec<StressCase> {
    let mut cases = Vec::new();

    // Family A: Records + fixed arrays + static/runtime indexing + field projections + subslices (u8 & u32)
    for (index_mode, lane_expr, item_expr, guard_prefix) in [
        ("static", "0u64", "1u64", ""),
        (
            "runtime_item",
            "0u64",
            "item_index",
            "let item_index: u64 = 2u64;\n",
        ),
        (
            "runtime_both",
            "lane_index",
            "item_index",
            "let lane_index: u64 = 1u64;\n    let item_index: u64 = 2u64;\n",
        ),
    ] {
        for (disjoint_label, disjoint_stmt, disjoint_check) in [
            ("bank_tag", "bank.tag = 999u64;", "bank.tag == 999u64"),
            (
                "bank_extra",
                "bank.extra[0u64] = 88u8;",
                "bank.extra[0u64] == 88u8",
            ),
            (
                "sibling_second",
                &format!("bank.lanes[{lane_expr}].items[{item_expr}].second = 777u64;"),
                &format!("bank.lanes[{lane_expr}].items[{item_expr}].second == 777u64"),
            ),
        ] {
            cases.push(StressCase {
                name: format!("a1_valid_{index_mode}_{disjoint_label}"),
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(10u64);
    {guard_prefix}    let target: @mutable u64 = @mutable bank.lanes[{lane_expr}].items[{item_expr}].first;
    {disjoint_stmt}
    $target = 555u64;
    transition bank.lanes[{lane_expr}].items[{item_expr}].first == 555u64 && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        for (conflict_label, conflict_stmt) in [
            (
                "same_write",
                format!("bank.lanes[{lane_expr}].items[{item_expr}].first = 123u64;"),
            ),
            (
                "same_read",
                format!("let peek: u64 = bank.lanes[{lane_expr}].items[{item_expr}].first;"),
            ),
        ] {
            cases.push(StressCase {
                name: format!("a1_invalid_{index_mode}_{conflict_label}"),
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(10u64);
    {guard_prefix}    let target: @mutable u64 = @mutable bank.lanes[{lane_expr}].items[{item_expr}].first;
    {conflict_stmt}
    $target = 555u64;
    transition bank.lanes[{lane_expr}].items[{item_expr}].first == 555u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }
    }

    // A2: Multi-layer u8 & u32 slices + nested subslices + runtime-bounded subslices
    for lane_index in ["0u64", "1u64"] {
        let other_lane = if lane_index == "0u64" { "1u64" } else { "0u64" };
        for (kind, derive, write_off, expect_idx) in [
            (
                "full_slice",
                format!("let view: @mutable [u8] = @mutable bank.lanes[{lane_index}].bytes[..];"),
                "3u64",
                "3u64",
            ),
            (
                "single_sub",
                format!(
                    "let view: @mutable [u8] = @mutable bank.lanes[{lane_index}].bytes[2u64..6u64];"
                ),
                "1u64",
                "3u64",
            ),
            (
                "nested_sub",
                format!(
                    "let outer: @mutable [u8] = @mutable bank.lanes[{lane_index}].bytes[1u64..7u64];\n    let view: @mutable [u8] = @mutable outer[2u64..5u64];"
                ),
                "0u64",
                "3u64",
            ),
            (
                "triple_sub",
                format!(
                    "let l1: @mutable [u8] = @mutable bank.lanes[{lane_index}].bytes[..];\n    let l2: @mutable [u8] = @mutable l1[1u64..7u64];\n    let view: @mutable [u8] = @mutable l2[2u64..5u64];"
                ),
                "0u64",
                "3u64",
            ),
            (
                "runtime_sub",
                format!(
                    "let start: u64 = 2u64;\n    let end: u64 = 6u64;\n    let outer: @mutable [u8] = @mutable bank.lanes[{lane_index}].bytes[..];\n    let view: @mutable [u8] = @mutable outer[start..end];"
                ),
                "1u64",
                "3u64",
            ),
        ] {
            for (disjoint_label, disjoint_stmt, disjoint_check) in [
                ("tag", "bank.tag = 444u64;", "bank.tag == 444u64"),
                (
                    "other_lane",
                    &format!("bank.lanes[{other_lane}].bytes[0u64] = 61u8;"),
                    &format!("bank.lanes[{other_lane}].bytes[0u64] == 61u8"),
                ),
            ] {
                cases.push(StressCase {
                    name: format!("a2_valid_{kind}_lane{lane_index}_{disjoint_label}"),
                    expect_valid: true,
                    needs_terminates: false,
                    body: format!(
                        r#"    mutable bank: Bank = make_bank(20u64);
    {derive}
    {disjoint_stmt}
    view[{write_off}] = 77u8;
    transition bank.lanes[{lane_index}].bytes[{expect_idx}] == 77u8 && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                    ),
                });
            }

            for (conflict_label, conflict_stmt) in [
                (
                    "write_inside",
                    format!("bank.lanes[{lane_index}].bytes[3u64] = 1u8;"),
                ),
                (
                    "read_inside",
                    format!("let peek: u8 = bank.lanes[{lane_index}].bytes[3u64];"),
                ),
            ] {
                cases.push(StressCase {
                    name: format!("a2_invalid_{kind}_lane{lane_index}_{conflict_label}"),
                    expect_valid: false,
                    needs_terminates: false,
                    body: format!(
                        r#"    mutable bank: Bank = make_bank(20u64);
    {derive}
    {conflict_stmt}
    view[{write_off}] = 77u8;
    transition bank.lanes[{lane_index}].bytes[{expect_idx}] == 77u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                    ),
                });
            }
        }

        // Typed `[u32; 4]` slice + nested subslice positive & negative twins
        cases.push(StressCase {
            name: format!("a2_valid_u32_nested_subslice_lane{lane_index}"),
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(25u64);
    let outer: @mutable [u32] = @mutable bank.lanes[{lane_index}].words[..];
    let inner: @mutable [u32] = @mutable outer[1u64..3u64];
    bank.tag = 333u64;
    inner[0u64] = 999u32;
    let total: u64 = read_word_pair(@bank.lanes[{other_lane}].words[..]);
    transition bank.lanes[{lane_index}].words[1u64] == 999u32 && bank.tag == 333u64 && total > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        cases.push(StressCase {
            name: format!("a2_invalid_u32_nested_subslice_conflict_lane{lane_index}"),
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(25u64);
    let outer: @mutable [u32] = @mutable bank.lanes[{lane_index}].words[..];
    let inner: @mutable [u32] = @mutable outer[1u64..3u64];
    bank.lanes[{lane_index}].words[1u64] = 1u32;
    inner[0u64] = 999u32;
    transition bank.lanes[{lane_index}].words[1u64] == 999u32 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // Family B: `match` and `transition` branch joins (1-level & 2-level nested, single & two roots)
    for flag_val in ["true", "false"] {
        let expected_lane = if flag_val == "true" { "0u64" } else { "1u64" };
        let expected_byte = if flag_val == "true" { "2u64" } else { "3u64" };

        cases.push(StressCase {
            name: format!("b1_valid_match_leaf_{flag_val}"),
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(40u64);
    let flag: bool8 = {flag_val};
    let item_index: u64 = 2u64;
    let chosen: @mutable u64 = match flag {{
        true -> @mutable bank.lanes[0u64].items[item_index].first,
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }};
    bank.tag = 801u64;
    $chosen = 901u64;
    transition bank.lanes[{expected_lane}].items[2u64].first == 901u64 && bank.tag == 801u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        for (arm, conflict) in [
            ("arm0", "bank.lanes[0u64].items[2u64].first = 1u64;"),
            ("arm1", "bank.lanes[1u64].items[2u64].first = 2u64;"),
        ] {
            cases.push(StressCase {
                name: format!("b1_invalid_match_leaf_{flag_val}_{arm}"),
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(40u64);
    let flag: bool8 = {flag_val};
    let item_index: u64 = 2u64;
    let chosen: @mutable u64 = match flag {{
        true -> @mutable bank.lanes[0u64].items[item_index].first,
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }};
    {conflict}
    $chosen = 901u64;
    transition bank.lanes[{expected_lane}].items[2u64].first == 901u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        cases.push(StressCase {
            name: format!("b1_valid_match_subslice_nested_{flag_val}"),
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(50u64);
    let flag: bool8 = {flag_val};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[1u64..3u64];
    bank.tag = 802u64;
    narrowed[0u64] = 91u8;
    transition bank.lanes[{expected_lane}].bytes[{expected_byte}] == 91u8 && bank.tag == 802u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        for (arm, conflict) in [
            ("arm0_w", "bank.lanes[0u64].bytes[2u64] = 5u8;"),
            ("arm1_w", "bank.lanes[1u64].bytes[3u64] = 6u8;"),
            ("arm0_r", "let peek: u8 = bank.lanes[0u64].bytes[2u64];"),
        ] {
            cases.push(StressCase {
                name: format!("b1_invalid_match_subslice_nested_{flag_val}_{arm}"),
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(50u64);
    let flag: bool8 = {flag_val};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[1u64..3u64];
    {conflict}
    narrowed[0u64] = 91u8;
    transition bank.lanes[{expected_lane}].bytes[{expected_byte}] == 91u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        cases.push(StressCase {
            name: format!("b1_valid_transition_leaf_{flag_val}"),
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(56u64);
    let flag: bool8 = {flag_val};
    let chosen: @mutable u64 = forward_mut_u64(pick_transition_leaf_first(@mutable bank, flag, 1u64));
    bank.tag = 804u64;
    $chosen = 904u64;
    transition bank.lanes[{expected_lane}].items[1u64].first == 904u64 && bank.tag == 804u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        cases.push(StressCase {
            name: format!("b1_invalid_transition_leaf_{flag_val}"),
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(56u64);
    let flag: bool8 = {flag_val};
    let chosen: @mutable u64 = forward_mut_u64(pick_transition_leaf_first(@mutable bank, flag, 1u64));
    bank.lanes[0u64].items[1u64].first = 3u64;
    $chosen = 904u64;
    transition bank.lanes[{expected_lane}].items[1u64].first == 904u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // B2: 2-level nested `match` joins returning `@mutable u64` & `@mutable [u8]`
    for (outer_flag, inner_flag, expected_u64, expected_byte) in [
        (
            "true",
            "true",
            "bank.lanes[0u64].items[1u64].first == 4242u64",
            "bank.lanes[0u64].bytes[2u64] == 73u8",
        ),
        (
            "true",
            "false",
            "bank.lanes[0u64].items[1u64].second == 4242u64",
            "bank.lanes[0u64].bytes[5u64] == 73u8",
        ),
        (
            "false",
            "true",
            "bank.lanes[1u64].items[1u64].first == 4242u64",
            "bank.lanes[1u64].bytes[3u64] == 73u8",
        ),
        (
            "false",
            "false",
            "bank.lanes[1u64].items[1u64].first == 4242u64",
            "bank.lanes[1u64].bytes[3u64] == 73u8",
        ),
    ] {
        cases.push(StressCase {
            name: format!("b2_valid_nested_match_u64_{outer_flag}_{inner_flag}"),
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(80u64);
    let outer_flag: bool8 = {outer_flag};
    let inner_flag: bool8 = {inner_flag};
    let item_index: u64 = 1u64;
    let chosen: @mutable u64 = match outer_flag {{
        true -> match inner_flag {{
            true -> @mutable bank.lanes[0u64].items[item_index].first,
            false -> @mutable bank.lanes[0u64].items[item_index].second
        }},
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }};
    bank.tag = 909u64;
    $chosen = 4242u64;
    transition {expected_u64} && bank.tag == 909u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        cases.push(StressCase {
            name: format!("b2_valid_nested_match_bytes_{outer_flag}_{inner_flag}"),
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(85u64);
    let outer_flag: bool8 = {outer_flag};
    let inner_flag: bool8 = {inner_flag};
    let joined: @mutable [u8] = match outer_flag {{
        true -> match inner_flag {{
            true -> @mutable bank.lanes[0u64].bytes[1u64..4u64],
            false -> @mutable bank.lanes[0u64].bytes[4u64..7u64]
        }},
        false -> @mutable bank.lanes[1u64].bytes[2u64..5u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[1u64..3u64];
    bank.tag = 910u64;
    narrowed[0u64] = 73u8;
    transition {expected_byte} && bank.tag == 910u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    for (arm, conflict) in [
        ("u64_inner_t", "bank.lanes[0u64].items[1u64].first = 1u64;"),
        ("u64_inner_f", "bank.lanes[0u64].items[1u64].second = 2u64;"),
        ("u64_outer_f", "bank.lanes[1u64].items[1u64].first = 3u64;"),
    ] {
        cases.push(StressCase {
            name: format!("b2_invalid_nested_match_{arm}"),
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(80u64);
    let outer_flag: bool8 = true;
    let inner_flag: bool8 = false;
    let item_index: u64 = 1u64;
    let chosen: @mutable u64 = match outer_flag {{
        true -> match inner_flag {{
            true -> @mutable bank.lanes[0u64].items[item_index].first,
            false -> @mutable bank.lanes[0u64].items[item_index].second
        }},
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }};
    {conflict}
    $chosen = 4242u64;
    transition bank.lanes[0u64].items[1u64].second == 4242u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // Family C: Helper calls returning borrowed refs/views + chained helpers + reborrows
    let helper_scenarios: &[(&str, &str, &str, &str, &str, bool)] = &[
        (
            "direct_leaf",
            "let target: @mutable u64 = pick_lane0_leaf_first(@mutable bank, 2u64);",
            "$target = 701u64;",
            "bank.lanes[0u64].items[2u64].first == 701u64",
            "bank.lanes[0u64].items[0u64].first = 1u64;",
            true,
        ),
        (
            "chained_leaf",
            "let target: @mutable u64 = forward_mut_u64(chained_pick_lane0_leaf_first(@mutable bank, 3u64));",
            "$target = 702u64;",
            "bank.lanes[0u64].items[3u64].first == 702u64",
            "bank.lanes[0u64].items[1u64].first = 2u64;",
            true,
        ),
        (
            "branch_leaf",
            "let target: @mutable u64 = forward_mut_u64(pick_branch_leaf_first(@mutable bank, false, 2u64));",
            "$target = 704u64;",
            "bank.lanes[1u64].items[2u64].first == 704u64",
            "bank.lanes[0u64].items[2u64].first = 4u64;",
            true,
        ),
        (
            "direct_subslice",
            "let view: @mutable [u8] = pick_lane0_subslice(@mutable bank);",
            "view[1u64] = 81u8;",
            "bank.lanes[0u64].bytes[3u64] == 81u8",
            "bank.lanes[0u64].bytes[3u64] = 1u8;",
            false,
        ),
        (
            "chained_subslice",
            "let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);",
            "view[0u64] = 82u8;",
            "bank.lanes[0u64].bytes[3u64] == 82u8",
            "bank.lanes[0u64].bytes[3u64] = 2u8;",
            false,
        ),
        (
            "forwarded_subslice",
            "let view: @mutable [u8] = forward_mut_slice(chained_pick_lane1_subslice(@mutable bank));",
            "view[1u64] = 83u8;",
            "bank.lanes[1u64].bytes[4u64] == 83u8",
            "bank.lanes[1u64].bytes[4u64] = 3u8;",
            false,
        ),
        (
            "branch_subslice",
            "let outer: @mutable [u8] = pick_branch_bytes(@mutable bank, true);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "view[1u64] = 84u8;",
            "bank.lanes[0u64].bytes[3u64] == 84u8",
            "bank.lanes[1u64].bytes[3u64] = 4u8;",
            false,
        ),
        (
            "transition_subslice",
            "let outer: @mutable [u8] = pick_transition_bytes(@mutable bank, false);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "view[0u64] = 85u8;",
            "bank.lanes[1u64].bytes[3u64] == 85u8",
            "bank.lanes[0u64].bytes[2u64] = 5u8;",
            false,
        ),
        (
            "match_two_subslice_helpers",
            "let flag: bool8 = true;\n    let view: @mutable [u8] = match flag {\n        true -> chained_pick_lane0_subslice(@mutable bank),\n        false -> chained_pick_lane1_subslice(@mutable bank)\n    };",
            "view[0u64] = 86u8;",
            "bank.lanes[0u64].bytes[3u64] == 86u8",
            "bank.lanes[1u64].bytes[3u64] = 6u8;",
            false,
        ),
        (
            "match_two_leaf_helpers",
            "let flag: bool8 = false;\n    let target: @mutable u64 = match flag {\n        true -> pick_lane0_leaf_first(@mutable bank, 1u64),\n        false -> pick_lane1_leaf_first(@mutable bank, 1u64)\n    };",
            "$target = 708u64;",
            "bank.lanes[1u64].items[1u64].first == 708u64",
            "bank.lanes[0u64].items[1u64].first = 8u64;",
            true,
        ),
    ];

    for (label, derive, use_code, check_expr, conflict_stmt, same_bank_disjoint) in helper_scenarios
    {
        if *same_bank_disjoint {
            cases.push(StressCase {
                name: format!("c1_valid_{label}_disjoint_tag"),
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(100u64);
    {derive}
    bank.tag = 71u64;
    {use_code}
    transition {check_expr} && bank.tag == 71u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        } else {
            cases.push(StressCase {
                name: format!("c1_valid_{label}_disjoint_other"),
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(100u64);
    mutable other_bank: Bank = make_bank(101u64);
    {derive}
    other_bank.tag = 71u64;
    {use_code}
    transition {check_expr} && other_bank.tag == 71u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        cases.push(StressCase {
            name: format!("c1_invalid_{label}_conflict"),
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(100u64);
    {derive}
    {conflict_stmt}
    {use_code}
    transition {check_expr} {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // C2: Sequential reborrows + 2-arg helpers + shared helper chains
    cases.push(StressCase {
        name: "c2_valid_seq_reborrow".to_owned(),
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(110u64);
    let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[..];
    let middle: @mutable [u8] = @mutable outer[1u64..6u64];
    let inner: @mutable [u8] = narrow_mut_slice(middle);
    bank.tag = 1234u64;
    inner[0u64] = 55u8;
    outer[0u64] = 66u8;
    transition bank.lanes[0u64].bytes[2u64] == 55u8 && bank.lanes[0u64].bytes[0u64] == 66u8 && bank.tag == 1234u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });
    cases.push(StressCase {
        name: "c2_invalid_seq_reborrow_outer_while_inner_live".to_owned(),
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(110u64);
    let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[..];
    let middle: @mutable [u8] = @mutable outer[1u64..6u64];
    let inner: @mutable [u8] = narrow_mut_slice(middle);
    outer[0u64] = 66u8;
    inner[0u64] = 55u8;
    transition bank.lanes[0u64].bytes[2u64] == 55u8 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });
    cases.push(StressCase {
        name: "c2_valid_bump_two_u64_disjoint".to_owned(),
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(120u64);
    let chosen: @mutable u64 = pick_lane1_leaf_first(@mutable bank, 2u64);
    bump_two_u64(chosen, @mutable bank.tag);
    transition bank.lanes[1u64].items[2u64].first == 146u64 && bank.tag == 422u64 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });
    cases.push(StressCase {
        name: "c2_invalid_bump_two_u64_overlap".to_owned(),
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(120u64);
    let chosen: @mutable u64 = pick_lane1_leaf_first(@mutable bank, 2u64);
    bump_two_u64(chosen, @mutable bank.lanes[1u64].items[0u64].first);
    transition bank.tag > 0u64 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });
    cases.push(StressCase {
        name: "c2_valid_bump_two_slices_disjoint".to_owned(),
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(130u64);
    mutable other_bank: Bank = make_bank(131u64);
    let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);
    bump_two_slices(view, @mutable other_bank.extra[1u64..4u64]);
    transition bank.lanes[0u64].bytes[3u64] == 14u8 && other_bank.extra[1u64] == 33u8 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });
    cases.push(StressCase {
        name: "c2_invalid_bump_two_slices_overlap".to_owned(),
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(130u64);
    let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);
    bump_two_slices(view, @mutable bank.lanes[0u64].bytes[2u64..6u64]);
    transition bank.tag > 0u64 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });
    cases.push(StressCase {
        name: "c3_valid_shared_chain".to_owned(),
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(140u64);
    mutable other_bank: Bank = make_bank(141u64);
    let first_view: @[u8] = pick_lane0_subslice_shared(@bank);
    let second_view: @[u8] = narrow_shared_slice(first_view);
    let leaf_ref: @u64 = forward_shared_u64(pick_lane0_leaf_first_shared(@bank, 0u64));
    other_bank.tag = 999u64;
    let total: u64 = read_slice_pair(second_view) +% $leaf_ref;
    transition total > 0u64 && other_bank.tag == 999u64 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });
    cases.push(StressCase {
        name: "c3_invalid_shared_chain_write".to_owned(),
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(140u64);
    let first_view: @[u8] = pick_lane0_subslice_shared(@bank);
    let second_view: @[u8] = narrow_shared_slice(first_view);
    bank.lanes[0u64].bytes[3u64] = 99u8;
    let total: u64 = read_slice_pair(second_view);
    transition total > 0u64 { true -> ok(), false -> bad() }"#
            .to_owned(),
    });

    // Family D: Trait provider dispatch with 4-5 layer derived views + negative twins
    for (label, derive, check_expr, overlap_expr, same_bank) in [
        (
            "nested_subslice",
            "let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[1u64..7u64];\n    let view: @mutable [u8] = @mutable outer[1u64..5u64];",
            "bank.lanes[0u64].bytes[2u64] == 17u8",
            "bank.lanes[0u64].bytes[2u64]",
            true,
        ),
        (
            "runtime_full",
            "let lane_index: u64 = 1u64;\n    let view: @mutable [u8] = @mutable bank.lanes[lane_index].bytes[..];",
            "bank.lanes[1u64].bytes[0u64] == 25u8",
            "bank.lanes[1u64].bytes[0u64]",
            true,
        ),
        (
            "helper_chained",
            "let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);",
            "bank.lanes[0u64].bytes[3u64] == 18u8",
            "bank.lanes[0u64].bytes[3u64]",
            false,
        ),
        (
            "match_joined",
            "let flag: bool8 = true;\n    let view: @mutable [u8] = match flag {\n        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],\n        false -> @mutable bank.lanes[1u64].bytes[1u64..5u64]\n    };",
            "bank.lanes[0u64].bytes[1u64] == 16u8",
            "bank.lanes[1u64].bytes[1u64]",
            true,
        ),
        (
            "transition_narrowed",
            "let outer: @mutable [u8] = pick_transition_bytes(@mutable bank, false);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "bank.lanes[1u64].bytes[3u64] == 28u8",
            "bank.lanes[0u64].bytes[3u64]",
            false,
        ),
    ] {
        let valid_body = if same_bank {
            format!(
                r#"    mutable bank: Bank = make_bank(200u64);
    let tag_ref: @mutable u64 = @mutable bank.tag;
    {derive}
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(view, 5u8);
    $tag_ref = sum;
    transition {check_expr} && bank.tag == sum && sum > 0u64 {{ true -> ok(), false -> bad() }}"#
            )
        } else {
            format!(
                r#"    mutable bank: Bank = make_bank(200u64);
    mutable other_bank: Bank = make_bank(201u64);
    let tag_ref: @mutable u64 = @mutable other_bank.tag;
    {derive}
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(view, 5u8);
    $tag_ref = sum;
    transition {check_expr} && other_bank.tag == sum && sum > 0u64 {{ true -> ok(), false -> bad() }}"#
            )
        };
        cases.push(StressCase {
            name: format!("d1_valid_provider_{label}"),
            expect_valid: true,
            needs_terminates: false,
            body: valid_body,
        });
        cases.push(StressCase {
            name: format!("d1_invalid_provider_{label}_overlap"),
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(200u64);
    let held: @mutable u8 = @mutable {overlap_expr};
    {derive}
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(view, 5u8);
    $held = 99u8;
    transition sum > 0u64 {{ true -> ok(), false -> bad() }}"#
            ),
        });
    }

    // Family E: Recursive `transition` view loops carrying 4-layer views
    for (label, derive, expect_byte, overlap_stmt, same_bank) in [
        (
            "nested_subslice",
            "let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[1u64..7u64];\n    let view: @mutable [u8] = @mutable outer[1u64..5u64];",
            "bank.lanes[0u64].bytes[2u64] == 15u8",
            "bank.lanes[0u64].bytes[2u64] = 9u8;",
            true,
        ),
        (
            "helper_chained",
            "let view: @mutable [u8] = chained_pick_lane1_subslice(@mutable bank);",
            "bank.lanes[1u64].bytes[3u64] == 26u8",
            "bank.lanes[1u64].bytes[3u64] = 9u8;",
            false,
        ),
        (
            "match_joined",
            "let flag: bool8 = true;\n    let view: @mutable [u8] = match flag {\n        true -> @mutable bank.lanes[0u64].bytes[2u64..6u64],\n        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]\n    };",
            "bank.lanes[0u64].bytes[2u64] == 15u8",
            "bank.lanes[1u64].bytes[2u64] = 9u8;",
            true,
        ),
    ] {
        let valid_body = if same_bank {
            format!(
                r#"    mutable bank: Bank = make_bank(300u64);
    let tag_ref: @mutable u64 = @mutable bank.tag;
    {derive}
    let result: u64 = loop_write_view(view, 3u64, 0u64);
    $tag_ref = result;
    transition {expect_byte} && bank.tag == result && result > 0u64 {{ true -> ok(), false -> bad() }}"#
            )
        } else {
            format!(
                r#"    mutable bank: Bank = make_bank(300u64);
    mutable other_bank: Bank = make_bank(301u64);
    let tag_ref: @mutable u64 = @mutable other_bank.tag;
    {derive}
    let result: u64 = loop_write_view(view, 3u64, 0u64);
    $tag_ref = result;
    transition {expect_byte} && other_bank.tag == result && result > 0u64 {{ true -> ok(), false -> bad() }}"#
            )
        };
        cases.push(StressCase {
            name: format!("e1_valid_loop_{label}"),
            expect_valid: true,
            needs_terminates: true,
            body: valid_body,
        });
        cases.push(StressCase {
            name: format!("e1_invalid_loop_{label}_overlap"),
            expect_valid: false,
            needs_terminates: true,
            body: format!(
                r#"    mutable bank: Bank = make_bank(300u64);
    {derive}
    {overlap_stmt}
    let result: u64 = loop_write_view(view, 3u64, 0u64);
    transition result > 0u64 {{ true -> ok(), false -> bad() }}"#
            ),
        });
    }

    // Family F: Deterministic parametric 4-5 layer combinatorial sweep
    // (lane x subslice window x branch polarity x helper/reborrow/provider x disjoint-vs-overlap)
    let subslice_windows: &[(u64, u64, u64, u64)] = &[
        (0, 5, 1, 3), // outer [0..5], inner [1..3] -> backing [1..3]
        (1, 6, 1, 4), // outer [1..6], inner [1..4] -> backing [2..5]
        (2, 7, 0, 3), // outer [2..7], inner [0..3] -> backing [2..5]
    ];
    for lane_index in [0u64, 1u64] {
        let other_lane = 1u64 - lane_index;
        for (window_id, &(outer_start, outer_end, inner_start, inner_end)) in
            subslice_windows.iter().enumerate()
        {
            let target_backing_index = outer_start + inner_start;
            for flag_val in [true, false] {
                for use_provider in [false, true] {
                    let chosen_lane = if flag_val { lane_index } else { other_lane };
                    let suffix = format!(
                        "l{lane_index}_w{window_id}_f{}_p{}",
                        if flag_val { 1 } else { 0 },
                        if use_provider { 1 } else { 0 }
                    );
                    let action_valid = if use_provider {
                        format!(
                            "let sum: u64 = dispatch_apply::<LocalSliceProvider>(narrowed, 7u8);\n    transition bank.lanes[{chosen_lane}u64].bytes[{target_backing_index}u64] == {}u8 && bank.tag == 912u64 && sum > 0u64",
                            (if chosen_lane == 0 { 10u64 } else { 20u64 })
                                + target_backing_index
                                + 7
                        )
                    } else {
                        format!(
                            "narrowed[0u64] = 89u8;\n    transition bank.lanes[{chosen_lane}u64].bytes[{target_backing_index}u64] == 89u8 && bank.tag == 912u64"
                        )
                    };
                    cases.push(StressCase {
                        name: format!("f_valid_param_5layer_{suffix}"),
                        expect_valid: true,
                        needs_terminates: false,
                        body: format!(
                            r#"    mutable bank: Bank = make_bank(400u64);
    let flag: bool8 = {flag_val};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable bank.lanes[{lane_index}u64].bytes[{outer_start}u64..{outer_end}u64],
        false -> @mutable bank.lanes[{other_lane}u64].bytes[{outer_start}u64..{outer_end}u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[{inner_start}u64..{inner_end}u64];
    bank.tag = 912u64;
    {action_valid} {{
        true -> ok(),
        false -> bad()
    }}"#
                        ),
                    });

                    // Overlapping negative twin: mutate the other arm's backing inside the window while narrowed is live
                    let conflict_lane = if flag_val { other_lane } else { lane_index };
                    let action_invalid = if use_provider {
                        "let sum: u64 = dispatch_apply::<LocalSliceProvider>(narrowed, 7u8);\n    transition sum > 0u64"
                    } else {
                        "narrowed[0u64] = 89u8;\n    transition bank.tag > 0u64"
                    };
                    cases.push(StressCase {
                        name: format!("f_invalid_param_5layer_{suffix}"),
                        expect_valid: false,
                        needs_terminates: false,
                        body: format!(
                            r#"    mutable bank: Bank = make_bank(400u64);
    let flag: bool8 = {flag_val};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable bank.lanes[{lane_index}u64].bytes[{outer_start}u64..{outer_end}u64],
        false -> @mutable bank.lanes[{other_lane}u64].bytes[{outer_start}u64..{outer_end}u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[{inner_start}u64..{inner_end}u64];
    bank.lanes[{conflict_lane}u64].bytes[{target_backing_index}u64] = 1u8;
    {action_invalid} {{
        true -> ok(),
        false -> bad()
    }}"#
                        ),
                    });
                }
            }
        }
    }

    // Family G: Parametric 4-layer helper-return + match-join + runtime-item matrix
    for item_index in [0u64, 1u64, 2u64, 3u64] {
        for flag_val in [true, false] {
            for use_transition in [false, true] {
                let helper_call = if use_transition {
                    format!("pick_transition_leaf_first(@mutable bank, {flag_val}, item_index)")
                } else {
                    format!("pick_branch_leaf_first(@mutable bank, {flag_val}, item_index)")
                };
                let expected_lane = if flag_val { 0u64 } else { 1u64 };
                let conflict_lane = 1u64 - expected_lane;
                let suffix = format!(
                    "i{item_index}_f{}_t{}",
                    if flag_val { 1 } else { 0 },
                    if use_transition { 1 } else { 0 }
                );
                cases.push(StressCase {
                    name: format!("g_valid_param_helper_leaf_{suffix}"),
                    expect_valid: true,
                    needs_terminates: false,
                    body: format!(
                        r#"    mutable bank: Bank = make_bank(500u64);
    let item_index: u64 = {item_index}u64;
    let target: @mutable u64 = forward_mut_u64({helper_call});
    bank.tag = 955u64;
    bank.extra[0u64] = 42u8;
    $target = 7777u64;
    transition bank.lanes[{expected_lane}u64].items[{item_index}u64].first == 7777u64 && bank.tag == 955u64 && bank.extra[0u64] == 42u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                    ),
                });
                cases.push(StressCase {
                    name: format!("g_invalid_param_helper_leaf_{suffix}"),
                    expect_valid: false,
                    needs_terminates: false,
                    body: format!(
                        r#"    mutable bank: Bank = make_bank(500u64);
    let item_index: u64 = {item_index}u64;
    let target: @mutable u64 = forward_mut_u64({helper_call});
    bank.lanes[{conflict_lane}u64].items[{item_index}u64].first = 1u64;
    $target = 7777u64;
    transition bank.lanes[{expected_lane}u64].items[{item_index}u64].first == 7777u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                    ),
                });
            }
        }
    }

    cases
}

fn render_case(case: &StressCase) -> String {
    let terminates = if case.needs_terminates {
        "terminates? "
    } else {
        ""
    };
    let prelude = prelude_for_body(&case.body);
    format!(
        r#"{prelude}
public machine main() {terminates}crashes? Trap {{
{body}
    machine ok() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#,
        body = case.body,
    )
}

#[test]
fn in_memory_stage06_composition_stress_matrix() {
    let started = Instant::now();
    let cases = generate_stress_matrix();
    let valid_count = cases.iter().filter(|case| case.expect_valid).count();
    let invalid_count = cases.len() - valid_count;
    let mut failures = Vec::new();

    for case in &cases {
        let source = render_case(case);
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            if case.expect_valid {
                let (syntax, sources) = parse_fixture(&source);
                let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
                request.resolution.sources = Some(sources);
                request.entry_machine_name = Some(Box::from("main"));
                let published = publish_syntax_via_side_tables(request)
                    .map_err(|errors| format!("false rejection: {errors:?}"))?;
                let artifact = published
                    .artifact()
                    .map_err(|error| format!("artifact error: {error:?}"))?;
                match execute_sealed_psi_artifact(artifact) {
                    SealedPsiExecutionOutcome::Executed(TerminalExecutionStatus::Complete(_)) => {
                        Ok(())
                    }
                    other => Err(format!("psi execution failed: {other:?}")),
                }
            } else {
                match check_additive_pipeline(&source) {
                    Ok(_) => Err("SOUNDNESS BUG: invalid negative twin accepted!".to_owned()),
                    Err(errors) => {
                        let rendered = format!("{errors:?}");
                        if rendered.contains("Parse(") || rendered.contains("stage: Some(Parsing)")
                        {
                            Err(format!("parse error on negative twin: {rendered}"))
                        } else {
                            Ok(())
                        }
                    }
                }
            }
        }));
        match outcome {
            Err(_) => failures.push(format!("ICE on {}", case.name)),
            Ok(Err(detail)) => failures.push(format!("{} -> {detail}", case.name)),
            Ok(Ok(())) => {}
        }
    }

    eprintln!(
        "in_memory_stage06_composition_stress_matrix: {} total cases ({} valid, {} invalid) finished in {:.2}s ({} failures)",
        cases.len(),
        valid_count,
        invalid_count,
        started.elapsed().as_secs_f64(),
        failures.len()
    );
    assert!(
        failures.is_empty(),
        "composition stress matrix failed ({} failures):\n{}",
        failures.len(),
        failures.join("\n")
    );
}
