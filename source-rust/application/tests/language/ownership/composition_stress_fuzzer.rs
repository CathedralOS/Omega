// Deterministic Stage 06 composition stress fuzzer.
//
// Mechanism:
// Generates a deterministic matrix of 240+ 3-to-5-layer Omega programs combining
// records, fixed arrays, borrowed slices (`@[T]` / `@mutable [T]`), `match` and
// `transition` branch joins returning views, runtime-indexed elements, field
// projections, subslices (including nested and runtime-bounded subslices),
// chained helper calls returning borrowed references, reborrows, trait/boundary
// provider calls, and recursive `transition` view loops.
//
// Every family produces paired positive (valid disjoint-write / shared-read)
// and negative (invalid overlapping-write / conflicting-loan) twins:
//   - Positive cases must compile through Stages 00-07 with zero ICEs, execute
//     cleanly on the Psi interpreter, and agree identically with native machine
//     code built via `omega build`.
//   - Negative twins must parse cleanly and be soundly rejected during semantic
//     or Stage 06 checking (never accepted, never ICE).
//
// Scope boundary:
// This test binary exercises the public `omega::build`, `terminal_interpreter`,
// and `omega build` CLI surfaces. It does not depend on internal Stage 06 data
// structures so it remains a permanent regression guard across refactors.

#[path = "../../support/observations.rs"]
mod observations;
use observations::project;

use omega::build::{ProjectBuildMode, ProjectBuildRequest, TargetSelection, build_project};
use platform_custody::temporary_directory::TemporaryDirectory;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::time::Instant;
use target::TargetProfile;

const BASE_TYPES: &str = r#"
data Leaf {
    first: u64;
    second: u64;
}

data Lane {
    items: [Leaf; 4];
    bytes: [u8; 8];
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
        "pick_lane0_leaf_first",
        r#"
machine pick_lane0_leaf_first<'a>(
    bank: @'a mutable Bank,
    item_index: u64
) -> @'a mutable u64
    requires item_index < 4u64
{
    @mutable bank.lanes[0u64].items[item_index].first
}
"#,
    ),
    (
        "pick_lane1_leaf_first",
        r#"
machine pick_lane1_leaf_first<'a>(
    bank: @'a mutable Bank,
    item_index: u64
) -> @'a mutable u64
    requires item_index < 4u64
{
    @mutable bank.lanes[1u64].items[item_index].first
}
"#,
    ),
    (
        "pick_lane0_leaf_first_shared",
        r#"
machine pick_lane0_leaf_first_shared<'a>(
    bank: @'a Bank,
    item_index: u64
) -> @'a u64
    requires item_index < 4u64
{
    @bank.lanes[0u64].items[item_index].first
}
"#,
    ),
    (
        "pick_lane_bytes",
        r#"
machine pick_lane_bytes<'a>(
    bank: @'a mutable Bank,
    lane_index: u64
) -> @'a mutable [u8]
    requires lane_index < 2u64
    ensures result.length == 8u64
{
    @mutable bank.lanes[lane_index].bytes[..]
}
"#,
    ),
    (
        "pick_lane0_subslice",
        r#"
machine pick_lane0_subslice<'a>(
    bank: @'a mutable Bank
) -> @'a mutable [u8]
    ensures result.length == 4u64
{
    @mutable bank.lanes[0u64].bytes[2u64..6u64]
}
"#,
    ),
    (
        "pick_lane1_subslice",
        r#"
machine pick_lane1_subslice<'a>(
    bank: @'a mutable Bank
) -> @'a mutable [u8]
    ensures result.length == 4u64
{
    @mutable bank.lanes[1u64].bytes[2u64..6u64]
}
"#,
    ),
    (
        "pick_lane0_subslice_shared",
        r#"
machine pick_lane0_subslice_shared<'a>(
    bank: @'a Bank
) -> @'a [u8]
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
machine pick_branch_leaf_first<'a>(
    bank: @'a mutable Bank,
    flag: bool8,
    item_index: u64
) -> @'a mutable u64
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
machine pick_transition_leaf_first<'a>(
    bank: @'a mutable Bank,
    flag: bool8,
    item_index: u64
) -> @'a mutable u64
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
machine pick_branch_bytes<'a>(
    bank: @'a mutable Bank,
    flag: bool8
) -> @'a mutable [u8]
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
machine pick_transition_bytes<'a>(
    bank: @'a mutable Bank,
    flag: bool8
) -> @'a mutable [u8]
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
machine chained_pick_lane0_leaf_first<'a>(
    bank: @'a mutable Bank,
    item_index: u64
) -> @'a mutable u64
    requires item_index < 4u64
{
    pick_lane0_leaf_first(bank, item_index)
}
"#,
    ),
    (
        "chained_pick_lane0_subslice",
        r#"
machine chained_pick_lane0_subslice<'a>(
    bank: @'a mutable Bank
) -> @'a mutable [u8]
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
machine chained_pick_lane1_subslice<'a>(
    bank: @'a mutable Bank
) -> @'a mutable [u8]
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
machine loop_write_view(
    view: @mutable [u8],
    rounds: u64,
    acc: u64
) -> u64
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
machine loop_read_view(
    view: @[u8],
    rounds: u64,
    acc: u64
) -> u64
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
"#;

const PROVIDER_DISPATCHERS: &[(&str, &str)] = &[
    (
        "dispatch_apply",
        r#"
machine dispatch_apply<const P: SliceProvider>(view: @mutable [u8], delta: u8) -> u64
    requires view.length >= 2u64
{
    P::apply(view, delta)
}
"#,
    ),
    (
        "dispatch_inspect",
        r#"
machine dispatch_inspect<const P: SliceProvider>(view: @[u8]) -> u64
    requires view.length >= 2u64
{
    P::inspect(view)
}
"#,
    ),
    (
        "dispatch_pair",
        r#"
machine dispatch_pair<const P: SliceProvider>(left: @mutable [u8], right: @mutable [u8]) -> u64
    requires left.length >= 1u64 && right.length >= 1u64
{
    P::apply_pair(left, right)
}
"#,
    ),
];

#[derive(Clone, Debug)]
struct GeneratedCase {
    name: String,
    family: &'static str,
    expect_valid: bool,
    body: String,
    needs_terminates: bool,
}

#[derive(Debug)]
struct FailureRecord {
    name: String,
    family: &'static str,
    expect_valid: bool,
    kind: &'static str,
    detail: String,
}

fn prelude_for_bodies(bodies: &[&str]) -> String {
    let mut needed = vec![false; HELPER_CATALOG.len()];
    for body in bodies {
        for (index, (name, _)) in HELPER_CATALOG.iter().enumerate() {
            if body.contains(name) {
                needed[index] = true;
            }
        }
    }
    // Fixed-point closure over helper-to-helper calls.
    loop {
        let mut changed = false;
        for source_index in 0..HELPER_CATALOG.len() {
            if !needed[source_index] {
                continue;
            }
            let helper_source = HELPER_CATALOG[source_index].1;
            for (target_index, (name, _)) in HELPER_CATALOG.iter().enumerate() {
                if !needed[target_index] && helper_source.contains(name) {
                    needed[target_index] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut generated_source = String::from(BASE_TYPES);
    for (index, (_, source_fragment)) in HELPER_CATALOG.iter().enumerate() {
        if needed[index] {
            generated_source.push_str(source_fragment);
        }
    }
    if bodies.iter().any(|body| body.contains("dispatch_")) {
        generated_source.push_str(PROVIDER_MACHINES);
        for &(name, source_fragment) in PROVIDER_DISPATCHERS {
            if bodies.iter().any(|body| body.contains(name)) {
                generated_source.push_str(source_fragment);
            }
        }
    }
    generated_source
}

fn generate_family_a_projection_and_subslice_cases() -> Vec<GeneratedCase> {
    let mut cases = Vec::new();

    // A1: Record -> fixed array -> static/runtime index -> field -> leaf field (4 layers)
    for (index_mode, lane_expression, item_expression, guard_prefix) in [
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
                "sibling_leaf_second",
                &format!("bank.lanes[{lane_expression}].items[{item_expression}].second = 777u64;"),
                &format!("bank.lanes[{lane_expression}].items[{item_expression}].second == 777u64"),
            ),
        ] {
            cases.push(GeneratedCase {
                name: format!("a1_valid_mut_leaf_{index_mode}_{disjoint_label}"),
                family: "A_proj_subslice",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(10u64);
    {guard_prefix}    let target: @mutable u64 = @mutable bank.lanes[{lane_expression}].items[{item_expression}].first;
    {disjoint_stmt}
    $target = 555u64;
    transition bank.lanes[{lane_expression}].items[{item_expression}].first == 555u64 && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        // Negative twins for A1
        for (conflict_label, conflict_stmt) in [
            (
                "same_leaf_write",
                format!("bank.lanes[{lane_expression}].items[{item_expression}].first = 123u64;"),
            ),
            (
                "read_while_mut_live",
                format!(
                    "let peek: u64 = bank.lanes[{lane_expression}].items[{item_expression}].first;"
                ),
            ),
        ] {
            cases.push(GeneratedCase {
                name: format!("a1_invalid_mut_leaf_{index_mode}_{conflict_label}"),
                family: "A_proj_subslice",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(10u64);
    {guard_prefix}    let target: @mutable u64 = @mutable bank.lanes[{lane_expression}].items[{item_expression}].first;
    {conflict_stmt}
    $target = 555u64;
    transition bank.lanes[{lane_expression}].items[{item_expression}].first == 555u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        if index_mode == "static" {
            cases.push(GeneratedCase {
                name: "a1_valid_mut_leaf_static_other_static_elem".to_owned(),
                family: "A_proj_subslice",
                expect_valid: true,
                needs_terminates: false,
                body: r#"    mutable bank: Bank = make_bank(10u64);
    let target: @mutable u64 = @mutable bank.lanes[0u64].items[1u64].first;
    bank.lanes[0u64].items[0u64].first = 123u64;
    $target = 555u64;
    transition bank.lanes[0u64].items[1u64].first == 555u64 && bank.lanes[0u64].items[0u64].first == 123u64 {
        true -> ok(),
        false -> bad()
    }"#
                .to_owned(),
            });
        } else {
            cases.push(GeneratedCase {
                name: format!("a1_invalid_mut_leaf_{index_mode}_other_element_conflict"),
                family: "A_proj_subslice",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(10u64);
    conflict_runtime_elem(@mutable bank, 1u64, 2u64);
    transition bank.tag > 0u64 {{
        true -> ok(),
        false -> bad()
    }}
    machine conflict_runtime_elem(target_bank: @mutable Bank, lane_index: u64, item_index: u64)
        requires lane_index < 2u64 && item_index < 4u64
    {{
        let target: @mutable u64 = @mutable target_bank.lanes[{lane_expression}].items[{item_expression}].first;
        target_bank.lanes[0u64].items[0u64].first = 123u64;
        $target = 555u64;
    }}"#
                ),
            });
        }
    }

    // A2: Static-lane full slice, single subslice, nested subslice, 3-deep subslice, runtime subslice (4-5 layers)
    let static_slice_shapes: &[(&str, &str, &str, &str, bool)] = &[
        (
            "full_slice",
            "let view: @mutable [u8] = @mutable bank.lanes[0u64].bytes[..];",
            "3u64",
            "3u64",
            false,
        ),
        (
            "single_subslice",
            "let view: @mutable [u8] = @mutable bank.lanes[0u64].bytes[2u64..6u64];",
            "1u64",
            "3u64",
            true,
        ),
        (
            "nested_subslice",
            "let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[1u64..7u64];\n    let view: @mutable [u8] = @mutable outer[2u64..5u64];",
            "0u64",
            "3u64",
            false,
        ),
        (
            "triple_nested_subslice",
            "let level1: @mutable [u8] = @mutable bank.lanes[0u64].bytes[..];\n    let level2: @mutable [u8] = @mutable level1[1u64..7u64];\n    let view: @mutable [u8] = @mutable level2[2u64..5u64];",
            "0u64",
            "3u64",
            false,
        ),
        (
            "runtime_subslice",
            "let start: u64 = 2u64;\n    let end: u64 = 6u64;\n    let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[..];\n    let view: @mutable [u8] = @mutable outer[start..end];",
            "1u64",
            "3u64",
            false,
        ),
    ];

    for (slice_kind, derive_code, write_offset, expected_backing_index, allows_elem0_disjoint) in
        static_slice_shapes
    {
        for (disjoint_label, disjoint_stmt, disjoint_check) in [
            ("bank_tag", "bank.tag = 444u64;", "bank.tag == 444u64"),
            (
                "bank_extra",
                "bank.extra[4u64] = 99u8;",
                "bank.extra[4u64] == 99u8",
            ),
            (
                "other_lane_bytes",
                "bank.lanes[1u64].bytes[0u64] = 61u8;",
                "bank.lanes[1u64].bytes[0u64] == 61u8",
            ),
        ] {
            cases.push(GeneratedCase {
                name: format!("a2_valid_{slice_kind}_{disjoint_label}"),
                family: "A_proj_subslice",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(20u64);
    {derive_code}
    {disjoint_stmt}
    view[{write_offset}] = 77u8;
    transition bank.lanes[0u64].bytes[{expected_backing_index}] == 77u8 && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        if *allows_elem0_disjoint {
            cases.push(GeneratedCase {
                name: format!("a2_valid_{slice_kind}_disjoint_elem0"),
                family: "A_proj_subslice",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(20u64);
    {derive_code}
    bank.lanes[0u64].bytes[0u64] = 51u8;
    view[{write_offset}] = 77u8;
    transition bank.lanes[0u64].bytes[{expected_backing_index}] == 77u8 && bank.lanes[0u64].bytes[0u64] == 51u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        for (conflict_label, conflict_stmt) in [
            (
                "write_inside_subslice",
                "bank.lanes[0u64].bytes[3u64] = 1u8;",
            ),
            (
                "read_inside_subslice",
                "let peek: u8 = bank.lanes[0u64].bytes[3u64];",
            ),
        ] {
            cases.push(GeneratedCase {
                name: format!("a2_invalid_{slice_kind}_{conflict_label}"),
                family: "A_proj_subslice",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(20u64);
    {derive_code}
    {conflict_stmt}
    view[{write_offset}] = 77u8;
    transition bank.lanes[0u64].bytes[{expected_backing_index}] == 77u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }
    }

    // A2-runtime: Full slice of runtime-indexed lane bytes + nested subslice of that full slice
    for (disjoint_label, disjoint_stmt, disjoint_check) in [
        ("bank_tag", "bank.tag = 445u64;", "bank.tag == 445u64"),
        (
            "bank_extra",
            "bank.extra[2u64] = 98u8;",
            "bank.extra[2u64] == 98u8",
        ),
    ] {
        cases.push(GeneratedCase {
            name: format!("a2_valid_runtime_lane_full_slice_{disjoint_label}"),
            family: "A_proj_subslice",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(21u64);
    let lane_index: u64 = 1u64;
    let view: @mutable [u8] = @mutable bank.lanes[lane_index].bytes[..];
    {disjoint_stmt}
    view[3u64] = 79u8;
    transition bank.lanes[1u64].bytes[3u64] == 79u8 && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    for (conflict_label, conflict_stmt) in [
        ("write_lane0", "bank.lanes[0u64].bytes[3u64] = 1u8;"),
        ("write_lane1", "bank.lanes[1u64].bytes[3u64] = 2u8;"),
        ("read_lane1", "let peek: u8 = bank.lanes[1u64].bytes[3u64];"),
    ] {
        cases.push(GeneratedCase {
            name: format!("a2_invalid_runtime_lane_full_slice_{conflict_label}"),
            family: "A_proj_subslice",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(21u64);
    let lane_index: u64 = 1u64;
    let view: @mutable [u8] = @mutable bank.lanes[lane_index].bytes[..];
    {conflict_stmt}
    view[3u64] = 79u8;
    transition bank.lanes[1u64].bytes[3u64] == 79u8 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // A3: Shared nested subslices + dual-read + invalid write-while-shared & shared-to-mut upgrade
    for lane_index in ["0u64", "1u64"] {
        cases.push(GeneratedCase {
            name: format!("a3_valid_shared_nested_subslice_lane{lane_index}"),
            family: "A_proj_subslice",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(30u64);
    let outer: @[u8] = @bank.lanes[{lane_index}].bytes[1u64..7u64];
    let inner: @[u8] = outer[1u64..4u64];
    let sibling_read: u8 = bank.lanes[{lane_index}].bytes[0u64];
    bank.tag = 512u64;
    let total: u64 = read_slice_pair(inner) +% (sibling_read as u64);
    transition total > 0u64 && bank.tag == 512u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        cases.push(GeneratedCase {
            name: format!("a3_invalid_shared_nested_subslice_write_backing_lane{lane_index}"),
            family: "A_proj_subslice",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(30u64);
    let outer: @[u8] = @bank.lanes[{lane_index}].bytes[1u64..7u64];
    let inner: @[u8] = outer[1u64..4u64];
    bank.lanes[{lane_index}].bytes[2u64] = 99u8;
    let total: u64 = read_slice_pair(inner);
    transition total > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        cases.push(GeneratedCase {
            name: format!("a3_invalid_shared_to_mut_upgrade_lane{lane_index}"),
            family: "A_proj_subslice",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(30u64);
    let outer: @[u8] = @bank.lanes[{lane_index}].bytes[1u64..7u64];
    let inner: @mutable [u8] = @mutable outer[1u64..4u64];
    inner[0u64] = 99u8;
    transition bank.lanes[{lane_index}].bytes[2u64] == 99u8 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    cases
}

fn generate_family_b_branch_join_cases() -> Vec<GeneratedCase> {
    let mut cases = Vec::new();

    for flag_value in ["true", "false"] {
        let expected_lane = if flag_value == "true" { "0u64" } else { "1u64" };
        let expected_byte_index = if flag_value == "true" { "2u64" } else { "3u64" };

        // B1a: `match` joining runtime-indexed leaf fields across 2 lanes
        cases.push(GeneratedCase {
            name: format!("b1a_valid_match_join_leaf_{flag_value}"),
            family: "B_branch_join",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(40u64);
    let flag: bool8 = {flag_value};
    let item_index: u64 = 2u64;
    let chosen: @mutable u64 = match flag {{
        true -> @mutable bank.lanes[0u64].items[item_index].first,
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }};
    bank.tag = 801u64;
    bank.extra[1u64] = 66u8;
    $chosen = 901u64;
    transition bank.lanes[{expected_lane}].items[2u64].first == 901u64 && bank.tag == 801u64 && bank.extra[1u64] == 66u8 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        for (arm_label, conflict_stmt) in [
            ("arm0", "bank.lanes[0u64].items[2u64].first = 1u64;"),
            ("arm1", "bank.lanes[1u64].items[2u64].first = 2u64;"),
            (
                "arm0_read",
                "let peek: u64 = bank.lanes[0u64].items[2u64].first;",
            ),
        ] {
            cases.push(GeneratedCase {
                name: format!("b1a_invalid_match_join_leaf_{flag_value}_{arm_label}"),
                family: "B_branch_join",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(40u64);
    let flag: bool8 = {flag_value};
    let item_index: u64 = 2u64;
    let chosen: @mutable u64 = match flag {{
        true -> @mutable bank.lanes[0u64].items[item_index].first,
        false -> @mutable bank.lanes[1u64].items[item_index].first
    }};
    {conflict_stmt}
    $chosen = 901u64;
    transition bank.lanes[{expected_lane}].items[2u64].first == 901u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        // B1b: `match` joining subslices + post-join nested subslice (5 layers!)
        cases.push(GeneratedCase {
            name: format!("b1b_valid_match_join_subslice_nested_{flag_value}"),
            family: "B_branch_join",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(50u64);
    let flag: bool8 = {flag_value};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[1u64..3u64];
    bank.tag = 802u64;
    narrowed[0u64] = 91u8;
    transition bank.lanes[{expected_lane}].bytes[{expected_byte_index}] == 91u8 && bank.tag == 802u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        for (arm_label, conflict_stmt) in [
            ("arm0_write", "bank.lanes[0u64].bytes[2u64] = 5u8;"),
            ("arm1_write", "bank.lanes[1u64].bytes[3u64] = 6u8;"),
            ("arm0_read", "let peek: u8 = bank.lanes[0u64].bytes[2u64];"),
            ("arm1_read", "let peek: u8 = bank.lanes[1u64].bytes[3u64];"),
        ] {
            cases.push(GeneratedCase {
                name: format!("b1b_invalid_match_join_subslice_nested_{flag_value}_{arm_label}"),
                family: "B_branch_join",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(50u64);
    let flag: bool8 = {flag_value};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[1u64..3u64];
    {conflict_stmt}
    narrowed[0u64] = 91u8;
    transition bank.lanes[{expected_lane}].bytes[{expected_byte_index}] == 91u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        // B1c: Two-root `match` join (`left_bank` vs `right_bank`) + disjoint write to both tags
        let expected_check = if flag_value == "true" {
            "left_bank.lanes[0u64].bytes[2u64] == 84u8"
        } else {
            "right_bank.lanes[0u64].bytes[2u64] == 84u8"
        };
        cases.push(GeneratedCase {
            name: format!("b1c_valid_match_two_roots_{flag_value}"),
            family: "B_branch_join",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable left_bank: Bank = make_bank(60u64);
    mutable right_bank: Bank = make_bank(70u64);
    let flag: bool8 = {flag_value};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable left_bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable right_bank.lanes[0u64].bytes[1u64..5u64]
    }};
    left_bank.tag = 11u64;
    right_bank.tag = 22u64;
    joined[1u64] = 84u8;
    transition {expected_check} && left_bank.tag == 11u64 && right_bank.tag == 22u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        for (root_label, conflict_stmt) in [
            ("left_root", "left_bank.lanes[0u64].bytes[2u64] = 1u8;"),
            ("right_root", "right_bank.lanes[0u64].bytes[2u64] = 2u8;"),
        ] {
            cases.push(GeneratedCase {
                name: format!("b1c_invalid_match_two_roots_{flag_value}_{root_label}"),
                family: "B_branch_join",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable left_bank: Bank = make_bank(60u64);
    mutable right_bank: Bank = make_bank(70u64);
    let flag: bool8 = {flag_value};
    let joined: @mutable [u8] = match flag {{
        true -> @mutable left_bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable right_bank.lanes[0u64].bytes[1u64..5u64]
    }};
    {conflict_stmt}
    joined[1u64] = 84u8;
    transition {expected_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        // B1d: `transition`-returned views via helpers `pick_transition_bytes` & `pick_transition_leaf_first`
        cases.push(GeneratedCase {
            name: format!("b1d_valid_transition_return_bytes_{flag_value}"),
            family: "B_branch_join",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(55u64);
    mutable other_bank: Bank = make_bank(56u64);
    let flag: bool8 = {flag_value};
    let joined: @mutable [u8] = pick_transition_bytes(@mutable bank, flag);
    let narrowed: @mutable [u8] = narrow_mut_slice(joined);
    other_bank.tag = 803u64;
    narrowed[0u64] = 92u8;
    bank.tag = 803u64;
    transition bank.lanes[{expected_lane}].bytes[{expected_byte_index}] == 92u8 && bank.tag == 803u64 && other_bank.tag == 803u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        for (arm_label, conflict_stmt) in [
            ("arm0_write", "bank.lanes[0u64].bytes[2u64] = 5u8;"),
            ("arm1_write", "bank.lanes[1u64].bytes[3u64] = 6u8;"),
        ] {
            cases.push(GeneratedCase {
                name: format!("b1d_invalid_transition_return_bytes_{flag_value}_{arm_label}"),
                family: "B_branch_join",
                expect_valid: false,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(55u64);
    let flag: bool8 = {flag_value};
    let joined: @mutable [u8] = pick_transition_bytes(@mutable bank, flag);
    {conflict_stmt}
    joined[1u64] = 92u8;
    transition bank.lanes[{expected_lane}].bytes[{expected_byte_index}] == 92u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        cases.push(GeneratedCase {
            name: format!("b1e_valid_transition_return_leaf_{flag_value}"),
            family: "B_branch_join",
            expect_valid: true,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(56u64);
    let flag: bool8 = {flag_value};
    let item_index: u64 = 1u64;
    let chosen: @mutable u64 = forward_mut_u64(pick_transition_leaf_first(@mutable bank, flag, item_index));
    bank.tag = 804u64;
    $chosen = 904u64;
    transition bank.lanes[{expected_lane}].items[1u64].first == 904u64 && bank.tag == 804u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        cases.push(GeneratedCase {
            name: format!("b1e_invalid_transition_return_leaf_{flag_value}_conflict"),
            family: "B_branch_join",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(56u64);
    let flag: bool8 = {flag_value};
    let item_index: u64 = 1u64;
    let chosen: @mutable u64 = forward_mut_u64(pick_transition_leaf_first(@mutable bank, flag, item_index));
    bank.lanes[0u64].items[1u64].first = 3u64;
    $chosen = 904u64;
    transition bank.lanes[{expected_lane}].items[1u64].first == 904u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // B2: Nested 2-level `match` joins returning `@mutable u64` and `@mutable [u8]` across all 4 flag combinations!
    for (outer_flag, inner_flag, expected_expression) in [
        (
            "true",
            "true",
            "bank.lanes[0u64].items[1u64].first == 4242u64",
        ),
        (
            "true",
            "false",
            "bank.lanes[0u64].items[1u64].second == 4242u64",
        ),
        (
            "false",
            "true",
            "bank.lanes[1u64].items[1u64].first == 4242u64",
        ),
        (
            "false",
            "false",
            "bank.lanes[1u64].items[1u64].first == 4242u64",
        ),
    ] {
        cases.push(GeneratedCase {
            name: format!("b2_valid_nested_match_u64_{outer_flag}_{inner_flag}"),
            family: "B_branch_join",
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
    transition {expected_expression} && bank.tag == 909u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    for (arm_label, conflict_stmt) in [
        ("inner_true", "bank.lanes[0u64].items[1u64].first = 1u64;"),
        ("inner_false", "bank.lanes[0u64].items[1u64].second = 2u64;"),
        ("outer_false", "bank.lanes[1u64].items[1u64].first = 3u64;"),
    ] {
        cases.push(GeneratedCase {
            name: format!("b2_invalid_nested_match_u64_conflict_{arm_label}"),
            family: "B_branch_join",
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
    {conflict_stmt}
    $chosen = 4242u64;
    transition bank.lanes[0u64].items[1u64].second == 4242u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // B2b: Nested 2-level `match` join returning `@mutable [u8]` + post-join subslice
    for (outer_flag, inner_flag, expected_expression) in [
        ("true", "true", "bank.lanes[0u64].bytes[2u64] == 73u8"),
        ("true", "false", "bank.lanes[0u64].bytes[5u64] == 73u8"),
        ("false", "true", "bank.lanes[1u64].bytes[3u64] == 73u8"),
    ] {
        cases.push(GeneratedCase {
            name: format!("b2b_valid_nested_match_bytes_{outer_flag}_{inner_flag}"),
            family: "B_branch_join",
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
    transition {expected_expression} && bank.tag == 910u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    for (arm_label, conflict_stmt) in [
        ("inner_true", "bank.lanes[0u64].bytes[2u64] = 1u8;"),
        ("inner_false", "bank.lanes[0u64].bytes[5u64] = 2u8;"),
        ("outer_false", "bank.lanes[1u64].bytes[3u64] = 3u8;"),
    ] {
        cases.push(GeneratedCase {
            name: format!("b2b_invalid_nested_match_bytes_conflict_{arm_label}"),
            family: "B_branch_join",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(85u64);
    let outer_flag: bool8 = true;
    let inner_flag: bool8 = true;
    let joined: @mutable [u8] = match outer_flag {{
        true -> match inner_flag {{
            true -> @mutable bank.lanes[0u64].bytes[1u64..4u64],
            false -> @mutable bank.lanes[0u64].bytes[4u64..7u64]
        }},
        false -> @mutable bank.lanes[1u64].bytes[2u64..5u64]
    }};
    let narrowed: @mutable [u8] = @mutable joined[1u64..3u64];
    {conflict_stmt}
    narrowed[0u64] = 73u8;
    transition bank.lanes[0u64].bytes[2u64] == 73u8 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    cases
}

fn generate_family_c_helper_return_and_reborrow_cases() -> Vec<GeneratedCase> {
    let mut cases = Vec::new();

    let helper_scenarios: &[(&str, &str, &str, &str, &str, bool)] = &[
        (
            "direct_leaf_helper",
            "let item_index: u64 = 2u64;\n    let target: @mutable u64 = pick_lane0_leaf_first(@mutable bank, item_index);",
            "$target = 701u64;",
            "bank.lanes[0u64].items[2u64].first == 701u64",
            "bank.lanes[0u64].items[0u64].first = 1u64;",
            true,
        ),
        (
            "chained_leaf_helper",
            "let item_index: u64 = 3u64;\n    let target: @mutable u64 = forward_mut_u64(chained_pick_lane0_leaf_first(@mutable bank, item_index));",
            "$target = 702u64;",
            "bank.lanes[0u64].items[3u64].first == 702u64",
            "bank.lanes[0u64].items[1u64].first = 2u64;",
            true,
        ),
        (
            "branch_return_leaf_helper",
            "let flag: bool8 = false;\n    let item_index: u64 = 2u64;\n    let target: @mutable u64 = forward_mut_u64(pick_branch_leaf_first(@mutable bank, flag, item_index));",
            "$target = 704u64;",
            "bank.lanes[1u64].items[2u64].first == 704u64",
            "bank.lanes[0u64].items[2u64].first = 4u64;",
            true,
        ),
        (
            "direct_subslice_helper",
            "let view: @mutable [u8] = pick_lane0_subslice(@mutable bank);",
            "view[1u64] = 81u8;",
            "bank.lanes[0u64].bytes[3u64] == 81u8",
            "bank.lanes[0u64].bytes[3u64] = 1u8;",
            false,
        ),
        (
            "chained_subslice_helper",
            "let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);",
            "view[0u64] = 82u8;",
            "bank.lanes[0u64].bytes[3u64] == 82u8",
            "bank.lanes[0u64].bytes[3u64] = 2u8;",
            false,
        ),
        (
            "forwarded_chained_subslice_helper",
            "let view: @mutable [u8] = forward_mut_slice(chained_pick_lane1_subslice(@mutable bank));",
            "view[1u64] = 83u8;",
            "bank.lanes[1u64].bytes[4u64] == 83u8",
            "bank.lanes[1u64].bytes[4u64] = 3u8;",
            false,
        ),
        (
            "branch_return_subslice_helper",
            "let flag: bool8 = true;\n    let outer: @mutable [u8] = pick_branch_bytes(@mutable bank, flag);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "view[1u64] = 84u8;",
            "bank.lanes[0u64].bytes[3u64] == 84u8",
            "bank.lanes[1u64].bytes[3u64] = 4u8;",
            false,
        ),
        (
            "transition_return_subslice_helper",
            "let flag: bool8 = false;\n    let outer: @mutable [u8] = pick_transition_bytes(@mutable bank, flag);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "view[0u64] = 85u8;",
            "bank.lanes[1u64].bytes[3u64] == 85u8",
            "bank.lanes[0u64].bytes[2u64] = 5u8;",
            false,
        ),
        (
            "match_over_two_helper_returns",
            "let flag: bool8 = true;\n    let view: @mutable [u8] = match flag {\n        true -> chained_pick_lane0_subslice(@mutable bank),\n        false -> chained_pick_lane1_subslice(@mutable bank)\n    };",
            "view[0u64] = 86u8;",
            "bank.lanes[0u64].bytes[3u64] == 86u8",
            "bank.lanes[1u64].bytes[3u64] = 6u8;",
            false,
        ),
        (
            "match_over_two_leaf_helper_returns",
            "let flag: bool8 = false;\n    let item_index: u64 = 1u64;\n    let target: @mutable u64 = match flag {\n        true -> pick_lane0_leaf_first(@mutable bank, item_index),\n        false -> pick_lane1_leaf_first(@mutable bank, item_index)\n    };",
            "$target = 708u64;",
            "bank.lanes[1u64].items[1u64].first == 708u64",
            "bank.lanes[0u64].items[1u64].first = 8u64;",
            true,
        ),
    ];

    for (label, derive_code, use_code, check_expression, conflict_stmt, allows_same_bank_sibling) in
        helper_scenarios
    {
        if *allows_same_bank_sibling {
            for (disjoint_label, disjoint_stmt, disjoint_check) in [
                ("tag", "bank.tag = 71u64;", "bank.tag == 71u64"),
                (
                    "extra",
                    "bank.extra[2u64] = 44u8;",
                    "bank.extra[2u64] == 44u8",
                ),
            ] {
                cases.push(GeneratedCase {
                    name: format!("c1_valid_{label}_disjoint_{disjoint_label}"),
                    family: "C_helper_reborrow",
                    expect_valid: true,
                    needs_terminates: false,
                    body: format!(
                        r#"    mutable bank: Bank = make_bank(100u64);
    {derive_code}
    {disjoint_stmt}
    {use_code}
    transition {check_expression} && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                    ),
                });
            }
        } else {
            for (disjoint_label, disjoint_stmt, disjoint_check) in [
                (
                    "other_tag",
                    "other_bank.tag = 71u64;",
                    "other_bank.tag == 71u64",
                ),
                (
                    "other_extra",
                    "other_bank.extra[2u64] = 44u8;",
                    "other_bank.extra[2u64] == 44u8",
                ),
            ] {
                cases.push(GeneratedCase {
                    name: format!("c1_valid_{label}_disjoint_{disjoint_label}"),
                    family: "C_helper_reborrow",
                    expect_valid: true,
                    needs_terminates: false,
                    body: format!(
                        r#"    mutable bank: Bank = make_bank(100u64);
    mutable other_bank: Bank = make_bank(101u64);
    {derive_code}
    {disjoint_stmt}
    {use_code}
    transition {check_expression} && {disjoint_check} {{
        true -> ok(),
        false -> bad()
    }}"#
                    ),
                });
            }
        }

        cases.push(GeneratedCase {
            name: format!("c1_invalid_{label}_conflict"),
            family: "C_helper_reborrow",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(100u64);
    {derive_code}
    {conflict_stmt}
    {use_code}
    transition {check_expression} {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // C2: Sequential reborrow chain + double-mutable-arg positive & negative twins
    cases.push(GeneratedCase {
        name: "c2_valid_sequential_reborrow_subslice_then_outer".to_owned(),
        family: "C_helper_reborrow",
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

    cases.push(GeneratedCase {
        name: "c2_invalid_use_outer_while_inner_live".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(110u64);
    let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[..];
    let middle: @mutable [u8] = @mutable outer[1u64..6u64];
    let inner: @mutable [u8] = narrow_mut_slice(middle);
    outer[0u64] = 66u8;
    inner[0u64] = 55u8;
    transition bank.lanes[0u64].bytes[2u64] == 55u8 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "c2_valid_two_disjoint_mut_args_helper_and_tag".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(120u64);
    let item_index: u64 = 2u64;
    let chosen: @mutable u64 = pick_lane1_leaf_first(@mutable bank, item_index);
    bump_two_u64(chosen, @mutable bank.tag);
    transition bank.lanes[1u64].items[2u64].first == 146u64 && bank.tag == 422u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "c2_invalid_two_overlapping_mut_args_helper".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(120u64);
    let item_index: u64 = 2u64;
    let chosen: @mutable u64 = pick_lane1_leaf_first(@mutable bank, item_index);
    bump_two_u64(chosen, @mutable bank.lanes[1u64].items[0u64].first);
    transition bank.tag > 0u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "c2_valid_two_disjoint_slices_helper_and_other_bank".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(130u64);
    mutable other_bank: Bank = make_bank(131u64);
    let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);
    bump_two_slices(view, @mutable other_bank.extra[1u64..4u64]);
    transition bank.lanes[0u64].bytes[3u64] == 14u8 && other_bank.extra[1u64] == 33u8 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "c2_invalid_two_overlapping_slices_helper".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(130u64);
    let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);
    bump_two_slices(view, @mutable bank.lanes[0u64].bytes[2u64..6u64]);
    transition bank.tag > 0u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    // C3: Shared helper return + chained shared narrow + negative write-while-shared
    cases.push(GeneratedCase {
        name: "c3_valid_shared_helper_chain_and_disjoint_write".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(140u64);
    mutable other_bank: Bank = make_bank(141u64);
    let first_view: @[u8] = pick_lane0_subslice_shared(@bank);
    let second_view: @[u8] = narrow_shared_slice(first_view);
    let leaf_ref: @u64 = forward_shared_u64(pick_lane0_leaf_first_shared(@bank, 0u64));
    other_bank.tag = 999u64;
    let total: u64 = read_slice_pair(second_view) +% $leaf_ref;
    transition total > 0u64 && other_bank.tag == 999u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "c3_invalid_shared_helper_chain_write_backing".to_owned(),
        family: "C_helper_reborrow",
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(140u64);
    let first_view: @[u8] = pick_lane0_subslice_shared(@bank);
    let second_view: @[u8] = narrow_shared_slice(first_view);
    bank.lanes[0u64].bytes[3u64] = 99u8;
    let total: u64 = read_slice_pair(second_view);
    transition total > 0u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases
}

fn generate_family_d_provider_dispatch_cases() -> Vec<GeneratedCase> {
    let mut cases = Vec::new();

    let argument_derivations: &[(&str, &str, &str, &str, bool)] = &[
        (
            "nested_static_subslice",
            "let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[1u64..7u64];\n    let view: @mutable [u8] = @mutable outer[1u64..5u64];",
            "bank.lanes[0u64].bytes[2u64] == 17u8",
            "bank.lanes[0u64].bytes[2u64]",
            true,
        ),
        (
            "runtime_full_slice",
            "let lane_index: u64 = 1u64;\n    let view: @mutable [u8] = @mutable bank.lanes[lane_index].bytes[..];",
            "bank.lanes[1u64].bytes[0u64] == 25u8",
            "bank.lanes[1u64].bytes[0u64]",
            true,
        ),
        (
            "helper_chained_subslice",
            "let view: @mutable [u8] = chained_pick_lane0_subslice(@mutable bank);",
            "bank.lanes[0u64].bytes[3u64] == 18u8",
            "bank.lanes[0u64].bytes[3u64]",
            false,
        ),
        (
            "match_joined_subslice",
            "let flag: bool8 = true;\n    let view: @mutable [u8] = match flag {\n        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],\n        false -> @mutable bank.lanes[1u64].bytes[1u64..5u64]\n    };",
            "bank.lanes[0u64].bytes[1u64] == 16u8",
            "bank.lanes[1u64].bytes[1u64]",
            true,
        ),
        (
            "transition_helper_narrowed",
            "let flag: bool8 = false;\n    let outer: @mutable [u8] = pick_transition_bytes(@mutable bank, flag);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "bank.lanes[1u64].bytes[3u64] == 28u8",
            "bank.lanes[0u64].bytes[3u64]",
            false,
        ),
    ];

    for (label, derive_code, check_expression, overlap_expression, allows_same_bank_sibling) in
        argument_derivations
    {
        if *allows_same_bank_sibling {
            cases.push(GeneratedCase {
                name: format!("d1_valid_provider_apply_{label}_with_disjoint_tag_ref"),
                family: "D_provider_dispatch",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(200u64);
    let tag_ref: @mutable u64 = @mutable bank.tag;
    {derive_code}
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(view, 5u8);
    $tag_ref = sum;
    transition {check_expression} && bank.tag == sum && sum > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });

            cases.push(GeneratedCase {
                name: format!("d2_valid_provider_pair_{label}_and_extra"),
                family: "D_provider_dispatch",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(210u64);
    {derive_code}
    let sum: u64 = dispatch_pair::<LocalSliceProvider>(view, @mutable bank.extra[0u64..4u64]);
    transition sum > 0u64 && bank.extra[0u64] == 35u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        } else {
            cases.push(GeneratedCase {
                name: format!("d1_valid_provider_apply_{label}_with_disjoint_other_tag_ref"),
                family: "D_provider_dispatch",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(200u64);
    mutable other_bank: Bank = make_bank(201u64);
    let tag_ref: @mutable u64 = @mutable other_bank.tag;
    {derive_code}
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(view, 5u8);
    $tag_ref = sum;
    transition {check_expression} && other_bank.tag == sum && sum > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });

            cases.push(GeneratedCase {
                name: format!("d2_valid_provider_pair_{label}_and_other_extra"),
                family: "D_provider_dispatch",
                expect_valid: true,
                needs_terminates: false,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(210u64);
    mutable other_bank: Bank = make_bank(211u64);
    {derive_code}
    let sum: u64 = dispatch_pair::<LocalSliceProvider>(view, @mutable other_bank.extra[0u64..4u64]);
    transition sum > 0u64 && other_bank.extra[0u64] == 35u8 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        cases.push(GeneratedCase {
            name: format!("d1_invalid_provider_apply_{label}_live_overlap_ref"),
            family: "D_provider_dispatch",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(200u64);
    let held: @mutable u8 = @mutable {overlap_expression};
    {derive_code}
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(view, 5u8);
    $held = 99u8;
    transition sum > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });

        let second_argument_conflict = if *label == "runtime_full_slice" {
            "@mutable bank.lanes[1u64].bytes[0u64..4u64]"
        } else {
            "@mutable bank.lanes[0u64].bytes[0u64..4u64]"
        };
        cases.push(GeneratedCase {
            name: format!("d2_invalid_provider_pair_{label}_overlapping_second_arg"),
            family: "D_provider_dispatch",
            expect_valid: false,
            needs_terminates: false,
            body: format!(
                r#"    mutable bank: Bank = make_bank(210u64);
    {derive_code}
    let sum: u64 = dispatch_pair::<LocalSliceProvider>(view, {second_argument_conflict});
    transition sum > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    // Shared provider inspect + negative shared-to-mut provider call
    cases.push(GeneratedCase {
        name: "d3_valid_shared_provider_inspect_4layer".to_owned(),
        family: "D_provider_dispatch",
        expect_valid: true,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(220u64);
    mutable other_bank: Bank = make_bank(221u64);
    let shared_outer: @[u8] = pick_lane0_subslice_shared(@bank);
    let shared_inner: @[u8] = narrow_shared_slice(shared_outer);
    other_bank.tag = 777u64;
    let sum: u64 = dispatch_inspect::<LocalSliceProvider>(shared_inner);
    transition sum == 27u64 && other_bank.tag == 777u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "d3_invalid_shared_view_passed_to_mut_provider".to_owned(),
        family: "D_provider_dispatch",
        expect_valid: false,
        needs_terminates: false,
        body: r#"    mutable bank: Bank = make_bank(220u64);
    let shared_outer: @[u8] = pick_lane0_subslice_shared(@bank);
    let shared_inner: @[u8] = narrow_shared_slice(shared_outer);
    let sum: u64 = dispatch_apply::<LocalSliceProvider>(shared_inner, 1u8);
    transition sum > 0u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases
}

fn generate_family_e_loop_transition_view_cases() -> Vec<GeneratedCase> {
    let mut cases = Vec::new();

    for (label, derive_code, expect_byte, overlap_stmt, allows_same_bank_sibling) in [
        (
            "nested_static_subslice",
            "let outer: @mutable [u8] = @mutable bank.lanes[0u64].bytes[1u64..7u64];\n    let view: @mutable [u8] = @mutable outer[1u64..5u64];",
            "bank.lanes[0u64].bytes[2u64] == 15u8",
            "bank.lanes[0u64].bytes[2u64] = 9u8;",
            true,
        ),
        (
            "runtime_full_slice",
            "let lane_index: u64 = 1u64;\n    let view: @mutable [u8] = @mutable bank.lanes[lane_index].bytes[..];",
            "bank.lanes[1u64].bytes[0u64] == 23u8",
            "bank.lanes[1u64].bytes[0u64] = 9u8;",
            true,
        ),
        (
            "helper_chained_subslice",
            "let view: @mutable [u8] = chained_pick_lane1_subslice(@mutable bank);",
            "bank.lanes[1u64].bytes[3u64] == 26u8",
            "bank.lanes[1u64].bytes[3u64] = 9u8;",
            false,
        ),
        (
            "match_joined_subslice",
            "let flag: bool8 = true;\n    let view: @mutable [u8] = match flag {\n        true -> @mutable bank.lanes[0u64].bytes[2u64..6u64],\n        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]\n    };",
            "bank.lanes[0u64].bytes[2u64] == 15u8",
            "bank.lanes[1u64].bytes[2u64] = 9u8;",
            true,
        ),
        (
            "transition_helper_subslice",
            "let flag: bool8 = false;\n    let outer: @mutable [u8] = pick_transition_bytes(@mutable bank, flag);\n    let view: @mutable [u8] = narrow_mut_slice(outer);",
            "bank.lanes[1u64].bytes[3u64] == 26u8",
            "bank.lanes[0u64].bytes[3u64] = 9u8;",
            false,
        ),
    ] {
        if allows_same_bank_sibling {
            cases.push(GeneratedCase {
                name: format!("e1_valid_loop_write_view_{label}"),
                family: "E_loop_transition",
                expect_valid: true,
                needs_terminates: true,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(300u64);
    let tag_ref: @mutable u64 = @mutable bank.tag;
    {derive_code}
    let result: u64 = loop_write_view(view, 3u64, 0u64);
    $tag_ref = result;
    transition {expect_byte} && bank.tag == result && result > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        } else {
            cases.push(GeneratedCase {
                name: format!("e1_valid_loop_write_view_{label}"),
                family: "E_loop_transition",
                expect_valid: true,
                needs_terminates: true,
                body: format!(
                    r#"    mutable bank: Bank = make_bank(300u64);
    mutable other_bank: Bank = make_bank(301u64);
    let tag_ref: @mutable u64 = @mutable other_bank.tag;
    {derive_code}
    let result: u64 = loop_write_view(view, 3u64, 0u64);
    $tag_ref = result;
    transition {expect_byte} && other_bank.tag == result && result > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
                ),
            });
        }

        cases.push(GeneratedCase {
            name: format!("e1_invalid_loop_write_view_{label}_overlap"),
            family: "E_loop_transition",
            expect_valid: false,
            needs_terminates: true,
            body: format!(
                r#"    mutable bank: Bank = make_bank(300u64);
    {derive_code}
    {overlap_stmt}
    let result: u64 = loop_write_view(view, 3u64, 0u64);
    transition result > 0u64 {{
        true -> ok(),
        false -> bad()
    }}"#
            ),
        });
    }

    cases.push(GeneratedCase {
        name: "e2_valid_loop_read_shared_view_with_disjoint_write".to_owned(),
        family: "E_loop_transition",
        expect_valid: true,
        needs_terminates: true,
        body: r#"    mutable bank: Bank = make_bank(310u64);
    mutable other_bank: Bank = make_bank(311u64);
    let shared_view: @[u8] = narrow_shared_slice(pick_lane0_subslice_shared(@bank));
    other_bank.tag = 505u64;
    let result: u64 = loop_read_view(shared_view, 3u64, 0u64);
    transition result == 53u64 && other_bank.tag == 505u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases.push(GeneratedCase {
        name: "e2_invalid_loop_read_shared_view_write_backing".to_owned(),
        family: "E_loop_transition",
        expect_valid: false,
        needs_terminates: true,
        body: r#"    mutable bank: Bank = make_bank(310u64);
    let shared_view: @[u8] = narrow_shared_slice(pick_lane0_subslice_shared(@bank));
    bank.lanes[0u64].bytes[3u64] = 99u8;
    let result: u64 = loop_read_view(shared_view, 3u64, 0u64);
    transition result > 0u64 {
        true -> ok(),
        false -> bad()
    }"#
        .to_owned(),
    });

    cases
}

fn generate_all_cases() -> Vec<GeneratedCase> {
    let mut all = Vec::new();
    all.extend(generate_family_a_projection_and_subslice_cases());
    all.extend(generate_family_b_branch_join_cases());
    all.extend(generate_family_c_helper_return_and_reborrow_cases());
    all.extend(generate_family_d_provider_dispatch_cases());
    all.extend(generate_family_e_loop_transition_view_cases());
    all
}

fn render_standalone_program(case: &GeneratedCase) -> String {
    let terminates_clause = if case.needs_terminates {
        "terminates? "
    } else {
        ""
    };
    let prelude = prelude_for_bodies(&[case.body.as_str()]);
    format!(
        r#"{prelude}

public machine main() {terminates_clause}crashes? Trap {{
{body}
    machine ok() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#,
        body = case.body,
    )
}

fn render_batched_native_program(cases: &[&GeneratedCase]) -> String {
    let bodies: Vec<&str> = cases.iter().map(|case| case.body.as_str()).collect();
    let mut generated_source = prelude_for_bodies(&bodies);
    generated_source.push('\n');
    for (case_index, case) in cases.iter().enumerate() {
        let terminates_clause = if case.needs_terminates {
            "terminates? "
        } else {
            ""
        };
        generated_source.push_str(&format!(
            r#"
machine case_{case_index}() {terminates_clause}crashes? Trap {{
{body}
    machine ok() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#,
            body = case.body,
        ));
    }
    let any_terminates = cases.iter().any(|case| case.needs_terminates);
    let main_terminates = if any_terminates { "terminates? " } else { "" };
    generated_source.push_str(&format!(
        "\npublic machine main() {main_terminates}crashes? Trap {{\n"
    ));
    for case_index in 0..cases.len() {
        generated_source.push_str(&format!("    case_{case_index}();\n"));
    }
    generated_source.push_str("}\n");
    generated_source
}

fn check_single_case_in_process(
    scratch_root: &Path,
    case: &GeneratedCase,
) -> Option<FailureRecord> {
    let case_directory = scratch_root.join(&case.name);
    std::fs::create_dir_all(&case_directory).expect("create case directory");
    let source_path = case_directory.join("main.omg");
    std::fs::write(&source_path, render_standalone_program(case)).expect("write case source");

    let mut request = ProjectBuildRequest::new(&source_path);
    request.targets = TargetSelection::Host;
    request.offline = true;
    request.mode = ProjectBuildMode::Check {
        floor_only: false,
        verify: false,
    };

    let build_outcome = catch_unwind(AssertUnwindSafe(|| build_project(&request)));
    match build_outcome {
        Err(panic_payload) => {
            let message = panic_payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| {
                    panic_payload
                        .downcast_ref::<&str>()
                        .map(|text| (*text).to_owned())
                })
                .unwrap_or_else(|| "<non-string panic payload>".to_owned());
            Some(FailureRecord {
                name: case.name.clone(),
                family: case.family,
                expect_valid: case.expect_valid,
                kind: "ICE",
                detail: message,
            })
        }
        Ok(Ok(_)) => {
            if !case.expect_valid {
                Some(FailureRecord {
                    name: case.name.clone(),
                    family: case.family,
                    expect_valid: false,
                    kind: "SOUNDNESS_BUG_INVALID_ACCEPTED",
                    detail: "invalid overlapping-write negative twin was accepted by checker"
                        .to_owned(),
                })
            } else {
                None
            }
        }
        Ok(Err(failure)) => {
            let rendered = format!("{failure:?}");
            if case.expect_valid {
                Some(FailureRecord {
                    name: case.name.clone(),
                    family: case.family,
                    expect_valid: true,
                    kind: "FALSE_REJECTION",
                    detail: rendered,
                })
            } else if rendered.contains("stage: Some(Parsing)")
                || rendered.contains("Parse(InvalidSyntax)")
            {
                Some(FailureRecord {
                    name: case.name.clone(),
                    family: case.family,
                    expect_valid: false,
                    kind: "PARSE_ERROR_ON_NEGATIVE_TWIN",
                    detail: rendered,
                })
            } else {
                None
            }
        }
    }
}

#[test]
fn deterministic_stage06_composition_stress_suite() {
    let started = Instant::now();
    let cases = generate_all_cases();
    let valid_cases: Vec<&GeneratedCase> = cases.iter().filter(|case| case.expect_valid).collect();
    let invalid_cases: Vec<&GeneratedCase> =
        cases.iter().filter(|case| !case.expect_valid).collect();
    eprintln!(
        "composition_stress_fuzzer: generated {} total cases ({} valid, {} invalid)",
        cases.len(),
        valid_cases.len(),
        invalid_cases.len()
    );

    // 1. Run ALL valid 3-5 layer composed cases through full Stages 00-07 + Psi
    //    interpreter + Native x86-64/ARM64 compilation & execution (native == Psi)!
    let native_started = Instant::now();
    for (batch_index, chunk) in valid_cases.chunks(24).enumerate() {
        let batched_source = render_batched_native_program(chunk);
        let batch_name = format!("s06-comp-native-batch-{batch_index}");
        observations::assert_silent_return(
            || project::stage(&batch_name, &[("main.omg", batched_source.as_str())]),
            &["main.omg"],
        );
    }
    eprintln!(
        "composition_stress_fuzzer: batched native == Psi ({} valid cases in {} batches) finished in {:.2}s",
        valid_cases.len(),
        valid_cases.len().div_ceil(24),
        native_started.elapsed().as_secs_f64(),
    );

    // 2. Run a stratified end-to-end sample of negative twins across every family
    //    (all 140+ negative twins are checked in <5s by `source-compiler`'s
    //    `in_memory_stage06_composition_stress_matrix`; here we verify end-to-end
    //    `omega::build::build_project` refusal across every family in <15s).
    let sampled_negatives: Vec<&GeneratedCase> = {
        let mut selected = Vec::new();
        for family in [
            "A_proj_subslice",
            "B_branch_join",
            "C_helper_reborrow",
            "D_provider_dispatch",
            "E_loop_transition",
        ] {
            selected.extend(
                invalid_cases
                    .iter()
                    .copied()
                    .filter(|case| case.family == family)
                    .take(4),
            );
        }
        selected
    };
    let negative_started = Instant::now();
    let scratch = TemporaryDirectory::create("s06-comp-fuzzer", false).expect("create scratch dir");
    let worker_count = std::thread::available_parallelism()
        .map(|count| count.get().clamp(2, 4))
        .unwrap_or(4);
    let chunk_size = sampled_negatives.len().div_ceil(worker_count);
    let mut failures: Vec<FailureRecord> = Vec::new();

    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for chunk in sampled_negatives.chunks(chunk_size) {
            let scratch_path = scratch.path();
            handles.push(scope.spawn(move || {
                chunk
                    .iter()
                    .filter_map(|case| check_single_case_in_process(scratch_path, case))
                    .collect::<Vec<_>>()
            }));
        }
        for handle in handles {
            failures.extend(handle.join().expect("worker thread completed"));
        }
    });

    eprintln!(
        "composition_stress_fuzzer: {} end-to-end negative twins checked in {:.2}s ({} failures, total {:.2}s)",
        sampled_negatives.len(),
        negative_started.elapsed().as_secs_f64(),
        failures.len(),
        started.elapsed().as_secs_f64(),
    );

    if !failures.is_empty() {
        for failure in &failures {
            eprintln!(
                "FAILURE [{}] ({}, expect_valid={}) {}: {}",
                failure.kind, failure.family, failure.expect_valid, failure.name, failure.detail
            );
        }
        panic!(
            "composition_stress_fuzzer uncovered {} failures out of {} cases",
            failures.len(),
            cases.len()
        );
    }
}

/// Real `boundary trait` + `Build::select_provider` composition stress test
/// exercising 4-layer composed views (nested subslice, match join, transition
/// helper return, shared inspect) across both Psi and native execution, plus
/// negative overlapping-write twins.
#[test]
fn boundary_slot_provider_composition_stress() {
    let Some(target) = TargetProfile::host_if_supported().map(|profile| profile.target_name())
    else {
        return;
    };

    let valid_main = format!(
        r#"{BASE_TYPES}
boundary trait ByteService {{
    machine transform(view: @mutable [u8], delta: u8) -> u64
        requires view.length >= 2u64
        reaches none;
    machine inspect(view: @[u8]) -> u64
        requires view.length >= 2u64
        reaches none;
}}

LocalByteService satisfies ByteService {{
    machine transform(view: @mutable [u8], delta: u8) -> u64
        requires view.length >= 2u64
        reaches none
    {{
        view[0u64] = view[0u64] +% delta;
        (view[0u64] as u64) +% (view[1u64] as u64)
    }}

    machine inspect(view: @[u8]) -> u64
        requires view.length >= 2u64
        reaches none
    {{
        (view[0u64] as u64) +% (view[1u64] as u64)
    }}
}}

machine pick_window<'a>(bank: @'a mutable Bank, flag: bool8) -> @'a mutable [u8]
    ensures result.length == 4u64
{{
    transition flag {{
        true -> @mutable bank.lanes[0u64].bytes[1u64..5u64],
        false -> @mutable bank.lanes[1u64].bytes[2u64..6u64]
    }}
}}

public machine main() reaches ByteService invokes ByteService crashes? Trap {{
    mutable bank: Bank = make_bank(500u64);
    mutable other_bank: Bank = make_bank(501u64);
    let tag_ref: @mutable u64 = @mutable other_bank.tag;
    let outer: @mutable [u8] = pick_window(@mutable bank, true);
    let inner: @mutable [u8] = @mutable outer[1u64..3u64];
    let first_sum: u64 = ByteService::transform(inner, 4u8);
    $tag_ref = first_sum;

    let shared_outer: @[u8] = @bank.lanes[1u64].bytes[1u64..6u64];
    let shared_inner: @[u8] = shared_outer[1u64..4u64];
    let second_sum: u64 = ByteService::inspect(shared_inner);

    transition bank.lanes[0u64].bytes[2u64] == 16u8 && other_bank.tag == first_sum && second_sum == 45u64 {{
        true -> ok(),
        false -> bad()
    }}
    machine ok() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
    );

    let build = format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "boundary_comp_stress" }};
    Build::select_provider::<|app|::ByteService, |app|::LocalByteService>(builder, {target});
    Build::bind(builder, {target}::ProgramEntry, |app|::main);
}}
"#
    );

    observations::assert_silent_return(
        || {
            project::stage(
                "s06-boundary-comp-valid",
                &[
                    ("main.omg", valid_main.as_str()),
                    ("build.omg", build.as_str()),
                ],
            )
        },
        &[
            "build.omg",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
        ],
    );

    // Negative twin: overlapping live borrow across mutable boundary provider call.
    let invalid_main = valid_main
        .replace(
            "let tag_ref: @mutable u64 = @mutable other_bank.tag;",
            "let overlap_ref: @mutable u8 = @mutable bank.lanes[0u64].bytes[2u64];",
        )
        .replace("$tag_ref = first_sum;", "$overlap_ref = 99u8;");
    let (command_succeeded, stderr) = project::check(
        "s06-boundary-comp-invalid",
        &[
            ("main.omg", invalid_main.as_str()),
            ("build.omg", build.as_str()),
        ],
        &[
            "--check",
            "build.omg",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
        ],
    );
    assert!(
        !command_succeeded,
        "overlapping live borrow across boundary provider call must be rejected"
    );
    assert!(
        !stderr.contains("Parse(InvalidSyntax)"),
        "negative boundary twin must fail semantically, not at parse: {stderr}"
    );
}

/// Fail-closed zero-ICE regression guard for the 4 known Stage 06 / `psi/semantics`
/// runtime-indexed composition gaps tracked for unified origin algebra:
///   1. Subslice of a field on a runtime-indexed element (`byte_views.rs:1474`)
///   2. Chained helper forwarding a runtime-indexed returned slice (`borrowed_storage.rs:1788`)
///   3. 2-level runtime-indexed helper return (`storage_resolution.rs:1157`)
///   4. Slice-param helper -> subslice -> chained helper (`loan_sources.rs:112,154`)
///
/// Asserts zero panics/ICEs on every form AND sound rejection on every overlapping twin.
#[test]
fn known_stage06_origin_algebra_gaps_fail_closed_without_ice() {
    let scratch =
        TemporaryDirectory::create("s06-known-gaps", false).expect("create known-gaps dir");

    let gap_programs: &[(&str, &str)] = &[
        (
            "gap1_runtime_index_field_subslice_invalid_twin",
            r#"
public machine main() crashes? Trap {
    mutable bank: Bank = make_bank(1u64);
    let lane_index: u64 = 1u64;
    let view: @mutable [u8] = @mutable bank.lanes[lane_index].bytes[2u64..6u64];
    bank.lanes[1u64].bytes[3u64] = 9u8;
    view[1u64] = 77u8;
    transition bank.lanes[1u64].bytes[3u64] == 77u8 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
        ),
        (
            "gap2_erased_element_chained_helper_invalid_twin",
            r#"
machine pick_lane_subslice<'a>(bank: @'a mutable Bank, lane_index: u64) -> @'a mutable [u8]
    requires lane_index < 2u64
    ensures result.length == 4u64
{
    @mutable bank.lanes[lane_index].bytes[2u64..6u64]
}
machine narrow_mut<'a>(view: @'a mutable [u8]) -> @'a mutable [u8]
    requires view.length >= 4u64
    ensures result.length == 2u64
{
    @mutable view[1u64..3u64]
}
public machine main() crashes? Trap {
    mutable bank: Bank = make_bank(2u64);
    let lane_index: u64 = 1u64;
    let middle: @mutable [u8] = pick_lane_subslice(@mutable bank, lane_index);
    let view: @mutable [u8] = narrow_mut(middle);
    bank.lanes[0u64].bytes[3u64] = 9u8;
    view[0u64] = 77u8;
    transition bank.lanes[1u64].bytes[3u64] == 77u8 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
        ),
        (
            "gap3_two_level_runtime_index_helper_invalid_twin",
            r#"
machine pick_two_level<'a>(bank: @'a mutable Bank, lane_index: u64, item_index: u64) -> @'a mutable u64
    requires lane_index < 2u64 && item_index < 4u64
{
    @mutable bank.lanes[lane_index].items[item_index].first
}
public machine main() crashes? Trap {
    mutable bank: Bank = make_bank(3u64);
    let lane_index: u64 = 1u64;
    let item_index: u64 = 2u64;
    let target: @mutable u64 = pick_two_level(@mutable bank, lane_index, item_index);
    bank.lanes[0u64].items[0u64].first = 9u64;
    $target = 77u64;
    transition bank.lanes[1u64].items[2u64].first == 77u64 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
        ),
        (
            "gap4_slice_param_subslice_chained_invalid_twin",
            r#"
machine pick_from_lanes<'a>(lanes: @'a mutable [Lane], lane_index: u64) -> @'a mutable [u8]
    requires lane_index < lanes.length
    ensures result.length == 4u64
{
    @mutable lanes[lane_index].bytes[1u64..5u64]
}
machine narrow_mut<'a>(view: @'a mutable [u8]) -> @'a mutable [u8]
    requires view.length >= 4u64
    ensures result.length == 2u64
{
    @mutable view[1u64..3u64]
}
public machine main() crashes? Trap {
    mutable bank: Bank = make_bank(4u64);
    let lane_index: u64 = 1u64;
    let outer: @mutable [u8] = pick_from_lanes(@mutable bank.lanes[..], lane_index);
    let view: @mutable [u8] = narrow_mut(outer);
    bank.lanes[1u64].bytes[2u64] = 9u8;
    view[0u64] = 77u8;
    transition bank.lanes[1u64].bytes[2u64] == 77u8 { true -> ok(), false -> bad() }
    machine ok() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#,
        ),
    ];

    for (name, suffix) in gap_programs {
        let directory = scratch.path().join(name);
        std::fs::create_dir_all(&directory).expect("create gap dir");
        let source_path = directory.join("main.omg");
        std::fs::write(&source_path, format!("{BASE_TYPES}\n{suffix}")).expect("write gap source");
        let mut request = ProjectBuildRequest::new(&source_path);
        request.targets = TargetSelection::Host;
        request.offline = true;
        request.mode = ProjectBuildMode::Check {
            floor_only: false,
            verify: false,
        };
        let outcome = catch_unwind(AssertUnwindSafe(|| build_project(&request)))
            .expect("known gap check must never ICE/panic");
        assert!(
            outcome.is_err(),
            "known gap overlapping-write twin `{name}` must be soundly rejected"
        );
    }
}
