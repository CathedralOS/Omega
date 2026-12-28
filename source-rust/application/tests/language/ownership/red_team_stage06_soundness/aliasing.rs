// Category 1: Aliased `@mutable` borrows through nested fields, runtime-indexed
// array elements, subslices, returned views, branch joins, helper calls, and
// sum-variant payloads.

use super::{assert_all_evil_rejected, assert_all_evil_with_prelude, assert_all_legal_twins};

const INNER_OUTER: &str =
    "data Inner [copy] { x: i64; y: i64; }\ndata Outer [copy] { inner: Inner; z: i64; }";

#[test]
fn evil_aliasing_local_and_nested_fields() {
    assert_all_evil_rejected(&[
        (
            "two_mutable_refs_same_local",
            "machine main() {\n    mutable cell: i64 = 1;\n    let first: @mutable i64 = @mutable cell;\n    let second: @mutable i64 = @mutable cell;\n    $first = 2; $second = 3;\n}",
        ),
        (
            "shared_and_mutable_ref_same_local",
            "machine main() crashes? Trap {\n    mutable cell: i64 = 1;\n    let reader: @i64 = @cell;\n    let writer: @mutable i64 = @mutable cell;\n    $writer = 2;\n    transition $reader == 1 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "mutate_backing_while_shared_ref_live",
            "machine main() crashes? Trap {\n    mutable cell: i64 = 1;\n    let reader: @i64 = @cell;\n    cell = 2;\n    transition $reader == 1 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "read_backing_while_mutable_ref_live",
            "machine main() crashes? Trap {\n    mutable cell: i64 = 1;\n    let writer: @mutable i64 = @mutable cell;\n    let observed: i64 = cell;\n    $writer = 2;\n    transition observed == 1 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
    ]);
    assert_all_evil_with_prelude(
        INNER_OUTER,
        &[
            (
                "two_mutable_refs_same_nested_field",
                "machine main() {\n    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };\n    let a: @mutable i64 = @mutable root.inner.x;\n    let b: @mutable i64 = @mutable root.inner.x;\n    $a = 10; $b = 20;\n}",
            ),
            (
                "mutable_parent_and_mutable_nested_field",
                "machine main() {\n    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };\n    let parent: @mutable Inner = @mutable root.inner;\n    let child: @mutable i64 = @mutable root.inner.x;\n    $child = 10; parent.y = 20;\n}",
            ),
            (
                "mutable_root_and_mutable_deep_field",
                "machine main() {\n    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };\n    let whole: @mutable Outer = @mutable root;\n    let deep: @mutable i64 = @mutable root.inner.x;\n    $deep = 10; whole.z = 20;\n}",
            ),
            (
                "shared_root_and_mutable_nested_field",
                "machine main() crashes? Trap {\n    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };\n    let snap: @Outer = @root;\n    let deep: @mutable i64 = @mutable root.inner.x;\n    $deep = 99;\n    transition snap.inner.x == 1 { true -> {}, false -> { crash Trap; }, }\n}",
            ),
            (
                "mutable_root_and_shared_nested_field",
                "machine main() crashes? Trap {\n    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };\n    let whole: @mutable Outer = @mutable root;\n    let deep: @i64 = @root.inner.x;\n    whole.inner.x = 99;\n    transition $deep == 1 { true -> {}, false -> { crash Trap; }, }\n}",
            ),
        ],
    );
}

#[test]
fn evil_aliasing_runtime_indexed_arrays() {
    assert_all_evil_rejected(&[
        (
            "two_mutable_refs_runtime_indexed_array",
            "machine attack(i: u64, j: u64) requires i < 4u64 requires j < 4u64 {\n    mutable arr: [i64; 4] = [1, 2, 3, 4];\n    let first: @mutable i64 = @mutable arr[i];\n    let second: @mutable i64 = @mutable arr[j];\n    $first = 10; $second = 20;\n}\nmachine main() { attack(0u64, 0u64); }",
        ),
        (
            "runtime_index_and_const_index_mutable_overlap",
            "machine attack(i: u64) requires i < 4u64 {\n    mutable arr: [i64; 4] = [1, 2, 3, 4];\n    let first: @mutable i64 = @mutable arr[i];\n    let second: @mutable i64 = @mutable arr[0u64];\n    $first = 10; $second = 20;\n}\nmachine main() { attack(0u64); }",
        ),
        (
            "shared_runtime_index_and_mutable_runtime_index",
            "machine attack(i: u64, j: u64) -> i64 requires i < 4u64 requires j < 4u64 {\n    mutable arr: [i64; 4] = [1, 2, 3, 4];\n    let reader: @i64 = @arr[i];\n    let writer: @mutable i64 = @mutable arr[j];\n    $writer = 99; $reader\n}\nmachine main() { let _: i64 = attack(1u64, 1u64); }",
        ),
        (
            "write_array_element_while_runtime_ref_live",
            "machine attack(i: u64, k: u64) requires i < 4u64 requires k < 4u64 {\n    mutable arr: [i64; 4] = [1, 2, 3, 4];\n    let held: @mutable i64 = @mutable arr[i];\n    arr[k] = 77; $held = 88;\n}\nmachine main() { attack(2u64, 2u64); }",
        ),
        (
            "runtime_indexed_nested_field_same_field_overlap",
            "data Cell [copy] { x: i64; y: i64; }\nmachine attack(i: u64, j: u64) requires i < 2u64 requires j < 2u64 {\n    mutable arr: [Cell; 2] = [Cell { x: 1, y: 2 }, Cell { x: 3, y: 4 }];\n    let first: @mutable i64 = @mutable arr[i].x;\n    let second: @mutable i64 = @mutable arr[j].x;\n    $first = 10; $second = 20;\n}\nmachine main() { attack(0u64, 0u64); }",
        ),
    ]);
}

#[test]
fn evil_aliasing_subslices() {
    assert_all_evil_rejected(&[
        (
            "overlapping_const_subslices",
            "machine main() {\n    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    mutable left: @mutable [u8] = @mutable arr[0u64..3u64];\n    mutable right: @mutable [u8] = @mutable arr[2u64..4u64];\n    left[2u64] = 10u8; right[0u64] = 20u8;\n}",
        ),
        (
            "full_slice_and_subslice_mutable_overlap",
            "machine main() {\n    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    mutable full: @mutable [u8] = @mutable arr[..];\n    mutable sub: @mutable [u8] = @mutable arr[1u64..3u64];\n    full[1u64] = 10u8; sub[0u64] = 20u8;\n}",
        ),
        (
            "runtime_bounded_subslices_overlap",
            "machine attack(k: u64, m: u64) requires k <= 4u64 requires m <= 4u64 {\n    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    mutable first: @mutable [u8] = @mutable arr[0u64..k];\n    mutable second: @mutable [u8] = @mutable arr[m..4u64];\n    match first.length > 0u64 && second.length > 0u64 {\n        true -> { first[0u64] = 11u8; second[0u64] = 22u8; },\n        false -> {},\n    };\n}\nmachine main() { attack(3u64, 1u64); }",
        ),
        (
            "subslice_and_element_mutable_overlap",
            "machine main() {\n    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    mutable sub: @mutable [u8] = @mutable arr[1u64..3u64];\n    let elem: @mutable u8 = @mutable arr[2u64];\n    sub[1u64] = 10u8; $elem = 20u8;\n}",
        ),
        (
            "shared_subslice_and_mutable_subslice_overlap",
            "machine main() crashes? Trap {\n    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    let reader: @[u8] = @arr[0u64..3u64];\n    mutable writer: @mutable [u8] = @mutable arr[2u64..4u64];\n    writer[0u64] = 99u8;\n    transition reader[2u64] == 3u8 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
    ]);
}

#[test]
fn evil_aliasing_returned_views_joins_calls_and_sums() {
    assert_all_evil_rejected(&[
        (
            "returned_mutable_view_aliased_with_backing",
            "data Pair [copy] { left: i64; right: i64; }\nmachine borrow_left<'a>(pair: @'a mutable Pair) -> @'a mutable i64 { @mutable pair.left }\nmachine main() {\n    mutable pair: Pair = Pair { left: 1, right: 2 };\n    let alias: @mutable i64 = borrow_left(@mutable pair);\n    pair.left = 10; $alias = 20;\n}",
        ),
        (
            "returned_mutable_subslice_aliased_with_backing",
            "machine tail<'a>(buf: @'a mutable [u8; 4]) -> @'a mutable [u8] { @mutable buf[1u64..4u64] }\nmachine main() {\n    mutable buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    mutable window: @mutable [u8] = tail(@mutable buf);\n    buf[2u64] = 55u8; window[1u64] = 66u8;\n}",
        ),
        (
            "branch_join_mutable_borrow_aliased_after_join",
            "machine attack(flag: bool8) {\n    mutable a: i64 = 1; mutable b: i64 = 2;\n    let chosen: @mutable i64 = match flag { true -> @mutable a, false -> @mutable b, };\n    a = 99; $chosen = 42;\n}\nmachine main() { attack(true); }",
        ),
        (
            "helper_call_aliased_mutable_args",
            "machine bump_both(a: @mutable i64, b: @mutable i64) { $a = 10; $b = 20; }\nmachine main() { mutable cell: i64 = 1; bump_both(@mutable cell, @mutable cell); }",
        ),
        (
            "sum_variant_payload_mutable_alias_and_tag_overwrite",
            "data State [copy] { case Empty; case Full(value: i64); }\nmachine main() {\n    mutable box: State = State::Full { value: 7 };\n    match @mutable box {\n        State::Full { value } -> { box = State::Empty; $value = 99; },\n        State::Empty -> {},\n    };\n}",
        ),
    ]);
}

#[test]
fn legal_disjoint_aliasing_twins_match_psi_and_native() {
    assert_all_legal_twins(&[
        (
            "legal_disjoint_nested_fields_mutable",
            "data Inner [copy] { x: i64; y: i64; }\ndata Outer [copy] { inner: Inner; z: i64; }\nmachine main() crashes? Trap {\n    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };\n    let a: @mutable i64 = @mutable root.inner.x;\n    let b: @mutable i64 = @mutable root.inner.y;\n    $a = 10; $b = 20;\n    transition root.inner.x == 10 && root.inner.y == 20 && root.z == 3 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "legal_disjoint_const_array_elements_mutable",
            "machine main() crashes? Trap {\n    mutable arr: [i64; 4] = [1, 2, 3, 4];\n    let first: @mutable i64 = @mutable arr[0u64];\n    let second: @mutable i64 = @mutable arr[1u64];\n    $first = 10; $second = 20;\n    transition arr[0u64] == 10 && arr[1u64] == 20 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "legal_disjoint_const_subslices_mutable",
            "machine main() crashes? Trap {\n    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];\n    mutable left: @mutable [u8] = @mutable arr[0u64..2u64];\n    mutable right: @mutable [u8] = @mutable arr[2u64..4u64];\n    left[1u64] = 10u8; right[0u64] = 20u8;\n    transition arr[1u64] == 10u8 && arr[2u64] == 20u8 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "legal_helper_call_disjoint_fields",
            "data Pair [copy] { left: i64; right: i64; }\nmachine bump_both(a: @mutable i64, b: @mutable i64) { $a = 10; $b = 20; }\nmachine main() crashes? Trap {\n    mutable pair: Pair = Pair { left: 1, right: 2 };\n    bump_both(@mutable pair.left, @mutable pair.right);\n    transition pair.left == 10 && pair.right == 20 { true -> {}, false -> { crash Trap; }, }\n}",
        ),
        (
            "legal_branch_join_disjoint_third_local",
            "machine pick_and_write(flag: bool8) -> i64 {\n    mutable a: i64 = 1; mutable b: i64 = 2; mutable c: i64 = 3;\n    let chosen: @mutable i64 = match flag { true -> @mutable a, false -> @mutable b, };\n    c = 99; $chosen = 42; a +% b +% c\n}\nmachine main() crashes? Trap {\n    match pick_and_write(true) == 143 { true -> {}, false -> { crash Trap; }, };\n}",
        ),
    ]);
}
