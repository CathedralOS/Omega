// Category 1: Aliased `@mutable` borrows through nested fields, runtime-indexed
// array elements, subslices, returned views, branch joins, helper calls, and
// sum-variant payloads.

use super::{assert_evil_rejected, assert_legal_twin};

#[test]
fn evil_aliasing_local_and_nested_fields() {
    // 1. Two `@mutable` refs to same local
    assert_evil_rejected(
        "two_mutable_refs_same_local",
        r"machine main() {
    mutable cell: i64 = 1;
    let first: @mutable i64 = @mutable cell;
    let second: @mutable i64 = @mutable cell;
    $first = 2;
    $second = 3;
}",
    );

    // 2. Shared ref + `@mutable` ref to same local
    assert_evil_rejected(
        "shared_and_mutable_ref_same_local",
        r"machine main() crashes? Trap {
    mutable cell: i64 = 1;
    let reader: @i64 = @cell;
    let writer: @mutable i64 = @mutable cell;
    $writer = 2;
    transition $reader == 1 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // 3. Two `@mutable` refs to same nested field
    assert_evil_rejected(
        "two_mutable_refs_same_nested_field",
        r"data Inner [copy] { x: i64; y: i64; }
data Outer [copy] { inner: Inner; z: i64; }
machine main() {
    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };
    let a: @mutable i64 = @mutable root.inner.x;
    let b: @mutable i64 = @mutable root.inner.x;
    $a = 10;
    $b = 20;
}",
    );

    // 4. `@mutable` parent struct and `@mutable` nested child field
    assert_evil_rejected(
        "mutable_parent_and_mutable_nested_field",
        r"data Inner [copy] { x: i64; y: i64; }
data Outer [copy] { inner: Inner; z: i64; }
machine main() {
    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };
    let parent: @mutable Inner = @mutable root.inner;
    let child: @mutable i64 = @mutable root.inner.x;
    $child = 10;
    parent.y = 20;
}",
    );

    // 5. `@mutable` root and `@mutable` deep field
    assert_evil_rejected(
        "mutable_root_and_mutable_deep_field",
        r"data Inner [copy] { x: i64; y: i64; }
data Outer [copy] { inner: Inner; z: i64; }
machine main() {
    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };
    let whole: @mutable Outer = @mutable root;
    let deep: @mutable i64 = @mutable root.inner.x;
    $deep = 10;
    whole.z = 20;
}",
    );

    // 6. Shared root and `@mutable` nested field
    assert_evil_rejected(
        "shared_root_and_mutable_nested_field",
        r"data Inner [copy] { x: i64; y: i64; }
data Outer [copy] { inner: Inner; z: i64; }
machine main() crashes? Trap {
    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };
    let snap: @Outer = @root;
    let deep: @mutable i64 = @mutable root.inner.x;
    $deep = 99;
    transition snap.inner.x == 1 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // 7. `@mutable` root and shared nested field
    assert_evil_rejected(
        "mutable_root_and_shared_nested_field",
        r"data Inner [copy] { x: i64; y: i64; }
data Outer [copy] { inner: Inner; z: i64; }
machine main() crashes? Trap {
    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };
    let whole: @mutable Outer = @mutable root;
    let deep: @i64 = @root.inner.x;
    whole.inner.x = 99;
    transition $deep == 1 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // 8. Mutate backing local while shared ref is live
    assert_evil_rejected(
        "mutate_backing_while_shared_ref_live",
        r"machine main() crashes? Trap {
    mutable cell: i64 = 1;
    let reader: @i64 = @cell;
    cell = 2;
    transition $reader == 1 { true -> {}, false -> { crash Trap; }, }
}",
    );

    // 9. Read backing local while `@mutable` ref is live
    assert_evil_rejected(
        "read_backing_while_mutable_ref_live",
        r"machine main() crashes? Trap {
    mutable cell: i64 = 1;
    let writer: @mutable i64 = @mutable cell;
    let observed: i64 = cell;
    $writer = 2;
    transition observed == 1 { true -> {}, false -> { crash Trap; }, }
}",
    );
}

#[test]
fn evil_aliasing_runtime_indexed_arrays() {
    // 10. Two `@mutable` refs to runtime-indexed array elements (i, j may alias)
    assert_evil_rejected(
        "two_mutable_refs_runtime_indexed_array",
        r"machine attack(i: u64, j: u64)
requires i < 4u64
requires j < 4u64
{
    mutable arr: [i64; 4] = [1, 2, 3, 4];
    let first: @mutable i64 = @mutable arr[i];
    let second: @mutable i64 = @mutable arr[j];
    $first = 10;
    $second = 20;
}
machine main() { attack(0u64, 0u64); }",
    );

    // 11. Runtime-indexed `@mutable` element overlapping constant-indexed `@mutable` element
    assert_evil_rejected(
        "runtime_index_and_const_index_mutable_overlap",
        r"machine attack(i: u64)
requires i < 4u64
{
    mutable arr: [i64; 4] = [1, 2, 3, 4];
    let first: @mutable i64 = @mutable arr[i];
    let second: @mutable i64 = @mutable arr[0u64];
    $first = 10;
    $second = 20;
}
machine main() { attack(0u64); }",
    );

    // 12. Shared runtime-indexed element and `@mutable` runtime-indexed element
    assert_evil_rejected(
        "shared_runtime_index_and_mutable_runtime_index",
        r"machine attack(i: u64, j: u64) -> i64
requires i < 4u64
requires j < 4u64
{
    mutable arr: [i64; 4] = [1, 2, 3, 4];
    let reader: @i64 = @arr[i];
    let writer: @mutable i64 = @mutable arr[j];
    $writer = 99;
    $reader
}
machine main() { let _: i64 = attack(1u64, 1u64); }",
    );

    // 13. Direct array write while runtime-indexed `@mutable` element ref is live
    assert_evil_rejected(
        "write_array_element_while_runtime_ref_live",
        r"machine attack(i: u64, k: u64)
requires i < 4u64
requires k < 4u64
{
    mutable arr: [i64; 4] = [1, 2, 3, 4];
    let held: @mutable i64 = @mutable arr[i];
    arr[k] = 77;
    $held = 88;
}
machine main() { attack(2u64, 2u64); }",
    );

    // 14. Same field of two runtime-indexed array elements
    assert_evil_rejected(
        "runtime_indexed_nested_field_same_field_overlap",
        r"data Cell [copy] { x: i64; y: i64; }
machine attack(i: u64, j: u64)
requires i < 2u64
requires j < 2u64
{
    mutable arr: [Cell; 2] = [Cell { x: 1, y: 2 }, Cell { x: 3, y: 4 }];
    let first: @mutable i64 = @mutable arr[i].x;
    let second: @mutable i64 = @mutable arr[j].x;
    $first = 10;
    $second = 20;
}
machine main() { attack(0u64, 0u64); }",
    );
}

#[test]
fn evil_aliasing_subslices() {
    // 15. Overlapping constant subslices
    assert_evil_rejected(
        "overlapping_const_subslices",
        r"machine main() {
    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable left: @mutable [u8] = @mutable arr[0u64..3u64];
    mutable right: @mutable [u8] = @mutable arr[2u64..4u64];
    left[2u64] = 10u8;
    right[0u64] = 20u8;
}",
    );

    // 16. Full mutable slice and mutable subslice overlap
    assert_evil_rejected(
        "full_slice_and_subslice_mutable_overlap",
        r"machine main() {
    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable full: @mutable [u8] = @mutable arr[..];
    mutable sub: @mutable [u8] = @mutable arr[1u64..3u64];
    full[1u64] = 10u8;
    sub[0u64] = 20u8;
}",
    );

    // 17. Runtime-bounded subslices that may overlap
    assert_evil_rejected(
        "runtime_bounded_subslices_overlap",
        r"machine attack(k: u64, m: u64)
requires k <= 4u64
requires m <= 4u64
{
    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable first: @mutable [u8] = @mutable arr[0u64..k];
    mutable second: @mutable [u8] = @mutable arr[m..4u64];
    match first.length > 0u64 && second.length > 0u64 {
        true -> {
            first[0u64] = 11u8;
            second[0u64] = 22u8;
        },
        false -> {},
    };
}
machine main() { attack(3u64, 1u64); }",
    );

    // 18. Subslice and element inside subslice
    assert_evil_rejected(
        "subslice_and_element_mutable_overlap",
        r"machine main() {
    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable sub: @mutable [u8] = @mutable arr[1u64..3u64];
    let elem: @mutable u8 = @mutable arr[2u64];
    sub[1u64] = 10u8;
    $elem = 20u8;
}",
    );

    // 19. Shared subslice and overlapping mutable subslice
    assert_evil_rejected(
        "shared_subslice_and_mutable_subslice_overlap",
        r"machine main() crashes? Trap {
    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let reader: @[u8] = @arr[0u64..3u64];
    mutable writer: @mutable [u8] = @mutable arr[2u64..4u64];
    writer[0u64] = 99u8;
    transition reader[2u64] == 3u8 { true -> {}, false -> { crash Trap; }, }
}",
    );
}

#[test]
fn evil_aliasing_returned_views_joins_calls_and_sums() {
    // 20. Returned `@mutable` ref to field aliased with backing struct field
    assert_evil_rejected(
        "returned_mutable_view_aliased_with_backing",
        r"data Pair [copy] { left: i64; right: i64; }
machine borrow_left<'a>(pair: @'a mutable Pair) -> @'a mutable i64 {
    @mutable pair.left
}
machine main() {
    mutable pair: Pair = Pair { left: 1, right: 2 };
    let alias: @mutable i64 = borrow_left(@mutable pair);
    pair.left = 10;
    $alias = 20;
}",
    );

    // 21. Returned `@mutable` subslice aliased with backing array
    assert_evil_rejected(
        "returned_mutable_subslice_aliased_with_backing",
        r"machine tail<'a>(buf: @'a mutable [u8; 4]) -> @'a mutable [u8] {
    @mutable buf[1u64..4u64]
}
machine main() {
    mutable buf: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable window: @mutable [u8] = tail(@mutable buf);
    buf[2u64] = 55u8;
    window[1u64] = 66u8;
}",
    );

    // 22. Branch join borrows `a` or `b`, then caller mutates `a` while joined ref is live
    assert_evil_rejected(
        "branch_join_mutable_borrow_aliased_after_join",
        r"machine attack(flag: bool8) {
    mutable a: i64 = 1;
    mutable b: i64 = 2;
    let chosen: @mutable i64 = match flag {
        true -> @mutable a,
        false -> @mutable b,
    };
    a = 99;
    $chosen = 42;
}
machine main() { attack(true); }",
    );

    // 23. Helper call passing two aliased `@mutable` args
    assert_evil_rejected(
        "helper_call_aliased_mutable_args",
        r"machine bump_both(a: @mutable i64, b: @mutable i64) {
    $a = 10;
    $b = 20;
}
machine main() {
    mutable cell: i64 = 1;
    bump_both(@mutable cell, @mutable cell);
}",
    );

    // 24. Sum-variant payload `@mutable` borrow while overwriting the whole sum
    assert_evil_rejected(
        "sum_variant_payload_mutable_alias_and_tag_overwrite",
        r"data State [copy] {
    case Empty;
    case Full(value: i64);
}
machine main() {
    mutable box: State = State::Full { value: 7 };
    match @mutable box {
        State::Full { value } -> {
            box = State::Empty;
            $value = 99;
        },
        State::Empty -> {},
    };
}",
    );
}

#[test]
fn legal_disjoint_aliasing_twins_match_psi_and_native() {
    // Disjoint nested fields
    assert_legal_twin(
        "legal_disjoint_nested_fields_mutable",
        r"data Inner [copy] { x: i64; y: i64; }
data Outer [copy] { inner: Inner; z: i64; }
machine main() crashes? Trap {
    mutable root: Outer = Outer { inner: Inner { x: 1, y: 2 }, z: 3 };
    let a: @mutable i64 = @mutable root.inner.x;
    let b: @mutable i64 = @mutable root.inner.y;
    $a = 10;
    $b = 20;
    transition root.inner.x == 10 && root.inner.y == 20 && root.z == 3 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Disjoint constant array elements
    assert_legal_twin(
        "legal_disjoint_const_array_elements_mutable",
        r"machine main() crashes? Trap {
    mutable arr: [i64; 4] = [1, 2, 3, 4];
    let first: @mutable i64 = @mutable arr[0u64];
    let second: @mutable i64 = @mutable arr[1u64];
    $first = 10;
    $second = 20;
    transition arr[0u64] == 10 && arr[1u64] == 20 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Disjoint constant subslices
    assert_legal_twin(
        "legal_disjoint_const_subslices_mutable",
        r"machine main() crashes? Trap {
    mutable arr: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable left: @mutable [u8] = @mutable arr[0u64..2u64];
    mutable right: @mutable [u8] = @mutable arr[2u64..4u64];
    left[1u64] = 10u8;
    right[0u64] = 20u8;
    transition arr[1u64] == 10u8 && arr[2u64] == 20u8 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Helper call with disjoint fields
    assert_legal_twin(
        "legal_helper_call_disjoint_fields",
        r"data Pair [copy] { left: i64; right: i64; }
machine bump_both(a: @mutable i64, b: @mutable i64) {
    $a = 10;
    $b = 20;
}
machine main() crashes? Trap {
    mutable pair: Pair = Pair { left: 1, right: 2 };
    bump_both(@mutable pair.left, @mutable pair.right);
    transition pair.left == 10 && pair.right == 20 {
        true -> {},
        false -> { crash Trap; },
    }
}",
    );

    // Branch join disjoint from third local
    assert_legal_twin(
        "legal_branch_join_disjoint_third_local",
        r"machine pick_and_write(flag: bool8) -> i64 {
    mutable a: i64 = 1;
    mutable b: i64 = 2;
    mutable c: i64 = 3;
    let chosen: @mutable i64 = match flag {
        true -> @mutable a,
        false -> @mutable b,
    };
    c = 99;
    $chosen = 42;
    a +% b +% c
}
machine main() crashes? Trap {
    match pick_and_write(true) == 143 {
        true -> {},
        false -> { crash Trap; },
    };
}",
    );
}
