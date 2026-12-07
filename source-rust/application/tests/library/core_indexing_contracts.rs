//! End-to-end native and Psi tests for contract-gated core indexing
//! (`source/library/core/collections/indexing.omg` and `source/library/core/collections/slice.omg`).
//!
//! Bracket syntax and direct named calls to all 12 core indexing primitives, as
//! well as the `core/slice.omg` helpers (`slice_index`, `slice_range`), prove
//! their contracts through Stage 06 `CollectionRequirement` checking and execute
//! identically on Psi and native targets. Negative twins with out-of-bounds
//! indices or invalid ranges are refused at the contract obligation.

#[path = "../support/observations.rs"]
mod observations;
use observations::project;

use platform_custody::temporary_directory::TemporaryDirectory;

const BUILD: &str = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"core_indexing\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
";

fn stage(name: &str, main: &str) -> TemporaryDirectory {
    project::stage(name, &[("build.omg", BUILD), ("main.omg", main)])
}

/// Slice indexing, ranging, and `core/slice.omg` helpers agree on Psi and native.
#[test]
fn core_slice_indexing_primitives_and_helpers_agree_on_psi_and_native() {
    let main = r#"use {omega}/language/core/collections/indexing.omg as indexing;
use {omega}/language/core/collections/slice.omg as slice;

machine exercise_slice_ops(items: @mutable [u64], idx: u64) -> u64
requires items.length == 4, idx < 2
{
    let a: u64 = |indexing|::read::<u64>(items, idx);
    |indexing|::write::<u64>(items, idx, a +% 10);
    let sub_mut: @mutable [u64] = |indexing|::range_mut::<u64>(items, idx, idx + 2);
    let sub_val: u64 = |indexing|::read::<u64>(sub_mut, 0) +% |indexing|::read::<u64>(sub_mut, 1);
    let sub: @[u64] = |indexing|::range::<u64>(items, idx, idx + 2);
    let helper_sub: @[u64] = |slice|::slice_range::<u64>(sub, 0, 2);
    let helper_val: u64 = |slice|::slice_index::<u64>(helper_sub, 0) +% |slice|::slice_index::<u64>(helper_sub, 1);
    sub_val +% helper_val
}

public machine main() crashes? Trap {
    mutable s: [u64; 4] = [1, 2, 3, 4];
    let slice_sum: u64 = exercise_slice_ops(@mutable s[..], 1);
    // s[1] became 2 + 10 = 12, s[2] = 3 => sub_val = 15, helper_val = 15 => 30
    transition slice_sum == 30 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(|| stage("core-indexing-slice", main), &["build.omg"]);
}

/// Slice borrow / borrow_mut primitives agree on Psi and native.
#[test]
fn core_slice_borrow_primitives_agree_on_psi_and_native() {
    let main = r#"use {omega}/language/core/collections/indexing.omg as indexing;

machine take_ref(r: @u64) -> u64 { $r }
machine set_ref(r: @mutable u64, v: u64) { $r = v; }

machine exercise_slice_borrows(items: @mutable [u64], idx: u64) -> u64
requires items.length == 4, idx < 2
{
    let b: u64 = take_ref(|indexing|::borrow::<u64>(items, idx + 1));
    set_ref(|indexing|::borrow_mut::<u64>(items, idx + 1), b +% 20);
    |indexing|::read::<u64>(items, idx + 1)
}

public machine main() crashes? Trap {
    mutable s: [u64; 4] = [1, 2, 3, 4];
    let v: u64 = exercise_slice_borrows(@mutable s[..], 1);
    transition v == 23 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(
        || stage("core-indexing-slice-borrow", main),
        &["build.omg"],
    );
}

/// Array indexing, views, and borrows agree on Psi and native.
#[test]
fn core_array_indexing_primitives_agree_on_psi_and_native() {
    let main = r#"use {omega}/language/core/collections/indexing.omg as indexing;

machine exercise_array_ops(arr: @mutable [u64; 4], idx: u64) -> u64
requires idx < 2
{
    let a: u64 = |indexing|::read_array::<u64, 4, u64>(arr, idx);
    let b_ref: @u64 = |indexing|::borrow_array::<u64, 4, u64>(arr, idx + 1);
    let b: u64 = $b_ref;
    |indexing|::write_array::<u64, 4, u64>(arr, idx, a +% 100);
    let mut_ref: @mutable u64 = |indexing|::borrow_array_mut::<u64, 4, u64>(arr, idx + 1);
    $mut_ref = b +% 200;
    let v_mut: @mutable [u64] = |indexing|::view_mut::<u64, 4>(arr);
    let via_mut_view: u64 = v_mut[idx] +% v_mut[idx + 1];
    let v: @[u64] = |indexing|::view::<u64, 4>(arr);
    let via_view: u64 = v[idx] +% v[idx + 1];
    via_mut_view +% via_view
}

public machine main() crashes? Trap {
    mutable a: [u64; 4] = [5, 6, 7, 8];
    let array_sum: u64 = exercise_array_ops(@mutable a, 1);
    // a[1] became 6 + 100 = 106, a[2] became 7 + 200 = 207 => via_mut_view = 313, via_view = 313 => 626
    transition array_sum == 626 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    observations::assert_silent_return(|| stage("core-indexing-array", main), &["build.omg"]);
}

/// Out-of-bounds bracket and named indexing and invalid ranges are refused at
/// the core indexing contract obligation.
#[test]
fn out_of_bounds_indexing_and_ranges_are_refused_at_the_contract() {
    let cases = [
        (
            "oob-bracket-slice",
            r#"machine pick(items: @[u64], idx: u64) -> u64 requires items.length == 4, idx <= 4 {
    items[idx]
}
public machine main() {
    let data: [u64; 4] = [1, 2, 3, 4];
    _ = pick(@data[..], 4);
}"#,
            "cannot prove index is within length",
        ),
        (
            "oob-named-read",
            r#"use {omega}/language/core/collections/indexing.omg as indexing;
machine pick(items: @[u64], idx: u64) -> u64 requires items.length == 4, idx <= 4 {
    |indexing|::read::<u64>(items, idx)
}
public machine main() {
    let data: [u64; 4] = [1, 2, 3, 4];
    _ = pick(@data[..], 4);
}"#,
            "cannot prove index is within length",
        ),
        (
            "oob-named-read-array",
            r#"use {omega}/language/core/collections/indexing.omg as indexing;
machine pick(arr: @[u64; 4], idx: u64) -> u64 requires idx <= 4 {
    |indexing|::read_array::<u64, 4, u64>(arr, idx)
}
public machine main() {
    let data: [u64; 4] = [1, 2, 3, 4];
    _ = pick(@data, 4);
}"#,
            "cannot prove index is within length 4",
        ),
        (
            "invalid-named-range",
            r#"use {omega}/language/core/collections/indexing.omg as indexing;
machine window(items: @[u64], start: u64, end: u64) -> u64 requires items.length == 4, end <= 4 {
    let sub: @[u64] = |indexing|::range::<u64>(items, start, end);
    sub.length
}
public machine main() {
    let data: [u64; 4] = [1, 2, 3, 4];
    _ = window(@data[..], 3, 1);
}"#,
            "cannot prove subslice range in machine `window` state `entry` local `sub`",
        ),
    ];

    for (name, main, expected_fragment) in cases {
        let scratch = stage(name, main);
        let (output, report) = observations::run(&scratch, &["run"], &["build.omg"]);
        assert!(
            !output.status.success(),
            "{name} should be refused:\n{report}"
        );
        assert!(
            report.contains(expected_fragment),
            "{name} should mention `{expected_fragment}`:\n{report}"
        );
    }
}
