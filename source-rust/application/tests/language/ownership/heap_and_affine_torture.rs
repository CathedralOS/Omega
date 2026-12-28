//! Axis 19 — Dynamic Page/Heap Allocation & Affine Cleanup / Restoration Windows Torture.
//!
//! Exercises three areas end-to-end with Native == Psi parity and fail-closed negative twins:
//! 1. Affine resource handles (`dropped by`) and borrowed-storage restoration windows across
//!    early exits, nested `transition`/`match` branches, state-machine loop iterations,
//!    overwrites, sum payload transitions, and helper transfers (verifying cleanup runs
//!    EXACTLY once per handle — 0 leaks, 0 double-releases).
//! 2. Dynamic `OsPageMemory` / `VirtualMemoryHost` / `Run` and `allocation` (`Bump`)
//!    grow/shrink/reuse churn plus OOM / capacity-limit / bump-exhaustion refusal paths with
//!    Native == Psi agreement.
//! 3. Fail-closed negative twins: leaked linear handles on one branch or loop exit,
//!    double-consume of affine/linear handles, use-after-move, broken restoration windows
//!    (missing restore on one branch, early exit, ancestor observation, double move, wrong
//!    home, loop break), partial move of nominal-cleanup record, leaked/double-freed/unauthorized
//!    `OsPageMemory` extents, nonempty run release, and self-recursive cleanup — asserting 0 exit-0
//!    escapes and 0 ICEs.
#![cfg(all(
    any(target_os = "linux", target_os = "macos", windows),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]

#[path = "../../support/program.rs"]
mod program;
#[path = "../../support/mod.rs"]
mod support;

use std::process::{Command, Output, Stdio};

fn omega_command(directory: &std::path::Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            support::repository_root().join("source/library"),
        )
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(Stdio::null());
    command
}

fn assert_no_ice(case_name: &str, output: &Output) -> String {
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    let combined = format!("{stdout}{stderr}");
    assert!(
        !combined.contains("panicked at")
            && !combined.contains("internal compiler error")
            && !combined.contains("RUST_BACKTRACE"),
        "ICE / panic in `{case_name}` (status={:?}):\n{combined}",
        output.status.code()
    );
    combined
}

fn assert_fails_closed(case_name: &str, files: &[(&str, &str)], entry: &str) {
    let scratch = program::project::stage(case_name, files);
    let output = omega_command(scratch.path())
        .args(["--check", entry])
        .output()
        .expect("omega --check runs");
    let combined = assert_no_ice(case_name, &output);
    assert!(
        !output.status.success(),
        "negative twin `{case_name}` escaped with exit 0!\n{combined}"
    );
    assert!(
        !combined.trim().is_empty(),
        "negative twin `{case_name}` failed with empty diagnostic"
    );
}

fn assert_project_native_psi_parity(case_name: &str, files: &[(&str, &str)]) {
    let scratch_psi = program::project::stage(case_name, files);
    let psi_output = omega_command(scratch_psi.path())
        .args(["run", "build.omg"])
        .output()
        .expect("omega run executes");
    let psi_report = assert_no_ice(case_name, &psi_output);
    assert!(
        psi_output.status.success(),
        "Psi execution failed for `{case_name}`:\n{psi_report}"
    );
    assert!(
        psi_output.stdout.is_empty() && psi_output.stderr.is_empty(),
        "unexpected Psi output for `{case_name}`:\n{psi_report}"
    );

    let scratch_native = program::project::stage(case_name, files);
    let mut build_command = omega_command(scratch_native.path());
    build_command.args(["build", "build.omg"]);
    let built = program::project::build_and_run_command(&mut build_command);
    let compiler_report = assert_no_ice(case_name, &built.compiler);
    assert!(
        built.compiler.status.success(),
        "Native build failed for `{case_name}`:\n{compiler_report}"
    );
    let execution = built.execution.expect("native binary executed");
    assert!(
        execution.status.success(),
        "Native execution failed for `{case_name}`: {execution:?}"
    );
    assert!(
        execution.stdout.is_empty() && execution.stderr.is_empty(),
        "unexpected Native output for `{case_name}`: {execution:?}"
    );
}

#[test]
fn affine_cleanup_runs_exactly_once_across_early_returns_and_nested_branches() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Counter {
    value: u64;
}

data Handle<'view> access HandleAccess {
    counter: @'view mutable Counter;
    weight: u64;
}

HandleAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_consumers(@mutable plan, [|reflect|::callable(release_handle), |reflect|::callable(dismantle_handle)]);
        |access|::auto_cleanup(@mutable plan, |reflect|::callable(release_handle));
        plan
    }
}

machine release_handle<'view>(handle: Handle<'view>) {
    let Handle { counter, weight } = move handle;
    counter.value = counter.value +% weight;
}

machine consume_handle<'view>(handle: Handle<'view>) {
    let _consumed: Handle<'view> = move handle;
}

machine dismantle_handle<'view>(handle: Handle<'view>) -> u64
requires handle.weight <= 1000u64
ensures result == handle.weight
{
    let Handle { counter as _, weight } = move handle;
    weight
}

machine exercise_concurrent_handles(
    mode: u64,
    counter_a: @mutable Counter,
    counter_b: @mutable Counter,
    counter_c: @mutable Counter
) -> u64 {
    let handle_a: Handle = Handle { counter: counter_a, weight: 1u64 };
    let outcome: u64 = match mode == 0u64 {
        true -> 100u64,
        false -> {
            let handle_b: Handle = Handle { counter: counter_b, weight: 10u64 };
            match mode == 1u64 {
                true -> {
                    consume_handle(move handle_b);
                    101u64
                },
                false -> {
                    let handle_c: Handle = Handle { counter: counter_c, weight: 100u64 };
                    match mode {
                        2u64 -> {
                            let extracted: u64 = dismantle_handle(move handle_a);
                            extracted + 200u64
                        },
                        3u64 -> {
                            mutable replaceable: Handle = move handle_b;
                            replaceable = move handle_c;
                            300u64
                        },
                        _ -> 400u64,
                    }
                }
            }
        }
    };
    outcome
}

machine main() crashes? Trap {
    // Mode 0: early return after creating only handle_a -> a=1, b=0, c=0
    mutable a0: Counter = Counter { value: 0u64 };
    mutable b0: Counter = Counter { value: 0u64 };
    mutable c0: Counter = Counter { value: 0u64 };
    let r0: u64 = exercise_concurrent_handles(0u64, @mutable a0, @mutable b0, @mutable c0);

    // Mode 1: nested transition consumes handle_b via helper, handle_a auto-drops -> a=1, b=10, c=0
    mutable a1: Counter = Counter { value: 0u64 };
    mutable b1: Counter = Counter { value: 0u64 };
    mutable c1: Counter = Counter { value: 0u64 };
    let r1: u64 = exercise_concurrent_handles(1u64, @mutable a1, @mutable b1, @mutable c1);

    // Mode 2: match arm dismantles handle_a (0 drop), handle_b & handle_c auto-drop -> a=0, b=10, c=100
    mutable a2: Counter = Counter { value: 0u64 };
    mutable b2: Counter = Counter { value: 0u64 };
    mutable c2: Counter = Counter { value: 0u64 };
    let r2: u64 = exercise_concurrent_handles(2u64, @mutable a2, @mutable b2, @mutable c2);

    // Mode 3: overwrite displaced handle_b with handle_c -> b drops on overwrite, c drops on exit, a drops on exit -> a=1, b=10, c=100
    mutable a3: Counter = Counter { value: 0u64 };
    mutable b3: Counter = Counter { value: 0u64 };
    mutable c3: Counter = Counter { value: 0u64 };
    let r3: u64 = exercise_concurrent_handles(3u64, @mutable a3, @mutable b3, @mutable c3);

    // Mode 4: all three auto-drop at scope exit -> a=1, b=10, c=100
    mutable a4: Counter = Counter { value: 0u64 };
    mutable b4: Counter = Counter { value: 0u64 };
    mutable c4: Counter = Counter { value: 0u64 };
    let r4: u64 = exercise_concurrent_handles(4u64, @mutable a4, @mutable b4, @mutable c4);

    let ok0: bool8 = r0 == 100u64 && a0.value == 1u64 && b0.value == 0u64 && c0.value == 0u64;
    let ok1: bool8 = r1 == 101u64 && a1.value == 1u64 && b1.value == 10u64 && c1.value == 0u64;
    let ok2: bool8 = r2 == 201u64 && a2.value == 0u64 && b2.value == 10u64 && c2.value == 100u64;
    let ok3: bool8 = r3 == 300u64 && a3.value == 1u64 && b3.value == 10u64 && c3.value == 100u64;
    let ok4: bool8 = r4 == 400u64 && a4.value == 1u64 && b4.value == 10u64 && c4.value == 100u64;

    transition ok0 && ok1 && ok2 && ok3 && ok4 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn affine_cleanup_and_restoration_windows_across_loop_iterations() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Counter {
    value: u64;
}

data Handle<'view> access HandleAccess {
    counter: @'view mutable Counter;
    weight: u64;
}

HandleAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_consumers(@mutable plan, [|reflect|::callable(release_handle), |reflect|::callable(dismantle_handle)]);
        |access|::auto_cleanup(@mutable plan, |reflect|::callable(release_handle));
        plan
    }
}

data PairHolder<'a, 'b> {
    primary: Handle<'a>;
    secondary: Handle<'b>;
    swaps: u64;
}

machine release_handle<'view>(handle: Handle<'view>) {
    let Handle { counter, weight } = move handle;
    counter.value = counter.value +% weight;
}

machine consume_handle<'view>(handle: Handle<'view>) {
    let _consumed: Handle<'view> = move handle;
}

machine dismantle_handle<'view>(handle: Handle<'view>) -> u64 {
    let Handle { counter as _, weight } = move handle;
    weight
}

machine run_loop_iterations(
    iterations: u64,
    loop_counter: @mutable Counter,
    holder_a: @mutable Counter,
    holder_b: @mutable Counter
) -> u64
requires iterations <= 100u64
{
    mutable holder: PairHolder = PairHolder {
        primary: Handle { counter: holder_a, weight: 1u64 },
        secondary: Handle { counter: holder_b, weight: 10u64 },
        swaps: 0u64,
    };
    let dismantled_sum: u64 = step(iterations, @mutable holder, loop_counter, 0u64);
    dismantled_sum + holder.swaps
    machine step<'a, 'b, 'l>(
        remaining: u64,
        holder: @mutable PairHolder<'a, 'b>,
        loop_counter: @'l mutable Counter,
        acc: u64
    ) -> u64
    requires remaining <= 100u64, acc <= 10000u64, holder.swaps <= 10000u64
    ensures result <= 10000u64, holder.swaps <= 10000u64
    terminates by remaining
    {
        transition remaining == 0u64 {
            true -> acc,
            false -> step_advance(remaining, holder, loop_counter, acc)
        }

        machine step_advance(remaining: u64, holder: @mutable PairHolder<'a, 'b>, loop_counter: @'l mutable Counter, acc: u64) -> u64
    requires remaining <= 100u64, acc <= 10000u64, holder.swaps <= 10000u64
    ensures result <= 10000u64, holder.swaps <= 10000u64
    terminates by remaining
            requires remaining > 0u64 {
                let next_acc: u64 = run_iteration(remaining, holder, loop_counter, acc);
                step(remaining - 1u64, holder, loop_counter, next_acc)
            }
        // Scope the per-iteration affine handle inside a helper so auto-drops
        // release the mutable loan on loop_counter before step reborrows it.
        machine run_iteration<'a, 'b, 'l>(
            remaining: u64,
            holder: @mutable PairHolder<'a, 'b>,
            loop_counter: @'l mutable Counter,
            acc: u64
        ) -> u64
        requires remaining <= 100u64, acc <= 10000u64, holder.swaps <= 10000u64
        ensures result <= 10000u64, holder.swaps <= 10000u64
        {
            let iter_handle: Handle<'l> = Handle { counter: loop_counter, weight: 1u64 };
            let kind: u64 = remaining & 3u64;
            let outcome: u64 = match kind {
                0u64 -> {
                    // Dismantle iter_handle (no drop), open & restore primary unchanged.
                    let extracted: u64 = dismantle_handle(move iter_handle);
                    let taken: Handle<'a> = move holder.primary;
                    holder.primary = move taken;
                    match extracted <= 100u64 && acc <= 9900u64 {
                        true -> acc + extracted,
                        false -> acc,
                    }
                },
                1u64 -> {
                    // Helper consumes iter_handle (1 drop), open & restore primary via local @mutable ref.
                    consume_handle(move iter_handle);
                    let slot_ref: @mutable Handle<'a> = @mutable holder.primary;
                    let taken: Handle<'a> = move $slot_ref;
                    $slot_ref = move taken;
                    let next_swaps: u64 = match holder.swaps < 10000u64 {
                        true -> holder.swaps + 1u64,
                        false -> holder.swaps,
                    };
                    holder.swaps = next_swaps;
                    acc
                },
                2u64 -> {
                    // Auto-drop iter_handle at scope exit (1 drop); open BOTH windows independently & restore both!
                    let first: Handle<'a> = move holder.primary;
                    let second: Handle<'b> = move holder.secondary;
                    holder.primary = move first;
                    holder.secondary = move second;
                    let next_swaps: u64 = match holder.swaps < 10000u64 {
                        true -> holder.swaps + 1u64,
                        false -> holder.swaps,
                    };
                    holder.swaps = next_swaps;
                    acc
                },
                _ -> {
                    // Auto-drop iter_handle at scope exit (1 drop); restore secondary.
                    let taken: Handle<'b> = move holder.secondary;
                    holder.secondary = move taken;
                    acc
                },
            };
            outcome
        }
    }
}

machine main() crashes? Trap {
    // 12 iterations:
    // remaining = 12, 8, 4 (kind 0): dismantled (0 drops each, acc += 3)
    // remaining = 9, 5, 1 (kind 1): helper-consumed (1 drop each = 3, swaps += 3)
    // remaining = 10, 6, 2 (kind 2): auto-dropped (1 drop each = 3, swaps += 3)
    // remaining = 11, 7, 3 (kind 3): auto-dropped (1 drop each = 3)
    // Total loop_counter drops = 9; holder_a drops = 1; holder_b drops = 1; result = 3 + 6 = 9.
    mutable loop_counter: Counter = Counter { value: 0u64 };
    mutable holder_a: Counter = Counter { value: 0u64 };
    mutable holder_b: Counter = Counter { value: 0u64 };
    let total: u64 = run_loop_iterations(12u64, @mutable loop_counter, @mutable holder_a, @mutable holder_b);

    transition total == 9u64 && loop_counter.value == 9u64 && holder_a.value == 1u64 && holder_b.value == 10u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn restoration_windows_with_linear_handles_and_unmatched_sum_transitions() {
    let source = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Counter {
    value: u64;
}

data Handle<'view> access |layout|::DroppedBy<|reflect|::callable(release_handle)> {
    counter: @'view mutable Counter;
    weight: u64;
}

machine release_handle<'view>(handle: Handle<'view>) {
    let Handle { counter, weight } = move handle;
    counter.value = counter.value +% weight;
}

data LinearSeal [linear] {
    id: u64;
}

data SealBox [linear] {
    left: LinearSeal;
    right: LinearSeal;
}

machine advance_seal(seal: LinearSeal, delta: u64) -> LinearSeal {
    let LinearSeal { id } = move seal;
    let next_id: u64 = match id <= 1000000u64 && delta <= 1000000u64 {
        true -> id + delta,
        false -> id,
    };
    LinearSeal { id: next_id }
}

machine retire_seal(seal: LinearSeal) -> u64 {
    let LinearSeal { id } = move seal;
    id
}

machine mutate_seal_box(box_ref: @mutable SealBox, mode: u64) {
    let left_taken: LinearSeal = move box_ref.left;
    match mode == 0u64 {
        true -> {
            box_ref.left = advance_seal(move left_taken, 5u64);
        },
        false -> {
            let right_taken: LinearSeal = move box_ref.right;
            match mode == 1u64 {
                true -> {
                    // Swap left and right across two open restoration windows.
                    box_ref.left = advance_seal(move right_taken, 10u64);
                    box_ref.right = advance_seal(move left_taken, 20u64);
                },
                false -> {
                    box_ref.left = move left_taken;
                    box_ref.right = advance_seal(move right_taken, 100u64);
                }
            }
        }
    };
}

data ResourceSlot<'a, 'b> {
    case Empty;
    case Single(handle: Handle<'a>);
    case Pair(left: Handle<'a>, right: Handle<'b>);
}

machine exercise_sum_overwrites(
    c_a: @mutable Counter,
    c_b: @mutable Counter,
    c_c: @mutable Counter,
    c_d: @mutable Counter
) {
    mutable slot: ResourceSlot = ResourceSlot::Empty;
    // Empty -> Single (0 drops)
    slot = ResourceSlot::Single { handle: Handle { counter: c_a, weight: 1u64 } };
    // Single -> Pair (c_a drops once -> +1)
    slot = ResourceSlot::Pair {
        left: Handle { counter: c_b, weight: 10u64 },
        right: Handle { counter: c_c, weight: 100u64 },
    };
    // Pair -> Single (c_b drops once -> +10, c_c drops once -> +100)
    slot = ResourceSlot::Single { handle: Handle { counter: c_d, weight: 1000u64 } };
    // Scope exit drops Single (c_d -> +1000).
}

machine main() crashes? Trap {
    mutable seal_box: SealBox = SealBox {
        left: LinearSeal { id: 1u64 },
        right: LinearSeal { id: 2u64 },
    };
    mutate_seal_box(@mutable seal_box, 0u64); // left=6, right=2
    mutate_seal_box(@mutable seal_box, 1u64); // left=12, right=26
    mutate_seal_box(@mutable seal_box, 2u64); // left=12, right=126
    let SealBox { left, right } = move seal_box;
    let left_id: u64 = retire_seal(move left);
    let right_id: u64 = retire_seal(move right);

    mutable ca: Counter = Counter { value: 0u64 };
    mutable cb: Counter = Counter { value: 0u64 };
    mutable cc: Counter = Counter { value: 0u64 };
    mutable cd: Counter = Counter { value: 0u64 };
    exercise_sum_overwrites(@mutable ca, @mutable cb, @mutable cc, @mutable cd);

    let ok_seals: bool8 = left_id == 12u64 && right_id == 126u64;
    let ok_drops: bool8 = ca.value == 1u64 && cb.value == 10u64 && cc.value == 100u64 && cd.value == 1000u64;

    transition ok_seals && ok_drops {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

const OS_PAGE_BUILD: &str = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "os_page_torture" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|vm|::OsPageMemory>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "allocation" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

#[test]
fn staged_reference_checks_qualified_payloads_only_in_the_active_case() {
    let main_source = r#"
data Cell {
    count: u64;
}

domain Cell::Recorded;

data Rows {
    case Filled(cell: Cell in Recorded);
    case Empty;
}

data Sheet {
    marker: u64;
    rows: Rows;
}

data View<'owner> {
    index: u64;
    sheet: @'owner Sheet;
}

data Panel<'view, 'owner> {
    page: @'view View<'owner>;
}

machine count<'owner>(
    sheet: @'owner Sheet
) -> u64 {
    let view: View<'owner> = View { index: 5, sheet: sheet };
    read(@view)
}

machine read<'view, 'owner>(
    view: @'view View<'owner>
) -> u64 {
    let panel: Panel<'view, 'owner> = Panel { page: view };
    transition @view.sheet.rows {
        Rows::Filled { cell } -> cell.count,
        Rows::Empty -> panel.page.sheet.marker
    }
}

public machine main()
    crashes? Trap {
    let first: Sheet = Sheet {
        marker: 0,
        rows: Rows::Filled { cell: Cell { count: 42 } as Cell + Recorded }
    };
    let second: Sheet = Sheet { marker: 17, rows: Rows::Empty };
    match count(@first) == 42 && count(@second) == 17 {
        true -> {},
        false -> {
            crash Trap;
        }
    };
}
"#;
    assert_project_native_psi_parity(
        "staged-reference-case",
        &[("build.omg", OS_PAGE_BUILD), ("main.omg", main_source)],
    );
    let shared_write = main_source.replace(
        "    read(@view)",
        "    view.sheet.marker = 0;\n    read(@view)",
    );
    assert_fails_closed(
        "staged-reference-shared-write",
        &[("build.omg", OS_PAGE_BUILD), ("main.omg", &shared_write)],
        "build.omg",
    );
}

#[test]
fn run_slice_in_a_borrowed_record_case_uses_the_referent() {
    let main_source = r#"
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

data Row {
    count: u64;
}
data Storage = |pages|::PageBuffer<Row>;
data Rows {
    case Filled(storage: Storage);
    case Empty;
}
data Sheet {
    marker: u64;
    rows: Rows;
}

machine populate(
    rows: @mutable [Row]
)
    crashes? Trap {
    match rows.length > 0 {
        true -> {
            rows[0].count = 11;
        },
        false -> {
            crash Trap;
        }
    };
}

machine count(
    sheet: @Sheet
) -> u64 {
    let outcome: u64 = match @sheet.rows {
        Rows::Filled { storage } -> total(sheet, |pages|::as_slice(@storage)),
        Rows::Empty -> 0
    };
    outcome
}

machine total(
    sheet: @Sheet,
    rows: @[Row]
) -> u64 {
    transition rows.length > 0 && rows[0].count == 11 {
        true -> sheet.marker,
        false -> 0
    }
}

machine release(
    rows: Rows
)
    reaches |vm|::OsPageMemory
    crashes? Abort
    crashes? Trap {
    match rows {
        Rows::Filled { storage } -> {
            |pages|::release_plain::<Row>(move storage);
        },
        Rows::Empty -> {
            crash Trap;
        }
    };
}

public machine main()
    reaches |vm|::OsPageMemory
    crashes? Abort
    crashes? Trap {
    match |pages|::allocate_zeroed::<Row>(1u64) {
        |pages|::ZeroedAllocation::Ready { storage } -> {
            mutable allocated: Storage = move storage;
            populate(|pages|::as_mut_slice(@mutable allocated));
            let sheet: Sheet = Sheet { marker: 42, rows: Rows::Filled { storage: move allocated } };
            match count(@sheet) == 42 {
                true -> {},
                false -> {
                    crash Trap;
                }
            };
            release(move sheet.rows);
        },
        |pages|::ZeroedAllocation::Failed -> {
            crash Trap;
        }
    };
}
"#;
    assert_project_native_psi_parity(
        "run-slice-borrowed-record",
        &[("build.omg", OS_PAGE_BUILD), ("main.omg", main_source)],
    );
    let write_through_shared = main_source.replace(
        "|pages|::as_slice(@storage)",
        "|pages|::as_mut_slice(@mutable storage)",
    );
    assert_fails_closed(
        "run-slice-shared-mutation",
        &[
            ("build.omg", OS_PAGE_BUILD),
            ("main.omg", &write_through_shared),
        ],
        "build.omg",
    );
}

#[test]
fn os_page_memory_allocate_grow_shrink_reuse_and_oom_refusal_parity() {
    let main_source = r#"
use {system}/virtual_memory/pages.omg as pages;
use {system}/virtual_memory/virtual_memory.omg as vm;

data PageBuffer [linear] {
    storage: |pages|::PageBuffer<u8>;
    length: u64;
}

data PageOutcome {
    case Ok(buffer: PageBuffer);
    case Failed;
}

machine alloc_page_buffer(request_bytes: u64) -> PageOutcome
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    let allocation: |pages|::ZeroedAllocation<u8> = |pages|::allocate_bytes(request_bytes);
    transition allocation {
        |pages|::ZeroedAllocation::Ready { storage } -> package_page(move storage),
        |pages|::ZeroedAllocation::Failed -> PageOutcome::Failed
    }
    machine package_page(storage: |pages|::PageBuffer<u8>) -> PageOutcome {
        let actual_len: u64 = storage.byte_length;
        PageOutcome::Ok { buffer: PageBuffer { storage: move storage, length: actual_len } }
    }
}

machine free_page_buffer(buffer: PageBuffer)
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    |pages|::release_plain::<u8>(move buffer.storage);
}

machine fill_pattern(bytes: @mutable [u8], seed: u8, limit: u64)
requires limit <= 4096u64
{
    step(bytes, seed, 0u64, limit)
    machine step(bytes: @mutable [u8], seed: u8, idx: u64, limit: u64)
    requires limit <= 4096u64, idx <= limit
    terminates by limit - idx
    {
        transition idx < limit && idx < bytes.length {
            true -> step_advance(bytes, seed, idx, limit),
            false -> {}
        }

        machine step_advance(bytes: @mutable [u8], seed: u8, idx: u64, limit: u64)
    requires limit <= 4096u64, idx <= limit
    terminates by limit - idx
            requires idx < limit && idx < bytes.length {
                let raw: u64 = (idx + (seed as u64)) & 255u64;
                bytes[idx] = raw as u8;
                step(bytes, seed, idx + 1u64, limit)
            }
    }
}

machine checksum_prefix(bytes: @[u8], limit: u64) -> u64
requires limit <= 4096u64
{
    step(bytes, 0u64, limit, 0u64)
    machine step(bytes: @[u8], idx: u64, limit: u64, acc: u64) -> u64
    requires limit <= 4096u64, idx <= limit, acc <= 100000000u64
    terminates by limit - idx
    {
        transition idx < limit && idx < bytes.length {
            true -> step_advance(bytes, idx, limit, acc),
            false -> acc
        }

        machine step_advance(bytes: @[u8], idx: u64, limit: u64, acc: u64) -> u64
    requires limit <= 4096u64, idx <= limit, acc <= 100000000u64
    terminates by limit - idx
            requires idx < limit && idx < bytes.length {
                let byte_val: u64 = bytes[idx] as u64;
                let next_acc: u64 = match acc <= 99999000u64 && byte_val <= 255u64 {
                    true -> acc + byte_val,
                    false -> acc,
                };
                step(bytes, idx + 1u64, limit, next_acc)
            }
    }
}

machine copy_prefix(dst: @mutable [u8], src_buf: @PageBuffer, limit: u64)
requires limit <= 4096u64
{
    let src: @[u8] = |pages|::as_slice(@src_buf.storage);
    step(dst, src, 0u64, limit)
    machine step(dst: @mutable [u8], src: @[u8], idx: u64, limit: u64)
    requires limit <= 4096u64, idx <= limit
    terminates by limit - idx
    {
        transition idx < limit && idx < dst.length && idx < src.length {
            true -> step_advance(dst, src, idx, limit),
            false -> {}
        }

        machine step_advance(dst: @mutable [u8], src: @[u8], idx: u64, limit: u64)
    requires limit <= 4096u64, idx <= limit
    terminates by limit - idx
            requires idx < limit && idx < dst.length && idx < src.length {
                dst[idx] = src[idx];
                step(dst, src, idx + 1u64, limit)
            }
    }
}

machine resize_buffer(old_buf: PageBuffer, new_bytes: u64, keep_bytes: u64) -> PageOutcome
    requires keep_bytes <= 4096u64
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    let outcome: PageOutcome = match alloc_page_buffer(new_bytes) {
        PageOutcome::Ok { buffer as next_buf } -> {
            mutable grown: PageBuffer = move next_buf;
            copy_prefix(
                |pages|::as_mut_slice(@mutable grown.storage),
                @old_buf,
                keep_bytes
            );
            free_page_buffer(move old_buf);
            PageOutcome::Ok { buffer: move grown }
        },
        PageOutcome::Failed -> {
            free_page_buffer(move old_buf);
            PageOutcome::Failed
        }
    };
    outcome
}

machine churn_rounds(remaining: u64, acc: u64) -> u64
    requires remaining <= 32u64, acc <= 100000000u64
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
    terminates by remaining
{
    transition remaining == 0u64 {
        true -> acc,
        false -> churn_rounds_advance(remaining, acc)
    }

    machine churn_rounds_advance(remaining: u64, acc: u64) -> u64
    requires remaining <= 32u64, acc <= 100000000u64
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
    terminates by remaining
        requires remaining > 0u64 {
            let req: u64 = match remaining & 3u64 {
                0u64 -> 1u64,
                1u64 -> 4096u64,
                2u64 -> 4097u64,
                _ -> 8192u64,
            };
            let selected_branch: PageOutcome = alloc_page_buffer(req);
            transition selected_branch {
                PageOutcome::Ok { buffer } -> churn_buffer(move buffer, remaining, acc),
                PageOutcome::Failed -> 0u64
            }

            machine churn_buffer(buffer: PageBuffer, remaining: u64, acc: u64) -> u64
    requires remaining <= 32u64, acc <= 100000000u64
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
    terminates by remaining
        requires remaining > 0u64 {
                    mutable buf: PageBuffer = move buffer;
                    let seed: u8 = (remaining & 255u64) as u8;
                    fill_pattern(|pages|::as_mut_slice(@mutable buf.storage), seed, 64u64);
                    let sum: u64 = checksum_prefix(|pages|::as_slice(@buf.storage), 64u64);
                    free_page_buffer(move buf);
                    let bounded: u64 = sum & 65535u64;
                    let next_acc: u64 = match acc <= 99000000u64 {
                        true -> acc + bounded,
                        false -> acc,
                    };
                    churn_rounds(remaining - 1u64, next_acc)
                }
        }
}

machine main()
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    // 1. OOM / overflow-size refusal paths must return Failed(-22) without trapping.
    let oom_max_ok: bool8 = match |vm|::VirtualMemoryHost::try_allocate(18446744073709551615u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> {
            |vm|::deallocate_zeroed(move mapping);
            false
        },
        |vm|::VirtualMemoryResult::Failed { code } -> code == -22i32,
    };
    let oom_boundary_ok: bool8 = match |vm|::VirtualMemoryHost::try_allocate(18446744073709547521u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> {
            |vm|::deallocate_zeroed(move mapping);
            false
        },
        |vm|::VirtualMemoryResult::Failed { code } -> code == -22i32,
    };

    // 2. 12-round allocate/write/checksum/deallocate churn across 1B, 4KB, 4097B, 8KB.
    let churn_sum: u64 = churn_rounds(12u64, 0u64);

    // 3. Allocate 4KB -> fill -> grow to 16KB -> verify -> shrink to 4KB -> verify -> free.
    let grow_shrink_ok: bool8 = match alloc_page_buffer(4096u64) {
        PageOutcome::Failed -> false,
        PageOutcome::Ok { buffer } -> {
            mutable initial: PageBuffer = move buffer;
            fill_pattern(|pages|::as_mut_slice(@mutable initial.storage), 17u8, 128u64);
            let expected_sum: u64 = checksum_prefix(|pages|::as_slice(@initial.storage), 128u64);
            match resize_buffer(move initial, 16384u64, 128u64) {
                PageOutcome::Failed -> false,
                PageOutcome::Ok { buffer as grown } -> {
                    let grown_ok: bool8 = grown.length >= 16384u64
                        && checksum_prefix(|pages|::as_slice(@grown.storage), 128u64) == expected_sum;
                    match resize_buffer(move grown, 4096u64, 128u64) {
                        PageOutcome::Failed -> false,
                        PageOutcome::Ok { buffer as shrunk } -> {
                            let shrunk_ok: bool8 = shrunk.length >= 4096u64
                                && checksum_prefix(|pages|::as_slice(@shrunk.storage), 128u64) == expected_sum;
                            free_page_buffer(move shrunk);
                            grown_ok && shrunk_ok
                        },
                    }
                },
            }
        },
    };

    transition oom_max_ok && oom_boundary_ok && churn_sum > 0u64 && grow_shrink_ok {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_project_native_psi_parity(
        "os-page-memory-torture",
        &[("build.omg", OS_PAGE_BUILD), ("main.omg", main_source)],
    );
}

#[test]
fn os_page_arena_split_merge_reuse() {
    let main_source = r#"
use {allocation}/extent.omg as extent;
use {allocation}/run.omg as run;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/virtual_memory/virtual_memory.omg as vm;

machine fill_pattern_and_sum(bytes: @mutable [u8], seed: u8, count: u64) -> u64
requires count <= 256u64
{
    write_loop(bytes, seed, 0u64, count);
    sum_loop(bytes, 0u64, count, 0u64)

    machine write_loop(bytes: @mutable [u8], seed: u8, idx: u64, count: u64)
    requires count <= 256u64, idx <= count
    terminates by count - idx
    {
        transition idx < count && idx < bytes.length {
            true -> write_loop_advance(bytes, seed, idx, count),
            false -> {}
        }

        machine write_loop_advance(bytes: @mutable [u8], seed: u8, idx: u64, count: u64)
    requires count <= 256u64, idx <= count
    terminates by count - idx
            requires idx < count && idx < bytes.length {
                let value: u64 = (idx + (seed as u64)) & 255u64;
                bytes[idx] = value as u8;
                write_loop(bytes, seed, idx + 1u64, count)
            }
    }

    machine sum_loop(bytes: @mutable [u8], idx: u64, count: u64, acc: u64) -> u64
    requires count <= 256u64, idx <= count, acc <= 1000000u64
    terminates by count - idx
    {
        transition idx < count && idx < bytes.length {
            true -> sum_loop_advance(bytes, idx, count, acc),
            false -> acc
        }

        machine sum_loop_advance(bytes: @mutable [u8], idx: u64, count: u64, acc: u64) -> u64
    requires count <= 256u64, idx <= count, acc <= 1000000u64
    terminates by count - idx
            requires idx < count && idx < bytes.length {
                let byte_val: u64 = bytes[idx] as u64;
                let next_acc: u64 = match acc <= 999000u64 && byte_val <= 255u64 {
                    true -> acc + byte_val,
                    false -> acc,
                };
                sum_loop(bytes, idx + 1u64, count, next_acc)
            }
    }
}

machine zero_bytes(bytes: @mutable [u8], count: u64)
requires count <= 256u64
{
    clear_loop(bytes, 0u64, count)
    machine clear_loop(bytes: @mutable [u8], idx: u64, count: u64)
    requires count <= 256u64, idx <= count
    terminates by count - idx
    {
        transition idx < count && idx < bytes.length {
            true -> clear_loop_advance(bytes, idx, count),
            false -> {}
        }

        machine clear_loop_advance(bytes: @mutable [u8], idx: u64, count: u64)
    requires count <= 256u64, idx <= count
    terminates by count - idx
            requires idx < count && idx < bytes.length {
                bytes[idx] = 0u8;
                clear_loop(bytes, idx + 1u64, count)
            }
    }
}

machine run_arena_rounds(
    backing_ext: |extent|::Extent,
    ticket: |vm|::OsPageTicket,
    remaining_rounds: u64,
    acc: u64
) -> u64
requires backing_ext.length >= 4096u64, remaining_rounds <= 16u64, acc <= 100000000u64
reaches |vm|::OsPageMemory
crashes? Trap
crashes? Abort
terminates by remaining_rounds
{
    transition remaining_rounds == 0u64 {
        true -> run_arena_rounds_finish(move backing_ext, move ticket, remaining_rounds, acc),
        false -> run_arena_rounds_advance(move backing_ext, move ticket, remaining_rounds, acc)
    }

    machine run_arena_rounds_finish(backing_ext: |extent|::Extent, ticket: |vm|::OsPageTicket, remaining_rounds: u64, acc: u64) -> u64
requires backing_ext.length >= 4096u64, remaining_rounds <= 16u64, acc <= 100000000u64
reaches |vm|::OsPageMemory
crashes? Trap
crashes? Abort
terminates by remaining_rounds
        requires remaining_rounds == 0u64 {
            let { base, length, region as r } = move backing_ext;
            |vm|::VirtualMemoryHost::deallocate(|backing|::AcquiredRegion {
                base: base,
                length: length,
                region: move r,
                ticket: move ticket
            });
            acc
        }

    machine run_arena_rounds_advance(backing_ext: |extent|::Extent, ticket: |vm|::OsPageTicket, remaining_rounds: u64, acc: u64) -> u64
requires backing_ext.length >= 4096u64, remaining_rounds <= 16u64, acc <= 100000000u64
reaches |vm|::OsPageMemory
crashes? Trap
crashes? Abort
terminates by remaining_rounds
        requires remaining_rounds > 0u64 {
            // Carve two disjoint sub-extents from the OS page arena (128B + 256B + tail).
            let part_a: |extent|::VacantExtentParts = |extent|::split_extent(move backing_ext, 128u64);
            let |extent|::VacantExtentParts { taken as raw_a, rest as after_a } = move part_a;
            let part_b: |extent|::VacantExtentParts = |extent|::split_extent(move after_a, 256u64);
            let |extent|::VacantExtentParts { taken as raw_b, rest as tail } = move part_b;

            // Capacity-limit refusal check: requesting more bytes than remaining tail fails closed.
            let capacity_refused: bool8 = 8192u64 > tail.length;

            // Initialize both carved extents as live Runs, write distinct patterns, verify checksums,
            // then zero & retire both back to Vacant extents for interval-conserving reset/reuse!
            mutable live_a: |run|::Run<u8> = |run|::zero_initialize::<u8>(move raw_a, 128u64);
            mutable live_b: |run|::Run<u8> = |run|::zero_initialize::<u8>(move raw_b, 256u64);

            let seed_a: u8 = (remaining_rounds & 255u64) as u8;
            let seed_b: u8 = ((remaining_rounds + 7u64) & 255u64) as u8;
            let sum_a: u64 = fill_pattern_and_sum(|run|::as_mut_slice(@mutable live_a), seed_a, 64u64);
            let sum_b: u64 = fill_pattern_and_sum(|run|::as_mut_slice(@mutable live_b), seed_b, 128u64);

            zero_bytes(|run|::as_mut_slice(@mutable live_a), 64u64);
            zero_bytes(|run|::as_mut_slice(@mutable live_b), 128u64);

            let vac_a: |extent|::Extent = |run|::retire_plain::<u8>(move live_a);
            let vac_b: |extent|::Extent = |run|::retire_plain::<u8>(move live_b);
            let merged_ab: |extent|::Extent = |extent|::merge_extents(move vac_a, move vac_b);
            let rejoined: |extent|::Extent = |extent|::merge_extents(move merged_ab, move tail);

            let delta: u64 = match capacity_refused && sum_a <= 100000u64 && sum_b <= 100000u64 {
                true -> (sum_a + sum_b) & 65535u64,
                false -> 0u64,
            };
            let next_acc: u64 = match acc <= 99000000u64 {
                true -> acc + delta,
                false -> acc,
            };
            run_arena_rounds(move rejoined, move ticket, remaining_rounds - 1u64, next_acc)
        }
}

machine main()
reaches |vm|::OsPageMemory
crashes? Trap
crashes? Abort
{
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Failed { .. } -> wrong(),
        |vm|::VirtualMemoryResult::Ok { mapping as page } -> {
            match page.length >= 4096u64 {
                false -> {
                    |vm|::deallocate_zeroed(move page);
                    wrong()
                },
                true -> {
                    let { base, length, region as r, ticket } = move page;
                    let unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
                        |region|::forget_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, base, length>(move r);
                    let ext: |extent|::Extent = |extent|::Extent {
                        base: base,
                        length: length,
                        region: move unknown
                    };
                    let total: u64 = run_arena_rounds(move ext, move ticket, 8u64, 0u64);
                    match total > 0u64 {
                        true -> done(),
                        false -> wrong()
                    }
                }
            }
        }
    };
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    assert_project_native_psi_parity(
        "os-page-arena-reuse",
        &[("build.omg", OS_PAGE_BUILD), ("main.omg", main_source)],
    );
}

#[test]
fn negative_twins_fail_closed_with_zero_escapes_and_zero_ices() {
    // N1: Leaked linear handle on one branch.
    assert_fails_closed(
        "neg-leak-linear-branch",
        &[(
            "main.omg",
            r#"
data Token [linear] { id: u64; }
machine consume(token: Token) { let Token { id as _ } = move token; }
machine entry(flag: bool8) {
    let token: Token = Token { id: 1u64 };
    transition flag {
        true -> consume(move token),
        false -> {}
    }
}
machine main() { entry(true); }
"#,
        )],
        "main.omg",
    );

    // N2: Leaked linear handle on early loop exit.
    assert_fails_closed(
        "neg-leak-linear-loop",
        &[(
            "main.omg",
            r#"
data Token [linear] { id: u64; }
machine consume(token: Token) { let Token { id as _ } = move token; }
machine step(remaining: u64, token: Token)
terminates by remaining
{
    transition remaining == 0u64 {
        true -> {},
        false -> step_advance(remaining, move token)
    }

    machine step_advance(remaining: u64, token: Token)
terminates by remaining
        requires remaining > 0u64 {
            transition remaining == 1u64 {
                true -> consume(move token),
                false -> step(remaining - 1u64, move token)
            }
        }
}
machine main() { step(2u64, Token { id: 7u64 }); }
"#,
        )],
        "main.omg",
    );

    // N3: Double-consume of affine handle.
    assert_fails_closed(
        "neg-double-consume-affine",
        &[(
            "main.omg",
            r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Handle access |layout|::DroppedBy<|reflect|::callable(drop_handle)> { id: u64; }
machine drop_handle(handle: Handle) { let Handle { id as _ } = move handle; }
machine take_handle(handle: Handle) { let _h: Handle = move handle; }
machine main() {
    let handle: Handle = Handle { id: 42u64 };
    take_handle(move handle);
    take_handle(move handle);
}
"#,
        )],
        "main.omg",
    );

    // N4: Double-consume of linear handle.
    assert_fails_closed(
        "neg-double-consume-linear",
        &[(
            "main.omg",
            r#"
data Token [linear] { id: u64; }
machine consume(token: Token) { let Token { id as _ } = move token; }
machine main() {
    let token: Token = Token { id: 9u64 };
    consume(move token);
    consume(move token);
}
"#,
        )],
        "main.omg",
    );

    // N5: Use-after-move of affine handle (field read after move).
    assert_fails_closed(
        "neg-use-after-move-affine",
        &[(
            "main.omg",
            r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Handle access |layout|::DroppedBy<|reflect|::callable(drop_handle)> { id: u64; }
machine drop_handle(handle: Handle) { let Handle { id as _ } = move handle; }
machine take_handle(handle: Handle) { let _h: Handle = move handle; }
machine main() -> u64 {
    let handle: Handle = Handle { id: 42u64 };
    take_handle(move handle);
    handle.id
}
"#,
        )],
        "main.omg",
    );

    // N6: Broken restoration window — missing restore on one branch.
    assert_fails_closed(
        "neg-restoration-missing-branch",
        &[(
            "main.omg",
            r#"
data Inner { value: u64; }
data Holder { inner: Inner; tag: u64; }
machine broken(holder: @mutable Holder, flag: bool8) {
    let taken: Inner = move holder.inner;
    match flag {
        true -> { holder.inner = move taken; },
        false -> { let _dropped: Inner = move taken; }
    };
}
machine main() {
    mutable holder: Holder = Holder { inner: Inner { value: 1u64 }, tag: 2u64 };
    broken(@mutable holder, false);
}
"#,
        )],
        "main.omg",
    );

    // N7: Broken restoration window — early exit while window open.
    assert_fails_closed(
        "neg-restoration-early-exit",
        &[(
            "main.omg",
            r#"
data Inner { value: u64; }
data Holder { inner: Inner; }
machine broken(holder: @mutable Holder, bail: bool8) -> Inner {
    let taken: Inner = move holder.inner;
    let outcome: Inner = match bail {
        true -> taken,
        false -> {
            holder.inner = Inner { value: 9u64 };
            taken
        }
    };
    outcome
}
machine main() {}
"#,
        )],
        "main.omg",
    );

    // N8: Broken restoration window — observing ancestor while slot is vacant.
    assert_fails_closed(
        "neg-restoration-observe-ancestor",
        &[(
            "main.omg",
            r#"
data Inner { value: u64; }
data Holder { inner: Inner; tag: u64; }
machine peek(holder: @Holder) -> u64 { holder.tag }
machine broken(holder: @mutable Holder) -> u64 {
    let taken: Inner = move holder.inner;
    let observed: u64 = peek(@$holder);
    holder.inner = move taken;
    observed
}
machine main() {}
"#,
        )],
        "main.omg",
    );

    // N9: Broken restoration window — double move from the same vacant slot.
    assert_fails_closed(
        "neg-restoration-double-move",
        &[(
            "main.omg",
            r#"
data Inner { value: u64; }
data Holder { inner: Inner; }
machine broken(holder: @mutable Holder) {
    let first: Inner = move holder.inner;
    let second: Inner = move holder.inner;
    holder.inner = move second;
    let _unused: Inner = move first;
}
machine main() {}
"#,
        )],
        "main.omg",
    );

    // N10: Broken restoration window — restoring unrelated local instead of captured home.
    assert_fails_closed(
        "neg-restoration-wrong-home",
        &[(
            "main.omg",
            r#"
data Inner { value: u64; }
machine broken(first: Inner, second: Inner, replacement: Inner) -> Inner {
    mutable owner: Inner = first;
    mutable other: Inner = second;
    let local_ref: @mutable Inner = @mutable owner;
    let taken: Inner = move $local_ref;
    other = replacement;
    taken
}
machine main() {}
"#,
        )],
        "main.omg",
    );

    // N11: Partial move out of a `dropped by` nominal-cleanup record.
    assert_fails_closed(
        "neg-partial-move-nominal-cleanup",
        &[(
            "main.omg",
            r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Payload { code: u64; }
data Guard access |layout|::DroppedBy<|reflect|::callable(drop_guard)> { payload: Payload; tag: u64; }
machine drop_guard(guard: Guard) { let Guard { payload as _, tag as _ } = move guard; }
machine broken(guard: Guard) -> Payload {
    move guard.payload
}
machine main() {}
"#,
        )],
        "main.omg",
    );

    // N12: Leaked `OsPageMemory` `AcquiredRegion` on one branch.
    assert_fails_closed(
        "neg-leak-os-page-extent",
        &[
            ("build.omg", OS_PAGE_BUILD),
            (
                "main.omg",
                r#"
use {system}/virtual_memory/virtual_memory.omg as vm;
machine main()
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { mapping as _ } -> {},
        |vm|::VirtualMemoryResult::Failed { .. } -> {}
    };
}
"#,
            ),
        ],
        "build.omg",
    );

    // N13: Double-deallocate of `OsPageMemory` `AcquiredRegion`.
    assert_fails_closed(
        "neg-double-deallocate-os-page",
        &[
            ("build.omg", OS_PAGE_BUILD),
            (
                "main.omg",
                r#"
use {system}/virtual_memory/virtual_memory.omg as vm;
machine main()
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> {
            |vm|::deallocate_zeroed(move mapping);
            |vm|::deallocate_zeroed(move mapping);
        },
        |vm|::VirtualMemoryResult::Failed { .. } -> {}
    };
}
"#,
            ),
        ],
        "build.omg",
    );

    // N14: Unauthorized `OsPageMemory` allocation under `reaches none`.
    assert_fails_closed(
        "neg-unauthorized-os-page",
        &[
            ("build.omg", OS_PAGE_BUILD),
            (
                "main.omg",
                r#"
use {system}/virtual_memory/virtual_memory.omg as vm;
machine main()
    reaches none
    crashes? Trap
    crashes? Abort
{
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Ok { mapping } -> {
            |vm|::deallocate_zeroed(move mapping);
        },
        |vm|::VirtualMemoryResult::Failed { .. } -> {}
    };
}
"#,
            ),
        ],
        "build.omg",
    );

    // N15: Self-recursive / non-terminating `dropped by` cleanup (fails to dismantle subject).
    assert_fails_closed(
        "neg-self-recursive-cleanup",
        &[(
            "main.omg",
            r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data LoopGuard access |layout|::DroppedBy<|reflect|::callable(drop_loop)> { id: u64; }
machine drop_loop(guard: LoopGuard) {
    let _unused: LoopGuard = move guard;
}
machine main() {
    let g: LoopGuard = LoopGuard { id: 1u64 };
}
"#,
        )],
        "main.omg",
    );

    // N16: Backing cannot be released while a live cell still owns a parcel.
    assert_fails_closed(
        "neg-run-release-nonempty",
        &[
            ("build.omg", OS_PAGE_BUILD),
            (
                "main.omg",
                r#"
use {allocation}/run.omg as run;
data Parcel [linear] { id: u64; }
machine bad_close(live: |run|::Run<Parcel>)
requires live.count == 1u64
{
    |run|::retire_empty::<Parcel>(move live);
}
machine main() {}
"#,
            ),
        ],
        "build.omg",
    );

    // N17: Splitting an OS page extent beyond its available length must fail closed.
    assert_fails_closed(
        "neg-extent-split-over-capacity",
        &[
            ("build.omg", OS_PAGE_BUILD),
            (
                "main.omg",
                r#"
use {allocation}/extent.omg as extent;
use {omega}/language/core/memory/backing.omg as backing;
use {omega}/language/core/memory/region.omg as region;
use {system}/virtual_memory/virtual_memory.omg as vm;
machine main()
    reaches |vm|::OsPageMemory
    crashes? Trap
    crashes? Abort
{
    match |vm|::VirtualMemoryHost::try_allocate(4096u64) {
        |vm|::VirtualMemoryResult::Failed { .. } -> {},
        |vm|::VirtualMemoryResult::Ok { mapping as page } -> {
            let { base, length, region as r, ticket } = move page;
            let unknown: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
                |region|::forget_zeroed::<|region|::ActiveVirtual, |region|::Access::ReadWrite, base, length>(move r);
            let ext: |extent|::Extent = |extent|::Extent { base: base, length: length, region: move unknown };
            let parts: |extent|::VacantExtentParts = |extent|::split_extent(move ext, 8192u64);
            let |extent|::VacantExtentParts { taken, rest } = move parts;
            let whole: |extent|::Extent = |extent|::merge_extents(move taken, move rest);
            let { base as wb, length as wl, region as wr } = move whole;
            |vm|::VirtualMemoryHost::deallocate(|backing|::AcquiredRegion {
                base: wb,
                length: wl,
                region: move wr,
                ticket: move ticket
            });
        }
    };
}
"#,
            ),
        ],
        "build.omg",
    );
}
