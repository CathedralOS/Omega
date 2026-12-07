//! End-to-end atomic memory-model and fence verification (`wiki/spec/language/concurrency.md`):
//! - All 9 builtin atomic cell types (`AtomicBool`, `AtomicI8`, `AtomicI16`, `AtomicI32`,
//!   `AtomicI64`, `AtomicU8`, `AtomicU16`, `AtomicU32`, `AtomicU64`) across load, store, swap,
//!   RMW, decisive & single-attempt observing/non-observing exchanges in Psi and native.
//! - Portable fences (`Receive`, `Publish`, `ReceivePublish`) paired with `NoOrdering` atomic
//!   stores/loads across cooperative fixed activations (`prepare` + `step_fixed`) in Psi and native,
//!   plus cross-target compilation across all five hosted targets.
//! - Negative checks for illegal orderings and `AtomicBool` arithmetic RMW.

#[path = "../../support/program.rs"]
mod program;

use std::path::Path;
use std::process::{Command, Stdio};

fn omega_cmd(dir: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_omega"));
    cmd.current_dir(dir)
        .env(
            "OMEGA_LIBRARY_ROOT",
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join("source/library"),
        )
        .stdin(Stdio::null());
    cmd
}

#[test]
fn all_builtin_atomic_types_and_fences_agree_in_psi_and_native() {
    let app_build = r#"
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "atomic_matrix" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let app_main = r#"
use {omega}/language/core/concurrency/atomic.omg;
use {omega}/language/core/concurrency/fence_ordering.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/task.omg;
use {omega}/language/core/types/never.omg;

data Cells {
    b: AtomicBool;
    u8c: AtomicU8;
    u16c: AtomicU16;
    u32c: AtomicU32;
    u64c: AtomicU64;
    i8c: AtomicI8;
    i16c: AtomicI16;
    i32c: AtomicI32;
    i64c: AtomicI64;
    payload: AtomicU64;
    published: AtomicBool;
}

data CellsRef<'s> { cells: @'s Cells; }

machine fail() -> |never|::Never crashes? Abort { crash Abort; }

machine fence_producer<'s>(r: CellsRef<'s>) -> u8 {
    r.cells.payload.store(0x1234_5678u64, NoOrdering);
    |atomic|::fence(|fence_ordering|::FenceOrdering::Publish);
    r.cells.published.store(true, NoOrdering);
    1
}

machine fence_consumer<'s>(r: CellsRef<'s>) -> u8 {
    let seen: bool = r.cells.published.load(NoOrdering);
    |atomic|::fence(|fence_ordering|::FenceOrdering::Receive);
    let val: u64 = r.cells.payload.load(NoOrdering);
    |atomic|::fence(|fence_ordering|::FenceOrdering::ReceivePublish);
    transition seen && val == 0x1234_5678u64 {
        true -> ok(),
        false -> bad()
    }
    machine ok() -> u8 { 2 }
    machine bad() -> u8 { 99 }
}

machine run_fence_pair<'s>(c: @'s Cells, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
blocks? crashes? Abort crashes? Trap terminates? {
    let i1: CellsRef<'s> = CellsRef { cells: c };
    let r1: u8 = match |activation|::prepare::<CellsRef<'s>, u8, fence_producer, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<CellsRef<'s>, u8, fence_producer>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: CellsRef<'s> = CellsRef { cells: c };
    let r2: u8 = match |activation|::prepare::<CellsRef<'s>, u8, fence_consumer, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<CellsRef<'s>, u8, fence_consumer>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

public machine main() blocks? crashes? Abort crashes? Trap terminates? {
    mutable c: Cells;
    // AtomicBool: store, swap, compare_exchange, compare_exchange_once
    c.b.store(false, Publish);
    let b0: bool = c.b.swap(true, ReceivePublish);
    let b_cas: |layout|::AtomicCompareExchangeOutcome<bool> =
        c.b.compare_exchange(true, false, GlobalOrder, Receive);
    let b_cas_ok: bool = match b_cas {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let b_once: |layout|::AtomicCompareExchangeOnceOutcome<bool> =
        c.b.compare_exchange_once(false, true, ReceivePublish, Receive);
    let b_once_ok: bool = match b_once {
        |layout|::AtomicCompareExchangeOnceOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOnceOutcome::Mismatched { observed } -> false,
        |layout|::AtomicCompareExchangeOnceOutcome::Uncommitted { observed } -> true,
    };

    // AtomicU8 / U16 / U32 / U64
    c.u8c.store(5u8, NoOrdering);
    let u8_prev: u8 = c.u8c.fetch_add(3u8, ReceivePublish);
    let u8_now: u8 = c.u8c.load(Receive);

    c.u16c.store(100u16, NoOrdering);
    let u16_prev: u16 = c.u16c.fetch_or(7u16, ReceivePublish);
    let u16_now: u16 = c.u16c.load(Receive);

    c.u32c.store(40u32, Publish);
    let u32_prev: u32 = c.u32c.fetch_sub(10u32, ReceivePublish);
    let u32_now: u32 = c.u32c.load(Receive);

    c.u64c.store(0xffu64, Publish);
    let u64_prev: u64 = c.u64c.fetch_xor(0x0fu64, GlobalOrder);
    let u64_now: u64 = c.u64c.load(GlobalOrder);

    // AtomicI8 / I16 / I32 / I64
    c.i8c.store(10i8, Publish);
    let i8_prev: i8 = c.i8c.fetch_sub(15i8, ReceivePublish);
    let i8_now: i8 = c.i8c.load(Receive);

    c.i16c.store(-20i16, Publish);
    let i16_prev: i16 = c.i16c.fetch_add(25i16, ReceivePublish);
    let i16_now: i16 = c.i16c.load(Receive);

    c.i32c.store(-100i32, Publish);
    let i32_prev: i32 = c.i32c.swap(77i32, ReceivePublish);
    let i32_now: i32 = c.i32c.load(Receive);

    c.i64c.store(-500i64, Publish);
    let i64_prev: i64 = c.i64c.fetch_add(600i64, GlobalOrder);
    let i64_now: i64 = c.i64c.load(GlobalOrder);

    // Cross-activation fence-mediated publish/receive
    c.payload.store(0u64, NoOrdering);
    c.published.store(false, NoOrdering);
    mutable s1: [u8; 65536];
    mutable s2: [u8; 65536];
    let pair: u8 = blocks? run_fence_pair(@c, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);

    let all_ok: bool = !b0 && b_cas_ok && b_once_ok
        && u8_prev == 5u8 && u8_now == 8u8
        && u16_prev == 100u16 && u16_now == 103u16
        && u32_prev == 40u32 && u32_now == 30u32
        && u64_prev == 0xffu64 && u64_now == 0xf0u64
        && i8_prev == 10i8 && i8_now == -5i8
        && i16_prev == -20i16 && i16_now == 5i16
        && i32_prev == -100i32 && i32_now == 77i32
        && i64_prev == -500i64 && i64_now == 100i64
        && pair == 3u8;

    transition all_ok {
        true -> ok(),
        false -> wrong()
    }
    machine ok() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;

    let dir = program::project::stage(
        "atomic-memory-model",
        &[("build.omg", app_build), ("main.omg", app_main)],
    );

    // 1. Psi execution (exit 0)
    let psi_run = omega_cmd(dir.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    assert!(
        psi_run.status.success(),
        "Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_run.stdout),
        String::from_utf8_lossy(&psi_run.stderr),
    );

    // 2. Native execution on host (exit 0)
    let native =
        program::project::build_and_run_command(omega_cmd(dir.path()).args(["build", "build.omg"]));
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    let guest = native.execution.unwrap();
    assert!(guest.status.success(), "native guest failed: {guest:?}");

    // 3. Cross-target native builds across all five hosted targets
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let cross = omega_cmd(dir.path())
            .args(["build", "--target", target, "build.omg"])
            .output()
            .unwrap();
        assert!(
            cross.status.success(),
            "cross-target atomic build failed for {target}:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&cross.stdout),
            String::from_utf8_lossy(&cross.stderr),
        );
    }

    // 4. Negative checks: illegal orderings and AtomicBool arithmetic RMW reject
    let bad_bool_rmw = r#"
public machine main() {
    mutable b: AtomicBool;
    b.store(false, Publish);
    let _: bool = b.fetch_add(true, ReceivePublish);
}
"#;
    let bad_load_order = r#"
public machine main() {
    mutable x: AtomicU8;
    x.store(1u8, Publish);
    let _: u8 = x.load(Publish);
}
"#;
    let bad_store_order = r#"
public machine main() {
    mutable x: AtomicI16;
    x.store(1i16, Receive);
}
"#;
    for (label, src) in [
        ("AtomicBool fetch_add", bad_bool_rmw),
        ("AtomicU8 load(Publish)", bad_load_order),
        ("AtomicI16 store(Receive)", bad_store_order),
    ] {
        std::fs::write(dir.path().join("main.omg"), src).unwrap();
        let check = omega_cmd(dir.path())
            .args(["build", "--check", "build.omg"])
            .output()
            .unwrap();
        assert!(
            !check.status.success(),
            "{label} must be rejected by atomic memory-model checking"
        );
    }
}
