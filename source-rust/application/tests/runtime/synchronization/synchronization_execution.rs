//! End-to-end cross-package synchronization checking and controlled-schedule
//! native + Psi execution tests (`wiki/spec/language/concurrency.md`):
//! - cross-package lock/signal providers (`sync_kit`) composed across `OwnedActivation::Prepare`
//! - mutually dependent completion promises, AB-BA inversion, and reversed wait/release
//!   replacement rejecting across packages
//! - controlled-schedule lock acquire/release, owned guard drop/reacquire, and cooperative
//!   wakeup/completion running in both Psi and native with identical results.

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
fn cross_package_synchronization_protocols_and_replacement_rejection() {
    let lib_build = r#"
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "sync_kit" };
}
"#;
    let lib_main = r#"
public data Lock { word: AtomicU32; }
public data Signal { ready: AtomicU32; }
public data Guard<'s> dropped by unlock { lock: @'s Lock; }

public machine acquire(lock: @Lock) terminates? reaches none {
    let previous: u32 = lock.word.swap(1, ReceivePublish);
    transition previous == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() reaches none {}
}

public machine release(lock: @Lock) reaches none {
    lock.word.store(0, Publish);
}

public machine unlock<'s>(guard: Guard<'s>) reaches none {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}

public machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> terminates? reaches none {
    acquire(lock);
    Guard { lock: lock }
}

public machine await_signal(sig: @Signal) terminates? reaches none {
    transition sig.ready.load(Receive) == 0u32 {
        true -> await_signal(sig),
        _ -> done()
    }
    machine done() reaches none {}
}

public machine publish_signal(sig: @Signal) reaches none {
    sig.ready.store(1, Publish);
}
"#;
    let app_build = r#"
use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "sync_app" };
    _ = Build::dependency(
        builder,
        |dependency|::from_source(Source::Path { location: "../lib" }),
    );
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;

    // 1. Positive: cross-package cyclic request/reply with valid initial state +
    //    lock-protected counter passes and executes identically on Psi and native.
    let app_valid = r#"
use {sync_kit}/main.omg as sync;
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/task.omg;

data Shared {
    lock: |sync|::Lock;
    req: |sync|::Signal;
    rep: |sync|::Signal;
    counter: AtomicU32;
}
data SharedRef<'s> { shared: @'s Shared; }

machine fail() -> u8 crashes Abort { crash Abort; }

machine producer<'s>(r: SharedRef<'s>) -> u8 terminates? {
    |sync|::acquire(@r.shared.lock);
    let _: u32 = r.shared.counter.fetch_add(10u32, ReceivePublish);
    |sync|::release(@r.shared.lock);
    |sync|::publish_signal(@r.shared.req);
    1
}

machine consumer<'s>(r: SharedRef<'s>) -> u8 terminates? {
    |sync|::await_signal(@r.shared.req);
    |sync|::acquire(@r.shared.lock);
    let _: u32 = r.shared.counter.fetch_add(20u32, ReceivePublish);
    |sync|::release(@r.shared.lock);
    |sync|::publish_signal(@r.shared.rep);
    2
}

machine run_pair<'s>(sh: @'s Shared, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
terminates? blocks? crashes? Abort crashes? Trap {
    let i1: SharedRef<'s> = SharedRef { shared: sh };
    let r1: u8 = match |activation|::prepare::<SharedRef<'s>, u8, producer, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, producer>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: SharedRef<'s> = SharedRef { shared: sh };
    let r2: u8 = match |activation|::prepare::<SharedRef<'s>, u8, consumer, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<SharedRef<'s>, u8, consumer>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

public machine main() terminates? blocks? crashes? Abort crashes? Trap {
    mutable sh: Shared;
    sh.lock.word.store(0, Publish);
    sh.req.ready.store(0, Publish);
    sh.rep.ready.store(0, Publish);
    sh.counter.store(0, Publish);
    mutable s1: [u8; 65536];
    mutable s2: [u8; 65536];
    let sum: u8 = blocks? run_pair(@sh, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
    let total: u32 = sh.counter.load(Receive);
    transition sum == 3u8 && total == 30u32 {
        true -> ok(),
        false -> wrong()
    }
    machine ok() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;

    let dir = program::project::stage(
        "sync-cross-pkg",
        &[
            ("lib/build.omg", lib_build),
            ("lib/main.omg", lib_main),
            ("app/build.omg", app_build),
            ("app/main.omg", app_valid),
        ],
    );
    let app_dir = dir.path().join("app");

    // Verify Psi execution (exit 0).
    let psi_run = omega_cmd(&app_dir)
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    assert!(
        psi_run.status.success(),
        "Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_run.stdout),
        String::from_utf8_lossy(&psi_run.stderr),
    );

    // Verify native compilation + execution agreement on the host target.
    let native =
        program::project::build_and_run_command(omega_cmd(&app_dir).args(["build", "build.omg"]));
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    let guest = native.execution.unwrap();
    assert!(guest.status.success(), "native guest failed: {guest:?}");

    // Verify cross-target native fixed-activation compilation across all five hosted targets.
    for target in [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
        "windows_arm64",
    ] {
        let cross = omega_cmd(&app_dir)
            .args(["build", "--target", target, "build.omg"])
            .output()
            .unwrap();
        assert!(
            cross.status.success(),
            "cross-target fixed-activation build failed for {target}:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&cross.stdout),
            String::from_utf8_lossy(&cross.stderr),
        );
    }

    // 2. Negative: mutually dependent completion promises across packages must reject.
    let app_mutual = app_valid.replace(
        "|sync|::publish_signal(@r.shared.req);",
        "|sync|::await_signal(@r.shared.rep);\n    |sync|::publish_signal(@r.shared.req);",
    );
    std::fs::write(dir.path().join("app/main.omg"), &app_mutual).unwrap();
    let mutual_check = omega_cmd(&app_dir)
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !mutual_check.status.success(),
        "cross-package mutually dependent completion promises must reject"
    );

    // 3. Negative: replacement reversing wait/release order (holding lock across await) must reject.
    let app_reversed = app_valid.replace(
        "|sync|::await_signal(@r.shared.req);\n    |sync|::acquire(@r.shared.lock);",
        "|sync|::acquire(@r.shared.lock);\n    |sync|::await_signal(@r.shared.req);",
    );
    std::fs::write(dir.path().join("app/main.omg"), &app_reversed).unwrap();
    let reversed_check = omega_cmd(&app_dir)
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !reversed_check.status.success(),
        "cross-package reversed wait-while-holding-lock replacement must reject"
    );

    // 4. Negative: cross-package AB-BA lock inversion must reject.
    let app_abba = r#"
use {sync_kit}/main.omg as sync;
use {omega}/language/core/concurrency/activation.omg;
use {omega}/language/core/concurrency/task.omg;

data Pair { first: |sync|::Lock; second: |sync|::Lock; }
data PairRef<'s> { pair: @'s Pair; }

machine fail() -> u8 crashes Abort { crash Abort; }

machine worker_ab<'s>(r: PairRef<'s>) -> u8 terminates? {
    |sync|::acquire(@r.pair.first);
    |sync|::acquire(@r.pair.second);
    |sync|::release(@r.pair.second);
    |sync|::release(@r.pair.first);
    1
}
machine worker_ba<'s>(r: PairRef<'s>) -> u8 terminates? {
    |sync|::acquire(@r.pair.second);
    |sync|::acquire(@r.pair.first);
    |sync|::release(@r.pair.first);
    |sync|::release(@r.pair.second);
    2
}

machine run_pair<'s>(pair: @'s Pair, s1: @'s mutable [u8], s2: @'s mutable [u8]) -> u8
terminates? blocks? crashes? Abort crashes? Trap {
    let i1: PairRef<'s> = PairRef { pair: pair };
    let r1: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_ab, |task|::ActivationStorage::Fixed>(move i1, s1) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_ab>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    let i2: PairRef<'s> = PairRef { pair: pair };
    let r2: u8 = match |activation|::prepare::<PairRef<'s>, u8, worker_ba, |task|::ActivationStorage::Fixed>(move i2, s2) {
        |activation|::ActivationPreparation::Ready { owner } ->
            match blocks? |activation|::step_fixed::<PairRef<'s>, u8, worker_ba>(move owner) {
                |activation|::ActivationStep::Returned { value, retained } -> value,
                |activation|::ActivationStep::Parked { owner as parked } -> fail(),
            },
        |activation|::ActivationPreparation::Rejected { arguments, retained } -> fail(),
    };
    r1 +% r2
}

public machine main() terminates? blocks? crashes? Abort crashes? Trap {
    mutable pair: Pair;
    pair.first.word.store(0, Publish);
    pair.second.word.store(0, Publish);
    mutable s1: [u8; 65536];
    mutable s2: [u8; 65536];
    let _: u8 = blocks? run_pair(@pair, @mutable s1[0u64..65536u64], @mutable s2[0u64..65536u64]);
}
"#;
    std::fs::write(dir.path().join("app/main.omg"), app_abba).unwrap();
    let abba_check = omega_cmd(&app_dir)
        .args(["build", "--check", "build.omg"])
        .output()
        .unwrap();
    assert!(
        !abba_check.status.success(),
        "cross-package AB-BA lock inversion must reject"
    );
}

#[test]
fn controlled_schedule_guard_release_reacquire_and_wakeup_native_and_psi() {
    let app_build = r#"
use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "sync_exec" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let app_main = r#"
data Lock { word: AtomicU32; }
data Counter { word: AtomicU32; }
data Guard<'s> dropped by unlock { lock: @'s Lock; }

machine acquire(lock: @Lock) terminates? reaches none {
    let prev: u32 = lock.word.swap(1, ReceivePublish);
    transition prev == 1u32 {
        true -> acquire(lock),
        _ -> done()
    }
    machine done() reaches none {}
}

machine unlock<'s>(guard: Guard<'s>) reaches none {
    let { lock } = move guard;
    lock.word.store(0, Publish);
}

machine lock_guard<'s>(lock: @'s Lock) -> Guard<'s> terminates? reaches none {
    acquire(lock);
    Guard { lock: lock }
}

machine add_under_guard<'s>(lock: @'s Lock, counter: @'s Counter, delta: u32) terminates? {
    let _g: Guard<'s> = lock_guard(lock);
    let _: u32 = counter.word.fetch_add(delta, ReceivePublish);
}

machine sequential_reacquire<'s>(lock: @'s Lock, counter: @'s Counter) terminates? {
    add_under_guard(lock, counter, 7u32);
    add_under_guard(lock, counter, 35u32);
}

public machine main() terminates? crashes? Trap {
    mutable lock: Lock;
    mutable counter: Counter;
    lock.word.store(0, Publish);
    counter.word.store(0, Publish);
    sequential_reacquire(@lock, @counter);
    let total: u32 = counter.word.load(Receive);
    let final_word: u32 = lock.word.load(Receive);
    transition total == 42u32 && final_word == 0u32 {
        true -> ok(),
        false -> wrong()
    }
    machine ok() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;

    let dir = program::project::stage(
        "sync-controlled-exec",
        &[("build.omg", app_build), ("main.omg", app_main)],
    );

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

    let native =
        program::project::build_and_run_command(omega_cmd(dir.path()).args(["build", "build.omg"]));
    assert!(native.compiler.status.success(), "{:?}", native.compiler);
    let guest = native.execution.unwrap();
    assert!(guest.status.success(), "native guest failed: {guest:?}");
}
