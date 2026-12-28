// We check that acyclic non-leaf wrappers (with cold recursive calls, >4-argument stack slots, or mutable state borrows) inline cleanly under `SelectedAcyclicCallInlining`, match Psi, and pass `--every-validator`.

use super::program;
use std::process::{Command, Stdio};

const MAIN_SOURCE: &str = r#"
machine cold_recur(n: u32, acc: u32) -> u32 terminates? {
    transition n {
        0 -> done(acc),
        _ -> step(n, acc)
    }
    machine step(n: u32, acc: u32) -> u32 terminates?
    requires n > 0u32
    {
        transition { _ -> cold_recur(n - 1u32, acc +% n) }
    }
    machine done(acc: u32) -> u32 { acc }
}

machine cold_many_args(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, acc: u32) -> u32 terminates? {
    transition a {
        0 -> done(b, c, d, e, f, acc),
        _ -> step(a, b, c, d, e, f, acc)
    }
    machine step(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, acc: u32) -> u32 terminates?
    requires a > 0u32
    {
        transition { _ -> cold_many_args(a - 1u32, b, c, d, e, f, acc +% e +% f) }
    }
    machine done(b: u32, c: u32, d: u32, e: u32, f: u32, acc: u32) -> u32 {
        acc +% b +% c +% d +% e +% f
    }
}

machine step_hot(x: u32, cold_flag: u32) -> u32 terminates? {
    transition cold_flag {
        0 -> fast(x),
        _ -> slow(x)
    }
    machine fast(x: u32) -> u32 { x +% 3u32 }
    machine slow(x: u32) -> u32 terminates? { cold_recur(x, 0u32) }
}

machine step_many_args(x: u32, cold_flag: u32) -> u32 terminates? {
    transition cold_flag {
        0 -> fast(x),
        _ -> slow(x)
    }
    machine fast(x: u32) -> u32 { x +% 7u32 }
    machine slow(x: u32) -> u32 terminates? {
        cold_many_args(x, 1u32, 2u32, 3u32, 4u32, 5u32, 0u32)
    }
}

machine flag_for(i: u32) -> u32 {
    transition i == 2u32 {
        true -> one(),
        _ -> zero()
    }
    machine one() -> u32 { 1u32 }
    machine zero() -> u32 { 0u32 }
}

machine run_loop(i: u32, acc: u32) -> u32 terminates? {
    transition i {
        0 -> done(acc),
        _ -> iter(i, acc)
    }
    machine iter(i: u32, acc: u32) -> u32 terminates?
    requires i > 0u32
    {
        let flag: u32 = flag_for(i);
        let v1: u32 = step_hot(i, flag);
        let v2: u32 = step_hot(i, 0u32);
        let v3: u32 = step_many_args(i, flag);
        let v4: u32 = step_many_args(i, 0u32);
        transition { _ -> run_loop(i - 1u32, acc +% v1 +% v2 +% v3 +% v4) }
    }
    machine done(acc: u32) -> u32 { acc }
}

public machine start() terminates? crashes? Trap {
    // For i = 4, 3, 2, 1:
    // i=4 (flag=0): v1=7, v2=7, v3=11, v4=11 -> 36
    // i=3 (flag=0): v1=6, v2=6, v3=10, v4=10 -> 32
    // i=2 (flag=1): v1=cold_recur(2)=3, v2=5, v3=cold_many_args(2,1,2,3,4,5)=33, v4=9 -> 50
    // i=1 (flag=0): v1=4, v2=4, v3=8, v4=8 -> 24
    // Total = 36 + 32 + 50 + 24 = 142
    let total: u32 = run_loop(4u32, 0u32);
    transition total == 142u32 {
        true -> ok(),
        _ -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

const DEFAULT_BUILD_SOURCE: &str = r#"
use main.omg as program;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "inlined_non_leaf_wrapper" };
    Build::bind(plan, linux_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, linux_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_arm64::ProgramEntry, |program|::start);
}
"#;

const BUILD_SOURCE: &str = r#"
use main.omg as program;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Application { name: "inlined_non_leaf_wrapper" };
    Optimizations::enable(@mutable plan.optimizations, Optimization::SelectedAcyclicCallInlining);
    Build::bind(plan, linux_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, linux_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_arm64::ProgramEntry, |program|::start);
    Build::bind(plan, macos_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_x86_64::ProgramEntry, |program|::start);
    Build::bind(plan, windows_arm64::ProgramEntry, |program|::start);
}
"#;

#[test]
fn non_leaf_wrappers_with_cold_calls_and_stack_args_inline_and_pass_every_validator() {
    let directory =
        std::env::temp_dir().join(format!("omega-non-leaf-inlining-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.omg"), MAIN_SOURCE).unwrap();
    std::fs::write(directory.join("build.omg"), DEFAULT_BUILD_SOURCE).unwrap();

    // 1. Default PSI == Native equivalence check.
    program::assert_fixture_silent_return(&directory);

    // 2. SelectedAcyclicCallInlining PSI == Native equivalence check.
    program::assert_selected_fixture_silent_return(&directory, &["SelectedAcyclicCallInlining"]);

    // 3. Build with SelectedAcyclicCallInlining + --every-validator and verify all validators pass.
    std::fs::write(directory.join("build.omg"), BUILD_SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--every-validator",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ])
        .current_dir(&directory)
        .stdin(Stdio::null())
        .output()
        .expect("omega builds with --every-validator");
    let console = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let _ = std::fs::remove_dir_all(&directory);
    assert!(
        output.status.success(),
        "omega --every-validator failed:\n{console}"
    );
}

const STRUCTURAL_MAIN_SOURCE: &str = r#"
data State {
    acc: u32;
    ticks: u32;
}

machine cold_update(s: @mutable State, n: u32) -> u32 terminates? {
    transition n {
        0 -> done(s),
        _ -> step(s, n)
    }
    machine step(s: @mutable State, n: u32) -> u32 terminates?
    requires n > 0u32
    {
        s.acc = s.acc +% n;
        s.ticks = s.ticks +% 1u32;
        transition { _ -> cold_update(s, n - 1u32) }
    }
    machine done(s: @mutable State) -> u32 {
        s.acc
    }
}

machine step_state(s: @mutable State, x: u32, cold_flag: u32) -> u32 terminates? {
    transition cold_flag {
        0 -> fast(s, x),
        _ -> slow(s, x)
    }
    machine fast(s: @mutable State, x: u32) -> u32 {
        s.acc = s.acc +% x;
        s.ticks = s.ticks +% 1u32;
        s.acc
    }
    machine slow(s: @mutable State, x: u32) -> u32 terminates? {
        cold_update(s, x)
    }
}

machine flag_for(i: u32) -> u32 {
    transition i == 2u32 {
        true -> one(),
        _ -> zero()
    }
    machine one() -> u32 { 1u32 }
    machine zero() -> u32 { 0u32 }
}

machine run_state_loop(s: @mutable State, i: u32, checksum: u32) -> u32 terminates? {
    transition i {
        0 -> done(s, checksum),
        _ -> iter(s, i, checksum)
    }
    machine iter(s: @mutable State, i: u32, checksum: u32) -> u32 terminates?
    requires i > 0u32
    {
        let flag: u32 = flag_for(i);
        let a: u32 = step_state(s, i, flag);
        let b: u32 = step_state(s, i, 0u32);
        transition { _ -> run_state_loop(s, i - 1u32, checksum +% a +% b) }
    }
    machine done(s: @mutable State, checksum: u32) -> u32 {
        checksum +% s.acc +% s.ticks
    }
}

public machine start() terminates? crashes? Trap {
    // Trace (s.acc, s.ticks, checksum):
    // Start: (0, 0, 0)
    // i=4 (flag=0): a -> (4, 1), b -> (8, 2), checksum += 4 + 8 = 12
    // i=3 (flag=0): a -> (11, 3), b -> (14, 4), checksum += 11 + 14 = 37
    // i=2 (flag=1): a = cold_update(s, 2) -> (14+2+1=17, 6), b -> (19, 7), checksum += 17 + 19 = 73
    // i=1 (flag=0): a -> (20, 8), b -> (21, 9), checksum += 20 + 21 = 114
    // Final: 114 + 21 + 9 = 144
    mutable state: State = State { acc: 0u32, ticks: 0u32 };
    let total: u32 = run_state_loop(@mutable state, 4u32, 0u32);
    transition total == 144u32 {
        true -> ok(),
        _ -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

#[test]
fn non_leaf_structural_wrapper_inlines_and_passes_every_validator() {
    let directory = std::env::temp_dir().join(format!(
        "omega-non-leaf-structural-inlining-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(directory.join("main.omg"), STRUCTURAL_MAIN_SOURCE).unwrap();
    std::fs::write(directory.join("build.omg"), DEFAULT_BUILD_SOURCE).unwrap();

    // 1. Default PSI == Native equivalence check.
    program::assert_fixture_silent_return(&directory);

    // 2. SelectedAcyclicCallInlining PSI == Native equivalence check.
    program::assert_selected_fixture_silent_return(&directory, &["SelectedAcyclicCallInlining"]);

    // 3. Build with SelectedAcyclicCallInlining + --every-validator and verify all validators pass.
    std::fs::write(directory.join("build.omg"), BUILD_SOURCE).unwrap();
    let output = Command::new(env!("CARGO_BIN_EXE_omega"))
        .args([
            "build",
            "--every-validator",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ])
        .current_dir(&directory)
        .stdin(Stdio::null())
        .output()
        .expect("omega builds with --every-validator");
    let console = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    let _ = std::fs::remove_dir_all(&directory);
    assert!(
        output.status.success(),
        "omega --every-validator failed:\n{console}"
    );
}
