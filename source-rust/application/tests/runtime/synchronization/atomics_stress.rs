// Extreme Axis 10 — Atomics, Memory Ordering & Lock-Free Contention Torture.
//
// End-to-end deterministic stress suite verifying:
// 1. Multi-width `Atomic*` operations (`bool`, `u8`/`u16`/`u32`/`u64`, `i8`/`i16`/`i32`/`i64`)
//    across all legal memory orderings, wrapping boundaries, and RMW/CAS outcomes.
// 2. CAS retry loops (`compare_exchange` and `compare_exchange_once`), atomic max/bitfield
//    updates, and spinlock/bit-lock acquire-release torture loops.
// 3. Lock-free SPSC ring-buffer producer/consumer patterns with wraparound, full/empty
//    backpressure, fences, and exact FIFO checksum verification.
// 4. Shared immutable `@State` atomic arrays and mixed atomic/non-atomic records.
// 5. Fail-closed negative refusal twins (invalid orderings, non-atomic shared mutation,
//    unauthorized synchronization crossings, and deadlocks) asserting non-zero exit with no ICE.
//
// Strictly respects Lean `synchronization.rs` admission rules without weakening any check.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

struct ScratchDir {
    path: PathBuf,
}

impl ScratchDir {
    fn new(label: &str) -> Self {
        static NEXT_ID: AtomicU64 = AtomicU64::new(0);
        let sequence = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "omega-atomics-stress-{label}-{}-{sequence}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create scratch directory");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("source-rust directory")
        .parent()
        .expect("repository root")
        .to_path_buf()
}

fn omega_command(working_directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(working_directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            workspace_root().join("source/library"),
        )
        .env_remove("OMEGA_HOST_PACKAGE_LOCK")
        .env_remove("OMEGA_HOST_PACKAGE_LOCK_BLAKE3")
        .stdin(Stdio::null());
    command
}

fn host_target_name() -> &'static str {
    if cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        "windows_x86_64"
    } else if cfg!(all(target_os = "windows", target_arch = "aarch64")) {
        "windows_arm64"
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "linux_x86_64"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "linux_arm64"
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "macos_arm64"
    } else if cfg!(all(target_os = "macos", target_arch = "x86_64")) {
        "macos_x86_64"
    } else {
        panic!("unsupported host target")
    }
}

fn hosted_build_plan(product_name: &str) -> String {
    format!(
        r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{product_name}" }};
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}}
"#
    )
}

fn assert_no_ice(label: &str, output: &Output) {
    let combined = format!(
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let lowered = combined.to_ascii_lowercase();
    assert!(
        !lowered.contains("panicked at")
            && !lowered.contains("internal compiler error")
            && !lowered.contains("stack backtrace"),
        "{label} triggered a compiler panic/ICE:\n{combined}"
    );
    // Catch Windows ACCESS_VIOLATION / STACK_OVERFLOW / STATUS_FATAL_APP_EXIT codes.
    if let Some(code) = output.status.code() {
        assert!(
            code != -1073741819 && code != -1073741571 && code != 101,
            "{label} crashed with abnormal exit code {code}:\n{combined}"
        );
    }
}

fn verify_psi_native_validators_and_cross_targets(
    label: &str,
    build_source: &str,
    main_source: &str,
    cross_targets: &[&str],
) {
    let scratch = ScratchDir::new(label);
    let application_directory = scratch.path().join("app");
    fs::create_dir_all(&application_directory).unwrap();
    fs::write(application_directory.join("build.omg"), build_source).unwrap();
    fs::write(application_directory.join("main.omg"), main_source).unwrap();

    // 1. Psi execution
    let psi_output = omega_command(&application_directory)
        .args(["run", "build.omg"])
        .output()
        .expect("run omega Psi interpreter");
    assert_no_ice(&format!("{label} (psi)"), &psi_output);
    assert!(
        psi_output.status.success(),
        "{label} Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_output.stdout),
        String::from_utf8_lossy(&psi_output.stderr),
    );

    // 2. Host native build with --every-validator
    let host_target = host_target_name();
    let host_build_directory = scratch.path().join("host_out");
    let host_report_path = scratch.path().join("host_report.txt");
    let host_build = omega_command(&application_directory)
        .args([
            "build",
            "--every-validator",
            "--target",
            host_target,
            "--build-dir",
        ])
        .arg(&host_build_directory)
        .arg("--report-file")
        .arg(&host_report_path)
        .arg("build.omg")
        .output()
        .expect("build host native executable");
    assert_no_ice(&format!("{label} (host native build)"), &host_build);
    let host_report = fs::read_to_string(&host_report_path).unwrap_or_default();
    assert!(
        host_build.status.success(),
        "{label} host native build with --every-validator failed:\nstdout:\n{}\nstderr:\n{}\nreport:\n{host_report}",
        String::from_utf8_lossy(&host_build.stdout),
        String::from_utf8_lossy(&host_build.stderr),
    );
    assert!(
        host_report.contains(&format!(
            "stage validator TargetOperationCorrespondence (target {host_target}, stage target operations): passed"
        )),
        "{label}: TargetOperationCorrespondence did not pass for {host_target}:\n{host_report}"
    );
    assert!(
        host_report.contains(&format!(
            "stage validator FixedFrameCorrespondence (target {host_target}, stage fixed-frame machine code): passed"
        )),
        "{label}: FixedFrameCorrespondence did not pass for {host_target}:\n{host_report}"
    );

    // 3. Host native execution + Psi agreement
    let executable_path = PathBuf::from(
        host_report
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable"),
    );
    assert!(
        executable_path.is_file(),
        "{label}: missing native executable at {}",
        executable_path.display()
    );
    let native_run = Command::new(&executable_path)
        .stdin(Stdio::null())
        .output()
        .expect("execute host native binary");
    assert!(
        native_run.status.success(),
        "{label} native execution failed (status {:?}):\nstdout:\n{}\nstderr:\n{}",
        native_run.status,
        String::from_utf8_lossy(&native_run.stdout),
        String::from_utf8_lossy(&native_run.stderr),
    );
    assert_eq!(
        native_run.status.code(),
        psi_output.status.code(),
        "{label}: native vs Psi exit code mismatch"
    );
    assert_eq!(
        native_run.stdout, psi_output.stdout,
        "{label}: native vs Psi stdout mismatch"
    );
    assert_eq!(
        native_run.stderr, psi_output.stderr,
        "{label}: native vs Psi stderr mismatch"
    );

    // Clean host build dir promptly to conserve disk space.
    let _ = fs::remove_dir_all(&host_build_directory);

    // 4. Cross-target builds with --every-validator
    for &target in cross_targets {
        if target == host_target {
            continue;
        }
        let cross_build_directory = scratch.path().join(format!("cross_{target}"));
        let cross_report_path = scratch.path().join(format!("cross_{target}_report.txt"));
        let cross_build = omega_command(&application_directory)
            .args([
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
            ])
            .arg(&cross_build_directory)
            .arg("--report-file")
            .arg(&cross_report_path)
            .arg("build.omg")
            .output()
            .expect("cross-target build");
        assert_no_ice(&format!("{label} (cross {target})"), &cross_build);
        let cross_report = fs::read_to_string(&cross_report_path).unwrap_or_default();
        assert!(
            cross_build.status.success(),
            "{label} cross-target build failed for {target}:\nstdout:\n{}\nstderr:\n{}\nreport:\n{cross_report}",
            String::from_utf8_lossy(&cross_build.stdout),
            String::from_utf8_lossy(&cross_build.stderr),
        );
        assert!(
            cross_report.contains(&format!(
                "stage validator TargetOperationCorrespondence (target {target}, stage target operations): passed"
            )),
            "{label}: TargetOperationCorrespondence did not pass for {target}:\n{cross_report}"
        );
        assert!(
            cross_report.contains(&format!(
                "stage validator FixedFrameCorrespondence (target {target}, stage fixed-frame machine code): passed"
            )),
            "{label}: FixedFrameCorrespondence did not pass for {target}:\n{cross_report}"
        );
        let _ = fs::remove_dir_all(&cross_build_directory);
    }
}

const ALL_HOSTED_TARGETS: &[&str] = &[
    "linux_x86_64",
    "linux_arm64",
    "macos_arm64",
    "macos_x86_64",
    "windows_x86_64",
    "windows_arm64",
];

#[test]
fn atomic_width_and_ordering_matrix_agrees_in_psi_native_and_validators() {
    let main_source = r#"use {omega}/language/core/memory/layout.omg;

data WidthBank {
    flag: AtomicBool;
    byte_cell: AtomicU8;
    short_cell: AtomicU16;
    word_cell: AtomicU32;
    wide_cell: AtomicU64;
    signed_byte: AtomicI8;
    signed_short: AtomicI16;
    signed_word: AtomicI32;
    signed_wide: AtomicI64;
}

machine check_bool(bank: @WidthBank) -> bool8 {
    bank.flag.store(false, NoOrdering);
    let load_relaxed: bool8 = bank.flag.load(NoOrdering);
    bank.flag.store(true, Publish);
    let load_receive: bool8 = bank.flag.load(Receive);
    bank.flag.store(false, GlobalOrder);
    let load_global: bool8 = bank.flag.load(GlobalOrder);

    let swap_relaxed: bool8 = bank.flag.swap(true, NoOrdering);
    let swap_receive: bool8 = bank.flag.swap(false, Receive);
    let swap_publish: bool8 = bank.flag.swap(true, Publish);
    let swap_acqrel: bool8 = bank.flag.swap(false, ReceivePublish);
    let swap_global: bool8 = bank.flag.swap(true, GlobalOrder);

    let cas_hit: bool8 = match bank.flag.compare_exchange(true, false, GlobalOrder, GlobalOrder) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let cas_miss_observed: bool8 = match bank.flag.compare_exchange(true, true, ReceivePublish, Receive) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> !observed,
    };
    let cas_once_hit: bool8 = match bank.flag.compare_exchange_once(false, true, Publish, NoOrdering) {
        |layout|::AtomicCompareExchangeOnceOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOnceOutcome::Mismatched { observed } -> false,
        |layout|::AtomicCompareExchangeOnceOutcome::Uncommitted { observed } -> !observed,
    };

    !load_relaxed
        && load_receive
        && !load_global
        && !swap_relaxed
        && swap_receive
        && !swap_publish
        && swap_acqrel
        && !swap_global
        && cas_hit
        && cas_miss_observed
        && cas_once_hit
}

machine check_u8(bank: @WidthBank) -> bool8 {
    // Test wrapping boundary 255 -> 0 -> 255 and all bitwise RMW ops.
    bank.byte_cell.store(254u8, Publish);
    let prev_add: u8 = bank.byte_cell.fetch_add(3u8, ReceivePublish); // 254 -> 1
    let prev_sub: u8 = bank.byte_cell.fetch_sub(2u8, Receive);        // 1 -> 255
    let prev_and: u8 = bank.byte_cell.fetch_and(0xA5u8, NoOrdering);  // 255 -> 0xA5
    let prev_or: u8 = bank.byte_cell.fetch_or(0x50u8, Publish);       // 0xA5 -> 0xF5
    let prev_xor: u8 = bank.byte_cell.fetch_xor(0xFFu8, GlobalOrder); // 0xF5 -> 0x0A
    let prev_swap: u8 = bank.byte_cell.swap(0x3Cu8, ReceivePublish);  // 0x0A -> 0x3C

    let cas_miss_ok: bool8 = match bank.byte_cell.compare_exchange(0x00u8, 0x77u8, Receive, NoOrdering) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> false,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> observed == 0x3Cu8,
    };
    let cas_hit_ok: bool8 = match bank.byte_cell.compare_exchange(0x3Cu8, 0x81u8, GlobalOrder, Receive) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let final_value: u8 = bank.byte_cell.load(GlobalOrder);

    prev_add == 254u8
        && prev_sub == 1u8
        && prev_and == 255u8
        && prev_or == 0xA5u8
        && prev_xor == 0xF5u8
        && prev_swap == 0x0Au8
        && cas_miss_ok
        && cas_hit_ok
        && final_value == 0x81u8
}

machine check_u32(bank: @WidthBank) -> bool8 {
    // Exercise high-bit 0x8000_0000 and full 32-bit wraparound.
    bank.word_cell.store(0xFFFF_FFFEu32, GlobalOrder);
    let prev_add: u32 = bank.word_cell.fetch_add(5u32, GlobalOrder);         // -> 3
    let prev_sub: u32 = bank.word_cell.fetch_sub(4u32, ReceivePublish);      // -> 0xFFFF_FFFF
    let prev_and: u32 = bank.word_cell.fetch_and(0x8000_00F0u32, Receive);   // -> 0x8000_00F0
    let prev_or: u32 = bank.word_cell.fetch_or(0x0F00_000Fu32, Publish);     // -> 0x8F00_00FF
    let prev_xor: u32 = bank.word_cell.fetch_xor(0x8000_00FFu32, NoOrdering);// -> 0x0F00_0000
    let prev_swap: u32 = bank.word_cell.swap(0xDEAD_BEEFu32, GlobalOrder);

    let cas_miss_ok: bool8 = match bank.word_cell.compare_exchange(0x1234_5678u32, 0u32, NoOrdering, NoOrdering) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> false,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> observed == 0xDEAD_BEEFu32,
    };
    let cas_hit_ok: bool8 = match bank.word_cell.compare_exchange(0xDEAD_BEEFu32, 0xCAFE_BABEu32, ReceivePublish, Receive) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let final_value: u32 = bank.word_cell.load(Receive);

    prev_add == 0xFFFF_FFFEu32
        && prev_sub == 3u32
        && prev_and == 0xFFFF_FFFFu32
        && prev_or == 0x8000_00F0u32
        && prev_xor == 0x8F00_00FFu32
        && prev_swap == 0x0F00_0000u32
        && cas_miss_ok
        && cas_hit_ok
        && final_value == 0xCAFE_BABEu32
}

machine check_u64(bank: @WidthBank) -> bool8 {
    bank.wide_cell.store(0xFFFF_FFFF_FFFF_FFFAu64, Publish);
    let prev_add: u64 = bank.wide_cell.fetch_add(10u64, GlobalOrder);                    // -> 4
    let prev_sub: u64 = bank.wide_cell.fetch_sub(6u64, ReceivePublish);                  // -> 0xFFFF_FFFF_FFFF_FFFE
    let prev_and: u64 = bank.wide_cell.fetch_and(0xF0F0_0F0F_AAAA_5555u64, NoOrdering);  // -> 0xF0F0_0F0F_AAAA_5554
    let prev_or: u64 = bank.wide_cell.fetch_or(0x0000_0000_0000_0001u64, Publish);       // -> 0xF0F0_0F0F_AAAA_5555
    let prev_xor: u64 = bank.wide_cell.fetch_xor(0xF0F0_0F0F_0000_0000u64, Receive);     // -> 0x0000_0000_AAAA_5555
    let prev_swap: u64 = bank.wide_cell.swap(0x0123_4567_89AB_CDEFu64, ReceivePublish);

    let cas_miss_ok: bool8 = match bank.wide_cell.compare_exchange(0u64, 1u64, Publish, NoOrdering) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> false,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> observed == 0x0123_4567_89AB_CDEFu64,
    };
    let cas_hit_ok: bool8 = match bank.wide_cell.compare_exchange(0x0123_4567_89AB_CDEFu64, 0xFEDC_BA98_7654_3210u64, GlobalOrder, GlobalOrder) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let final_value: u64 = bank.wide_cell.load(GlobalOrder);

    prev_add == 0xFFFF_FFFF_FFFF_FFFAu64
        && prev_sub == 4u64
        && prev_and == 0xFFFF_FFFF_FFFF_FFFEu64
        && prev_or == 0xF0F0_0F0F_AAAA_5554u64
        && prev_xor == 0xF0F0_0F0F_AAAA_5555u64
        && prev_swap == 0x0000_0000_AAAA_5555u64
        && cas_miss_ok
        && cas_hit_ok
        && final_value == 0xFEDC_BA98_7654_3210u64
}

machine check_signed_and_u16(bank: @WidthBank) -> bool8 {
    bank.short_cell.store(65530u16, NoOrdering);
    let u16_prev: u16 = bank.short_cell.fetch_add(12u16, ReceivePublish); // -> 6
    let u16_now: u16 = bank.short_cell.load(Receive);

    bank.signed_byte.store(120i8, Publish);
    let i8_prev: i8 = bank.signed_byte.fetch_add(16i8, ReceivePublish); // 120 + 16 = -120
    let i8_now: i8 = bank.signed_byte.load(Receive);

    bank.signed_short.store(-32760i16, Publish);
    let i16_prev: i16 = bank.signed_short.fetch_sub(16i16, GlobalOrder); // -32760 - 16 = 32760
    let i16_now: i16 = bank.signed_short.load(GlobalOrder);

    bank.signed_word.store(-50i32, NoOrdering);
    let i32_prev: i32 = bank.signed_word.fetch_add(125i32, ReceivePublish); // -> 75
    let i32_now: i32 = bank.signed_word.load(Receive);

    bank.signed_wide.store(-1000000i64, Publish);
    let i64_prev: i64 = bank.signed_wide.fetch_sub(-250000i64, GlobalOrder); // -> -750000
    let i64_now: i64 = bank.signed_wide.load(GlobalOrder);

    u16_prev == 65530u16 && u16_now == 6u16
        && i8_prev == 120i8 && i8_now == -120i8
        && i16_prev == -32760i16 && i16_now == 32760i16
        && i32_prev == -50i32 && i32_now == 75i32
        && i64_prev == -1000000i64 && i64_now == -750000i64
}

public machine main() crashes? Trap {
    mutable bank: WidthBank;
    let bool_ok: bool8 = check_bool(@bank);
    let u8_ok: bool8 = check_u8(@bank);
    let u32_ok: bool8 = check_u32(@bank);
    let u64_ok: bool8 = check_u64(@bank);
    let signed_ok: bool8 = check_signed_and_u16(@bank);

    transition bool_ok && u8_ok && u32_ok && u64_ok && signed_ok {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    verify_psi_native_validators_and_cross_targets(
        "width-matrix",
        &hosted_build_plan("atomic_width_matrix"),
        main_source,
        ALL_HOSTED_TARGETS,
    );
}

#[test]
fn cas_retry_loops_torture_agrees_in_psi_native_and_validators() {
    let main_source = r#"use {omega}/language/core/memory/layout.omg;

data LockFreeState {
    byte_acc: AtomicU8;
    word_acc: AtomicU32;
    wide_max: AtomicU64;
    protected_sum: AtomicU64;
}

// CAS retry loop starting from a deliberately stale guess so every step
// exercises `Mismatched { observed }` before converging via `Exchanged`.
machine cas_step_u8(cell: @AtomicU8, stale_guess: u8, delta: u8, retries_left: u32) -> u8
terminates by retries_left {
    let target: u8 = stale_guess +% delta;
    transition retries_left == 0u32 {
        true -> cell.load(Receive),
        false -> attempt(cell, stale_guess, target, delta, retries_left)
    }

    machine attempt(cell: @AtomicU8, expected: u8, desired: u8, delta: u8, retries_left: u32) -> u8
    requires retries_left > 0u32 {
        let selected_branch: |layout|::AtomicCompareExchangeOutcome = cell.compare_exchange(expected, desired, ReceivePublish, Receive);
        transition selected_branch {
            |layout|::AtomicCompareExchangeOutcome::Exchanged -> desired,
            |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } ->
                cas_step_u8(cell, observed, delta, retries_left - 1u32),
        }
    }
}

// `compare_exchange_once` retry loop exercising all three outcome variants.
machine cas_once_toggle_u32(cell: @AtomicU32, guess: u32, mask: u32, retries_left: u32) -> u32
terminates by retries_left {
    transition retries_left == 0u32 {
        true -> cell.load(Receive),
        false -> attempt_once(cell, guess, guess ^ mask, mask, retries_left)
    }

    machine attempt_once(cell: @AtomicU32, expected: u32, desired: u32, mask: u32, retries_left: u32) -> u32
    requires retries_left > 0u32 {
        let selected_branch: |layout|::AtomicCompareExchangeOnceOutcome = cell.compare_exchange_once(expected, desired, GlobalOrder, Receive);
        transition selected_branch {
            |layout|::AtomicCompareExchangeOnceOutcome::Exchanged -> desired,
            |layout|::AtomicCompareExchangeOnceOutcome::Mismatched { observed } ->
                cas_once_toggle_u32(cell, observed, mask, retries_left - 1u32),
            |layout|::AtomicCompareExchangeOnceOutcome::Uncommitted { observed } ->
                cas_once_toggle_u32(cell, observed, mask, retries_left - 1u32),
        }
    }
}

// Atomic maximum update via CAS retry loop.
machine atomic_max_u64(cell: @AtomicU64, candidate: u64, retries_left: u64) -> u64
terminates by retries_left {
    let current: u64 = cell.load(Receive);
    transition current >= candidate || retries_left == 0u64 {
        true -> current,
        false -> try_raise(cell, current, candidate, retries_left)
    }

    machine try_raise(cell: @AtomicU64, expected: u64, candidate: u64, retries_left: u64) -> u64
    requires retries_left > 0u64 {
        let selected_branch: |layout|::AtomicCompareExchangeOutcome = cell.compare_exchange(expected, candidate, ReceivePublish, Receive);
        transition selected_branch {
            |layout|::AtomicCompareExchangeOutcome::Exchanged -> candidate,
            |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } ->
                atomic_max_u64(cell, candidate, retries_left - 1u64),
        }
    }
}

machine run_cas_torture(state: @LockFreeState, step: u64, remaining: u64) -> bool8
terminates by remaining {
    transition remaining == 0u64 {
        true -> true,
        false -> body(state, step, remaining)
    }

    machine body(state: @LockFreeState, step: u64, remaining: u64) -> bool8
    requires remaining > 0u64 {
        // Deliberately pass a stale guess (step as u8 ^ 0x55) to force CAS mismatch retry.
        let stale_byte: u8 = ((step & 255u64) as u8) ^ 0x55u8;
        _ = cas_step_u8(@state.byte_acc, stale_byte, 3u8, 4u32);

        let stale_word: u32 = ((step & 0xFFFFu64) as u32) ^ 0xA5A5u32;
        let bit_mask: u32 = 1u32 << ((step & 15u64) as u32);
        _ = cas_once_toggle_u32(@state.word_acc, stale_word, bit_mask, 4u32);

        // Deterministic pseudo-random candidate sequence for atomic max.
        let candidate: u64 = ((step *% 2654435761u64) ^ 0x1357_9BDFu64) & 0xFFFF_FFFFu64;
        _ = atomic_max_u64(@state.wide_max, candidate, 4u64);

        _ = state.protected_sum.fetch_add(step +% 1u64, ReceivePublish);
        run_cas_torture(state, step +% 1u64, remaining - 1u64)
    }
}

public machine main() crashes? Trap {
    mutable state: LockFreeState;
    state.byte_acc.store(0u8, Publish);
    state.word_acc.store(0u32, Publish);
    state.wide_max.store(0u64, Publish);
    state.protected_sum.store(44u64, Publish);

    // 128-iteration CAS retry torture across u8, u32 (compare_exchange_once), and u64.
    let completed: bool8 = run_cas_torture(@state, 0u64, 128u64);

    // - byte_acc: 128 * 3 = 384 mod 256 = 128
    // - word_acc: each of the 16 low bits toggled 8 times (even) -> 0
    // - protected_sum: 44 + sum(1..=128) = 44 + 8256 = 8300
    let final_byte: u8 = state.byte_acc.load(GlobalOrder);
    let final_word: u32 = state.word_acc.load(GlobalOrder);
    let final_max: u64 = state.wide_max.load(GlobalOrder);
    let final_sum: u64 = state.protected_sum.load(GlobalOrder);

    transition completed
        && final_byte == 128u8
        && final_word == 0u32
        && final_max > 0xF000_0000u64
        && final_sum == 8300u64 {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    verify_psi_native_validators_and_cross_targets(
        "cas-retry",
        &hosted_build_plan("cas_retry_torture"),
        main_source,
        ALL_HOSTED_TARGETS,
    );
}

#[test]
fn spinlock_and_bit_lock_reacquisition_agree_in_psi_native_and_validators() {
    let main_source = r#"use {omega}/language/core/memory/layout.omg;

data SpinLock {
    held: AtomicU32;
}

data BitLock {
    word: AtomicU32;
}

machine acquire_spin(lock: @SpinLock) terminates? {
    let attempt: |layout|::AtomicCompareExchangeOutcome<u32> =
        lock.held.compare_exchange(0u32, 1u32, ReceivePublish, Receive);
    transition attempt {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> done(),
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> acquire_spin(lock)
    }
    machine done() {}
}

machine acquire_bit_lock(lock: @BitLock) terminates? {
    let prior: u32 = lock.word.fetch_or(4u32, ReceivePublish);
    transition (prior & 4u32) == 0u32 {
        true -> done(),
        _ -> acquire_bit_lock(lock)
    }
    machine done() {}
}

public machine main() terminates? crashes? Trap {
    mutable bits: BitLock;
    // Pre-populate independent status bit 1 on bit_lock to verify bit 2 lock preserves it.
    bits.word.store(2u32, Publish);
    acquire_bit_lock(@bits);
    let _released_bit: u32 = bits.word.fetch_and(4294967291u32, ReceivePublish);
    acquire_bit_lock(@bits);
    let _released_bit2: u32 = bits.word.fetch_and(4294967291u32, ReceivePublish);
    let final_lock: u32 = bits.word.load(GlobalOrder);

    mutable spin: SpinLock;
    spin.held.store(0u32, Publish);
    acquire_spin(@spin);
    spin.held.store(0u32, Publish);
    acquire_spin(@spin);
    spin.held.store(0u32, Publish);
    let final_spin: u32 = spin.held.load(GlobalOrder);

    transition final_spin == 0u32 && final_lock == 2u32 {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    verify_psi_native_validators_and_cross_targets(
        "spin-bit-lock",
        &hosted_build_plan("spin_bit_lock_torture"),
        main_source,
        ALL_HOSTED_TARGETS,
    );
}

#[test]
fn lock_free_spsc_ring_buffer_producer_consumer_agrees_in_psi_native_and_validators() {
    let main_source = r#"// 16-slot power-of-two lock-free SPSC ring buffer with release/acquire head/tail
// indices, full/empty backpressure, runtime-indexed atomic slots, and wraparound.
data SpscRing {
    head: AtomicU64;
    tail: AtomicU64;
    slots: [AtomicU64; 16];
    producer_phase: AtomicU8;
    consumer_phase: AtomicU8;
}

data PopResult {
    has_value: bool8;
    value: u64;
}

machine ring_push(ring: @SpscRing, item: u64) -> bool8 {
    let tail: u64 = ring.tail.load(NoOrdering);
    let head: u64 = ring.head.load(Receive);
    transition (tail -% head) >= 16u64 {
        true -> false,
        false -> commit_push(ring, tail, item)
    }

    machine commit_push(ring: @SpscRing, tail: u64, item: u64) -> bool8 {
        let slot_index: u64 = tail & 15u64;
        ring.slots[slot_index].store(item, NoOrdering);
        ring.tail.store(tail +% 1u64, Publish);
        true
    }
}

machine ring_pop(ring: @SpscRing) -> PopResult {
    let head: u64 = ring.head.load(NoOrdering);
    let tail: u64 = ring.tail.load(Receive);
    transition head == tail {
        true -> PopResult { has_value: false, value: 0u64 },
        false -> commit_pop(ring, head)
    }

    machine commit_pop(ring: @SpscRing, head: u64) -> PopResult {
        let slot_index: u64 = head & 15u64;
        let value: u64 = ring.slots[slot_index].load(NoOrdering);
        ring.head.store(head +% 1u64, Publish);
        PopResult { has_value: true, value: value }
    }
}

machine push_burst(ring: @SpscRing, next_item: u64, count: u64) -> u64
terminates by count {
    transition count == 0u64 {
        true -> next_item,
        false -> push_one(ring, next_item, count)
    }

    machine push_one(ring: @SpscRing, next_item: u64, count: u64) -> u64
    requires count > 0u64 {
        let encoded: u64 = (next_item *% 1315423911u64) ^ 0xA5A5_5A5Au64;
        let pushed: bool8 = ring_push(ring, encoded);
        transition pushed {
            true -> push_burst(ring, next_item +% 1u64, count - 1u64),
            false -> 0xFFFF_FFFF_FFFF_FFFFu64
        }
    }
}

machine pop_and_verify_burst(ring: @SpscRing, expected_item: u64, count: u64, checksum: u64) -> u64
terminates by count {
    transition count == 0u64 {
        true -> checksum,
        false -> pop_one(ring, expected_item, count, checksum)
    }

    machine pop_one(ring: @SpscRing, expected_item: u64, count: u64, checksum: u64) -> u64
    requires count > 0u64 {
        let popped: PopResult = ring_pop(ring);
        let expected_encoded: u64 = (expected_item *% 1315423911u64) ^ 0xA5A5_5A5Au64;
        transition popped.has_value && popped.value == expected_encoded {
            true -> pop_and_verify_burst(
                ring,
                expected_item +% 1u64,
                count - 1u64,
                checksum ^ (popped.value +% expected_item)
            ),
            false -> 0u64
        }
    }
}

// Run 512 items (32 full ring wraparounds) with varying burst sizes (1..=16).
machine run_spsc_rounds(ring: @SpscRing, produced: u64, consumed: u64, round: u64, remaining: u64, checksum: u64) -> bool8
terminates by remaining {
    transition remaining == 0u64 {
        true -> produced == 512u64 && consumed == 512u64 && checksum != 0u64,
        false -> step_round(ring, produced, consumed, round, remaining, checksum)
    }

    machine step_round(ring: @SpscRing, produced: u64, consumed: u64, round: u64, remaining: u64, checksum: u64) -> bool8
    requires remaining > 0u64 {
        let raw_burst: u64 = ((round *% 5u64) & 15u64) +% 1u64;
        let burst: u64 = pick_min(raw_burst, remaining);

        _ = ring.producer_phase.fetch_add(1u8, Publish);
        let next_produced: u64 = push_burst(ring, produced, burst);
        let next_checksum: u64 = pop_and_verify_burst(ring, consumed, burst, checksum);
        _ = ring.consumer_phase.fetch_add(1u8, ReceivePublish);

        transition next_produced == (produced +% burst) && next_checksum != 0u64 {
            true -> run_spsc_rounds(ring, next_produced, consumed +% burst, round +% 1u64, remaining - burst, next_checksum),
            false -> false
        }
    }

    machine pick_min(left: u64, right: u64) -> u64
    requires left > 0u64, right > 0u64
    ensures result > 0u64, result <= right {
        transition left < right {
            true -> left,
            false -> right
        }
    }
}

public machine main() crashes? Trap {
    mutable ring: SpscRing;
    ring.head.store(0u64, Publish);
    ring.tail.store(0u64, Publish);
    ring.producer_phase.store(0u8, Publish);
    ring.consumer_phase.store(0u8, Publish);

    // 1. Empty-ring pop must return has_value == false.
    let empty_pop: PopResult = ring_pop(@ring);
    let empty_ok: bool8 = !empty_pop.has_value;

    // 2. Fill all 16 slots, verify 17th push is rejected (full-buffer backpressure), then drain.
    let filled_count: u64 = push_burst(@ring, 0u64, 16u64);
    let overflow_rejected: bool8 = !ring_push(@ring, 0xBADu64);
    let drained_checksum: u64 = pop_and_verify_burst(@ring, 0u64, 16u64, 0x1234_5678u64);
    let backpressure_ok: bool8 = filled_count == 16u64 && overflow_rejected && drained_checksum != 0u64;

    // Reset indices and run 512-item wraparound stress.
    ring.head.store(0u64, GlobalOrder);
    ring.tail.store(0u64, GlobalOrder);
    let rounds_ok: bool8 = run_spsc_rounds(@ring, 0u64, 0u64, 0u64, 512u64, 0x9E37_79B9_7F4A_7C15u64);
    let phases_match: bool8 = ring.producer_phase.load(GlobalOrder) == ring.consumer_phase.load(GlobalOrder);
    let ring_empty_at_end: bool8 = ring.head.load(GlobalOrder) == 512u64 && ring.tail.load(GlobalOrder) == 512u64;

    transition empty_ok && backpressure_ok && rounds_ok && phases_match && ring_empty_at_end {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    verify_psi_native_validators_and_cross_targets(
        "spsc-ring",
        &hosted_build_plan("spsc_ring_stress"),
        main_source,
        ALL_HOSTED_TARGETS,
    );
}

#[test]
fn shared_atomic_arrays_and_mixed_records_agree_in_psi_native_and_validators() {
    let main_source = r#"data SharedRegistry {
    immutable_tag: u64;
    counters_u8: [AtomicU8; 8];
    counters_u32: [AtomicU32; 8];
    counters_u64: [AtomicU64; 8];
    flags: [AtomicBool; 8];
}

// Mutates only atomic array elements through an immutable shared reference `@SharedRegistry`.
machine update_striped(registry: @SharedRegistry, index: u64, limit: u64) -> u64
terminates? {
    transition index >= limit {
        true -> registry.immutable_tag,
        false -> step(registry, index, limit)
    }

    machine step(registry: @SharedRegistry, index: u64, limit: u64) -> u64
    terminates? {
        let slot: u64 = index & 7u64;
        _ = registry.counters_u8[slot].fetch_add(1u8, ReceivePublish);
        _ = registry.counters_u32[slot].fetch_add((slot +% 1u64) as u32, ReceivePublish);
        _ = registry.counters_u64[slot].fetch_add(index +% 1u64, GlobalOrder);
        _ = registry.flags[slot].swap((index & 1u64) == 0u64, Publish);
        update_striped(registry, index +% 1u64, limit)
    }
}

machine sum_u64_stripes(registry: @SharedRegistry, slot: u64, acc: u64) -> u64
terminates? {
    transition slot >= 8u64 {
        true -> acc,
        false -> sum_u64_stripes_advance(registry, slot, acc)
    }

    machine sum_u64_stripes_advance(registry: @SharedRegistry, slot: u64, acc: u64) -> u64
terminates?
        requires slot < 8u64 { sum_u64_stripes(registry, slot +% 1u64, acc +% registry.counters_u64[slot].load(GlobalOrder)) }
}

public machine main() terminates? crashes? Trap {
    mutable registry: SharedRegistry;
    registry.immutable_tag = 0x5150_C0DEu64;
    let tag: u64 = update_striped(@registry, 0u64, 64u64);
    let total_u64: u64 = sum_u64_stripes(@registry, 0u64, 0u64);
    // 64 iterations over 8 stripes: each u8 stripe incremented 8 times; total_u64 = sum(1..=64) = 2080.
    let stripe0_u8: u8 = registry.counters_u8[0u64].load(Receive);
    let stripe7_u32: u32 = registry.counters_u32[7u64].load(Receive); // 8 * 8 = 64
    let flag0: bool8 = registry.flags[0u64].load(Receive); // last touched at index 56 (even) -> true
    let flag1: bool8 = registry.flags[1u64].load(Receive); // last touched at index 57 (odd) -> false

    transition tag == 0x5150_C0DEu64
        && total_u64 == 2080u64
        && stripe0_u8 == 8u8
        && stripe7_u32 == 64u32
        && flag0
        && !flag1 {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    verify_psi_native_validators_and_cross_targets(
        "shared-arrays",
        &hosted_build_plan("shared_atomic_arrays"),
        main_source,
        ALL_HOSTED_TARGETS,
    );
}

#[test]
fn atomic_bool_without_u8_passes_every_validator_and_agrees_in_psi_and_native() {
    // Regression test: `AtomicBool` uses a synthetic `u8` storage carrier even when
    // the module never mentions `u8`. `TargetOperationCorrespondence` must accept it.
    let main_source = r#"use {omega}/language/core/memory/layout.omg;

data BoolChannel {
    payload_u64: AtomicU64;
    payload_u32: AtomicU32;
    ready: AtomicBool;
}

machine publish_message(channel: @BoolChannel, wide_value: u64, word_value: u32) {
    channel.payload_u64.store(wide_value, NoOrdering);
    channel.payload_u32.store(word_value, NoOrdering);
    channel.ready.store(true, Publish);
}

machine receive_message(channel: @BoolChannel, expected_wide: u64, expected_word: u32) -> bool8 {
    let seen: bool8 = channel.ready.load(Receive);
    let observed_wide: u64 = channel.payload_u64.load(NoOrdering);
    let observed_word: u32 = channel.payload_u32.load(NoOrdering);
    let cleared: bool8 = match channel.ready.compare_exchange(true, false, ReceivePublish, Receive) {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    seen && cleared && observed_wide == expected_wide && observed_word == expected_word
}

public machine main() crashes? Trap {
    mutable channel: BoolChannel;
    channel.ready.store(false, NoOrdering);
    publish_message(@channel, 0x1234_5678_9ABC_DEF0u64, 0xCAFE_BABEu32);
    let first_ok: bool8 = receive_message(@channel, 0x1234_5678_9ABC_DEF0u64, 0xCAFE_BABEu32);

    publish_message(@channel, 0x0FED_CBA9_8765_4321u64, 0xDEAD_BEEFu32);
    let second_ok: bool8 = receive_message(@channel, 0x0FED_CBA9_8765_4321u64, 0xDEAD_BEEFu32);

    transition first_ok && second_ok {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    verify_psi_native_validators_and_cross_targets(
        "atomic-bool-no-u8",
        &hosted_build_plan("atomic_bool_no_u8"),
        main_source,
        ALL_HOSTED_TARGETS,
    );
}

#[test]
fn portable_fences_run_in_psi_and_respect_synchronization_publication_admission() {
    // Lean `synchronization.rs` admits `Fence` (tag 76) for checked in-memory Psi
    // execution (`omega run`), while strictly refusing tag 76 on portable Psi publication.
    let main_source = r#"use {omega}/language/core/concurrency/atomic.omg;
use {omega}/language/core/concurrency/fence_ordering.omg;

data FenceChannel {
    payload_u64: AtomicU64;
    ready: AtomicBool;
}

machine publish_fenced(channel: @FenceChannel, value: u64) {
    channel.payload_u64.store(value, NoOrdering);
    |atomic|::fence(|fence_ordering|::FenceOrdering::Publish);
    channel.ready.store(true, NoOrdering);
}

machine receive_fenced(channel: @FenceChannel, expected: u64) -> bool8 {
    let seen: bool8 = channel.ready.load(NoOrdering);
    |atomic|::fence(|fence_ordering|::FenceOrdering::Receive);
    let observed: u64 = channel.payload_u64.load(NoOrdering);
    |atomic|::fence(|fence_ordering|::FenceOrdering::ReceivePublish);
    seen && observed == expected
}

public machine main() crashes? Trap {
    mutable channel: FenceChannel;
    channel.ready.store(false, NoOrdering);
    publish_fenced(@channel, 0x1234_5678_9ABC_DEF0u64);
    let ok: bool8 = receive_fenced(@channel, 0x1234_5678_9ABC_DEF0u64);
    transition ok {
        true -> accepted(),
        false -> rejected()
    }
    machine accepted() {}
    machine rejected() crashes? Trap { crash Trap; }
}
"#;

    let scratch = ScratchDir::new("portable-fences");
    let application_directory = scratch.path().join("app");
    fs::create_dir_all(&application_directory).unwrap();
    fs::write(
        application_directory.join("build.omg"),
        hosted_build_plan("portable_fences_stress"),
    )
    .unwrap();
    fs::write(application_directory.join("main.omg"), main_source).unwrap();

    // Native output and in-memory Psi both execute the checked fences.
    verify_psi_native_validators_and_cross_targets(
        "portable-fences",
        &hosted_build_plan("portable_fences_stress"),
        main_source,
        &[],
    );

    // The portable artifact must still refuse the fence opcode.
    let artifact = scratch.path().join("fences.psi");
    let build = omega_command(&application_directory)
        .arg("--emit-psi")
        .arg(&artifact)
        .arg("build.omg")
        .output()
        .expect("build fenced program");
    assert_no_ice("portable-fences (publication admission)", &build);
    let stderr = String::from_utf8_lossy(&build.stderr);
    assert!(
        !build.status.success() && stderr.contains("tag 76") && !artifact.exists(),
        "expected fail-closed synchronization.rs tag 76 refusal on portable publication, got:\nstdout:\n{}\nstderr:\n{stderr}",
        String::from_utf8_lossy(&build.stdout),
    );
}

#[test]
fn boolean_atomic_updates_require_integer_storage() {
    let scratch = ScratchDir::new("boolean-updates");
    let root = scratch.path();
    fs::write(root.join("build.omg"), hosted_build_plan("boolean_updates")).unwrap();
    for method in ["fetch_add", "fetch_sub"] {
        let source = format!(
            "public machine main() {{
                mutable flag: AtomicBool;
                flag.store(false, Publish);
                let _: bool8 = flag.{method}(true, ReceivePublish);
            }}"
        );
        fs::write(root.join("main.omg"), source).unwrap();
        let output = omega_command(root)
            .args(["--check", "build.omg"])
            .output()
            .expect("check Boolean atomic update");
        assert_no_ice(method, &output);
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            !output.status.success()
                && stderr.contains("atomic read-modify-write requires an integer resident"),
            "{method}: {stderr}"
        );
    }
}

#[test]
fn negative_refusal_twins_fail_closed_without_ice() {
    let scratch = ScratchDir::new("negative-twins");
    let application_directory = scratch.path().join("app");
    fs::create_dir_all(&application_directory).unwrap();
    fs::write(
        application_directory.join("build.omg"),
        hosted_build_plan("atomic_negative_twins"),
    )
    .unwrap();

    let cases: &[(&str, &str)] = &[
        // --- Invalid memory orderings ---
        (
            "AtomicU8 load(Publish)",
            r#"public machine main() {
    mutable cell: AtomicU8;
    cell.store(1u8, Publish);
    let _: u8 = cell.load(Publish);
}"#,
        ),
        (
            "AtomicU32 load(ReceivePublish)",
            r#"public machine main() {
    mutable cell: AtomicU32;
    cell.store(1u32, Publish);
    let _: u32 = cell.load(ReceivePublish);
}"#,
        ),
        (
            "AtomicU64 load(Publish)",
            r#"public machine main() {
    mutable cell: AtomicU64;
    cell.store(1u64, Publish);
    let _: u64 = cell.load(Publish);
}"#,
        ),
        (
            "AtomicBool load(ReceivePublish)",
            r#"public machine main() {
    mutable cell: AtomicBool;
    cell.store(true, Publish);
    let _: bool8 = cell.load(ReceivePublish);
}"#,
        ),
        (
            "AtomicU8 store(Receive)",
            r#"public machine main() {
    mutable cell: AtomicU8;
    cell.store(1u8, Receive);
}"#,
        ),
        (
            "AtomicU32 store(ReceivePublish)",
            r#"public machine main() {
    mutable cell: AtomicU32;
    cell.store(1u32, ReceivePublish);
}"#,
        ),
        (
            "AtomicU64 store(Receive)",
            r#"public machine main() {
    mutable cell: AtomicU64;
    cell.store(1u64, Receive);
}"#,
        ),
        (
            "AtomicBool store(ReceivePublish)",
            r#"public machine main() {
    mutable cell: AtomicBool;
    cell.store(true, ReceivePublish);
}"#,
        ),
        (
            "AtomicU32 compare_exchange illegal failure ordering Publish",
            r#"use {omega}/language/core/memory/layout.omg;
public machine main() {
    mutable cell: AtomicU32;
    cell.store(1u32, Publish);
    let _: |layout|::AtomicCompareExchangeOutcome<u32> =
        cell.compare_exchange(1u32, 2u32, GlobalOrder, Publish);
}"#,
        ),
        (
            "AtomicU64 compare_exchange illegal failure ordering ReceivePublish",
            r#"use {omega}/language/core/memory/layout.omg;
public machine main() {
    mutable cell: AtomicU64;
    cell.store(1u64, Publish);
    let _: |layout|::AtomicCompareExchangeOutcome<u64> =
        cell.compare_exchange(1u64, 2u64, GlobalOrder, ReceivePublish);
}"#,
        ),
        (
            "AtomicU32 compare_exchange failure stronger than success (NoOrdering, Receive)",
            r#"use {omega}/language/core/memory/layout.omg;
public machine main() {
    mutable cell: AtomicU32;
    cell.store(1u32, Publish);
    let _: |layout|::AtomicCompareExchangeOutcome<u32> =
        cell.compare_exchange(1u32, 2u32, NoOrdering, Receive);
}"#,
        ),
        (
            "AtomicU64 compare_exchange failure stronger than success (Publish, GlobalOrder)",
            r#"use {omega}/language/core/memory/layout.omg;
public machine main() {
    mutable cell: AtomicU64;
    cell.store(1u64, Publish);
    let _: |layout|::AtomicCompareExchangeOutcome<u64> =
        cell.compare_exchange(1u64, 2u64, Publish, GlobalOrder);
}"#,
        ),
        (
            "AtomicU32 compare_exchange_once illegal failure ordering Publish",
            r#"use {omega}/language/core/memory/layout.omg;
public machine main() {
    mutable cell: AtomicU32;
    cell.store(1u32, Publish);
    let _: |layout|::AtomicCompareExchangeOnceOutcome<u32> =
        cell.compare_exchange_once(1u32, 2u32, ReceivePublish, Publish);
}"#,
        ),
        (
            "AtomicBool arithmetic fetch_add refused",
            r#"public machine main() {
    mutable flag: AtomicBool;
    flag.store(false, Publish);
    let _: bool8 = flag.fetch_add(true, ReceivePublish);
}"#,
        ),
        (
            "AtomicBool arithmetic fetch_sub refused",
            r#"public machine main() {
    mutable flag: AtomicBool;
    flag.store(true, Publish);
    let _: bool8 = flag.fetch_sub(true, ReceivePublish);
}"#,
        ),
        // --- Non-atomic shared mutation ---
        (
            "non-atomic field mutation through immutable shared reference",
            r#"data SharedRecord {
    plain_counter: u64;
}
machine mutate_shared(record: @SharedRecord) {
    record.plain_counter = 42u64;
}
public machine main() {
    mutable record: SharedRecord;
    record.plain_counter = 1u64;
    mutate_shared(@record);
}"#,
        ),
        (
            "atomic RMW method on non-atomic u32 field",
            r#"data PlainCell {
    value: u32;
}
public machine main() {
    mutable cell: PlainCell;
    cell.value = 1u32;
    let _: u32 = cell.value.fetch_add(1u32, ReceivePublish);
}"#,
        ),
        (
            "aliased mutable borrow of same cell",
            r#"machine collide<'a, 'b>(left: @'a mutable u64, right: @'b mutable u64) {
    $left = 1u64;
    $right = 2u64;
}
public machine main() {
    mutable counter: u64 = 0u64;
    collide(@mutable counter, @mutable counter);
}"#,
        ),
        // --- Unauthorized synchronization crossings ---
        (
            "calling blocking sync machine without blocks? marker",
            r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
public machine main() reaches |core_wait|::WaitWake {
    let word: u64 = 0u64;
    let _: |core_wait|::WaitOutcome = |core_wait|::WaitWake::wait(@word, 1u64);
}"#,
        ),
        (
            "calling WaitWake without reaches authority",
            r#"use {omega}/language/core/concurrency/wait_wake.omg as core_wait;
public machine main() blocks? reaches none {
    let word: u64 = 0u64;
    let _: |core_wait|::WaitOutcome = blocks? |core_wait|::WaitWake::wait(@word, 1u64);
}"#,
        ),
    ];

    for (label, source) in cases {
        fs::write(application_directory.join("main.omg"), source).unwrap();
        let output = omega_command(&application_directory)
            .args(["--check", "build.omg"])
            .output()
            .expect("run omega build --check");
        assert_no_ice(label, &output);
        assert!(
            !output.status.success(),
            "negative twin `{label}` unexpectedly succeeded!\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
    }
}

#[test]
fn linear_lock_refusals_identify_the_failed_obligation() {
    let source = include_str!("../../fixtures/synchronization/positive/linear_waits/main.omg");
    let build = include_str!("../../fixtures/synchronization/positive/linear_waits/hosted.omg");
    let directory = ScratchDir::new("guard-refusals");
    let root = directory.path();
    fs::write(root.join("build.omg"), build).unwrap();
    for (program, reason) in [
        (
            source.replace("@first, @second", "@first, @first"),
            "deadlock",
        ),
        (
            source.replace("|synchronization|::release::<u64>(move outer);", ""),
            "component disposition needs an established active case",
        ),
    ] {
        fs::write(root.join("main.omg"), program).unwrap();
        let output = omega_command(root)
            .args(["--check", "build.omg"])
            .output()
            .unwrap();
        assert_no_ice(reason, &output);
        let report = format!(
            "{}{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(
            !output.status.success() && report.contains(reason),
            "{reason}: {report}"
        );
    }
}
