// End-to-end tests verifying all nine builtin atomic cell types, portable
// fences across cooperative fixed activations, cross-target builds, and
// negative memory-ordering checks against `wiki/spec/language/concurrency.md`.

#[path = "../../support/program.rs"]
mod program;

use std::path::Path;
use std::process::{Command, Stdio};

fn omega_command(directory: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_omega"));
    command
        .current_dir(directory)
        .env(
            "OMEGA_LIBRARY_ROOT",
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../..")
                .join("source/library"),
        )
        .stdin(Stdio::null());
    command
}

#[test]
fn all_builtin_atomic_types_and_fences_agree_in_psi_and_native() {
    let application_build = r#"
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
    let application_main = r#"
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
    let seen: bool8 = r.cells.published.load(NoOrdering);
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
    let b0: bool8 = c.b.swap(true, ReceivePublish);
    let b_cas: |layout|::AtomicCompareExchangeOutcome<bool8> =
        c.b.compare_exchange(true, false, GlobalOrder, Receive);
    let b_cas_ok: bool8 = match b_cas {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let b_once: |layout|::AtomicCompareExchangeOnceOutcome<bool8> =
        c.b.compare_exchange_once(false, true, ReceivePublish, Receive);
    let b_once_ok: bool8 = match b_once {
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

    let all_ok: bool8 = !b0 && b_cas_ok && b_once_ok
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

    let directory = program::project::stage(
        "atomic-memory-model",
        &[
            ("build.omg", application_build),
            ("main.omg", application_main),
        ],
    );

    // 1. Psi execution (exit 0)
    let psi_run = omega_command(directory.path())
        .args(["run", "build.omg"])
        .output()
        .unwrap();
    assert!(
        psi_run.status.success(),
        "Psi run failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&psi_run.stdout),
        String::from_utf8_lossy(&psi_run.stderr),
    );

    let warnings = String::from_utf8_lossy(&psi_run.stderr);
    for target in ["fence_producer", "fence_consumer"] {
        assert!(
            !warnings.contains(&format!("unused machine `{target}`")),
            "{warnings}"
        );
    }

    // 2. Native execution on host (exit 0)
    let native = program::project::build_and_run_command(
        omega_command(directory.path()).args(["build", "build.omg"]),
    );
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
        let cross = omega_command(directory.path())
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
    let _: bool8 = b.fetch_add(true, ReceivePublish);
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
    for (label, source) in [
        ("AtomicBool fetch_add", bad_bool_rmw),
        ("AtomicU8 load(Publish)", bad_load_order),
        ("AtomicI16 store(Receive)", bad_store_order),
    ] {
        std::fs::write(directory.path().join("main.omg"), source).unwrap();
        let check = omega_command(directory.path())
            .args(["build", "--check", "build.omg"])
            .output()
            .unwrap();
        assert!(
            !check.status.success(),
            "{label} must be rejected by atomic memory-model checking"
        );
    }
}

// In this fixture the two u64 payloads precede the flag at byte offset 24.
// The flag address may already be live from the preceding release stores.
fn has_ordered_acquire_payload_access(instruction_words: &[u32]) -> bool {
    instruction_words.windows(4).any(|window| {
        let acquire_load = window[2];
        let second_payload_load = window[3];
        if acquire_load & 0xffff_fc00 != 0xc8df_fc00
            || second_payload_load & 0xffff_fc00 != 0xf940_0400
        {
            return false;
        }

        // Accept only ADD Xd, Xn, #24 between the first access and LDAR,
        // and only when it computes the address read by that LDAR.
        let preceding_instruction = window[1];
        let computes_flag_address = preceding_instruction & 0xffff_fc00 == 0x9100_6000
            && preceding_instruction & 0x1f == (acquire_load >> 5) & 0x1f
            && preceding_instruction & 0x3e0 == second_payload_load & 0x3e0;
        let first_payload_access = if computes_flag_address {
            window[0]
        } else {
            preceding_instruction
        };
        // Inlining can forward the preceding payload store into the first read.
        matches!(
            first_payload_access & 0xffff_fc00,
            0xf940_0000 | 0xf900_0000
        ) && first_payload_access & 0x3e0 == second_payload_load & 0x3e0
    })
}

#[test]
fn acquire_pattern_requires_ordered_accesses_to_the_same_payload() {
    let store_first_payload = 0xf900_03e0;
    let compute_flag_address = 0x9100_63e1;
    let acquire_flag = 0xc8df_fc25;
    let load_second_payload = 0xf940_07e4;
    let load_from_different_base = 0xf940_0464;
    let compute_unrelated_address = 0x9100_63e2;

    assert!(has_ordered_acquire_payload_access(&[
        compute_flag_address,
        store_first_payload,
        acquire_flag,
        load_second_payload,
    ]));
    assert!(has_ordered_acquire_payload_access(&[
        store_first_payload,
        compute_flag_address,
        acquire_flag,
        load_second_payload,
    ]));
    assert!(!has_ordered_acquire_payload_access(&[
        store_first_payload,
        load_second_payload,
        compute_flag_address,
        acquire_flag,
    ]));
    assert!(!has_ordered_acquire_payload_access(&[
        store_first_payload,
        compute_flag_address,
        acquire_flag,
        load_from_different_base,
    ]));
    assert!(!has_ordered_acquire_payload_access(&[
        store_first_payload,
        compute_unrelated_address,
        acquire_flag,
        load_second_payload,
    ]));
}

#[test]
fn aarch64_linux_and_macos_emit_ordered_atomic_instructions_without_reordering() {
    let application_build = r#"
use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "arm64_mem_fences" };
    let system: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, system, @allowed[..]);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::entry_start);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::entry_start);
}
"#;

    let application_main = r#"
use {omega}/language/core/process/process_exit.omg;

data SharedState {
    payload_a: u64;
    payload_b: u64;
    flag8: AtomicU8;
    flag16: AtomicU16;
    flag32: AtomicU32;
    flag64: AtomicU64;
    other64: AtomicU64;
}

// Non-atomic loads around Acquire load must not hoist or pair across the barrier.
machine acquire_load_barrier(state: @mutable SharedState) -> u64 {
    let pre: u64 = state.payload_a;
    let acquired: u64 = state.flag64.load(Receive);
    let post: u64 = state.payload_b;
    let relaxed: u64 = state.flag64.load(NoOrdering);
    let reread: u64 = state.payload_a;
    pre ^ acquired ^ post ^ relaxed ^ reread
}

// Non-atomic stores around Release/SeqCst stores must not sink, pair, or be DSE'd.
machine release_store_barrier(state: @mutable SharedState, first: u64, second: u64) {
    state.payload_a = first;
    state.flag64.store(1, Publish);
    state.payload_b = second;
    state.flag64.store(2, GlobalOrder);
    state.payload_a = second;
}

// Duplicate atomic accesses must never be CSE'd, merged, or DCE'd.
machine duplicate_atomics(state: @mutable SharedState) -> u64 {
    _ = state.flag64.load(Receive);
    let first_read: u64 = state.flag64.load(Receive);
    let second_read: u64 = state.flag64.load(Receive);
    state.other64.store(10, Publish);
    state.other64.store(20, GlobalOrder);
    let seq_cst_read: u64 = state.other64.load(GlobalOrder);
    first_read ^ second_read ^ seq_cst_read
}

// All scalar atomic widths and RMW/CAS operations across orderings.
machine all_widths_and_rmw(state: @mutable SharedState) -> u64 {
    state.flag8.store(1, Publish);
    let prev8: u8 = state.flag8.fetch_add(2, ReceivePublish);
    let load8: u8 = state.flag8.load(Receive);

    state.flag16.store(3, Publish);
    let prev16: u16 = state.flag16.swap(4, GlobalOrder);
    let load16: u16 = state.flag16.load(GlobalOrder);

    state.flag32.store(5, NoOrdering);
    let prev32: u32 = state.flag32.fetch_sub(1, Receive);
    _ = state.flag32.compare_exchange(4, 9, ReceivePublish, Receive);

    let prev64: u64 = state.flag64.fetch_xor(7, GlobalOrder);

    transition prev8 == load8 && prev16 == load16 && prev32 == 5 {
        true -> prev64,
        _ -> prev64 ^ 1
    }
}

machine entry_start() terminates? reaches |process_exit|::ProcessExit {
    mutable state: SharedState;
    state.payload_a = 11;
    state.payload_b = 22;
    release_store_barrier(@mutable state, 100, 200);
    let r1: u64 = acquire_load_barrier(@mutable state);
    let r2: u64 = duplicate_atomics(@mutable state);
    let r3: u64 = all_widths_and_rmw(@mutable state);
    let total: u64 = r1 ^ r2 ^ r3;
    transition total > 0 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        _ -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;

    let directory = platform_custody::temporary_directory::TemporaryDirectory::create(
        "omega-arm64-mem-fences",
        false,
    )
    .unwrap();
    std::fs::write(directory.path().join("build.omg"), application_build).unwrap();
    std::fs::write(directory.path().join("main.omg"), application_main).unwrap();

    for target in ["linux_arm64", "macos_arm64"] {
        let build_directory = directory.path().join(target);
        let output = omega_command(directory.path())
            .args([
                "build",
                "--target",
                target,
                "--every-validator",
                "--build-dir",
                build_directory.to_str().unwrap(),
                "build.omg",
            ])
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "build for {target} with --every-validator failed:
stdout: {}
stderr: {}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        );

        let image_bytes = std::fs::read(build_directory.join("arm64_mem_fences")).unwrap();
        let instruction_words: Vec<u32> = image_bytes
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(u32::from_le_bytes)
            .collect();

        let count_instructions = |matches_opcode: fn(u32) -> bool| {
            instruction_words
                .iter()
                .copied()
                .filter(|&instruction_word| matches_opcode(instruction_word))
                .count()
        };

        // Ordered atomic loads (LDARB, LDARH, LDAR X) — never plain LDR.
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0x08df_fc00)
                >= 1,
            "{target}: expected LDARB for AtomicU8 load(Receive)"
        );
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0x48df_fc00)
                >= 1,
            "{target}: expected LDARH for AtomicU16 load(GlobalOrder)"
        );
        // 2 in acquire_load_barrier + 4 in duplicate_atomics (unused + a + b + seq_cst_read).
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0xc8df_fc00)
                >= 6,
            "{target}: expected all 6 64-bit LDAR instructions preserved without CSE/DCE"
        );

        // Ordered atomic stores (STLRB, STLRH, STLR W, STLR X) — never plain STR.
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0x089f_fc00)
                >= 1,
            "{target}: expected STLRB for AtomicU8 store(Publish)"
        );
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0x489f_fc00)
                >= 1,
            "{target}: expected STLRH for AtomicU16 store(Publish)"
        );
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0x889f_fc00)
                >= 1,
            "{target}: expected STLR W for AtomicU32 store(NoOrdering)"
        );
        // 2 in release_store_barrier + 2 in duplicate_atomics.
        assert!(
            count_instructions(|instruction_word| (instruction_word & 0xffff_fc00) == 0xc89f_fc00)
                >= 4,
            "{target}: expected all 4 64-bit STLR instructions preserved without DSE/merging"
        );

        // RMW/CAS exclusive pairs + full DMB barriers (5 RMW/CAS ops => >= 10 DMB SY).
        assert!(
            count_instructions(|instruction_word| instruction_word == 0xd503_3fbf) >= 10,
            "{target}: expected >= 10 DMB SY barriers around RMW/CAS sequences"
        );
        assert!(
            count_instructions(|instruction_word| instruction_word == 0xd503_3f5f) >= 1,
            "{target}: expected CLREX in compare_exchange failure path"
        );

        assert!(
            has_ordered_acquire_payload_access(&instruction_words),
            "{target}: acquire_load_barrier must keep non-atomic LDR [base, #8] strictly after LDAR"
        );

        // Verify release_store_barrier ordering: non-atomic STR [x2] -> ... -> STLR -> non-atomic STR [x2, #8]
        // (no sinking, stp pairing, or DSE across STLR).
        let release_pattern_found = instruction_words.windows(6).any(|window| {
            let stores_first_payload = (window[0] & 0xffff_fc00) == 0xf900_0000;
            let stores_release_flag = (window[3] & 0xffff_fc00) == 0xc89f_fc00;
            let stores_second_payload = (window[4] & 0xffff_fc00) == 0xf900_0400;
            stores_first_payload && stores_release_flag && stores_second_payload
        });
        assert!(
            release_pattern_found,
            "{target}: release_store_barrier must keep non-atomic STR [base] strictly before STLR"
        );
    }
}

#[test]
fn atomic_u128_stdlib_and_direct_cas_enforce_contract() {
    let valid = r#"
use {omega}/language/core/concurrency/atomic_u128.omg as a128;
use {omega}/language/core/memory/layout.omg;

data Box128 { pad: u8; cell: AtomicU128; }

machine main() crashes? Trap {
    mutable b: Box128;
    let first: |layout|::AtomicCompareExchangeOutcome<u128> =
        |a128|::compare_exchange_u128(@b.cell, 0u128, 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128);
    let ok1: bool8 = match first {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> true,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } -> false,
    };
    let second: |layout|::AtomicCompareExchangeOutcome<u128> =
        b.cell.compare_exchange(0u128, 1u128, GlobalOrder, GlobalOrder);
    let ok2: bool8 = match second {
        |layout|::AtomicCompareExchangeOutcome::Exchanged -> false,
        |layout|::AtomicCompareExchangeOutcome::Mismatched { observed } ->
            observed == 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210u128,
    };
    transition ok1 && ok2 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    let (check, check_diagnostics) = program::invoke(valid, &["--check"]);
    assert!(check.status.success(), "{check_diagnostics}");
    let (run, run_diagnostics) = program::invoke(valid, &["run", "--psi-work-budget", "5000"]);
    assert!(run.status.success(), "{run_diagnostics}");

    let illegal_load = r#"
data Box128 { cell: AtomicU128; }
machine main() {
    mutable b: Box128;
    let _: u128 = b.cell.load(GlobalOrder);
}
"#;
    let (load_output, load_diagnostics) = program::invoke(illegal_load, &["--check"]);
    assert_eq!(load_output.status.code(), Some(1), "{load_diagnostics}");
    assert!(
        load_diagnostics.contains("AtomicU128 admits only decisive `compare_exchange`"),
        "{load_diagnostics}"
    );

    let qualified_u128 = r#"
domain u128::Zero requires self == 0u128;
data Box128 { cell: Atomic<u128 in u128::Zero>; }
machine main() { mutable b: Box128; }
"#;
    let (qualification_output, qualification_diagnostics) =
        program::invoke(qualified_u128, &["--check"]);
    assert_eq!(
        qualification_output.status.code(),
        Some(1),
        "{qualification_diagnostics}"
    );
    assert!(
        qualification_diagnostics.contains("Atomic<u128> cannot carry domain qualifications"),
        "{qualification_diagnostics}"
    );
}

#[test]
fn atomic_shorthand_equivalence_and_domain_diagnostics() {
    let valid = r#"
data Cell { generic: Atomic<u32>; shorthand: AtomicU32; }
machine take_shorthand(cell: @AtomicU32) -> u32 { cell.load(Receive) }
machine take_generic(cell: @Atomic<u32>) -> u32 { cell.load(Receive) }
machine main() crashes? Trap {
    mutable c: Cell;
    c.generic.store(11u32, Publish);
    c.shorthand.store(22u32, Publish);
    let a: u32 = take_shorthand(@c.generic);
    let b: u32 = take_generic(@c.shorthand);
    transition a == 11u32 && b == 22u32 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    let (check, check_diagnostics) = program::invoke(valid, &["--check"]);
    assert!(check.status.success(), "{check_diagnostics}");
    let (run, run_diagnostics) = program::invoke(valid, &["run", "--psi-work-budget", "5000"]);
    assert!(run.status.success(), "{run_diagnostics}");

    let strip_domain = r#"
domain u32::Small requires self <= 100u32;
data Bounded { cell: Atomic<u32 in u32::Small>; }
machine smash(cell: @AtomicU32) { cell.store(999u32, Publish); }
machine main() {
    mutable b: Bounded;
    smash(@b.cell);
}
"#;
    let (strip_output, strip_diagnostics) = program::invoke(strip_domain, &["--check"]);
    assert_eq!(strip_output.status.code(), Some(1), "{strip_diagnostics}");
    assert!(
        strip_diagnostics.contains("atomic borrow resident domain does not match"),
        "{strip_diagnostics}"
    );

    let invalid_zero_initializer = r#"
domain u32::Pos requires self > 0u32;
data Bounded { cell: Atomic<u32 in u32::Pos>; }
machine main() {
    mutable b: Bounded;
    let _: u32 in u32::Pos = b.cell.load(Receive);
}
"#;
    let (zero_output, zero_diagnostic) = program::invoke(invalid_zero_initializer, &["--check"]);
    assert_eq!(zero_output.status.code(), Some(1), "{zero_diagnostic}");
    assert!(
        zero_diagnostic.contains("`Atomic<u32 in u32::Pos>`")
            && !zero_diagnostic.contains("IntegerType"),
        "{zero_diagnostic}"
    );
}

#[test]
fn runtime_callable_terminates_maybe_and_unbounded_ranking_diagnostics() {
    let valid_callable = r#"
data Cb = machine(value: u32) -> u32 terminates? reaches none;
machine loop_forever(value: u32) -> u32 terminates? reaches none { loop_forever(value) }
machine increment(value: u32) -> u32 reaches none { value +% 1u32 }
machine call_it(cb: Cb) -> u32 terminates? { invoke cb(1u32) }
machine main() terminates? crashes? Trap {
    let _: Cb = loop_forever;
    let f: Cb = increment;
    let out: u32 = call_it(f);
    transition out == 2u32 {
        true -> ok(),
        false -> fail()
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    let (check, check_diagnostics) = program::invoke(valid_callable, &["--check"]);
    assert!(check.status.success(), "{check_diagnostics}");
    let (run, run_diagnostics) =
        program::invoke(valid_callable, &["run", "--psi-work-budget", "5000"]);
    assert!(run.status.success(), "{run_diagnostics}");

    let strict_callable = r#"
data StrictCb = machine(value: u32) -> u32 reaches none;
machine loop_forever(value: u32) -> u32 terminates? reaches none { loop_forever(value) }
machine main() terminates? {
    let _: StrictCb = loop_forever;
}
"#;
    let (strict_output, strict_diagnostics) = program::invoke(strict_callable, &["--check"]);
    assert_eq!(strict_output.status.code(), Some(1), "{strict_diagnostics}");
    assert!(
        strict_diagnostics.contains("no published callable termination guarantee"),
        "{strict_diagnostics}"
    );

    let terminating_caller = r#"
data Cb = machine(value: u32) -> u32 terminates? reaches none;
machine increment(value: u32) -> u32 reaches none { value +% 1u32 }
machine strict_caller(cb: Cb) -> u32 { invoke cb(1u32) }
machine main() {
    let f: Cb = increment;
    let _: u32 = strict_caller(f);
}
"#;
    let (caller_output, caller_diagnostics) = program::invoke(terminating_caller, &["--check"]);
    assert_eq!(caller_output.status.code(), Some(1), "{caller_diagnostics}");
    assert!(
        caller_diagnostics.contains("guarantees termination but calls"),
        "{caller_diagnostics}"
    );

    let unbounded_ranking = r#"
machine infinite_countdown(remaining: i) terminates by remaining {
    transition remaining == 100 {
        true -> done(),
        false -> infinite_countdown(remaining - 1)
    }
    machine done() {}
}
machine main() { infinite_countdown(0); }
"#;
    let (rank_output, rank_diagnostics) = program::invoke(unbounded_ranking, &["--check"]);
    assert_eq!(rank_output.status.code(), Some(1), "{rank_diagnostics}");
    assert!(
        rank_diagnostics.contains("termination ranking requires a finite-width integer carrier"),
        "{rank_diagnostics}"
    );
}

#[test]
fn atomic_resident_forced_high_bit_refuses_the_update() {
    let source = r#"
domain u32::AtMost100 requires self <= 100u32;
data Box { cell: Atomic<u32 in u32::AtMost100>; }
machine main() {
    mutable box: Box;
    _ = box.cell.fetch_or(128u32, ReceivePublish);
}
"#;
    let (output, report) = program::invoke(source, &["--check"]);
    assert_eq!(output.status.code(), Some(1), "{report}");
    assert!(
        report.contains("atomic update") && !report.contains("Incomplete"),
        "{report}"
    );
    let safe = source.replace("fetch_or(128u32", "fetch_and(0u32");
    let (output, report) = program::invoke(&safe, &["--check"]);
    assert!(output.status.success(), "{report}");
}
