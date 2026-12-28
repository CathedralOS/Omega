// Red-team suite for Windows x86-64 ABI safety:
// 1. Guard-page stack probing (`>4 KiB` frames: 8 KiB, 16 KiB, 64 KiB, 256 KiB)
//    touching the lowest byte of fresh uncommitted stack pages in fresh processes
//    (leaf, non-leaf, and nested chains).
// 2. Win64 callee-saved `XMM6–XMM15` preservation across heavy-float/SIMD Omega
//    callees, large-frame callees, and real Win32/UCRT foreign calls (`ucrtbase.dll`,
//    `kernel32.dll`), verified bit-exact for `f64`, `f32`, and 128-bit `f32x4`.
// 3. Win64 32-byte shadow space and 16-byte `RSP` alignment across deep nested
//    calls with odd and even stack argument counts (5, 6, 7, 9, 11 args), SIMD
//    operations, and real 5-/6-arg Win32 + UCRT foreign calls.
// Every case compiles under both `Optimizations::disable_all` + `--every-validator` and full
// optimizations + `--every-validator`, and executes natively on Windows x86-64.

#[path = "../support/project.rs"]
mod project;

use std::path::Path;
use std::process::{Command, Stdio};

fn build_windows_x64(
    directory: &Path,
    output_directory: &str,
    disable_optimizations: bool,
    case: &str,
) -> std::path::PathBuf {
    let manifest = if disable_optimizations {
        let build_source = std::fs::read_to_string(directory.join("build.omg")).unwrap();
        let disabled_source = if build_source.contains("Optimizations::enable(") {
            let mut stripped: Vec<&str> = build_source
                .lines()
                .filter(|line| !line.contains("Optimizations::enable("))
                .collect();
            let insert_at = stripped
                .iter()
                .position(|line| line.contains("Build::bind("))
                .expect("build.omg must bind ProgramEntry");
            let mut rebuilt = String::new();
            for (index, line) in stripped.drain(..).enumerate() {
                if index == insert_at {
                    rebuilt.push_str(
                        "    Optimizations::disable_all(@mutable builder.optimizations);\n",
                    );
                }
                rebuilt.push_str(line);
                rebuilt.push('\n');
            }
            rebuilt
        } else {
            build_source.replace(
                "    Build::bind(",
                "    Optimizations::disable_all(@mutable builder.optimizations);\n    Build::bind(",
            )
        };
        std::fs::write(directory.join("build_disabled.omg"), disabled_source).unwrap();
        "build_disabled.omg"
    } else {
        "build.omg"
    };
    let report_path = directory.join(format!("{output_directory}.report"));
    let arguments = [
        "build",
        "--report-file",
        report_path.to_str().unwrap(),
        "--every-validator",
        "--target",
        "windows_x86_64",
        "--build-dir",
        output_directory,
        manifest,
    ];
    let output = project::omega(directory, &arguments);
    let (command_succeeded, report) = project::status(&output);
    assert!(
        command_succeeded,
        "[{case}] windows_x86_64 build (disable_optimizations={disable_optimizations}) failed:\n{report}"
    );
    let publication = std::fs::read_to_string(report_path).unwrap();
    std::path::PathBuf::from(
        publication
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable"),
    )
}

fn run_windows_x64_if_host(executable: &Path, case: &str) {
    if !cfg!(all(target_os = "windows", target_arch = "x86_64")) {
        return;
    }
    let output = Command::new(executable)
        .stdin(Stdio::null())
        .output()
        .unwrap_or_else(|error| {
            panic!(
                "[{case}] failed to launch {}: {error}",
                executable.display()
            )
        });
    assert_eq!(
        output.status.code(),
        Some(0),
        "[{case}] native Windows x86-64 execution failed (status={:?}, stdout={}, stderr={})",
        output.status.code(),
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

// Reads `SizeOfStackCommit` from the PE32+ optional header (offset +80).
fn pe_stack_commit(image: &[u8]) -> u64 {
    let header = u32::from_le_bytes(image[0x3c..0x40].try_into().unwrap()) as usize;
    let field = header + 24 + 80;
    u64::from_le_bytes(image[field..field + 8].try_into().unwrap())
}

fn run_psi(directory: &Path, case: &str) {
    let output = project::omega(
        directory,
        &["run", "--target", "windows_x86_64", "build.omg"],
    );
    let (command_succeeded, report) = project::status(&output);
    assert!(command_succeeded, "[{case}] Psi run failed:\n{report}");
}

fn pure_omega_build_plan(name: &str) -> String {
    format!(
        r#"use {{omega}}/build/dependency.omg;
use {{omega}}/language/core/process/process_exit.omg;
use {{omega}}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: "{name}" }};
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled {{ name: "hardware" }}));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled {{ name: "system" }});
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}}
"#
    )
}

#[test]
fn private_slices_cross_the_register_limit_and_forward_both_words() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;

data Buffers { first: [u8; 1]; second: [u8; 2]; third: [u8; 3]; fourth: [u8; 4]; }

machine inspect(view: @[u8]) -> u64 {
    transition view.length > 0 {
        true -> (view[0] as u64) +% view.length,
        false -> 0
    }
}

machine combine(first: @[u8], second: @[u8], third: @[u8], fourth: @[u8]) -> u64 {
    inspect(first) +% (inspect(second) *% 10) +% (inspect(third) *% 100) +% (inspect(fourth) *% 1000)
}

public machine main() reaches |process_exit|::ProcessExit {
    let buffers: Buffers = Buffers { first: [1], second: [2, 0], third: [3, 0, 0], fourth: [4, 0, 0, 0] };
    let value: u64 = combine(@buffers.first[..], @buffers.second[..], @buffers.third[..], @buffers.fourth[..]);
    transition value == 8642 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = pure_omega_build_plan("win64_private_slices");
    let scratch = project::stage(
        "win64-private-slices",
        &[("build.omg", &build), ("main.omg", source)],
    );
    run_psi(scratch.path(), "private-slices");
    for (mode, without_optimization) in [("no-opt", true), ("opt", false)] {
        let executable =
            build_windows_x64(scratch.path(), mode, without_optimization, "private-slices");
        run_windows_x64_if_host(&executable, "private-slices");
    }
}

/// 1. Guard-page stack probing (`>4 KiB` frames):
///    Each size (8 KiB, 16 KiB, 64 KiB, 256 KiB) runs in its own fresh process so
///    the lowest byte (`buffer[0]`) lies beyond the initial 4 KiB committed page
///    and single guard page. If any page is skipped without probing, Windows
///    terminates the process with `0xC00000FD` (`STATUS_STACK_OVERFLOW`).
#[test]
fn guard_page_stack_probes_commit_every_page_from_8kb_to_256kb() {
    for (label, size) in [
        ("4kb", 4096usize),
        ("8kb", 8192usize),
        ("16kb", 16384usize),
        ("64kb", 65536usize),
        ("256kb", 262144usize),
    ] {
        let last = size - 1;
        let mid = if size > 4096 { size / 2 + 17 } else { 2048 };
        let page_mark = if size > 4096 { 4096 } else { 1024 };
        let source = format!(
            r#"use {{omega}}/language/core/process/process_exit.omg;

// Leaf function with a {size}-byte local frame: Windows x64 has no red zone,
// so even a leaf must probe every 4096-byte page before touching `buffer[0]`.
machine leaf_probe(seed: u8) -> u64 {{
    mutable buffer: [u8; {size}];
    buffer[0] = seed +% 1u8;
    buffer[{page_mark}] = seed +% 3u8;
    buffer[{mid}] = seed +% 4u8;
    buffer[{last}] = seed +% 5u8;
    (buffer[0] as u64)
        +% ((buffer[{page_mark}] as u64) << 16u64)
        +% ((buffer[{mid}] as u64) << 24u64)
        +% ((buffer[{last}] as u64) << 32u64)
}}

// Non-leaf function with a {size}-byte local frame AND live callee-saved floats
// across a call, exercising probed prologue + XMM6-XMM15 save/restore + unwind info.
machine helper(value: u64, factor: f64) -> f64 {{
    ((value & 255u64) as u8 as f64) * factor + 1.25
}}

machine non_leaf_probe(seed: u8, keep_a: f64, keep_b: f64) -> u64 {{
    mutable buffer: [u8; {size}];
    buffer[0] = seed +% 11u8;
    buffer[{page_mark}] = seed +% 22u8;
    buffer[{mid}] = seed +% 33u8;
    buffer[{last}] = seed +% 44u8;
    let mixed: f64 = helper((buffer[0] as u64) +% (buffer[{last}] as u64), keep_a);
    let check_float: bool8 = (keep_a == 3.5) && (keep_b == -7.25) && (mixed > 0.0);
    transition check_float {{
        true -> (buffer[0] as u64) +% (buffer[{page_mark}] as u64) +% (buffer[{mid}] as u64) +% (buffer[{last}] as u64),
        false -> 0u64
    }}
}}

public machine main() reaches |process_exit|::ProcessExit {{
    let leaf_sum: u64 = leaf_probe(10u8);
    let expected_leaf: u64 = 11u64 +% (13u64 << 16u64) +% (14u64 << 24u64) +% (15u64 << 32u64);
    let non_leaf_sum: u64 = non_leaf_probe(10u8, 3.5, -7.25);
    let expected_non_leaf: u64 = 21u64 +% 32u64 +% 43u64 +% 54u64;
    let ok: bool8 = (leaf_sum == expected_leaf) && (non_leaf_sum == expected_non_leaf);
    transition ok {{
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }}
}}
"#
        );
        let build = pure_omega_build_plan(&format!("win64_probe_{label}"));
        let scratch = project::stage(
            &format!("win64-probe-{label}"),
            &[("build.omg", &build), ("main.omg", &source)],
        );
        run_psi(scratch.path(), &format!("stack-probe-{label}"));
        for (mode, without_optimization) in [("no-opt", true), ("opt", false)] {
            let executable_path = build_windows_x64(
                scratch.path(),
                &format!("out-{mode}"),
                without_optimization,
                &format!("stack-probe-{label}-{mode}"),
            );
            let image = std::fs::read(&executable_path).expect("read built PE image");
            assert_eq!(
                pe_stack_commit(&image),
                4096,
                "[stack-probe-{label}-{mode}] expected 4 KiB initial PE stack commit so >4 KiB frames genuinely hit uncommitted guard pages"
            );
            run_windows_x64_if_host(&executable_path, &format!("stack-probe-{label}-{mode}"));
        }
    }

    // Nested chain in a single fresh process: 8 KiB -> 16 KiB -> 64 KiB -> 256 KiB (>344 KiB total).
    let nested_source = r#"use {omega}/language/core/process/process_exit.omg;

machine frame_256k(tag: u8) -> u64 {
    mutable buf: [u8; 262144];
    buf[0] = tag +% 4u8;
    buf[131072] = tag +% 5u8;
    buf[262143] = tag +% 6u8;
    (buf[0] as u64) +% (buf[131072] as u64) +% (buf[262143] as u64)
}

machine frame_64k(tag: u8) -> u64 {
    mutable buf: [u8; 65536];
    buf[0] = tag +% 3u8;
    buf[65535] = tag +% 7u8;
    let inner: u64 = frame_256k(tag);
    inner +% (buf[0] as u64) +% (buf[65535] as u64)
}

machine frame_16k(tag: u8) -> u64 {
    mutable buf: [u8; 16384];
    buf[0] = tag +% 2u8;
    buf[16383] = tag +% 8u8;
    let inner: u64 = frame_64k(tag);
    inner +% (buf[0] as u64) +% (buf[16383] as u64)
}

machine frame_8k(tag: u8) -> u64 {
    mutable buf: [u8; 8192];
    buf[0] = tag +% 1u8;
    buf[8191] = tag +% 9u8;
    let inner: u64 = frame_16k(tag);
    inner +% (buf[0] as u64) +% (buf[8191] as u64)
}

public machine main() reaches |process_exit|::ProcessExit {
    let total: u64 = frame_8k(10u8);
    // (14+15+16) + (13+17) + (12+18) + (11+19) = 45 + 30 + 30 + 30 = 135
    transition total == 135u64 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let nested_build = pure_omega_build_plan("win64_probe_nested");
    let scratch = project::stage(
        "win64-probe-nested",
        &[("build.omg", &nested_build), ("main.omg", nested_source)],
    );
    run_psi(scratch.path(), "stack-probe-nested");
    for (mode, without_optimization) in [("no-opt", true), ("opt", false)] {
        let executable_path = build_windows_x64(
            scratch.path(),
            &format!("out-{mode}"),
            without_optimization,
            &format!("stack-probe-nested-{mode}"),
        );
        run_windows_x64_if_host(&executable_path, &format!("stack-probe-nested-{mode}"));
    }
}

/// 2. Win64 callee-saved `XMM6–XMM15` preservation:
///    Caller holds 10 distinct live `f64`, 10 distinct live `f32`, and 10
///    distinct live 128-bit `f32x4` vectors across:
///    - a recursive heavy-float/SIMD Omega callee that exhausts all 16 XMM regs,
///    - a large-frame (16 KiB) heavy-float Omega callee,
///    - real Win32/UCRT foreign calls (`ucrtbase.dll::pow`, `ucrtbase.dll::sin`,
///      `ucrtbase.dll::fma`, `kernel32.dll::MulDiv`).
///
///    Every caller float and all 4 lanes of every `f32x4` must survive bit-exact.
#[test]
fn win64_callee_saved_xmm6_to_xmm15_preserved_across_omega_and_foreign_calls() {
    let source = r#"use {omega}/language/core/float/float.omg as flt;
use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/f32x4.omg;

public boundary trait WinForeignMath {
    machine pow(base: f64, exp: f64) -> f64 reaches |trust|::ForeignCodeExecution;
    machine sin(angle: f64) -> f64 reaches |trust|::ForeignCodeExecution;
    machine fma(a: f64, b: f64, c: f64) -> f64 reaches |trust|::ForeignCodeExecution;
    machine mul_div(number: i32, numerator: i32, denominator: i32) -> i32 reaches |trust|::ForeignCodeExecution;
}

// Tail-recursive so SelectedAcyclicCallInlining cannot inline it away; uses
// 18+ live f64 values and 16+ live f32x4 vectors to force allocation across XMM0..XMM15.
machine clobber_all_xmm_recursive(depth: u64, seed: f64, acc: f64) -> f64 terminates? {
    let x00: f64 = seed + 1.125;
    let x01: f64 = x00 * 1.0625 + 0.5;
    let x02: f64 = x01 * 1.03125 + 0.25;
    let x03: f64 = x02 * 1.015625 + 0.125;
    let x04: f64 = x03 * 1.0078125 + 0.0625;
    let x05: f64 = x04 * 1.00390625 + 0.03125;
    let x06: f64 = x05 * 1.001953125 + 0.015625;
    let x07: f64 = x06 * 1.0009765625 + 0.0078125;
    let x08: f64 = x07 * 0.9990234375 - 0.5;
    let x09: f64 = x08 * 0.998046875 - 0.25;
    let x10: f64 = x09 * 0.99609375 - 0.125;
    let x11: f64 = x10 * 0.9921875 - 0.0625;
    let x12: f64 = x11 * 0.984375 + 2.5;
    let x13: f64 = x12 * 0.96875 + 3.25;
    let x14: f64 = x13 * 0.9375 + 4.75;
    let x15: f64 = x14 * 0.875 + 5.125;
    let x16: f64 = x15 * 0.75 + 6.5;
    let x17: f64 = x16 * 0.5 + 7.25;

    let step: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.25f32);
    let v00: |simd|::Lanes<f32, 4> = |f32x4|::splat(1.5f32);
    let v01: |simd|::Lanes<f32, 4> = |f32x4|::add(@v00, @step);
    let v02: |simd|::Lanes<f32, 4> = |f32x4|::add(@v01, @step);
    let v03: |simd|::Lanes<f32, 4> = |f32x4|::add(@v02, @step);
    let v04: |simd|::Lanes<f32, 4> = |f32x4|::add(@v03, @step);
    let v05: |simd|::Lanes<f32, 4> = |f32x4|::add(@v04, @step);
    let v06: |simd|::Lanes<f32, 4> = |f32x4|::add(@v05, @step);
    let v07: |simd|::Lanes<f32, 4> = |f32x4|::add(@v06, @step);
    let v08: |simd|::Lanes<f32, 4> = |f32x4|::add(@v07, @step);
    let v09: |simd|::Lanes<f32, 4> = |f32x4|::add(@v08, @step);
    let v10: |simd|::Lanes<f32, 4> = |f32x4|::add(@v09, @step);
    let v11: |simd|::Lanes<f32, 4> = |f32x4|::add(@v10, @step);
    let v12: |simd|::Lanes<f32, 4> = |f32x4|::add(@v11, @step);
    let v13: |simd|::Lanes<f32, 4> = |f32x4|::add(@v12, @step);
    let v14: |simd|::Lanes<f32, 4> = |f32x4|::add(@v13, @step);
    let v15: |simd|::Lanes<f32, 4> = |f32x4|::add(@v14, @step);

    let vs0: |simd|::Lanes<f32, 4> = |f32x4|::add(@v00, @v15);
    let vs1: |simd|::Lanes<f32, 4> = |f32x4|::add(@v01, @v14);
    let vs2: |simd|::Lanes<f32, 4> = |f32x4|::add(@v02, @v13);
    let vs3: |simd|::Lanes<f32, 4> = |f32x4|::add(@v03, @v12);
    let vs4: |simd|::Lanes<f32, 4> = |f32x4|::add(@v04, @v11);
    let vs5: |simd|::Lanes<f32, 4> = |f32x4|::add(@v05, @v10);
    let vs6: |simd|::Lanes<f32, 4> = |f32x4|::add(@v06, @v09);
    let vs7: |simd|::Lanes<f32, 4> = |f32x4|::add(@v07, @v08);
    let vt0: |simd|::Lanes<f32, 4> = |f32x4|::add(@vs0, @vs1);
    let vt1: |simd|::Lanes<f32, 4> = |f32x4|::add(@vs2, @vs3);
    let vt2: |simd|::Lanes<f32, 4> = |f32x4|::add(@vs4, @vs5);
    let vt3: |simd|::Lanes<f32, 4> = |f32x4|::add(@vs6, @vs7);
    let vu0: |simd|::Lanes<f32, 4> = |f32x4|::add(@vt0, @vt1);
    let vu1: |simd|::Lanes<f32, 4> = |f32x4|::add(@vt2, @vt3);
    let vsum: |simd|::Lanes<f32, 4> = |f32x4|::add(@vu0, @vu1);

    let scalar_sum: f64 = (x00 + x01 + x02 + x03 + x04 + x05)
        + (x06 + x07 + x08 + x09 + x10 + x11)
        + (x12 + x13 + x14 + x15 + x16 + x17);
    let next_acc: f64 = acc + scalar_sum + (vsum.values[0] as f64) + (vsum.values[3] as f64);
    transition depth > 0u64 {
        true -> clobber_all_xmm_recursive(depth - 1u64, x17 * 0.125, next_acc),
        false -> next_acc
    }
}

// Combines >256 KiB stack probing WITH 10 live callee-saved XMM6-XMM15 floats
// across a call in the same frame (exercises chained PE x64 unwind rows +
// UWOP_SAVE_XMM128_FAR at offsets > 256 KiB).
machine large_frame_xmm_clobber(seed: f64) -> f64 terminates? {
    mutable scratch: [u8; 262144];
    scratch[0] = 77u8;
    scratch[131072] = 55u8;
    scratch[262143] = 33u8;
    let k0: f64 = seed + 0.125;
    let k1: f64 = seed + 0.25;
    let k2: f64 = seed + 0.375;
    let k3: f64 = seed + 0.5;
    let k4: f64 = seed + 0.625;
    let k5: f64 = seed + 0.75;
    let k6: f64 = seed + 0.875;
    let k7: f64 = seed + 1.125;
    let k8: f64 = seed + 1.25;
    let k9: f64 = seed + 1.375;
    let res: f64 = clobber_all_xmm_recursive(2u64, seed, 0.0);
    let kept: f64 = k0 + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k9;
    res + kept + (scratch[0] as f64) + (scratch[131072] as f64) + (scratch[262143] as f64)
}

machine verify_f64_xmm6_to_xmm15(seed: u64) -> bool8
    requires seed <= 1024u64
    reaches |trust|::ForeignCodeExecution
    terminates?
{
    // 10 distinct bit-exact f64 values kept live across Omega + Win32/UCRT calls.
    let b0: u64 = 4607632778762754458u64 ^ (seed & 15u64);
    let b1: u64 = 4614256656552045848u64 ^ ((seed << 1u64) & 31u64);
    let b2: u64 = 13830554455654793216u64 ^ ((seed << 2u64) & 63u64);
    let b3: u64 = 4620693217682128896u64 ^ ((seed << 3u64) & 127u64);
    let b4: u64 = 13842132293275123712u64 ^ ((seed << 4u64) & 255u64);
    let b5: u64 = 4636737291354636288u64 ^ ((seed << 5u64) & 511u64);
    let b6: u64 = 4591870180066957722u64 ^ ((seed << 6u64) & 1023u64);
    let b7: u64 = 13826050856027422720u64 ^ ((seed << 7u64) & 2047u64);
    let b8: u64 = 4652218415073722368u64 ^ ((seed << 8u64) & 4095u64);
    let b9: u64 = 4602678819172646912u64 ^ ((seed << 9u64) & 8191u64);

    let f0: f64 = |flt|::from_bits(b0);
    let f1: f64 = |flt|::from_bits(b1);
    let f2: f64 = |flt|::from_bits(b2);
    let f3: f64 = |flt|::from_bits(b3);
    let f4: f64 = |flt|::from_bits(b4);
    let f5: f64 = |flt|::from_bits(b5);
    let f6: f64 = |flt|::from_bits(b6);
    let f7: f64 = |flt|::from_bits(b7);
    let f8: f64 = |flt|::from_bits(b8);
    let f9: f64 = |flt|::from_bits(b9);

    let c1: f64 = clobber_all_xmm_recursive(2u64, 1.25, 0.0);
    let c2: f64 = large_frame_xmm_clobber(2.5);
    let c3: f64 = WinForeignMath::pow(2.0, 10.0);
    let c4: f64 = WinForeignMath::sin(0.0);
    let c5: f64 = WinForeignMath::fma(3.0, 4.0, 5.0);
    let c6: i32 = WinForeignMath::mul_div(12, 10, 4);

    (|flt|::to_bits(f0) == b0)
        && (|flt|::to_bits(f1) == b1)
        && (|flt|::to_bits(f2) == b2)
        && (|flt|::to_bits(f3) == b3)
        && (|flt|::to_bits(f4) == b4)
        && (|flt|::to_bits(f5) == b5)
        && (|flt|::to_bits(f6) == b6)
        && (|flt|::to_bits(f7) == b7)
        && (|flt|::to_bits(f8) == b8)
        && (|flt|::to_bits(f9) == b9)
        && (c1 > 0.0)
        && (c2 > 0.0)
        && (c3 == 1024.0)
        && (c4 == 0.0)
        && (c5 == 17.0)
        && (c6 == 30i32)
}

machine verify_f32_and_xmm128_xmm6_to_xmm15(seed: u32) -> bool8
    requires seed <= 1024u32
    reaches |trust|::ForeignCodeExecution
    terminates?
{
    // 10 distinct bit-exact f32 values + 10 distinct 128-bit f32x4 vectors
    // (checking upper lanes 2 and 3 catches 64-bit-only XMM saves!).
    let s0: u32 = 1065353216u32 ^ (seed & 15u32);
    let s1: u32 = 1073741824u32 ^ ((seed << 1u32) & 31u32);
    let s2: u32 = 3221225472u32 ^ ((seed << 2u32) & 63u32);
    let s3: u32 = 1082130432u32 ^ ((seed << 3u32) & 127u32);
    let s4: u32 = 3229614080u32 ^ ((seed << 4u32) & 255u32);
    let s5: u32 = 1090519040u32 ^ ((seed << 5u32) & 511u32);
    let s6: u32 = 1056964608u32 ^ ((seed << 6u32) & 1023u32);
    let s7: u32 = 3212836864u32 ^ ((seed << 7u32) & 2047u32);
    let s8: u32 = 1101004800u32 ^ ((seed << 8u32) & 4095u32);
    let s9: u32 = 1112014848u32 ^ ((seed << 9u32) & 8191u32);

    let r0: f32 = |flt|::from_bits(s0);
    let r1: f32 = |flt|::from_bits(s1);
    let r2: f32 = |flt|::from_bits(s2);
    let r3: f32 = |flt|::from_bits(s3);
    let r4: f32 = |flt|::from_bits(s4);
    let r5: f32 = |flt|::from_bits(s5);
    let r6: f32 = |flt|::from_bits(s6);
    let r7: f32 = |flt|::from_bits(s7);
    let r8: f32 = |flt|::from_bits(s8);
    let r9: f32 = |flt|::from_bits(s9);

    let v0: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r0, r1, r2, r3] };
    let v1: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r1, r2, r3, r4] };
    let v2: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r2, r3, r4, r5] };
    let v3: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r3, r4, r5, r6] };
    let v4: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r4, r5, r6, r7] };
    let v5: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r5, r6, r7, r8] };
    let v6: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r6, r7, r8, r9] };
    let v7: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r7, r8, r9, r0] };
    let v8: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r8, r9, r0, r1] };
    let v9: |simd|::Lanes<f32, 4> = |simd|::Lanes { values: [r9, r0, r1, r2] };

    let c1: f64 = clobber_all_xmm_recursive(2u64, 3.75, 0.0);
    let c2: f64 = WinForeignMath::pow(3.0, 4.0);
    let c3: f64 = large_frame_xmm_clobber(4.5);

    (|flt|::to_bits(r0) == s0)
        && (|flt|::to_bits(r1) == s1)
        && (|flt|::to_bits(r2) == s2)
        && (|flt|::to_bits(r3) == s3)
        && (|flt|::to_bits(r4) == s4)
        && (|flt|::to_bits(r5) == s5)
        && (|flt|::to_bits(r6) == s6)
        && (|flt|::to_bits(r7) == s7)
        && (|flt|::to_bits(r8) == s8)
        && (|flt|::to_bits(r9) == s9)
        && (|flt|::to_bits(v0.values[2]) == s2)
        && (|flt|::to_bits(v0.values[3]) == s3)
        && (|flt|::to_bits(v1.values[2]) == s3)
        && (|flt|::to_bits(v1.values[3]) == s4)
        && (|flt|::to_bits(v2.values[2]) == s4)
        && (|flt|::to_bits(v2.values[3]) == s5)
        && (|flt|::to_bits(v3.values[2]) == s5)
        && (|flt|::to_bits(v3.values[3]) == s6)
        && (|flt|::to_bits(v4.values[2]) == s6)
        && (|flt|::to_bits(v4.values[3]) == s7)
        && (|flt|::to_bits(v5.values[2]) == s7)
        && (|flt|::to_bits(v5.values[3]) == s8)
        && (|flt|::to_bits(v6.values[2]) == s8)
        && (|flt|::to_bits(v6.values[3]) == s9)
        && (|flt|::to_bits(v7.values[2]) == s9)
        && (|flt|::to_bits(v7.values[3]) == s0)
        && (|flt|::to_bits(v8.values[2]) == s0)
        && (|flt|::to_bits(v8.values[3]) == s1)
        && (|flt|::to_bits(v9.values[2]) == s1)
        && (|flt|::to_bits(v9.values[3]) == s2)
        && (c1 > 0.0)
        && (c2 == 81.0)
        && (c3 > 0.0)
}

public machine main()
    reaches |trust|::ForeignCodeExecution, |process_exit|::ProcessExit
    terminates?
{
    let ok64: bool8 = verify_f64_xmm6_to_xmm15(13u64);
    let ok32: bool8 = verify_f32_and_xmm128_xmm6_to_xmm15(29u32);
    transition ok64 && ok32 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "win64_xmm6_to_xmm15" };
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Build::bind_native::<|app|::WinForeignMath::pow>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "ucrtbase.dll", export: "pow"
        } });
    Build::bind_native::<|app|::WinForeignMath::sin>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "ucrtbase.dll", export: "sin"
        } });
    Build::bind_native::<|app|::WinForeignMath::fma>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "ucrtbase.dll", export: "fma"
        } });
    Build::bind_native::<|app|::WinForeignMath::mul_div>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "MulDiv"
        } });
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "win64-xmm6-to-xmm15",
        &[("build.omg", build), ("main.omg", source)],
    );
    for (mode, without_optimization) in [("no-opt", true), ("opt", false)] {
        let executable_path = build_windows_x64(
            scratch.path(),
            &format!("out-{mode}"),
            without_optimization,
            &format!("xmm6-to-xmm15-{mode}"),
        );
        run_windows_x64_if_host(&executable_path, &format!("xmm6-to-xmm15-{mode}"));
    }
}

/// 3. Win64 32-byte shadow space & 16-byte `RSP` alignment:
///    Deep nested calls with odd (5, 7, 9, 11) and even (6) stack argument counts,
///    mixed integer + float + 128-bit SIMD arguments, SIMD ops, and real Win32/UCRT
///    foreign calls (including 5-arg `CompareStringOrdinal` and 6-arg
///    `MultiByteToWideChar` that read stack args right above the 32-byte shadow
///    space, plus UCRT `pow`/`fma` that require 16-byte `RSP` alignment).
#[test]
fn win64_shadow_space_and_16_byte_rsp_alignment_across_odd_and_even_stack_args() {
    let source = r#"use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/f32x4.omg;

public boundary trait Win32ShadowAndAlign {
    // 5 args (1 stack arg — ODD): exercises 32-byte shadow space + stack arg 5.
    machine compare_ordinal(
        left: @[u16; 4],
        left_len: i32,
        right: @[u16; 4],
        right_len: i32,
        ignore_case: i32
    ) -> i32 reaches |trust|::ForeignCodeExecution;

    // 6 args (2 stack args — EVEN): exercises 32-byte shadow space + stack args 5 & 6.
    machine utf8_to_utf16(
        code_page: u32,
        flags: u32,
        source: @[u8; 4],
        source_len: i32,
        dest: @mutable [u16; 8],
        dest_len: i32
    ) -> i32 reaches |trust|::ForeignCodeExecution;

    // 8 args (4 stack args — EVEN): exercises 32-byte shadow space + stack args 5..8.
    machine utf16_to_utf8(
        code_page: u32,
        flags: u32,
        source: @[u16; 4],
        source_len: i32,
        dest: @mutable [u8; 8],
        dest_len: i32,
        default_char: u64,
        used_default: u64
    ) -> i32 reaches |trust|::ForeignCodeExecution;

    // UCRT math calls execute aligned SIMD (`movaps`) on stack frames and fault
    // with STATUS_ACCESS_VIOLATION if RSP % 16 != 0 at the `call` instruction.
    machine pow(base: f64, exp: f64) -> f64 reaches |trust|::ForeignCodeExecution;
    machine fma(a: f64, b: f64, c: f64) -> f64 reaches |trust|::ForeignCodeExecution;
}

// 11 arguments (7 stack args — ODD) + Win32 5-arg & 6-arg + UCRT aligned calls.
machine depth_11_args(
    a0: u64, a1: u64, a2: u64, a3: u64,
    a4: u64, a5: u64, a6: u64, a7: u64,
    a8: u64, a9: f64, a10: u64
) -> u64
    reaches |trust|::ForeignCodeExecution
{
    let word_a: [u16; 4] = [79u16, 77u16, 69u16, 71u16]; // "OMEG"
    let word_b: [u16; 4] = [111u16, 109u16, 101u16, 103u16]; // "omeg"
    // ignore_case = 1 => CSTR_EQUAL (2)
    let cmp_eq: i32 = Win32ShadowAndAlign::compare_ordinal(@word_a, 4i32, @word_b, 4i32, 1i32);
    // ignore_case = 0 => CSTR_LESS_THAN (1) because 'O' (79) < 'o' (111)
    let cmp_lt: i32 = Win32ShadowAndAlign::compare_ordinal(@word_a, 4i32, @word_b, 4i32, 0i32);

    let utf8_src: [u8; 4] = [65u8, 66u8, 67u8, 68u8]; // "ABCD"
    mutable utf16_dst: [u16; 8];
    let written: i32 = Win32ShadowAndAlign::utf8_to_utf16(65001u32, 0u32, @utf8_src, 4i32, @mutable utf16_dst, 8i32);

    mutable utf8_back: [u8; 8];
    let back_len: i32 = Win32ShadowAndAlign::utf16_to_utf8(65001u32, 0u32, @word_a, 4i32, @mutable utf8_back, 8i32, 0u64, 0u64);

    let p: f64 = Win32ShadowAndAlign::pow(a9, 3.0);
    let f: f64 = Win32ShadowAndAlign::fma(p, 2.0, 1.0);

    let v0: |simd|::Lanes<f32, 4> = |f32x4|::splat(2.0f32);
    let v1: |simd|::Lanes<f32, 4> = |f32x4|::splat(3.5f32);
    let v2: |simd|::Lanes<f32, 4> = |f32x4|::add(@v0, @v1);

    let win32_ok: bool8 = (cmp_eq == 2i32)
        && (cmp_lt == 1i32)
        && (written == 4i32)
        && (utf16_dst[0] == 65u16)
        && (utf16_dst[3] == 68u16)
        && (back_len == 4i32)
        && (utf8_back[0] == 79u8)
        && (utf8_back[3] == 71u8)
        && (f == 17.0)
        && (v2.values[0] == 5.5f32)
        && (v2.values[3] == 5.5f32);
    transition win32_ok {
        true -> a0 +% a1 +% a2 +% a3 +% a4 +% a5 +% a6 +% a7 +% a8 +% a10,
        false -> 0u64
    }
}

// 9 arguments (5 stack args — ODD) -> calls 11-arg function.
machine depth_9_args(
    a0: u64, a1: u64, a2: u64, a3: u64,
    a4: u64, a5: u64, a6: u64, a7: u64, a8: f64
) -> u64
    reaches |trust|::ForeignCodeExecution
{
    let p: f64 = Win32ShadowAndAlign::pow(a8, 2.0);
    let sub: u64 = depth_11_args(a0, a1, a2, a3, a4, a5, a6, a7, 9u64, a8, 11u64);
    transition p == 4.0 {
        true -> sub +% a4 +% a7,
        false -> 0u64
    }
}

// 7 arguments (3 stack args — ODD) -> calls 9-arg function.
machine depth_7_args(
    a0: u64, a1: u64, a2: u64, a3: u64,
    a4: u64, a5: u64, a6: u64
) -> u64
    reaches |trust|::ForeignCodeExecution
{
    let f: f64 = Win32ShadowAndAlign::fma(2.0, 3.0, 4.0);
    let sub: u64 = depth_9_args(a0, a1, a2, a3, a4, a5, a6, 8u64, 2.0);
    transition f == 10.0 {
        true -> sub +% a6,
        false -> 0u64
    }
}

// 6 arguments (2 stack args — EVEN) -> calls 7-arg function.
machine depth_6_args(
    a0: u64, a1: u64, a2: u64, a3: u64,
    a4: u64, a5: u64
) -> u64
    reaches |trust|::ForeignCodeExecution
{
    let sub: u64 = depth_7_args(a0, a1, a2, a3, a4, a5, 7u64);
    sub +% a5
}

// 5 arguments (1 stack arg — ODD) -> calls 6-arg function.
machine depth_5_args(
    a0: u64, a1: u64, a2: u64, a3: u64, a4: u64
) -> u64
    reaches |trust|::ForeignCodeExecution
{
    let sub: u64 = depth_6_args(a0, a1, a2, a3, a4, 6u64);
    sub +% a4
}

// Recursive odd-stack-arg walker to prevent inlining and test dynamic stack depth.
machine recursive_5_args(depth: u64, a1: u64, a2: u64, a3: u64, a4: u64) -> u64
    reaches |trust|::ForeignCodeExecution
    terminates?
{
    let p: f64 = Win32ShadowAndAlign::pow(2.0, 4.0);
    transition (depth > 0u64) && (p == 16.0) {
        true -> recursive_5_args(depth - 1u64, a1 +% 1u64, a2 +% 2u64, a3 +% 3u64, a4 +% 4u64),
        false -> depth_5_args(1u64, a1, a2, a3, a4)
    }
}

public machine main()
    reaches |trust|::ForeignCodeExecution, |process_exit|::ProcessExit
    terminates?
{
    // Starting with depth=3, a1=2, a2=3, a3=4, a4=5:
    // After 3 recursions: a1=5, a2=9, a3=13, a4=17 -> depth_5_args(1, 5, 9, 13, 17)
    // depth_11_args(1, 5, 9, 13, 17, 6, 7, 8, 9, 2.0, 11) => sum = 86
    // depth_9_args adds a4(17) + a7(8) => 111
    // depth_7_args adds a6(7) => 118
    // depth_6_args adds a5(6) => 124
    // depth_5_args adds a4(17) => 141
    let total: u64 = recursive_5_args(3u64, 2u64, 3u64, 4u64, 5u64);
    transition total == 141u64 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/memory/unsafe.omg as trust;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "win64_shadow_and_align" };
    Build::enable_unsafe::<|trust|::ForeignCodeExecution>(builder);
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Build::bind_native::<|app|::Win32ShadowAndAlign::compare_ordinal>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "CompareStringOrdinal"
        } });
    Build::bind_native::<|app|::Win32ShadowAndAlign::utf8_to_utf16>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "MultiByteToWideChar"
        } });
    Build::bind_native::<|app|::Win32ShadowAndAlign::utf16_to_utf8>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "WideCharToMultiByte"
        } });
    Build::bind_native::<|app|::Win32ShadowAndAlign::pow>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "ucrtbase.dll", export: "pow"
        } });
    Build::bind_native::<|app|::Win32ShadowAndAlign::fma>(builder, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "ucrtbase.dll", export: "fma"
        } });
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "win64-shadow-and-align",
        &[("build.omg", build), ("main.omg", source)],
    );
    for (mode, without_optimization) in [("no-opt", true), ("opt", false)] {
        let executable_path = build_windows_x64(
            scratch.path(),
            &format!("out-{mode}"),
            without_optimization,
            &format!("shadow-and-align-{mode}"),
        );
        run_windows_x64_if_host(&executable_path, &format!("shadow-and-align-{mode}"));
    }
}
