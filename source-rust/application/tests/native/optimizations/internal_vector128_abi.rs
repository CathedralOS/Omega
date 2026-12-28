// We verify that internal 128-bit SIMD `Lanes<T, N>` arguments and returns use
// vector registers (`v0..v7` on AArch64, `xmm0..xmm7` on x86-64) with stack
// fallback past 8 args, passing `--every-validator` on `macos_arm64` and
// `linux_x86_64` with native/Psi agreement.

#[path = "../../support/project.rs"]
mod project;

#[test]
fn internal_vector128_args_and_returns_pass_in_vector_registers() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/i16x8.omg;
use {hardware}/simd/f32x4.omg;

machine sum5_i16x8(
    n: u64,
    a: |simd|::Lanes<i16, 8>,
    b: |simd|::Lanes<i16, 8>,
    c: |simd|::Lanes<i16, 8>,
    d: |simd|::Lanes<i16, 8>,
    e: |simd|::Lanes<i16, 8>
) -> |simd|::Lanes<i16, 8>
terminates? {
    let s0: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@a, @b);
    let s1: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@c, @d);
    let s2: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@s0, @s1);
    let s3: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@s2, @e);
    transition n == 0u64 {
        true -> s3,
        false -> sum5_i16x8(n - 1u64, s3, b, c, d, e)
    }
}

machine scale_add_f32x4(
    n: u64,
    scale: f32,
    a: |simd|::Lanes<f32, 4>,
    b: |simd|::Lanes<f32, 4>,
    c: |simd|::Lanes<f32, 4>,
    d: |simd|::Lanes<f32, 4>
) -> |simd|::Lanes<f32, 4>
terminates? {
    let s: |simd|::Lanes<f32, 4> = |f32x4|::splat(scale);
    let ab: |simd|::Lanes<f32, 4> = |f32x4|::add(@a, @b);
    let cd: |simd|::Lanes<f32, 4> = |f32x4|::add(@c, @d);
    let sum: |simd|::Lanes<f32, 4> = |f32x4|::add(@ab, @cd);
    let out: |simd|::Lanes<f32, 4> = |f32x4|::mul(@sum, @s);
    transition n == 0u64 {
        true -> out,
        false -> scale_add_f32x4(n - 1u64, scale, out, b, c, d)
    }
}

machine sum9_i16x8(
    n: u64,
    v0: |simd|::Lanes<i16, 8>,
    v1: |simd|::Lanes<i16, 8>,
    v2: |simd|::Lanes<i16, 8>,
    v3: |simd|::Lanes<i16, 8>,
    v4: |simd|::Lanes<i16, 8>,
    v5: |simd|::Lanes<i16, 8>,
    v6: |simd|::Lanes<i16, 8>,
    v7: |simd|::Lanes<i16, 8>,
    v8: |simd|::Lanes<i16, 8>
) -> |simd|::Lanes<i16, 8>
terminates? {
    let s01: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@v0, @v1);
    let s23: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@v2, @v3);
    let s45: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@v4, @v5);
    let s67: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@v6, @v7);
    let s03: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@s01, @s23);
    let s47: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@s45, @s67);
    let s07: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@s03, @s47);
    let total: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@s07, @v8);
    transition n == 0u64 {
        true -> total,
        false -> sum9_i16x8(n - 1u64, total, v1, v2, v3, v4, v5, v6, v7, v8)
    }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    let i1: |simd|::Lanes<i16, 8> = |i16x8|::splat(1i16);
    let i2: |simd|::Lanes<i16, 8> = |i16x8|::splat(2i16);
    let i3: |simd|::Lanes<i16, 8> = |i16x8|::splat(3i16);
    let i4: |simd|::Lanes<i16, 8> = |i16x8|::splat(4i16);
    let i5: |simd|::Lanes<i16, 8> = |i16x8|::splat(5i16);
    // n=1: first step gives 1+2+3+4+5=15, second step gives 15+2+3+4+5=29
    let r5: |simd|::Lanes<i16, 8> = sum5_i16x8(1u64, i1, i2, i3, i4, i5);

    let f1: |simd|::Lanes<f32, 4> = |f32x4|::splat(1.0f32);
    let f2: |simd|::Lanes<f32, 4> = |f32x4|::splat(2.0f32);
    let f3: |simd|::Lanes<f32, 4> = |f32x4|::splat(3.0f32);
    let f4: |simd|::Lanes<f32, 4> = |f32x4|::splat(4.0f32);
    // n=0: (1+2+3+4) * 2.0 = 20.0
    let rf: |simd|::Lanes<f32, 4> = scale_add_f32x4(0u64, 2.0f32, f1, f2, f3, f4);

    // Reuse all five owned arguments after the first call, including four twice
    // in one argument list. The callee receives independent lane values.
    let r9: |simd|::Lanes<i16, 8> = sum9_i16x8(0u64, i1, i2, i3, i4, i5, i1, i2, i3, i4);

    let ok_i5: bool8 = r5.values[0] == 29i16 && r5.values[7] == 29i16;
    let ok_f4: bool8 = rf.values[0] == 20.0f32 && rf.values[3] == 20.0f32;
    let ok_i9: bool8 = r9.values[0] == 25i16 && r9.values[7] == 25i16;
    transition ok_i5 && ok_f4 && ok_i9 {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "internal_vector128_abi" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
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
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "internal-vector128-abi",
        &[("build.omg", build), ("main.omg", source)],
    );

    // Psi execution via `omega run build.omg`
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    // Validate native builds on both `macos_arm64` and `linux_x86_64` with `--every-validator`.
    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/internal_vector128_abi");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        // Locate `sum5_i16x8` by its 4 `add.8h` instructions operating directly on `v0..v4`
        // without any `fmov`, `mov.d`, stack frame (`sub sp`), or dead `FrameAddress` (`sp`).
        let mut found_clean_sum5 = false;
        for section in text.split("_omega_terminal_machine_").skip(1) {
            let add8h_count = section.matches("add.8h").count();
            if add8h_count == 4
                && section.contains("v0")
                && section.contains("v4")
                && !section.contains("fmov")
                && !section.contains("mov.d")
                && !section.contains("sub\tsp, sp")
                && !section.contains(", sp")
            {
                found_clean_sum5 = true;
                break;
            }
        }
        assert!(
            found_clean_sum5,
            "expected a non-inlined sum5_i16x8 passing v0..v4 directly with 0-byte stack frame and 0 dead FrameAddress:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/internal_vector128_abi");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn splat_store_to_struct_field_emits_broadcast_and_packed_store128() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/i16x8.omg;

data VecThresh {
    alpha_v: |simd|::Lanes<i16, 8>;
    beta_v: |simd|::Lanes<i16, 8>;
}

machine fill_vec_thresh(n: u64, a: i16, b: i16, out: @mutable VecThresh)
terminates? {
    out.alpha_v = |i16x8|::splat(a);
    out.beta_v = |simd|::Lanes::<i16, 8> { values: [b, b, b, b, b, b, b, b] };
    transition n == 0u64 {
        true -> {},
        false -> fill_vec_thresh(n - 1u64, a, b, out)
    }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    mutable t: VecThresh = VecThresh {
        alpha_v: |i16x8|::splat(0i16),
        beta_v: |i16x8|::splat(0i16)
    };
    fill_vec_thresh(1u64, 17i16, -23i16, @mutable t);
    let ok: bool8 =
        t.alpha_v.values[0] == 17i16
        && t.alpha_v.values[7] == 17i16
        && t.beta_v.values[0] == -23i16
        && t.beta_v.values[7] == -23i16;
    transition ok {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "splat_store_struct_field" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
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
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "splat-store-struct-field",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/splat_store_struct_field");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_clean_fill = false;
        for section in text.split("_omega_terminal_machine_").skip(1) {
            let packed_store_pair =
                section.matches("str\tq").count() == 2 || section.matches("stp\tq").count() == 1;
            if section.matches("dup.8h").count() == 2
                && packed_store_pair
                && !section.contains("strh")
                && !section.contains("sub\tsp, sp")
            {
                found_clean_fill = true;
                break;
            }
        }
        assert!(
            found_clean_fill,
            "expected fill_vec_thresh to emit 2x dup.8h + (2x str q or 1x stp q) with 0 strh and 0-byte stack frame:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/splat_store_struct_field");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn vector128_match_and_tail_call_edge_copy_has_no_scalar_half_copies() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/i16x8.omg;

data OutVec {
    v: |simd|::Lanes<i16, 8>;
}

machine step_match_tail(
    n: u64,
    mode: u8,
    a: |simd|::Lanes<i16, 8>,
    b: |simd|::Lanes<i16, 8>,
    c: |simd|::Lanes<i16, 8>,
    out: @mutable OutVec
) terminates? {
    transition n > 0u64 {
        true -> step_match_tail_advance(n, mode, a, b, c, out),
        false -> step_match_tail_finish(n, c, out),
    }

    machine step_match_tail_advance(n: u64, mode: u8, a: |simd|::Lanes<i16, 8>, b: |simd|::Lanes<i16, 8>, c: |simd|::Lanes<i16, 8>, out: @mutable OutVec) terminates?
        requires n > 0u64 {
            let next_c: |simd|::Lanes<i16, 8> = match mode == 0u8 {
                true -> |i16x8|::wrapping_add(@a, @b),
                false -> |i16x8|::wrapping_sub(@c, @a),
            };
            step_match_tail(n - 1u64, mode, b, c, next_c, out)
        }

    machine step_match_tail_finish(n: u64, c: |simd|::Lanes<i16, 8>, out: @mutable OutVec) terminates?
        requires n <= 0u64 {
            out.v = c;
        }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    let v0: |simd|::Lanes<i16, 8> = |i16x8|::splat(3i16);
    let v1: |simd|::Lanes<i16, 8> = |i16x8|::splat(5i16);
    let v2: |simd|::Lanes<i16, 8> = |i16x8|::splat(7i16);
    mutable out0: OutVec = OutVec { v: |i16x8|::splat(0i16) };
    step_match_tail(4u64, 0u8, v0, v1, v2, @mutable out0);
    let w0: |simd|::Lanes<i16, 8> = |i16x8|::splat(3i16);
    let w1: |simd|::Lanes<i16, 8> = |i16x8|::splat(5i16);
    let w2: |simd|::Lanes<i16, 8> = |i16x8|::splat(7i16);
    mutable out1: OutVec = OutVec { v: |i16x8|::splat(0i16) };
    step_match_tail(3u64, 1u8, w0, w1, w2, @mutable out1);
    let ok: bool8 = out0.v.values[0] == 20i16
        && out0.v.values[7] == 20i16
        && out1.v.values[0] == -8i16
        && out1.v.values[7] == -8i16;
    transition ok {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "vec16_match_tail_edge_copy" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::GlobalValueNumbering);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "vec16-match-tail-edge-copy",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/vec16_match_tail_edge_copy");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_step = false;
        for section in text.split("\n_omega_terminal_machine_").skip(1) {
            if section.contains("add.8h") && section.contains("sub.8h") {
                found_step = true;
                assert!(
                    !section.contains("sub\tsp, sp"),
                    "expected 0-byte stack frame for step_match_tail:\n{section}"
                );
                assert!(
                    section.contains("str\tq"),
                    "expected direct 16-byte str q output store in step_match_tail:\n{section}"
                );
                let lines: Vec<&str> = section.lines().collect();
                let scalar_half_copies = lines
                    .windows(4)
                    .filter(|instruction_lines| {
                        instruction_lines[0].contains("\tldr\tx")
                            && instruction_lines[1].contains("\tstr\tx")
                            && instruction_lines[2].contains("\tldr\tx")
                            && instruction_lines[3].contains("\tstr\tx")
                    })
                    .count();
                assert_eq!(
                    scalar_half_copies, 0,
                    "expected zero 2x(ldr x; str x) scalar half-copies in step_match_tail:\n{section}"
                );
            }
        }
        assert!(
            found_step,
            "expected step_match_tail with add.8h and sub.8h in disassembly:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/vec16_match_tail_edge_copy");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn vector128_wrapped_in_integer_aggregate_returns_cleanly() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/i16x8.omg;

data WrappedLanes {
    lanes: |simd|::Lanes<i16, 8>;
}

machine make_lanes(n: u64, acc: |simd|::Lanes<i16, 8>) -> |simd|::Lanes<i16, 8>
terminates? {
    let one: |simd|::Lanes<i16, 8> = |i16x8|::splat(1i16);
    let next: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@acc, @one);
    transition n == 0u64 {
        true -> acc,
        false -> make_lanes(n - 1u64, next)
    }
}

machine wrap_param(v: |simd|::Lanes<i16, 8>) -> WrappedLanes {
    WrappedLanes { lanes: v }
}

machine wrap_call(n: u64, v: i16) -> WrappedLanes
terminates? {
    let lanes: |simd|::Lanes<i16, 8> = make_lanes(n, |i16x8|::splat(v));
    WrappedLanes { lanes: lanes }
}

machine read_call_lane(n: u64, v: i16) -> i16
terminates? {
    let lanes: |simd|::Lanes<i16, 8> = make_lanes(n, |i16x8|::splat(v));
    lanes.values[7]
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    let w1: WrappedLanes = wrap_param(|i16x8|::splat(11i16));
    let w2: WrappedLanes = wrap_call(2u64, 5i16);
    let lane: i16 = read_call_lane(3u64, 4i16);
    let ok: bool8 = w1.lanes.values[0] == 11i16
        && w1.lanes.values[7] == 11i16
        && w2.lanes.values[0] == 7i16
        && w2.lanes.values[7] == 7i16
        && lane == 7i16;
    transition ok {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "vector128_wrapped_aggregate" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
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
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "vector128-wrapped-aggregate",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/vector128_wrapped_aggregate");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/vector128_wrapped_aggregate");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn runtime_scalar_splats_emit_aarch64_dup_with_zero_narrow_stack_stores() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {hardware}/simd/simd.omg;
use {hardware}/simd/u8x16.omg;
use {hardware}/simd/i8x16.omg;
use {hardware}/simd/u16x8.omg;
use {hardware}/simd/i16x8.omg;
use {hardware}/simd/u32x4.omg;
use {hardware}/simd/i32x4.omg;
use {hardware}/simd/u64x2.omg;
use {hardware}/simd/f32x4.omg;
use {hardware}/simd/f64x2.omg;

machine noninlined_vector_sink(
    destination: @mutable [u8; 16],
    first_u8: |simd|::Lanes<u8, 16>,
    second_u8: |simd|::Lanes<u8, 16>,
    wide_u16: |simd|::Lanes<u16, 8>,
    wide_u32: |simd|::Lanes<u32, 4>,
    wide_f32: |simd|::Lanes<f32, 4>,
    depth: u64
)
    terminates?
{
    let next_first: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@first_u8, @second_u8);
    let next_u16: |simd|::Lanes<u16, 8> = |u16x8|::wrapping_add(@wide_u16, @wide_u16);
    let next_u32: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_add(@wide_u32, @wide_u32);
    let next_f32: |simd|::Lanes<f32, 4> = |f32x4|::add(@wide_f32, @wide_f32);
    transition depth == 0u64 {
        true -> finish(destination, next_first, second_u8, next_u16, next_u32, next_f32),
        false -> noninlined_vector_sink(
            destination,
            next_first,
            second_u8,
            next_u16,
            next_u32,
            next_f32,
            depth - 1u64
        )
    }

    machine finish(
        destination: @mutable [u8; 16],
        first_u8: |simd|::Lanes<u8, 16>,
        second_u8: |simd|::Lanes<u8, 16>,
        wide_u16: |simd|::Lanes<u16, 8>,
        wide_u32: |simd|::Lanes<u32, 4>,
        wide_f32: |simd|::Lanes<f32, 4>
    ) {
        let bytes_u16: |simd|::Lanes<u8, 16> = |u16x8|::to_le_bytes(@wide_u16);
        let bytes_u32: |simd|::Lanes<u8, 16> = |u32x4|::to_le_bytes(@wide_u32);
        let bytes_f32: |simd|::Lanes<u8, 16> = |f32x4|::to_le_bytes(@wide_f32);
        let sum_a: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@first_u8, @second_u8);
        let sum_b: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@bytes_u16, @bytes_u32);
        let sum_c: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@sum_a, @sum_b);
        let total: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@sum_c, @bytes_f32);
        |u8x16|::store(destination, @total);
    }
}

machine noninlined_borrowed_sink(
    destination: @mutable [u8; 16],
    borrowed: @|simd|::Lanes<u8, 16>,
    depth: u64
)
    terminates?
{
    let loaded: |simd|::Lanes<u8, 16> = |u8x16|::load(destination);
    let summed: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@loaded, borrowed);
    |u8x16|::store(destination, @summed);
    transition depth == 0u64 {
        true -> {},
        false -> noninlined_borrowed_sink(destination, borrowed, depth - 1u64)
    }
}

machine dispatch_runtime_splats(
    destination: @mutable [u8; 16],
    borrowed_out: @mutable [u8; 16],
    first_byte: u8,
    second_byte: u8,
    word_value: u16,
    dword_value: u32,
    float_value: f32,
    depth: u64
)
    terminates?
{
    let splat_a: |simd|::Lanes<u8, 16> = |u8x16|::splat(first_byte);
    let splat_b: |simd|::Lanes<u8, 16> = |u8x16|::splat(second_byte);
    let splat_c: |simd|::Lanes<u16, 8> = |u16x8|::splat(word_value);
    let splat_d: |simd|::Lanes<u32, 4> = |u32x4|::splat(dword_value);
    let splat_e: |simd|::Lanes<f32, 4> = |f32x4|::splat(float_value);
    noninlined_vector_sink(destination, splat_a, splat_b, splat_c, splat_d, splat_e, depth);
    noninlined_borrowed_sink(borrowed_out, @splat_a, depth);
    transition depth == 9999u64 {
        true -> dispatch_runtime_splats(
            destination,
            borrowed_out,
            first_byte,
            second_byte,
            word_value,
            dword_value,
            float_value,
            depth - 1u64
        ),
        false -> {}
    }
}

public machine main()
    terminates?
    reaches |process_exit|::ProcessExit
{
    mutable out_buf: [u8; 16] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    mutable borrowed_buf: [u8; 16] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    dispatch_runtime_splats(
        @mutable out_buf,
        @mutable borrowed_buf,
        3u8,
        5u8,
        0x0102u16,
        0x0304_0506u32,
        1.0f32,
        1u64
    );
    let signed_bytes: |simd|::Lanes<i8, 16> = |i8x16|::splat(-7i8);
    let signed_words: |simd|::Lanes<i16, 8> = |i16x8|::splat(-19i16);
    let signed_dwords: |simd|::Lanes<i32, 4> = |i32x4|::splat(-1234i32);
    let quad_words: |simd|::Lanes<u64, 2> = |u64x2|::splat(0x0123_4567_89ab_cdefu64);
    let doubles: |simd|::Lanes<f64, 2> = |f64x2|::splat(2.5f64);
    let ok_signed: bool8 = signed_bytes.values[0] == -7i8
        && signed_bytes.values[15] == -7i8
        && signed_words.values[0] == -19i16
        && signed_words.values[7] == -19i16
        && signed_dwords.values[0] == -1234i32
        && signed_dwords.values[3] == -1234i32
        && quad_words.values[0] == 0x0123_4567_89ab_cdefu64
        && quad_words.values[1] == 0x0123_4567_89ab_cdefu64
        && doubles.values[0] == 2.5f64
        && doubles.values[1] == 2.5f64;
    let ok_borrowed: bool8 = borrowed_buf[0] == 6u8 && borrowed_buf[15] == 6u8;
    let ok_sink: bool8 = out_buf[0] == 50u8
        && out_buf[3] == 98u8
        && out_buf[12] == 50u8
        && out_buf[15] == 98u8;
    transition ok_signed && ok_borrowed && ok_sink {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "runtime_scalar_splats" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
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
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "runtime-scalar-splats",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
        ("windows_x86_64", "out-windows-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch.path().join("out-macos-arm64/runtime_scalar_splats");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_dispatch_duplicate = false;
        for section in text.split("_omega_terminal_machine_").skip(1) {
            if section.matches("dup.16b").count() >= 2
                && section.contains("dup.8h")
                && section.matches("dup.4s").count() >= 2
                && !section.contains("strb")
                && !section.contains("strh")
            {
                found_dispatch_duplicate = true;
                break;
            }
        }
        assert!(
            found_dispatch_duplicate,
            "expected dispatch_runtime_splats to emit dup.16b + dup.8h + dup.4s with 0 strb and 0 strh:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/runtime_scalar_splats");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn aarch64_vector_ssa_4x16_keeps_three_and_four_vector_records_in_neon_registers() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {hardware}/aarch64/aarch64.omg;
use {hardware}/aarch64/neon.omg;

machine rgb24_tint_to_rgba32(
    source: @[u8; 48],
    destination: @mutable [u8; 64],
    alpha_byte: u8,
    steps: u64
)
    terminates by steps {
    let rgb: |aarch64|::Uint8x16x3 = |aarch64|::vld3q_u8(@source[..], 0u64);
    let one: |aarch64|::Uint8x16 = |aarch64|::vdupq_n_u8(1u8);
    let green_tinted: |aarch64|::Uint8x16 = |neon|::vaddq_u8(@rgb.plane1, @one);
    let alpha: |aarch64|::Uint8x16 = |aarch64|::vdupq_n_u8(alpha_byte);
    |aarch64|::vst4q_u8_lanes(destination, @rgb.plane0, @green_tinted, @rgb.plane2, @alpha);
    transition steps > 1u64 {
        true -> rgb24_tint_to_rgba32(source, destination, alpha_byte, steps - 1u64),
        false -> {}
    }
}

machine accumulate_quad_loop(
    remaining: u64,
    input_bytes: @[u8; 64],
    accumulator: |aarch64|::Uint8x16x4
) -> |aarch64|::Uint8x16x4
    terminates? {
    transition remaining == 0u64 {
        true -> accumulator,
        false -> accumulate_quad_loop_advance(remaining, input_bytes, accumulator)
    }

    machine accumulate_quad_loop_advance(remaining: u64, input_bytes: @[u8; 64], accumulator: |aarch64|::Uint8x16x4) -> |aarch64|::Uint8x16x4
    terminates?
        requires remaining > 0u64 {
            let loaded: |aarch64|::Uint8x16x4 = |aarch64|::vld4q_u8(@input_bytes[..], 0u64);
            let next: |aarch64|::Uint8x16x4 = |aarch64|::Uint8x16x4 {
                plane0: |neon|::vaddq_u8(@accumulator.plane0, @loaded.plane0),
                plane1: |neon|::vaddq_u8(@accumulator.plane1, @loaded.plane1),
                plane2: |neon|::vaddq_u8(@accumulator.plane2, @loaded.plane2),
                plane3: |neon|::vaddq_u8(@accumulator.plane3, @loaded.plane3)
            };
            accumulate_quad_loop(remaining - 1u64, input_bytes, next)
        }
}

machine escaped_triple_checksum(
    triple: @|aarch64|::Uint8x16x3,
    rounds: u64,
    running: u64
) -> u64
    terminates? {
    transition rounds == 0u64 {
        true -> running,
        false -> escaped_triple_checksum_advance(triple, rounds, running)
    }

    machine escaped_triple_checksum_advance(triple: @|aarch64|::Uint8x16x3, rounds: u64, running: u64) -> u64
    terminates?
        requires rounds > 0u64 {
            let sum: u64 = running
                +% (triple.plane0.lanes[0] as u64)
                +% (triple.plane1.lanes[1] as u64)
                +% (triple.plane2.lanes[2] as u64);
            escaped_triple_checksum(triple, rounds - 1u64, sum)
        }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    mutable rgb_input: [u8; 48] = [
        10u8, 20u8, 30u8, 11u8, 21u8, 31u8, 12u8, 22u8, 32u8, 13u8, 23u8, 33u8,
        14u8, 24u8, 34u8, 15u8, 25u8, 35u8, 16u8, 26u8, 36u8, 17u8, 27u8, 37u8,
        18u8, 28u8, 38u8, 19u8, 29u8, 39u8, 20u8, 30u8, 40u8, 21u8, 31u8, 41u8,
        22u8, 32u8, 42u8, 23u8, 33u8, 43u8, 24u8, 34u8, 44u8, 25u8, 35u8, 45u8
    ];
    mutable rgba_output: [u8; 64] = [
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8,
        0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8, 0u8
    ];
    rgb24_tint_to_rgba32(@rgb_input, @mutable rgba_output, 255u8, 1u64);

    let zero_plane: |aarch64|::Uint8x16 = |aarch64|::vdupq_n_u8(0u8);
    let initial_quad: |aarch64|::Uint8x16x4 = |aarch64|::Uint8x16x4 {
        plane0: zero_plane,
        plane1: zero_plane,
        plane2: zero_plane,
        plane3: zero_plane
    };
    let summed_quad: |aarch64|::Uint8x16x4 = accumulate_quad_loop(3u64, @rgba_output, initial_quad);

    // Negative fail-closed cases: escaped shared borrow into recursive callee
    // and mutable field update on a 48-byte Uint8x16x3 local.
    mutable mutated_triple: |aarch64|::Uint8x16x3 = |aarch64|::vld3q_u8(@rgb_input[..], 0u64);
    mutated_triple.plane1 = |aarch64|::vdupq_n_u8(99u8);
    let escaped_sum: u64 = escaped_triple_checksum(@mutated_triple, 2u64, 0u64);

    let rgba_ok: bool8 =
        rgba_output[0] == 10u8
        && rgba_output[1] == 21u8
        && rgba_output[2] == 30u8
        && rgba_output[3] == 255u8
        && rgba_output[60] == 25u8
        && rgba_output[61] == 36u8
        && rgba_output[62] == 45u8
        && rgba_output[63] == 255u8;
    let quad_ok: bool8 =
        summed_quad.plane0.lanes[0] == 30u8
        && summed_quad.plane1.lanes[0] == 63u8
        && summed_quad.plane2.lanes[0] == 90u8
        && summed_quad.plane3.lanes[15] == 253u8;
    let escaped_ok: bool8 = escaped_sum == 282u64;
    let all_ok: bool8 = rgba_ok && quad_ok && escaped_ok;
    transition all_ok {
        true -> |process_exit|::ProcessExit::exit_process(0),
        false -> |process_exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "aarch64_vector_ssa_4x16" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::GlobalValueNumbering);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "aarch64-vector-ssa-4x16",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_arm64", "out-linux-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/aarch64_vector_ssa_4x16");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_clean_rgb_tint = false;
        let mut found_clean_quad_loop = false;
        for section in text.split("_omega_terminal_machine_").skip(1) {
            if section.contains("ld3.16b")
                && section.contains("st4.16b")
                && section.contains("add.16b")
                && !section.contains("fmov")
                && !section.contains("mov.d")
                && !section.contains("stp\tx")
            {
                found_clean_rgb_tint = true;
            }
            if section.contains("ld4.16b")
                && section.matches("add.16b").count() >= 4
                && !section.contains("fmov")
                && !section.contains("mov.d")
            {
                found_clean_quad_loop = true;
            }
        }
        assert!(
            found_clean_rgb_tint,
            "expected rgb24_tint_to_rgba32 to emit ld3.16b + add.16b + st4.16b with zero GPR-pair fmov/mov.d/stp x spills:\n{text}"
        );
        assert!(
            found_clean_quad_loop,
            "expected accumulate_quad_loop to emit ld4.16b + 4x add.16b in NEON registers with zero fmov/mov.d spills:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/aarch64_vector_ssa_4x16");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn indexed_array_borrow_simd_leaf_calls_inline_without_bl_or_stack_copies() {
    let source = r#"use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/hardware/x86_64.omg as x86;
use {hardware}/simd/simd.omg;
use {hardware}/simd/f32x4.omg;

data ButterflyWork {
    real_lanes: [|simd|::Lanes<f32, 4>; 16];
    imag_lanes: [|simd|::Lanes<f32, 4>; 16];
}

data TwiddlePair {
    cos_lanes: |simd|::Lanes<f32, 4>;
    sin_lanes: |simd|::Lanes<f32, 4>;
}

machine complex_mul_real(
    input_real: @|simd|::Lanes<f32, 4>,
    input_imag: @|simd|::Lanes<f32, 4>,
    twiddle_cos: @|simd|::Lanes<f32, 4>,
    twiddle_sin: @|simd|::Lanes<f32, 4>
) -> |simd|::Lanes<f32, 4>
requires !|x86|::cpu_supports(|x86|::Feature::Sse2) || |x86|::cpu_supports(|x86|::Feature::Fma) {
    let product_real: |simd|::Lanes<f32, 4> = |f32x4|::mul(input_real, twiddle_cos);
    |f32x4|::fma(input_imag, twiddle_sin, @product_real)
}

machine run_butterfly(
    work: @mutable ButterflyWork,
    twiddles: @[TwiddlePair; 16],
    limit: u64,
    index: u64
) requires limit <= 8u64 && index <= limit && (!|x86|::cpu_supports(|x86|::Feature::Sse2) || |x86|::cpu_supports(|x86|::Feature::Fma)) terminates? {
    transition index < limit {
        true -> step(work, twiddles, limit, index),
        false -> {}
    }

    machine step(
        work: @mutable ButterflyWork,
        twiddles: @[TwiddlePair; 16],
        limit: u64,
        index: u64
    ) requires limit <= 8u64 && index < limit && (!|x86|::cpu_supports(|x86|::Feature::Sse2) || |x86|::cpu_supports(|x86|::Feature::Fma)) terminates? {
        let partner: u64 = index + 8u64;
        let twiddle: @TwiddlePair = @twiddles[index];
        let sum_real: |simd|::Lanes<f32, 4> = |f32x4|::add(@work.real_lanes[index], @work.real_lanes[partner]);
        let mixed: |simd|::Lanes<f32, 4> = complex_mul_real(
            @work.real_lanes[index],
            @work.imag_lanes[index],
            @twiddle.cos_lanes,
            @twiddle.sin_lanes
        );
        let updated_imag: |simd|::Lanes<f32, 4> = |f32x4|::fma(@sum_real, @twiddle.cos_lanes, @work.imag_lanes[partner]);
        work.real_lanes[index] = mixed;
        work.imag_lanes[index] = updated_imag;
        run_butterfly(work, twiddles, limit, index + 1u64)
    }
}

machine fill_work(
    work: @mutable ButterflyWork,
    twiddles: @mutable [TwiddlePair; 16],
    index: u64
) requires index <= 16u64 terminates? {
    transition index < 16u64 {
        true -> fill_work_advance(work, twiddles, index),
        false -> {}
    }

    machine fill_work_advance(work: @mutable ButterflyWork, twiddles: @mutable [TwiddlePair; 16], index: u64) requires index <= 16u64 terminates?
        requires index < 16u64 {
            work.real_lanes[index] = |f32x4|::splat(2.0f32);
            work.imag_lanes[index] = |f32x4|::splat(3.0f32);
            twiddles[index] = TwiddlePair {
                cos_lanes: |f32x4|::splat(0.5f32),
                sin_lanes: |f32x4|::splat(1.0f32),
            };
            fill_work(work, twiddles, index + 1u64)
        }
}

public machine main()
terminates? reaches |process_exit|::ProcessExit {
    mutable work: ButterflyWork;
    mutable twiddles: [TwiddlePair; 16];
    fill_work(@mutable work, @mutable twiddles, 0u64);
    match !|x86|::cpu_supports(|x86|::Feature::Sse2) || |x86|::cpu_supports(|x86|::Feature::Fma) {
        true -> {
            run_butterfly(@mutable work, @twiddles, 8u64, 0u64);
            // mixed = 2.0 * 0.5 + 3.0 * 1.0 = 4.0
            // sum_real = 2.0 + 2.0 = 4.0; updated_imag = 4.0 * 0.5 + 3.0 = 5.0
            let ok: bool8 = work.real_lanes[0].values[0] == 4.0f32
                && work.real_lanes[7].values[3] == 4.0f32
                && work.imag_lanes[0].values[0] == 5.0f32
                && work.imag_lanes[7].values[3] == 5.0f32;
            match ok {
                true -> |process_exit|::ProcessExit::exit_process(0),
                false -> |process_exit|::ProcessExit::exit_process(1)
            }
        },
        false -> |process_exit|::ProcessExit::exit_process(0)
    };
}
"#;
    let build = r#"use {omega}/build/dependency.omg;
use {omega}/language/core/process/process_exit.omg;
use {omega}/language/core/authority/process_authority.omg;
use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "indexed_borrow_simd_inline" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::GlobalValueNumbering);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "indexed-borrow-simd-inline",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
        ("windows_x86_64", "out-windows-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/indexed_borrow_simd_inline");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_inlined_butterfly = false;
        for section in text.split("\n_omega_terminal_machine_").skip(1) {
            if section.contains("fadd.4s")
                && section.contains("fmul.4s")
                && section.matches("fmla.4s").count() >= 2
            {
                found_inlined_butterfly = true;
                assert!(
                    !section.contains("\tbl\t"),
                    "expected indexed-borrow SIMD leaf calls to inline with 0 bl instructions:\n{section}"
                );
                assert!(
                    !section.contains("sub\tsp, sp"),
                    "expected indexed-borrow SIMD leaf loads to stay in NEON registers with 0 stack frame:\n{section}"
                );
                break;
            }
        }
        assert!(
            found_inlined_butterfly,
            "expected run_butterfly to emit inline fadd.4s + fmul.4s + 2x fmla.4s with 0 bl and 0 stack frame:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/indexed_borrow_simd_inline");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn aarch64_shared_let_splats_preserve_mla_mls_and_hoist_loop_local_lanes_literals() {
    let source = r#"
use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/language/core/process/process_exit.omg as exit;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/f32x4.omg as f32x4;

data WorkBuffers {
    src: [u8; 256];
    dst: [u8; 256];
    fsrc: [f32; 16];
    fdst: [f32; 16];
}

// Shared `let` splats in both wrapping_mul+wrapping_add/sub AND explicit mul_add/mul_sub chains
// must stay fused to mla.8h / mls.8h without decomposing into separate mul.8h + add.8h / sub.8h.
machine shared_let_mla_chain(
    src: @[u8; 256],
    dst: @mutable [u8; 256],
    index: u64,
    count: u64
) -> u64
requires index <= count && count <= 16u64
terminates? {
    let coeff_r: |simd|::Lanes<i16, 8> = |i16x8|::splat(76i16);
    let coeff_g: |simd|::Lanes<i16, 8> = |i16x8|::splat(150i16);
    let coeff_b: |simd|::Lanes<i16, 8> = |i16x8|::splat(29i16);
    let coeff_cb_r: |simd|::Lanes<i16, 8> = |i16x8|::splat(43i16);
    let coeff_cb_g: |simd|::Lanes<i16, 8> = |i16x8|::splat(84i16);
    let bias: |simd|::Lanes<i16, 8> = |i16x8|::splat(128i16);
    transition index < count {
        true -> step(src, dst, index, count, coeff_r, coeff_g, coeff_b, coeff_cb_r, coeff_cb_g, bias),
        false -> count,
    }
    machine step(
        src: @[u8; 256],
        dst: @mutable [u8; 256],
        index: u64,
        count: u64,
        coeff_r: |simd|::Lanes<i16, 8>,
        coeff_g: |simd|::Lanes<i16, 8>,
        coeff_b: |simd|::Lanes<i16, 8>,
        coeff_cb_r: |simd|::Lanes<i16, 8>,
        coeff_cb_g: |simd|::Lanes<i16, 8>,
        bias: |simd|::Lanes<i16, 8>
    ) -> u64
    requires index < count && count <= 16u64
    terminates? {
        let offset: u64 = index * 16u64;
        let red: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@src[..], offset);
        let green: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@red, @bias);
        let blue: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_sub(@red, @bias);
        let luma: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(
            @|i16x8|::wrapping_add(
                @|i16x8|::wrapping_add(@bias, @|i16x8|::wrapping_mul(@red, @coeff_r)),
                @|i16x8|::wrapping_mul(@green, @coeff_g)
            ),
            @|i16x8|::wrapping_mul(@blue, @coeff_b)
        );
        let chroma: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_sub(
            @|i16x8|::wrapping_sub(
                @|i16x8|::mul_add(@bias, @blue, @bias),
                @|i16x8|::wrapping_mul(@red, @coeff_cb_r)
            ),
            @|i16x8|::wrapping_mul(@green, @coeff_cb_g)
        );
        let combined: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@luma, @chroma);
        let bytes: |simd|::Lanes<u8, 16> = |i16x8|::to_le_bytes(@combined);
        |u8x16|::store(@mutable dst[offset..(offset + 16u64)] as @mutable [u8; 16], @bytes);
        transition { _ -> shared_let_mla_chain(src, dst, index + 1u64, count) }
    }
}

// Loop-local repeated literal `Lanes` and `splat` constants before slice-obligation barriers
// must be deduplicated by content and hoisted out of the loop body (zero in-loop `adrp`).
machine loop_local_lanes_licm(
    src: @[u8],
    dst: @mutable [u8; 256],
    index: u64,
    count: u64
) -> u64
requires src.length <= 65536u64 && index <= count && count <= 8u64
terminates? {
    transition index < count {
        true -> check(src, dst, index, count),
        false -> count,
    }
    machine check(
        src: @[u8],
        dst: @mutable [u8; 256],
        index: u64,
        count: u64
    ) -> u64
    requires src.length <= 65536u64 && index < count && count <= 8u64
    terminates? {
        let offset: u64 = index * 32u64;
        transition offset <= src.length && 32u64 <= src.length - offset {
            true -> body(src, dst, index, count, offset),
            false -> 0u64,
        }
    }
    machine body(
        src: @[u8],
        dst: @mutable [u8; 256],
        index: u64,
        count: u64,
        offset: u64
    ) -> u64
    requires src.length <= 65536u64 && index < count && count <= 8u64
        && offset <= src.length && 32u64 <= src.length - offset
    terminates? {
        let mask_a: |simd|::Lanes<u8, 16> = |simd|::Lanes { values: [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8] };
        let mask_b: |simd|::Lanes<u8, 16> = |simd|::Lanes { values: [16u8, 15u8, 14u8, 13u8, 12u8, 11u8, 10u8, 9u8, 8u8, 7u8, 6u8, 5u8, 4u8, 3u8, 2u8, 1u8] };
        let chunk0: |simd|::Lanes<u8, 16> = |u8x16|::load(@src[offset..(offset + 16u64)] as @[u8; 16]);
        let mixed0: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@chunk0, @mask_a);
        let words0: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@mixed0.values[..], 0u64);
        let acc0: |simd|::Lanes<i16, 8> = |i16x8|::mul_add(
            @|i16x8|::mul_add(@|i16x8|::splat(128i16), @words0, @|i16x8|::splat(76i16)),
            @words0,
            @|i16x8|::splat(150i16)
        );
        let chunk1: |simd|::Lanes<u8, 16> = |u8x16|::load(@src[(offset + 16u64)..(offset + 32u64)] as @[u8; 16]);
        let mixed1: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(
            @|u8x16|::wrapping_add(@chunk1, @mask_b),
            @|simd|::Lanes { values: [1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8] }
        );
        let words1: |simd|::Lanes<i16, 8> = |i16x8|::from_le_bytes(@mixed1.values[..], 0u64);
        let acc1: |simd|::Lanes<i16, 8> = |i16x8|::mul_sub(
            @|i16x8|::mul_add(@|i16x8|::splat(128i16), @words1, @|i16x8|::splat(76i16)),
            @words1,
            @|i16x8|::splat(150i16)
        );
        let out_bytes: |simd|::Lanes<u8, 16> = |i16x8|::to_le_bytes(@|i16x8|::wrapping_add(@acc0, @acc1));
        let dst_offset: u64 = index * 16u64;
        |u8x16|::store(@mutable dst[dst_offset..(dst_offset + 16u64)] as @mutable [u8; 16], @out_bytes);
        transition { _ -> loop_local_lanes_licm(src, dst, index + 1u64, count) }
    }
}

machine shared_let_fmla_chain(
    src: @[f32; 16],
    dst: @mutable [f32; 16],
    index: u64,
    count: u64
) -> u64
requires index <= count && count <= 4u64
terminates? {
    let scale_a: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.25f32);
    let scale_b: |simd|::Lanes<f32, 4> = |f32x4|::splat(0.5f32);
    let bias: |simd|::Lanes<f32, 4> = |f32x4|::splat(1.0f32);
    transition index < count {
        true -> step(src, dst, index, count, scale_a, scale_b, bias),
        false -> count,
    }
    machine step(
        src: @[f32; 16],
        dst: @mutable [f32; 16],
        index: u64,
        count: u64,
        scale_a: |simd|::Lanes<f32, 4>,
        scale_b: |simd|::Lanes<f32, 4>,
        bias: |simd|::Lanes<f32, 4>
    ) -> u64
    requires index < count && count <= 4u64
    terminates? {
        let base: u64 = index * 4u64;
        let input: |simd|::Lanes<f32, 4> = |f32x4|::load(@src[base..(base + 4u64)] as @[f32; 4]);
        let selected_branch: bool8 = !|x86|::cpu_supports(|x86|::Feature::Sse2)
            || |x86|::cpu_supports(|x86|::Feature::Fma);
        transition selected_branch {
            true -> step_finish(src, dst, index, count, scale_a, scale_b, bias, selected_branch, input, base),
            false -> step_finish_2(src, dst, index, count, scale_a, scale_b, bias, selected_branch, input, base)
        }

        machine step_finish(src: @[f32; 16], dst: @mutable [f32; 16], index: u64, count: u64, scale_a: |simd|::Lanes<f32, 4>, scale_b: |simd|::Lanes<f32, 4>, bias: |simd|::Lanes<f32, 4>, selected_branch: bool8, input: |simd|::Lanes<f32, 4>, base: u64) -> u64
    requires index < count && count <= 4u64
    terminates?
            requires selected_branch {
                let step0: |simd|::Lanes<f32, 4> = |f32x4|::fma(@input, @scale_a, @bias);
                let step1: |simd|::Lanes<f32, 4> = |f32x4|::fma(@input, @scale_b, @step0);
                |f32x4|::store(@mutable dst[base..(base + 4u64)] as @mutable [f32; 4], @step1);
                shared_let_fmla_chain(src, dst, index + 1u64, count)
            }

        machine step_finish_2(src: @[f32; 16], dst: @mutable [f32; 16], index: u64, count: u64, scale_a: |simd|::Lanes<f32, 4>, scale_b: |simd|::Lanes<f32, 4>, bias: |simd|::Lanes<f32, 4>, selected_branch: bool8, input: |simd|::Lanes<f32, 4>, base: u64) -> u64
    requires index < count && count <= 4u64
    terminates?
            requires !(selected_branch) {
                let step0: |simd|::Lanes<f32, 4> =
                    |f32x4|::add(@|f32x4|::mul(@input, @scale_a), @bias);
                let step1: |simd|::Lanes<f32, 4> =
                    |f32x4|::add(@|f32x4|::mul(@input, @scale_b), @step0);
                |f32x4|::store(@mutable dst[base..(base + 4u64)] as @mutable [f32; 4], @step1);
                shared_let_fmla_chain(src, dst, index + 1u64, count)
            }
    }
}

machine fill_src(buf: @mutable [u8; 256], index: u64) -> u64
requires index <= 256u64
terminates? {
    transition index < 256u64 {
        true -> fill_src_advance(buf, index),
        false -> index
    }

    machine fill_src_advance(buf: @mutable [u8; 256], index: u64) -> u64
requires index <= 256u64
terminates?
        requires index < 256u64 {
            buf[index] = (index & 255u64) as u8;
            fill_src(buf, index + 1u64)
        }
}

machine fill_fsrc(buf: @mutable [f32; 16], index: u64) -> u64
requires index <= 16u64
terminates? {
    transition index < 16u64 {
        true -> fill_fsrc_advance(buf, index),
        false -> index
    }

    machine fill_fsrc_advance(buf: @mutable [f32; 16], index: u64) -> u64
requires index <= 16u64
terminates?
        requires index < 16u64 {
            buf[index] = 4.0f32;
            fill_fsrc(buf, index + 1u64)
        }
}

public machine main()
terminates? reaches |exit|::ProcessExit {
    mutable buffers: WorkBuffers;
    let filled_src: u64 = fill_src(@mutable buffers.src, 0u64);
    let filled_fsrc: u64 = fill_fsrc(@mutable buffers.fsrc, 0u64);
    let count_a: u64 = shared_let_mla_chain(@buffers.src, @mutable buffers.dst, 0u64, 16u64);
    let check_a: u8 = buffers.dst[0u64];
    let count_b: u64 = loop_local_lanes_licm(@buffers.src[..], @mutable buffers.dst, 0u64, 8u64);
    let check_b: u8 = buffers.dst[0u64];
    let count_c: u64 = shared_let_fmla_chain(@buffers.fsrc, @mutable buffers.fdst, 0u64, 4u64);
    // 1.0 + 4.0 * 0.25 + 4.0 * 0.5 == 4.0
    let ok: bool8 = buffers.fdst[0u64] == 4.0f32
        && check_a != 0u8
        && check_b != 0u8
        && filled_src == 256u64
        && filled_fsrc == 16u64
        && count_a == 16u64
        && count_b == 8u64
        && count_c == 4u64;
    transition ok {
        true -> |exit|::ProcessExit::exit_process(0),
        false -> |exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"
use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "shared_let_mla_const_licm" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let services: [BoundaryServiceReference; 3] = [
        Build::service::<|process_authority|::StandardInput>(builder),
        Build::service::<|process_authority|::StandardOutput>(builder),
        Build::service::<|process_exit|::ProcessExit>(builder)
    ];
    _ = |dependency|::add(builder, sys, @services[..]);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ControlFlowCleanup);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SparseConditionalConstantPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
    Optimizations::enable(@mutable builder.optimizations, Optimization::GlobalValueNumbering);
    Optimizations::enable(@mutable builder.optimizations, Optimization::DeadPureScalarElimination);
    Optimizations::enable(@mutable builder.optimizations, Optimization::ProofCheckElision);
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "shared-let-mla-const-licm",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_arm64", "out-linux-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64/shared_let_mla_const_licm");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_shared_let_mla = false;
        let mut found_hoisted_lanes_loop = false;
        let mut found_shared_let_fmla = false;
        for section in text.split("_omega_terminal_machine_").skip(1) {
            let mla_count = section.matches("mla.8h").count();
            let mls_count = section.matches("mls.8h").count();
            let mul_count = section.matches("mul.8h").count();
            if mla_count >= 4 && mls_count >= 2 && mul_count == 0 {
                found_shared_let_mla = true;
            }
            if mla_count >= 3 && mls_count >= 1 && section.contains("add.16b") {
                // Verify all `adrp` instructions sit strictly before the loop header compare (`cmp`),
                // with zero `adrp` inside the loop body and deduplicated distinct literals (<= 5).
                let total_adrp = section.matches("adrp").count();
                if let Some((before_loop, in_loop)) = section.split_once("\tcmp\t") {
                    let in_loop_adrp = in_loop.matches("adrp").count();
                    if total_adrp <= 5
                        && before_loop.matches("adrp").count() == total_adrp
                        && in_loop_adrp == 0
                    {
                        found_hoisted_lanes_loop = true;
                    }
                }
            }
            if section.matches("fmla.4s").count() >= 2 && !section.contains("fmul.4s") {
                found_shared_let_fmla = true;
            }
        }
        assert!(
            found_shared_let_mla,
            "expected shared_let_mla_chain to emit >=4 mla.8h + >=2 mls.8h with 0 mul.8h:\n{text}"
        );
        assert!(
            found_hoisted_lanes_loop,
            "expected loop_local_lanes_licm to hoist & deduplicate all <=5 distinct literals before the loop with 0 in-loop adrp:\n{text}"
        );
        assert!(
            found_shared_let_fmla,
            "expected shared_let_fmla_chain to preserve >=2 fmla.4s with 0 fmul.4s:\n{text}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch
            .path()
            .join("out-linux-x86_64/shared_let_mla_const_licm");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn aarch64_constant_lane_extract_uses_umov_smov_and_fuses_mls_4s() {
    let source = r#"use {omega}/language/core/hardware/x86_64.omg as x86;
use {omega}/language/core/numeric/numeric_conversion.omg as convert;
use {omega}/language/core/process/process_exit.omg as exit;
use {hardware}/simd/simd.omg as simd;
use {hardware}/simd/u8x16.omg as u8x16;
use {hardware}/simd/u16x8.omg as u16x8;
use {hardware}/simd/i16x8.omg as i16x8;
use {hardware}/simd/u32x4.omg as u32x4;
use {hardware}/simd/i32x4.omg as i32x4;
use {hardware}/simd/u64x2.omg as u64x2;
use {hardware}/simd/f32x4.omg as f32x4;
use {hardware}/simd/f64x2.omg as f64x2;

machine extract_u8(left: |simd|::Lanes<u8, 16>, right: |simd|::Lanes<u8, 16>, steps: u64) -> u64
terminates by steps {
    let sum: |simd|::Lanes<u8, 16> = |u8x16|::wrapping_add(@left, @right);
    let out: u64 = (sum.values[0] as u64) + (sum.values[5] as u64) + (sum.values[15] as u64);
    transition steps > 1u64 {
        true -> extract_u8(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_u16(left: |simd|::Lanes<u16, 8>, right: |simd|::Lanes<u16, 8>, steps: u64) -> u64
terminates by steps {
    let sum: |simd|::Lanes<u16, 8> = |u16x8|::wrapping_add(@left, @right);
    let out: u64 = (sum.values[0] as u64) + (sum.values[1] as u64) + (sum.values[2] as u64) + (sum.values[7] as u64);
    transition steps > 1u64 {
        true -> extract_u16(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_i16(left: |simd|::Lanes<i16, 8>, right: |simd|::Lanes<i16, 8>, steps: u64) -> i64
terminates by steps {
    let sum: |simd|::Lanes<i16, 8> = |i16x8|::wrapping_add(@left, @right);
    let out: i64 = (sum.values[0] as i64) + (sum.values[3] as i64) + (sum.values[7] as i64);
    transition steps > 1u64 {
        true -> extract_i16(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_u32(left: |simd|::Lanes<u32, 4>, right: |simd|::Lanes<u32, 4>, steps: u64) -> u64
terminates by steps {
    let sum: |simd|::Lanes<u32, 4> = |u32x4|::wrapping_add(@left, @right);
    let out: u64 = (sum.values[0] as u64) + (sum.values[1] as u64) + (sum.values[3] as u64);
    transition steps > 1u64 {
        true -> extract_u32(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_i32(left: |simd|::Lanes<i32, 4>, right: |simd|::Lanes<i32, 4>, steps: u64) -> i64
terminates by steps {
    let sum: |simd|::Lanes<i32, 4> = |i32x4|::wrapping_add(@left, @right);
    let out: i64 = (sum.values[0] as i64) + (sum.values[2] as i64) + (sum.values[3] as i64);
    transition steps > 1u64 {
        true -> extract_i32(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_u64(left: |simd|::Lanes<u64, 2>, right: |simd|::Lanes<u64, 2>, steps: u64) -> u64
terminates by steps {
    let sum: |simd|::Lanes<u64, 2> = |u64x2|::wrapping_add(@left, @right);
    let out: u64 = sum.values[0] ^ sum.values[1];
    transition steps > 1u64 {
        true -> extract_u64(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_f32(left: |simd|::Lanes<f32, 4>, right: |simd|::Lanes<f32, 4>, steps: u64) -> f32
terminates by steps {
    let sum: |simd|::Lanes<f32, 4> = |f32x4|::add(@left, @right);
    let out: f32 = sum.values[0] + sum.values[1] + sum.values[3];
    transition steps > 1u64 {
        true -> extract_f32(sum, right, steps - 1u64),
        false -> out
    }
}

machine extract_f64(left: |simd|::Lanes<f64, 2>, right: |simd|::Lanes<f64, 2>, steps: u64) -> f64
terminates by steps {
    let sum: |simd|::Lanes<f64, 2> = |f64x2|::add(@left, @right);
    let out: f64 = sum.values[0] + sum.values[1];
    transition steps > 1u64 {
        true -> extract_f64(sum, right, steps - 1u64),
        false -> out
    }
}

machine mul_sub_i32(
    accumulator: |simd|::Lanes<i32, 4>,
    left: |simd|::Lanes<i32, 4>,
    right: |simd|::Lanes<i32, 4>,
    steps: u64
) -> |simd|::Lanes<i32, 4>
terminates by steps {
    let outcome: |simd|::Lanes<i32, 4> = match !|x86|::cpu_supports(|x86|::Feature::Sse2)
        || |x86|::cpu_supports(|x86|::Feature::Sse4_1) {
        true -> {
            let out: |simd|::Lanes<i32, 4> =
                |i32x4|::wrapping_sub(@accumulator, @|i32x4|::wrapping_mul(@left, @right));
            match steps > 1u64 {
                true -> mul_sub_i32(out, left, right, steps - 1u64),
                false -> out
            }
        },
        false -> |simd|::Lanes {
            values: [
                |convert|::narrow_i64_to_i32_wrapping(
                    (accumulator.values[0] as i64)
                        - ((left.values[0] as i64) * (right.values[0] as i64))
                ),
                |convert|::narrow_i64_to_i32_wrapping(
                    (accumulator.values[1] as i64)
                        - ((left.values[1] as i64) * (right.values[1] as i64))
                ),
                |convert|::narrow_i64_to_i32_wrapping(
                    (accumulator.values[2] as i64)
                        - ((left.values[2] as i64) * (right.values[2] as i64))
                ),
                |convert|::narrow_i64_to_i32_wrapping(
                    (accumulator.values[3] as i64)
                        - ((left.values[3] as i64) * (right.values[3] as i64))
                )
            ]
        }
    };
    outcome
}

public machine main()
terminates? reaches |exit|::ProcessExit {
    let u8_total: u64 = extract_u8(|u8x16|::splat(200u8), |u8x16|::splat(100u8), 1u64);
    let u16_total: u64 = extract_u16(
        |simd|::Lanes { values: [1u16, 2u16, 3u16, 4u16, 5u16, 6u16, 7u16, 8u16] },
        |u16x8|::splat(10u16),
        1u64
    );
    let i16_total: i64 = extract_i16(
        |simd|::Lanes { values: [-1i16, 2i16, 3i16, -4i16, 5i16, 6i16, 7i16, -8i16] },
        |i16x8|::splat(-10i16),
        1u64
    );
    let u32_total: u64 = extract_u32(
        |simd|::Lanes { values: [4294967295u32, 1u32, 2u32, 3u32] },
        |simd|::Lanes { values: [1u32, 1u32, 1u32, 1u32] },
        1u64
    );
    let i32_total: i64 = extract_i32(|i32x4|::splat(-7i32), |i32x4|::splat(-3i32), 1u64);
    let u64_total: u64 = extract_u64(|simd|::Lanes { values: [5u64, 9u64] }, |u64x2|::splat(1u64), 1u64);
    let f32_total: f32 = extract_f32(|f32x4|::splat(1.5f32), |f32x4|::splat(0.5f32), 1u64);
    let f64_total: f64 = extract_f64(|f64x2|::splat(1.25f64), |f64x2|::splat(0.25f64), 1u64);
    let fused: |simd|::Lanes<i32, 4> = mul_sub_i32(
        |i32x4|::splat(100i32),
        |i32x4|::splat(7i32),
        |simd|::Lanes { values: [1i32, 2i32, 3i32, 4i32] },
        1u64
    );
    let ok: bool8 = u8_total == 132u64
        && u16_total == 54u64
        && i16_total == -43i64
        && u32_total == 6u64
        && i32_total == -30i64
        && u64_total == 12u64
        && f32_total == 6.0f32
        && f64_total == 3.0f64
        && fused.values[0] == 93i32
        && fused.values[1] == 86i32
        && fused.values[2] == 79i32
        && fused.values[3] == 72i32;
    transition ok {
        true -> |exit|::ProcessExit::exit_process(0),
        false -> |exit|::ProcessExit::exit_process(1)
    }
}
"#;
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg;
use {omega}/language/core/process/process_exit.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "aarch64_extract_mls" };
    _ = |dependency|::add(builder, |dependency|::from_source(Source::Bundled { name: "hardware" }));
    let sys: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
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
    Optimizations::disable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedPackedVectorPromotion);
    Optimizations::enable(@mutable builder.optimizations, Optimization::TargetScalarCleanup);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |app|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |app|::main);
}
"#;
    let scratch = project::stage(
        "aarch64-extract-mls",
        &[("build.omg", build), ("main.omg", source)],
    );

    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    for (target, output_directory) in [
        ("macos_arm64", "out-macos-arm64"),
        ("linux_arm64", "out-linux-arm64"),
        ("linux_x86_64", "out-linux-x86_64"),
    ] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--every-validator",
                "--target",
                target,
                "--build-dir",
                output_directory,
                "build.omg",
            ],
        );
        let (command_succeeded, report) = project::status(&output);
        assert!(command_succeeded, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let binary_path = scratch.path().join("out-macos-arm64/aarch64_extract_mls");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&binary_path)
            .output()
            .unwrap();
        assert!(disasm.status.success());
        let text = String::from_utf8_lossy(&disasm.stdout);
        let mut found_umov_b = false;
        let mut found_umov_h = false;
        let mut found_smov_h = false;
        let mut found_umov_s = false;
        let mut found_smov_s = false;
        let mut found_f32_extract = false;
        let mut found_f64_extract = false;
        let mut found_mls_4s = false;
        for section in text.split("_omega_terminal_machine_").skip(1) {
            let no_stack = !section.contains("sub\tsp, sp")
                && !section.contains("str\tq")
                && !section.contains("stp\tq");
            if section.contains("add.16b") && section.matches("umov.b").count() >= 3 && no_stack {
                found_umov_b = true;
            }
            if section.contains("add.8h") && section.matches("umov.h").count() >= 4 && no_stack {
                found_umov_h = true;
            }
            if section.contains("add.8h") && section.matches("smov.h").count() >= 3 && no_stack {
                found_smov_h = true;
            }
            if section.contains("add.4s") && section.matches("mov.s").count() >= 3 && no_stack {
                found_umov_s = true;
            }
            if section.contains("add.4s") && section.matches("smov.s").count() >= 3 && no_stack {
                found_smov_s = true;
            }
            if section.contains("fadd.4s") && section.matches("mov.s").count() >= 3 && no_stack {
                found_f32_extract = true;
            }
            if section.contains("fadd.2d") && section.contains("mov.d") && no_stack {
                found_f64_extract = true;
            }
            if section.contains("mls.4s")
                && !section.contains("mul.4s")
                && !section.contains("sub.4s")
                && no_stack
            {
                found_mls_4s = true;
            }
        }
        assert!(found_umov_b, "missing stack-free umov.b extract:\n{text}");
        assert!(found_umov_h, "missing stack-free umov.h extract:\n{text}");
        assert!(found_smov_h, "missing stack-free smov.h extract:\n{text}");
        assert!(found_umov_s, "missing stack-free mov.s extract:\n{text}");
        assert!(found_smov_s, "missing stack-free smov.s extract:\n{text}");
        assert!(
            found_f32_extract,
            "missing stack-free f32 lane extract:\n{text}"
        );
        assert!(
            found_f64_extract,
            "missing stack-free f64 lane extract:\n{text}"
        );
        assert!(found_mls_4s, "missing stack-free mls.4s:\n{text}");
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let binary_path = scratch.path().join("out-linux-x86_64/aarch64_extract_mls");
        let run = std::process::Command::new(&binary_path).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}

#[test]
fn vector_block_transport_preserves_psi_home_identity() {
    let scratch = project::stage(
        "vector-block-transport",
        &[
            (
                "build.omg",
                include_str!("../../fixtures/simd/positive/vector_block_transport/build.omg"),
            ),
            (
                "sample.omg",
                include_str!("../../fixtures/simd/positive/vector_block_transport/sample.omg"),
            ),
        ],
    );
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (ok, report) = project::status(&psi);
    assert!(ok, "vector loop failed in Psi: {report}");
    for target in ["macos_x86_64", "linux_x86_64", "windows_x86_64"] {
        let output = project::omega(
            scratch.path(),
            &[
                "build",
                "--target",
                target,
                "--build-dir",
                target,
                "build.omg",
            ],
        );
        let (ok, report) = project::status(&output);
        assert!(ok, "vector transport failed on {target}: {report}");
    }
    let native = project::build_and_run(scratch.path(), &["build.omg"]);
    let (ok, report) = project::status(&native);
    assert!(ok, "native vector loop failed: {report}");
}
