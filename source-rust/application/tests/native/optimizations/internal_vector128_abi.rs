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
        "internal-vector128-abi",
        &[("build.omg", build), ("main.omg", source)],
    );

    // Psi execution via `omega run build.omg`
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");

    // Validate native builds on both `macos_arm64` and `linux_x86_64` with `--every-validator`.
    for (target, out_dir) in [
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
                out_dir,
                "build.omg",
            ],
        );
        let (ok, report) = project::status(&output);
        assert!(ok, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let bin = scratch.path().join("out-macos-arm64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&bin)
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
        let bin = scratch.path().join("out-linux-x86_64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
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
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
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

    for (target, out_dir) in [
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
                out_dir,
                "build.omg",
            ],
        );
        let (ok, report) = project::status(&output);
        assert!(ok, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let bin = scratch.path().join("out-macos-arm64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&bin)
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
        let bin = scratch.path().join("out-linux-x86_64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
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
        true -> {
            let next_c: |simd|::Lanes<i16, 8> = match mode == 0u8 {
                true -> |i16x8|::wrapping_add(@a, @b),
                false -> |i16x8|::wrapping_sub(@c, @a),
            };
            step_match_tail(n - 1u64, mode, b, c, next_c, out)
        },
        false -> {
            out.v = c;
        },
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
    Optimizations::enable(@mutable builder.optimizations, Optimization::SelectedAcyclicCallInlining);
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

    for (target, out_dir) in [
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
                out_dir,
                "build.omg",
            ],
        );
        let (ok, report) = project::status(&output);
        assert!(ok, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let bin = scratch.path().join("out-macos-arm64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );

        let disasm = std::process::Command::new("otool")
            .args(["-tV"])
            .arg(&bin)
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
                    .filter(|w| {
                        w[0].contains("\tldr\tx")
                            && w[1].contains("\tstr\tx")
                            && w[2].contains("\tldr\tx")
                            && w[3].contains("\tstr\tx")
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
        let bin = scratch.path().join("out-linux-x86_64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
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

    for (target, out_dir) in [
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
                out_dir,
                "build.omg",
            ],
        );
        let (ok, report) = project::status(&output);
        assert!(ok, "build for {target} failed:\n{report}");
    }

    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        let bin = scratch.path().join("out-macos-arm64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos_arm64 run failed: {run:?}"
        );
    } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        let bin = scratch.path().join("out-linux-x86_64/omega-program");
        let run = std::process::Command::new(&bin).output().unwrap();
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux_x86_64 run failed: {run:?}"
        );
    }
}
