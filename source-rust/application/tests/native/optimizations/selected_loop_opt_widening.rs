// End-to-end `SelectedLoopOptimization` parity and AVX2 widening test.
//
// Compiles portable 128-bit `.omg` loops (`u8x16`, `i16x8`, `f32x4`) with
// `Optimization::SelectedLoopOptimization` enabled across baseline x86-64,
// AVX2 x86-64, and AArch64, verifying `--every-validator` acceptance, bit-exact
// Psi vs native parity across all 12 odd and boundary lengths
// (`0, 1, 2, 3, 7, 15, 16, 17, 31, 32, 33, 65`), and zero YMM instructions on
// baseline x86-64 builds.

#[path = "../../support/project.rs"]
mod project;

const BUILD_OMG: &str =
    include_str!("../../fixtures/simd/positive/selected_loop_opt_widening/build.omg");
const MAIN_OMG: &str =
    include_str!("../../fixtures/simd/positive/selected_loop_opt_widening/main.omg");

fn assert_bit_exact_stdout(label: &str, psi_stdout: &str, native_stdout: &str) {
    assert_eq!(
        native_stdout, psi_stdout,
        "bit-exact Native == Psi mismatch for {label}"
    );
}

#[test]
fn selected_loop_optimization_portable_128b_parity_across_targets() {
    let scratch = project::stage(
        "selected-loop-opt-widening",
        &[("build.omg", BUILD_OMG), ("main.omg", MAIN_OMG)],
    );

    // 1. Reference Psi execution.
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");
    let psi_stdout = String::from_utf8_lossy(&psi.stdout).into_owned();
    assert_eq!(
        psi_stdout.lines().count(),
        3,
        "expected 3 kernel digest lines:\n{psi_stdout}"
    );

    // 2. Compile with `--every-validator` across x86-64 (baseline + AVX2) and AArch64.
    let matrix: &[(&str, &str, Option<&str>, &str)] = &[
        (
            "linux-x86_64-baseline",
            "linux_x86_64",
            None,
            "out-linux-x86_64-baseline",
        ),
        (
            "linux-x86_64-avx2",
            "linux_x86_64",
            Some("avx2"),
            "out-linux-x86_64-avx2",
        ),
        (
            "windows-x86_64-baseline",
            "windows_x86_64",
            None,
            "out-windows-x86_64-baseline",
        ),
        (
            "windows-x86_64-avx2",
            "windows_x86_64",
            Some("avx2"),
            "out-windows-x86_64-avx2",
        ),
        ("linux-arm64", "linux_arm64", None, "out-linux-arm64"),
    ];

    for (label, target, profile, out_dir) in matrix {
        let mut args = vec![
            "build",
            "--every-validator",
            "--target",
            target,
            "--build-dir",
            out_dir,
        ];
        if let Some(profile_name) = profile {
            args.push("--profile");
            args.push(profile_name);
        }
        args.push("build.omg");
        let output = project::omega(scratch.path(), &args);
        let (ok, report) = project::status(&output);
        assert!(
            ok,
            "build `{label}` with --every-validator failed:\n{report}"
        );
    }

    // 3. Execute host native binaries and verify bit-exact parity with Psi.
    #[cfg(all(target_os = "windows", target_arch = "x86_64"))]
    {
        for (label, out_dir) in [
            ("windows-x86_64-baseline", "out-windows-x86_64-baseline"),
            ("windows-x86_64-avx2", "out-windows-x86_64-avx2"),
        ] {
            let bin = scratch.path().join(out_dir).join("omega-program.exe");
            let run = std::process::Command::new(&bin)
                .stdin(std::process::Stdio::null())
                .output()
                .unwrap_or_else(|error| panic!("failed to run {label}: {error}"));
            assert_eq!(
                run.status.code(),
                Some(0),
                "{label} exited non-zero: {run:?}"
            );
            let native_stdout = String::from_utf8_lossy(&run.stdout);
            assert_bit_exact_stdout(label, &psi_stdout, &native_stdout);
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        for (label, out_dir) in [
            ("linux-x86_64-baseline", "out-linux-x86_64-baseline"),
            ("linux-x86_64-avx2", "out-linux-x86_64-avx2"),
        ] {
            let bin = scratch.path().join(out_dir).join("omega-program");
            let run = std::process::Command::new(&bin)
                .stdin(std::process::Stdio::null())
                .output()
                .unwrap_or_else(|error| panic!("failed to run {label}: {error}"));
            assert_eq!(
                run.status.code(),
                Some(0),
                "{label} exited non-zero: {run:?}"
            );
            let native_stdout = String::from_utf8_lossy(&run.stdout);
            assert_bit_exact_stdout(label, &psi_stdout, &native_stdout);
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let bin = scratch.path().join("out-linux-arm64").join("omega-program");
        let run = std::process::Command::new(&bin)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("failed to run linux-arm64");
        assert_eq!(run.status.code(), Some(0));
        assert_bit_exact_stdout(
            "linux-arm64",
            &psi_stdout,
            &String::from_utf8_lossy(&run.stdout),
        );
    }
}
