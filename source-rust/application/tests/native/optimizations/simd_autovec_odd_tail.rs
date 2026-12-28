// End-to-end SIMD / auto-vectorization & odd-tail loop torture suite.
//
// Exercises 42 kernels across `u8`, `i16`, `i32`, `u32`, `u64`, `f32`, `f64`
// (SAD, dot-product, min/max, bitwise ops, saturating/wrapping arithmetic,
// horizontal reductions, disjoint vs. aliasing slice transforms, strided
// gather/scatter, and explicit `Lanes<T, N>` + odd-tail loops) at all 20
// boundary lengths (`0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64,
// 65, 127, 128, 129`) with full optimizations and `--every-validator`,
// asserting bit-exact Native SIMD == Psi scalar output.

#[path = "../../support/project.rs"]
mod project;

const BUILD_OMG: &str =
    include_str!("../../fixtures/simd/positive/simd_autovec_odd_tail/build.omg");
const MAIN_OMG: &str = include_str!("../../fixtures/simd/positive/simd_autovec_odd_tail/main.omg");
const KERNELS_INT_OMG: &str =
    include_str!("../../fixtures/simd/positive/simd_autovec_odd_tail/kernels_int.omg");
const KERNELS_FLOAT_OMG: &str =
    include_str!("../../fixtures/simd/positive/simd_autovec_odd_tail/kernels_float.omg");
const KERNELS_SLICE_ALIAS_OMG: &str =
    include_str!("../../fixtures/simd/positive/simd_autovec_odd_tail/kernels_slice_alias.omg");

const EXPECTED_KERNEL_COUNT: usize = 42;

#[cfg(all(
    any(target_os = "linux", target_os = "macos"),
    any(target_arch = "x86_64", target_arch = "aarch64")
))]
fn assert_bit_exact_stdout(label: &str, psi_stdout: &str, native_stdout: &str) {
    if psi_stdout == native_stdout {
        return;
    }
    let psi_lines: Vec<&str> = psi_stdout.lines().collect();
    let native_lines: Vec<&str> = native_stdout.lines().collect();
    let mut diffs = String::new();
    let maximum_lines = psi_lines.len().max(native_lines.len());
    for line_index in 0..maximum_lines {
        let psi_line = psi_lines.get(line_index).copied().unwrap_or("<missing>");
        let native_line = native_lines.get(line_index).copied().unwrap_or("<missing>");
        if psi_line != native_line {
            diffs.push_str(&format!(
                "  line {line_index}: psi=`{psi_line}` vs {label}=`{native_line}`\n"
            ));
        }
    }
    panic!("bit-exact Native SIMD == Psi mismatch for {label}:\n{diffs}");
}

#[test]
fn simd_autovec_odd_tail_bit_exact_native_equals_psi() {
    let scratch = project::stage(
        "simd-autovec-odd-tail",
        &[
            ("build.omg", BUILD_OMG),
            ("main.omg", MAIN_OMG),
            ("kernels_int.omg", KERNELS_INT_OMG),
            ("kernels_float.omg", KERNELS_FLOAT_OMG),
            ("kernels_slice_alias.omg", KERNELS_SLICE_ALIAS_OMG),
        ],
    );

    // 1. Reference Psi scalar execution.
    let psi = project::omega(scratch.path(), &["run", "build.omg"]);
    let (psi_ok, psi_report) = project::status(&psi);
    assert!(psi_ok, "Psi run failed:\n{psi_report}");
    let psi_stdout = String::from_utf8_lossy(&psi.stdout).into_owned();
    let kernel_lines: Vec<&str> = psi_stdout.lines().collect();
    assert_eq!(
        kernel_lines.len(),
        EXPECTED_KERNEL_COUNT,
        "unexpected Psi output line count:\n{psi_stdout}"
    );

    // 2. Compile with full optimizations + `--every-validator` across x86-64 (SSE2, SSE4.1, AVX2)
    //    and AArch64 (NEON, NEON+DotProd).
    let matrix: &[(&str, &str, Option<&str>, &str)] = &[
        (
            "macos-x86_64-sse2",
            "macos_x86_64",
            Some("sse2"),
            "out-macos-x86_64-sse2",
        ),
        (
            "macos-x86_64-sse41",
            "macos_x86_64",
            None,
            "out-macos-x86_64-sse41",
        ),
        (
            "macos-x86_64-avx2",
            "macos_x86_64",
            Some("avx2"),
            "out-macos-x86_64-avx2",
        ),
        (
            "linux-x86_64-sse41",
            "linux_x86_64",
            None,
            "out-linux-x86_64-sse41",
        ),
        (
            "linux-x86_64-avx2",
            "linux_x86_64",
            Some("avx2"),
            "out-linux-x86_64-avx2",
        ),
        (
            "macos-arm64-neon",
            "macos_arm64",
            None,
            "out-macos-arm64-neon",
        ),
        (
            "linux-arm64-dotprod",
            "linux_arm64",
            Some("arm64_dotprod"),
            "out-linux-arm64-dotprod",
        ),
    ];

    for (label, target, profile, output_directory) in matrix {
        let mut arguments = vec![
            "build",
            "--every-validator",
            "--target",
            target,
            "--build-dir",
            output_directory,
        ];
        if let Some(profile_name) = profile {
            arguments.push("--profile");
            arguments.push(profile_name);
        }
        arguments.push("build.omg");
        let output = project::omega(scratch.path(), &arguments);
        let (command_succeeded, report) = project::status(&output);
        assert!(
            command_succeeded,
            "build `{label}` with --every-validator failed:\n{report}"
        );
    }

    // 3. Execute host native SIMD binaries and assert bit-exact agreement with Psi scalar.
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
    {
        for (label, output_directory, expected_simd_tokens) in [
            (
                "macos-x86_64-sse2",
                "out-macos-x86_64-sse2",
                &["padd", "pxor", "psadbw"][..],
            ),
            (
                "macos-x86_64-sse41",
                "out-macos-x86_64-sse41",
                &["padd", "pmulld", "psadbw"][..],
            ),
            (
                "macos-x86_64-avx2",
                "out-macos-x86_64-avx2",
                &["vpadd", "vpmulld", "vpsadbw", "ymm"][..],
            ),
        ] {
            let binary_path = scratch
                .path()
                .join(output_directory)
                .join("simd_autovec_odd_tail");
            let run = std::process::Command::new(&binary_path)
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

            // Verify actual SIMD instructions were emitted (not silently scalar).
            let disasm = std::process::Command::new("otool")
                .args(["-tV"])
                .arg(&binary_path)
                .stdin(std::process::Stdio::null())
                .output()
                .expect("otool -tV");
            assert!(disasm.status.success(), "otool failed for {label}");
            let text = String::from_utf8_lossy(&disasm.stdout);
            for token in expected_simd_tokens {
                assert!(
                    text.contains(token),
                    "expected SIMD instruction `{token}` in {label} disassembly"
                );
            }
        }
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        for (label, output_directory) in [
            ("linux-x86_64-sse41", "out-linux-x86_64-sse41"),
            ("linux-x86_64-avx2", "out-linux-x86_64-avx2"),
        ] {
            let binary_path = scratch
                .path()
                .join(output_directory)
                .join("simd_autovec_odd_tail");
            let run = std::process::Command::new(&binary_path)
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

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    {
        let binary_path = scratch
            .path()
            .join("out-macos-arm64-neon/simd_autovec_odd_tail");
        let run = std::process::Command::new(&binary_path)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("failed to run macos-arm64-neon");
        assert_eq!(
            run.status.code(),
            Some(0),
            "macos-arm64-neon failed: {run:?}"
        );
        let native_stdout = String::from_utf8_lossy(&run.stdout);
        assert_bit_exact_stdout("macos-arm64-neon", &psi_stdout, &native_stdout);
    }

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    {
        let binary_path = scratch
            .path()
            .join("out-linux-arm64-dotprod/simd_autovec_odd_tail");
        let run = std::process::Command::new(&binary_path)
            .stdin(std::process::Stdio::null())
            .output()
            .expect("failed to run linux-arm64-dotprod");
        assert_eq!(
            run.status.code(),
            Some(0),
            "linux-arm64-dotprod failed: {run:?}"
        );
        let native_stdout = String::from_utf8_lossy(&run.stdout);
        assert_bit_exact_stdout("linux-arm64-dotprod", &psi_stdout, &native_stdout);
    }
}
