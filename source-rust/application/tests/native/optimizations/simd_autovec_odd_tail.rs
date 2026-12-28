// End-to-end SIMD / auto-vectorization & odd-tail loop torture suite.
//
// Exercises 42 kernels across `u8`, `i16`, `i32`, `u32`, `u64`, `f32`, `f64`
// (SAD, dot-product, min/max, bitwise ops, saturating/wrapping arithmetic,
// horizontal reductions, disjoint vs. aliasing slice transforms, strided
// gather/scatter, and explicit `Lanes<T, N>` + odd-tail loops) at all 20
// boundary lengths (`0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64,
// 65, 127, 128, 129`) with full optimizations and `--every-validator`,
// asserting bit-exact Native SIMD == Psi scalar output.

#[path = "../../support/native_binary.rs"]
mod native_binary;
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
fn assert_bit_exact_native_case(
    scratch_directory: &std::path::Path,
    label: &str,
    output_directory: &str,
    psi_stdout: &str,
) -> std::path::PathBuf {
    let executable_path = scratch_directory
        .join(output_directory)
        .join("simd_autovec_odd_tail");
    let execution = project::assert_executable_exit(&executable_path, 0, label);
    let native_stdout = String::from_utf8_lossy(&execution.stdout);
    if psi_stdout != native_stdout {
        let psi_lines: Vec<&str> = psi_stdout.lines().collect();
        let native_lines: Vec<&str> = native_stdout.lines().collect();
        let mut differences = String::new();
        for line_index in 0..psi_lines.len().max(native_lines.len()) {
            let psi_line = psi_lines.get(line_index).copied().unwrap_or("<missing>");
            let native_line = native_lines.get(line_index).copied().unwrap_or("<missing>");
            if psi_line != native_line {
                differences.push_str(&format!(
                    "  line {line_index}: psi=`{psi_line}` vs {label}=`{native_line}`\n"
                ));
            }
        }
        panic!("bit-exact Native SIMD == Psi mismatch for {label}:\n{differences}");
    }
    executable_path
}

#[test]
fn simd_autovec_odd_tail_bit_exact_native_equals_psi() {
    let scratch_directory = project::stage(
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
    let psi_output = project::omega(scratch_directory.path(), &["run", "build.omg"]);
    let (psi_succeeded, psi_report) = project::status(&psi_output);
    assert!(psi_succeeded, "Psi run failed:\n{psi_report}");
    let psi_stdout = String::from_utf8_lossy(&psi_output.stdout).into_owned();
    assert_eq!(
        psi_stdout.lines().count(),
        EXPECTED_KERNEL_COUNT,
        "unexpected Psi output line count:\n{psi_stdout}"
    );

    // 2. Compile with full optimizations + `--every-validator` across x86-64 (SSE2, SSE4.1, AVX2)
    //    and AArch64 (NEON, NEON+DotProd).
    let build_matrix: &[(&str, &str, Option<&str>, &str)] = &[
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

    for (label, target_name, profile_option, output_directory) in build_matrix {
        let mut build_arguments = vec![
            "build",
            "--every-validator",
            "--target",
            target_name,
            "--build-dir",
            output_directory,
        ];
        if let Some(profile_name) = profile_option {
            build_arguments.extend(["--profile", profile_name]);
        }
        build_arguments.push("build.omg");
        let build_output = project::omega(scratch_directory.path(), &build_arguments);
        let (build_succeeded, build_report) = project::status(&build_output);
        assert!(
            build_succeeded,
            "build `{label}` with --every-validator failed:\n{build_report}"
        );
    }

    // 3. Execute host native SIMD binaries and assert bit-exact agreement with Psi scalar.
    #[cfg(all(target_os = "macos", target_arch = "x86_64"))]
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
        let executable_path = assert_bit_exact_native_case(
            scratch_directory.path(),
            label,
            output_directory,
            &psi_stdout,
        );
        let disassembly = native_binary::disassemble_macos_macho_text(&executable_path);
        native_binary::assert_disassembly_contains_all(&disassembly, expected_simd_tokens, label);
    }

    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    for (label, output_directory) in [
        ("linux-x86_64-sse41", "out-linux-x86_64-sse41"),
        ("linux-x86_64-avx2", "out-linux-x86_64-avx2"),
    ] {
        assert_bit_exact_native_case(
            scratch_directory.path(),
            label,
            output_directory,
            &psi_stdout,
        );
    }

    #[cfg(all(target_os = "macos", target_arch = "aarch64"))]
    assert_bit_exact_native_case(
        scratch_directory.path(),
        "macos-arm64-neon",
        "out-macos-arm64-neon",
        &psi_stdout,
    );

    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
    assert_bit_exact_native_case(
        scratch_directory.path(),
        "linux-arm64-dotprod",
        "out-linux-arm64-dotprod",
        &psi_stdout,
    );
}
