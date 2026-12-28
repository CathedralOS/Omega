//! Exercise the static RISC-V target through the CLI on every host. On Linux
//! with a native or emulated RISC-V runner, also compare both streams and exit.

use super::project;
use std::fs;
use std::path::Path;

fn check_program(
    case_name: &str,
    files: &[(&str, &str)],
    expected_stdout: &[u8],
    expected_exit_code: Option<i32>,
) {
    let scratch_directory = project::stage(case_name, files);
    let root = scratch_directory.path();
    let entry_file = if root.join("build.omg").exists() {
        "build.omg"
    } else {
        "main.omg"
    };
    let expected_code = Some(expected_exit_code.unwrap_or(0));

    let psi_output = project::omega(
        root,
        &[
            "run",
            "--target",
            "linux_riscv64",
            "--psi-work-budget",
            "500000",
            entry_file,
        ],
    );
    assert_eq!(
        psi_output.status.code(),
        expected_code,
        "{case_name}: {psi_output:?}"
    );
    assert_eq!(
        psi_output.stdout, expected_stdout,
        "{case_name}: {psi_output:?}"
    );
    assert!(
        psi_output.stderr.is_empty(),
        "{case_name}: {:?}",
        psi_output.stderr
    );

    let compiler_output = project::omega(
        root,
        &[
            "build",
            "--target",
            "linux_riscv64",
            "--every-validator",
            "--report-file",
            "output.txt",
            "--build-dir",
            "out",
            entry_file,
        ],
    );
    assert!(
        compiler_output.status.success(),
        "{case_name}: {compiler_output:?}"
    );
    assert!(
        String::from_utf8_lossy(&compiler_output.stdout).lines().any(|line| {
            line == "stage validator TargetOperationCorrespondence (target linux_riscv64, stage target operations): passed"
        }),
        "{case_name}: {compiler_output:?}"
    );

    let build_report = fs::read_to_string(root.join("output.txt")).unwrap();
    let executable_path = Path::new(
        build_report
            .lines()
            .find_map(|line| line.strip_prefix("published native output to "))
            .expect("published executable"),
    );
    let elf_bytes = fs::read(executable_path).unwrap();
    assert_eq!(&elf_bytes[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(&elf_bytes[16..18], &2u16.to_le_bytes(), "ET_EXEC");
    assert_eq!(&elf_bytes[18..20], &243u16.to_le_bytes(), "EM_RISCV");
    assert_eq!(&elf_bytes[48..52], &4u32.to_le_bytes(), "LP64D");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_ne!(
            fs::metadata(executable_path).unwrap().permissions().mode() & 0o111,
            0
        );
    }
    #[cfg(target_os = "linux")]
    if let Some(native_output) = execute_riscv64(executable_path) {
        assert_eq!(
            native_output.status.code(),
            expected_code,
            "{case_name}: {native_output:?}"
        );
        assert_eq!(
            native_output.stdout, psi_output.stdout,
            "{case_name}: {native_output:?}"
        );
        assert_eq!(
            native_output.stderr, psi_output.stderr,
            "{case_name}: {native_output:?}"
        );
    }
}

fn check_single_file(case_name: &str, main_source: &str) {
    check_program(case_name, &[("main.omg", main_source)], b"", None);
}

#[cfg(target_os = "linux")]
fn execute_riscv64(executable_path: &Path) -> Option<std::process::Output> {
    use std::process::{Command, Stdio};

    let mut command = Command::new("timeout");
    command.arg("20");
    if !cfg!(target_arch = "riscv64") {
        let emulator_path = std::env::split_paths(&std::env::var_os("PATH")?)
            .flat_map(|directory| {
                ["qemu-riscv64", "qemu-riscv64-static"].map(|file_name| directory.join(file_name))
            })
            .find(|candidate| candidate.is_file())?;
        command.arg(emulator_path);
    }
    Some(
        command
            .arg(executable_path)
            .stdin(Stdio::null())
            .output()
            .expect("run RISC-V executable"),
    )
}

#[test]
fn scalar_calls_branches_and_ranked_loop() {
    check_single_file(
        "riscv64-scalar",
        include_str!("../../fixtures/riscv64/positive/scalar/main.omg"),
    );
}

#[test]
fn lp64d_stack_arguments_and_signed_division() {
    check_single_file(
        "riscv64-stack",
        include_str!("../../fixtures/riscv64/positive/stack_arguments/main.omg"),
    );
}

#[test]
fn unsigned_words_survive_spills_and_stack_arguments() {
    check_single_file(
        "riscv64-pressure",
        include_str!("../../fixtures/riscv64/positive/pressure/main.omg"),
    );
}

#[test]
fn linux_write_and_exit() {
    check_program(
        "riscv64-hello",
        &[
            (
                "main.omg",
                include_str!("../../fixtures/riscv64/positive/hello_world/main.omg"),
            ),
            (
                "build.omg",
                include_str!("../../fixtures/riscv64/positive/hello_world/build.omg"),
            ),
        ],
        b"Hello, world!\n",
        None,
    );
}

#[test]
fn process_exit_preserves_a_nonzero_status() {
    check_program(
        "riscv64-process-exit",
        &[
            (
                "main.omg",
                include_str!("../../fixtures/riscv64/positive/process_exit/main.omg"),
            ),
            (
                "build.omg",
                include_str!("../../fixtures/riscv64/positive/process_exit/build.omg"),
            ),
        ],
        b"",
        Some(23),
    );
}

#[test]
fn float_call_and_arithmetic_match_psi() {
    check_single_file(
        "riscv64-float-arithmetic",
        include_str!("../../fixtures/riscv64/positive/float_arithmetic/main.omg"),
    );
}

#[test]
fn lp64d_aggregates_hfas_and_sums_match_psi() {
    check_single_file(
        "riscv64-aggregates",
        include_str!("../../fixtures/riscv64/positive/aggregates/main.omg"),
    );
}

#[test]
fn slices_arrays_and_byte_sequences_match_psi() {
    check_single_file(
        "riscv64-slices",
        include_str!("../../fixtures/riscv64/positive/slices/main.omg"),
    );
}

#[test]
fn saturating_and_narrow_scalar_operations_match_psi() {
    check_single_file(
        "riscv64-scalar-full",
        include_str!("../../fixtures/riscv64/positive/scalar_full/main.omg"),
    );
}

#[test]
fn rvv_simd_maps_and_reductions_match_psi() {
    check_single_file(
        "riscv64-rvv-simd",
        include_str!("../../fixtures/riscv64/positive/rvv_simd/main.omg"),
    );
}
