//! Exercise the static RISC-V target through the CLI on every host. On Linux
//! with a native or emulated RISC-V runner, also compare both streams and exit.

use super::project;
use std::fs;
use std::path::Path;

fn program_source(root: &Path) -> &'static str {
    if root.join("build.omg").exists() {
        "build.omg"
    } else {
        "main.omg"
    }
}

fn build(root: &Path) -> std::process::Output {
    project::omega(
        root,
        &[
            "build",
            "--target",
            "linux_riscv64",
            "--every-validator",
            "--build-dir",
            "out",
            program_source(root),
        ],
    )
}

fn check_program(case: &str, files: &[(&str, &str)], stdout: &[u8], expected_exit: Option<i32>) {
    let directory = project::stage(case, files);
    let root = directory.path();
    let psi = project::omega(
        root,
        &[
            "run",
            "--target",
            "linux_riscv64",
            "--psi-work-budget",
            "500000",
            "--outputs",
            "observed",
            program_source(root),
        ],
    );
    assert_eq!(psi.status.code(), Some(0), "{case}: {psi:?}");
    let observed = root.join("observed");
    let psi_stdout = fs::read(observed.join("stdout")).unwrap();
    let psi_stderr = fs::read(observed.join("stderr")).unwrap();
    // With --outputs the CLI reports whether it wrote the observations. The
    // guest's termination and exit status live in the observation itself.
    let termination = match expected_exit {
        Some(code) => format!("psi\texit\t{code}\n"),
        None => "psi\treturn\n".to_owned(),
    };
    assert_eq!(
        fs::read_to_string(observed.join("termination.tsv")).unwrap(),
        termination,
        "{case}: {psi:?}"
    );
    assert_eq!(psi_stdout, stdout, "{case}: {psi:?}");
    assert!(psi_stderr.is_empty(), "{case}: {psi_stderr:?}");

    let compiler = build(root);
    assert!(compiler.status.success(), "{case}: {compiler:?}");
    assert!(
        String::from_utf8_lossy(&compiler.stdout).lines().any(|line|
            line == "stage validator TargetOperationCorrespondence (target linux_riscv64, stage target operations): passed"),
        "{case}: {compiler:?}"
    );
    let executable = root.join("out/omega-program");
    let bytes = fs::read(&executable).unwrap();
    assert_eq!(&bytes[..7], b"\x7fELF\x02\x01\x01");
    assert_eq!(&bytes[16..18], &2u16.to_le_bytes(), "ET_EXEC");
    assert_eq!(&bytes[18..20], &243u16.to_le_bytes(), "EM_RISCV");
    assert_eq!(&bytes[48..52], &4u32.to_le_bytes(), "LP64D");
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_ne!(
            fs::metadata(&executable).unwrap().permissions().mode() & 0o111,
            0
        );
    }
    #[cfg(target_os = "linux")]
    if let Some(native) = execute(&executable) {
        assert_eq!(
            native.status.code(),
            Some(expected_exit.unwrap_or(0)),
            "{case}: {native:?}"
        );
        assert_eq!(native.stdout, psi_stdout, "{case}: {native:?}");
        assert_eq!(native.stderr, psi_stderr, "{case}: {native:?}");
    }
}

#[cfg(target_os = "linux")]
fn execute(executable: &Path) -> Option<std::process::Output> {
    use std::process::{Command, Stdio};

    let mut command = Command::new("timeout");
    command.arg("20");
    if !cfg!(target_arch = "riscv64") {
        let emulator = std::env::split_paths(&std::env::var_os("PATH")?)
            .flat_map(|directory| {
                ["qemu-riscv64", "qemu-riscv64-static"].map(|file| directory.join(file))
            })
            .find(|path| path.is_file())?;
        command.arg(emulator);
    }
    Some(
        command
            .arg(executable)
            .stdin(Stdio::null())
            .output()
            .expect("run RISC-V executable"),
    )
}

#[test]
fn scalar_calls_branches_and_ranked_loop() {
    check_program(
        "riscv64-scalar",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/scalar/main.omg"),
        )],
        b"",
        None,
    );
}

#[test]
fn lp64d_stack_arguments_and_signed_division() {
    check_program(
        "riscv64-stack",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/stack_arguments/main.omg"),
        )],
        b"",
        None,
    );
}

#[test]
fn unsigned_words_survive_spills_and_stack_arguments() {
    check_program(
        "riscv64-pressure",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/pressure/main.omg"),
        )],
        b"",
        None,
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
    check_program(
        "riscv64-float-arithmetic",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/float_arithmetic/main.omg"),
        )],
        b"",
        None,
    );
}

#[test]
fn lp64d_aggregates_hfas_and_sums_match_psi() {
    check_program(
        "riscv64-aggregates",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/aggregates/main.omg"),
        )],
        b"",
        None,
    );
}

#[test]
fn slices_arrays_and_byte_sequences_match_psi() {
    check_program(
        "riscv64-slices",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/slices/main.omg"),
        )],
        b"",
        None,
    );
}

#[test]
fn saturating_and_narrow_scalar_operations_match_psi() {
    check_program(
        "riscv64-scalar-full",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/scalar_full/main.omg"),
        )],
        b"",
        None,
    );
}

#[test]
fn rvv_simd_maps_and_reductions_match_psi() {
    check_program(
        "riscv64-rvv-simd",
        &[(
            "main.omg",
            include_str!("../../fixtures/riscv64/positive/rvv_simd/main.omg"),
        )],
        b"",
        None,
    );
}
