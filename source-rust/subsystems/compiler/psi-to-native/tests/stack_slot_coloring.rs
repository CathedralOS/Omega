//! Run with the release omega, qemu-aarch64 and llvm-objdump on PATH.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::{Command, Output, Stdio};

fn checked(command: &mut Command) -> Output {
    let result = command.stdin(Stdio::null()).output().unwrap();
    assert!(result.status.success(), "{command:?}: {result:?}");
    result
}

#[test]
#[ignore = "requires omega, qemu-aarch64 and llvm-objdump on PATH"]
fn arm64_colors_disjoint_arrays_and_preserves_simultaneous_borrows() {
    let scratch = TemporaryDirectory::create("stack-slot-coloring", false).unwrap();
    let fixtures =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/stack_slot_coloring/run");
    for case in ["branch_arrays", "simultaneous_borrows"] {
        let directory = scratch.path().join(case);
        checked(
            Command::new("omega")
                .args([
                    "--target",
                    "linux_arm64",
                    "--validator",
                    "FixedFrameCorrespondence",
                    "--build-dir",
                ])
                .arg(&directory)
                .arg(fixtures.join(case).join("build.omg")),
        );
        let image = directory.join("omega-program");
        let run = checked(
            Command::new("timeout")
                .args(["10s", "qemu-aarch64"])
                .arg(&image),
        );
        assert!(run.stdout.is_empty() && run.stderr.is_empty(), "{run:?}");
        if case == "branch_arrays" {
            let output = checked(
                Command::new("llvm-objdump")
                    .args(["-d", "--no-print-imm-hex"])
                    .arg(&image),
            );
            let assembly = String::from_utf8(output.stdout).unwrap();
            let max_frame = assembly
                .lines()
                .filter_map(|line| {
                    let (_, operands) = line.split_once("\tsub\tsp, sp, #")?;
                    Some(
                        operands
                            .split_whitespace()
                            .next()
                            .unwrap()
                            .parse::<u32>()
                            .unwrap(),
                    )
                })
                .max()
                .expect("an AArch64 stack frame");
            assert!(
                max_frame <= 384,
                "disjoint 384-byte arrays reserved {max_frame} bytes"
            );
        }
    }
}
