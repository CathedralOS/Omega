// Cross-stage regression using the published Linux image. Building the CLI
// separately keeps selection independent of allocation and encoding.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::path::Path;
use std::process::{Command, Stdio};

fn checked(command: &mut Command) -> String {
    let result = command.stdin(Stdio::null()).output().unwrap();
    assert!(result.status.success(), "{command:?}: {result:?}");
    String::from_utf8(result.stdout).unwrap()
}

#[test]
fn scalar_loop_eliminates_stack_spills() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest.ancestors().nth(7).unwrap();
    let compiler = std::env::var_os("OMEGA_BIN")
        .map(std::path::PathBuf::from)
        .unwrap_or_else(|| root.join("target/release/omega"));
    assert!(
        compiler.is_file(),
        "build omega with mbx build --release -p omega or set OMEGA_BIN"
    );
    let fixture = manifest.join("tests/fixtures/pressure_order/positive/scalar_loop/build.omg");
    let scratch = root.join(format!("target/pressure-{}", std::process::id()));
    std::fs::create_dir(&scratch).unwrap();
    let compile = |scheduled: bool| {
        let directory = scratch.join(if scheduled { "scheduled" } else { "baseline" });
        let mut build = Command::new(&compiler);
        build
            .env("OMEGA_LIBRARY_ROOT", root.join("source/library"))
            .args([
                "build",
                "--target",
                "linux_x86_64",
                "--every-validator",
                "--build-dir",
            ])
            .arg(&directory);
        if !scheduled {
            build.args(["--disable-optimization", "SelectedPressureAwareScheduling"]);
        }
        checked(build.arg(&fixture));
        let image = directory.join("omega-program");
        checked(&mut Command::new(&image));
        checked(
            Command::new("objdump")
                .args([
                    "-D",
                    "-b",
                    "binary",
                    "-m",
                    "i386:x86-64",
                    "-Mintel",
                    "--no-show-raw-insn",
                ])
                .arg(image),
        )
    };
    let baseline = compile(false);
    let scheduled = compile(true);
    std::fs::remove_dir_all(scratch).unwrap();
    // The loop has no source memory. The baseline spills intermediate
    // words, then consumes them directly as XOR memory operands.
    assert!(
        baseline
            .lines()
            .any(|line| line.contains("mov") && line.contains("PTR [rsp") && line.contains("],")),
        "{baseline}"
    );
    assert!(
        baseline
            .lines()
            .any(|line| line.contains("xor") && line.contains("[rsp")),
        "{baseline}"
    );
    assert!(!scheduled.contains("[rsp"), "{scheduled}");
    assert!(scheduled.matches("xor ").count() >= 19, "{scheduled}");
}
