use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::Path;
use std::process::{Command, Stdio};

fn run(command: &mut Command) {
    let output = command.stdin(Stdio::null()).output().unwrap();
    assert!(
        output.status.success(),
        "{command:?} exited with {}\n{}{}",
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}

fn verify(target: &str, extension: &str, native: bool) {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/foreign_calls/run/register_preservation");
    let scratch = TemporaryDirectory::create("register-preservation", false).unwrap();
    let directory = scratch.path();
    run(Command::new(env!("CARGO_BIN_EXE_omega"))
        .current_dir(directory)
        .args([
            "build",
            "--every-validator",
            "--target",
            target,
            "--build-dir",
        ])
        .arg(directory)
        .arg(fixture.join("build.omg")));
    let library = directory.join(format!("libroundtrip.{extension}"));
    assert!(library.is_file(), "missing {}", library.display());
    if !native {
        return;
    }

    let darwin = target == "macos_arm64";
    let caller = directory.join("caller");
    let mut witness = Command::new("cc");
    witness.current_dir(&fixture).args(["-O2", "-fPIC"]);
    if darwin {
        witness.arg("-dynamiclib");
    } else {
        witness.args(["-shared", "-Wl,--version-script=witness.map"]);
    }
    run(witness
        .args(["witness.c", "witness.S", "-o"])
        .arg(directory.join(format!("libwitness.{extension}"))));
    let mut compile = Command::new("cc");
    compile
        .current_dir(&fixture)
        .args(["-O2", "caller.c", "caller.S", "-o"])
        .arg(&caller);
    if !darwin {
        compile.arg("-ldl");
    }
    run(&mut compile);
    run(Command::new(caller)
        .current_dir(directory)
        .env("LD_LIBRARY_PATH", directory)
        .arg(library));
}

#[test]
fn sysv_amd64() {
    verify(
        "linux_x86_64",
        "so",
        cfg!(all(
            target_os = "linux",
            target_arch = "x86_64",
            target_env = "gnu"
        )),
    );
}

#[test]
fn linux_aapcs64() {
    verify(
        "linux_arm64",
        "so",
        cfg!(all(
            target_os = "linux",
            target_arch = "aarch64",
            target_env = "gnu"
        )),
    );
}

#[test]
fn darwin_aapcs64() {
    verify(
        "macos_arm64",
        "dylib",
        cfg!(all(target_os = "macos", target_arch = "aarch64")),
    );
}
