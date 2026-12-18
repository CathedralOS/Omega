// We run the bundled core cryptography test-vector fixture under both Psi
// interpretation and native compilation.

#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::{Command, Stdio};

#[test]
fn crypto_vectors_when_interpreted_and_built() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/library/run/crypto_vectors");
    let scratch = TemporaryDirectory::create("omega-crypto", false).unwrap();
    for name in ["build.omg", "main.omg"] {
        std::fs::copy(project.join(name), scratch.path().join(name)).unwrap();
    }
    for command in ["run", "build"] {
        let output = project::observe_command(
            Command::new(env!("CARGO_BIN_EXE_omega"))
                .args([command, "build.omg"])
                .current_dir(scratch.path())
                .env(
                    "OMEGA_LIBRARY_ROOT",
                    support::repository_root().join("source/library"),
                )
                .stdin(Stdio::null()),
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        let stderr = String::from_utf8_lossy(&output.stderr);
        let report = format!("{stdout}{stderr}");
        assert_eq!(output.status.code(), Some(0), "{report}");
    }
}
