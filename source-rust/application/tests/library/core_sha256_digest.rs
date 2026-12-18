// We run the bundled `core::sha256` fixture under Psi and native execution,
// checking known digests up to the 8,192-byte staged capacity and refusal of
// longer messages.

#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::{Command, Stdio};

#[test]
fn sha256_digests_up_to_capacity_and_refuses_longer_messages_when_interpreted_and_built() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/library/run/sha256_digest");
    let scratch = TemporaryDirectory::create("omega-sha256", false).unwrap();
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
