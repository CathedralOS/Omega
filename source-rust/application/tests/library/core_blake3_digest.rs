//! The bundled `core::blake3` package computes 256-bit BLAKE3 digests across
//! single-chunk and multi-chunk Merkle inputs. The fixture pins the official
//! BLAKE3 vectors for empty input, `"abc"`, and the 1,025-byte `i % 251`
//! pattern, plus the `compiler_request.md` GitHub `PackageKeyIdentity` vector
//! and a mutated-input negative check, under both Psi and native execution.

#[path = "../support/project.rs"]
mod project;
#[path = "../support/mod.rs"]
mod support;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::process::{Command, Stdio};

#[test]
fn blake3_digests_official_vectors_and_package_key_when_interpreted_and_built() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/library/run/blake3_digest");
    let scratch = TemporaryDirectory::create("omega-blake3", false).unwrap();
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
