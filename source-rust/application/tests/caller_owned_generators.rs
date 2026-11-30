//! Run the same caller-owned activations from source, saved Psi and the native executable.

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "support/declared_exit.rs"]
mod declared_exit;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use declared_exit::project;
#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
#[path = "support/project.rs"]
mod project;

use platform_custody::temporary_directory::TemporaryDirectory;
use std::path::{Path, PathBuf};

fn fixture() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/calls/run/caller_owned_generators")
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn the_physical_linux_process_matches_the_interpreted_producers() {
    declared_exit::assert_declared_exit(&fixture(), "build.omg");
}

#[test]
fn a_target_without_fixed_stack_transfer_rejects_the_native_build() {
    let fixture = fixture();
    let source = std::fs::read_to_string(fixture.join("main.omg")).unwrap();
    let system = "../../../../../source/library/system";
    let system_path = fixture.join(system).canonicalize().unwrap();
    let build = std::fs::read_to_string(fixture.join("build.omg"))
        .unwrap()
        .replace(system, system_path.to_str().unwrap())
        .replace("linux_x86_64::ProgramEntry", "linux_arm64::ProgramEntry");
    let (built, diagnostic) = project::check(
        "unsupported-native-generator-target",
        &[("build.omg", &build), ("main.omg", &source)],
        &["build", "--target", "linux_arm64", "build.omg"],
    );
    assert!(!built, "{diagnostic}");
    assert!(
        diagnostic.contains("caller-funded activation transfer requires Linux x86-64 System V"),
        "{diagnostic}"
    );
}

#[test]
fn interleaved_producers_keep_their_publications_locals_and_cleanup() {
    let fixture = fixture();
    let expected: i32 = std::fs::read_to_string(fixture.join("expected_native_exit.txt"))
        .unwrap()
        .trim()
        .parse()
        .unwrap();
    let scratch = TemporaryDirectory::create("caller-owned-generators-replay", false).unwrap();
    let source_run = scratch.path().join("source");
    assert_psi_exit(&fixture, Path::new("build.omg"), &source_run, expected);

    let artifact = scratch.path().join("generators.psi");
    let output = project::omega(
        &fixture,
        &[
            "--emit-psi",
            artifact.to_str().unwrap(),
            "--target",
            "linux_x86_64",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert!(output.status.success(), "{output:?}");

    let replay = scratch.path().join("replay");
    assert_psi_exit(scratch.path(), &artifact, &replay, expected);
}

fn assert_psi_exit(directory: &Path, program: &Path, outputs: &Path, expected: i32) {
    let output = project::omega(
        directory,
        &[
            "run",
            "--target",
            "linux_x86_64",
            "--outputs",
            outputs.to_str().unwrap(),
            program.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{output:?}");
    assert_eq!(
        std::fs::read_to_string(outputs.join("termination.tsv")).unwrap(),
        format!("psi\texit\t{expected}\n")
    );
    for stream in ["stdout", "stderr"] {
        let bytes = std::fs::read(outputs.join(stream)).unwrap();
        assert!(
            bytes.is_empty(),
            "unexpected {stream} from {program:?} was {bytes:?}"
        );
    }
}

#[test]
fn an_owner_or_answer_permit_cannot_be_used_twice() {
    let source = include_str!("../../../tests/fixtures/calls/run/caller_owned_generators/main.omg");
    for (returned, already_moved) in [
        ("move crossed.owner", "move left_parked"),
        ("move crossed.permit", "move right_item.permit"),
    ] {
        assert_eq!(source.matches(returned).count(), 1);
        let invalid = source.replace(returned, already_moved);
        let (accepted, report) = project::check(
            "duplicated-generator-custody",
            &[("main.omg", &invalid)],
            &["--check", "main.omg"],
        );
        assert!(!accepted, "{report}");
        assert!(
            report.contains("owned storage is used after its value was transferred or consumed"),
            "{report}"
        );
    }
}
