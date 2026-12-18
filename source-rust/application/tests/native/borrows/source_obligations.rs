// We run each `fixtures/source_obligations/` accept/reject pair through
// `omega --check` to verify that valid programs pass and invalid ones fail at
// their expected obligation.
use super::{project, support};

fn check_twins(case: &str, diagnostic: &str) {
    let root = support::repository_root()
        .join("source-rust/application/tests/fixtures/source_obligations");
    for (tier, code) in [("accept", 0), ("reject", 1)] {
        let directory = root.join(tier).join(case);
        let entry = if directory.join("build.omg").is_file() {
            "build.omg"
        } else {
            "main.omg"
        };
        let output = project::omega(
            &directory,
            &["--check", "--target", "windows_x86_64", entry],
        );
        let message = String::from_utf8_lossy(&output.stderr);
        assert_eq!(output.status.code(), Some(code), "{case}/{tier}: {message}");
        if code == 1 {
            assert!(message.contains(diagnostic), "{case}: {message}");
        }
    }
}

#[test]
fn suspension() {
    check_twins(
        "suspension",
        "storage is changed while a conflicting reference remains live",
    );
}

#[test]
fn reviewed_reference_predicate() {
    check_twins(
        "reviewed_predicate",
        "cannot prove requires contract for call read from main",
    );
    let project = project::stage(
        "reviewed-reference-predicate",
        &[
            (
                "build.omg",
                include_str!(
                    "../../fixtures/source_obligations/accept/reviewed_predicate/build.omg"
                ),
            ),
            (
                "main.omg",
                include_str!(
                    "../../fixtures/source_obligations/accept/reviewed_predicate/main.omg"
                ),
            ),
        ],
    );
    let output = project::omega(
        project.path(),
        &[
            "packages",
            "update",
            "--project",
            ".",
            "--target",
            "windows_x86_64",
        ],
    );
    // The first update can request review. Both outcomes must have checked
    // the contract and produced the review document.
    assert!(
        project
            .path()
            .join("build/package-manager/review-windows_x86_64.txt")
            .is_file(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}

#[test]
fn qualified_field() {
    check_twins(
        "qualified_field",
        "storage is changed while a conflicting reference remains live",
    );
}

#[test]
fn indexed_address() {
    check_twins(
        "indexed_address",
        "a borrow uses one place as both mutable and read-only while local borrow `held` is still active",
    );
}

#[test]
fn owned_address() {
    check_twins(
        "owned_address",
        "address_of needs an ordinary reference to addressable storage",
    );
}

#[test]
fn projected_store() {
    check_twins("projected_store", "grants shared access only");
}

#[test]
fn write_only_reference_field() {
    check_twins(
        "write_descriptor",
        "cannot read stored contents through write-only access",
    );
}

#[test]
fn generic_dispatch() {
    check_twins(
        "generic_dispatch",
        "this dispatch does not cover case `Flag`",
    );
}

#[test]
fn activation() {
    check_twins("activation", "grants shared access only");
}

#[test]
fn carrier() {
    check_twins(
        "carrier",
        "opaque type cannot contain fields with independent ownership or cleanup",
    );
}
