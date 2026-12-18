// We verify that generic parameters forward owned values and shared borrows without gaining
// permission to discard linear arguments or mutate through read-only formals.

use super::{program, support};

fn fixture(tier: &str) -> std::path::PathBuf {
    support::repository_root()
        .join("source-rust/application/tests/fixtures/ownership")
        .join(tier)
        .join("generic_parameter_ownership")
}

#[test]
fn generic_owned_and_borrowed_forwarding_agrees_when_interpreted_and_built() {
    program::assert_fixture_silent_return(&fixture("run"));
}

#[test]
fn an_unused_generic_declaration_cannot_discard_its_argument() {
    let (output, report) = program::check_fixture(&fixture("fail"));
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "a linear value is still held when this path leaves its storage, and nothing consumes it"
        ),
        "{report}"
    );

    // An affine generic template still rejects concrete linear instantiations without cleanup.
    let concrete = r#"
data Ticket [linear] { number: u64; }
machine abandon<T>(value: T) {}
machine main() { abandon::<Ticket>(Ticket { number: 1u64 }); }
"#;
    let (output, report) = program::invoke(concrete, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "a linear value is still held when this path leaves its storage, and nothing consumes it"
        ),
        "{report}"
    );
}

#[test]
fn unused_observe_declarations_check_and_closed_applications_agree_across_engines() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/ownership/run/observe_shared_formal");
    program::assert_fixture_silent_return(&project);
}

#[test]
fn an_unused_observe_declaration_refuses_mutation_through_a_shared_formal() {
    let project = support::repository_root()
        .join("source-rust/application/tests/fixtures/ownership/fail/observe_shared_formal");
    let (output, report) = program::check_fixture(&project);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "the caller lends only immutable access to this argument and its parameter writes through it"
        ),
        "{report}"
    );
}
