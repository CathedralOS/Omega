// Tests transparent type-alias multiplicity assertions (`copy`, `linear`, affine)
// per `wiki/spec/language/generics.md#transparent-type-aliases`, verifying that
// matching assertions run cleanly and mismatched ones are refused at the alias name.

use super::{program, support};

use program::invoke;

fn fixture(tier: &str) -> String {
    let path = support::repository_root()
        .join("source-rust/application/tests/fixtures/aliases")
        .join(tier)
        .join("asserted_multiplicity/main.omg");
    std::fs::read_to_string(path).unwrap()
}

#[test]
fn aliases_that_assert_their_expansion_multiplicity_run_natively_and_in_psi() {
    program::assert_silent_return(&fixture("run"));
}

#[test]
fn an_alias_asserting_linear_over_a_copy_type_is_refused_at_its_name() {
    // The twins differ only in the assertion on `Count`.
    assert_eq!(
        fixture("run").replace("data Count [copy]", "data Count [linear]"),
        fixture("fail")
    );
    let (output, report) = invoke(&fixture("fail"), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "type alias `Count` asserts that its expansion is `linear`, but the expansion is `copy`"
        ),
        "{report}"
    );
    assert!(report.contains("main.omg:3:6"), "{report}");
    assert_eq!(&fixture("fail").lines().nth(2).unwrap()[5..10], "Count");
}

#[test]
fn an_alias_asserting_copy_over_a_linear_or_ordinary_record_is_refused() {
    for (record, found) in [
        ("data Lease [linear]", "`linear`"),
        ("data Lease", "affine"),
    ] {
        let source = fixture("run")
            .replace("data Lease [linear]", record)
            .replace("data Held [linear]", "data Held [copy]");
        let (output, report) = invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains(&format!(
                "type alias `Held` asserts that its expansion is `copy`, but the expansion is {found}"
            )),
            "{report}"
        );
    }
}
