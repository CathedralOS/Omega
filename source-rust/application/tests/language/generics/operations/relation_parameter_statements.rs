// We verify that trait requirements can apply relation parameters inside larger proof statements
// such as `IsMere(R(a, b))` (`wiki/spec/proofs/quotients.md`) and that implementations cannot
// assume premises their requirement omits.

use super::program;

const KEEPS: &str =
    include_str!("../../../fixtures/generics/run/relation_parameter_statement/main.omg");

#[test]
fn a_relation_parameter_inside_a_statement_runs_natively_and_in_psi() {
    program::assert_silent_return(KEEPS);
}

#[test]
fn an_implementation_cannot_assume_a_statement_its_requirement_lacks() {
    let premise = "    requires |relation|::IsMere(R(a, b))\n";
    assert_eq!(KEEPS.matches(premise).count(), 1);
    let (output, report) = program::invoke(&KEEPS.replace(premise, ""), &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains(
            "cannot prove that requirement `keep` implies `|relation|::IsMere(equivalent(a, b))` required by implementation `RepresentativeKeeps::keep`"
        ),
        "{report}"
    );
}
