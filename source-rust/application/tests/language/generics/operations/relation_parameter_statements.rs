//! A trait requirement may apply its relation parameter inside a larger
//! statement, as `relation.omg`'s `MereRelation` does with `ensures
//! IsMere(R(a, b))`. An implementation over a record with storage is now read
//! with `R` standing for the proposition it selects. Before, typing refused
//! the requirement ("holding a call of a target that is not called this
//! way"): a call of a relation parameter was not a declared call target
//! unless it was the whole clause, and the copy of the requirement made for
//! the implementation left `R` unbound inside `IsMere(...)`.
//!
//! `wiki/spec/proofs/quotients.md`, "Quotient formation": `MereRelation`
//! declares `ensures IsMere(R(a, b))` over its relation parameter.
//!
//! The run program's requirement keeps a mere-proposition premise it is
//! given. The twin drops that premise from the requirement, so the
//! implementation asks for more than the requirement supplies and is refused.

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
