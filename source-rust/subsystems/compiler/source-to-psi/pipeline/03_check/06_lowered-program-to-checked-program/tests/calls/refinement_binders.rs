//! A static evidence binder bounded by a transparent refinement accepts an
//! explicitly selected base implementation whose full contract fits the
//! refinement, and refuses one whose contract does not.
//!
//! The spec rule, `wiki/spec/language/conformances.md#transparent-refinements`:
//! a binder bounded by a refinement "accepts any explicitly selected base
//! conformance whose full contract fits".

#[path = "../support/source_handoff.rs"]
mod program;

use program::{Program, Verdict};
use terminal_check_tables::RefusalReason;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");

/// `WriteSame` implements only `TryFrom`, and its `reaches none` fits the
/// refinement's `machine * reaches none`. `use_it` calls it through the
/// refinement binder and is checked against that closed ceiling.
const FITS: &str = r#"use {omega}/language/core/types/conversion.omg;

data Pair [copy] { first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }

trait ValueConversion<Source, Destination, Error> = |conversion|::TryFrom<Source, Destination, Error> {
    machine * reaches none;
}

WriteSame satisfies |conversion|::TryFrom<Pair, Pair, Failure> {
    machine try_from(source: Pair) -> |conversion|::Result<Pair, Failure> reaches none {
        |conversion|::Result::Ok { value: source }
    }
}

machine use_it<const Encode: ValueConversion<Pair, Pair, Failure>>(value: Pair) -> bool reaches none {
    let converted: |conversion|::Result<Pair, Failure> = Encode::try_from(value);
    transition converted {
        |conversion|::Result::Err { error as failure } -> false,
        |conversion|::Result::Ok { value as kept } -> (kept.first == 1u8)
    }
}

machine main() {
    let ok: bool = use_it::<WriteSame>(Pair { first: 1u8, last: 2u8 });
}
"#;

#[test]
fn a_refinement_binder_takes_a_base_implementation_whose_contract_fits() {
    Program::try_of(&[
        ("product/main.omg", FITS),
        ("core/types/conversion.omg", CONVERSION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
    .judged(|_| ())
    .accepted();
}

/// The same program, but `WriteSame` reaches the `Net` service. The
/// refinement closes every requirement at `reaches none`, so the base
/// implementation's contract does not fit the binder.
#[test]
fn a_refinement_binder_refuses_a_base_implementation_that_reaches_further() {
    let reaching = FITS
        .replace(
            "WriteSame satisfies",
            "boundary trait Net {\n    machine ping() -> u8 reaches Net;\n}\n\nWriteSame satisfies",
        )
        .replace(
            "-> |conversion|::Result<Pair, Failure> reaches none {\n        |conversion|::Result::Ok { value: source }",
            "-> |conversion|::Result<Pair, Failure> reaches Net {\n        |conversion|::Result::Ok { value: Pair { first: Net::ping(), last: source.last } }",
        )
        .replace("(value: Pair) -> bool reaches none {", "(value: Pair) -> bool {")
        .replace("machine main() {", "machine main() reaches Net {");
    assert_ne!(reaching, FITS);
    let message = match Program::try_of(&[
        ("product/main.omg", &reaching),
        ("core/types/conversion.omg", CONVERSION),
    ]) {
        Err(refusal) => refusal.message,
        // The selection breaks the ceiling its binder declares before any
        // route runs, so the checker refuses it as a conflict.
        Ok(program) => match program.judged(|_| ()) {
            Verdict::Refused(refusal) => {
                assert_eq!(refusal.reason, RefusalReason::Conflict, "{refusal:?}");
                refusal.detail
            }
            other => panic!("the reaching implementation must be refused: {other:?}"),
        },
    };
    assert!(
        message
            .contains("implementation exceeds the static requirement's authored service ceiling"),
        "{message}"
    );
}

// Selection owes the refined result even when the generic body never calls the member.
const RESULT_BOUND: &str = r#"
trait Base { machine value(n: u8) -> u8 reaches none; }
trait Nonzero = Base { machine value ensures result != 0u8; }
Selected satisfies Base {
    machine value(n: u8) -> u8 reaches none ensures result == 1u8 { 1u8 }
}
"#;

fn check_result_bound(contract: &str, selection: &str) {
    let source = format!("{contract}\n{selection}");
    Program::of(&source).judged(|_| ()).accepted();
    let zero = source.replace("1u8", "0u8");
    let rejection = Program::of(&zero).judged(|_| ()).rejected();
    assert!(
        rejection
            .unproved
            .iter()
            .any(|goal| goal.contains("NormalGuarantee")),
        "{rejection:?}"
    );
}

#[test]
fn a_generic_call_checks_the_selected_records_refined_result() {
    check_result_bound(
        RESULT_BOUND,
        "machine read<const E: Nonzero>() { } machine main() { read::<Selected>(); }",
    );
}

#[test]
fn a_refinement_binder_calls_the_member_that_owns_its_contract() {
    check_result_bound(
        RESULT_BOUND,
        "machine read<const E: Nonzero>(n: u8) -> u8 { E::value(n) } machine main() { let n: u8 = read::<Selected>(3u8); }",
    );
}

#[test]
fn a_conformance_header_checks_the_selected_records_refined_result() {
    check_result_bound(
        RESULT_BOUND,
        "trait Bundle<const E: Nonzero> { } Packed satisfies Bundle<Selected> { } machine main() { }",
    );
}

#[test]
fn a_refined_generic_member_proves_its_result_for_every_type() {
    check_result_bound(
        &RESULT_BOUND.replace("value(n: u8)", "value<T>(n: T)"),
        "trait Bundle<const E: Nonzero> { } Packed satisfies Bundle<Selected> { } machine main() { }",
    );
}

#[test]
fn a_refined_contract_uses_the_model_selected_by_the_same_call() {
    check_result_bound(
        r#"
trait Policy { machine valid(n: u8) -> bool reaches none; }
Positive satisfies Policy { machine valid(n: u8) -> bool reaches none { n != 0u8 } }
trait Base { machine value() -> u8 reaches none; }
trait Enc<const Model: Policy> = Base { machine value ensures Model::valid(result); }
Selected satisfies Base { machine value() -> u8 reaches none ensures result == 1u8 { 1u8 } }
"#,
        "machine read<const Model: Policy, const E: Enc<Model>>() { } machine main() { read::<Positive, Selected>(); }",
    );
}

#[test]
fn a_call_checks_the_contract_of_the_applied_implementation_it_receives() {
    check_result_bound(
        r#"
trait Base<T> { machine value(n: T) -> u8 reaches none; }
trait Nonzero<T> = Base<T> { machine value ensures result != 0u8; }
Selected<T> satisfies Base<T> {
    machine value(n: T) -> u8 reaches none ensures result == 1u8 { 1u8 }
}
"#,
        "machine read<const E: Nonzero<u8>>(n: u8) -> u8 reaches none { E::value(n) }
         machine main() { let value: u8 = read::<Selected<u8>>(64u8); }",
    );
}

const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

/// A trait law that calls through its refinement-bounded evidence binder,
/// and an implementation that discharges it at a selected base record.
/// The law is a template: each implementation reads it at its own
/// arguments, so `Encode::try_from` becomes `Write::try_from` there.
const LAW: &str = r#"use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/proof/foundation.omg as proof;

data Pair [copy] { first: u8; last: u8; }
data Frame [copy] { tag: u8; first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }

trait ValueConversion<Source, Destination, Error> = |conversion|::TryFrom<Source, Destination, Error> {
    machine * reaches none;
}
trait Agreement<Encoded, const Encode: ValueConversion<Pair, Encoded, Failure>> {
    machine stable(value: Pair, other: Pair) reaches none
    ensures |proof|::Identity::<|conversion|::Result<Encoded, Failure>>(Encode::try_from(value), Encode::try_from(value));
}

Write satisfies |conversion|::TryFrom<Pair, Frame, Failure> {
    machine try_from(source: Pair) -> |conversion|::Result<Frame, Failure> reaches none {
        |conversion|::Result::Ok { value: Frame { tag: 1u8, first: source.first, last: source.last } }
    }
}

Agreed satisfies Agreement<Frame, Write> {
    machine stable(value: Pair, other: Pair) reaches none
    ensures |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Write::try_from(value), Write::try_from(value)) { }
}

machine main() { }
"#;

fn law_program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/types/conversion.omg", CONVERSION),
        ("core/proof/foundation.omg", FOUNDATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

#[test]
fn a_law_through_a_refinement_binder_holds_at_its_selected_record() {
    law_program(LAW).judged(|_| ()).accepted();
}

/// The same law, but stated over two different inputs. Nothing relates
/// `try_from(value)` to `try_from(other)`, so the obligation is unproved
/// in the trait's own form and in the implementation.
#[test]
fn a_law_through_a_refinement_binder_is_not_assumed() {
    let unrelated = LAW
        .replace(
            "(Encode::try_from(value), Encode::try_from(value))",
            "(Encode::try_from(value), Encode::try_from(other))",
        )
        .replace(
            "(Write::try_from(value), Write::try_from(value))",
            "(Write::try_from(value), Write::try_from(other))",
        );
    assert_ne!(unrelated, LAW);
    let rejection = law_program(&unrelated).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}
