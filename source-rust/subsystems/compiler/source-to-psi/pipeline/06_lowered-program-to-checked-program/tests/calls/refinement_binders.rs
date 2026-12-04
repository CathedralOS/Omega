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
    include_str!("../../../../../../../../source/library/core/conversion.omg");

/// `WriteSame` implements only `TryFrom`, and its `reaches none` fits the
/// refinement's `machine * reaches none`. `use_it` calls it through the
/// refinement binder and is checked against that closed ceiling.
const FITS: &str = r#"use {omega}/language/core/conversion.omg;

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
        ("core/conversion.omg", CONVERSION),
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
        ("core/conversion.omg", CONVERSION),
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
        message.contains("implementation exceeds the static requirement's authored service ceiling"),
        "{message}"
    );
}
