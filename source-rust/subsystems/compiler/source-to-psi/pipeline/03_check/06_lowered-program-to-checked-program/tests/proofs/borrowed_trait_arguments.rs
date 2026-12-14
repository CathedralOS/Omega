//! An implementation whose trait argument holds a borrow of its own lifetime,
//! such as the `representation_agreement` sample's
//! `StandardWriteFirst<'value> satisfies TryFrom<RepresentationRequest<@'value
//! Pair, NoResources>, ...>`, is read with that lifetime as the
//! implementation's own region, and its body is checked against its
//! guarantees.
//!
//! The spec rules: `wiki/spec/language/lifetimes.md` ("Lifetime arguments are
//! erased regions, separate from runtime generic arity, layout and
//! monomorphization") and `wiki/spec/language/conformances.md`.

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");
const REPRESENTATION: &str =
    include_str!("../../../../../../../../../source/library/core/memory/representation.omg");

const WRITER: &str = r#"
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/memory/representation.omg;

data Pair [copy] { first: u8; last: u8; }
data NoResources [copy] { }
data Failure [copy] { case InvalidTag; }

Write<'value> satisfies |conversion|::TryFrom<|representation|::RepresentationRequest<@'value Pair, NoResources>, Pair, Failure> {
    machine try_from(source: |representation|::RepresentationRequest<@'value Pair, NoResources>) -> |conversion|::Result<Pair, Failure>
    reaches none
    ensures result in |conversion|::Result::Ok
    { |conversion|::Result::Ok { value: Pair { first: source.value.first, last: source.value.last } } }
}

machine main() { }
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/types/conversion.omg", CONVERSION),
        ("core/proof/foundation.omg", FOUNDATION),
        ("core/memory/representation.omg", REPRESENTATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

#[test]
fn a_borrow_in_a_trait_argument_belongs_to_its_implementation() {
    program(WRITER).judged(|_| ()).accepted();
}

/// The same implementation returning `Err` breaks its own guarantee.
#[test]
fn the_implementation_body_is_checked_against_its_guarantee() {
    let failing = WRITER.replace(
        "{ |conversion|::Result::Ok { value: Pair { first: source.value.first, last: source.value.last } } }",
        "{ |conversion|::Result::Err { error: Failure::InvalidTag } }",
    );
    assert_ne!(failing, WRITER, "the program is changed");
    let rejection = program(&failing).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}
