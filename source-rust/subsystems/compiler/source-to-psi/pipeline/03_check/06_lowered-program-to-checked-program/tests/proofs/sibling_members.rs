//! A member of a closed implementation that calls a sibling row by its
//! requirement's name, such as `represents(frame, left)` in
//! `FirstModel::unique`, names the sibling the implementation selects.
//! When the requirement vouches for its members, that call is the value
//! the sibling's body computes, both in the member's own clauses and in
//! the requirement's clauses read for that member.
//!
//! The spec rules: `wiki/spec/proofs/mathematical_bindings.md` ("Sibling
//! operation selections substitute verbatim before checking") and
//! `wiki/spec/language/domains.md` ("Eligible total, pure machine calls
//! may occur as denotational value terms inside propositions").

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

/// A model whose uniqueness law follows from what `represents` compares.
const MODEL: &str = r#"
use {omega}/language/core/proof/foundation.omg as proof;

data Pair [copy] { first: u8; last: u8; }
data FirstFrame [copy] { tag: u8; first: u8; last: u8; }

trait Model<Value, Frame> {
    machine represents<'view, 'value>(frame: @'view Frame, value: @'value Value) -> bool
    reaches none;
    machine unique<'view, 'left, 'right>(frame: @'view Frame, left: @'left Value, right: @'right Value)
    reaches none
    requires represents(frame, left)
    requires represents(frame, right)
    ensures |proof|::Identity::<Value>(left, right);
}

machine pair_rebuilt<'value>(value: @'value Pair) reaches none
ensures |proof|::Identity::<Pair>(value, Pair { first: value.first, last: value.last }) { }

machine pair_same<'left, 'right>(left: @'left Pair, right: @'right Pair) reaches none
requires left.first == right.first
requires left.last == right.last
ensures |proof|::Identity::<Pair>(left, right) { pair_rebuilt(left); pair_rebuilt(right); }

FirstModel satisfies Model<Pair, FirstFrame> {
    machine represents<'view, 'value>(frame: @'view FirstFrame, value: @'value Pair) -> bool
    reaches none { frame.first == value.first && frame.last == value.last }
    machine unique<'view, 'left, 'right>(frame: @'view FirstFrame, left: @'left Pair, right: @'right Pair)
    reaches none
    requires represents(frame, left)
    requires represents(frame, right)
    ensures |proof|::Identity::<Pair>(left, right) { pair_same(left, right); }
}

machine main() { }
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/proof/foundation.omg", FOUNDATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

#[test]
fn a_sibling_call_in_requires_is_its_body() {
    program(MODEL).judged(|_| ()).accepted();
}

/// `represents` compares only the first field, so two values it relates to
/// one frame may differ in the last field.
#[test]
fn a_sibling_that_compares_less_does_not_prove_uniqueness() {
    let weaker = MODEL.replace(
        "{ frame.first == value.first && frame.last == value.last }",
        "{ frame.first == value.first }",
    );
    assert_ne!(weaker, MODEL);
    let rejection = program(&weaker).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
}
