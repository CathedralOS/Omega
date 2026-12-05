//! An implementation applied at a caller's lifetime, such as the
//! `representation_agreement` sample's `StandardWriteFirst<'value>`, can be
//! forwarded through a generic machine to the machine that calls it
//! (`standard_first` to `standard_agreement` to `observe_standard`).
//!
//! - The forwarded implementation is the same one the callee's binder holds:
//!   its lifetime is the writer's, reached through each call's lifetimes.
//! - A call whose implementation fixes a callee lifetime must pass runtime
//!   borrows of that same lifetime; a borrow of another lifetime is refused.
//! - A law that lends a stored shared reference (`source.value` of type
//!   `@'value Pair`) to a borrowed formal reads the referent.
//! - A literal of a lifetime-bearing generic record passed to a call through a
//!   binder is typed at the binder's formal.
//!
//! The spec rules: `wiki/spec/language/lifetimes.md` ("Lifetime arguments are
//! erased regions") and `wiki/spec/language/conformances.md`.

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str = include_str!("../../../../../../../../source/library/core/conversion.omg");
const FOUNDATION: &str = include_str!("../../../../../../../../source/library/core/foundation.omg");
const REPRESENTATION: &str =
    include_str!("../../../../../../../../source/library/core/representation.omg");

const FORWARDED: &str = r#"
use {omega}/language/core/conversion.omg;
use {omega}/language/core/representation.omg;

data Pair [copy] { first: u8; last: u8; }
data NoResources [copy] { }
data Failure [copy] { case InvalidTag; }

trait Model {
    machine same<'f, 'v>(frame: @'f Pair, value: @'v Pair) -> bool reaches none;
}
PairModel satisfies Model {
    machine same<'f, 'v>(frame: @'f Pair, value: @'v Pair) -> bool reaches none
    { frame.first == value.first && frame.last == value.last }
}
Write<'value> satisfies |conversion|::TryFrom<|representation|::RepresentationRequest<@'value Pair, NoResources>, Pair, Failure> {
    machine try_from(source: |representation|::RepresentationRequest<@'value Pair, NoResources>) -> |conversion|::Result<Pair, Failure>
    reaches none
    ensures result in |conversion|::Result::Ok
    ensures PairModel::same(@result.value, source.value)
    { |conversion|::Result::Ok { value: Pair { first: source.value.first, last: source.value.last } } }
}
machine observe<'value, const Encode: |conversion|::TryFrom<|representation|::RepresentationRequest<@'value Pair, NoResources>, Pair, Failure>>(value: @'value Pair) -> bool {
    let encoded: |conversion|::Result<Pair, Failure> = Encode::try_from(|representation|::RepresentationRequest { value: value, resources: NoResources { } });
    transition encoded { |conversion|::Result::Ok { value as v } -> (v.first == 1u8), |conversion|::Result::Err { error as e } -> false }
}
machine agree<'value, const Encode: |conversion|::TryFrom<|representation|::RepresentationRequest<@'value Pair, NoResources>, Pair, Failure>>(value: @'value Pair) -> bool {
    observe::<Encode>(value)
}
machine first<'value>(value: @'value Pair) -> bool {
    agree::<Write<'value>>(value)
}
machine main() crashes? Trap {
    let p: Pair = Pair { first: 1u8, last: 2u8 };
    let ok: bool = first(@p);
    transition ok { true -> done(), false -> bad() }
    machine done() { }
    machine bad() crashes Trap { crash Trap; }
}
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/conversion.omg", CONVERSION),
        ("core/foundation.omg", FOUNDATION),
        ("core/representation.omg", REPRESENTATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

fn changed(from: &str, to: &str) -> String {
    let source = FORWARDED.replace(from, to);
    assert_ne!(source, FORWARDED, "the program is changed");
    source
}

#[test]
fn a_forwarded_implementation_keeps_its_writers_lifetime() {
    program(FORWARDED).judged(|_| ()).accepted();
}

/// `agree` passes a borrow of `'other` where the implementation it forwards
/// fixed `observe`'s lifetime to `'value`.
#[test]
fn a_borrow_of_another_lifetime_is_refused() {
    let other = changed(
        "machine agree<'value, const Encode",
        "machine agree<'value, 'other, const Encode",
    )
    .replace(
        "Pair, Failure>>(value: @'value Pair) -> bool {\n    observe",
        "Pair, Failure>>(value: @'other Pair) -> bool {\n    observe",
    );
    let program::Verdict::Unserved(refusal) = program(&other).judged(|_| ()) else {
        panic!("the call that mixes lifetimes is read");
    };
    assert!(
        refusal
            .detail
            .contains("call that gives one lifetime two regions"),
        "{refusal:?}"
    );
}

/// The law reads the referent of `source.value`, so a result with its
/// fields swapped does not satisfy it.
#[test]
fn a_law_over_a_stored_reference_reads_its_referent() {
    let swapped = changed(
        "Pair { first: source.value.first, last: source.value.last }",
        "Pair { first: source.value.last, last: source.value.first }",
    );
    let rejection = program(&swapped).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

/// A literal of a record that takes a lifetime and types, such as
/// `RepresentationDecodeRequest { frame: frame, resources: NoResources { } }`,
/// passed to a call through a static record binder (`Decode::try_from`),
/// has the binder's formal as its type.
const DECODER: &str = r#"
use {omega}/language/core/conversion.omg;
use {omega}/language/core/representation.omg;

data Pair [copy] { first: u8; last: u8; }
data NoResources [copy] { }
data Failure [copy] { case InvalidTag; }

Read<'frame> satisfies |conversion|::TryFrom<|representation|::RepresentationDecodeRequest<'frame, Pair, NoResources>, Pair, Failure> {
    machine try_from(source: |representation|::RepresentationDecodeRequest<'frame, Pair, NoResources>) -> |conversion|::Result<Pair, Failure>
    reaches none
    { |conversion|::Result::Ok { value: Pair { first: source.frame.first, last: source.frame.last } } }
}
machine observe<'frame, const Decode: |conversion|::TryFrom<|representation|::RepresentationDecodeRequest<'frame, Pair, NoResources>, Pair, Failure>>(frame: @'frame Pair) -> bool {
    let decoded: |conversion|::Result<Pair, Failure> = Decode::try_from(|representation|::RepresentationDecodeRequest { frame: frame, resources: NoResources { } });
    transition decoded { |conversion|::Result::Ok { value as v } -> (v.first == 1u8), |conversion|::Result::Err { error as e } -> false }
}
machine first<'frame>(frame: @'frame Pair) -> bool {
    observe::<Read<'frame>>(frame)
}
machine main() crashes? Trap {
    let p: Pair = Pair { first: 1u8, last: 2u8 };
    let ok: bool = first(@p);
    transition ok { true -> done(), false -> bad() }
    machine done() { }
    machine bad() crashes Trap { crash Trap; }
}
"#;

#[test]
fn a_literal_passed_through_a_binder_has_the_binders_formal_type() {
    program(DECODER).judged(|_| ()).accepted();
}

/// A field that does not fit that formal is refused.
#[test]
fn a_literal_field_of_another_type_is_refused() {
    let wrong = DECODER.replace(
        "frame: frame, resources: NoResources { } }",
        "frame: frame, resources: 0u8 }",
    );
    assert_ne!(wrong, DECODER, "the program is changed");
    let refusal = Program::try_of(&[
        ("product/main.omg", wrong.as_str()),
        ("core/conversion.omg", CONVERSION),
        ("core/foundation.omg", FOUNDATION),
        ("core/representation.omg", REPRESENTATION),
    ])
    .err()
    .unwrap_or_else(|| panic!("the literal with a wrong field is read"));
    assert!(
        refusal.message.contains("record literal field type"),
        "{refusal:?}"
    );
}
