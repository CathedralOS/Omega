//! A generic machine calls a generic callee with its own record binders
//! (`covered::<Frame, Encode, Decode>(value, frame)`). The callee's clauses
//! name its own binders' operations; at the call they state the same over
//! the binders the caller forwards, so the caller's facts about
//! `Decode::try_from` meet the callee's `requires` over its `Decode`, and the
//! callee's `ensures` become facts over the caller's binders. A forwarded
//! record whose trait application names earlier binders, such as
//! `Agreement: PairAgreement<Frame, Encode, Decode, Validity>`, is the same
//! application under those forwarded binders.
//!
//! The spec rules: `wiki/spec/proofs/contracts.md` ("Citation and
//! induction": exact substitution of a callee's contract at its call) and
//! `wiki/spec/language/generics.md` (a generic body uses the abstract
//! requirement envelope of each binder).

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

const FORWARDED: &str = r#"
// Fact: Selected representation agreement preserves every semantic field through its exact fallible maps and rejects malformed frames.
// Expected exit: 0
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/memory/representation.omg;

data Pair [copy] { first: u8; last: u8; }
data FirstFrame [copy] { tag: u8; first: u8; last: u8; }
data SecondFrame [copy] { tag: u8; first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }

// A transparent mathematical wrapper carries the same exact identity value.
let same_result<u: |proof|::Level, A: |proof|::Type<u>>(left: A, right: A): |proof|::Type<u> = |proof|::Identity::<A>(left, right);

// This refinement describes only the selected value maps used in this law.
// Base TryFrom remains available to resource-backed and effectful conversions.
trait ValueConversion<Source, Destination, Error> = |conversion|::TryFrom<Source, Destination, Error> {
    machine * reaches none;
}
trait FrameValidity<Frame> {
    machine valid(frame: Frame) -> bool reaches none;
}
trait PairAgreement<Frame,
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>,
    const Validity: FrameValidity<Frame>>
{
    machine encode_covers(value: Pair) reaches none
    ensures Encode::try_from(value) in |conversion|::Result::Ok;
    machine encode_valid(value: Pair, frame: Frame) reaches none
    requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Encode::try_from(value), |conversion|::Result::Ok { value: frame })
    ensures Validity::valid(frame);
    machine decode_covers(frame: Frame) reaches none
    requires Validity::valid(frame)
    ensures Decode::try_from(frame) in |conversion|::Result::Ok;
    machine decode_rejects(frame: Frame) reaches none
    requires !Validity::valid(frame)
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Err { error: Failure::InvalidTag });
    machine round_trip(value: Pair, frame: Frame) reaches none
    requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Encode::try_from(value), |conversion|::Result::Ok { value: frame })
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Ok { value: value });
}

WriteFirst satisfies |conversion|::TryFrom<Pair, FirstFrame, Failure> {
    machine try_from(source: Pair) -> |conversion|::Result<FirstFrame, Failure> reaches none {
        |conversion|::Result::Ok { value: FirstFrame { tag: 165u8, first: source.first, last: source.last } }
    }
}
ReadFirst satisfies |conversion|::TryFrom<FirstFrame, Pair, Failure> {
    machine try_from(source: FirstFrame) -> |conversion|::Result<Pair, Failure> reaches none {
        transition source.tag == 165u8 {
            true -> |conversion|::Result::Ok { value: Pair { first: source.first, last: source.last } },
            false -> |conversion|::Result::Err { error: Failure::InvalidTag }
        }
    }
}
FirstValidity satisfies FrameValidity<FirstFrame> {
    machine valid(frame: FirstFrame) -> bool reaches none { frame.tag == 165u8 }
}
WriteSecond satisfies |conversion|::TryFrom<Pair, SecondFrame, Failure> {
    machine try_from(source: Pair) -> |conversion|::Result<SecondFrame, Failure> reaches none {
        |conversion|::Result::Ok { value: SecondFrame { tag: 90u8, first: source.last, last: source.first } }
    }
}
ReadSecond satisfies |conversion|::TryFrom<SecondFrame, Pair, Failure> {
    machine try_from(source: SecondFrame) -> |conversion|::Result<Pair, Failure> reaches none {
        transition source.tag == 90u8 {
            true -> |conversion|::Result::Ok { value: Pair { first: source.last, last: source.first } },
            false -> |conversion|::Result::Err { error: Failure::InvalidTag }
        }
    }
}
SecondValidity satisfies FrameValidity<SecondFrame> {
    machine valid(frame: SecondFrame) -> bool reaches none { frame.tag == 90u8 }
}

FirstAgreement satisfies PairAgreement<FirstFrame, WriteFirst, ReadFirst, FirstValidity> {
    machine encode_covers(value: Pair) reaches none
    ensures WriteFirst::try_from(value) in |conversion|::Result::Ok { }
    machine encode_valid(value: Pair, frame: FirstFrame) reaches none
    requires |proof|::Identity::<|conversion|::Result<FirstFrame, Failure>>(WriteFirst::try_from(value), |conversion|::Result::Ok { value: frame })
    ensures FirstValidity::valid(frame) { }
    machine decode_covers(frame: FirstFrame) reaches none
    requires FirstValidity::valid(frame)
    ensures ReadFirst::try_from(frame) in |conversion|::Result::Ok { }
    machine decode_rejects(frame: FirstFrame) reaches none
    requires !FirstValidity::valid(frame)
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadFirst::try_from(frame), |conversion|::Result::Err { error: Failure::InvalidTag }) { }
    machine round_trip(value: Pair, frame: FirstFrame) reaches none
    requires |proof|::Identity::<|conversion|::Result<FirstFrame, Failure>>(WriteFirst::try_from(value), |conversion|::Result::Ok { value: frame })
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadFirst::try_from(frame), |conversion|::Result::Ok { value: value }) { }
}
SecondAgreement satisfies PairAgreement<SecondFrame, WriteSecond, ReadSecond, SecondValidity> {
    machine encode_covers(value: Pair) reaches none
    ensures WriteSecond::try_from(value) in |conversion|::Result::Ok { }
    machine encode_valid(value: Pair, frame: SecondFrame) reaches none
    requires |proof|::Identity::<|conversion|::Result<SecondFrame, Failure>>(WriteSecond::try_from(value), |conversion|::Result::Ok { value: frame })
    ensures SecondValidity::valid(frame) { }
    machine decode_covers(frame: SecondFrame) reaches none
    requires SecondValidity::valid(frame)
    ensures ReadSecond::try_from(frame) in |conversion|::Result::Ok { }
    machine decode_rejects(frame: SecondFrame) reaches none
    requires !SecondValidity::valid(frame)
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadSecond::try_from(frame), |conversion|::Result::Err { error: Failure::InvalidTag }) { }
    machine round_trip(value: Pair, frame: SecondFrame) reaches none
    requires |proof|::Identity::<|conversion|::Result<SecondFrame, Failure>>(WriteSecond::try_from(value), |conversion|::Result::Ok { value: frame })
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadSecond::try_from(frame), |conversion|::Result::Ok { value: value }) { }
}

machine covered<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>>
    (value: Pair, frame: Frame) reaches none
requires Encode::try_from(value) in |conversion|::Result::Ok
requires Decode::try_from(frame) in |conversion|::Result::Ok
{ }

machine use_agreement<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>,
    const Validity: FrameValidity<Frame>,
    const Agreement: PairAgreement<Frame, Encode, Decode, Validity>>
    (value: Pair, frame: Frame, malformed: Frame)
requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Encode::try_from(value), |conversion|::Result::Ok { value: frame })
requires !Validity::valid(malformed)
{
    Agreement::encode_covers(value);
    Agreement::encode_valid(value, frame);
    Agreement::decode_covers(frame);
    Agreement::decode_rejects(malformed);
    Agreement::round_trip(value, frame);
    covered::<Frame, Encode, Decode>(value, frame);
}
machine decodes_back<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>>
    (value: Pair, frame: Frame) reaches none
requires |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Ok { value: value })
{ }

machine require_round_trip<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>,
    const Validity: FrameValidity<Frame>,
    const Agreement: PairAgreement<Frame, Encode, Decode, Validity>>
    (value: Pair, frame: Frame) reaches none
requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Encode::try_from(value), |conversion|::Result::Ok { value: frame })
ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Ok { value: value })
{
    Agreement::round_trip(value, frame);
}

machine use_helper<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>,
    const Validity: FrameValidity<Frame>,
    const Agreement: PairAgreement<Frame, Encode, Decode, Validity>>
    (value: Pair, frame: Frame)
requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Encode::try_from(value), |conversion|::Result::Ok { value: frame })
{
    require_round_trip::<Frame, Encode, Decode, Validity, Agreement>(value, frame);
    decodes_back::<Frame, Encode, Decode>(value, frame);
}
machine main() { }
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/types/conversion.omg", CONVERSION),
        ("core/proof/foundation.omg", FOUNDATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

#[test]
fn a_generic_call_states_its_contract_over_the_forwarded_binders() {
    program(FORWARDED).judged(|_| ()).accepted();
}

/// Without `decode_covers` or `round_trip`, nothing states that decoding the
/// frame succeeds, so `covered`'s second `requires` is unproved at its call.
#[test]
fn a_forwarded_requires_needs_the_callers_fact() {
    let uncited = FORWARDED
        .replace("    Agreement::decode_covers(frame);\n", "")
        .replace("    Agreement::round_trip(value, frame);\n", "");
    assert_ne!(uncited, FORWARDED);
    let rejection = program(&uncited).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
}

/// Without calling `require_round_trip`, its guarantee is not a fact, so
/// `decodes_back`'s `requires` is unproved at its call.
#[test]
fn a_forwarded_guarantee_holds_only_after_its_call() {
    let uncalled = FORWARDED.replace(
        "    require_round_trip::<Frame, Encode, Decode, Validity, Agreement>(value, frame);\n",
        "",
    );
    assert_ne!(uncalled, FORWARDED);
    let rejection = program(&uncalled).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
}
