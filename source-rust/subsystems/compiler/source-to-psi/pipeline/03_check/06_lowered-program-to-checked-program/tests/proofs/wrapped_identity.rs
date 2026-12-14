//! A transparent mathematical wrapper whose body is exactly an `Identity`
//! over its type binder, such as the `representation_agreement` sample's
//! `same_result<u, A>(left: A, right: A) = |proof|::Identity::<A>(left,
//! right)`, reads at a call as that `Identity` at the type the call writes
//! for `A`, over the call's arguments. A `requires` written with the wrapper
//! is then proved from a cited law's `Identity`.
//!
//! The spec rules: `wiki/spec/proofs/contracts.md` ("Citation and
//! induction") and `wiki/spec/proofs/mathematical_bindings.md` ("Named
//! mathematical definitions": a named definition is a transparent checked
//! term definition).

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

const WRAPPED: &str = r#"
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

machine require_round_trip<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>>
    (value: Pair, frame: Frame)
requires same_result::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Ok { value: value })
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
    require_round_trip::<Frame, Encode, Decode>(value, frame);
}

// Runtime observation deliberately receives only the ordinary fallible maps,
// so the agreement theorem is not a premise of its executable verdict.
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
fn a_wrapped_identity_requires_is_proved_from_a_cited_law() {
    program(WRAPPED).judged(|_| ()).accepted();
}

/// Without citing `round_trip`, nothing states what decoding the frame
/// returns, so the wrapped `requires` of `require_round_trip` is unproved.
#[test]
fn a_wrapped_identity_is_not_assumed() {
    let uncited = WRAPPED.replace("    Agreement::round_trip(value, frame);\n", "");
    assert_ne!(uncited, WRAPPED);
    let rejection = program(&uncited).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
}
