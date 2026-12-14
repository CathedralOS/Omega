//! A generic machine cites the agreement laws of a trait through its own
//! record binders (`Agreement::encode_covers(value)` with `Encode` for the
//! trait's binder). A law's case test of a binder's call, such as
//! `Encode::try_from(value) in Result::Ok`, is a Boolean of that call, and
//! its `Identity` names the call's payload case: both reach the citing
//! machine as the same terms its own clauses name.
//!
//! The spec rules: `wiki/spec/proofs/contracts.md` ("Citation and
//! induction": the caller establishes a law's `requires` under exact
//! substitution before importing its `ensures`).

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

const CITED: &str = r#"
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

machine use_agreement<Frame [copy],
    const Encode: ValueConversion<Pair, Frame, Failure>,
    const Decode: ValueConversion<Frame, Pair, Failure>,
    const Validity: FrameValidity<Frame>,
    const Agreement: PairAgreement<Frame, Encode, Decode, Validity>>
    (value: Pair, frame: Frame, malformed: Frame)
requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(Encode::try_from(value), |conversion|::Result::Ok { value: frame })
requires !Validity::valid(malformed)
ensures Encode::try_from(value) in |conversion|::Result::Ok
ensures Decode::try_from(frame) in |conversion|::Result::Ok
ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Ok { value: value })
ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(malformed), |conversion|::Result::Err { error: Failure::InvalidTag })
{
    Agreement::encode_covers(value);
    Agreement::encode_valid(value, frame);
    Agreement::decode_covers(frame);
    Agreement::decode_rejects(malformed);
    Agreement::round_trip(value, frame);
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
fn a_generic_machine_imports_the_laws_it_cites_through_its_binders() {
    program(CITED).judged(|_| ()).accepted();
}

/// Without citing `round_trip`, nothing states what decoding the frame
/// returns, so that guarantee is unproved.
#[test]
fn an_uncited_law_proves_nothing() {
    let uncited = CITED.replace("    Agreement::round_trip(value, frame);\n", "");
    assert_ne!(uncited, CITED);
    let rejection = program(&uncited).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
}
