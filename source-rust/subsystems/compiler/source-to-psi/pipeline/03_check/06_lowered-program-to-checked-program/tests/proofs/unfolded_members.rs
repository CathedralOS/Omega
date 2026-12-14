//! A clause that calls a closed implementation's member by name, such as
//! `WriteFirst::try_from(value)`, states the value its body computes: an
//! expression body is one value, and an exhaustive Boolean transition is
//! one value under each branch condition. `Identity` and case tests over
//! that call then follow from the body by the required floor.
//!
//! The spec rules: `wiki/spec/language/domains.md` ("Eligible total, pure
//! machine calls may occur as denotational value terms inside
//! propositions") and `wiki/spec/proofs/contracts.md` ("Record identity
//! from field identities", "Case splits").

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

/// An encoder that stores both fields after a tag, a decoder that checks
/// the tag, and the five agreement laws stated through the two calls.
const AGREEMENT: &str = r#"
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/proof/foundation.omg as proof;

data Pair [copy] { first: u8; last: u8; }
data FirstFrame [copy] { tag: u8; first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }

trait FrameValidity<Frame> {
    machine valid(frame: Frame) -> bool reaches none;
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
fn laws_over_named_members_follow_from_their_bodies() {
    program(AGREEMENT).judged(|_| ()).accepted();
}

/// The encoder swaps the two fields, so decoding no longer returns the
/// value encoded. Only the round trip fails. Its law is stated twice, with
/// the decoder's call unfolded to its body and as written over the call,
/// and the written clause stands or falls with the unfolded one.
#[test]
fn a_round_trip_through_a_swapping_encoder_is_unproved() {
    let swapped = AGREEMENT.replace(
        "first: source.first, last: source.last } }\n    }\n}\nReadFirst",
        "first: source.last, last: source.first } }\n    }\n}\nReadFirst",
    );
    assert_ne!(swapped, AGREEMENT);
    let rejection = program(&swapped).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 2, "{rejection:?}");
    assert_eq!(
        rejection.unproved_details[0], rejection.unproved_details[1],
        "{rejection:?}"
    );
}

/// The decoder accepts a malformed frame, so the rejection law, which
/// names the false branch's value, is unproved.
#[test]
fn a_decoder_that_accepts_every_frame_does_not_reject() {
    let accepting = AGREEMENT.replace(
        "false -> |conversion|::Result::Err { error: Failure::InvalidTag }",
        "false -> |conversion|::Result::Ok { value: Pair { first: 0u8, last: 0u8 } }",
    );
    assert_ne!(accepting, AGREEMENT);
    let rejection = program(&accepting).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}
