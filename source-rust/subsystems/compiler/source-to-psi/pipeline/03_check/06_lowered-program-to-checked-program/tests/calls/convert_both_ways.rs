//! One generic body that applies the library's `convert` at two types,
//! `convert::<Pair, Frame, Failure, Encode>` and `convert::<Frame, Pair,
//! Failure, Decode>`, reads `Selected::try_from` once at each type. Before
//! this, the second application reused the first one's member and refused
//! `frame: Frame` against the first one's `Pair` formal. Passing a record
//! whose trait arguments do not fit the application is still refused.
//!
//! The spec rules: `wiki/spec/language/generics.md` (each application
//! substitutes its own arguments for the generic's binders).

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");

const BOTH_WAYS: &str = r#"
use {omega}/language/core/types/conversion.omg;
data Pair [copy] { first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }
machine observe<Frame,
    const Encode: |conversion|::TryFrom<Pair, Frame, Failure>,
    const Decode: |conversion|::TryFrom<Frame, Pair, Failure>>
    (value: Pair) -> bool
{
    let encoded: |conversion|::Result<Frame, Failure> = |conversion|::convert::<Pair, Frame, Failure, Encode>(value);
    let other: |conversion|::Result<Frame, Failure> = |conversion|::convert::<Pair, Frame, Failure, Encode>(value);
    transition encoded {
        |conversion|::Result::Err { error as failure } -> false,
        |conversion|::Result::Ok { value as frame } -> {
            let decoded: |conversion|::Result<Pair, Failure> = |conversion|::convert::<Frame, Pair, Failure, Decode>(frame);
            true
        }
    }
}
machine main() { }
"#;

const FORWARDED: &str = r#"
use {omega}/language/core/types/conversion.omg;
data Pair [copy] { first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }
machine observe<Frame,
    const Encode: |conversion|::TryFrom<Pair, Frame, Failure>,
    const Decode: |conversion|::TryFrom<Frame, Pair, Failure>>
    (value: Pair) -> bool
{
    let encoded: |conversion|::Result<Frame, Failure> = |conversion|::convert::<Pair, Frame, Failure, Encode>(value);
    transition encoded {
        |conversion|::Result::Err { error as failure } -> false,
        |conversion|::Result::Ok { value as frame } -> inspect::<Frame, Decode>(frame)
    }
}
machine inspect<Frame, const Decode: |conversion|::TryFrom<Frame, Pair, Failure>>
    (frame: Frame) -> bool
{
    let decoded: |conversion|::Result<Pair, Failure> = |conversion|::convert::<Frame, Pair, Failure, Decode>(frame);
    transition decoded {
        |conversion|::Result::Err { error as failure } -> false,
        |conversion|::Result::Ok { value as restored } -> true
    }
}
machine main() { }
"#;

fn program(source: &str) -> Result<Program, program::EarlierRefusal> {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/types/conversion.omg", CONVERSION),
    ])
}

#[test]
fn one_body_converts_at_two_types() {
    program(BOTH_WAYS)
        .unwrap_or_else(|refusal| panic!("{refusal:?}"))
        .judged(|_| ())
        .accepted();
}

#[test]
fn a_forwarded_decoder_converts_at_its_own_types() {
    program(FORWARDED)
        .unwrap_or_else(|refusal| panic!("{refusal:?}"))
        .judged(|_| ())
        .accepted();
}

/// `Encode` converts `Pair` to `Frame`, so it cannot select the `Frame` to
/// `Pair` application.
#[test]
fn a_record_for_the_other_direction_is_refused() {
    let swapped = BOTH_WAYS.replace(
        "convert::<Frame, Pair, Failure, Decode>(frame)",
        "convert::<Frame, Pair, Failure, Encode>(frame)",
    );
    assert_ne!(swapped, BOTH_WAYS);
    let Err(refusal) = program(&swapped) else {
        panic!("a record of the other direction was accepted");
    };
    assert!(
        refusal
            .message
            .contains("a forwarded static record has another declared schema"),
        "{refusal:?}"
    );
}
