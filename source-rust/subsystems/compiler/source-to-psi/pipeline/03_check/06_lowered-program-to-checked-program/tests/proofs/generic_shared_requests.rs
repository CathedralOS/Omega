//! A generic body that wraps a shared frame of a type parameter in a request
//! record, as the `representation_agreement` sample's `observe_standard`
//! does with `RepresentationDecodeRequest { frame: frame, ... }`, passes the
//! request to a selected conversion without the callee writing the frame.
//!
//! A shared parent admits no mutable or write-only child, so a callee
//! cannot store through anything beneath a shared reference, even contents
//! of a type parameter, unless it may upgrade the borrow
//! (`wiki/spec/terminal-psi/loans.md`, "Reborrow lineage and access").
//! An exclusive frame in the request is still written by the call.

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");

const SHARED: &str = r#"
use {omega}/language/core/types/conversion.omg;

data Pair [copy] { first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }
data Request<'frame, Frame> { frame: @'frame Frame; }

Read<'frame> satisfies |conversion|::TryFrom<Request<'frame, Pair>, Pair, Failure> {
    machine try_from(source: Request<'frame, Pair>) -> |conversion|::Result<Pair, Failure>
    reaches none
    { |conversion|::Result::Ok { value: Pair { first: source.frame.first, last: source.frame.last } } }
}
machine observe<'frame, Frame, const Decode: |conversion|::TryFrom<Request<'frame, Frame>, Pair, Failure>>(frame: @'frame Frame, malformed: @'frame Frame) -> bool {
    let decoded: |conversion|::Result<Pair, Failure> = Decode::try_from(Request { frame: frame });
    transition decoded {
        |conversion|::Result::Ok { value as v } -> (v.first == 1u8),
        |conversion|::Result::Err { error as e } -> false
    }
}
machine first<'frame>(frame: @'frame Pair) -> bool {
    observe::<Pair, Read<'frame>>(frame, frame)
}
machine main() crashes? Trap {
    let p: Pair = Pair { first: 1u8, last: 2u8 };
    let ok: bool = first(@p);
    transition ok { true -> done(), false -> bad() }
    machine done() { }
    machine bad() crashes Trap { crash Trap; }
}
"#;

const EXCLUSIVE: &str = r#"
use {omega}/language/core/types/conversion.omg;

data Pair [copy] { first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }
data Request<'frame, Frame> { frame: @'frame mutable Frame; }

Write<'frame> satisfies |conversion|::TryFrom<Request<'frame, Pair>, Pair, Failure> {
    machine try_from(source: Request<'frame, Pair>) -> |conversion|::Result<Pair, Failure>
    reaches none
    { |conversion|::Result::Ok { value: Pair { first: source.frame.first, last: source.frame.last } } }
}
machine observe<'frame, Frame, const Decode: |conversion|::TryFrom<Request<'frame, Frame>, Pair, Failure>>(frame: @'frame mutable Frame) -> bool {
    let held: @Frame = @$frame;
    let decoded: |conversion|::Result<Pair, Failure> = Decode::try_from(Request { frame: frame });
    let kept: @Frame = held;
    transition decoded {
        |conversion|::Result::Ok { value as v } -> (v.first == 1u8),
        |conversion|::Result::Err { error as e } -> false
    }
}
machine first<'frame>(frame: @'frame mutable Pair) -> bool {
    observe::<Pair, Write<'frame>>(frame)
}
machine main() crashes? Trap {
    mutable p: Pair = Pair { first: 1u8, last: 2u8 };
    let ok: bool = first(@mutable p);
    transition ok { true -> done(), false -> bad() }
    machine done() { }
    machine bad() crashes Trap { crash Trap; }
}
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/types/conversion.omg", CONVERSION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

#[test]
fn a_shared_frame_of_a_type_parameter_is_not_written_by_the_conversion() {
    program(SHARED).judged(|_| ()).accepted();
}

/// Without the held shared borrow the exclusive request is accepted, so the
/// conflict below is the shared borrow's alone.
#[test]
fn an_exclusive_frame_of_a_type_parameter_is_lent_to_the_conversion() {
    let unheld = EXCLUSIVE
        .replace("    let held: @Frame = @$frame;\n", "")
        .replace("    let kept: @Frame = held;\n", "");
    assert_ne!(unheld, EXCLUSIVE, "the program is changed");
    program(&unheld).judged(|_| ()).accepted();
}

#[test]
fn an_exclusive_frame_still_borrowed_shared_is_refused() {
    let rejection = program(EXCLUSIVE).judged(|_| ()).rejected();
    assert!(!rejection.conflicts.is_empty(), "{rejection:?}");
}
