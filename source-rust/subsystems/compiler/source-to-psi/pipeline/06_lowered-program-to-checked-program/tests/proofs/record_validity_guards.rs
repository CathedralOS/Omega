//! A body that branches on a pure Boolean test of a record, such as the
//! `representation_agreement` sample's `transition FirstValidity::valid(frame)`,
//! learns in each arm what the test computed about the record's fields.
//!
//! - A private helper's result summary names the fields of a record input it
//!   cannot change (`frame.tag`), so the caller binds them to its argument.
//! - A closed implementation member that its requirement vouches for states,
//!   at every call, when its Boolean result is true and when it is false.
//!
//! The spec rules: `wiki/spec/language/state_contracts.md` ("Local call
//! summaries") and `wiki/spec/proofs/contracts.md` (repeated admitted pure
//! calls evaluate to the same Boolean).

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str = include_str!("../../../../../../../../source/library/core/conversion.omg");

const HELPER: &str = r#"
data Frame [copy] { tag: u8; first: u8; }
machine valid(frame: Frame) -> bool reaches none { frame.tag == 165u8 }
machine good(frame: Frame) -> u8 reaches none requires valid(frame) { frame.first }
machine bad(frame: Frame) -> u8 reaches none requires !valid(frame) { 0u8 }
machine decode(frame: Frame) -> u8 reaches none {
    transition valid(frame) {
        true -> good(frame),
        false -> bad(frame)
    }
}
machine main() crashes? Trap {
    let ok: bool = decode(Frame { tag: 165u8, first: 1u8 }) == 1u8;
    transition ok { true -> done(), false -> failed() }
    machine done() { }
    machine failed() crashes Trap { crash Trap; }
}
"#;

const MEMBER: &str = r#"
use {omega}/language/core/conversion.omg;

data Frame [copy] { tag: u8; first: u8; }
data Failure [copy] { case InvalidTag; }

machine view_valid<'view>(frame: @'view Frame) -> bool reaches none { frame.tag == 165u8 }
trait Validity { machine valid(frame: Frame) -> bool reaches none; }
TagValidity satisfies Validity { machine valid(frame: Frame) -> bool reaches none { frame.tag == 165u8 } }
machine good(frame: Frame) -> |conversion|::Result<u8, Failure>
reaches none
requires TagValidity::valid(frame)
ensures result in |conversion|::Result::Ok
{ |conversion|::Result::Ok { value: frame.first } }
machine bad(frame: Frame) -> |conversion|::Result<u8, Failure>
reaches none
requires !TagValidity::valid(frame)
ensures result in |conversion|::Result::Err
{ |conversion|::Result::Err { error: Failure::InvalidTag } }
machine decode<'frame>(source: @'frame Frame) -> |conversion|::Result<u8, Failure>
reaches none
ensures view_valid(source) == (result in |conversion|::Result::Ok)
{
    let frame: Frame = Frame { tag: source.tag, first: source.first };
    transition TagValidity::valid(frame) {
        true -> good(frame),
        false -> bad(frame)
    }
}
machine main() crashes? Trap {
    let frame: Frame = Frame { tag: 165u8, first: 1u8 };
    let decoded: |conversion|::Result<u8, Failure> = decode(@frame);
    transition decoded {
        |conversion|::Result::Ok { value as value } -> done(),
        |conversion|::Result::Err { error as error } -> failed()
    }
    machine done() { }
    machine failed() crashes Trap { crash Trap; }
}
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/conversion.omg", CONVERSION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

fn swapped(source: &str) -> String {
    let changed = source
        .replace("true -> good(frame),", "true -> bad(frame),")
        .replace("false -> bad(frame)", "false -> good(frame)");
    assert_ne!(changed, source, "the program is changed");
    changed
}

/// Every machine of a test program is an entry, so the test names the
/// helpers whose results are summarized, as a compilation names its private
/// machines.
fn summarized(elaboration: &mut source_compiler::test_support::lowering::Elaboration) {
    elaboration.local_results = elaboration.module.machines.iter().map(|m| m.id).collect();
}

#[test]
fn a_helper_test_of_a_record_decides_each_arm() {
    program(HELPER).judged(summarized).accepted();
}

/// With the arms swapped, neither call's requirement holds.
#[test]
fn a_helper_test_of_a_record_refuses_the_other_arm() {
    let rejection = program(&swapped(HELPER)).judged(summarized).rejected();
    assert_eq!(rejection.unproved.len(), 2, "{rejection:?}");
}

#[test]
fn a_member_test_of_a_record_decides_each_arm() {
    program(MEMBER).judged(|_| ()).accepted();
}

/// With the arms swapped, neither call's requirement holds, and the exit
/// guarantee that ties validity to `Ok` fails too.
#[test]
fn a_member_test_of_a_record_refuses_the_other_arm() {
    let rejection = program(&swapped(MEMBER)).judged(|_| ()).rejected();
    assert!(rejection.unproved.len() >= 2, "{rejection:?}");
}
