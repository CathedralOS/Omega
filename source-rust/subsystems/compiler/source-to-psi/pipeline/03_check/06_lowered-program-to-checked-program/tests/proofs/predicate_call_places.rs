//! A Boolean machine called in a clause is read over its formals, then each
//! structural formal is renamed to the caller's actual place
//! (`wiki/spec/language/state_contracts.md`). Renaming can reverse an equality's
//! canonical operand order: `represents(frame, value)` reads
//! `frame.first == value.first`, and a caller whose first parameter is
//! `value` swaps the places. The restated clause keeps canonical order, so
//! the caller's contract publishes.

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;
use source_compiler::test_support::checking::{RouteVerdict, judge_compilation};
use terminal_check_tables::compilation::TerminalCompilation;

const SWAPPED: &str = r#"
data Pair [copy] { first: u8; last: u8; }
data Frame [copy] { tag: u8; first: u8; last: u8; }
trait Model<Value, Encoded> {
    machine represents<'view, 'value>(frame: @'view Encoded, value: @'value Value) -> bool reaches none;
}
data PairModel { }
PairModel satisfies Model<Pair, Frame> {
    machine represents<'view, 'value>(frame: @'view Frame, value: @'value Pair) -> bool
    reaches none { frame.first == value.first && frame.last == value.last }
}
machine needs<'value, 'frame>(value: @'value Pair, frame: @'frame Frame) -> bool
requires PairModel::represents(frame, value)
{ true }
machine main() {
    let pair: Pair = Pair { first: 1u8, last: 2u8 };
    let frame: Frame = Frame { tag: 0u8, first: 1u8, last: 2u8 };
    let held: bool = needs(pair, frame);
}
"#;

#[test]
fn a_predicate_call_over_swapped_places_publishes_its_caller() {
    let program = Program::try_of(&[("product/main.omg", SWAPPED)])
        .unwrap_or_else(|refusal| panic!("{refusal:?}"));
    let mut forms = judge_compilation(TerminalCompilation::Prepared(program.lowered)).into_iter();
    let RouteVerdict::Accepted(closure) = forms.next().unwrap().unwrap() else {
        panic!("the swapped call must check")
    };
    closure
        .prepare_publication()
        .unwrap_or_else(|error| panic!("{error:?}"));
}
