//! A trait requirement with its own lifetime binders, such as
//! `represents<'view, 'value>(frame: @'view Frame, value: @'value Value)`,
//! is checked once in its own generic form. That form quantifies the trait's
//! type binders and the requirement's own, so storage for `Value` names the
//! binder it belongs to. Before this, the form listed no binders and the
//! checker stopped with "symbolic storage changed its exact source binder".
//!
//! The spec rules: `wiki/spec/language/generics.md` (a generic body is checked
//! once for every value of its binders).

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

const MODEL: &str = r#"
use {omega}/language/core/proof/foundation.omg as proof;
data Pair [copy] { first: u8; last: u8; }
trait Model<Value, Frame> {
    machine represents<'view, 'value>(frame: @'view Frame, value: @'value Value) -> bool
    reaches none;
    machine unique<'view, 'left, 'right>(frame: @'view Frame, left: @'left Value, right: @'right Value)
    reaches none
    requires represents(frame, left)
    ensures |proof|::Identity::<Value>(left, right);
}
machine main() { }
"#;

#[test]
fn a_requirement_with_its_own_lifetimes_is_checked_in_its_form() {
    Program::try_of(&[
        ("product/main.omg", MODEL),
        ("core/proof/foundation.omg", FOUNDATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
    .judged(|_| ())
    .accepted();
}
