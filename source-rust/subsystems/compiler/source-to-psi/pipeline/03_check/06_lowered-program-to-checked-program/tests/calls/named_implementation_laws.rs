//! A call that names a closed implementation whose trait takes a static
//! record argument, such as `FirstAgreement::decode_rejects(frame)` for
//! `FirstAgreement satisfies PairAgreement<FirstFrame, WriteFirst,
//! ReadFirst, FirstValidity>`, calls the implementation's member under the
//! trait's applied header, as a call naming any other implementation does.
//!
//! The spec rule: `wiki/spec/language/conformances.md` ("Implementations are
//! operation records").

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

/// A law whose clauses call through the record argument `Validity`, cited
/// by naming the implementation that supplies `V`.
const LAWS: &str = r#"
data Frame [copy] { tag: u8; }

trait FrameValidity<F> {
    machine valid(frame: F) -> bool reaches none;
}
trait Laws<F, const Validity: FrameValidity<F>> {
    machine kept(frame: F) reaches none
    requires Validity::valid(frame)
    ensures Validity::valid(frame);
}

V satisfies FrameValidity<Frame> {
    machine valid(frame: Frame) -> bool reaches none { frame.tag == 1u8 }
}
L satisfies Laws<Frame, V> {
    machine kept(frame: Frame) reaches none
    requires V::valid(frame)
    ensures V::valid(frame) { }
}

machine user(frame: Frame) reaches none
requires V::valid(frame)
{
    L::kept(frame);
}

machine main() { }
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[("product/main.omg", source)]).unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

#[test]
fn a_law_cited_through_its_named_implementation_is_checked() {
    program(LAWS).judged(|_| ()).accepted();
}

/// Without the caller's premise, the law's `requires` is unproved.
#[test]
fn a_cited_law_still_needs_its_requires() {
    let unguarded = LAWS.replace(
        "machine user(frame: Frame) reaches none\nrequires V::valid(frame)\n",
        "machine user(frame: Frame) reaches none\n",
    );
    assert_ne!(unguarded, LAWS);
    let rejection = program(&unguarded).judged(|_| ()).rejected();
    assert_eq!(rejection.unproved.len(), 1, "{rejection:?}");
}
