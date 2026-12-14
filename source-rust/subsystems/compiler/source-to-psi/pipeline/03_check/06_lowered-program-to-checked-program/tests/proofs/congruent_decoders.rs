//! A law stated over a closed member's call, such as the
//! `representation_agreement` sample's `first_decodes`:
//! `Identity(ReadFirst::try_from(frame), Ok { value: Pair { .. } })`.
//!
//! - A machine outside implementations proves such a law with the call
//!   unfolded to its body, and also states it as written, so a caller that cites it and then makes the same call learns
//!   the case and fields of the value its own call returns.
//! - A law cited through a named implementation, such as
//!   `FirstRejects::decode_rejects(frame)`, does the same for the call it
//!   names.
//! - A guarantee about a payload a return cannot hold, on a return no
//!   execution reaches, is discharged by the contradiction there.
//! - The published module keeps no law that equates a call with a built
//!   value; the program's own callers still use it.
//!
//! The spec rules: `wiki/spec/proofs/contracts.md` ("Repeated admitted pure
//! calls to the same operation with identical unchanged arguments evaluate to
//! the same Boolean"), `wiki/spec/language/domains.md` ("Total, pure machines
//! may appear as denotational terms inside propositions") and
//! `wiki/spec/language/state_contracts.md` ("Local call summaries").

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");

const DECODERS: &str = r#"
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/proof/foundation.omg as proof;

data Pair [copy] { first: u8; last: u8; }
data FirstFrame [copy] { tag: u8; first: u8; last: u8; }
data Failure [copy] { case InvalidTag; }

trait FrameValidity<Frame> {
    machine valid(frame: Frame) -> bool reaches none;
}
trait ValueConversion<Source, Destination, Error> = |conversion|::TryFrom<Source, Destination, Error> {
    machine * reaches none;
}
trait Rejects<Frame, const Decode: ValueConversion<Frame, Pair, Failure>, const Validity: FrameValidity<Frame>> {
    machine decode_rejects(frame: Frame) reaches none
    requires !Validity::valid(frame)
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(Decode::try_from(frame), |conversion|::Result::Err { error: Failure::InvalidTag });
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
FirstRejects satisfies Rejects<FirstFrame, ReadFirst, FirstValidity> {
    machine decode_rejects(frame: FirstFrame) reaches none
    requires !FirstValidity::valid(frame)
    ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadFirst::try_from(frame), |conversion|::Result::Err { error: Failure::InvalidTag }) { }
}

machine first_decodes(frame: FirstFrame) reaches none
requires FirstValidity::valid(frame)
ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadFirst::try_from(frame), |conversion|::Result::Ok { value: Pair { first: frame.first, last: frame.last } }) { }

machine read_first_valid(frame: FirstFrame) -> |conversion|::Result<Pair, Failure>
reaches none
requires FirstValidity::valid(frame)
ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(result, |conversion|::Result::Ok { value: Pair { first: frame.first, last: frame.last } })
{
    first_decodes(frame);
    ReadFirst::try_from(frame)
}

machine decode_first_valid(frame: FirstFrame) -> |conversion|::Result<Pair, Failure>
reaches none
requires FirstValidity::valid(frame)
ensures result in |conversion|::Result::Ok
ensures result.value.first == frame.first
ensures result.value.last == frame.last
{
    let decoded: |conversion|::Result<Pair, Failure> = read_first_valid(frame);
    transition decoded {
        |conversion|::Result::Err { error as error } -> |conversion|::Result::Err { error: error },
        |conversion|::Result::Ok { value as restored } -> |conversion|::Result::Ok { value: restored }
    }
}

machine decode_first_invalid(frame: FirstFrame) -> |conversion|::Result<Pair, Failure>
reaches none
requires !FirstValidity::valid(frame)
ensures result in |conversion|::Result::Err
{
    FirstRejects::decode_rejects(frame);
    ReadFirst::try_from(frame)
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

fn changed(from: &str, to: &str) -> String {
    let source = DECODERS.replace(from, to);
    assert_ne!(source, DECODERS, "the program is changed");
    source
}

#[test]
fn decoders_carry_their_laws_onto_their_calls() {
    program(DECODERS).judged(|_| ()).accepted();
}

/// The law gives `first` and `last` in their own places, so a result with
/// them swapped is unproved.
#[test]
fn a_swapped_payload_is_not_what_the_law_gives() {
    let swapped = changed(
        "ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(result, |conversion|::Result::Ok { value: Pair { first: frame.first, last: frame.last } })",
        "ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(result, |conversion|::Result::Ok { value: Pair { first: frame.last, last: frame.first } })",
    );
    let rejection = program(&swapped).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

/// The caller sees only the decoder's written contract, which says nothing
/// of its result, so without the cited law the result is unknown.
#[test]
fn without_the_law_the_call_says_nothing() {
    let uncited = changed("    first_decodes(frame);\n", "");
    let rejection = program(&uncited).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

#[test]
fn without_the_rejects_law_the_failure_is_unknown() {
    let uncited = changed("    FirstRejects::decode_rejects(frame);\n", "");
    let rejection = program(&uncited).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

/// The owner proves its law from the decoder's body, so a law that swaps
/// the payload is refused where it is stated.
#[test]
fn a_false_law_over_the_call_is_refused_where_it_is_stated() {
    let false_law = changed(
        "ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadFirst::try_from(frame), |conversion|::Result::Ok { value: Pair { first: frame.first, last: frame.last } }) { }",
        "ensures |proof|::Identity::<|conversion|::Result<Pair, Failure>>(ReadFirst::try_from(frame), |conversion|::Result::Ok { value: Pair { first: frame.last, last: frame.first } }) { }",
    );
    let rejection = program(&false_law).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

/// The rejects law says the call fails, so a success is refused.
#[test]
fn a_rejected_frame_does_not_decode() {
    let wrong = changed(
        "requires !FirstValidity::valid(frame)\nensures result in |conversion|::Result::Err\n",
        "requires !FirstValidity::valid(frame)\nensures result in |conversion|::Result::Ok\n",
    );
    let rejection = program(&wrong).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

/// When the call can fail, the `Err` return is reached and the payload
/// guarantee has nothing to hold on it.
#[test]
fn a_reachable_failure_keeps_its_payload_guarantee_owed() {
    let unguarded = changed(
        "    let decoded: |conversion|::Result<Pair, Failure> = read_first_valid(frame);\n",
        "    let decoded: |conversion|::Result<Pair, Failure> = ReadFirst::try_from(frame);\n",
    );
    let rejection = program(&unguarded).judged(|_| ()).rejected();
    assert!(!rejection.unproved.is_empty(), "{rejection:?}");
}

/// A Psi module never publishes a built value, so the published header of
/// `first_decodes` keeps only its law with the call unfolded to its body,
/// while the checked program's callers used the law as written.
#[test]
fn a_law_over_a_built_value_stays_out_of_the_published_module() {
    use semantic_vocabulary::{ClauseOperand, Proposition};
    use source_compiler::test_support::checking::{RouteVerdict, judge_compilation};
    use terminal_check_tables::compilation::TerminalCompilation;
    let program = program(DECODERS);
    let mut forms =
        judge_compilation(TerminalCompilation::Prepared(program.lowered.clone())).into_iter();
    let RouteVerdict::Accepted(closure) = forms.next().unwrap().unwrap() else {
        panic!("the decoders must check")
    };
    let published = closure.prepare_publication().unwrap();
    let decodes = program.position("first_decodes");
    let ensures = &published.module().machines[decodes].contract.ensures;
    assert_eq!(ensures.len(), 1, "{ensures:?}");
    let built = |proposition: &Proposition| {
        let mut found = false;
        let mut stack = vec![proposition];
        while let Some(next) = stack.pop() {
            match next {
                Proposition::DeclarationIdentity(identity) => {
                    found |= identity
                        .values
                        .iter()
                        .any(|value| matches!(value.operand, ClauseOperand::Construction { .. }));
                }
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    stack.extend(parts);
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => stack.extend([&**premise, &**conclusion]),
                _ => {}
            }
        }
        found
    };
    assert!(!built(&ensures[0].proposition), "{ensures:?}");
}
