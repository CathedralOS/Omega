//! A transparent refinement's member restates no signature: its result has
//! the type of the requirement it refines (`wiki/spec/language/conformances.md`,
//! "Transparent refinements"). A clause that reads a payload of that result,
//! as the library's `RepresentationEncoding` does with
//! `Model::valid(@result.value)`, selects the payload field of the result's
//! applied type, and a field of generic data selects through the receiver's
//! application (`@result.value.value` in `RepresentationDecoding`).
//!
//! A generic machine can then forward a binder bounded by such a refinement
//! to a callee whose binder is bounded by the refined trait, as the
//! `representation_agreement` sample's `standard_agreement` does.
//!
//! A refinement member's own clause compares Boolean results with the builtin
//! equality (`Model::valid(source.frame) == (result in Ok)` in
//! `RepresentationDecoding`). The base requirement's view in the refining
//! scope carries that clause, so the call that reads the view answers it.
//!
//! An `Identity` between such a binder's call and `Ok { value: frame }`
//! constructs a payload sum whose payload is a type binder (`Frame`). The
//! sum's kernel constructor takes the declared payload carrier, so a
//! construction from the binder's own carrier stays an uninterpreted
//! constructor and a caller can forward the identity as its callee requires.

#[path = "../support/source_handoff.rs"]
mod program;

use program::Program;
use source_compiler::representations::source_state::expression::{ExpressionNode, MemberSelection};

const CONVERSION: &str =
    include_str!("../../../../../../../../../source/library/core/types/conversion.omg");
const FOUNDATION: &str =
    include_str!("../../../../../../../../../source/library/core/proof/foundation.omg");
const REPRESENTATION: &str =
    include_str!("../../../../../../../../../source/library/core/memory/representation.omg");

const FORWARDED: &str = r#"
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/memory/representation.omg;

data Pair [copy] { first: u8; last: u8; }
data NoResources [copy] { }
data Failure [copy] { case InvalidTag; }

machine use_encode<'value, Frame,
    const Encode: |conversion|::TryFrom<|representation|::RepresentationRequest<@'value Pair, NoResources>, Frame, Failure>>
    (value: @'value Pair) -> bool
{
    let encoded: |conversion|::Result<Frame, Failure> = Encode::try_from(|representation|::RepresentationRequest { value: value, resources: NoResources { } });
    transition encoded {
        |conversion|::Result::Ok { value as v } -> true,
        |conversion|::Result::Err { error as e } -> false
    }
}
machine agreement<'value, Frame,
    const Model: |representation|::RepresentationModel<Pair, Frame>,
    const Encode: |representation|::RepresentationEncoding<'value, Pair, NoResources, Frame, Failure, Model>>
    (value: @'value Pair) -> bool
{
    use_encode::<Frame, Encode>(value)
}
machine main() { }
"#;

const DECODED: &str = r#"
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/memory/representation.omg;

data Pair [copy] { first: u8; last: u8; }
data NoResources [copy] { }
data Failure [copy] { case InvalidTag; }

machine use_decode<'frame, Frame,
    const Decode: |conversion|::TryFrom<|representation|::RepresentationDecodeRequest<'frame, Frame, NoResources>, |representation|::RepresentationRequest<Pair, NoResources>, Failure>>
    (frame: @'frame Frame) -> bool
{
    let decoded: |conversion|::Result<|representation|::RepresentationRequest<Pair, NoResources>, Failure> = Decode::try_from(|representation|::RepresentationDecodeRequest { frame: frame, resources: NoResources { } });
    transition decoded {
        |conversion|::Result::Ok { value as v } -> true,
        |conversion|::Result::Err { error as e } -> false
    }
}
machine agreement<'frame, Frame,
    const Model: |representation|::RepresentationModel<Pair, Frame>,
    const Decode: |representation|::RepresentationDecoding<'frame, Pair, NoResources, Frame, Failure, Model>>
    (frame: @'frame Frame) -> bool
{
    use_decode::<Frame, Decode>(frame)
}
machine main() { }
"#;

const FORWARDED_IDENTITY: &str = r#"
use {omega}/language/core/types/conversion.omg;
use {omega}/language/core/proof/foundation.omg as proof;

data Failure [copy] { case Bad; }
trait Pure<Source, Destination, Error> = |conversion|::TryFrom<Source, Destination, Error> {
    machine * reaches none;
}
machine needs<Frame, const E: Pure<u8, Frame, Failure>>(value: u8, frame: Frame) reaches none
requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(E::try_from(value), |conversion|::Result::Ok { value: frame })
{ }
machine forwards<Frame, const E: Pure<u8, Frame, Failure>>(value: u8, frame: Frame) reaches none
requires |proof|::Identity::<|conversion|::Result<Frame, Failure>>(E::try_from(value), |conversion|::Result::Ok { value: frame })
{
    needs::<Frame, E>(value, frame);
}
machine main() { }
"#;

fn program(source: &str) -> Program {
    Program::try_of(&[
        ("product/main.omg", source),
        ("core/types/conversion.omg", CONVERSION),
        ("core/proof/foundation.omg", FOUNDATION),
        ("core/memory/representation.omg", REPRESENTATION),
    ])
    .unwrap_or_else(|refusal| panic!("{refusal:?}"))
}

/// The field each member read of a refinement's result selects, by the
/// path of its declaration.
fn result_fields(program: &Program, written: &str) -> Vec<String> {
    let trees = program.trees();
    trees
        .expression_table
        .iter_expressions()
        .filter(|(handle, _)| trees.expression_table.display_name(*handle) == written)
        .map(|(_, node)| {
            let ExpressionNode::Member(member) = node else {
                panic!("`{written}` is a member read: {node:?}")
            };
            let MemberSelection::Field(field) = member.selection else {
                panic!("`{written}` selects no field: {:?}", member.selection)
            };
            trees.symbols.display_path(field, "::")
        })
        .collect()
}

#[test]
fn a_refinement_result_payload_selects_the_payload_field() {
    let program = program(FORWARDED);
    let fields = result_fields(&program, "result.value");
    assert!(!fields.is_empty(), "the library reads `result.value`");
    assert!(
        fields.iter().all(|field| field == "Result::Ok::value"),
        "{fields:?}"
    );
}

#[test]
fn a_field_of_an_applied_payload_selects_through_the_application() {
    let program = program(FORWARDED);
    let fields = result_fields(&program, "result.value.value");
    assert!(!fields.is_empty(), "the library reads `result.value.value`");
    assert!(
        fields
            .iter()
            .all(|field| field == "RepresentationRequest::value"),
        "{fields:?}"
    );
}

#[test]
fn a_refinement_binder_is_forwarded_to_its_refined_trait() {
    program(FORWARDED).judged(|_| ()).accepted();
}

#[test]
fn a_refinement_member_clause_compares_boolean_results() {
    program(DECODED).judged(|_| ()).accepted();
}

#[test]
fn an_identity_over_a_generic_payload_is_forwarded() {
    program(FORWARDED_IDENTITY).judged(|_| ()).accepted();
}
