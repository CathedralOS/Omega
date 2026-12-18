// Unit tests for `ProductDeclarationRequest` shape validation,
// `CollectionMeasure` spellings, and `BuildOperation` call-target round-trips.

use super::AuthoredDeclarationSelectionIntrinsic;
use super::{BuildOperation, CollectionMeasure};
use source_text::SourceSpan;
use source_text::{SourceId, Span};

fn source_span(start: usize, end: usize) -> SourceSpan {
    SourceSpan::new(SourceId(7), Span::new(start, end))
}

#[test]
fn wire_request_formation_names_unknown_and_repeated_facts() {
    let request = |facts: &[&str]| super::ProductDeclarationRequest {
        source_span: source_span(1, 30),
        operation: BuildOperation::WireCompatibilityRequest,
        operands: ["Edge", "Lineage", "Local", "Peer"]
            .into_iter()
            .chain(facts.iter().copied())
            .map(|name| super::ProductDeclarationOperand {
                path: name.to_owned(),
                source_span: source_span(2, 5),
                application: None,
            })
            .collect(),
    };
    assert_eq!(request(&["Readable", "Writable"]).validate_shape(), Ok(()));
    assert_eq!(
        request(&["Imaginary"]).validate_shape(),
        Err("unknown wire compatibility fact `Imaginary`".to_owned())
    );
    assert_eq!(
        request(&["Readable", "Readable"]).validate_shape(),
        Err("wire compatibility fact `Readable` is requested twice".to_owned())
    );
}

#[test]
fn collection_measure_spellings_round_trip() {
    for measure in CollectionMeasure::ALL {
        assert_eq!(
            CollectionMeasure::from_authored_spelling(measure.authored_spelling()),
            Some(measure),
            "{} must select the measure it spells",
            measure.authored_spelling()
        );
    }
}

#[test]
fn collection_measure_spellings_are_the_exact_authored_vocabulary() {
    assert_eq!(
        CollectionMeasure::ALL.map(CollectionMeasure::authored_spelling),
        ["length", "capacity"]
    );
    for spelling in ["len", "Length", "LENGTH", "as_slice", "bytes", "cap", ""] {
        assert_eq!(
            CollectionMeasure::from_authored_spelling(spelling),
            None,
            "`{spelling}` names no compiler-owned measure"
        );
    }
}

#[test]
fn collection_measures_map_onto_their_intrinsic_selection_targets() {
    assert_eq!(
        CollectionMeasure::Length.intrinsic(),
        AuthoredDeclarationSelectionIntrinsic::CollectionLength
    );
    assert_eq!(
        CollectionMeasure::Capacity.intrinsic(),
        AuthoredDeclarationSelectionIntrinsic::CollectionCapacity
    );
}

#[test]
fn build_operation_spellings_round_trip() {
    for operation in BuildOperation::ALL {
        let target = operation.authored_spelling();
        assert_eq!(
            BuildOperation::from_call_target(target),
            Some(operation),
            "`{target}` must select the operation it spells"
        );
    }
}

#[test]
fn build_operation_spellings_reject_non_operations() {
    assert_eq!(
        BuildOperation::from_call_target("accept_boundary"),
        Some(BuildOperation::BoundaryAcceptance)
    );
    assert_eq!(
        BuildOperation::from_call_target("require_wire_compatibility"),
        Some(BuildOperation::WireCompatibilityRequest)
    );
    for spelling in [
        "accept_boundary#pkg::Console",
        "wire_compatibility",
        "wire_compatibility#Edge#Lineage#Local#Peer#Readable",
        "accept_boundary::Console",
        "select_provider#Console",
        "enable#Fast",
        "exclude_crash",
        "dependency",
        "build_dependency",
        "as_slice",
        "length",
        "select_providers",
        "Select_Provider",
        "SELECT_PROVIDER",
        "select_provider ",
        "write",
        "write_error_line",
        "",
    ] {
        assert_eq!(
            BuildOperation::from_call_target(spelling),
            None,
            "`{spelling}` names no toolchain-owned build operation"
        );
    }
}
