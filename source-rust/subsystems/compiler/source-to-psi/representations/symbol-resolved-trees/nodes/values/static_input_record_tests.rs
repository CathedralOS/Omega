use crate::declaration_selection::AuthoredDeclarationSelectionExposure;
use crate::declaration_selection::AuthoredDeclarationSelectionKind;
use crate::source_resolved::expression::StaticMachineArgument;
use crate::source_selections::AuthoredDeclarationSelections;
use record_storage::{RecordLimits, decode, encode};
use symbols::SymbolHandle;

#[test]
fn exact_static_input_attachment_round_trips_and_refuses_the_old_marker() {
    let selected = SymbolHandle::from_parts(3, 5);
    let mut ledger = AuthoredDeclarationSelections::default();
    let occurrence = ledger
        .record_resolved(
            source_text::SourceSpan::new(source_text::SourceId(0), source_text::Span::new(1, 2)),
            AuthoredDeclarationSelectionExposure::PrivateImplementation,
            AuthoredDeclarationSelectionKind::StaticArgument,
            selected,
        )
        .unwrap();
    let argument = StaticMachineArgument {
        authored_selection: Some(occurrence),
        authored_selection_target: Some(selected),
        symbol: selected,
        projected_requirement: Some(Box::new(
            crate::source_resolved::expression::ProjectedRequirement {
                conformance: SymbolHandle::from_parts(7, 5),
                requirement: SymbolHandle::from_parts(8, 5),
            },
        )),
        signature_free_requirement: Some(Box::new(Ok(
            crate::source_resolved::expression::ResolvedSignatureFreeRequirement {
                trait_definition: SymbolHandle::from_parts(4, 5),
                declaring_trait: SymbolHandle::from_parts(6, 5),
                requirement: selected,
            },
        ))),
        ..Default::default()
    };
    let mut bytes = encode(&argument, RecordLimits::default()).unwrap();
    assert_eq!(
        decode::<StaticMachineArgument>(&bytes, RecordLimits::default()).unwrap(),
        argument
    );
    let previous_marker = encode(b"ARGSEL2", RecordLimits::default()).unwrap();
    bytes[..previous_marker.len()].copy_from_slice(&previous_marker);
    assert!(decode::<StaticMachineArgument>(&bytes, RecordLimits::default()).is_err());
}
