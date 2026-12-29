// Unit tests for `ElementView` descriptor-home matching, qualification preservation, and relocation.

use super::ElementView;
use crate::boundary::values::TerminalStructuralValue;
use semantic_vocabulary::{PlaceId, StructuralDomainId, StructuralTypeId};
use terminal_psi::{StructuralAccess, StructuralPathQualification, StructuralPathSegment};

#[test]
fn immutable_sequence_requires_complete_backing_and_exact_relocated_home() {
    use super::immutable_sequence::ImmutableStructuralSequence;
    use crate::boundary::values::StructuralRuntimePlace;
    // Model values deliberately have no qualifiers or authority. This
    // tests the real backing/relocation owner, not source acceptance.
    let element = StructuralTypeId::new(1).unwrap();
    let child = TerminalStructuralValue::minted(17, element, Vec::new());
    assert!(ImmutableStructuralSequence::from_values(2, [Ok(child.clone())], None).is_err());
    assert!(
        ImmutableStructuralSequence::from_values(1, [Ok(child.clone()), Ok(child.clone())], None)
            .is_err()
    );
    let elements = ImmutableStructuralSequence::from_values(
        2,
        [
            Ok(child),
            Ok(TerminalStructuralValue::minted(18, element, Vec::new())),
        ],
        None,
    )
    .unwrap();
    let original =
        TerminalStructuralValue::minted(19, StructuralTypeId::new(2).unwrap(), Vec::new());
    let view =
        ElementView::immutable_sequence(elements, original.clone(), PlaceId::new(1).unwrap());
    let source = StructuralRuntimePlace::from(&original);
    let mut destination = source.clone();
    destination.opaque_identity += 1;
    let relocated = view.relocated_descriptor(&source, &destination).unwrap();
    let mut expected = original.clone();
    expected.opaque_identity = destination.opaque_identity;
    assert_eq!(relocated.len(), 2);
    assert!(relocated.matches_descriptor_home(&expected));
    assert!(!relocated.matches_descriptor_home(&original));
    assert!(
        relocated
            .relocated_descriptor(&source, &destination)
            .is_err(),
        "old owner is no authority for the new descriptor"
    );
    expected.structural_type = StructuralTypeId::new(3).unwrap();
    assert!(
        !relocated.matches_descriptor_home(&expected),
        "equal storage does not replace the declared carrier"
    );
}

#[test]
fn descriptor_home_survives_checked_membership_changes() {
    let original =
        TerminalStructuralValue::minted(17, StructuralTypeId::new(3).unwrap(), Vec::new());
    let view = ElementView::structural(
        original.clone(),
        4,
        StructuralAccess::MutableBorrow,
        None,
        PlaceId::new(9).unwrap(),
    )
    .with_descriptor_home(original.clone());
    let mut qualified = original.clone();
    qualified
        .qualifications
        .push(StructuralDomainId::new(2).unwrap());
    qualified
        .projected_qualifications
        .push(StructuralPathQualification {
            path: [StructuralPathSegment::FixedIndex(1)].into(),
            domain: StructuralDomainId::new(5).unwrap(),
        });
    assert!(view.matches_descriptor_home(&qualified));
    assert!(view.matches_bound_descriptor_home(&original, &qualified));
    assert!(ElementView::same_descriptor_home(&qualified, &original));
    assert!(original.qualifications.is_empty());
    assert!(original.projected_qualifications.is_empty());
}

#[test]
fn descriptor_home_keeps_occurrence_path_and_carrier_distinct() {
    let original =
        TerminalStructuralValue::minted(17, StructuralTypeId::new(3).unwrap(), Vec::new());
    let view = ElementView::structural(
        original.clone(),
        4,
        StructuralAccess::MutableBorrow,
        None,
        PlaceId::new(9).unwrap(),
    )
    .with_descriptor_home(original.clone());
    let mut another = original.clone();
    another.opaque_identity += 1;
    assert!(!view.matches_descriptor_home(&another));
    assert!(!view.matches_bound_descriptor_home(&original, &another));
    let mut projected = original.clone();
    projected.path.push(StructuralPathSegment::FixedIndex(0));
    assert!(!view.matches_descriptor_home(&projected));
    let mut recast = original.clone();
    recast.structural_type = StructuralTypeId::new(4).unwrap();
    assert!(!view.matches_descriptor_home(&recast));
}

#[test]
fn a_root_binding_never_supplies_a_missing_or_stale_view_home() {
    use crate::engine::calls::frames::tests::empty_program;
    use crate::engine::execution::TerminalExecution;

    let mut execution =
        TerminalExecution::start_with_program(empty_program(), &[], Default::default(), None, None)
            .unwrap();
    let place = PlaceId::new(1).unwrap();
    let argument = terminal_psi::StructuralArgument {
        place,
        path: vec![].into(),
        access: StructuralAccess::SharedBorrow,
    };
    let array = TerminalStructuralValue::minted(17, StructuralTypeId::new(1).unwrap(), vec![]);
    let original = TerminalStructuralValue::minted(18, StructuralTypeId::new(2).unwrap(), vec![]);
    let mut copy = original.clone();
    copy.opaque_identity += 1;
    let view = ElementView::structural(array, 4, argument.access, None, place)
        .with_descriptor_home(original.clone());
    let window = view.subslice(1, 3, argument.access).unwrap();
    execution
        .structural_values
        .insert(place, copy.clone())
        .unwrap();
    for invalid in [view, window.clone()] {
        execution
            .element_view_values
            .insert(place, invalid)
            .unwrap();
        assert!(execution.element_view_argument(&argument, &copy).is_err());
        assert!(execution.element_view_at_resolved_home(&copy).is_err());
    }
    execution
        .element_view_values
        .insert(place, window.with_descriptor_home(copy.clone()))
        .unwrap();
    assert_eq!(
        execution
            .element_view_argument(&argument, &copy)
            .unwrap()
            .len(),
        2
    );
    assert!(
        execution
            .element_view_argument(&argument, &original)
            .is_err()
    );
}
