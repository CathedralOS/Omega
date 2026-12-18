// Unit tests verifying `requires_graph_storage_replay` triggers on atomic and
// primitive-storage operations and stays false for pure scalar constants.

use super::requires_graph_storage_replay;
use abstract_operations::AbstractOperation;
use semantic_vocabulary::{OperationId, ValueId};

#[test]
fn atomic_storage_requires_retained_graph_replay() {
    use abstract_operations::atomic::AbstractAtomicLocation;
    use abstract_operations::{AbstractAtomicEvent, AtomicResidencyEdge};
    use semantic_vocabulary::PlaceId;

    let operation = AbstractOperation::AtomicEvent {
        psi_operation: OperationId::new(1).unwrap(),
        event: AbstractAtomicEvent::Store {
            location: AbstractAtomicLocation {
                root: PlaceId::new(1).unwrap(),
                path: vec![terminal_psi::StructuralPathSegment::Field(
                    terminal_psi::TerminalIdentityIndex(1),
                )],
            },
            ordering: terminal_psi::MemoryOrdering::NoOrdering,
            value: ValueId::new(1).unwrap(),
        },
        reads_from: None,
        modification_after: Some(AtomicResidencyEdge::InitialResidency),
        resident_obligation: None,
    };
    assert!(requires_graph_storage_replay(&[operation]));
}

#[test]
fn replay_requirement_is_specific_to_primitive_storage_operations() {
    use abstract_operations::AbstractResult;
    use semantic_vocabulary::{IntegerSign, IntegerType, PlaceId, ScalarType, StructuralTypeId};
    use terminal_psi::{
        StructuralAccess, StructuralMultiplicity, StructuralOperationResult,
        StructuralParameterDeclaration,
    };

    let operation = OperationId::new(1).unwrap();
    let scalar = AbstractResult {
        value: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap()),
    };
    let result = StructuralOperationResult {
        qualification_establishments: Vec::new(),
        place: PlaceId::new(1).unwrap(),
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![],
        projected_qualifications: vec![],
        additional_input_qualifications: Vec::new(),
        claims: vec![],
    };
    let existing = [AbstractOperation::BooleanConstant {
        psi_operation: operation,
        result: scalar.value,
        value: true,
    }];
    assert!(!requires_graph_storage_replay(&[]));
    assert!(!requires_graph_storage_replay(&existing));
    for operation in [
        AbstractOperation::WriteOnlyPrimitiveStore {
            psi_operation: operation,
            path: Vec::new(),
            destination: abstract_operations::StructuralScalarStoreDestination::Parameter(
                StructuralParameterDeclaration {
                    place: result.place,
                    position: 0,
                    structural_type: result.structural_type,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::MutableBorrow,
                    qualifications: vec![],
                    projected_qualifications: vec![],
                    additional_input_qualifications: Vec::new(),
                },
            ),
            value: scalar,
            range_obligation: None,
        },
        AbstractOperation::EstablishPrimitiveLocal {
            psi_operation: operation,
            result: result.clone(),
            value: scalar,
            range_obligation: None,
        },
        AbstractOperation::PrimitiveLocalStore {
            psi_operation: operation,
            destination: result.place,
            value: scalar,
        },
        AbstractOperation::PrimitiveScalarRead {
            storage_scalar: scalar.scalar_type,
            psi_operation: operation,
            path: Vec::new(),
            result: scalar,
            source: result.place,
        },
    ] {
        assert!(requires_graph_storage_replay(std::slice::from_ref(
            &operation
        )));
        let mut mixed = existing.to_vec();
        mixed.push(operation);
        assert!(requires_graph_storage_replay(&mixed));
    }
}

mod temporary_stack;
