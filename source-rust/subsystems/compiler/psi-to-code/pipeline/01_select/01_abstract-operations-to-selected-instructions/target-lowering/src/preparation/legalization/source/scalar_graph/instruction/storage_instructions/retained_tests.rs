// Unit tests verifying that scalar storage read/store projectors depend only on retained target rows and admitted obligation facts.

use super::{project_primitive_scalar_read, project_structural_scalar_field_store};
use semantic_vocabulary::{
    MachineId, ObligationId, OperationId, PlaceId, StructuralFieldId, StructuralTypeId, ValueId,
};
use target_operations::{
    TargetStructuralRuntimeIndex, TargetUnitOperation, TargetUnitScalarArgumentSource,
};

#[test]
fn scalar_storage_operands_need_only_target_rows_and_admitted_facts() {
    let machine = MachineId::new(1).unwrap();
    let operation = OperationId::new(2).unwrap();
    let obligation = ObligationId::new(3).unwrap();
    let index_value = ValueId::new(4).unwrap();
    let scalar_type = target_operations::selector_carrier_type();
    let index = TargetStructuralRuntimeIndex {
        operand: TargetUnitScalarArgumentSource::Parameter {
            parameter_index: 0,
            source_value: index_value,
            scalar_type,
        },
        stride: 24,
        extent: Some(7),
        obligation,
    };
    let fact = optimization_unit::AcceptedObligationFact::new(
        terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([5; 32]),
        },
        [6; 32],
        machine,
        optimization_unit::PsiProvenance::Operation(operation),
        obligation,
        vec![7],
    );
    let place = PlaceId::new(1).unwrap();
    let path = vec![terminal_psi::StructuralPathSegment::RuntimeIndex {
        index: index_value,
        obligation,
    }];
    let read = TargetUnitOperation::PrimitiveScalarRead {
        storage_scalar: scalar_type,
        psi_operation: operation,
        result: abstract_operations::AbstractResult {
            value: ValueId::new(5).unwrap(),
            scalar_type,
        },
        source: place,
        path: path.clone().into(),
        indices: vec![index.clone()].into(),
    };
    let parameter = terminal_psi::StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        access: terminal_psi::StructuralAccess::MutableBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    let value = TargetUnitScalarArgumentSource::Parameter {
        parameter_index: 1,
        source_value: ValueId::new(6).unwrap(),
        scalar_type,
    };
    let store = TargetUnitOperation::StructuralScalarFieldStore {
        psi_operation: operation,
        destination: abstract_operations::StructuralScalarStoreDestination::Parameter(parameter),
        path: path.clone().into(),
        field: StructuralFieldId::new(1).unwrap(),
        storage_scalar: scalar_type,
        destination_storage: target_operations::TargetStructuralArgumentSource::BlockParameter {
            block: semantic_vocabulary::BlockId::new(1).unwrap(),
            place,
        },
        field_byte_offset: 16,
        field_byte_size: 8,
        source: value,
        indices: vec![index].into(),
    };
    let lowered_read =
        project_primitive_scalar_read(machine, std::slice::from_ref(&fact), &read).unwrap();
    let legalized_operations::LegalizedScalarInstructionKind::PrimitiveScalarRead {
        source,
        path: actual_path,
        storage_scalar,
        indices,
    } = lowered_read
    else {
        panic!("read");
    };
    assert_eq!(
        (source, actual_path, storage_scalar),
        (place, std::sync::Arc::from(path.as_slice()), scalar_type)
    );
    assert_eq!(
        (
            indices[0].operand.value,
            indices[0].stride,
            indices[0].extent,
            indices[0].accepted_fact
        ),
        (index_value, 24, Some(7), fact.identity)
    );
    let lowered_store =
        project_structural_scalar_field_store(machine, std::slice::from_ref(&fact), &store)
            .unwrap();
    let legalized_operations::LegalizedScalarInstructionKind::StructuralScalarFieldStore {
        value: actual_value,
        byte_offset,
        byte_size,
        indices,
        ..
    } = lowered_store
    else {
        panic!("store");
    };
    assert_eq!(
        (
            actual_value.value,
            actual_value.scalar_type,
            byte_offset,
            byte_size
        ),
        (value.source_value(), scalar_type, 16, 8)
    );
    assert_eq!(indices[0].accepted_fact, fact.identity);

    let callable = |id| {
        semantic_vocabulary::ScalarType::Callable(
            semantic_vocabulary::CallableContractId::new(id).unwrap(),
        )
    };
    let mut opened_store = store.clone();
    let TargetUnitOperation::StructuralScalarFieldStore {
        storage_scalar,
        source: TargetUnitScalarArgumentSource::Parameter { scalar_type, .. },
        ..
    } = &mut opened_store
    else {
        panic!("parameter store");
    };
    *storage_scalar = callable(1);
    *scalar_type = callable(2);
    let opened_store =
        project_structural_scalar_field_store(machine, std::slice::from_ref(&fact), &opened_store)
            .unwrap();
    assert!(matches!(
        opened_store,
        legalized_operations::LegalizedScalarInstructionKind::StructuralScalarFieldStore {
            storage_scalar, value, ..
        } if storage_scalar == callable(1) && value.scalar_type == callable(2)
    ));

    assert!(project_primitive_scalar_read(machine, &[], &read).is_err());
    assert!(project_structural_scalar_field_store(machine, &[], &store).is_err());
    assert!(
        project_primitive_scalar_read(
            MachineId::new(9).unwrap(),
            std::slice::from_ref(&fact),
            &read
        )
        .is_err()
    );
    assert!(
        project_structural_scalar_field_store(MachineId::new(9).unwrap(), &[fact], &store).is_err()
    );
}
