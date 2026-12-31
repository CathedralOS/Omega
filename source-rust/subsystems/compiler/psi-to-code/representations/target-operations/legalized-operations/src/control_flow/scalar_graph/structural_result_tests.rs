// Unit tests for `LegalizedScalarInstructionKind::get_structural_result` across reference, call, and lifecycle forms.

use super::{LegalizedScalarCall, LegalizedScalarInstructionKind};
use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use semantic_vocabulary::{MachineId, PlaceId, StructuralTypeId};
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
};

fn result() -> StructuralOperationResult {
    StructuralOperationResult {
        place: PlaceId::new(1).unwrap(),
        structural_type: StructuralTypeId::new(2).unwrap(),
        multiplicity: StructuralMultiplicity::Affine,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: vec![].into(),
        claims: vec![].into(),
    }
}

#[test]
fn structural_result_lookup_preserves_the_declared_result_without_admission() {
    let expected = result();
    let reference = LegalizedScalarInstructionKind::EstablishReference {
        result: expected.clone(),
        storage: None,
        indices: std::sync::Arc::from([]),
        source: StructuralArgument {
            place: PlaceId::new(3).unwrap(),
            path: vec![].into(),
            access: StructuralAccess::MutableBorrow,
        },
        shape: ValueShape::integer(8, 8),
    };
    assert_eq!(reference.get_structural_result(), Some(&expected));
    let mut linear = expected.clone();
    linear.multiplicity = StructuralMultiplicity::Linear;
    let zeroed = LegalizedScalarInstructionKind::EstablishZeroedStructural {
        result: linear.clone(),
        shape: ValueShape::integer(8, 8),
    };
    assert_eq!(zeroed.get_structural_result(), Some(&linear));
    assert!(
        LegalizedScalarInstructionKind::ReleaseReference {
            source: expected.place,
            path: std::sync::Arc::from([]),
        }
        .get_structural_result()
        .is_none()
    );
}

#[test]
fn structural_call_result_lookup_preserves_absence_and_presence() {
    let expected = result();
    let mut call = LegalizedScalarCall {
        suspension_crossing: None,
        descriptor_origins: std::sync::Arc::from([]),
        access_bindings: std::sync::Arc::from([]),
        source: target_vocabulary::NativeCallOrigin::Authored,
        target: target_vocabulary::AbstractCallTarget::Machine(MachineId::new(1).unwrap()),
        call_plan: evaluate_call_plan(
            CallingPolicy::Aapcs64,
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap(),
        arguments: vec![].into(),
        result_placement: None,
        structural_result: None,
        claim_transfers: vec![].into(),
        requirement_obligations: vec![].into(),
        crash_continuations: vec![].into(),
    };
    assert!(
        LegalizedScalarInstructionKind::Call(call.clone().into())
            .get_structural_result()
            .is_none()
    );
    call.structural_result = Some(expected.clone());
    assert_eq!(
        LegalizedScalarInstructionKind::Call(call.into()).get_structural_result(),
        Some(&expected)
    );
}

#[test]
fn lifecycle_result_lookup_retains_custody_and_does_not_become_a_scalar() {
    let mut expected = result();
    expected
        .qualifications
        .push(semantic_vocabulary::StructuralDomainId::new(9).expect("domain"));
    let instruction = LegalizedScalarInstructionKind::AccessLifecycle {
        boundary: semantic_vocabulary::BoundaryMachineId::new(1).expect("boundary"),
        operands: operation_operands::access_lifecycles::AccessLifecycleOperands::View {
            storage: StructuralArgument {
                place: PlaceId::new(8).expect("original owner"),
                path: vec![].into(),
                access: StructuralAccess::SharedBorrow,
            },
            profile: StructuralArgument {
                place: PlaceId::new(9).expect("original profile"),
                path: vec![].into(),
                access: StructuralAccess::SharedBorrow,
            },
        },
        indices: std::sync::Arc::from([]),
        result: expected.clone(),
    };
    assert_eq!(instruction.get_structural_result(), Some(&expected));
}
