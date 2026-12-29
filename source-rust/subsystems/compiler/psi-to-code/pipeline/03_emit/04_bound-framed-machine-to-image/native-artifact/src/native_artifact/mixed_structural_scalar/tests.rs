// Unit tests for `mixed_structural_scalar::matches_function`, verifying exact semantic roster matching and rejection of drifted access profiles or fresh IDs.

use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use semantic_vocabulary::{
    IntegerSign, IntegerType, MachineId, PlaceId, ScalarType, StructuralTypeId, ValueId,
};
use target_vocabulary::{
    MixedStructuralScalarFunctionAbi, ScalarAbiValue, TargetStructuralParameter,
};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

use super::matches_function;

fn fixture() -> (
    super::EmissionFunctionFacts,
    MixedStructuralScalarFunctionAbi,
) {
    let integer = IntegerType::new(IntegerSign::Signed, 32).expect("i32");
    let shape = ValueShape::integer(4, 4);
    let call_plan = evaluate_call_plan(
        CallingPolicy::SystemVAMD64,
        &CallSignature {
            parameters: vec![shape, shape],
            result: Some(shape),
        },
    )
    .expect("mixed call plan");
    let scalar_parameter = ValueId::new(1).expect("scalar parameter");
    let structural_parameter = PlaceId::new(2).expect("structural parameter");
    let result = ValueId::new(3).expect("result");
    let structural_type = StructuralTypeId::new(4).expect("structural type");
    let machine = super::EmissionFunctionFacts {
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        source_occurrences: std::sync::Arc::from([]),
        descriptors: std::sync::Arc::from([]),
        primitive_locals: std::sync::Arc::from([]),
        scalar_call_results: std::sync::Arc::from([]),
        ram_obligations: std::sync::Arc::from([]),
        entry_claims: std::sync::Arc::from([]),
        parameters: std::sync::Arc::from([operation_operands::values::AbstractParameter {
            value: scalar_parameter,
            scalar_type: ScalarType::Integer(integer),
        }]),
        result: operation_operands::values::AbstractFunctionResult::Scalar(
            operation_operands::values::AbstractResult {
                value: result,
                scalar_type: ScalarType::Integer(integer),
            },
        ),
        structural_parameters: std::sync::Arc::from([StructuralParameterDeclaration {
            place: structural_parameter,
            position: 0,
            structural_type,
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }]),
    };
    let abi = MixedStructuralScalarFunctionAbi {
        scalar_parameters: vec![ScalarAbiValue {
            value: scalar_parameter,
            scalar_type: semantic_vocabulary::ScalarType::Integer(integer),
            placement: call_plan.parameters[0].clone(),
        }],
        structural_parameters: vec![TargetStructuralParameter {
            place: structural_parameter,
            structural_type,
            multiplicity: StructuralMultiplicity::Affine,
            access: StructuralAccess::Owned,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: call_plan.parameters[1].clone(),
        }],
        result: ScalarAbiValue {
            value: result,
            scalar_type: ScalarType::Integer(integer),
            placement: call_plan.result.clone().expect("result placement"),
        },
        call_plan,
    };
    (machine, abi)
}

#[test]
fn exact_semantic_roster_rejoins_terminal() {
    let (machine, abi) = fixture();
    assert!(matches_function(&machine, &abi));
}

#[test]
fn every_access_profile_rejoins_terminal() {
    for access in [
        StructuralAccess::Owned,
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        let (mut machine, mut abi) = fixture();
        let mut structural_parameters = machine.structural_parameters.to_vec();
        structural_parameters[0].access = access;
        machine.structural_parameters = structural_parameters.into();
        abi.structural_parameters[0].access = access;
        assert!(matches_function(&machine, &abi), "{access:?}");
    }
}

#[test]
fn mismatched_access_profiles_reject() {
    let (machine, abi) = fixture();
    for retained in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        let mut drifted = abi.clone();
        drifted.structural_parameters[0].access = retained;
        assert!(!matches_function(&machine, &drifted), "{retained:?}");
    }
}

#[test]
fn fresh_semantic_ids_do_not_self_authenticate() {
    let (machine, abi) = fixture();

    let mut drifted = abi.clone();
    drifted.scalar_parameters[0].value = ValueId::new(11).expect("drifted parameter");
    assert!(!matches_function(&machine, &drifted));

    let mut drifted = abi.clone();
    drifted.result.value = ValueId::new(12).expect("drifted result");
    assert!(!matches_function(&machine, &drifted));

    let mut drifted = abi;
    drifted.structural_parameters[0].place = PlaceId::new(13).expect("drifted place");
    assert!(!matches_function(&machine, &drifted));
}
