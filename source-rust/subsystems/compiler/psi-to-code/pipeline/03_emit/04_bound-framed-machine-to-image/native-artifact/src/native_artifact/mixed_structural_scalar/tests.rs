// Unit tests for `mixed_structural_scalar::matches_terminal_machine`, verifying exact semantic roster matching and rejection of drifted access profiles or fresh IDs.

use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
use semantic_vocabulary::{
    BlockId, ContractId, IntegerSign, IntegerType, MachineId, PlaceId, ScalarType,
    StructuralTypeId, ValueId,
};
use target_vocabulary::{
    MixedStructuralScalarFunctionAbi, ScalarAbiValue, TargetStructuralParameter,
};
use terminal_psi::{
    StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration, TerminalMachine,
    TerminalMachineResult, ValueDeclaration,
};

use super::matches_terminal_machine;

fn fixture() -> (TerminalMachine, MixedStructuralScalarFunctionAbi) {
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
    let machine = TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        id: MachineId::new(1).expect("machine"),
        attachment: None,
        ranked_scc: None,
        structural_places: Vec::new(),
        call_formations: Vec::new(),
        block_entry_claims: Vec::new(),
        loan_completions: Vec::new(),
        content_identity_reshuffles: Vec::new(),
        content_partition_compositions: Vec::new(),
        entry: BlockId::new(1).expect("entry"),
        blocks: Vec::new(),
        contract: terminal_psi::MachineContract {
            selected_application: None,
            closed_reach_application: None,
            published_synchronous_entries: Vec::new(),
            declared_service_reach: None,
            declaration: None,
            parameter_order: vec![
                terminal_psi::BoundaryParameterKind::Structural,
                terminal_psi::BoundaryParameterKind::Scalar,
            ],
            parameters: vec![ValueDeclaration {
                qualifications: Default::default(),
                id: scalar_parameter,
                scalar_type: ScalarType::Integer(integer),
            }],
            structural_parameters: vec![StructuralParameterDeclaration {
                place: structural_parameter,
                position: 0,
                structural_type,
                multiplicity: StructuralMultiplicity::Affine,
                access: StructuralAccess::Owned,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            }],
            result: TerminalMachineResult::Scalar(ValueDeclaration {
                qualifications: Default::default(),
                id: result,
                scalar_type: ScalarType::Integer(integer),
            }),
            entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            content_entry_claims: Vec::new(),
            ..terminal_psi::MachineContract::empty(ContractId::new(1).expect("contract"))
        },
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
            projected_qualifications: Vec::new(),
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
    assert!(matches_terminal_machine(&machine, &abi));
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
        machine.structural_parameters[0].access = access;
        abi.structural_parameters[0].access = access;
        assert!(matches_terminal_machine(&machine, &abi), "{access:?}");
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
        assert!(
            !matches_terminal_machine(&machine, &drifted),
            "{retained:?}"
        );
    }
}

#[test]
fn fresh_semantic_ids_do_not_self_authenticate() {
    let (machine, abi) = fixture();

    let mut drifted = abi.clone();
    drifted.scalar_parameters[0].value = ValueId::new(11).expect("drifted parameter");
    assert!(!matches_terminal_machine(&machine, &drifted));

    let mut drifted = abi.clone();
    drifted.result.value = ValueId::new(12).expect("drifted result");
    assert!(!matches_terminal_machine(&machine, &drifted));

    let mut drifted = abi;
    drifted.structural_parameters[0].place = PlaceId::new(13).expect("drifted place");
    assert!(!matches_terminal_machine(&machine, &drifted));
}
