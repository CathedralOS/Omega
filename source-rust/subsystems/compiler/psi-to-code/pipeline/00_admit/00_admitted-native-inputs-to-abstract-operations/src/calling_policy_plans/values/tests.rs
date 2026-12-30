// Unit test for `calling_policy_plans::values`: verifies `signature_contents` and `plan_value` round-trip a declared record field through an interpreted policy machine and reject missing fields.

use super::*;
use semantic_vocabulary::{BlockId, ContractId, EdgeId, MachineId, PlaceId, StructuralFieldId};
use semantic_vocabulary::{ScalarType, StructuralPlaceKind};
use terminal_interpreter::{
    TerminalExecutionStatus, TerminalInstantiation, TerminalStructuralInputs,
    TerminalStructuralValue,
};
use terminal_psi::{
    Block, BoundaryParameterKind, MachineContract, RegisterTargetApplicability, StructuralAccess,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralRecordStorage,
    StructuralResultDeclaration, StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine,
    TerminalMachineResult, TerminalModule, Terminator,
};
fn type_id() -> StructuralTypeId {
    StructuralTypeId::new(1).unwrap()
}
fn machine() -> TerminalMachine {
    let place = PlaceId::new(1).unwrap();
    let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
    contract
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: type_id(),
            access: StructuralAccess::Owned,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        });
    contract
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    contract.result = TerminalMachineResult::Structural(StructuralResultDeclaration {
        place: PlaceId::new(2).unwrap(),
        structural_type: type_id(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    });
    let entry = BlockId::new(1).unwrap();
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: MachineId::new(1).unwrap(),
        attachment: None,
        ranked_scc: None,
        structural_places: vec![
            StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            },
            StructuralPlaceDeclaration {
                id: PlaceId::new(2).unwrap(),
                kind: StructuralPlaceKind::Result,
            },
        ]
        .into(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry,
        blocks: vec![Block::plain(
            entry,
            Vec::new(),
            Terminator::ReturnStructural {
                edge: EdgeId::new(1).unwrap(),
                source: place,
                returned_claims: Vec::new(),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract,
    }
}

fn echo_record() -> terminal_codec::CanonicalTerminalArtifact {
    let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
    let mut labels = terminal_psi::TerminalIdentityTableBuilder::default();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: type_id(),
            identity: labels.intern("PolicySignature"),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: labels.intern("available"),
                    relevance: Default::default(),
                    field_type: StructuralFieldType::Scalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        });
    module.machines.push(machine());
    module.identities = labels.build();
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    terminal_codec::CanonicalTerminalArtifact::from_parts(module, record, None).unwrap()
}

#[test]
fn projects_a_declared_field_through_the_interpreted_policy() {
    let artifact = echo_record();
    let program = TerminalProgram::borrow(artifact.view()).unwrap();
    let signature = BuildTimeValue::Struct {
        type_name: "PolicySignature".into(),
        fields: vec![("available".into(), BuildTimeValue::Bool(true))],
    };
    let contents = [signature_contents(&program, type_id(), &signature).unwrap()];
    let arguments = [TerminalStructuralValue::minted(1, type_id(), Vec::new())];
    let mut instance = program
        .instantiate(TerminalInstantiation {
            structural_inputs: TerminalStructuralInputs {
                arguments: &arguments,
                contents: &contents,
                ..Default::default()
            },
            ..Default::default()
        })
        .unwrap();
    let status = instance
        .invoke(&mut terminal_work::WorkMeter::with_budget(100))
        .unwrap();
    assert!(matches!(status, TerminalExecutionStatus::Complete(_)));
    assert_eq!(plan_value(&instance, type_id()).unwrap(), signature);
    let malformed = BuildTimeValue::Struct {
        type_name: "PolicySignature".into(),
        fields: Vec::new(),
    };
    assert!(signature_contents(&program, type_id(), &malformed).is_err());
}
