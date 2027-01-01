// Tests portable module entry requirements, assembly target demand encoding, and shared `unit_machine`/`identity_table` fixtures.

use crate::semantic_module::module_wire::encode_raw;
use crate::{CodecError, decode_module, encode_module};
use semantic_vocabulary::{BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId};
use terminal_psi::{
    Block, TargetMachineCallable, TerminalIdentityIndex, TerminalMachine, TerminalMachineResult,
    TerminalModule, Terminator,
};

#[test]
fn retired_operation_formats_are_rejected_before_the_body() {
    let bytes = encode_module(&TerminalModule::declarations()).unwrap();
    assert_eq!(&bytes[8..10], &crate::WIRE_FORMAT_MARKER.to_le_bytes());
    for marker in [330, 331] {
        assert_unsupported_format_marker(&bytes[..10], marker);
    }
}

#[test]
fn pre_installation_module_header_rejects_before_reading_tables() {
    let mut bytes = b"PSITERM\0".to_vec();
    bytes.extend_from_slice(&246_u16.to_le_bytes());
    assert!(matches!(
        decode_module(&bytes),
        Err(CodecError::UnsupportedFormatMarker(246))
    ));
}

#[test]
fn declaration_catalog_round_trip_preserves_absent_default_entry() {
    let mut module = TerminalModule::declarations();
    for retain_body in [false, true] {
        if retain_body {
            module
                .machines
                .push(unit_machine(MachineId::new(1).unwrap()));
        }
        let bytes = encode_module(&module).unwrap();
        let decoded = decode_module(&bytes).unwrap();
        assert_eq!(decoded, module);
        assert!(decoded.entry.is_none());
        assert_eq!(encode_module(&decoded).unwrap(), bytes);
    }
}

#[test]
fn portable_entry_requires_one_retained_executable_machine() {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.machines.push(unit_machine(machine));
    let bytes = encode_module(&module).unwrap();
    assert_eq!(decode_module(&bytes).unwrap(), module);
    for invalid in [
        TargetMachineCallable::Machine(MachineId::new(2).unwrap()),
        TargetMachineCallable::Boundary(BoundaryMachineId::new(1).unwrap()),
    ] {
        module.entry = Some(invalid);
        assert_eq!(
            decode_module(&encode_raw(&module).unwrap()),
            Err(CodecError::MalformedStructuralFoundation(
                "portable entry has no retained executable machine"
            ))
        );
    }
}

pub(crate) fn unit_machine(machine: MachineId) -> TerminalMachine {
    let block = BlockId::new(1).unwrap();
    TerminalMachine {
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        id: machine,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block,
        blocks: vec![Block {
            assembly_exit: None,
            id: block,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: Default::default(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        contract: terminal_psi::MachineContract {
            selected_application: Default::default(),
            declaration: Some(terminal_psi::CheckedMachineDeclaration {
                crypto_round: None,
                semantic_declaration: Default::default(),
                parameter_types: Vec::new(),
                callable: Default::default(),
                result_type: Default::default(),
                machine: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
                state: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(2)),
                contract: [7; 32],
                published_may_suspend: false,
                published_may_block: false,
                specialization: None,
            }),
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Unit,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            content_entry_claims: Vec::new(),
            ..terminal_psi::MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}

pub(crate) fn identity_table(count: u32) -> terminal_psi::TerminalIdentityTable {
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    for position in 1..=count {
        identities.intern(&format!("test::identity{position}"));
    }
    identities.build()
}

pub(crate) fn u8_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .unwrap(),
    )
}

pub(crate) fn u32_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
            .unwrap(),
    )
}

pub(crate) fn u64_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    )
}

pub(crate) fn i64_type() -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64)
            .unwrap(),
    )
}

pub(crate) fn plain_value(
    id: u64,
    scalar_type: semantic_vocabulary::ScalarType,
) -> terminal_psi::ValueDeclaration {
    terminal_psi::ValueDeclaration {
        id: semantic_vocabulary::ValueId::new(id).unwrap(),
        scalar_type,
        qualifications: Default::default(),
        secrecy: Default::default(),
    }
}

pub(crate) fn plain_structural_type(
    id: u64,
    identity: u32,
    shape: terminal_psi::StructuralTypeShape,
) -> terminal_psi::StructuralTypeDeclaration {
    terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        scalar_restriction: None,
        id: semantic_vocabulary::StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex(identity),
        shape,
    }
}

pub(crate) fn plain_structural_field(
    id: u64,
    identity: u32,
    field_type: terminal_psi::StructuralFieldType,
) -> terminal_psi::StructuralFieldDeclaration {
    terminal_psi::StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: semantic_vocabulary::StructuralFieldId::new(id).unwrap(),
        identity: TerminalIdentityIndex(identity),
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

pub(crate) fn plain_structural_parameter(
    place: semantic_vocabulary::PlaceId,
    position: u32,
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> terminal_psi::StructuralParameterDeclaration {
    terminal_psi::StructuralParameterDeclaration {
        place,
        position,
        structural_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        access,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    }
}

pub(crate) fn plain_boundary_machine(
    id: u64,
    identity: u32,
) -> terminal_psi::BoundaryMachineDeclaration {
    terminal_psi::BoundaryMachineDeclaration {
        numeric_intrinsic: None,
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        declaration: None,
        role: terminal_psi::BoundaryDeclarationRole::Callable,
        id: BoundaryMachineId::new(id).unwrap(),
        kind: terminal_psi::BoundaryRequirementKind::Machine,
        completion: terminal_psi::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        identity: TerminalIdentityIndex(identity),
        attachment: None,
        owner: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(identity)),
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: terminal_psi::BoundaryMachineResult::Unit,
        requires: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        result_lifetimes: None,
        reference_outputs: Vec::new(),
        fixed_service_reach: Vec::new(),
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_synchronous_entries: Vec::new(),
        published_service_ceiling: Vec::new(),
    }
}

pub(crate) fn plain_return_unit(edge: u64) -> Terminator {
    Terminator::ReturnUnit {
        edge: EdgeId::new(edge).unwrap(),
        cleanup_actions: Vec::new().into(),
    }
}

pub(crate) fn plain_structural_case(
    id: u64,
    identity: u32,
    fields: Vec<terminal_psi::StructuralFieldDeclaration>,
) -> terminal_psi::StructuralCaseDeclaration {
    terminal_psi::StructuralCaseDeclaration {
        declaration_identity: Default::default(),
        id: semantic_vocabulary::StructuralCaseId::new(id).unwrap(),
        identity: TerminalIdentityIndex(identity),
        fields,
    }
}

pub(crate) fn plain_structural_result(
    place: semantic_vocabulary::PlaceId,
    structural_type: semantic_vocabulary::StructuralTypeId,
) -> terminal_psi::StructuralOperationResult {
    terminal_psi::StructuralOperationResult {
        place,
        structural_type,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    }
}

pub(crate) fn plain_structural_domain(
    id: u64,
    semantic_domain: u64,
    identity: u32,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> terminal_psi::StructuralDomainDeclaration {
    terminal_psi::StructuralDomainDeclaration {
        subject_identity: Default::default(),
        access_policy: None,
        id: semantic_vocabulary::StructuralDomainId::new(id).unwrap(),
        semantic_domain: semantic_vocabulary::DomainSemanticId::new(semantic_domain).unwrap(),
        identity: TerminalIdentityIndex(identity),
        carrier,
        required_memberships: Some(Vec::new()),
        complete_predicate_theory: false,
        predicate: None,
        content_projection: None,
        byte_predicate: None,
        establishment_routes: None,
    }
}

pub(crate) fn unsigned_type(bits: u16) -> semantic_vocabulary::ScalarType {
    semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, bits)
            .unwrap(),
    )
}

#[track_caller]
pub(crate) fn assert_module_round_trip(module: &TerminalModule) -> Vec<u8> {
    let bytes = encode_module(module).unwrap();
    let decoded = decode_module(&bytes).unwrap();
    assert_eq!(decoded, *module);
    bytes
}

#[track_caller]
pub(crate) fn assert_raw_decode_err(module: &TerminalModule, expected: CodecError) {
    assert_eq!(decode_module(&encode_raw(module).unwrap()), Err(expected));
}

#[track_caller]
pub(crate) fn assert_unsupported_format_marker(bytes: &[u8], marker: u16) {
    let mut old = bytes.to_vec();
    old[8..10].copy_from_slice(&marker.to_le_bytes());
    assert_eq!(
        decode_module(&old),
        Err(CodecError::UnsupportedFormatMarker(marker))
    );
}

#[test]
fn assembly_catalog_target_demand_survives_wire_and_changes_identity() {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.machines.push(unit_machine(machine));
    let portable = encode_module(&module).unwrap();
    module.machines[0].assembly_target_requirement =
        terminal_psi::RegisterTargetApplicability::X86_64;
    let x86 = assert_module_round_trip(&module);
    assert_ne!(portable, x86);
    module.machines[0].assembly_target_requirement =
        terminal_psi::RegisterTargetApplicability::Aarch64;
    let arm = assert_module_round_trip(&module);
    assert_ne!(x86, arm);
    assert_unsupported_format_marker(&portable, 164);
}

#[test]
fn assembly_verbatim_and_cpu_nop_survive_wire_and_change_identity() {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.machines.push(unit_machine(machine));
    let plain = encode_module(&module).unwrap();

    module.machines[0].assembly_verbatim = true;
    let verbatim = encode_module(&module).unwrap();
    assert_ne!(plain, verbatim);
    assert_eq!(decode_module(&verbatim).unwrap(), module);

    module.machines[0].blocks[0]
        .operations
        .push(terminal_psi::Operation::unsuspended(
            semantic_vocabulary::OperationId::new(1).unwrap(),
            terminal_psi::OperationResult::Unit,
            terminal_psi::OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::CpuNop,
            },
        ));
    let with_nop = encode_module(&module).unwrap();
    assert_ne!(verbatim, with_nop);
    assert_eq!(decode_module(&with_nop).unwrap(), module);
}
