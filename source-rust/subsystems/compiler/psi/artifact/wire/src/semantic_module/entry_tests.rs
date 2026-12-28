// Tests portable module entry requirements, assembly target demand encoding, and shared `unit_machine`/`identity_table` fixtures.

use crate::semantic_module::module_wire::encode_raw;
use crate::{CodecError, decode_module, encode_module};
use semantic_vocabulary::{BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId};
use terminal_psi::{
    Block, TargetMachineCallable, TerminalIdentityIndex, TerminalMachine, TerminalMachineResult,
    TerminalModule, Terminator,
};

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
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Default::default(),
            operations: Default::default(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        }]
        .into(),
        contract: terminal_psi::MachineContract {
            selected_application: None,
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
            closed_reach_application: None,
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

#[test]
fn assembly_catalog_target_demand_survives_wire_and_changes_identity() {
    let machine = MachineId::new(1).unwrap();
    let mut module = TerminalModule::for_entry(machine);
    module.machines.push(unit_machine(machine));
    let portable = encode_module(&module).unwrap();
    module.machines[0].assembly_target_requirement =
        terminal_psi::RegisterTargetApplicability::X86_64;
    let x86 = encode_module(&module).unwrap();
    assert_ne!(portable, x86);
    assert_eq!(decode_module(&x86).unwrap(), module);
    module.machines[0].assembly_target_requirement =
        terminal_psi::RegisterTargetApplicability::Aarch64;
    let arm = encode_module(&module).unwrap();
    assert_ne!(x86, arm);
    assert_eq!(decode_module(&arm).unwrap(), module);
    let mut old = portable;
    old[8..10].copy_from_slice(&164_u16.to_le_bytes());
    assert!(matches!(
        decode_module(&old),
        Err(CodecError::UnsupportedFormatMarker(164))
    ));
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
