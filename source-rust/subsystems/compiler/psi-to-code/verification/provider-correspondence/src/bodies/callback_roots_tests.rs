// Unit tests for `CallbackProviderDeclarations::installed_helper_roots`
// covering exact body rejoining, missing/substituted/duplicate refusals,
// distinct machines sharing local operation IDs, and ordinal error precedence;
// these tests do not claim artifact verification or physical installation.

use super::CallbackProviderDeclarations;
use semantic_vocabulary::{
    BlockId, ContractId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, OperationId,
    ScalarType, ValueId,
};
use terminal_psi::{
    Block, MachineContract, Operation, OperationKind, OperationResult, TerminalMachine,
    TerminalMachineResult, TerminalModule, Terminator, ValueDeclaration,
};
fn machine_id(value: u64) -> MachineId {
    MachineId::new(value).unwrap()
}

fn scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn machine(identity: u64, kind: OperationKind) -> TerminalMachine {
    let result = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: scalar_type(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    TerminalMachine {
        id: machine_id(identity),
        attachment: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        entry: BlockId::new(1).unwrap(),
        blocks: vec![Block {
            assembly_exit: None,
            id: BlockId::new(1).unwrap(),
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(result),
                kind,
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: result.id,
                cleanup_actions: Vec::new().into(),
            },
        }]
        .into(),
        ranked_scc: None,
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        contract: terminal_psi::MachineContract {
            selected_application: Default::default(),
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            entry_claims: Vec::new(),
            content_entry_claims: Vec::new(),
            result: TerminalMachineResult::Scalar(result),
            declared_service_reach: None,
            closed_reach_application: Default::default(),
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
            ..MachineContract::empty(ContractId::new(identity).unwrap())
        },
        assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
        assembly_verbatim: false,
    }
}

fn installed_module() -> TerminalModule {
    let mut module = TerminalModule::for_entry(machine_id(1));
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let nominal = terminal_psi::NominalDeclarationIdentity::new(identities.intern("installation"));
    let operation = OperationId::new(10).unwrap();
    for ordinal in 1..=3 {
        let text = format!("helper_{ordinal}");
        let name = identities.intern(&text);
        let declaration = terminal_psi::CheckedMachineDeclaration {
            crypto_round: None,
            machine: terminal_psi::NominalDeclarationIdentity::new(name),
            state: terminal_psi::NominalDeclarationIdentity::new(name),
            semantic_declaration: name,
            parameter_types: Vec::new(),
            callable: name,
            result_type: name,
            contract: [ordinal as u8; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let mut body = machine(
            ordinal as u64,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(0),
            },
        );
        body.declaration = Some(declaration.clone());
        module.machines.push(body);
        module
            .interfaces
            .callback_applications
            .push(terminal_psi::TerminalCallbackApplication {
                application_index: ordinal,
                registrar_machine: machine_id(1),
                registrar: operation,
                static_machine_ordinal: ordinal,
                requirement: "helper".into(),
                calling_owner_application: "installation".into(),
                boundary: None,
                published_contract: [0; 32],
                entry_admitted: false,
                body: declaration,
            });
    }
    // An unrelated ordinary function is not an installed helper.
    module.machines.push(machine(
        4,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(0),
        },
    ));
    module.interfaces.installed_interrupt_registrations.push(
        terminal_psi::TerminalInstalledInterruptRegistration {
            machine: machine_id(1),
            operation,
            installer: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            service: semantic_vocabulary::ServiceId::new(1).unwrap(),
            registrar_boundary: semantic_vocabulary::BoundaryMachineId::new(2).unwrap(),
            registrar: nominal.clone(),
            registrar_owner: nominal.clone(),
            registrar_application: "installation".into(),
            registrar_declaring_application: "installation".into(),
            registrar_arguments: Vec::new(),
            registrar_lifetimes: Vec::new(),
            registrar_requirement: "install".into(),
            slot_declaration: nominal,
            slot_commitment: [1; 32],
            slot_encoding: Vec::new(),
            callbacks: Vec::new(),
        },
    );
    module.identities = identities.build();
    module
}

#[test]
fn installed_helpers_rejoin_exact_bodies_and_refuse_missing_or_substituted_evidence() {
    let module = installed_module();
    let roots = CallbackProviderDeclarations::installed_helper_roots(&module);
    assert_eq!(roots.len(), 1);
    assert_eq!(
        roots[0].1.as_ref().unwrap(),
        &[machine_id(1), machine_id(2), machine_id(3)]
    );
    let mut missing = module.clone();
    missing.interfaces.callback_applications.remove(1);
    assert!(
        CallbackProviderDeclarations::installed_helper_roots(&missing)[0]
            .1
            .is_err()
    );
    let mut substituted = module.clone();
    let callable = substituted.machines[1]
        .declaration
        .as_ref()
        .unwrap()
        .callable;
    substituted.machines[0]
        .declaration
        .as_mut()
        .unwrap()
        .callable = callable;
    assert!(
        CallbackProviderDeclarations::installed_helper_roots(&substituted)[0]
            .1
            .is_err()
    );
    let mut duplicate = module.clone();
    duplicate.machines.push(module.machines[0].clone());
    assert!(
        CallbackProviderDeclarations::installed_helper_roots(&duplicate)[0]
            .1
            .is_err()
    );
    let mut duplicate_registration = module.clone();
    duplicate_registration
        .interfaces
        .installed_interrupt_registrations
        .push(module.interfaces.installed_interrupt_registrations[0].clone());
    assert!(
        CallbackProviderDeclarations::installed_helper_roots(&duplicate_registration)[0]
            .1
            .is_err()
    );
}

#[test]
fn equal_local_installation_operations_in_different_machines_keep_distinct_helpers() {
    let mut module = installed_module();
    let mut second = module.interfaces.installed_interrupt_registrations[0].clone();
    second.machine = machine_id(4);
    module
        .interfaces
        .installed_interrupt_registrations
        .push(second);
    let extra: Vec<_> = module
        .interfaces
        .callback_applications
        .iter()
        .cloned()
        .map(|mut callback| {
            callback.application_index += 3;
            callback.registrar_machine = machine_id(4);
            callback
        })
        .collect();
    module.interfaces.callback_applications.extend(extra);
    let roots = CallbackProviderDeclarations::installed_helper_roots(&module);
    assert_eq!(
        roots.len(),
        2,
        "one machine's local operation cannot erase another registration"
    );
    for (position, owner) in [machine_id(1), machine_id(4)].into_iter().enumerate() {
        assert_eq!(roots[position].0, (owner, OperationId::new(10).unwrap()));
        assert_eq!(
            roots[position].1.as_ref().unwrap(),
            &[machine_id(1), machine_id(2), machine_id(3)]
        );
    }
}

#[test]
fn single_registration_preserves_ordinal_error_precedence() {
    // Missing body at ordinal 1 must still win over a missing application at ordinal 2.
    let mut module = installed_module();
    module.machines[0].declaration = None;
    module.interfaces.callback_applications.remove(1);
    let roots = CallbackProviderDeclarations::installed_helper_roots(&module);
    assert_eq!(roots.len(), 1);
    let message = roots[0].1.as_ref().unwrap_err();
    assert!(
        message.contains("helper 1 has no unique retained body"),
        "unexpected error: {message}"
    );
}

#[test]
fn unsorted_multi_registrations_compact_duplicates_and_keep_unique_entries() {
    let mut module = installed_module();
    let base = module.interfaces.installed_interrupt_registrations[0].clone();
    let mut reg4 = base.clone();
    reg4.machine = machine_id(4);
    let mut reg2 = base.clone();
    reg2.machine = machine_id(2);
    // Unsorted order: machine 4, machine 2 (dup), machine 1, machine 2 (dup)
    module.interfaces.installed_interrupt_registrations = vec![reg4, reg2.clone(), base, reg2];
    let base_apps = module.interfaces.callback_applications.clone();
    for owner in [machine_id(2), machine_id(4)] {
        for mut app in base_apps.clone() {
            app.registrar_machine = owner;
            app.application_index += owner.get() as u32 * 10;
            module.interfaces.callback_applications.push(app);
        }
    }
    let roots = CallbackProviderDeclarations::installed_helper_roots(&module);
    assert_eq!(roots.len(), 3);
    assert_eq!(roots[0].0, (machine_id(1), OperationId::new(10).unwrap()));
    assert!(roots[0].1.is_ok());
    assert_eq!(roots[1].0, (machine_id(2), OperationId::new(10).unwrap()));
    assert!(
        roots[1]
            .1
            .as_ref()
            .unwrap_err()
            .contains("duplicate retained registrations")
    );
    assert_eq!(roots[2].0, (machine_id(4), OperationId::new(10).unwrap()));
    assert!(roots[2].1.is_ok());
}
