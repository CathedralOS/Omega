// Unit tests for `static_interrupts::scopes` covering installation owner
// disambiguation, helper signature checks, post-publication interrupt
// enablement, privilege-exit gating, CR3/software-interrupt scope rules, and
// `run_with_state` borrow requirements.

use super::assumed_installation_sites;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ContractId, EdgeId, MachineId, OperationId, ServiceId,
};
use terminal_psi::{
    Block, MachineContract, NominalDeclarationIdentity, Operation, OperationKind, OperationResult,
    RegisterTargetApplicability, TerminalIdentityIndex, TerminalInstalledInterruptRegistration,
    TerminalMachine, TerminalModule, Terminator,
};
use terminal_semantics::synchronous_calls::SynchronousCallClosure;

fn machine(identity: u64, boundary: BoundaryMachineId) -> TerminalMachine {
    let block_id = BlockId::new(1).unwrap();
    let mut block = Block::plain(
        block_id,
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::BoundaryCall {
            boundary,
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
    ));
    TerminalMachine {
        id: MachineId::new(identity).unwrap(),
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        call_formations: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block_id,
        blocks: vec![block].into(),
        contract: MachineContract::empty(ContractId::new(identity).unwrap()),
    }
}

// Only exact operation resolution is under test. Portable record admission
// and selected call-graph construction have their own validation boundaries.
fn registration(
    machine: &TerminalMachine,
    installer: BoundaryMachineId,
) -> TerminalInstalledInterruptRegistration {
    let nominal = NominalDeclarationIdentity::new(TerminalIdentityIndex(1));
    TerminalInstalledInterruptRegistration {
        machine: machine.id,
        operation: OperationId::new(1).unwrap(),
        installer,
        service: ServiceId::new(1).unwrap(),
        registrar_boundary: installer,
        registrar: nominal.clone(),
        registrar_owner: nominal.clone(),
        registrar_application: "".into(),
        registrar_declaring_application: "".into(),
        registrar_arguments: Vec::new(),
        registrar_lifetimes: Vec::new(),
        registrar_requirement: "".into(),
        slot_declaration: nominal,
        slot_commitment: [0; 32],
        slot_encoding: Vec::new(),
        callbacks: Vec::new(),
    }
}

fn closure(machines: Vec<&TerminalMachine>) -> SynchronousCallClosure<'_> {
    SynchronousCallClosure {
        machines,
        boundaries: Default::default(),
    }
}

#[test]
fn assumption_entries_distinguish_installation_owners_and_refuse_ambiguity() {
    let first_boundary = BoundaryMachineId::new(1).unwrap();
    let second_boundary = BoundaryMachineId::new(2).unwrap();
    let first = machine(1, first_boundary);
    let second = machine(2, second_boundary);
    let mut module = TerminalModule::declarations();
    module.interfaces.installed_interrupt_registrations = vec![
        registration(&first, first_boundary),
        registration(&second, second_boundary),
    ];
    let first_entry = MachineId::new(10).unwrap();
    let second_entry = MachineId::new(11).unwrap();
    let ambiguous_entry = MachineId::new(12).unwrap();
    let operation = OperationId::new(1).unwrap();
    let entries = [
        (first_entry, closure(vec![&first])),
        (second_entry, closure(vec![&second])),
        // A later occurrence of the first site cannot erase the ambiguity.
        (ambiguous_entry, closure(vec![&first, &second, &first])),
    ];
    let sites = assumed_installation_sites(&module, &entries);
    assert_eq!(
        sites,
        vec![
            ((first_entry, operation), Some((first.id, operation))),
            ((second_entry, operation), Some((second.id, operation))),
            ((ambiguous_entry, operation), None),
        ],
        "an assumption's entry selects an exact owner rather than sharing its local operation number",
    );
}

#[test]
fn unregistered_or_wrong_boundary_sites_cannot_supply_assumption_authority() {
    let installer = BoundaryMachineId::new(1).unwrap();
    let another_installer = BoundaryMachineId::new(2).unwrap();
    let checked = machine(1, installer);
    let unregistered = machine(2, installer);
    let wrong_boundary = machine(3, installer);
    let mut module = TerminalModule::declarations();
    module.interfaces.installed_interrupt_registrations = vec![
        registration(&checked, installer),
        registration(&wrong_boundary, another_installer),
    ];
    let no_installation = MachineId::new(10).unwrap();
    let one_installation = MachineId::new(11).unwrap();
    let entries = [
        (
            no_installation,
            closure(vec![&unregistered, &wrong_boundary]),
        ),
        (
            one_installation,
            closure(vec![&checked, &unregistered, &wrong_boundary]),
        ),
    ];
    assert_eq!(
        assumed_installation_sites(&module, &entries),
        vec![(
            (one_installation, OperationId::new(1).unwrap()),
            Some((checked.id, OperationId::new(1).unwrap())),
        )],
        "an unrelated same-numbered call neither supplies an installation nor makes a checked site ambiguous",
    );
}

#[test]
fn work_helper_accepts_proved_empty_result_and_rejects_inhabited_empty_record() {
    use super::{HelperResult, require_helper_input};
    use semantic_vocabulary::{PlaceId, Proposition, StructuralPlaceKind, StructuralTypeId};
    use terminal_psi::{
        BoundaryParameterKind, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralRecordStorage,
        StructuralResultDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalMachineResult,
    };
    let context_type = StructuralTypeId::new(1).unwrap();
    let never_type = StructuralTypeId::new(2).unwrap();
    let ordinary_type = StructuralTypeId::new(3).unwrap();
    let mut module = TerminalModule::declarations();
    for (id, requires) in [
        (context_type, Vec::new()),
        (never_type, vec![Proposition::Falsehood]),
        (ordinary_type, Vec::new()),
    ] {
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id,
                identity: TerminalIdentityIndex::ABSENT,
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires,
            });
    }
    let work_machine = |id: u64, result: TerminalMachineResult| {
        let mut body = machine(id, BoundaryMachineId::new(1).unwrap());
        let place = PlaceId::new(1).unwrap();
        body.structural_places.push(StructuralPlaceDeclaration {
            id: place,
            kind: StructuralPlaceKind::Parameter { position: 0 },
        });
        body.structural_parameters
            .push(StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: context_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        body.parameter_order.push(BoundaryParameterKind::Structural);
        body.result = result;
        body
    };
    let never_work = work_machine(
        10,
        TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(2).unwrap(),
            structural_type: never_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        }),
    );
    let ordinary_work = work_machine(
        11,
        TerminalMachineResult::Structural(StructuralResultDeclaration {
            place: PlaceId::new(2).unwrap(),
            structural_type: ordinary_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        }),
    );
    let never_id = never_work.id;
    let ordinary_id = ordinary_work.id;
    module.machines.push(never_work);
    module.machines.push(ordinary_work);
    assert!(
        require_helper_input(&module, never_id, context_type, HelperResult::UnitOrEmpty).is_ok(),
        "work returning Never (requires false) must be admitted"
    );
    assert!(
        require_helper_input(
            &module,
            ordinary_id,
            context_type,
            HelperResult::UnitOrEmpty
        )
        .is_err(),
        "work returning an inhabited empty record must be rejected"
    );
}

#[test]
fn post_publication_enablement_requires_interrupt_control_authority_while_masked_work_does_not() {
    use super::require_authorized_post_publication_enablement;
    use language_core::inline_assembly::AsmInterruptControlKind;
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        RegisterAccessEvent, ServiceDeclaration,
    };

    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let interrupt_control_name = identities.intern("omega::assembly::InterruptControl");
    let installer_name = identities.intern("X86StaticInterruptScope::run");
    let interrupt_control = ServiceId::new(1).unwrap();
    let installer_boundary_id = BoundaryMachineId::new(1).unwrap();

    let make_work = |id: u64, enables: bool, has_authority: bool| {
        let mut body = machine(id, installer_boundary_id);
        body.blocks[0].operations.clear();
        if enables {
            body.blocks[0].operations.push(Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::InterruptControl {
                        kind: AsmInterruptControlKind::Enable,
                    },
                    service: Some(interrupt_control),
                },
            ));
        }
        if has_authority {
            body.published_service_ceiling.push(interrupt_control);
        }
        body
    };

    let masked_work = make_work(1, false, false);
    let authorized_work = make_work(2, true, true);
    let unauthorized_work = make_work(3, true, false);
    let masked_id = masked_work.id;
    let auth_id = authorized_work.id;
    let unauth_id = unauthorized_work.id;

    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.interfaces.services.push(ServiceDeclaration {
        id: interrupt_control,
        identity: interrupt_control_name,
        parents: Vec::new(),
    });
    module.machines.push(masked_work);
    module.machines.push(authorized_work);
    module.machines.push(unauthorized_work);

    let installer_without_ic = BoundaryMachineDeclaration {
        id: installer_boundary_id,
        identity: installer_name,
        owner: NominalDeclarationIdentity::new(installer_name),
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: BoundaryMachineResult::Unit,
        result_lifetimes: None,
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        service_reach_is_installation_bound: false,
        fixed_service_reach: Vec::new(),
        owning_service: None,
        published_service_ceiling: Vec::new(),
        published_synchronous_entries: Vec::new(),
    };
    let mut installer_with_ic = installer_without_ic.clone();
    installer_with_ic
        .published_service_ceiling
        .push(interrupt_control);

    let closure_of = |id: MachineId| SynchronousCallClosure {
        machines: vec![module.machine(id).unwrap()],
        boundaries: Default::default(),
    };

    let scope_service = ServiceId::new(2).unwrap();

    // Masked work needs no InterruptControl authority on Work or installer.
    assert!(
        require_authorized_post_publication_enablement(
            &module,
            masked_id,
            &installer_without_ic,
            scope_service,
            &closure_of(masked_id),
        )
        .is_ok()
    );
    // Post-publication enablement passes when both Work and installer carry InterruptControl.
    assert!(
        require_authorized_post_publication_enablement(
            &module,
            auth_id,
            &installer_with_ic,
            scope_service,
            &closure_of(auth_id),
        )
        .is_ok()
    );
    // Missing authority on Work rejects.
    assert!(
        require_authorized_post_publication_enablement(
            &module,
            unauth_id,
            &installer_with_ic,
            scope_service,
            &closure_of(unauth_id),
        )
        .is_err()
    );
    // Missing propagated authority on the installer boundary rejects.
    assert!(
        require_authorized_post_publication_enablement(
            &module,
            auth_id,
            &installer_without_ic,
            scope_service,
            &closure_of(auth_id),
        )
        .is_err()
    );
}

#[test]
fn post_publication_enablement_accepts_canonical_hermetic_interrupt_control_identity() {
    use super::require_authorized_post_publication_enablement;
    use language_core::inline_assembly::AsmInterruptControlKind;
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        RegisterAccessEvent, ServiceDeclaration,
    };

    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let machine_control_name = identities.intern(
        r"trait-application(declaration(nominal\(toolchain-owner\,path\(MachineControl\)\)),arguments(),lifetimes())",
    );
    let interrupt_control_name = identities.intern(
        r"trait-application(declaration(nominal\(toolchain-owner\,path\(InterruptControl\)\)),arguments(),lifetimes())",
    );
    let installer_name = identities.intern("X86StaticInterruptScope::run");
    let machine_control = ServiceId::new(1).unwrap();
    let interrupt_control = ServiceId::new(2).unwrap();
    let installer_boundary_id = BoundaryMachineId::new(1).unwrap();

    let mut work = machine(1, installer_boundary_id);
    work.blocks[0].operations.clear();
    work.blocks[0].operations.push(Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::RegisterAccess {
            event: RegisterAccessEvent::InterruptControl {
                kind: AsmInterruptControlKind::Enable,
            },
            service: Some(interrupt_control),
        },
    ));
    // Intentionally unsorted to verify lookup does not rely on binary_search order.
    work.published_service_ceiling = vec![interrupt_control, machine_control];
    let work_id = work.id;

    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.interfaces.services.push(ServiceDeclaration {
        id: machine_control,
        identity: machine_control_name,
        parents: Vec::new(),
    });
    module.interfaces.services.push(ServiceDeclaration {
        id: interrupt_control,
        identity: interrupt_control_name,
        parents: Vec::new(),
    });
    module.machines.push(work);

    let installer = BoundaryMachineDeclaration {
        id: installer_boundary_id,
        identity: installer_name,
        owner: NominalDeclarationIdentity::new(installer_name),
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: BoundaryMachineResult::Unit,
        result_lifetimes: None,
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        service_reach_is_installation_bound: false,
        fixed_service_reach: Vec::new(),
        owning_service: None,
        published_service_ceiling: vec![interrupt_control, machine_control],
        published_synchronous_entries: Vec::new(),
    };
    let closure = SynchronousCallClosure {
        machines: vec![module.machine(work_id).unwrap()],
        boundaries: Default::default(),
    };

    // Positive: canonical hermetic InterruptControl identity passes.
    assert!(
        require_authorized_post_publication_enablement(
            &module,
            work_id,
            &installer,
            machine_control,
            &closure,
        )
        .is_ok()
    );

    // Negative twin 1: MachineControl alone without InterruptControl rejects.
    let mut module_without_ic = module.clone();
    module_without_ic
        .interfaces
        .services
        .retain(|svc| svc.id != interrupt_control);
    let closure_without_ic = SynchronousCallClosure {
        machines: vec![module_without_ic.machine(work_id).unwrap()],
        boundaries: Default::default(),
    };
    let err = require_authorized_post_publication_enablement(
        &module_without_ic,
        work_id,
        &installer,
        machine_control,
        &closure_without_ic,
    )
    .expect_err("MachineControl alone must not satisfy InterruptControl");
    assert!(err.contains("lacks InterruptControl authority"), "{err}");

    // Negative twin 2: installer missing InterruptControl rejects.
    let mut installer_without_ic = installer.clone();
    installer_without_ic.published_service_ceiling = vec![machine_control];
    let err = require_authorized_post_publication_enablement(
        &module,
        work_id,
        &installer_without_ic,
        machine_control,
        &closure,
    )
    .expect_err("installer without InterruptControl must reject");
    assert!(
        err.contains("lacks propagated InterruptControl authority"),
        "{err}"
    );
}

#[test]
fn require_masked_before_install_is_cfg_sound_and_rejects_missing_installer() {
    use super::{ConfigurationLease, require_masked_before_install};
    use language_core::inline_assembly::AsmInterruptControlKind;
    use semantic_vocabulary::{BlockId, EdgeId};
    use terminal_psi::{Block, RegisterAccessEvent, Terminator};

    let installer_boundary = BoundaryMachineId::new(1).unwrap();
    let service = ServiceId::new(1).unwrap();
    let install_op = OperationId::new(1).unwrap();
    let early_sti_op = OperationId::new(2).unwrap();
    let edge = EdgeId::new(1).unwrap();

    // Block 1 (entry) jumps to Block 3 (higher ID, performs `sti`), which jumps to Block 2 (Install).
    let mut body = machine(1, installer_boundary);
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let block_3 = BlockId::new(3).unwrap();
    body.entry = block_1;
    body.blocks = vec![
        Block {
            id: block_1,
            parameters: Default::default(),
            structural_parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            assembly_exit: None,
            operations: Default::default(),
            terminator: Terminator::Jump {
                target: block_3,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                edge,
                cleanup_actions: Vec::new().into(),
            },
        },
        Block {
            id: block_2,
            parameters: Default::default(),
            structural_parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            assembly_exit: None,
            operations: vec![Operation::unsuspended(
                install_op,
                OperationResult::Unit,
                OperationKind::BoundaryCall {
                    boundary: installer_boundary,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    completion_receipts: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                },
            )]
            .into(),
            terminator: Terminator::ReturnUnit {
                edge,
                cleanup_actions: Vec::new().into(),
            },
        },
        Block {
            id: block_3,
            parameters: Default::default(),
            structural_parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            assembly_exit: None,
            operations: vec![Operation::unsuspended(
                early_sti_op,
                OperationResult::Unit,
                OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::InterruptControl {
                        kind: AsmInterruptControlKind::Enable,
                    },
                    service: Some(service),
                },
            )]
            .into(),
            terminator: Terminator::Jump {
                target: block_2,
                arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                edge,
                cleanup_actions: Vec::new().into(),
            },
        },
    ]
    .into();
    let body_id = body.id;
    let mut module = TerminalModule::declarations();
    module.machines.push(body);
    let calls = terminal_semantics::synchronous_calls::SynchronousCallGraph::new(&module).unwrap();
    let mut lease = ConfigurationLease::new(service);
    assert!(
        require_masked_before_install(&module, body_id, install_op, &calls, &mut lease).is_err(),
        "early sti in a higher-numbered predecessor block before Install must reject"
    );
    let missing_id = MachineId::new(99).unwrap();
    assert!(
        require_masked_before_install(&module, missing_id, install_op, &calls, &mut lease).is_err(),
        "missing installer machine must fail closed"
    );
}

#[test]
fn privilege_exit_is_admitted_post_publication_with_interrupt_control_and_rejected_before_publication_or_without_authority()
 {
    use super::{
        ConfigurationLease, require_authorized_post_publication_enablement,
        require_masked_before_install, require_no_privilege_exit,
    };
    use language_core::inline_assembly::{AsmGlobalDescriptorTableOperation, AsmPrivilegeExitKind};
    use semantic_vocabulary::{BlockId, EdgeId, PlaceId};
    use terminal_psi::{
        Block, BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        ServiceDeclaration, StructuralAccess, StructuralArgument, SuccessorEdge, Terminator,
    };

    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let machine_control_name = identities.intern(
        r"trait-application(declaration(nominal\(toolchain-owner\,path\(MachineControl\)\)),arguments(),lifetimes())",
    );
    let interrupt_control_name = identities.intern(
        r"trait-application(declaration(nominal\(toolchain-owner\,path\(InterruptControl\)\)),arguments(),lifetimes())",
    );
    let installer_name = identities.intern("X86StaticInterruptScope::run");
    let machine_control = ServiceId::new(1).unwrap();
    let interrupt_control = ServiceId::new(2).unwrap();
    let installer_boundary_id = BoundaryMachineId::new(1).unwrap();
    let edge = EdgeId::new(1).unwrap();

    let privilege_exit_terminator = || Terminator::PrivilegeExit {
        edge,
        machine_control,
        interrupt_control,
        kind: AsmPrivilegeExitKind::InterruptReturn,
        operands: Vec::new(),
        restored_registers: None,
    };

    // Work machine that terminates with checked PrivilegeExit (`iretq`).
    let mut work_with_ic = machine(1, installer_boundary_id);
    work_with_ic.blocks[0].operations.clear();
    work_with_ic.blocks[0].terminator = privilege_exit_terminator();
    work_with_ic.published_service_ceiling = vec![machine_control, interrupt_control];

    let mut work_without_ic = work_with_ic.clone();
    work_without_ic.id = MachineId::new(2).unwrap();
    work_without_ic.published_service_ceiling = vec![machine_control];

    // Handler machine that terminates with checked PrivilegeExit (`iretq`).
    let mut handler_exit = machine(3, installer_boundary_id);
    handler_exit.blocks[0].operations.clear();
    handler_exit.blocks[0].terminator = privilege_exit_terminator();

    // Machine that reloads GDTR (`lgdt`) — must remain rejected by ConfigurationLease.
    let mut lgdt_machine = machine(4, installer_boundary_id);
    lgdt_machine.blocks[0].operations = vec![Operation::unsuspended(
        OperationId::new(1).unwrap(),
        OperationResult::Unit,
        OperationKind::GlobalDescriptorTable {
            service: machine_control,
            operation: AsmGlobalDescriptorTableOperation::Load,
            source: StructuralArgument {
                place: PlaceId::new(1).unwrap(),
                path: Vec::new().into(),
                access: StructuralAccess::SharedBorrow,
            },
        },
    )]
    .into();

    // Pre-publication installer with an early branch that executes PrivilegeExit before Install.
    let block_1 = BlockId::new(1).unwrap();
    let block_2 = BlockId::new(2).unwrap();
    let block_3 = BlockId::new(3).unwrap();
    let install_op = OperationId::new(10).unwrap();
    let mut b2_block = Block::plain(
        block_2,
        Vec::new(),
        Terminator::ReturnUnit {
            edge,
            cleanup_actions: Vec::new().into(),
        },
    );
    b2_block.operations = vec![Operation::unsuspended(
        install_op,
        OperationResult::Unit,
        OperationKind::BoundaryCall {
            boundary: installer_boundary_id,
            arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            completion_receipts: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
    )]
    .into();
    let mut pre_pub_branch_installer = machine(5, installer_boundary_id);
    pre_pub_branch_installer.entry = block_1;
    pre_pub_branch_installer.blocks = vec![
        Block::plain(
            block_1,
            Vec::new(),
            Terminator::Conditional {
                condition: semantic_vocabulary::ValueId::new(1).unwrap(),
                when_true: SuccessorEdge {
                    edge,
                    target: block_2,
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
                when_false: SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: block_3,
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
            },
        ),
        b2_block,
        Block::plain(block_3, Vec::new(), privilege_exit_terminator()),
    ]
    .into();

    let work_with_ic_id = work_with_ic.id;
    let work_without_ic_id = work_without_ic.id;
    let handler_exit_id = handler_exit.id;
    let lgdt_id = lgdt_machine.id;
    let pre_pub_installer_id = pre_pub_branch_installer.id;

    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.interfaces.services.push(ServiceDeclaration {
        id: machine_control,
        identity: machine_control_name,
        parents: Vec::new(),
    });
    module.interfaces.services.push(ServiceDeclaration {
        id: interrupt_control,
        identity: interrupt_control_name,
        parents: Vec::new(),
    });
    module.machines = vec![
        work_with_ic,
        work_without_ic,
        handler_exit,
        lgdt_machine,
        pre_pub_branch_installer,
    ];

    let installer_with_ic = BoundaryMachineDeclaration {
        id: installer_boundary_id,
        identity: installer_name,
        owner: NominalDeclarationIdentity::new(installer_name),
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: BoundaryMachineResult::Unit,
        result_lifetimes: None,
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        service_reach_is_installation_bound: false,
        fixed_service_reach: Vec::new(),
        owning_service: None,
        published_service_ceiling: vec![machine_control, interrupt_control],
        published_synchronous_entries: Vec::new(),
    };
    let mut installer_without_ic = installer_with_ic.clone();
    installer_without_ic.published_service_ceiling = vec![machine_control];

    let closure_of = |id: MachineId| SynchronousCallClosure {
        machines: vec![module.machine(id).unwrap()],
        boundaries: Default::default(),
    };

    // Positive 1: ConfigurationLease::require admits PrivilegeExit in Work and handlers,
    // and require_masked admits terminal PrivilegeExit in installed handlers.
    let mut lease = ConfigurationLease::new(machine_control);
    let calls = terminal_semantics::synchronous_calls::SynchronousCallGraph::new(&module).unwrap();
    assert!(
        lease
            .require(&module, &calls, &closure_of(work_with_ic_id))
            .is_ok(),
        "PrivilegeExit inside Work must be admitted by ConfigurationLease"
    );
    assert!(
        lease
            .require(&module, &calls, &closure_of(handler_exit_id))
            .is_ok(),
        "PrivilegeExit inside installed handler must be admitted by ConfigurationLease"
    );
    assert!(
        lease.require_masked(&closure_of(handler_exit_id)).is_ok(),
        "terminal PrivilegeExit inside installed handler must not be treated as nested unmasking"
    );

    // Positive 2: Post-publication PrivilegeExit in Work with InterruptControl on Work and installer passes.
    assert!(
        require_authorized_post_publication_enablement(
            &module,
            work_with_ic_id,
            &installer_with_ic,
            machine_control,
            &closure_of(work_with_ic_id),
        )
        .is_ok(),
        "post-publication PrivilegeExit with InterruptControl on Work and installer must pass"
    );

    // Negative 1: Missing InterruptControl on Work rejects.
    let err = require_authorized_post_publication_enablement(
        &module,
        work_without_ic_id,
        &installer_with_ic,
        machine_control,
        &closure_of(work_without_ic_id),
    )
    .expect_err("PrivilegeExit in Work without InterruptControl must reject");
    assert!(
        err.contains("lacks propagated InterruptControl authority"),
        "{err}"
    );

    // Negative 2: Missing propagated InterruptControl on installer rejects.
    let err = require_authorized_post_publication_enablement(
        &module,
        work_with_ic_id,
        &installer_without_ic,
        machine_control,
        &closure_of(work_with_ic_id),
    )
    .expect_err("PrivilegeExit in Work without InterruptControl on installer must reject");
    assert!(
        err.contains("lacks propagated InterruptControl authority"),
        "{err}"
    );

    // Negative 3: Pre-publication PrivilegeExit in Validate rejects.
    assert!(
        require_no_privilege_exit(&closure_of(handler_exit_id)).is_err(),
        "PrivilegeExit in Validate must reject"
    );

    // Negative 4: Pre-publication PrivilegeExit on an installer branch before Install rejects.
    let err = require_masked_before_install(
        &module,
        pre_pub_installer_id,
        install_op,
        &calls,
        &mut lease,
    )
    .expect_err("pre-publication PrivilegeExit branch before Install must reject");
    assert!(err.contains("pre-publication privilege exit"), "{err}");

    // Negative 5: Configuration-replacing instructions (lgdt) remain rejected.
    assert!(
        lease
            .require(&module, &calls, &closure_of(lgdt_id))
            .is_err(),
        "lgdt inside installed scope must remain rejected"
    );

    // A machine-control call requires its selected implementation in
    // the checked closure. A different body cannot stand in for it.
    module.interfaces.boundary_machines.push(installer_with_ic);
    let check = |selection: Option<MachineId>, reached: MachineId| {
        let graph = terminal_semantics::synchronous_calls::SynchronousCallGraph::new(&module)
            .unwrap()
            .with_boundary_calls(selection.map(|id| (installer_boundary_id, id)))
            .unwrap();
        let closure = SynchronousCallClosure {
            machines: vec![module.machine(reached).unwrap()],
            boundaries: vec![installer_boundary_id],
        };
        ConfigurationLease::new(machine_control).require(&module, &graph, &closure)
    };
    assert!(check(None, work_with_ic_id).is_err());
    assert!(check(Some(handler_exit_id), work_with_ic_id).is_err());
    assert!(check(Some(lgdt_id), lgdt_id).is_err());
    assert!(check(Some(work_with_ic_id), work_with_ic_id).is_ok());
}

#[test]
fn software_interrupt_cr3_and_handler_privilege_exit_enforce_scope_rules() {
    use super::{
        ConfigurationLease, changes_configuration, require_authorized_handler_privilege_exit,
        require_authorized_software_interrupt_targets,
    };
    use language_core::inline_assembly::{
        AsmControlRegister, AsmPrivilegeExitKind, AsmSystemRegister,
    };
    use semantic_vocabulary::EdgeId;
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        RegisterAccessEvent, RegisterOperation, ServiceDeclaration, Terminator,
    };

    // CR3 switching is allowed inside an installed scope; CR0, CR4, and RFLAGS writes remain blocked.
    assert!(!changes_configuration(RegisterOperation::SystemWrite(
        AsmSystemRegister::Control(AsmControlRegister::Cr3),
    )));
    for blocked in [
        AsmSystemRegister::Control(AsmControlRegister::Cr0),
        AsmSystemRegister::Control(AsmControlRegister::Cr4),
        AsmSystemRegister::Rflags,
    ] {
        assert!(
            changes_configuration(RegisterOperation::SystemWrite(blocked)),
            "{blocked:?} write must remain blocked inside static interrupt scope"
        );
    }

    // Architectural x86-64 error-code vectors match the hardware exception table.
    for v in [8u32, 10, 11, 12, 13, 14, 17, 21, 29, 30] {
        assert!(
            bound_installations::x86_vector_has_error_code(v),
            "vector {v}"
        );
    }
    for v in [0u32, 6, 32, 33, 36, 48, 128, 129, 255] {
        assert!(
            !bound_installations::x86_vector_has_error_code(v),
            "vector {v}"
        );
    }

    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let machine_control_name = identities.intern(
        r"trait-application(declaration(nominal\(toolchain-owner\,path\(MachineControl\)\)),arguments(),lifetimes())",
    );
    let interrupt_control_name = identities.intern(
        r"trait-application(declaration(nominal\(toolchain-owner\,path\(InterruptControl\)\)),arguments(),lifetimes())",
    );
    let installer_name = identities.intern("X86StaticInterruptScope::run");
    let machine_control = ServiceId::new(1).unwrap();
    let interrupt_control = ServiceId::new(2).unwrap();
    let installer_boundary_id = BoundaryMachineId::new(1).unwrap();
    let edge = EdgeId::new(1).unwrap();

    let make_int_machine = |id: u64, vector: u8, services: Vec<ServiceId>| {
        let mut m = machine(id, installer_boundary_id);
        m.published_service_ceiling = services;
        m.blocks[0].operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: Some(machine_control),
                event: RegisterAccessEvent::SoftwareInterrupt { vector },
            },
        )]
        .into();
        m
    };

    let make_exit_handler = |id: u64, services: Vec<ServiceId>| {
        let mut m = machine(id, installer_boundary_id);
        m.published_service_ceiling = services;
        m.blocks[0].operations.clear();
        m.blocks[0].terminator = Terminator::PrivilegeExit {
            edge,
            machine_control,
            interrupt_control,
            kind: AsmPrivilegeExitKind::InterruptReturnFullContext,
            operands: Vec::new(),
            restored_registers: None,
        };
        m
    };

    let work_ok = make_int_machine(1, 48, vec![machine_control, interrupt_control]);
    let work_bad = make_int_machine(2, 49, vec![machine_control, interrupt_control]);
    let handler_ok = make_exit_handler(3, vec![machine_control, interrupt_control]);
    let handler_no_ic = make_exit_handler(4, vec![machine_control]);

    let work_ok_id = work_ok.id;
    let work_bad_id = work_bad.id;
    let handler_ok_id = handler_ok.id;
    let handler_no_ic_id = handler_no_ic.id;

    let mut module = TerminalModule::declarations();
    module.identities = identities.build();
    module.interfaces.services.push(ServiceDeclaration {
        id: machine_control,
        identity: machine_control_name,
        parents: Vec::new(),
    });
    module.interfaces.services.push(ServiceDeclaration {
        id: interrupt_control,
        identity: interrupt_control_name,
        parents: Vec::new(),
    });
    module.machines = vec![work_ok, work_bad, handler_ok, handler_no_ic];

    let closure_of = |id: MachineId| SynchronousCallClosure {
        machines: vec![module.machine(id).unwrap()],
        boundaries: Default::default(),
    };

    let ack_entries = vec![bound_installations::BoundAcknowledgementInterruptEntry {
        application: 0,
        gate_byte_offset: 48 * 16,
        machine: handler_ok_id,
        has_error_code: false,
    }];

    // Positive: `int 48` targeting installed acknowledgement entry 48 passes.
    assert!(
        require_authorized_software_interrupt_targets(&closure_of(work_ok_id), &ack_entries)
            .is_ok(),
        "int 48 targeting installed acknowledgement entry must pass"
    );

    // Negative: `int 49` targeting uninstalled vector rejects.
    let err = require_authorized_software_interrupt_targets(&closure_of(work_bad_id), &ack_entries)
        .expect_err("int 49 targeting uninstalled vector must reject");
    assert!(
        err.contains("vector 49")
            && err.contains("does not target an installed acknowledgement handler"),
        "{err}"
    );

    // Negative: `int 48` inside a masked handler or pre-publication validator rejects.
    let mut lease = ConfigurationLease::new(machine_control);
    assert!(
        lease.require_masked(&closure_of(work_ok_id)).is_err(),
        "SoftwareInterrupt inside a masked handler must reject"
    );

    let installer_with_ic = BoundaryMachineDeclaration {
        id: installer_boundary_id,
        identity: installer_name,
        owner: NominalDeclarationIdentity::new(installer_name),
        declaration: None,
        numeric_intrinsic: None,
        role: BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        scalar_secret_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: BoundaryMachineResult::Unit,
        result_lifetimes: None,
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        service_reach_is_installation_bound: false,
        fixed_service_reach: Vec::new(),
        owning_service: None,
        published_service_ceiling: vec![machine_control, interrupt_control],
        published_synchronous_entries: Vec::new(),
    };
    let mut installer_without_ic = installer_with_ic.clone();
    installer_without_ic.published_service_ceiling = vec![machine_control];

    // Positive: handler with PrivilegeExit and InterruptControl on both handler and installer passes.
    assert!(
        require_authorized_handler_privilege_exit(
            &module,
            handler_ok_id,
            &installer_with_ic,
            &closure_of(handler_ok_id),
        )
        .is_ok()
    );
    // Negative: handler without InterruptControl rejects.
    assert!(
        require_authorized_handler_privilege_exit(
            &module,
            handler_no_ic_id,
            &installer_with_ic,
            &closure_of(handler_no_ic_id),
        )
        .is_err()
    );
    // Negative: installer without InterruptControl rejects.
    assert!(
        require_authorized_handler_privilege_exit(
            &module,
            handler_ok_id,
            &installer_without_ic,
            &closure_of(handler_ok_id),
        )
        .is_err()
    );
}

#[test]
fn work_with_state_enforces_shared_context_and_exclusive_state_borrows() {
    use super::require_work_input;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    let ctx_type = StructuralTypeId::new(1).unwrap();
    let state_type = StructuralTypeId::new(2).unwrap();
    let other_type = StructuralTypeId::new(3).unwrap();
    let boundary = BoundaryMachineId::new(1).unwrap();

    let make_work = |id: u64, params: Vec<StructuralParameterDeclaration>| {
        let mut m = machine(id, boundary);
        m.structural_parameters = params;
        m
    };

    let param = |position: u32, ty: StructuralTypeId, access: StructuralAccess| {
        StructuralParameterDeclaration {
            place: PlaceId::new(u64::from(position) + 1).unwrap(),
            position,
            structural_type: ty,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }
    };

    let work_ok_id = MachineId::new(1).unwrap();
    let work_shared_state_id = MachineId::new(2).unwrap();
    let work_wrong_type_id = MachineId::new(3).unwrap();
    let work_single_arg_id = MachineId::new(4).unwrap();

    let mut module = TerminalModule::declarations();
    module.machines = vec![
        make_work(
            1,
            vec![
                param(0, ctx_type, StructuralAccess::SharedBorrow),
                param(1, state_type, StructuralAccess::MutableBorrow),
            ],
        ),
        make_work(
            2,
            vec![
                param(0, ctx_type, StructuralAccess::SharedBorrow),
                param(1, state_type, StructuralAccess::SharedBorrow),
            ],
        ),
        make_work(
            3,
            vec![
                param(0, ctx_type, StructuralAccess::SharedBorrow),
                param(1, other_type, StructuralAccess::MutableBorrow),
            ],
        ),
        make_work(4, vec![param(0, ctx_type, StructuralAccess::SharedBorrow)]),
    ];

    // Positive: run_with_state accepts (@Context, @mutable State), and run accepts (@Context).
    assert!(require_work_input(&module, work_ok_id, ctx_type, Some(state_type)).is_ok());
    assert!(require_work_input(&module, work_single_arg_id, ctx_type, None).is_ok());

    // Negative: shared second borrow, mismatched state type, or mismatched arity are rejected.
    assert!(require_work_input(&module, work_shared_state_id, ctx_type, Some(state_type)).is_err());
    assert!(require_work_input(&module, work_wrong_type_id, ctx_type, Some(state_type)).is_err());
    assert!(require_work_input(&module, work_single_arg_id, ctx_type, Some(state_type)).is_err());
    assert!(require_work_input(&module, work_ok_id, ctx_type, None).is_err());
}
#[test]
fn work_helper_cannot_be_replaced_with_an_inbound_callback_or_changed_contract() {
    use super::super::arrival_helpers::selected_body;
    let mut module = TerminalModule::declarations();
    let mut identities = terminal_psi::TerminalIdentityTable::default().into_builder();
    let name = identities.intern("Work::run");
    module.identities = identities.build();
    let boundary = BoundaryMachineId::new(1).unwrap();
    let installer = machine(1, boundary);
    let mut work = machine(2, boundary);
    let site = (installer.id, OperationId::new(1).unwrap());
    let published_contract = [1; 32];
    work.contract.published_writes = None;
    let body = terminal_psi::CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(name),
        state: NominalDeclarationIdentity::new(name),
        semantic_declaration: name,
        parameter_types: Vec::new(),
        callable: name,
        result_type: name,
        contract: terminal_psi::commit_published_write_frame(published_contract, None),
        published_may_suspend: false,
        published_may_block: false,
        specialization: None,
    };
    work.declaration = Some(body.clone());
    let work_id = work.id;
    module.machines = vec![installer, work];
    let selection = terminal_psi::TerminalCallbackApplication {
        application_index: 0,
        registrar_machine: site.0,
        registrar: site.1,
        static_machine_ordinal: 2,
        requirement: "Work::run".into(),
        calling_owner_application: "Work".into(),
        boundary: None,
        published_contract,
        entry_admitted: false,
        body,
    };
    module
        .interfaces
        .callback_applications
        .push(selection.clone());
    let resolve = |module: &TerminalModule| selected_body(module, site.0, site.1, 2);
    assert_eq!(resolve(&module).unwrap(), work_id);
    module.machines[1].contract.published_writes = Some(Vec::new());
    assert!(resolve(&module).is_err());
    module.machines[1].contract.published_writes = None;
    module.interfaces.callback_applications[0].published_contract = selection.body.contract;
    assert!(resolve(&module).is_err());
    module.interfaces.callback_applications[0] = selection.clone();
    module.interfaces.callback_applications[0].entry_admitted = true;
    assert!(resolve(&module).is_err());
    module.interfaces.callback_applications[0] = selection.clone();
    module.interfaces.callback_applications[0].boundary = Some(boundary);
    assert!(resolve(&module).is_err());
    module.interfaces.callback_applications[0] = selection.clone();
    module.interfaces.callback_applications[0].published_contract[0] ^= 1;
    assert!(resolve(&module).is_err());
    module.interfaces.callback_applications[0] = selection.clone();
    module.interfaces.callback_applications.push(selection);
    assert!(resolve(&module).is_err());
}

#[test]
fn work_state_requires_a_disjoint_place_for_every_retained_operand() {
    use semantic_vocabulary::PlaceId;
    use terminal_psi::{StructuralAccess, StructuralArgument, StructuralPathSegment};
    let mut inputs = (1..=6)
        .map(|id| {
            StructuralArgument::whole(PlaceId::new(id).unwrap(), StructuralAccess::SharedBorrow)
        })
        .collect::<Vec<_>>();
    let mut state =
        StructuralArgument::whole(PlaceId::new(7).unwrap(), StructuralAccess::MutableBorrow);
    assert!(super::require_separate_work_place(&state, &inputs).is_ok());
    for argument in &inputs {
        state.place = argument.place;
        assert!(super::require_separate_work_place(&state, &inputs).is_err());
    }
    state.path = vec![StructuralPathSegment::FixedIndex(1)].into();
    assert!(super::require_separate_work_place(&state, &inputs).is_err());
    inputs[5].path = vec![StructuralPathSegment::FixedIndex(0)].into();
    assert!(super::require_separate_work_place(&state, &inputs).is_ok());
    inputs[5].path = vec![StructuralPathSegment::AllElements].into();
    assert!(super::require_separate_work_place(&state, &inputs).is_err());
}
