// End-to-end tests for Terminal callable-value projection, boundary bindings,
// storage-cut precision, service-reach summaries, and shared `ModuleAnalyses`
// parity (`callable_values` test suite).

use super::*;
use semantic_vocabulary::{ContractId, ScalarQualificationSetId, ServiceId, StructuralPlaceKind};
use terminal_psi::{
    Block, BoundaryMachineResult, BoundaryParameterKind, MachineContract, Operation,
    OperationKind as O, OperationResult, RegisterTargetApplicability, StructuralAccess,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalCallableContract,
    TerminalCallableEnvelope, TerminalCallableTermination, TerminalIdentityIndex, TerminalMachine,
    TerminalMachineDescriptor, TerminalMachineDescriptorOrigin, TerminalMachineResult,
    TerminalModule, Terminator, ValueDeclaration,
};

fn machine_id(id: u64) -> MachineId {
    MachineId::new(id).unwrap()
}
fn operation_id(id: u64) -> OperationId {
    OperationId::new(id).unwrap()
}
fn descriptor_id(id: u64) -> MachineDescriptorId {
    MachineDescriptorId::new(id).unwrap()
}
fn contract_id() -> CallableContractId {
    CallableContractId::new(1).unwrap()
}
fn value(id: u64) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type: ScalarType::Callable(contract_id()),
        qualifications: ScalarQualificationSetId::ZERO,
    }
}
fn machine(id: u64) -> TerminalMachine {
    let entry = BlockId::new(1).unwrap();
    TerminalMachine {
        assembly_target_requirement: RegisterTargetApplicability::Any,
        id: machine_id(id),
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        call_formations: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry,
        blocks: vec![Block::plain(
            entry,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        )]
        .into(),
        contract: MachineContract {
            declaration: None,
            parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: TerminalMachineResult::Unit,
            entry_claims: Vec::new(),
            declared_service_reach: None,
            closed_reach_application: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
            content_entry_claims: Vec::new(),
            ..MachineContract::empty(ContractId::new(1).unwrap())
        },
    }
}
fn module() -> TerminalModule {
    let mut module = TerminalModule::for_entry(machine_id(1));
    module
        .execution
        .callables
        .contracts
        .push(TerminalCallableContract {
            id: contract_id(),
            identity: TerminalIdentityIndex(1),
            requirement: None,
            scalar_parameters: Vec::new(),
            parameter_order: Vec::new(),
            structural_parameters: Vec::new(),
            result: BoundaryMachineResult::Unit,
            proof_result: TerminalMachineResult::Unit,
            entry_claim_paths: Vec::new(),
            result_claim_paths: Vec::new(),
            result_reference_regions: Vec::new(),
            proof: MachineContract::empty(ContractId::new(1).unwrap()),
            evidence_contract: Vec::new(),
            envelope: TerminalCallableEnvelope {
                service_reach: Vec::new(),
                invocations: Vec::new(),
                suspends: false,
                blocks: false,
                termination: TerminalCallableTermination::NotGuaranteed,
            },
        });
    for (descriptor, selected) in [(1, 3), (2, 4), (3, 5)] {
        module
            .execution
            .callables
            .descriptors
            .push(TerminalMachineDescriptor {
                id: descriptor_id(descriptor),
                contract: contract_id(),
                machine: machine_id(selected),
                origin: TerminalMachineDescriptorOrigin {
                    application: TerminalIdentityIndex(descriptor as u32 + 1),
                    conformance: None,
                    requirement: None,
                },
                refinement_obligations: Vec::new(),
                refinement_evidence: Vec::new(),
            });
    }
    module
}
fn select(operation: u64, result: u64, descriptor: u64) -> Operation {
    Operation::unsuspended(
        operation_id(operation),
        OperationResult::Scalar(value(result)),
        O::SelectMachine {
            descriptor: descriptor_id(descriptor),
        },
    )
}
fn direct_call(operation: u64, callee: u64, arguments: Vec<ValueId>) -> Operation {
    Operation::unsuspended(
        operation_id(operation),
        OperationResult::Unit,
        O::CallUnit {
            callee: machine_id(callee),
            arguments,
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
    )
}
fn scalar_call(operation: u64, result: u64, callee: u64, arguments: Vec<ValueId>) -> Operation {
    Operation::unsuspended(
        operation_id(operation),
        OperationResult::Scalar(value(result)),
        O::Call {
            callee: machine_id(callee),
            arguments,
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
    )
}
fn indirect_call(operation: u64, callee: ValueId) -> Operation {
    Operation::unsuspended(
        operation_id(operation),
        OperationResult::Unit,
        O::CallMachine {
            callee,
            contract: contract_id(),
            arguments: Vec::new(),
            erased_arguments: Vec::new(),
            erased_proof_arguments: Vec::new(),
            structural_arguments: Vec::new(),
            claim_transfers: Vec::new(),
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        },
    )
}
fn query(machine: u64, id: u64) -> CallableValueQuery {
    CallableValueQuery::Scalar {
        machine: machine_id(machine),
        value: value(id).id,
        contract: contract_id(),
    }
}

fn boundary(id: u64, returns_callable: bool) -> terminal_psi::BoundaryMachineDeclaration {
    terminal_psi::BoundaryMachineDeclaration {
        id: BoundaryMachineId::new(id).unwrap(),
        declaration: None,
        numeric_intrinsic: None,
        role: terminal_psi::BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
        completion: if returns_callable {
            semantic_vocabulary::BoundaryCompletion::NormalReturn
        } else {
            semantic_vocabulary::BoundaryCompletion::External(
                semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            )
        },
        unconditional_termination: false,
        service_reach_is_installation_bound: false,
        identity: TerminalIdentityIndex(id as u32),
        owner: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(id as u32)),
        attachment: None,
        parameter_order: if returns_callable {
            vec![BoundaryParameterKind::Scalar]
        } else {
            Vec::new()
        },
        scalar_parameters: if returns_callable {
            vec![value(1).scalar_type]
        } else {
            Vec::new()
        },
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: if returns_callable {
            BoundaryMachineResult::Scalar(value(1).value_type())
        } else {
            BoundaryMachineResult::Unit
        },
        result_reference_regions: Vec::new(),
        result_lifetimes: Some(Vec::new()),
        requires: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        normal_qualifications: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        owning_service: None,
        published_service_ceiling: Vec::new(),
        published_synchronous_entries: Vec::new(),
    }
}

#[test]
fn terminal_projection_keeps_the_failed_storage_machine_diagnostic() {
    let mut module = module();
    module
        .machines
        .extend([machine(1), machine(999), machine(999)]);
    let failure =
        crate::descriptor_results::terminal_reference_graph_from(&module, [machine_id(1)])
            .err()
            .expect("duplicate machine identities must refuse");
    assert_eq!(failure.machine(), machine_id(999));
    assert_eq!(
        terminal_callable_values(&module).err().unwrap(),
        format!(
            "callable provenance cannot reconstruct current Terminal storage flow: {}",
            failure.in_module(&module),
        ),
    );
}

/// Entry 1 selects descriptors 1-3 and passes two of them to machine 2,
/// which calls its code formal; machine 6 returns its argument.
fn two_selection_module() -> TerminalModule {
    let mut module = module();
    let mut entry = machine(1);
    let mut identity = machine(6);
    identity.parameters.push(value(1));
    identity.parameter_order.push(BoundaryParameterKind::Scalar);
    identity.result = TerminalMachineResult::Scalar(value(1));
    identity.blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(1).unwrap(),
        value: value(1).id,
        cleanup_actions: Vec::new(),
    };
    let result_call = scalar_call(4, 4, 6, vec![value(1).id]);
    entry.blocks[0].operations = vec![
        select(1, 1, 1),
        select(2, 2, 2),
        select(3, 3, 3),
        result_call,
        direct_call(5, 2, vec![value(4).id]),
        direct_call(6, 2, vec![value(2).id]),
    ]
    .into();
    let mut shared = machine(2);
    shared.parameters.push(value(1));
    shared.parameter_order.push(BoundaryParameterKind::Scalar);
    shared.blocks[0]
        .operations
        .push(indirect_call(1, value(1).id));
    let mut unreachable = Block::plain(
        BlockId::new(2).unwrap(),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: EdgeId::new(2).unwrap(),
            cleanup_actions: Vec::new(),
        },
    );
    unreachable.operations.push(indirect_call(2, value(1).id));
    shared.blocks.push(unreachable);
    module.machines = vec![entry, shared, machine(3), machine(4), machine(5), identity];
    module
}

/// Route the entry's result call through boundary 1 and end machines 2 and 4
/// in external completions at boundaries 2 and 3.
fn route_through_boundaries(module: &mut TerminalModule) {
    module.interfaces.boundary_machines =
        vec![boundary(1, true), boundary(2, false), boundary(3, false)];
    module.machines[0].blocks[0].operations[3].kind = O::BoundaryCall {
        boundary: BoundaryMachineId::new(1).unwrap(),
        arguments: vec![value(1).id],
        structural_arguments: Vec::new(),
        completion_receipts: Vec::new(),
        requirement_obligations: Vec::new(),
    };
    for (machine, boundary) in [(2, 2), (4, 3)] {
        module.machines[machine].blocks[0].terminator = Terminator::ExternalCompletion {
            edge: EdgeId::new(1).unwrap(),
            boundary: BoundaryMachineId::new(boundary).unwrap(),
            kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
            arguments: Vec::new(),
            structural_arguments: Vec::new(),
            requirement_obligations: Vec::new(),
            frontier_lower_bound: Vec::new(),
        };
    }
}

#[test]
fn entry_calls_bind_two_selections_through_one_formal_without_invoking_unused_code() {
    let mut module = two_selection_module();
    let projected = terminal_callable_values(&module).unwrap();
    let returned = resolve_callable_value(&projected, query(1, 4)).unwrap();
    assert_eq!(returned.descriptors, vec![descriptor_id(1)]);
    assert!(returned.is_resolved());
    let reached = reachable_callable_invocations(&projected, [machine_id(1)]).unwrap();
    let invocation = reached
        .operation(machine_id(2), operation_id(1))
        .unwrap()
        .unwrap();
    let ReachedCallableTarget::Callable(target) = &invocation.target else {
        panic!("shared formal lost its evaluated callable target");
    };
    assert_eq!(target.descriptors, vec![descriptor_id(1), descriptor_id(2)]);
    assert!(invocation.targets_are_resolved());
    assert_eq!(
        invocation.selected_machines,
        vec![machine_id(3), machine_id(4)]
    );
    assert_eq!(
        reached.reached_machines,
        vec![
            machine_id(1),
            machine_id(2),
            machine_id(3),
            machine_id(4),
            machine_id(6)
        ]
    );
    assert!(!reached.reached_machines.contains(&machine_id(5)));
    assert!(
        projected
            .checked_operation(&reached, machine_id(2), operation_id(2))
            .unwrap()
            .is_none()
    );
    let mut missing = reached.clone();
    missing.invocations.retain(|row| {
        (row.caller, row.invocation.site)
            != (
                machine_id(2),
                CallableInvocationSite::Invocation(InvocationSite::Operation(operation_id(1))),
            )
    });
    assert!(
        projected
            .checked_operation(&missing, machine_id(2), operation_id(1))
            .is_err()
    );
    assert!(
        reached
            .operation(machine_id(1), operation_id(3))
            .unwrap()
            .is_none()
    );

    // A chosen body is also an ordinary callable. The direct call above
    // supplies its real code argument without invoking the associated boundary;
    // retain the machine summary so admission does not root that body again.
    module.interfaces.boundary_machines = vec![boundary(1, true)];
    let direct_binding = CallableBoundaryImplementation {
        boundary: BoundaryMachineId::new(1).unwrap(),
        machine: machine_id(6),
    };
    let direct_reach = boundary_call_reach(&module, machine_id(1), &[direct_binding]).unwrap();
    assert!(direct_reach.boundaries.is_empty());
    assert_eq!(direct_reach.reached_machines, reached.reached_machines);
    assert!(
        direct_reach
            .reached_machines
            .contains(&direct_binding.machine)
    );
    assert!(!direct_reach.reached_machines.contains(&machine_id(5)));

    // The same returned value and formal substitution must survive a chosen
    // provider. Its terminal call is reached; an unused descriptor's is not.
    route_through_boundaries(&mut module);
    let binding = CallableBoundaryImplementation {
        boundary: BoundaryMachineId::new(1).unwrap(),
        machine: machine_id(6),
    };
    let projected =
        terminal_callable_values_with_boundary_implementations(&module, &[binding]).unwrap();
    assert_eq!(
        resolve_callable_value(&projected, query(1, 4))
            .unwrap()
            .descriptors,
        vec![descriptor_id(1)]
    );
    let reached = reachable_callable_invocations(&projected, [machine_id(1)]).unwrap();
    assert_eq!(reached.roots, vec![machine_id(1)]);
    assert_eq!(
        reached
            .site(
                machine_id(2),
                CallableInvocationSite::Invocation(InvocationSite::Operation(operation_id(1)))
            )
            .unwrap()
            .selected_machines,
        vec![machine_id(3), machine_id(4)]
    );
    assert_eq!(
        reached_boundary_calls(&module, machine_id(1), &[binding]).unwrap(),
        vec![
            BoundaryMachineId::new(1).unwrap(),
            BoundaryMachineId::new(2).unwrap()
        ]
    );
    assert!(
        terminal_callable_values_with_boundary_implementations(&module, &[binding, binding])
            .is_err()
    );
    assert!(
        reached_boundary_calls(
            &module,
            machine_id(1),
            &[CallableBoundaryImplementation {
                machine: machine_id(5),
                ..binding
            }]
        )
        .is_err()
    );
}

#[test]
fn saved_callee_uses_its_read_cut_after_an_overlapping_write() {
    let mut module = module();
    let carrier = StructuralTypeId::new(1).unwrap();
    let home = PlaceId::new(1).unwrap();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: carrier,
            identity: TerminalIdentityIndex(10),
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Callable(contract_id())),
            scalar_restriction: None,
        });
    let mut entry = machine(1);
    entry
        .structural_parameters
        .push(StructuralParameterDeclaration {
            place: home,
            position: 0,
            structural_type: carrier,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::Owned,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        });
    entry
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    entry.structural_places.push(StructuralPlaceDeclaration {
        id: home,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    let store = |id, source| {
        Operation::unsuspended(
            operation_id(id),
            OperationResult::Unit,
            O::WriteOnlyPrimitiveStore {
                destination: home,
                path: Vec::new(),
                value: value(source).id,
                range_obligation: None,
            },
        )
    };
    let read = |id, result| {
        Operation::unsuspended(
            operation_id(id),
            OperationResult::Scalar(value(result)),
            O::PrimitiveScalarRead {
                source: home,
                path: Vec::new(),
            },
        )
    };
    entry.blocks[0].operations = vec![
        select(1, 1, 1),
        select(2, 2, 2),
        store(3, 1),
        read(4, 3),
        store(5, 2),
        indirect_call(6, value(3).id),
        read(7, 4),
        indirect_call(8, value(4).id),
    ]
    .into();
    module.machines = vec![entry, machine(3), machine(4), machine(5)];
    let projected = terminal_callable_values(&module).unwrap();
    for (result, descriptor) in [(3, 1), (4, 2)] {
        let possibilities = resolve_callable_value(&projected, query(1, result)).unwrap();
        assert!(possibilities.is_resolved());
        assert_eq!(possibilities.descriptors, vec![descriptor_id(descriptor)]);
    }
    let reached = reachable_callable_invocations(&projected, [machine_id(1)]).unwrap();
    for (call, selected) in [(6, 3), (8, 4)] {
        let invocation = reached
            .operation(machine_id(1), operation_id(call))
            .unwrap()
            .unwrap();
        assert!(invocation.targets_are_resolved());
        assert_eq!(invocation.selected_machines, vec![machine_id(selected)]);
    }
}

#[test]
fn external_callable_input_retains_an_explicit_unresolved_ceiling() {
    let mut module = module();
    let mut entry = machine(1);
    entry.parameters.push(value(1));
    entry.parameter_order.push(BoundaryParameterKind::Scalar);
    entry.blocks[0]
        .operations
        .push(indirect_call(1, value(1).id));
    module.machines = vec![entry, machine(3), machine(4), machine(5)];
    let projected = terminal_callable_values(&module).unwrap();
    let reached = reachable_callable_invocations(&projected, [machine_id(1)]).unwrap();
    let invocation = reached
        .operation(machine_id(1), operation_id(1))
        .unwrap()
        .unwrap();
    let ReachedCallableTarget::Callable(target) = &invocation.target else {
        panic!("unknown callable ingress disappeared as a call");
    };
    assert!(target.descriptors.is_empty());
    assert_eq!(target.unresolved_ceilings, vec![contract_id()]);
    assert!(!invocation.targets_are_resolved());
    assert_eq!(reached.reached_machines, vec![machine_id(1)]);
}

#[test]
fn ungrounded_recursive_callable_result_is_a_ceiling_instead_of_an_empty_selection() {
    let mut module = module();
    let mut recursive = machine(1);
    recursive.result = TerminalMachineResult::Scalar(value(1));
    recursive.blocks[0]
        .operations
        .push(scalar_call(1, 1, 1, Vec::new()));
    recursive.blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(1).unwrap(),
        value: value(1).id,
        cleanup_actions: Vec::new(),
    };
    module.machines = vec![recursive, machine(3), machine(4), machine(5)];
    let projected = terminal_callable_values(&module).unwrap();
    let selected = resolve_callable_value(&projected, query(1, 1)).unwrap();
    assert!(selected.descriptors.is_empty());
    assert!(selected.inputs.is_empty());
    assert_eq!(selected.unresolved_ceilings, vec![contract_id()]);
    assert!(!selected.is_resolved());
}

#[test]
fn stale_descriptor_contract_and_missing_callee_ssa_are_errors() {
    let mut module = module();
    let mut entry = machine(1);
    entry.blocks[0].operations = vec![select(1, 1, 1), indirect_call(2, value(1).id)].into();
    module.machines = vec![entry, machine(3), machine(4), machine(5)];
    module.execution.callables.descriptors[0].contract = CallableContractId::new(2).unwrap();
    let projected = terminal_callable_values(&module).unwrap();
    assert_eq!(
        resolve_callable_value(&projected, query(1, 1)),
        Err("constructed callable descriptor has the wrong exact contract")
    );
    module.execution.callables.descriptors[0].contract = contract_id();
    module.machines[0].blocks[0].operations[1] = indirect_call(2, value(99).id);
    let projected = terminal_callable_values(&module).unwrap();
    assert_eq!(
        reachable_callable_invocations(&projected, [machine_id(1)]),
        Err("callable provenance SSA type disagrees with its exact contract")
    );
}

fn service_summary_module() -> TerminalModule {
    let mut module = module();
    module.interfaces.services = vec![
        terminal_psi::ServiceDeclaration {
            id: ServiceId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            parents: Vec::new(),
        },
        terminal_psi::ServiceDeclaration {
            id: ServiceId::new(2).unwrap(),
            identity: TerminalIdentityIndex(2),
            parents: vec![ServiceId::new(1).unwrap()],
        },
        terminal_psi::ServiceDeclaration {
            id: ServiceId::new(3).unwrap(),
            identity: TerminalIdentityIndex(3),
            parents: Vec::new(),
        },
    ];
    module.machines = (1..=5).map(machine).collect();
    module
}

#[test]
fn body_service_summary_closes_cycles_without_counting_unused_constructed_code() {
    let mut module = service_summary_module();
    module.machines[0].published_service_ceiling = module
        .interfaces
        .services
        .iter()
        .map(|row| row.id)
        .collect();
    module.machines[0].blocks[0].operations =
        vec![select(1, 1, 1), direct_call(2, 2, Vec::new())].into();
    module.machines[1].blocks[0].operations = vec![
        direct_call(1, 1, Vec::new()),
        Operation::unsuspended(
            operation_id(2),
            OperationResult::Unit,
            O::PortWrite {
                service: ServiceId::new(2).unwrap(),
                port: 1,
                value: 1,
            },
        ),
    ]
    .into();
    module.machines[2].blocks[0].operations = vec![Operation::unsuspended(
        operation_id(1),
        OperationResult::Unit,
        O::PortWrite {
            service: ServiceId::new(3).unwrap(),
            port: 1,
            value: 1,
        },
    )]
    .into();
    let summaries = crate::body_services::body_service_reaches(&module, &[]).unwrap();
    assert_eq!(
        summaries.get(machine_id(1)).unwrap(),
        &[ServiceId::new(1).unwrap(), ServiceId::new(2).unwrap()]
    );
    assert_eq!(
        summaries.get(machine_id(3)).unwrap(),
        &[ServiceId::new(3).unwrap()]
    );
}

#[test]
fn body_service_summary_retains_the_full_unknown_callable_ceiling() {
    let mut module = service_summary_module();
    module.execution.callables.contracts[0]
        .envelope
        .service_reach = vec![ServiceId::new(1).unwrap(), ServiceId::new(2).unwrap()];
    module.machines[0].parameters.push(value(1));
    module.machines[0]
        .parameter_order
        .push(BoundaryParameterKind::Scalar);
    module.machines[0].blocks[0]
        .operations
        .push(indirect_call(1, value(1).id));
    let summaries = crate::body_services::body_service_reaches(&module, &[]).unwrap();
    assert_eq!(
        summaries.get(machine_id(1)).unwrap(),
        &[ServiceId::new(1).unwrap(), ServiceId::new(2).unwrap()]
    );
    module.execution.callables.contracts.clear();
    assert!(crate::body_services::body_service_reaches(&module, &[]).is_err());
}

#[test]
fn body_service_summary_refuses_an_unknown_instruction_service() {
    let mut module = service_summary_module();
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            operation_id(1),
            OperationResult::Unit,
            O::PortWrite {
                service: ServiceId::new(99).unwrap(),
                port: 1,
                value: 1,
            },
        ));
    assert!(crate::body_services::body_service_reaches(&module, &[]).is_err());
}

fn byte_view_descriptor(id: u64, access: Option<StructuralAccess>) -> StructuralTypeDeclaration {
    use terminal_psi::ByteSequenceCarrier;
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(id).unwrap(),
        identity: TerminalIdentityIndex(id as u32),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: if access == Some(StructuralAccess::MutableBorrow) {
            StructuralMultiplicity::Affine
        } else {
            StructuralMultiplicity::Unrestricted
        },
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }),
        scalar_restriction: None,
    }
}

#[test]
fn boundary_service_reach_accepts_checked_mutable_view_presentation() {
    let mut module = service_summary_module();
    let actual = byte_view_descriptor(10, Some(StructuralAccess::MutableBorrow));
    let formal = byte_view_descriptor(20, None);
    let place = PlaceId::new(1).unwrap();
    let parameter = StructuralParameterDeclaration {
        place,
        position: 0,
        structural_type: actual.id,
        access: StructuralAccess::MutableBorrow,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        additional_input_qualifications: Vec::new(),
    };
    let mut read = boundary(1, false);
    read.completion = semantic_vocabulary::BoundaryCompletion::NormalReturn;
    let parent = ServiceId::new(1).unwrap();
    let service = ServiceId::new(2).unwrap();
    read.published_service_ceiling = vec![parent, service];
    read.parameter_order.push(BoundaryParameterKind::Structural);
    read.structural_parameters
        .push(StructuralParameterDeclaration {
            structural_type: formal.id,
            ..parameter.clone()
        });
    let mut caller = machine(1);
    caller
        .parameter_order
        .push(BoundaryParameterKind::Structural);
    caller.structural_parameters.push(parameter);
    caller.structural_places.push(StructuralPlaceDeclaration {
        id: place,
        kind: StructuralPlaceKind::Parameter { position: 0 },
    });
    let mut call = diagnostic_boundary_call(read.id);
    let O::BoundaryCall {
        structural_arguments,
        ..
    } = &mut call.kind
    else {
        unreachable!()
    };
    structural_arguments.push(terminal_psi::StructuralArgument::whole(
        place,
        StructuralAccess::MutableBorrow,
    ));
    caller.blocks[0].operations.push(call);
    module.types.structural_types = vec![actual, formal];
    module.interfaces.boundary_machines.push(read);
    module.machines[0] = caller;

    let reach = crate::body_services::body_service_reaches(&module, &[]).unwrap();
    assert_eq!(reach.get(machine_id(1)).unwrap(), &[parent, service]);
    let mut bounded = module.clone();
    bounded.types.structural_types[0].shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedView {
            access: Some(StructuralAccess::MutableBorrow),
            capacity: 16,
        });
    assert!(crate::body_services::body_service_reaches(&bounded, &[]).is_err());
    // A shared descriptor cannot supply this boundary's mutable argument.
    module.types.structural_types[0] =
        byte_view_descriptor(10, Some(StructuralAccess::SharedBorrow));
    assert!(crate::body_services::body_service_reaches(&module, &[]).is_err());
}

#[test]
fn callable_arguments_preserve_descriptor_reborrow_authority_and_identity() {
    use StructuralAccess::{MutableBorrow, Owned, SharedBorrow};
    let mut module = module();
    module.types.structural_types = vec![
        byte_view_descriptor(10, None),
        byte_view_descriptor(20, Some(MutableBorrow)),
        byte_view_descriptor(30, Some(SharedBorrow)),
    ];
    // Canonical type rows are ordered, but their IDs need not be consecutive.
    let id = |n: u64| StructuralTypeId::new(n * 10).unwrap();
    let accepts = |actual, formal| {
        let program = CallableValueProgram {
            catalog: &module.execution.callables,
            structural_types: &module.types.structural_types,
            graph: Vec::new(),
            bodies: Vec::new(),
        };
        program.view().structural_actual_matches(actual, formal)
    };
    assert!(accepts((id(2), MutableBorrow), (id(1), MutableBorrow)));
    assert!(accepts((id(2), SharedBorrow), (id(1), SharedBorrow)));
    // Claiming mutable access in the argument does not upgrade a shared view.
    assert!(!accepts((id(3), MutableBorrow), (id(1), MutableBorrow)));
    assert!(!accepts((id(2), SharedBorrow), (id(1), MutableBorrow)));
    assert!(!accepts((id(2), Owned), (id(1), Owned)));
    assert!(!accepts((id(4), MutableBorrow), (id(1), MutableBorrow)));

    module.types.structural_types[2].multiplicity = StructuralMultiplicity::Affine;
    module.types.structural_types[1].multiplicity = StructuralMultiplicity::Unrestricted;
    module.types.structural_types[2].shape = StructuralTypeShape::ElementView {
        element: id(1),
        access: Some(MutableBorrow),
    };
    module.types.structural_types[1].shape = StructuralTypeShape::ElementView {
        element: id(1),
        access: None,
    };
    let program = CallableValueProgram {
        catalog: &module.execution.callables,
        structural_types: &module.types.structural_types,
        graph: Vec::new(),
        bodies: Vec::new(),
    };
    assert!(
        program
            .view()
            .structural_actual_matches((id(3), MutableBorrow), (id(2), MutableBorrow))
    );
    module.types.structural_types[2].shape = StructuralTypeShape::ElementView {
        element: id(2),
        access: Some(MutableBorrow),
    };
    let program = CallableValueProgram {
        catalog: &module.execution.callables,
        structural_types: &module.types.structural_types,
        graph: Vec::new(),
        bodies: Vec::new(),
    };
    assert!(
        !program
            .view()
            .structural_actual_matches((id(3), MutableBorrow), (id(2), MutableBorrow))
    );
    assert!(
        program
            .view()
            .structural_actual_matches((id(1), Owned), (id(1), Owned))
    );
}

#[test]
fn callable_reborrows_do_not_erase_declaration_requirements() {
    let mut module = module();
    let mut first = StructuralTypeDeclaration {
        declaration_identity: TerminalIdentityIndex(1),
        id: StructuralTypeId::new(1).unwrap(),
        identity: TerminalIdentityIndex(1),
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape: StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: None,
        }),
        scalar_restriction: None,
    };
    let mut second = first.clone();
    second.id = StructuralTypeId::new(2).unwrap();
    second.identity = TerminalIdentityIndex(2);
    second.declaration_identity = TerminalIdentityIndex(2);
    module.types.structural_types = vec![first.clone(), second.clone()];
    let refuses = |types: &[StructuralTypeDeclaration]| {
        let program = CallableValueProgram {
            catalog: &module.execution.callables,
            structural_types: types,
            graph: Vec::new(),
            bodies: Vec::new(),
        };
        !program.view().structural_actual_matches(
            (
                StructuralTypeId::new(1).unwrap(),
                StructuralAccess::SharedBorrow,
            ),
            (
                StructuralTypeId::new(2).unwrap(),
                StructuralAccess::SharedBorrow,
            ),
        )
    };
    assert!(refuses(&module.types.structural_types));
    second.declaration_identity = first.declaration_identity;
    second.owns_linear_claim = true;
    assert!(refuses(&[first.clone(), second.clone()]));
    second.owns_linear_claim = false;
    first.shape = StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean);
    second.shape = first.shape.clone();
    assert!(refuses(&[first.clone(), second]));
}

fn diagnostic_boundary_call(boundary: BoundaryMachineId) -> Operation {
    Operation::unsuspended(
        operation_id(1),
        OperationResult::Unit,
        O::BoundaryCall {
            boundary,
            arguments: Vec::new(),
            structural_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            requirement_obligations: Vec::new(),
        },
    )
}

#[test]
fn terminal_projection_keeps_the_missing_boundary_error_context() {
    let mut module = module();
    let missing = BoundaryMachineId::new(2).unwrap();
    let mut entry = machine(1);
    entry.blocks[0]
        .operations
        .push(diagnostic_boundary_call(missing));
    module.machines.push(entry);
    let analyses = crate::ModuleAnalyses::new(&module).unwrap();
    let failure = analyses
        .callable_values()
        .err()
        .expect("the actual malformed flow must refuse");
    assert!(matches!(
        failure,
        CallableValuePreparationError::StorageFlow(_)
    ));
    assert_eq!(failure.missing_boundary(&module), Some(missing));
    assert_eq!(
        terminal_callable_values(&module).err().unwrap(),
        failure.clone().in_module(&module)
    );
}

#[test]
fn missing_boundary_context_uses_the_guarded_point_without_redirecting_duplicate_ids() {
    use crate::descriptor_results::DescriptorGraphError;
    let mut module = module();
    let missing = BoundaryMachineId::new(2).unwrap();
    let present = BoundaryMachineId::new(1).unwrap();
    let mut entry = machine(1);
    // This is a diagnostic metadata control, not an accepted source program.
    // The recorded second operation must not be redirected to the first ID.
    entry.blocks[0].operations = vec![
        diagnostic_boundary_call(missing),
        diagnostic_boundary_call(present),
    ]
    .into();
    module.machines.push(entry);
    module.interfaces.boundary_machines.push(boundary(1, false));
    let failure = |index| {
        CallableValuePreparationError::StorageFlow(DescriptorGraphError::IncompleteMachine {
            machine: machine_id(1),
            position: Some((BlockId::new(1).unwrap(), index)),
            successor: None,
            detail: None,
        })
    };
    assert_eq!(failure(0).missing_boundary(&module), Some(missing));
    assert_eq!(failure(1).missing_boundary(&module), None);
    assert_eq!(
        failure(2).missing_boundary(&module),
        None,
        "a terminator is not an operation"
    );

    let mut ambiguous_block = module.clone();
    let duplicate = ambiguous_block.machines[0].blocks[0].clone();
    ambiguous_block.machines[0].blocks.push(duplicate);
    assert_eq!(failure(0).missing_boundary(&ambiguous_block), None);
    let mut ambiguous_machine = module.clone();
    ambiguous_machine
        .machines
        .push(ambiguous_machine.machines[0].clone());
    assert_eq!(failure(0).missing_boundary(&ambiguous_machine), None);
    let unlocated = CallableValuePreparationError::StorageFlow(
        DescriptorGraphError::MissingOrAmbiguousMachine(machine_id(1)),
    );
    assert_eq!(unlocated.missing_boundary(&module), None);
    let text: CallableValuePreparationError = "unchanged projection failure".into();
    assert_eq!(text.missing_boundary(&module), None);
    assert_eq!(text.in_module(&module), "unchanged projection failure");
}

fn result_binding() -> CallableBoundaryImplementation {
    CallableBoundaryImplementation {
        boundary: BoundaryMachineId::new(1).unwrap(),
        machine: machine_id(6),
    }
}

/// Every answer a caller can read from two programs: their reach and the
/// resolved values and checked occurrences along it.
fn answers<'p>(
    values: impl Into<CallableValueView<'p>>,
) -> (
    CallableValueResult<ReachableCallableInvocations>,
    CallableValueResult<CallableValuePossibilities>,
    Vec<CallableValueResult<Option<ReachableCallableInvocation>>>,
) {
    let values = values.into();
    let reached = reachable_callable_invocations(values, [machine_id(1)]);
    let occurrences = match &reached {
        Ok(reached) => [(1, 4), (2, 1), (2, 2)]
            .into_iter()
            .map(|(caller, operation)| {
                values
                    .checked_operation(reached, machine_id(caller), operation_id(operation))
                    .map(Option::<&_>::cloned)
            })
            .collect(),
        Err(_) => Vec::new(),
    };
    (
        reached,
        resolve_callable_value(values, query(1, 4)),
        occurrences,
    )
}

#[test]
fn shared_callable_values_answer_as_the_free_projection_does() {
    let mut module = two_selection_module();
    for routed in [false, true] {
        if routed {
            route_through_boundaries(&mut module);
        }
        let free = terminal_callable_values(&module).unwrap();
        let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
        let shared = analyses.callable_values().unwrap();
        assert_eq!(
            shared.bodies.iter().map(|(id, _)| *id).collect::<Vec<_>>(),
            free.bodies.iter().map(|(id, _)| *id).collect::<Vec<_>>()
        );
        assert_eq!(
            shared.graph.iter().map(|row| row.id).collect::<Vec<_>>(),
            free.graph.iter().map(|row| row.id).collect::<Vec<_>>()
        );
        let expected = answers(&free);
        assert!(expected.0.is_ok() && expected.1.is_ok());
        assert_eq!(answers(shared), expected);
    }
}

#[test]
fn bound_callable_values_answer_as_the_rewritten_program_does() {
    let mut module = two_selection_module();
    module.interfaces.boundary_machines = vec![boundary(1, true)];
    let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
    // The selected body is also called directly, so its binding adds no
    // boundary demand.
    assert_eq!(
        analyses.boundary_call_reach(machine_id(1), &[result_binding()]),
        boundary_call_reach(&module, machine_id(1), &[result_binding()])
    );

    route_through_boundaries(&mut module);
    let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
    for bindings in [&[][..], &[result_binding()]] {
        let rewritten =
            terminal_callable_values_with_boundary_implementations(&module, bindings).unwrap();
        let bound = analyses.bound_callable_values(bindings).unwrap();
        let expected = answers(&rewritten);
        assert!(expected.0.is_ok() && expected.1.is_ok());
        assert_eq!(answers(&bound), expected);
        assert_eq!(
            analyses.boundary_call_reach(machine_id(1), bindings),
            boundary_call_reach(&module, machine_id(1), bindings)
        );
        // The overlay leaves the shared program as the projection built it.
        assert_eq!(
            answers(analyses.callable_values().unwrap()),
            answers(&terminal_callable_values(&module).unwrap())
        );
    }
    let reach = analyses
        .boundary_call_reach(machine_id(1), &[result_binding()])
        .unwrap();
    assert_eq!(
        reach.boundaries,
        vec![
            BoundaryMachineId::new(1).unwrap(),
            BoundaryMachineId::new(2).unwrap()
        ]
    );
}

#[test]
fn bound_callable_values_refuse_bindings_as_the_rewritten_program_does() {
    let mut module = two_selection_module();
    route_through_boundaries(&mut module);
    let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
    let binding = result_binding();
    for bindings in [
        vec![binding, binding],
        vec![CallableBoundaryImplementation {
            machine: machine_id(99),
            ..binding
        }],
        vec![CallableBoundaryImplementation {
            boundary: BoundaryMachineId::new(9).unwrap(),
            ..binding
        }],
    ] {
        let refusal = terminal_callable_values_with_boundary_implementations(&module, &bindings)
            .err()
            .expect("the binding set must refuse");
        assert_eq!(
            analyses.bound_callable_values(&bindings).err(),
            Some(refusal)
        );
    }
    // A selected body whose formals do not take the boundary's actuals is
    // refused while the reach reads it, on both paths.
    let mismatched = [CallableBoundaryImplementation {
        machine: machine_id(5),
        ..binding
    }];
    let free = boundary_call_reach(&module, machine_id(1), &mismatched);
    assert!(free.is_err());
    assert_eq!(
        analyses.boundary_call_reach(machine_id(1), &mismatched),
        free
    );
}

#[test]
fn shared_callable_values_keep_the_failed_storage_diagnostic() {
    let mut module = module();
    let mut entry = machine(1);
    entry.blocks[0]
        .operations
        .push(diagnostic_boundary_call(BoundaryMachineId::new(2).unwrap()));
    module.machines.push(entry);
    let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
    let message = terminal_callable_values(&module).err();
    assert!(message.is_some());
    assert_eq!(
        analyses
            .callable_values()
            .err()
            .map(|failure| failure.clone().in_module(&module)),
        message
    );
    assert_eq!(analyses.bound_callable_values(&[]).err(), message);
    assert_eq!(
        analyses.boundary_call_reach(machine_id(1), &[]).err(),
        boundary_call_reach(&module, machine_id(1), &[]).err()
    );
    assert_eq!(
        crate::body_services::body_service_reaches_in(&analyses, &[]).err(),
        crate::body_services::body_service_reaches(&module, &[]).err()
    );
}

#[test]
fn shared_body_service_reaches_equal_the_free_summary() {
    let mut module = service_summary_module();
    module.machines[0].blocks[0].operations =
        vec![select(1, 1, 1), direct_call(2, 2, Vec::new())].into();
    module.machines[1].blocks[0].operations = vec![Operation::unsuspended(
        operation_id(1),
        OperationResult::Unit,
        O::PortWrite {
            service: ServiceId::new(2).unwrap(),
            port: 1,
            value: 1,
        },
    )]
    .into();
    let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
    let free = crate::body_services::body_service_reaches(&module, &[]);
    assert!(free.is_ok());
    assert_eq!(
        crate::body_services::body_service_reaches_in(&analyses, &[]),
        free
    );
}

/// The machines and boundaries a call graph reaches from the entry.
fn closure_shape(
    graph: &crate::synchronous_calls::SynchronousCallGraph<'_>,
) -> Result<(Vec<MachineId>, Vec<BoundaryMachineId>), String> {
    let closure = graph.from_root(machine_id(1))?;
    Ok((
        closure.machines.iter().map(|machine| machine.id).collect(),
        closure.boundaries.into_iter().collect(),
    ))
}

#[test]
fn shared_call_graph_follows_computed_calls_as_its_own_program_does() {
    use crate::synchronous_calls::SynchronousCallGraph;
    let mut module = two_selection_module();
    route_through_boundaries(&mut module);
    let analyses = crate::module_analyses::ModuleAnalyses::new(&module).unwrap();
    let selected = [(BoundaryMachineId::new(1).unwrap(), machine_id(6))];

    let own = SynchronousCallGraph::new(&module).unwrap();
    let shared = analyses.calls();
    let unbound = closure_shape(&own);
    assert!(unbound.is_ok());
    assert_eq!(closure_shape(&shared), unbound);
    // Asking twice reads the program the first closure built.
    assert_eq!(closure_shape(&shared), unbound);

    // Adding boundary bodies after a closure discards the program built
    // without them, on both kinds of graph.
    let own = own.with_boundary_calls(selected).unwrap();
    let shared = shared.with_boundary_calls(selected).unwrap();
    let fresh = SynchronousCallGraph::new(&module)
        .unwrap()
        .with_boundary_calls(selected)
        .unwrap();
    let bound = closure_shape(&fresh);
    assert!(bound.as_ref().unwrap().0.contains(&machine_id(6)));
    assert_eq!(closure_shape(&own), bound);
    assert_eq!(closure_shape(&shared), bound);
    for identity in [1, 6, 99] {
        assert_eq!(
            shared
                .machine(machine_id(identity))
                .map(|machine| machine.id),
            own.machine(machine_id(identity)).map(|machine| machine.id)
        );
    }
}

#[test]
fn call_analyses_refuse_a_repeated_machine_as_the_call_graph_does() {
    let mut module = module();
    module
        .machines
        .extend([machine(1), machine(999), machine(999)]);
    let refusal = crate::synchronous_calls::SynchronousCallGraph::new(&module)
        .err()
        .expect("a repeated machine must refuse");
    assert_eq!(
        refusal,
        format!(
            "synchronous call catalog repeats machine {:?}",
            machine_id(999)
        )
    );
    assert_eq!(
        crate::synchronous_calls::call_analyses(&module).err(),
        Some(refusal)
    );
}

mod package_sites;
