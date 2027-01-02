// Support module for `execution_scope`: unit tests covering target reachability,
// `direct_only` classification, assembly returns, x86-64 hardware entries,
// callback registrar gating, and WebAssembly rejections.

use super::*;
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

fn call(callee: u64) -> OperationKind {
    OperationKind::Call {
        callee: machine_id(callee),
        arguments: Vec::new().into(),
        erased_arguments: Vec::new().into(),
        erased_proof_arguments: Vec::new().into(),
        requirement_obligations: Vec::new().into(),
        crash_continuations: Vec::new().into(),
    }
}

fn graph() -> TerminalModule {
    let mut module = TerminalModule::for_entry(machine_id(1));
    let application = module
        .scalars
        .scalar_applications
        .insert(terminal_psi::ScalarApplication::Evaluate {
            entry: terminal_psi::TargetMachineCallable::Machine(machine_id(1)),
            scalar_type: scalar_type(),
        })
        .unwrap();
    module.machines = vec![
        machine(
            1,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(7),
            },
        ),
        machine(2, call(3)),
        machine(3, OperationKind::ReadScalarApplication { application }),
    ];
    module
}

fn scope(module: TerminalModule, target: &str) -> Result<TargetReach, NativeExecutionScopeError> {
    scope_with_roots(module, target, &[])
}

fn scope_with_roots(
    module: TerminalModule,
    target: &str,
    extra_roots: &[MachineId],
) -> Result<TargetReach, NativeExecutionScopeError> {
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact =
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, record, None).unwrap();
    let reloaded =
        terminal_codec::CanonicalTerminalArtifact::from_bytes(&artifact.to_bytes()).unwrap();
    let targets = psi_target_layouts::terminal_target_context(reloaded.view(), target);
    let entry = targets
        .entry(
            reloaded.view().identity(),
            reloaded.semantic_module(),
            reloaded.semantic_module().entry.unwrap(),
        )
        .map_err(|reason| NativeExecutionScopeError::TargetContext(reason.to_string().into()))?;
    TargetReach::derive(ScopeInputs {
        profile: target::TargetProfile::from_canonical_target_name(target).unwrap(),
        artifact: reloaded.view(),
        entry,
        adapters: &[],
        callbacks: &[],
        extra_roots,
        cohort_exits: &[],
    })
}

#[test]
fn assembly_target_is_checked_only_for_reachable_bodies() {
    let mut module = graph();
    module.machines[1].assembly_target_requirement =
        terminal_psi::RegisterTargetApplicability::X86_64;
    assert!(scope(module.clone(), "linux_arm64").is_ok());

    module.machines[0].blocks[0].operations[0].kind = call(2);
    assert!(scope(module.clone(), "linux_x86_64").is_ok());
    let Err(NativeExecutionScopeError::TargetContext(reason)) = scope(module, "linux_arm64") else {
        panic!("the selected ARM64 target reached an x86-64 assembly body");
    };
    assert!(
        reason.contains("requires x86_64") && reason.contains("linux_arm64"),
        "{reason}"
    );
}

#[test]
fn assembly_return_must_initialize_the_selected_plans_exact_result_view() {
    fn returned(slot: usize) -> TerminalModule {
        let view = terminal_psi::AsmRegisterView::from_scratch_slot(slot).unwrap();
        let mut body = machine(
            1,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(42),
            },
        );
        let OperationResult::Scalar(result) = &mut body.blocks[0].operations[0].result else {
            unreachable!()
        };
        result.scalar_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        body.contract.result = TerminalMachineResult::Scalar(*result);
        body.assembly_target_requirement = view.target();
        body.blocks[0].assembly_exit =
            Some(terminal_psi::AssemblyExitConstraint::ScalarReturn(view));
        let mut module = TerminalModule::for_entry(body.id);
        module.machines.push(body);
        module
    }

    for (target, matching, mismatched, register) in
        [("linux_x86_64", 0, 2, "rax"), ("macos_arm64", 22, 23, "x0")]
    {
        let reach = scope(returned(matching), target).unwrap();
        let [plan] = reach.assembly_returns.as_slice() else {
            panic!("one reached assembly return")
        };
        assert_eq!(plan.machine, machine_id(1));
        assert_eq!(usize::from(plan.result.slot()), matching);
        assert!(matches!(
            plan.call.result.as_ref().unwrap().locations.as_slice(),
            [calling_conventions::ValueLocation::Register {
                value_byte_offset: 0,
                byte_size: 4,
                ..
            }]
        ));
        let reason = scope(returned(mismatched), target)
            .err()
            .unwrap()
            .to_string();
        assert!(
            reason.contains(&format!("calling plan requires {register}")),
            "{reason}"
        );
    }
    assert!(terminal_psi::AsmRegisterView::from_scratch_slot(14).is_none());
}

#[test]
fn hardware_entry_binds_x86_64_arrival_contracts_and_rejects_mismatched_targets_or_frames() {
    use semantic_vocabulary::{PlaceId, ServiceId, StructuralPlaceKind, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, AssemblyExitConstraint, AssemblyHardwareEntry, BoundaryParameterKind,
        PrivilegeExitKind, RegisterTargetApplicability, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape,
    };

    let u64_ty = scalar_type();
    let elem_id = StructuralTypeId::new(1).unwrap();
    let frame5_id = StructuralTypeId::new(2).unwrap();
    let frame6_id = StructuralTypeId::new(3).unwrap();
    let ack_id = StructuralTypeId::new(4).unwrap();
    let base_types = || {
        let mut builder = terminal_psi::TerminalIdentityTableBuilder::default();
        let types = vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: elem_id,
                identity: builder.intern("u64"),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::PrimitiveScalar(u64_ty),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: frame5_id,
                identity: builder.intern("[u64; 5]"),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_id,
                    length: ArrayExtent::Literal(5),
                },
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: frame6_id,
                identity: builder.intern("[u64; 6]"),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::FixedArray {
                    element: elem_id,
                    length: ArrayExtent::Literal(6),
                },
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                id: ack_id,
                identity: builder.intern("InterruptAcknowledgement"),
                quotient_carrier: None,
                owns_linear_claim: true,
                multiplicity: StructuralMultiplicity::Linear,
                no_code_affine_cleanup: false,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::Opaque,
            },
        ];
        let machine_control = builder.intern("MachineControl");
        let interrupt_control = builder.intern("InterruptControl");
        (types, builder.build(), machine_control, interrupt_control)
    };

    let build_module = |entry: AssemblyHardwareEntry,
                        frame_ty: Option<StructuralTypeId>,
                        with_ack: bool,
                        syscall_scalars: bool| {
        let mut body = machine(
            1,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(0),
            },
        );
        body.contract.result = TerminalMachineResult::Unit;
        body.assembly_target_requirement = RegisterTargetApplicability::X86_64;
        body.blocks[0].operations.clear();
        let mut operands = Vec::new();
        if syscall_scalars {
            for raw in 1..=3 {
                body.contract.parameters.push(ValueDeclaration {
                    id: ValueId::new(raw).unwrap(),
                    scalar_type: u64_ty,
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                });
                body.contract
                    .parameter_order
                    .push(BoundaryParameterKind::Scalar);
            }
            operands.push(ValueId::new(1).unwrap());
            operands.push(ValueId::new(2).unwrap());
        } else {
            for raw in 1..=5 {
                let id = ValueId::new(raw).unwrap();
                body.blocks[0].operations.push(Operation::unsuspended(
                    OperationId::new(raw).unwrap(),
                    OperationResult::Scalar(ValueDeclaration {
                        id,
                        scalar_type: u64_ty,
                        qualifications: Default::default(),
                        secrecy: Default::default(),
                    }),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(u128::from(raw)),
                    },
                ));
                operands.push(id);
            }
        }
        let mut pos = 0u32;
        if let Some(ty) = frame_ty {
            let place = PlaceId::new(1).unwrap();
            body.contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: pos,
                    structural_type: ty,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            body.structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: pos },
            });
            body.contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
            pos += 1;
        }
        if with_ack {
            let place = PlaceId::new(2).unwrap();
            body.contract
                .structural_parameters
                .push(StructuralParameterDeclaration {
                    place,
                    position: pos,
                    structural_type: ack_id,
                    multiplicity: StructuralMultiplicity::Linear,
                    access: StructuralAccess::Owned,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                });
            body.structural_places.push(StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: pos },
            });
            body.contract
                .parameter_order
                .push(BoundaryParameterKind::Structural);
        }
        body.blocks[0].terminator = Terminator::PrivilegeExit {
            edge: EdgeId::new(1).unwrap(),
            machine_control: ServiceId::new(1).unwrap(),
            interrupt_control: ServiceId::new(2).unwrap(),
            kind: if entry == AssemblyHardwareEntry::Syscall {
                PrivilegeExitKind::SystemReturn
            } else {
                PrivilegeExitKind::InterruptReturn
            },
            operands,
            restored_registers: None,
        };
        body.blocks[0].assembly_exit = Some(AssemblyExitConstraint::HardwareEntryExit(entry));
        let mut module = TerminalModule::for_entry(body.id);
        let (types, identities, machine_control, interrupt_control) = base_types();
        module.types.structural_types = types;
        module.identities = identities;
        module.interfaces.services = vec![
            terminal_psi::ServiceDeclaration {
                id: ServiceId::new(1).unwrap(),
                identity: machine_control,
                parents: Vec::new(),
            },
            terminal_psi::ServiceDeclaration {
                id: ServiceId::new(2).unwrap(),
                identity: interrupt_control,
                parents: Vec::new(),
            },
        ];
        module.machines.push(body);
        module
    };

    for (entry, frame_ty, with_ack, syscall_scalars) in [
        (
            AssemblyHardwareEntry::IdtNoErrorCode,
            Some(frame5_id),
            true,
            false,
        ),
        (
            AssemblyHardwareEntry::IdtErrorCode,
            Some(frame6_id),
            false,
            false,
        ),
        (AssemblyHardwareEntry::Syscall, None, false, true),
    ] {
        let module = build_module(entry, frame_ty, with_ack, syscall_scalars);
        let reach = scope(module.clone(), "linux_x86_64").unwrap();
        assert_eq!(
            reach.assembly_hardware_entries,
            vec![target_bound_program::AssemblyHardwareEntryPlan {
                machine: machine_id(1),
                entry,
            }]
        );
        // Negative twin: ARM64 must reject every x86-64 exact-control hardware entry.
        assert!(scope(module, "linux_arm64").is_err());
    }

    // Negative twin: 6-qword IDT arrival with a 5-qword frame rejects.
    let bad_frame = build_module(
        AssemblyHardwareEntry::IdtErrorCode,
        Some(frame5_id),
        false,
        false,
    );
    assert!(
        assembly_returns::bind_hardware_entry(
            target::TargetProfile::from_canonical_target_name("linux_x86_64").unwrap(),
            &bad_frame,
            &bad_frame.machines[0],
        )
        .is_err()
    );
}

#[test]
fn sequence_bounds_read_only_selected_constructors() {
    let mut module = TerminalModule::for_entry(machine_id(1));
    module.machines = vec![machine(
        2,
        OperationKind::EstablishStructuralArray { elements: vec![] },
    )];
    // The fixture has a scalar result, so including this machine must reject it.
    assert_eq!(
        closed_owned_sequence_bounds(&module, |id| id == machine_id(1)),
        Ok(vec![])
    );
    assert_eq!(
        closed_owned_sequence_bounds(&module, |_| true),
        Err("sequence construction has no structural result")
    );
}

#[test]
fn selected_scope_omits_dormant_scalar_work_and_retains_calls_from_all_blocks() {
    assert_eq!(
        scope(graph(), "macos_arm64").unwrap().emitted.machines(),
        &[machine_id(1)]
    );
    let mut called = graph();
    called.machines[0].blocks[0].operations[0].kind = call(2);
    assert_eq!(
        scope(called, "macos_arm64").unwrap().emitted.machines(),
        &[machine_id(1), machine_id(2), machine_id(3)]
    );
    let mut blocks = graph();
    let mut block = blocks.machines[0].blocks[0].clone();
    block.id = BlockId::new(2).unwrap();
    block.operations[0].id = OperationId::new(2).unwrap();
    block.operations[0].result = OperationResult::Scalar(ValueDeclaration {
        id: ValueId::new(2).unwrap(),
        scalar_type: scalar_type(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    });
    block.operations[0].kind = call(2);
    block.terminator = Terminator::Return {
        edge: EdgeId::new(2).unwrap(),
        value: ValueId::new(2).unwrap(),
        cleanup_actions: Vec::new().into(),
    };
    blocks.machines[0].blocks.push(block);
    assert_eq!(
        scope(blocks, "macos_arm64").unwrap().emitted.machines(),
        &[machine_id(1), machine_id(2), machine_id(3)]
    );
}

#[test]
fn boundary_demands_require_one_owner_across_reached_and_dormant_machines() {
    let mut module = graph();
    let operation = OperationId::new(77).unwrap();
    let mut identities = module.identities.clone().into_builder();
    let identity = identities.intern("Fixture::effect");
    module.identities = identities.build();
    let demand = terminal_psi::TerminalBoundaryApplicationDemand::new(
        operation,
        terminal_psi::BoundaryOperatorRequirement::new(
            terminal_psi::NominalDeclarationIdentity::new(identity),
            "effect".into(),
            None,
        )
        .unwrap(),
        terminal_psi::BoundaryApplication::Empty,
    );
    module
        .interfaces
        .boundary_application_demands
        .push(demand.clone());
    let reached = [machine_id(1)];
    assert_eq!(
        module.boundary_application_demands_for_machines(&reached),
        Err("Terminal boundary demand has no operation owner"),
    );
    module.machines[1].blocks[0].operations[0].id = operation;
    assert_eq!(
        module
            .boundary_application_demands_for_machines(&reached)
            .unwrap(),
        [],
    );
    module.machines[0].blocks[0].operations[0].id = operation;
    assert_eq!(
        module.boundary_application_demands_for_machines(&reached),
        Err("Terminal boundary demand has no unique operation owner"),
    );
    module.machines[1].blocks[0].operations[0].id = OperationId::new(2).unwrap();
    assert_eq!(
        module
            .boundary_application_demands_for_machines(&reached)
            .unwrap(),
        [demand],
    );
}

#[test]
fn emission_records_a_callback_only_when_its_registrar_runs() {
    use calling_conventions::{
        CallSignature, CallingPolicy, evaluate_ordinary_boundary_entry_plan,
    };
    use terminal_psi::{
        CheckedMachineDeclaration, NominalDeclarationIdentity, TerminalCallbackApplication,
    };

    let mut module = graph();
    let mut identities = module.identities.clone().into_builder();
    let name = identities.intern("Fixture::register");
    let callback = identities.intern("Fixture::callback");
    let unit = identities.intern("()");
    module.identities = identities.build();
    let declaration = CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(callback),
        state: NominalDeclarationIdentity::new(callback),
        semantic_declaration: callback,
        parameter_types: Vec::new(),
        callable: callback,
        result_type: unit,
        contract: [9; 32],
        published_may_suspend: false,
        published_may_block: false,
        specialization: None,
    };
    let boundary = BoundaryMachineId::new(1).unwrap();
    module
        .interfaces
        .boundary_machines
        .push(terminal_psi::BoundaryMachineDeclaration {
            id: boundary,
            identity: name,
            owner: terminal_psi::NominalDeclarationIdentity::new(name),
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            kind: terminal_psi::BoundaryRequirementKind::Machine,
            completion: terminal_psi::BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            declaration: None,
            numeric_intrinsic: None,
            attachment: None,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Scalar(scalar_type().into()),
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
        });
    let inbound_boundary = BoundaryMachineId::new(2).unwrap();
    let mut inbound_requirement = module.interfaces.boundary_machines[0].clone();
    inbound_requirement.id = inbound_boundary;
    inbound_requirement.identity = callback;
    inbound_requirement.result = terminal_psi::BoundaryMachineResult::Unit;
    module
        .interfaces
        .boundary_machines
        .push(inbound_requirement);
    let registrar = OperationId::new(2).unwrap();
    let demand = terminal_psi::TerminalBoundaryApplicationDemand::new(
        registrar,
        terminal_psi::BoundaryOperatorRequirement::new(
            NominalDeclarationIdentity::new(name),
            "Fixture::register".into(),
            None,
        )
        .unwrap(),
        terminal_psi::BoundaryApplication::Empty,
    );
    module
        .interfaces
        .boundary_application_demands
        .push(demand.clone());
    module.machines[1].blocks[0].operations[0].id = registrar;
    module.machines[1].blocks[0].operations[0].kind = OperationKind::BoundaryCall {
        boundary,
        arguments: Vec::new().into(),
        structural_arguments: Vec::new().into(),
        completion_receipts: Vec::new().into(),
        requirement_obligations: Vec::new().into(),
    };
    module.machines[2].blocks[0].operations.clear();
    module.machines[2].blocks[0].terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(3).unwrap(),
        cleanup_actions: Vec::new().into(),
    };
    module.machines[2].contract.result = TerminalMachineResult::Unit;
    module.machines[2].contract.declaration = Some(declaration.clone());
    module
        .interfaces
        .callback_applications
        .push(TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: machine_id(2),
            registrar,
            static_machine_ordinal: 0,
            requirement: "Fixture::callback".into(),
            calling_owner_application: "Fixture".into(),
            boundary: Some(inbound_boundary),
            published_contract: declaration.contract,
            entry_admitted: true,
            body: declaration,
        });
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let artifact = std::sync::Arc::new(
        terminal_codec::CanonicalTerminalArtifact::from_parts(module, record, None).unwrap(),
    );
    let thunk = provider_correspondence::callbacks::TerminalCallbackThunkArtifact::for_application(
        artifact.clone(),
        0,
    )
    .unwrap();
    let identity =
        function_identity::MachineFunctionIdentity::callback_thunk(artifact.view().identity(), 0)
            .unwrap();
    let inbound = evaluate_ordinary_boundary_entry_plan(
        CallingPolicy::MicrosoftX64,
        &CallSignature {
            parameters: Vec::new(),
            result: None,
        },
    )
    .unwrap();
    let occurrences = [
        provider_correspondence::callbacks::TerminalCallbackOccurrenceProposal::new(
            0,
            0,
            registrar,
            identity,
            thunk,
            inbound.plan().clone(),
            Vec::new(),
        ),
    ];
    for (entry, reached) in [(machine_id(1), false), (machine_id(2), true)] {
        let scope = TargetReach::derive(ScopeInputs {
            profile: target::TargetProfile::from_canonical_target_name("windows_x86_64").unwrap(),
            artifact: artifact.view(),
            entry,
            adapters: &[],
            callbacks: &occurrences,
            extra_roots: &[],
            cohort_exits: &[],
        })
        .unwrap();
        let expected = if reached {
            std::slice::from_ref(&demand)
        } else {
            &[]
        };
        let demands = artifact
            .semantic_module()
            .boundary_application_demands_for_machines(scope.emitted.machines())
            .unwrap();
        assert_eq!(demands, expected);
        assert_eq!(scope.emitted.contains_machine(machine_id(3)), reached);
        assert_eq!(scope.emitted.callbacks().len(), usize::from(reached));
        if reached {
            assert_eq!(scope.emitted.callbacks()[0].application_index, 0);
            assert_eq!(scope.emitted.callbacks()[0].terminal_operation, registrar);
        }
    }
}

#[test]
fn target_context_does_not_select_source_bodies() {
    let module = graph();
    assert_eq!(
        scope(module.clone(), "macos_arm64")
            .unwrap()
            .emitted
            .machines(),
        scope(module, "windows_x86_64").unwrap().emitted.machines()
    );
}

#[test]
fn wasm_target_admits_portable_operations_and_rejects_asm_and_hardware_privileges() {
    for target in ["wasm32_wasi", "wasm64_wasi"] {
        assert!(scope(graph(), target).is_ok(), "portable graph on {target}");
    }

    // Inline assembly return / exit is rejected on Wasm targets.
    let mut with_asm_exit = TerminalModule::for_entry(machine_id(1));
    let mut asm_body = machine(
        1,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(42),
        },
    );
    let OperationResult::Scalar(result) = &mut asm_body.blocks[0].operations[0].result else {
        unreachable!()
    };
    result.scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
    let view = terminal_psi::AsmRegisterView::from_scratch_slot(0).unwrap();
    asm_body.contract.result = TerminalMachineResult::Scalar(*result);
    asm_body.assembly_target_requirement = view.target();
    asm_body.blocks[0].assembly_exit =
        Some(terminal_psi::AssemblyExitConstraint::ScalarReturn(view));
    with_asm_exit.machines.push(asm_body);
    let err = scope(with_asm_exit, "wasm32_wasi")
        .err()
        .expect("asm exit must be rejected on wasm32_wasi")
        .to_string();
    assert!(!err.is_empty());

    // Advisory CPU hints and CPU feature probes without a hardware service are
    // admitted on WebAssembly targets (lowering to no-ops or constant `false`).
    let bool_ty = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let bytes_ty_id = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
    let prefetch_place = semantic_vocabulary::PlaceId::new(1).unwrap();
    let mut hint_identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let bytes_ty_name = hint_identities.intern("@[u8]");
    let hint_identities = hint_identities.build();
    for (op_result, kind, needs_byte_place) in [
        (
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::CpuPause,
            },
            false,
        ),
        (
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::CpuNop,
            },
            false,
        ),
        (
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::PrefetchRead {
                    source: prefetch_place,
                    streaming: false,
                },
            },
            true,
        ),
        (
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: None,
                event: terminal_psi::RegisterAccessEvent::PrefetchRead {
                    source: prefetch_place,
                    streaming: true,
                },
            },
            true,
        ),
        (
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(2).unwrap(),
                scalar_type: bool_ty,
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::CpuSupports {
                feature: target::CpuFeature::X86_64(target::X86TargetFeature::Avx2),
            },
            false,
        ),
        (
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(2).unwrap(),
                scalar_type: bool_ty,
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::CpuSupports {
                feature: target::CpuFeature::Aarch64(target::Aarch64TargetFeature::Neon),
            },
            false,
        ),
    ] {
        let mut module = TerminalModule::for_entry(machine_id(1));
        let mut body = machine(
            1,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(0x10),
            },
        );
        if needs_byte_place {
            module.identities = hint_identities.clone();
            module
                .types
                .structural_types
                .push(terminal_psi::StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    id: bytes_ty_id,
                    identity: bytes_ty_name,
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: false,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    shape: terminal_psi::StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        },
                    ),
                });
            body.contract.structural_parameters.push(
                terminal_psi::StructuralParameterDeclaration {
                    place: prefetch_place,
                    position: 0,
                    structural_type: bytes_ty_id,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                },
            );
            body.contract
                .parameter_order
                .push(terminal_psi::BoundaryParameterKind::Structural);
            body.structural_places
                .push(terminal_psi::StructuralPlaceDeclaration {
                    id: prefetch_place,
                    kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
                });
        }
        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let OperationResult::Scalar(first) = &mut body.blocks[0].operations[0].result else {
            unreachable!()
        };
        first.scalar_type = u32_ty;
        body.contract.result = TerminalMachineResult::Scalar(*first);
        body.blocks[0].operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            op_result,
            kind,
        ));
        module.machines.push(body);
        for target in ["wasm32_wasi", "wasm32_freestanding"] {
            assert!(
                scope(module.clone(), target).is_ok(),
                "advisory hint / feature probe should be admitted on {target}"
            );
        }
    }

    // Defense-in-depth: any register access carrying a hardware service fails closed on Wasm.
    let service = semantic_vocabulary::ServiceId::new(1).unwrap();
    assert!(!wasm_allows_register_access(
        Some(service),
        &terminal_psi::RegisterAccessEvent::CpuPause,
    ));
    assert!(!wasm_allows_register_access(
        None,
        &terminal_psi::RegisterAccessEvent::ProcessorHalt,
    ));

    // Hardware / privileged operations (port write, MSR read, halt) pass on x86-64
    // and are rejected on WebAssembly targets.
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let machine_control = identities.intern("MachineControl");
    let identities = identities.build();
    for (op_result, kind) in [
        (
            OperationResult::Unit,
            OperationKind::PortWrite {
                service,
                port: 0x3f8,
                value: 0x41,
            },
        ),
        (
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(2).unwrap(),
                scalar_type: scalar_type(),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::RegisterAccess {
                service: Some(service),
                event: terminal_psi::RegisterAccessEvent::ModelSpecificRead {
                    index: ValueId::new(1).unwrap(),
                },
            },
        ),
        (
            OperationResult::Unit,
            OperationKind::RegisterAccess {
                service: Some(service),
                event: terminal_psi::RegisterAccessEvent::ProcessorHalt,
            },
        ),
    ] {
        let mut module = TerminalModule::for_entry(machine_id(1));
        module.identities = identities.clone();
        module.interfaces.services = vec![terminal_psi::ServiceDeclaration {
            id: service,
            identity: machine_control,
            parents: Vec::new(),
        }];
        let mut body = machine(
            1,
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(0x10),
            },
        );
        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let OperationResult::Scalar(first) = &mut body.blocks[0].operations[0].result else {
            unreachable!()
        };
        first.scalar_type = u32_ty;
        body.contract.result = TerminalMachineResult::Scalar(*first);
        body.blocks[0].operations.push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            op_result,
            kind,
        ));
        module.machines.push(body);
        assert!(
            scope(module.clone(), "linux_x86_64").is_ok(),
            "hardware op should be admitted on linux_x86_64"
        );
        let err = scope(module, "wasm32_wasi")
            .err()
            .expect("hardware operation must be rejected on Wasm")
            .to_string();
        assert!(err.contains("WebAssembly"), "{err}");
    }
}

#[test]
fn an_additional_entry_cannot_acquire_a_private_calling_convention() {
    let mut module = graph();
    module.machines[0].blocks[0].operations[0].kind = call(2);
    for target in ["linux_arm64", "windows_x86_64"] {
        assert_eq!(
            scope(module.clone(), target).unwrap().direct_only,
            [machine_id(2), machine_id(3)]
        );
        assert_eq!(
            scope_with_roots(module.clone(), target, &[machine_id(2)])
                .unwrap()
                .direct_only,
            [machine_id(3)]
        );
    }
}

#[test]
fn address_use_overrides_a_direct_call_even_after_visiting_the_callee() {
    let mut module = graph();
    module.machines[0].blocks[0].operations[0].kind = call(2);
    module.machines[1].blocks[0].operations[0].kind = call(3);
    module.machines[2].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(ValueDeclaration {
                id: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Integer(IntegerType::address(64).unwrap()),
                qualifications: Default::default(),
                secrecy: Default::default(),
            }),
            OperationKind::MachineAddress {
                machine: machine_id(2),
            },
        ));
    for target in ["linux_arm64", "windows_x86_64"] {
        let reached = scope(module.clone(), target).unwrap();
        assert_eq!(reached.direct_only, [machine_id(3)]);
    }
}

#[test]
fn scope_and_binding_preserve_machine_order_and_first_refusal() {
    let run = |workers| {
        target_bound_program::worker_budget::ExecutionBudget::with_workers(workers)
            .unwrap()
            .run(|| {
                let mut module = graph();
                module
                    .machines
                    .extend((4..=20).map(|id| machine(id, call(2))));
                let roots = (4..=20).map(machine_id).collect::<Vec<_>>();
                let reach = scope_with_roots(module.clone(), "linux_arm64", &roots).unwrap();
                let record =
                    terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
                let artifact = terminal_codec::CanonicalTerminalArtifact::from_parts(
                    module.clone(),
                    record,
                    None,
                )
                .unwrap();
                let bind = |target_name: &'static str, parent| {
                    target_bound_program::TargetBoundReach::bind(
                        artifact.view(),
                        psi_target_layouts::terminal_target_context(artifact.view(), target_name),
                        target::TargetProfile::from_canonical_target_name(target_name).unwrap(),
                        machine_id(1),
                        reach.emitted.clone(),
                        Vec::new(),
                        &[],
                        parent,
                    )
                };
                let bound = bind("linux_arm64", None).unwrap();
                let error = bind("linux_x86_64", Some(&bound)).unwrap_err();
                assert_eq!(
                    error,
                    "callable layouts belong to another canonical artifact or target"
                );
                for body in &mut module.machines[15..] {
                    body.assembly_target_requirement =
                        terminal_psi::RegisterTargetApplicability::X86_64;
                }
                let refusal = scope_with_roots(module, "linux_arm64", &roots)
                    .err()
                    .unwrap()
                    .to_string();
                (reach.emitted, reach.direct_only, bound, error, refusal)
            })
    };
    assert_eq!(run(1), run(16));
    let mut module = graph();
    module
        .machines
        .extend((4..=20).map(|id| machine(id, call(2))));
    let roots = (4..=20).map(machine_id).collect::<Vec<_>>();
    let record = terminal_codec::build_identity_optimization_execution_record(&module).unwrap();
    let expected_scope = scope_with_roots(module.clone(), "linux_arm64", &roots).unwrap();
    let mut slab_module = module;
    slab_module.pack_wave_bodies();
    assert!(!slab_module.wave_bodies.is_empty());
    let slab_artifact =
        terminal_codec::CanonicalTerminalArtifact::from_parts(slab_module, record, None).unwrap();
    let targets = psi_target_layouts::terminal_target_context(slab_artifact.view(), "linux_arm64");
    let entry = targets
        .entry(
            slab_artifact.view().identity(),
            slab_artifact.semantic_module(),
            slab_artifact.semantic_module().entry.unwrap(),
        )
        .unwrap();
    let slab_scope = TargetReach::derive(ScopeInputs {
        profile: target::TargetProfile::from_canonical_target_name("linux_arm64").unwrap(),
        artifact: slab_artifact.view(),
        entry,
        adapters: &[],
        callbacks: &[],
        extra_roots: &roots,
        cohort_exits: &[],
    })
    .unwrap();
    assert_eq!(slab_scope.emitted, expected_scope.emitted);
    assert_eq!(slab_scope.direct_only, expected_scope.direct_only);
}

#[test]
fn dead_foreign_cpu_supports_arm_prunes_mismatched_assembly_body() {
    use semantic_vocabulary::BooleanWidth;
    use terminal_psi::{RegisterTargetApplicability, SuccessorEdge};

    let bool_ty = ScalarType::BooleanBits(BooleanWidth::BYTE);
    let cond = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: bool_ty,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let result_true = ValueDeclaration {
        id: ValueId::new(2).unwrap(),
        scalar_type: scalar_type(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let result_false = ValueDeclaration {
        id: ValueId::new(3).unwrap(),
        scalar_type: scalar_type(),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let b1 = BlockId::new(1).unwrap();
    let b2 = BlockId::new(2).unwrap();
    let b3 = BlockId::new(3).unwrap();

    let mut dispatcher = machine(
        1,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(0),
        },
    );
    dispatcher.blocks = vec![
        Block {
            assembly_exit: None,
            id: b1,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(cond),
                OperationKind::CpuSupports {
                    feature: target::CpuFeature::X86_64(target::X86TargetFeature::AesNi),
                },
            )]
            .into(),
            terminator: Terminator::Conditional {
                condition: cond.id,
                when_true: SuccessorEdge {
                    edge: EdgeId::new(1).unwrap(),
                    target: b2,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
                when_false: SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: b3,
                    arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
            },
        },
        Block {
            assembly_exit: None,
            id: b2,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(result_true),
                call(2),
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(3).unwrap(),
                value: result_true.id,
                cleanup_actions: Vec::new().into(),
            },
        },
        Block {
            assembly_exit: None,
            id: b3,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(result_false),
                call(3),
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(4).unwrap(),
                value: result_false.id,
                cleanup_actions: Vec::new().into(),
            },
        },
    ]
    .into();

    let mut x86_body = machine(
        2,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(11),
        },
    );
    x86_body.assembly_target_requirement = RegisterTargetApplicability::X86_64;

    let portable_body = machine(
        3,
        OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(22),
        },
    );

    let mut module = TerminalModule::for_entry(machine_id(1));
    module.machines = vec![dispatcher, x86_body, portable_body];

    // On ARM64, the x86_64 `CpuSupports` query is statically false so the
    // x86-only assembly callee is pruned instead of failing target admission.
    let arm_reach = scope(module.clone(), "linux_arm64").unwrap();
    assert!(!arm_reach.emitted.contains_machine(machine_id(2)));
    assert!(arm_reach.emitted.contains_machine(machine_id(3)));

    // On x86-64, both arms remain live (runtime feature check).
    let x86_reach = scope(module.clone(), "linux_x86_64").unwrap();
    assert!(x86_reach.emitted.contains_machine(machine_id(2)));
    assert!(x86_reach.emitted.contains_machine(machine_id(3)));

    // Inverting the condition puts the x86-only callee in the statically-taken
    // arm on ARM64, which must still fail closed.
    let inv = ValueDeclaration {
        id: ValueId::new(4).unwrap(),
        scalar_type: bool_ty,
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Scalar(inv),
            OperationKind::BooleanNot { operand: cond.id },
        ));
    if let Terminator::Conditional { condition, .. } = &mut module.machines[0].blocks[0].terminator
    {
        *condition = inv.id;
    }
    let Err(NativeExecutionScopeError::TargetContext(reason)) = scope(module, "linux_arm64") else {
        panic!("inverted condition makes x86-64 assembly live on linux_arm64");
    };
    assert!(
        reason.contains("requires x86_64") && reason.contains("linux_arm64"),
        "{reason}"
    );
}
