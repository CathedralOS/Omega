// Retained-row projection and custody-audit tests for instruction metadata, static interrupts, terminators, function storage contracts, and calls.

use super::*;

#[test]
fn retained_instruction_metadata_projects_without_a_node_and_rejects_changed_custody() {
    let integer = u64_type();
    let plan = plan(
        TerminalIdentityTableBuilder::default(),
        Vec::new(),
        function_with_body(
            Vec::new(),
            vec![entry(
                1,
                vec![
                    AbstractOperation::IntegerConstant {
                        observed: None,
                        psi_operation: op(1),
                        result: val(1),
                        scalar_type: ScalarType::Integer(integer),
                        value: IntegerValue::Unsigned(7),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        ),
    );
    let target = target_plan(
        &plan,
        vec![block(
            1,
            vec![TargetUnitOperation::IntegerConstant {
                psi_operation: op(1),
                result: val(1),
                scalar_type: integer,
                value: IntegerValue::Unsigned(7),
            }],
            return_unit(1),
        )],
    );
    let unit = reconstruct_psi_optimization_unit_seed(&plan, WorkScheduleIdentity::new(1).unwrap())
        .unwrap();
    let node = &unit.functions[0].blocks[0].metadata[0];
    let instruction = &target.functions[0].graph.blocks[0].operations[0];
    let source = instruction.source.as_ref().unwrap();
    let geometry =
        crate::preparation::native_geometry::NativeGeometry::new(&plan.structural_types, HOST())
            .unwrap();
    let projected = crate::preparation::legalization::source::scalar_graph::instruction::project(
        unit.functions[0].machine,
        &unit.accepted_obligation_facts,
        fixture_types(),
        &target,
        &geometry,
        instruction,
    )
    .unwrap();
    assert_eq!(projected.operation, op(1));
    assert_eq!(projected.result.as_ref().unwrap().value, val(1));
    assert_eq!(
        projected.result.as_ref().unwrap().definition_site,
        node.definitions[0].site
    );
    assert_eq!(projected.work.as_ref(), node.work.as_slice());
    assert_eq!(projected.effect, node.effect);
    assert_eq!(projected.ownership.as_ref(), node.ownership.as_slice());
    fn mutate_arc<T: Clone>(slice: &mut std::sync::Arc<[T]>, f: impl FnOnce(&mut Vec<T>)) {
        let mut owned = slice.to_vec();
        f(&mut owned);
        *slice = owned.into();
    }

    // Exercise nonempty records independently of this constant's empty custody.
    // Projection transports annotations; it does not issue the claims they name.
    let mut carrying = source.clone();
    mutate_arc(&mut carrying.metadata.work, |work| {
        work.push(optimization_unit::WorkSettlement {
            site: op(1).into(),
            units: 9,
        });
    });
    carrying.metadata.effect = optimization_unit::EffectLink {
        input: 3,
        output: 4,
    };
    mutate_arc(&mut carrying.metadata.ownership, |ownership| {
        ownership.push(optimization_unit::OwnershipEvent::ClaimTransfer(vec![
            semantic_vocabulary::ClaimId::new(7).unwrap(),
        ]));
    });
    let carried =
        crate::preparation::legalization::source::scalar_graph::instruction::with_metadata(
            &carrying,
            projected.kind.clone(),
            fixture_types(),
        )
        .unwrap();
    assert_eq!(carried.work.as_ref(), carrying.metadata.work.as_ref());
    assert_eq!(carried.effect, carrying.metadata.effect);
    assert_eq!(
        carried.ownership.as_ref(),
        carrying.metadata.ownership.as_ref()
    );
    let audit = |instruction: &target_operations::TargetInstruction| {
        let mut candidate = target.clone();
        candidate.functions[0].graph.blocks[0].operations[0] = instruction.clone();
        crate::preparation::legalization::audit_target_operation_plan(
            &candidate,
            &plan,
            &unit,
            fixture_types(),
        )
    };
    audit(instruction).expect("exact instruction metadata");
    let mut missing = instruction.clone();
    missing.source = None;
    let failure = crate::preparation::legalization::source::scalar_graph::instruction::project(
        unit.functions[0].machine,
        &unit.accepted_obligation_facts,
        fixture_types(),
        &target,
        &geometry,
        &missing,
    )
    .expect_err("the old body cannot reconstruct missing target metadata");
    assert!(matches!(
        failure,
        crate::preparation::LegalizationError::InstructionMetadata {
            reason: "ordinary target instruction has no retained source metadata",
            ..
        }
    ));
    let mut annotated_cleanup = target.functions[0].graph.blocks[0].clone();
    let mut operations = annotated_cleanup.operations.into_vec();
    operations.push(target_operations::TargetInstruction {
        source: Some(source.clone()),
        kind: TargetUnitOperation::CleanupCall {
            owner: target_operations::CallSiteOwner::CleanupAction {
                edge: edge(1),
                action_ordinal: 0,
            },
            callee: machine(),
            call_plan: target.functions[0].graph.call_plan.clone(),
            arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: Vec::new().into(),
        },
    });
    annotated_cleanup.operations = operations.into_boxed_slice();
    let failure = crate::preparation::legalization::control::project(
        machine(),
        &annotated_cleanup,
        &[],
        &[],
        fixture_types(),
    )
    .expect_err("cleanup keeps its cleanup owner, not an authored instruction identity");
    assert!(matches!(
        failure,
        crate::preparation::LegalizationError::InstructionMetadata {
            reason: "compiler cleanup call carries authored instruction metadata",
            ..
        }
    ));
    for mutation in 0..10 {
        let mut changed = instruction.clone();
        if mutation == 0 {
            changed.source = None;
        } else {
            let source = changed.source.as_mut().unwrap();
            match mutation {
                1 => source.operation = op(99),
                2 => source.result = None,
                3 => source.result.as_mut().unwrap().value = val(99),
                4 => {
                    source.result.as_mut().unwrap().scalar_type =
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                }
                5 => {
                    source.result.as_mut().unwrap().site =
                        optimization_unit::ValueDefinitionSite::Node {
                            block: block_id(2),
                            node: 0,
                        }
                }
                6 => mutate_arc(&mut source.metadata.work, |work| {
                    work.push(optimization_unit::WorkSettlement {
                        site: op(99).into(),
                        units: 1,
                    });
                }),
                7 => source.metadata.effect.input = source.metadata.effect.input.saturating_add(1),
                8 => {
                    source.metadata.effect.output = source.metadata.effect.output.saturating_add(1)
                }
                _ => mutate_arc(&mut source.metadata.ownership, |ownership| {
                    ownership.push(optimization_unit::OwnershipEvent::ClaimTransfer(vec![
                        semantic_vocabulary::ClaimId::new(99).unwrap(),
                    ]));
                }),
            }
        }
        assert!(
            audit(&changed).is_err(),
            "forged instruction metadata {mutation}"
        );
    }
}

#[test]
fn retained_interrupt_geometry_does_not_authorize_an_unassociated_helper() {
    let integer = u64_type();
    let plan = plan(
        TerminalIdentityTableBuilder::default(),
        Vec::new(),
        function_with_body(
            Vec::new(),
            vec![entry(
                1,
                vec![
                    AbstractOperation::IntegerConstant {
                        observed: None,
                        psi_operation: op(1),
                        result: val(1),
                        scalar_type: ScalarType::Integer(integer),
                        value: IntegerValue::Unsigned(7),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            )],
        ),
    );
    let mut target = target_plan(
        &plan,
        vec![block(
            1,
            vec![TargetUnitOperation::IntegerConstant {
                psi_operation: op(1),
                result: val(1),
                scalar_type: integer,
                value: IntegerValue::Unsigned(7),
            }],
            return_unit(1),
        )],
    );
    let unit = reconstruct_psi_optimization_unit_seed(&plan, WorkScheduleIdentity::new(1).unwrap())
        .unwrap();
    let module = TerminalModule::for_entry(plan.entry);
    let interrupts = provider_admission::AdmittedInstalledInterruptCohort::empty(plan.psi);
    let callable_invocations = crate::preparation::PreparedCallableInvocations::new(
        &unit,
        &crate::preparation::NativeCallableBindings::default(),
    )
    .unwrap();
    let evidence = crate::preparation::PreparationEvidence {
        optimization_unit: unit.identity,
        work_schedule: unit.work_schedule,
        accepted_obligation_facts: &[],
    };
    let origins = BoundaryOriginFacts {
        installation: None,
        target_context: None,
        module: &module,
    };
    let retained = crate::preparation::legalization::prepare_execution_plan(
        &target,
        evidence,
        origins,
        &callable_invocations,
        &interrupts,
        fixture_types(),
        optimization_core::OptimizationSelections::default().identity(),
        crate::test_support::standalone_budget(),
        false,
    )
    .unwrap();
    // The consuming route must seal the same plan, even though it discards
    // the original blocks before preparing the ABI rows.
    let helpers =
        provider_admission::installed_interrupt_helpers::PreparedInstalledInterruptHelpers::new(
            target.psi,
            &module,
            &interrupts,
        );
    let mut consumed = target.clone();
    let functions = std::mem::take(&mut consumed.functions);
    let projection = crate::preparation::Projection::new(
        &consumed,
        evidence,
        crate::preparation::ProjectionInputs {
            origins,
            installed_interrupts: &interrupts,
            helpers: &helpers,
            types: fixture_types(),
            eliminate_invariants: false,
        },
    )
    .unwrap();
    let geometry = crate::preparation::native_geometry::NativeGeometry::with_storage_inputs(
        &plan.structural_types,
        plan.structural_types.storage_inputs(),
        target.target,
    )
    .unwrap();
    let mut range = projection.range();
    for function in functions {
        let mut function = function;
        range.push(&geometry, &mut function, false).unwrap();
    }
    let (rosters, abis) = projection.finish(vec![range.output]).unwrap();
    let ranges = std::mem::take(&mut consumed.proved_value_ranges);
    let prepared = crate::preparation::seal_execution_plan(
        &consumed,
        ranges,
        evidence,
        rosters,
        &callable_invocations,
        abis,
        optimization_core::OptimizationSelections::default().identity(),
        crate::test_support::standalone_budget(),
    )
    .unwrap();
    // Both projection modes must publish the same rows, contents and receipt.
    assert_eq!(
        retained.target_operation_count(),
        prepared.target_operation_count()
    );
    let mut prepared = prepared;
    prepared.materialize_scalar_functions::<legalized_operations::function_ranges::SingleRange>();
    assert_eq!(retained, prepared);

    // The selector-free helper has a representable operand. Only separately
    // admitted installation authority may authorize it, not that geometry.
    {
        let mut blocks = target.functions[0].graph.blocks.to_vec();
        let mut operations = blocks[0].operations.to_vec();
        operations[0].kind = TargetUnitOperation::StaticInterrupt {
            psi_operation: op(1),
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            operation: language_core::static_interrupts::StaticInterruptOperation::FinishCompletion,
            token: terminal_psi::StructuralArgument {
                place: place(1),
                path: Vec::new().into(),
                access: StructuralAccess::Owned,
            },
            indices: Vec::new().into(),
            result_home: None,
        };
        blocks[0].operations = operations.into();
        target.functions[0].graph.blocks = blocks.into();
    }
    let geometry =
        crate::preparation::native_geometry::NativeGeometry::new(&plan.structural_types, HOST())
            .unwrap();
    crate::preparation::legalization::source::scalar_graph::instruction::project(
        machine(),
        &[],
        fixture_types(),
        &target,
        &geometry,
        &target.functions[0].graph.blocks[0].operations[0],
    )
    .unwrap();
    let error = crate::preparation::legalization::prepare_execution_plan(
        &target,
        evidence,
        origins,
        &callable_invocations,
        &interrupts,
        fixture_types(),
        optimization_core::OptimizationSelections::default().identity(),
        crate::test_support::standalone_budget(),
        false,
    )
    .expect_err("operand geometry cannot invent an admitted helper association");
    assert!(
        matches!(error, crate::preparation::LegalizationError::InstalledInterruptAssociation {
        operation: Some(operation), reason: "interrupt helper has no admitted installation association",
    } if operation == op(1)),
        "{error:?}"
    );
}

#[test]
fn retained_terminator_projects_without_a_body_and_audit_refuses_changed_evidence() {
    let plan = plan(
        TerminalIdentityTableBuilder::default(),
        Vec::new(),
        function_with_body(
            Vec::new(),
            vec![entry(
                1,
                vec![AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                }],
            )],
        ),
    );
    let mut target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    // The shared geometry fixture omits the scalar ABI and provenance because
    // its original callers audit aggregates only. This control audits a whole
    // scalar function, so supply its real Unit ABI and exact return edge.
    target.functions[0].scalar_abi = Some(target_operations::ScalarFunctionAbi {
        call_plan: target.functions[0].graph.call_plan.clone(),
        parameters: Vec::new(),
        result: None,
    });
    target.functions[0].provenance.edges = vec![edge(1)].into();
    let unit = reconstruct_psi_optimization_unit_seed(&plan, WorkScheduleIdentity::new(1).unwrap())
        .unwrap();
    let projected = crate::preparation::legalization::control::project(
        machine(),
        &target.functions[0].graph.blocks[0],
        &[],
        &[],
        fixture_types(),
    )
    .unwrap();
    let legalized_operations::LegalizedScalarTerminator::Return(returned) = projected else {
        panic!("ordinary Unit return");
    };
    assert_eq!(returned.edge, edge(1));
    assert_eq!(
        returned.work.as_ref(),
        unit.functions[0].blocks[0].metadata[0].work.as_slice()
    );
    crate::preparation::legalization::audit_target_operation_plan(
        &target,
        &plan,
        &unit,
        fixture_types(),
    )
    .expect("retained exit matches source");
    for mutation in 0..4 {
        let mut changed = target.clone();
        let mut blocks = changed.functions[0].graph.blocks.to_vec();
        let block = &mut blocks[0];
        match mutation {
            0 => block.terminator_metadata.work = std::sync::Arc::from([]),
            1 => block.terminator_metadata.effect.output += 1,
            2 => {
                let mut ownership = block.terminator_metadata.ownership.to_vec();
                ownership.push(optimization_unit::OwnershipEvent::ClaimTransfer(vec![
                    semantic_vocabulary::ClaimId::new(9).unwrap(),
                ]));
                block.terminator_metadata.ownership = ownership.into();
            }
            _ => block.terminator = return_unit(9),
        }
        changed.functions[0].graph.blocks = blocks.into();
        assert!(
            crate::preparation::legalization::audit_target_operation_plan(
                &changed,
                &plan,
                &unit,
                fixture_types()
            )
            .is_err(),
            "forged exit {mutation}"
        );
    }
}

#[test]
fn function_storage_contract_projects_without_source_and_audits_every_field() {
    let mut names = TerminalIdentityTableBuilder::default();
    let sum = sum_type(1, names.intern("Stored"), &mut names, &[]);
    let plan = plan(
        names,
        vec![sum],
        function_with_body(
            vec![parameter(ty(1))],
            vec![entry(
                1,
                vec![AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                }],
            )],
        ),
    );
    let target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    let function = &target.functions[0];
    let projected = crate::preparation::legalization::scalar_graph::structural_contract(function)
        .unwrap()
        .unwrap();
    assert_eq!(
        projected.parameters[0].semantic,
        plan.functions[0].structural_parameters[0]
    );
    assert_eq!(projected.parameters[0].target, function.graph.parameters[0]);
    let unit = reconstruct_psi_optimization_unit_seed(&plan, WorkScheduleIdentity::new(1).unwrap())
        .unwrap();
    let audit = |function: &TargetFunction| {
        let mut candidate = target.clone();
        candidate.functions[0] = function.clone();
        crate::preparation::legalization::audit_target_operation_plan(
            &candidate,
            &plan,
            &unit,
            fixture_types(),
        )
    };
    audit(function).expect("retained storage contract matches admitted input");
    for mutation in 0..8 {
        let mut changed = function.clone();
        if mutation == 0 {
            changed.structural_contract = None;
        } else {
            let contract = changed.structural_contract.as_mut().unwrap();
            match mutation {
                1 => contract.parameters = std::sync::Arc::from([]),
                2 => {
                    let mut parameters = contract.parameters.to_vec();
                    parameters[0].access = StructuralAccess::MutableBorrow;
                    contract.parameters = parameters.into();
                }
                3 => contract.places = std::sync::Arc::from([]),
                4 => {
                    let mut ceiling = contract.published_service_ceiling.to_vec();
                    ceiling.push(semantic_vocabulary::ServiceId::new(9).unwrap());
                    contract.published_service_ceiling = ceiling.into();
                }
                5 => {
                    contract.result = Some(terminal_psi::StructuralResultDeclaration {
                        place: place(99),
                        structural_type: ty(1),
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        reference_sources: Vec::new().into(),
                    })
                }
                6 => {
                    let mut places = contract.places.to_vec();
                    places[0].id = place(99);
                    contract.places = places.into();
                }
                _ => {
                    let mut claims = contract.entry_claims.to_vec();
                    claims.push(terminal_psi::EntryClaim {
                        claim: semantic_vocabulary::ClaimId::new(9).unwrap(),
                        input: place(1),
                        path: Vec::new().into(),
                    });
                    contract.entry_claims = claims.into();
                }
            }
        }
        assert!(
            audit(&changed).is_err(),
            "forged function storage contract {mutation}"
        );
    }
}

#[test]
fn selection_honors_the_stored_call_plan_without_recomputing_it() {
    use calling_conventions::{MachineRegister, ValueLocation};
    // The stored plan passes both u64 arguments in the opposite registers from
    // the plan `evaluate_call_plan` produces. Selection checks the arguments
    // against the stored plan and accepts it; it never recomputes the plan.
    // Comparing the stored plan with the callee's own plan is the independent
    // audit's job (`direct_calls` in legalization/target.rs).
    let policy = CallingPolicy::native_for_target(HOST());
    let shape = calling_conventions::ValueShape::for_integer(u64_type()).unwrap();
    let evaluated = calling_conventions::evaluate_call_plan(
        policy,
        &CallSignature {
            parameters: vec![shape, shape],
            result: None,
        },
    )
    .unwrap();
    let register = |register| calling_conventions::ValuePlacement {
        shape,
        locations: vec![ValueLocation::Register {
            register,
            value_byte_offset: 0,
            byte_size: shape.byte_size,
        }],
    };
    let mut stored = evaluated.clone();
    stored.parameters = vec![
        register(MachineRegister::X86Rsi),
        register(MachineRegister::X86Rdi),
    ];
    assert_ne!(
        stored, evaluated,
        "the stored plan is not the recomputed one"
    );
    let argument = |position: u32| target_operations::TargetUnitScalarCallArgument {
        parameter_index: position,
        source: TargetUnitScalarArgumentSource::IntegerImmediate {
            defining_operation: op(1),
            source_value: val(u64::from(position) + 1),
            scalar_type: u64_type(),
            value: IntegerValue::Unsigned(u128::from(position)),
        },
        placement: stored.parameters[position as usize].clone(),
    };
    let crossing = semantic_vocabulary::SuspensionCrossingId::new(3).unwrap();
    let row = TargetUnitOperation::Call {
        psi_operation: op(2),
        suspension_crossing: Some(crossing),
        origin: target_operations::NativeCallOrigin::Authored,
        target: target_operations::NativeCallTarget::Machine(MachineId::new(2).unwrap()),
        call_plan: stored.clone(),
        result: target_operations::TargetCallResult::Unit,
        scalar_arguments: vec![argument(0), argument(1)].into(),
        arguments: Vec::new().into(),
        access_bindings: Vec::new().into(),
        claim_transfers: Vec::new().into(),
        requirement_obligations: Vec::new().into(),
        crash_continuations: Vec::new().into(),
    };
    let legalized_operations::LegalizedScalarInstructionKind::Call(call) =
        crate::preparation::legalization::source::scalar_graph::instruction::call_instructions::project_call(
            machine(),
            &[],
            &row,
        )
        .unwrap()
    else {
        panic!("call");
    };
    assert_eq!(call.call_plan, stored);
    assert_eq!(call.suspension_crossing, Some(crossing));
    assert!(call.stored_plan_placements(policy).is_some());
    // An argument placed somewhere the stored plan does not put it is refused,
    // even where that placement is what a recomputed plan would choose.
    let mut moved = call.as_ref().clone();
    let mut moved_args = moved.arguments.to_vec();
    let legalized_operations::LegalizedScalarArgument::Scalar { placement, .. } =
        &mut moved_args[0]
    else {
        panic!("scalar argument");
    };
    *placement = evaluated.parameters[0].clone();
    moved.arguments = moved_args.into();
    assert!(moved.stored_plan_placements(policy).is_none());
    let mut missing = call.as_ref().clone();
    let mut missing_arguments = missing.arguments.to_vec();
    missing_arguments.pop();
    missing.arguments = missing_arguments.into();
    assert!(missing.stored_plan_placements(policy).is_none());
    let foreign = CallingPolicy::native_for_target(NativeTarget::linux_arm64());
    assert!(call.stored_plan_placements(foreign).is_none());
}

#[test]
fn cleanup_passes_its_owned_claim_to_the_selected_call() {
    let shape = calling_conventions::ValueShape::for_integer(u64_type()).unwrap();
    let call_plan = calling_conventions::evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![shape],
            result: None,
        },
    )
    .unwrap();
    let placement = call_plan.parameters[0].clone();
    let argument = target_operations::TargetStructuralArgument {
        derivation: target_vocabulary::StructuralArgumentDerivation::Owned,
        opened_referent: None,
        place: place(1),
        access: StructuralAccess::Owned,
        path: Vec::new().into(),
        root_structural_type: ty(1),
        structural_type: ty(1),
        shape,
        source_byte_offset: 0,
        fixed_array_length: None,
        element_stride: None,
        indices: Vec::new().into(),
        source: placement.clone().into(),
        destination: placement,
    };
    let transfer = terminal_psi::ClaimTransfer {
        claim: semantic_vocabulary::ClaimId::new(3).unwrap(),
        argument_index: 0,
        path: Vec::new().into(),
    };
    let owner = target_operations::CallSiteOwner::CleanupAction {
        edge: edge(1),
        action_ordinal: 0,
    };
    let cleanup = TargetUnitOperation::CleanupCall {
        owner,
        callee: machine(),
        call_plan,
        arguments: vec![argument].into(),
        claim_transfers: vec![transfer.clone()].into(),
        requirement_obligations: Vec::new().into(),
    };
    let block = block(1, vec![cleanup], return_unit(1));
    let exit = crate::preparation::legalization::control::project(
        machine(),
        &block,
        &[],
        &[],
        fixture_types(),
    )
    .unwrap();
    let mut calls = exit.cleanup_calls();
    let (actual_owner, call) = calls.next().expect("selected cleanup call");
    assert_eq!(*actual_owner, owner);
    assert_eq!(call.claim_transfers.as_ref(), [transfer]);
    assert!(calls.next().is_none());
}

#[test]
fn scalar_parameter_projection_uses_retained_abi_without_a_source_function() {
    let plan = plan(
        TerminalIdentityTableBuilder::default(),
        Vec::new(),
        function_with_body(
            Vec::new(),
            vec![entry(
                1,
                vec![AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                }],
            )],
        ),
    );
    let mut target = target_plan(&plan, vec![block(1, Vec::new(), return_unit(1))]);
    let scalar_type = ScalarType::Integer(u64_type());
    let call_plan = calling_conventions::evaluate_call_plan(
        CallingPolicy::native_for_target(HOST()),
        &CallSignature {
            parameters: vec![calling_conventions::ValueShape::for_integer(u64_type()).unwrap()],
            result: None,
        },
    )
    .unwrap();
    target.functions[0].graph.scalar_parameters = vec![target_operations::ScalarAbiValue {
        value: val(7),
        scalar_type,
        placement: call_plan.parameters[0].clone(),
    }]
    .into();
    let parameters = crate::preparation::legalization::source::scalar_graph::parameters(
        &target.functions[0],
        fixture_types(),
    )
    .unwrap();
    assert_eq!(parameters.len(), 1);
    assert_eq!(parameters[0].value, val(7));
    assert_eq!(parameters[0].scalar_type.as_checking(), scalar_type);
    assert_eq!(parameters[0].placement, call_plan.parameters[0]);
    assert_eq!(
        parameters[0].definition_site,
        optimization_unit::ValueDefinitionSite::FunctionParameter(0)
    );
}

// Exercise the origin handoff itself; full call ABI construction is covered by
// the kept returned-window program, not this deliberately minimal target row.
#[test]
fn retained_call_descriptor_origins_do_not_need_old_bodies_but_audit_does() {
    use target_operations::{
        TargetCallResult, TargetDescriptorOrigin, TargetStructuralResultContract,
    };
    let mut names = TerminalIdentityTableBuilder::default();
    let mut view = reference_type(1, names.intern("bytes"), ty(1));
    view.shape =
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        });
    let declaration = terminal_psi::StructuralResultDeclaration {
        place: place(3),
        structural_type: ty(1),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        reference_sources: Vec::new().into(),
    };
    let result = structural_result(place(2), ty(1));
    let callee = MachineId::new(2).unwrap();
    let caller = function_with_body(
        vec![parameter(ty(1))],
        vec![entry(
            1,
            vec![
                AbstractOperation::CallStructural {
                    opening: None,
                    psi_operation: op(1),
                    suspension_crossing: None,
                    callee: callee.into(),
                    arguments: Vec::new(),
                    structural_arguments: vec![terminal_psi::StructuralArgument {
                        place: place(1),
                        path: Vec::new().into(),
                        access: StructuralAccess::SharedBorrow,
                    }],
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                    result: abstract_operations::AbstractStructuralCallResult::Structural {
                        result: result.clone(),
                        selected_evidence: Vec::new(),
                    },
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    let mut plan = plan(names, vec![view], caller);
    let mut forwarded = function_with_body(
        vec![parameter(ty(1))],
        vec![entry(
            1,
            vec![AbstractOperation::ReturnStructural {
                psi_edge: edge(2),
                source: place(1),
                returned_claims: Vec::new(),
                trivial_affine_locals: Vec::new(),
                cleanup_actions: Vec::new(),
            }],
        )],
    );
    forwarded.machine = callee;
    forwarded.result = AbstractFunctionResult::Structural(declaration.clone());
    plan.functions.push(forwarded);
    let expected = vec![TargetDescriptorOrigin::Argument {
        source: terminal_psi::StructuralArgument {
            place: place(1),
            path: Vec::new().into(),
            access: StructuralAccess::SharedBorrow,
        },
        exact: true,
        indirect: false,
    }];
    let row = TargetUnitOperation::Call {
        psi_operation: op(1),
        suspension_crossing: None,
        origin: target_operations::NativeCallOrigin::Authored,
        target: target_operations::NativeCallTarget::Machine(callee),
        call_plan: calling_conventions::evaluate_call_plan(
            CallingPolicy::native_for_target(HOST()),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap(),
        result: TargetCallResult::Structural(std::sync::Arc::new(
            target_operations::TargetStructuralCallResult {
                result,
                callee_result: TargetStructuralResultContract::Machine(declaration),
                result_home: None,
                reference_results: Box::default(),
                descriptor_origins: expected.clone().into_boxed_slice(),
            },
        )),
        scalar_arguments: Vec::new().into(),
        arguments: Vec::new().into(),
        access_bindings: Vec::new().into(),
        claim_transfers: Vec::new().into(),
        requirement_obligations: Vec::new().into(),
        crash_continuations: Vec::new().into(),
    };
    let lowered =
        crate::preparation::legalization::source::scalar_graph::instruction::call_instructions::project_call(
            machine(),
            &[],
            &row,
        )
        .unwrap();
    let legalized_operations::LegalizedScalarInstructionKind::Call(lowered) = lowered else {
        panic!("legalized call")
    };
    assert_eq!(lowered.descriptor_origins.as_ref(), expected.as_slice());
}
