// Tests for AArch64 callee-saved float survival across calls and incremental recovery reanalysis.

use super::*;

#[test]
fn aarch64_float64_callee_saved_views_survive_call_upper_half_clobbers() {
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
        SelectedInstructionProvenance, SelectedOperand, SelectedTerminator, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{EdgeId, IeeeFloatFormat, MachineId, ScalarType, ValueId};
    use target::NativeTarget;
    use target_vocabulary::AbstractCallTarget;

    let target = NativeTarget::macos_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        target,
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let model = environment.physical().model();
    let d0 = model.view_named("d0").unwrap();
    let d8 = model.view_named("d8").unwrap();
    let copy_f64_key = environment.selected_keys().copy_float64.unwrap();
    let copy_f64_row = environment.constraint(copy_f64_key).unwrap();
    let ret_key = environment.selected_keys().return_float[0];
    let ret_row = environment.constraint(ret_key).unwrap();

    // Start from a valid CallUnit function and add v0 (d0) -> CopyFloat64 -> v1 (FLOAT64 live
    // across CallUnit) -> Return(v1 in d0).
    let mut selected = machine_effects::indirect_call_tests::selected_call(
        &environment,
        target,
        AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
    );
    let virtual_register_0 = VirtualRegisterId(0);
    let virtual_register_1 = VirtualRegisterId(1);
    let plan = Arc::make_mut(&mut selected.plan);
    let function = &mut plan.functions[0];
    let contracts = Arc::make_mut(&mut function.contracts);
    contracts.virtual_registers = vec![
        VirtualRegister {
            id: virtual_register_0,
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            class: d0.class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(d0.id),
        },
        VirtualRegister {
            id: virtual_register_1,
            scalar_type: ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
            class: d0.class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let block = &mut function.blocks[0];
    block.instructions.insert(
        0,
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::CopyFloat64,
            constraint: copy_f64_key,
            operands: (vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: virtual_register_0,
                    class: d0.class,
                    access: RegisterOperandAccess::Use,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: virtual_register_1,
                    class: d0.class,
                    access: RegisterOperandAccess::Def,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ])
            .into(),
            implicit_uses: (copy_f64_row.implicit_uses.as_slice()).into(),
            implicit_defs: (copy_f64_row.implicit_defs.as_slice()).into(),
            clobbers: (copy_f64_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
    );
    block.terminator = SelectedTerminator::Return {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: ret_key,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: virtual_register_1,
                class: d0.class,
                access: RegisterOperandAccess::Use,
                fixed_view: Some(d0.id),
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
            clobbers: (ret_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        psi_return_edge: EdgeId::new(1).unwrap(),
    };
    let liveness = analyze_liveness(&selected).unwrap();
    let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
    let legality = analyze_allocation_legality(
        &ranges,
        &availability,
        environment.identity(),
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
    )
    .expect("d8..d15 must remain legal across CallUnit clobbering v8.high..v15.high");
    let v1_fn = &legality.plan().functions[0];
    let v1_legality = &v1_fn.virtual_registers[1];
    // At the call point (point 3), caller-saved d0 is excluded while callee-saved d8 survives.
    let call_span = v1_fn
        .spans(v1_legality)
        .iter()
        .find(|span| span.start.0 <= 3 && 3 < span.end.0)
        .expect("v1 must be live across the call point");
    assert!(v1_fn.span_candidates(call_span).contains(&d8.id));
    assert!(!v1_fn.span_candidates(call_span).contains(&d0.id));
}

#[test]
fn reanalysis_refreshes_legality_after_an_allocator_policy_change() {
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use semantic_vocabulary::{CallableContractId, ValueId};
    use target::NativeTarget;
    use target_vocabulary::AbstractCallTarget;

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.allocation_constraint_keys();
    let availability = |policy| {
        materialize_allocator_availability(
            environment.identity(),
            target,
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &keys,
            policy,
        )
        .unwrap()
    };
    let all = availability(AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1);
    let mut selected = machine_effects::indirect_call_tests::selected_call(
        &environment,
        target,
        AbstractCallTarget::Callable {
            callee: ValueId::new(1).unwrap(),
            contract: CallableContractId::new(1).unwrap(),
        },
    );
    // The indirect target stays live across the fence before its fixed call operand.
    let plan = Arc::make_mut(&mut selected.plan);
    let block = &mut plan.functions[0].blocks[0];
    let fence_constraint = register_model::find_register_constraint(
        &environment.constraints().catalog().constraints,
        keys.atomic_fence.unwrap(),
    )
    .unwrap();
    block.instructions.insert(
        0,
        selected_instructions::SelectedInstruction {
            id: selected_instructions::SelectedInstructionId(2),
            kind: selected_instructions::SelectedInstructionKind::AtomicFence,
            constraint: fence_constraint.key,
            operands: Default::default(),
            implicit_uses: (fence_constraint.implicit_uses.as_slice()).into(),
            implicit_defs: (fence_constraint.implicit_defs.as_slice()).into(),
            clobbers: (fence_constraint.clobbers.as_slice()).into(),
            provenance: block.instructions[0].provenance.clone(),
        },
    );
    let liveness = analyze_liveness(&selected).unwrap();
    let ranges = analyze_live_ranges(&selected, &liveness).unwrap();
    let analyze = |availability: &ValidatedAllocatorAvailability| {
        analyze_allocation_legality(
            &ranges,
            availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &keys,
        )
    };
    let unrestricted = analyze(&all).unwrap();
    let first_fn = &unrestricted.plan().functions[0];
    let first_span = &first_fn.spans(&first_fn.virtual_registers[0])[0];
    let allowed = first_fn.span_candidates(first_span)[0];
    let restricted = availability(
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 {
            views: vec![allowed],
        },
    );
    let fresh = analyze(&restricted).unwrap();
    assert_ne!(unrestricted.plan().functions, fresh.plan().functions);
    let cache = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &unrestricted);
    let seal = |facts: UnsealedRecoveryFacts, availability: &ValidatedAllocatorAvailability| {
        facts.seal(
            &selected,
            &ranges,
            Some(&unrestricted),
            RecoverySealTarget {
                selected: &selected,
                availability,
                register_environment: environment.identity(),
                materialize_liveness: true,
            },
        )
    };
    let no_views = availability(
        AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views: Vec::new() },
    );
    let windows = baseline_target_register_environment(NativeTarget::windows_x64()).unwrap();
    assert!(matches!(
        cache.clone().seal(
            &selected,
            &ranges,
            Some(&unrestricted),
            RecoverySealTarget {
                selected: &selected,
                availability: &all,
                register_environment: windows.identity(),
                materialize_liveness: true,
            },
        ),
        Err(AllocationLegalityError::RootMismatch)
    ));
    assert!(matches!(
        cache.reanalyze_changed_functions(
            &selected,
            &selected,
            &all,
            environment.physical(),
            windows.reservations(),
        ),
        Err(RecoveryReanalysisError::Legality(
            AllocationLegalityError::RootMismatch
        ))
    ));
    assert!(matches!(
        analyze(&no_views),
        Err(AllocationLegalityError::NoCandidateViews { .. })
    ));
    assert!(matches!(
        cache.reanalyze_changed_functions(
            &selected,
            &selected,
            &no_views,
            environment.physical(),
            environment.reservations(),
        ),
        Err(RecoveryReanalysisError::Legality(
            AllocationLegalityError::NoCandidateViews { .. }
        ))
    ));
    let refreshed = cache
        .reanalyze_changed_functions(
            &selected,
            &selected,
            &restricted,
            environment.physical(),
            environment.reservations(),
        )
        .unwrap();
    assert!(Arc::ptr_eq(
        &cache.range_functions()[0],
        &refreshed.range_functions()[0]
    ));
    assert_eq!(seal(refreshed, &restricted).unwrap().2.plan(), fresh.plan());
    assert!(matches!(
        seal(cache, &restricted),
        Err(AllocationLegalityError::RootMismatch)
    ));
}

#[test]
fn reanalysis_tracks_added_and_removed_functions_and_seals_only_its_selection() {
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;
    use target_vocabulary::AbstractCallTarget;

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        target,
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();

    let first = machine_effects::indirect_call_tests::selected_call(
        &environment,
        target,
        AbstractCallTarget::Machine(MachineId::new(1).unwrap()),
    );
    let mut two = first.clone();
    let plan = Arc::make_mut(&mut two.plan);
    let mut helper = plan.functions[0].clone();
    helper.machine = MachineId::new(2).unwrap();
    plan.functions.push(helper);

    let analyze = |selected: &selected_instructions::SelectedProgram| {
        let liveness = analyze_liveness(selected).unwrap();
        let ranges = analyze_live_ranges(selected, &liveness).unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &keys,
        )
        .unwrap();
        (liveness, ranges, legality)
    };
    let (liveness, ranges, legality) = analyze(&first);
    let original = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
    let reanalyze = |facts: &UnsealedRecoveryFacts,
                     old: &selected_instructions::SelectedProgram,
                     new: &selected_instructions::SelectedProgram| {
        facts
            .reanalyze_changed_functions(
                old,
                new,
                &availability,
                environment.physical(),
                environment.reservations(),
            )
            .unwrap()
    };
    let seal = |facts: UnsealedRecoveryFacts, selected: &selected_instructions::SelectedProgram| {
        facts.seal(
            &first,
            &ranges,
            Some(&legality),
            RecoverySealTarget {
                selected,
                availability: &availability,
                register_environment: environment.identity(),
                materialize_liveness: true,
            },
        )
    };
    let grown = reanalyze(&original, &first, &two);
    assert!(matches!(
        seal(grown.clone(), &first),
        Err(AllocationLegalityError::RootMismatch)
    ));
    let recovered = seal(grown.clone(), &two).unwrap();
    let fresh = analyze(&two);
    assert_eq!(recovered.0.plan(), fresh.0.plan());
    assert_eq!(recovered.1.plan(), fresh.1.plan());
    assert_eq!(recovered.2.plan(), fresh.2.plan());

    let reduced = reanalyze(&grown, &two, &first);
    let recovered = seal(reduced, &first).unwrap();
    assert_eq!(recovered.0.plan(), liveness.plan());
    assert_eq!(recovered.1.plan(), ranges.plan());
    assert_eq!(recovered.2.plan(), legality.plan());
}

#[test]
fn rewritten_function_reanalysis_equals_a_fresh_analysis_and_carries_the_rest() {
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;
    use target_vocabulary::AbstractCallTarget;

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        target,
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let analyze = |selected: &selected_instructions::SelectedProgram| {
        let liveness = analyze_liveness(selected).unwrap();
        let ranges = analyze_live_ranges(selected, &liveness).unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &keys,
        )
        .unwrap();
        (liveness, ranges, legality)
    };

    // Two functions; the rewrite inserts a fence into the second only.
    let mut original = machine_effects::indirect_call_tests::selected_call(
        &environment,
        target,
        AbstractCallTarget::Machine(MachineId::new(1).unwrap()),
    );
    let plan = Arc::make_mut(&mut original.plan);
    let mut helper = plan.functions[0].clone();
    helper.machine = MachineId::new(2).unwrap();
    plan.functions.push(helper);
    let mut rewritten = original.clone();
    let plan = Arc::make_mut(&mut rewritten.plan);
    let fence_constraint = register_model::find_register_constraint(
        &environment.constraints().catalog().constraints,
        keys.atomic_fence.unwrap(),
    )
    .unwrap();
    let block = &mut plan.functions[1].blocks[0];
    block.instructions.insert(
        0,
        selected_instructions::SelectedInstruction {
            id: selected_instructions::SelectedInstructionId(2),
            kind: selected_instructions::SelectedInstructionKind::AtomicFence,
            constraint: fence_constraint.key,
            operands: Default::default(),
            implicit_uses: (fence_constraint.implicit_uses.as_slice()).into(),
            implicit_defs: (fence_constraint.implicit_defs.as_slice()).into(),
            clobbers: (fence_constraint.clobbers.as_slice()).into(),
            provenance: block.instructions[0].provenance.clone(),
        },
    );
    assert!(
        original
            .plan
            .functions
            .shares_function_storage(&rewritten.plan.functions, 0)
    );

    let (liveness, ranges, legality) = analyze(&original);
    let reanalyzed = reanalyze_rewritten_functions(
        &original,
        &liveness,
        &ranges,
        &legality,
        &rewritten,
        &availability,
        &environment,
    )
    .unwrap();
    let fresh = analyze(&rewritten);
    assert_eq!(reanalyzed.0, fresh.0);
    assert_eq!(reanalyzed.1, fresh.1);
    assert_eq!(reanalyzed.2, fresh.2);
    assert_ne!(
        reanalyzed.0.plan().functions[1],
        liveness.plan().functions[1]
    );
    assert!(Arc::ptr_eq(
        &reanalyzed.0.plan().functions[0],
        &liveness.plan().functions[0]
    ));
    assert!(Arc::ptr_eq(
        &reanalyzed.2.plan().functions[0],
        &legality.plan().functions[0]
    ));

    // Facts that do not describe `previous` are refused, not reused.
    assert!(matches!(
        reanalyze_rewritten_functions(
            &rewritten,
            &liveness,
            &ranges,
            &legality,
            &original,
            &availability,
            &environment,
        ),
        Err(RecoveryReanalysisError::Legality(
            AllocationLegalityError::RootMismatch
        ))
    ));
}

#[test]
fn compact_live_ranges_and_anchor_count_sealing_match_materialized_path() {
    use optimization_core::{
        OptimizationSelectionIdentity, OptimizationSelections, OptimizationWorkBudget,
    };
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instructions::StagedOptimizedCustodyCore;
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;
    use target_vocabulary::AbstractCallTarget;

    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.allocation_constraint_keys();
    let availability = materialize_allocator_availability(
        environment.identity(),
        target,
        environment.physical(),
        environment.constraints(),
        environment.reservations(),
        &keys,
        AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
    )
    .unwrap();
    let original = machine_effects::indirect_call_tests::selected_call(
        &environment,
        target,
        AbstractCallTarget::Machine(MachineId::new(2).unwrap()),
    );
    let budget = OptimizationWorkBudget::new(1000, 1000, 10000, 1000, 1000).unwrap();
    let custody = StagedOptimizedCustodyCore {
        psi: original.plan.psi,
        target: original.plan.target,
        entry: original.plan.entry,
        selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: budget,
        optimization_unit: original.optimization_unit,
        work_schedule: original.work_schedule,
        register_environment: environment.identity(),
    };
    let make_input = || SelectedOptimizationInput {
        program: original.clone(),
        custody,
        register_environment: environment.clone(),
        selections: OptimizationSelections::default(),
        budget_per_pass: budget,
        record: SelectedOptimizationRecord::default(),
    };

    let full_liveness = stage_optimized_liveness(make_input()).unwrap();
    let full_ranges = stage_optimized_live_ranges(full_liveness).unwrap();
    let compact_ranges = stage_optimized_live_ranges_compact::<
        optimization_core::function_ranges::SingleRange,
    >(make_input())
    .unwrap();
    assert_eq!(compact_ranges.ranges(), full_ranges.ranges());
    assert_eq!(
        compact_ranges.ranges().receipt(),
        full_ranges.ranges().receipt()
    );
    assert!(
        compact_ranges.liveness().plan().functions[0]
            .blocks
            .is_empty()
    );

    // Reanalyze through PartialLegalityRecoveryFacts and seal using only anchor counts:
    // materialized sealing still reconstructs full FunctionLiveness from compact inputs,
    // and live ranges + legality match the full anchor path identically.
    let partial =
        PartialLegalityRecoveryFacts::analyze_from_live_ranges(crate::RecoveryReanalysisInputs {
            base_liveness: compact_ranges.liveness(),
            base_ranges: compact_ranges.ranges(),
            previous: compact_ranges.selected(),
            selected: &original,
            availability: &availability,
            physical: environment.physical(),
            reservations: environment.reservations(),
            cached_legality: &[],
            base_flows: None,
        })
        .unwrap();
    let unsealed = partial
        .into_unsealed(original.shared_selected_plan(), std::iter::empty())
        .unwrap();
    let anchor_counts = compact_ranges.ranges().anchor_counts();
    let (sealed_liveness, sealed_ranges, sealed_legality) = unsealed
        .clone()
        .seal_from_anchor_counts(
            &anchor_counts,
            None,
            RecoverySealTarget {
                selected: &original,
                availability: &availability,
                register_environment: environment.identity(),
                materialize_liveness: true,
            },
        )
        .unwrap();
    let (reference_liveness, reference_ranges, reference_legality) = unsealed
        .seal(
            full_ranges.selected(),
            full_ranges.ranges(),
            None,
            RecoverySealTarget {
                selected: &original,
                availability: &availability,
                register_environment: environment.identity(),
                materialize_liveness: true,
            },
        )
        .unwrap();
    assert_eq!(sealed_liveness, reference_liveness);
    assert_eq!(sealed_liveness, *full_ranges.liveness());
    assert_eq!(sealed_ranges, reference_ranges);
    assert_eq!(sealed_legality, reference_legality);
}
