use super::*;

#[test]
fn reanalysis_refreshes_legality_after_an_allocator_policy_change() {
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use semantic_vocabulary::{CallableContractId, ValueId};
    use target::NativeTarget;
    use target_vocabulary::NativeCallTarget;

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
        NativeCallTarget::Callable {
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
            operands: Vec::new(),
            implicit_uses: fence_constraint.implicit_uses.clone(),
            implicit_defs: fence_constraint.implicit_defs.clone(),
            clobbers: fence_constraint.clobbers.clone(),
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
    let allowed = unrestricted.plan().functions[0].virtual_registers[0].spans[0].candidates[0];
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
            &unrestricted,
            &selected,
            availability,
            environment.identity(),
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
            &unrestricted,
            &selected,
            &all,
            windows.identity(),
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
    use target_vocabulary::NativeCallTarget;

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
        NativeCallTarget::Machine(MachineId::new(1).unwrap()),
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
            &legality,
            selected,
            &availability,
            environment.identity(),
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
    use target_vocabulary::NativeCallTarget;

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
        NativeCallTarget::Machine(MachineId::new(1).unwrap()),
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
            operands: Vec::new(),
            implicit_uses: fence_constraint.implicit_uses.clone(),
            implicit_defs: fence_constraint.implicit_defs.clone(),
            clobbers: fence_constraint.clobbers.clone(),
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
