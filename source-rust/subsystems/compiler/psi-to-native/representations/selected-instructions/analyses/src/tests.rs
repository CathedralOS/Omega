use crate::*;
use std::sync::Arc;

mod recovery_tests {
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
        let seal = |facts: UnsealedRecoveryFacts,
                    selected: &selected_instructions::SelectedProgram| {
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
}

mod report_counts_tests {
    use register_homes::{
        AllocationLegalityPlan, AllocatorAvailabilityIdentity, FunctionAllocationLegality,
        VirtualLegalitySpan, VirtualRegisterAllocationLegality,
    };
    use register_model::{RegisterClassId, RegisterViewId, TargetRegisterEnvironmentIdentity};
    use selected_instructions::{
        FunctionLiveRanges, LiveRangeFragment, LiveRangePlan, LiveRangePoint, SelectedBlockId,
        VirtualLiveRange, VirtualRegisterId,
    };
    use semantic_vocabulary::{MachineId, WorkScheduleIdentity};
    use std::sync::Arc;

    #[test]
    fn range_receipt_counts_match_fresh_projection_after_partial_carry() {
        let register = VirtualLiveRange {
            virtual_register: VirtualRegisterId(0),
            class: RegisterClassId(0),
            occurrences: Vec::new(),
            fixed_constraints: Vec::new(),
            fragments: vec![LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(1),
                end: LiveRangePoint(4),
            }],
            edge_connectors: Vec::new(),
        };
        let function = |machine| {
            Arc::new(FunctionLiveRanges {
                machine: MachineId::new(machine).unwrap(),
                block_domains: Vec::new(),
                virtual_registers: vec![register.clone()],
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                early_clobbers: Vec::new(),
                architectural_units: Vec::new(),
                interference: Default::default(),
            })
        };
        let mut plan = LiveRangePlan {
            selected: selected_instructions::test_support::placeholder_plan(1),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            target: target::NativeTarget::macos_arm64(),
            functions: vec![function(1), function(2)],
        };
        let previous = crate::live_ranges::validate::admit(plan.clone(), &[], &[]);
        Arc::make_mut(&mut plan.functions[1])
            .virtual_registers
            .push(VirtualLiveRange {
                virtual_register: VirtualRegisterId(1),
                ..register
            });
        let fresh = crate::live_ranges::validate::admit(plan.clone(), &[], &[]);
        assert_eq!(fresh.receipt().virtual_register_count(), 3);
        assert_eq!(fresh.receipt().virtual_fragment_count(), 3);
        for previous_counts in [&previous.function_counts[..], &[]] {
            let carried =
                crate::live_ranges::validate::admit(plan.clone(), &[true, false], previous_counts);
            assert_eq!(carried, fresh);
        }
    }

    #[test]
    fn legality_receipt_counts_match_fresh_projection_after_partial_carry() {
        let register = VirtualRegisterAllocationLegality {
            virtual_register: VirtualRegisterId(0),
            class: RegisterClassId(0),
            spans: vec![VirtualLegalitySpan {
                block: SelectedBlockId(0),
                start: LiveRangePoint(1),
                end: LiveRangePoint(4),
                candidates: vec![RegisterViewId(0), RegisterViewId(1)],
            }],
            early_clobber_points: Vec::new(),
            entry_transitions: Vec::new(),
        };
        let function = |machine| {
            Arc::new(FunctionAllocationLegality {
                machine: MachineId::new(machine).unwrap(),
                virtual_registers: vec![register.clone()],
            })
        };
        let mut plan = AllocationLegalityPlan {
            selected: selected_instructions::test_support::placeholder_plan(1),
            register_environment: TargetRegisterEnvironmentIdentity::from_bytes([2; 32]),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([3; 32]),
            functions: vec![function(1), function(2)],
        };
        let previous = crate::allocation_legality::validate::admit(plan.clone(), &[], &[]).unwrap();
        let changed = &mut Arc::make_mut(&mut plan.functions[1]).virtual_registers[0];
        changed.spans[0].end = LiveRangePoint(8);
        changed.spans[0].candidates.push(RegisterViewId(2));
        let fresh = crate::allocation_legality::validate::admit(plan.clone(), &[], &[]).unwrap();
        assert_eq!(fresh.receipt().point_count(), 10);
        assert_eq!(fresh.receipt().candidate_count(), 27);
        for previous_counts in [&previous.function_counts[..], &[]] {
            let carried = crate::allocation_legality::validate::admit(
                plan.clone(),
                &[true, false],
                previous_counts,
            )
            .unwrap();
            assert_eq!(carried, fresh);
        }
    }
}
