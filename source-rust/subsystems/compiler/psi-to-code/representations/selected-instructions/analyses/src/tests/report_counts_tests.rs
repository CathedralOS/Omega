// Regression tests verifying carried receipt counts match fresh live-range and legality projections.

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
        occurrences: selected_instructions::LiveRangeSlice::EMPTY,
        fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
        fragments: selected_instructions::LiveRangeSlice::from_parts(0, 1),
        edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
    };
    let function = |machine| {
        Arc::new(FunctionLiveRanges {
            machine: MachineId::new(machine).unwrap(),
            block_domains: Vec::new(),
            virtual_registers: vec![register],
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([LiveRangeFragment {
                block: SelectedBlockId(0),
                start: LiveRangePoint(1),
                end: LiveRangePoint(4),
            }]),
            virtual_edge_connectors: Box::new([]),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            architectural_units: Vec::new(),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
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
            candidates: Arc::from([RegisterViewId(0), RegisterViewId(1)]),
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
    changed.spans[0].candidates =
        Arc::from([RegisterViewId(0), RegisterViewId(1), RegisterViewId(2)]);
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
