// Support tests verifying that `PostAllocationOptimizationManifest` structural comparison observes every recorded decision and ledger order.

use super::{
    PostAllocationManifestStage, PostAllocationOptimizationManifest,
    PostAllocationSelectedTransformation, PostAllocationSpillStatus, PostAllocationStatistics,
    PostAllocationUnavailableData,
};
use crate::{AllocatorAvailabilityIdentity, RegisterHomePlan};
use optimization_core::{
    OptimizationSelectionIdentity, OptimizationUnitIdentity, OptimizationWorkBudget,
};
use register_model::TargetRegisterEnvironmentIdentity;
use selected_instructions::SelectedInstructionPlan;
use selected_instructions::test_support::placeholder_plan;
use std::sync::Arc;
use target::NativeTarget;

fn record(
    selected: &Arc<SelectedInstructionPlan>,
    homes: &Arc<RegisterHomePlan>,
) -> PostAllocationOptimizationManifest {
    PostAllocationOptimizationManifest {
        stage: PostAllocationManifestStage::RegisterHomes,
        optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(b"unit"),
        selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        target: NativeTarget::linux_x64(),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(selected),
        selected_lowering_output: None,
        pre_allocation_output: None,
        selected_transformations: Vec::new(),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
        allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
        homes: crate::RegisterHomePlanHandle::of(homes),
        spills: PostAllocationSpillStatus::NotRequiredForValidatedHomePlan,
        frame: PostAllocationUnavailableData::Unavailable,
        emission: PostAllocationUnavailableData::Unavailable,
        publication: PostAllocationUnavailableData::Unavailable,
        statistics: PostAllocationStatistics {
            functions: 1,
            assignments: 2,
            distinct_physical_views: 2,
            virtual_interferences: 1,
            fixed_view_transitions: 0,
        },
    }
}

/// The manifest is compared, not hashed: a change to any recorded
/// decision, its order or a shared plan makes two manifests differ.
#[test]
fn manifest_comparison_sees_every_recorded_decision() {
    let selected = placeholder_plan(1);
    let other_selected = placeholder_plan(2);
    let homes = Arc::new(RegisterHomePlan {
        selected: Arc::clone(&selected),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
        allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
        functions: Vec::new(),
    });
    let other_homes = Arc::new(RegisterHomePlan {
        selected: Arc::clone(&selected),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([11; 32]),
        allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
        functions: Vec::new(),
    });
    let baseline = record(&selected, &homes);
    assert_eq!(baseline, record(&selected, &homes));
    let mutations: Vec<Box<dyn Fn(&mut PostAllocationOptimizationManifest)>> = vec![
        Box::new(|record| {
            record.optimization_unit = OptimizationUnitIdentity::from_canonical_bytes(b"other")
        }),
        Box::new(|record| record.selection = OptimizationSelectionIdentity::from_bytes([8; 32])),
        Box::new(|record| {
            record.budget_per_pass = OptimizationWorkBudget::new(2, 1, 1, 1, 1).unwrap()
        }),
        Box::new(|record| record.target = NativeTarget::linux_arm64()),
        Box::new(|record| {
            record.selected =
                selected_instructions::SelectedInstructionPlanHandle::of(&other_selected)
        }),
        Box::new(|record| {
            record.selected_lowering_output = Some(
                selected_instructions::SelectedInstructionPlanHandle::of(&selected),
            )
        }),
        Box::new(|record| {
            record.pre_allocation_output = Some(
                selected_instructions::SelectedInstructionPlanHandle::of(&selected),
            )
        }),
        Box::new(|record| {
            record.selected_transformations = vec![
                PostAllocationSelectedTransformation::RuntimeSpill,
                PostAllocationSelectedTransformation::LiteralFold,
            ]
        }),
        Box::new(|record| {
            record.register_environment = TargetRegisterEnvironmentIdentity::from_bytes([10; 32])
        }),
        Box::new(|record| {
            record.allocator_availability = AllocatorAvailabilityIdentity::from_bytes([12; 32])
        }),
        Box::new(|record| record.homes = crate::RegisterHomePlanHandle::of(&other_homes)),
        Box::new(|record| record.spills = PostAllocationSpillStatus::RealizedInSelectedProgram),
        Box::new(|record| record.statistics.functions += 1),
        Box::new(|record| record.statistics.assignments += 1),
        Box::new(|record| record.statistics.distinct_physical_views += 1),
        Box::new(|record| record.statistics.virtual_interferences += 1),
        Box::new(|record| record.statistics.fixed_view_transitions += 1),
    ];
    for mutate in mutations {
        let mut changed = record(&selected, &homes);
        mutate(&mut changed);
        assert_ne!(baseline, changed);
    }
    let mut ordered = record(&selected, &homes);
    ordered.selected_transformations = vec![
        PostAllocationSelectedTransformation::RuntimeSpill,
        PostAllocationSelectedTransformation::LiteralFold,
    ];
    let mut reordered = ordered.clone();
    reordered.selected_transformations.reverse();
    assert_ne!(ordered, reordered);
}
