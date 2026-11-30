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
use selected_instructions::test_support::placeholder_plan;
use std::sync::Arc;
use target::NativeTarget;

fn record() -> PostAllocationOptimizationManifest {
    let selected = placeholder_plan(1);
    PostAllocationOptimizationManifest {
        stage: PostAllocationManifestStage::RegisterHomes,
        optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(b"unit"),
        selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        target: NativeTarget::linux_x64(),
        selected: Arc::clone(&selected),
        selected_lowering_output: None,
        pre_allocation_output: None,
        selected_transformations: Vec::new(),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
        allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
        homes: Arc::new(RegisterHomePlan {
            selected,
            register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
            allocator_availability: AllocatorAvailabilityIdentity::from_bytes([6; 32]),
            functions: Vec::new(),
        }),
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
    let baseline = record();
    assert_eq!(baseline, record());
    let mutations: Vec<fn(&mut PostAllocationOptimizationManifest)> = vec![
        |record| {
            record.optimization_unit = OptimizationUnitIdentity::from_canonical_bytes(b"other")
        },
        |record| record.selection = OptimizationSelectionIdentity::from_bytes([8; 32]),
        |record| record.budget_per_pass = OptimizationWorkBudget::new(2, 1, 1, 1, 1).unwrap(),
        |record| record.target = NativeTarget::linux_arm64(),
        |record| record.selected = placeholder_plan(2),
        |record| record.selected_lowering_output = Some(placeholder_plan(1)),
        |record| record.pre_allocation_output = Some(placeholder_plan(1)),
        |record| {
            record.selected_transformations = vec![
                PostAllocationSelectedTransformation::RuntimeSpill,
                PostAllocationSelectedTransformation::LiteralFold,
            ]
        },
        |record| {
            record.register_environment = TargetRegisterEnvironmentIdentity::from_bytes([10; 32])
        },
        |record| {
            record.allocator_availability = AllocatorAvailabilityIdentity::from_bytes([12; 32])
        },
        |record| {
            Arc::make_mut(&mut record.homes).register_environment =
                TargetRegisterEnvironmentIdentity::from_bytes([11; 32])
        },
        |record| record.spills = PostAllocationSpillStatus::RealizedInSelectedProgram,
        |record| record.statistics.functions += 1,
        |record| record.statistics.assignments += 1,
        |record| record.statistics.distinct_physical_views += 1,
        |record| record.statistics.virtual_interferences += 1,
        |record| record.statistics.fixed_view_transitions += 1,
    ];
    for mutate in mutations {
        let mut changed = record();
        mutate(&mut changed);
        assert_ne!(baseline, changed);
    }
    let mut ordered = record();
    ordered.selected_transformations = vec![
        PostAllocationSelectedTransformation::RuntimeSpill,
        PostAllocationSelectedTransformation::LiteralFold,
    ];
    let mut reordered = ordered.clone();
    reordered.selected_transformations.reverse();
    assert_ne!(ordered, reordered);
}
