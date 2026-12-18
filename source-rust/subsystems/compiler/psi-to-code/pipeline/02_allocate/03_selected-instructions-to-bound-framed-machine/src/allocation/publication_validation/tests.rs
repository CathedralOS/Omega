// Unit tests for `publication_validation`, covering recovery-rule selection matching, runtime-spill history prefix preservation, and phase-output agreement.

use super::*;
use optimization_core::{
    OptimizationExecutionPhase, OptimizationSelectionIdentity, OptimizationUnitIdentity,
    OptimizationWorkBudget,
};
use register_homes::{
    AllocatorAvailabilityIdentity, PostAllocationManifestStage, PostAllocationOptimizationManifest,
    PostAllocationSelectedTransformation, PostAllocationSpillStatus, PostAllocationStatistics,
    PostAllocationUnavailableData, RegisterHomePlan,
};
use register_model::TargetRegisterEnvironmentIdentity;
use selected_instruction_analyses::SelectedOptimizationRecord;
use std::sync::Arc;

fn record() -> PostAllocationOptimizationManifest {
    let selected = selected_instructions::test_support::placeholder_plan(1);
    let homes = Arc::new(RegisterHomePlan {
        selected: Arc::clone(&selected),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
        allocator_availability: AllocatorAvailabilityIdentity::from_bytes([5; 32]),
        functions: Vec::new(),
    });
    PostAllocationOptimizationManifest {
        stage: PostAllocationManifestStage::RegisterHomes,
        optimization_unit: OptimizationUnitIdentity::from_canonical_bytes(b"unit"),
        selection: OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        target: target::NativeTarget::linux_x64(),
        selected: selected_instructions::SelectedInstructionPlanHandle::of(&selected),
        selected_lowering_output: None,
        pre_allocation_output: None,
        selected_transformations: Vec::new(),
        register_environment: TargetRegisterEnvironmentIdentity::from_bytes([4; 32]),
        allocator_availability: AllocatorAvailabilityIdentity::from_bytes([5; 32]),
        homes: register_homes::RegisterHomePlanHandle::of(&homes),
        spills: PostAllocationSpillStatus::NotRequiredForValidatedHomePlan,
        frame: PostAllocationUnavailableData::Unavailable,
        emission: PostAllocationUnavailableData::Unavailable,
        publication: PostAllocationUnavailableData::Unavailable,
        statistics: PostAllocationStatistics::default(),
    }
}

fn replay(
    post: &PostAllocationOptimizationManifest,
    history: &SelectedOptimizationRecord,
    selections: &OptimizationSelections,
) -> Result<(), AllocationPublicationValidationError> {
    validate_history(
        post,
        history,
        &AllocationEvidence::RuntimeSpill(Arc::new(post.clone())),
        selections,
    )
}

#[test]
fn recovery_audit_requires_the_exact_selected_rule() {
    let fixed = Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch;
    let rematerialize = Optimization::ActiveResidentImmediateU64MultiUseRematerialization;
    let none = OptimizationSelections::default();
    let selected = OptimizationSelections::new([fixed]).unwrap();
    assert_eq!(validate_recovery_selection(&none, &[]), Ok(()));
    assert_eq!(validate_recovery_selection(&selected, &[fixed]), Ok(()));
    for (selections, ran) in [
        (&none, Some(fixed)),
        (&selected, None),
        (&selected, Some(rematerialize)),
    ] {
        assert_eq!(
            validate_recovery_selection(selections, ran.as_slice()),
            Err(AllocationPublicationValidationError::SelectionMismatch)
        );
    }
}

#[test]
fn publication_audit_preserves_history_before_runtime_recovery() {
    let mut post = record();
    let first = PostAllocationSelectedTransformation::LiteralFold;
    let later = PostAllocationSelectedTransformation::RuntimeSpill;
    let history = SelectedOptimizationRecord {
        transformations: vec![first],
        ..Default::default()
    };
    post.selected_transformations = vec![first, later];
    let none = OptimizationSelections::default();
    assert_eq!(replay(&post, &history, &none), Ok(()));
    assert_eq!(
        validate_history(
            &post,
            &history,
            &AllocationEvidence::RuntimeSpill(Arc::new(record())),
            &none
        ),
        Err(AllocationPublicationValidationError::PublicationMismatch)
    );
    post.selected_transformations.swap(0, 1);
    assert_eq!(
        replay(&post, &history, &none),
        Err(AllocationPublicationValidationError::PublicationMismatch)
    );
}

#[test]
fn publication_audit_requires_matching_phase_outputs_and_phase_selections() {
    for phase in [
        OptimizationExecutionPhase::SelectedLowering,
        OptimizationExecutionPhase::PreAllocation,
    ] {
        let mut post = record();
        let mut history = SelectedOptimizationRecord::default();
        let plan = selected_instructions::test_support::placeholder_plan(2);
        let output = Some(selected_instructions::SelectedInstructionPlanHandle::of(
            &plan,
        ));
        if phase == OptimizationExecutionPhase::SelectedLowering {
            history.selected_lowering_output = output;
        } else {
            history.pre_allocation_output = output;
        }
        post.selected_lowering_output = history.selected_lowering_output.clone();
        post.pre_allocation_output = history.pre_allocation_output.clone();
        let rule = Optimization::ALL
            .into_iter()
            .find(|rule| rule.execution_phase() == phase)
            .unwrap();
        let selected = OptimizationSelections::new([rule]).unwrap();
        assert_eq!(replay(&post, &history, &selected), Ok(()));
        assert_eq!(
            replay(&post, &history, &OptimizationSelections::default()),
            Err(AllocationPublicationValidationError::PublicationMismatch)
        );
        assert_eq!(
            replay(&post, &SelectedOptimizationRecord::default(), &selected),
            Err(AllocationPublicationValidationError::PublicationMismatch)
        );
        post.selected_lowering_output = None;
        post.pre_allocation_output = None;
        assert_eq!(
            replay(&post, &history, &selected),
            Err(AllocationPublicationValidationError::PublicationMismatch)
        );
    }
}
