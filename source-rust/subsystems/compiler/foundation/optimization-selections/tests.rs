// Unit tests covering `Optimization` tag contiguity, canonical ordering, policy digests, phase projections, and `partition_subtract`.

use super::{
    Optimization, OptimizationExecutionPhase, OptimizationSelections,
    PostTerminalOptimizationSelections,
};
use std::collections::BTreeSet;

#[test]
fn authoritative_vocabulary_has_contiguous_tags_and_unique_nonempty_names() {
    let mut case_names = BTreeSet::new();
    for (index, optimization) in Optimization::ALL.into_iter().enumerate() {
        let tag = optimization as u8;
        assert_eq!(tag, u8::try_from(index + 1).unwrap());
        assert!(!optimization.build_case_name().is_empty());
        assert!(
            !optimization.build_case_name().ends_with("V1"),
            "{optimization:?}"
        );
        assert!(case_names.insert(optimization.build_case_name()));
        assert_eq!(
            Optimization::from_build_case_name(optimization.build_case_name()),
            Some(optimization)
        );
    }
    assert_eq!(case_names.len(), Optimization::ALL.len());
    assert_eq!(
        Optimization::from_build_case_name("CopyPropagationV2"),
        None
    );
}

#[test]
fn subtracting_selections_preserves_phase_and_identity_across_the_word_boundary() {
    use Optimization::*;
    let low = CopyPropagation;
    let high = SimultaneousObstructionCoverage;
    let selected = OptimizationSelections::new([
        SelectedRegionLookback,
        high,
        low,
        RematerializationAlternatives,
    ])
    .unwrap();
    let remove = OptimizationSelections::new([high, SelectedPlacementRevisiting]).unwrap();
    let (applied, effective) = selected.partition_subtract(&remove);
    assert_eq!(applied.as_slice(), &[high]);
    assert_eq!(
        effective.as_slice(),
        &[low, RematerializationAlternatives, SelectedRegionLookback]
    );
    let recovery = effective.project_phase(OptimizationExecutionPhase::AllocationRecovery);
    assert_eq!(
        recovery.selections().as_slice(),
        &[RematerializationAlternatives]
    );
    assert_eq!(recovery.complete_selection(), effective.identity());
    assert_ne!(selected.identity(), effective.identity());
    assert!(OptimizationSelections::new([high, high]).is_err());
}

#[test]
fn selections_are_sorted_in_catalog_order() {
    let selections = OptimizationSelections::new([
        Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch,
        Optimization::ActiveResidentImmediateU64MultiUseRematerialization,
        Optimization::X86RelaxConditionalBranchesToRel8,
        Optimization::ProofCheckElision,
        Optimization::ControlFlowCleanup,
        Optimization::CopyPropagation,
        Optimization::X86SelectXorZeroI64Materialization,
        Optimization::SelectedScalarCleanup,
    ])
    .expect("unique selections");
    assert_eq!(
        selections.as_slice(),
        &[
            Optimization::ControlFlowCleanup,
            Optimization::CopyPropagation,
            Optimization::ProofCheckElision,
            Optimization::X86RelaxConditionalBranchesToRel8,
            Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch,
            Optimization::ActiveResidentImmediateU64MultiUseRematerialization,
            Optimization::X86SelectXorZeroI64Materialization,
            Optimization::SelectedScalarCleanup,
        ]
    );
}

#[test]
fn duplicates_reject_before_identity() {
    let error = OptimizationSelections::new([
        Optimization::GlobalValueNumbering,
        Optimization::GlobalValueNumbering,
    ])
    .expect_err("duplicate selection must reject");
    assert_eq!(error.0, Optimization::GlobalValueNumbering);
}

#[test]
fn selection_identity_depends_on_the_rules_and_ignores_request_order() {
    let branch = Optimization::X86RelaxConditionalBranchesToRel8;
    let copy = Optimization::CopyPropagation;
    let forward = OptimizationSelections::new([branch, copy]).unwrap();
    let reverse = OptimizationSelections::new([copy, branch]).unwrap();
    assert_eq!(forward.identity(), reverse.identity());
    assert_ne!(
        forward.identity(),
        OptimizationSelections::new([copy]).unwrap().identity()
    );
}

#[test]
fn phase_projection_is_canonical_without_replacing_the_full_identity() {
    let selections = OptimizationSelections::new([
        Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch,
        Optimization::ActiveResidentImmediateU64MultiUseRematerialization,
        Optimization::X86SelectXorZeroI64Materialization,
        Optimization::X86RelaxConditionalBranchesToRel8,
        Optimization::SelectedIncomingU12ExactAddImmediate,
        Optimization::SelectedIncomingU12ExactSubtractImmediate,
        Optimization::CopyPropagation,
        Optimization::SparseConditionalConstantPropagation,
    ])
    .unwrap();
    let full_identity = selections.identity();
    assert_eq!(
        selections
            .for_phase(OptimizationExecutionPhase::AllocationRecovery)
            .as_slice(),
        &[
            Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch,
            Optimization::ActiveResidentImmediateU64MultiUseRematerialization,
        ]
    );
    assert_eq!(
        selections
            .for_phase(OptimizationExecutionPhase::PostAllocationMachine)
            .as_slice(),
        &[Optimization::X86SelectXorZeroI64Materialization]
    );
    assert_eq!(
        selections
            .for_phase(OptimizationExecutionPhase::Psi)
            .as_slice(),
        &[
            Optimization::SparseConditionalConstantPropagation,
            Optimization::CopyPropagation,
        ]
    );
    assert_eq!(
        selections
            .for_phase(OptimizationExecutionPhase::SelectedLowering)
            .as_slice(),
        &[
            Optimization::SelectedIncomingU12ExactAddImmediate,
            Optimization::SelectedIncomingU12ExactSubtractImmediate,
        ]
    );
    assert_eq!(
        selections
            .for_phase(OptimizationExecutionPhase::FunctionRelativeLayout)
            .as_slice(),
        &[Optimization::X86RelaxConditionalBranchesToRel8]
    );
    assert_eq!(full_identity, selections.identity());
    assert_ne!(
        full_identity,
        selections
            .for_phase(OptimizationExecutionPhase::Psi)
            .identity()
    );
}

#[test]
fn phase_projection_retains_complete_policy_and_represents_identity_phases() {
    let selections = OptimizationSelections::new([
        Optimization::CopyPropagation,
        Optimization::X86RelaxConditionalBranchesToRel8,
    ])
    .unwrap();
    let complete = selections.identity();

    let psi = selections.project_phase(OptimizationExecutionPhase::Psi);
    assert_eq!(psi.phase(), OptimizationExecutionPhase::Psi);
    assert_eq!(psi.complete_selection(), complete);
    assert_eq!(
        psi.selections().as_slice(),
        &[Optimization::CopyPropagation]
    );

    for phase in OptimizationExecutionPhase::ALL {
        let projection = selections.project_phase(phase);
        assert_eq!(projection.phase(), phase);
        assert_eq!(projection.complete_selection(), complete);
        assert!(
            projection
                .selections()
                .as_slice()
                .iter()
                .all(|optimization| optimization.execution_phase() == phase)
        );
    }
}

#[test]
fn psi_projection_is_exhaustive_target_neutral_and_bound_to_complete_policy() {
    let selections = OptimizationSelections::new([
        Optimization::ControlFlowCleanup,
        Optimization::CopyPropagation,
        Optimization::X86SelectXorZeroI64Materialization,
    ])
    .unwrap();
    let projection = selections.project_psi();

    assert_eq!(projection.complete_selection(), selections.identity());
    assert_eq!(
        projection.selections().as_slice(),
        &[
            optimization::PsiOptimization::ControlFlowCleanup,
            optimization::PsiOptimization::CopyPropagation,
        ]
    );
    assert!(
        !projection
            .selections()
            .contains(optimization::PsiOptimization::ProofCheckElision)
    );

    for optimization in Optimization::ALL {
        assert_eq!(
            optimization.optimization().is_some(),
            optimization.execution_phase() == OptimizationExecutionPhase::Psi
        );
    }
}

#[test]
fn post_terminal_projection_excludes_earlier_phases_and_retains_complete_identity() {
    let selections = OptimizationSelections::new([
        Optimization::ControlFlowCleanup,
        Optimization::SelectedIncomingU12ExactAddImmediate,
    ])
    .unwrap();
    let projection = selections.project_post_terminal();

    assert_eq!(projection.complete_selection(), selections.identity());
    assert_eq!(
        projection.selections().selections().as_slice(),
        &[Optimization::SelectedIncomingU12ExactAddImmediate]
    );

    let psi_only = OptimizationSelections::new([Optimization::CopyPropagation]).unwrap();
    let projection = psi_only.project_post_terminal();
    assert_eq!(projection.complete_selection(), psi_only.identity());
    assert!(projection.selections().is_empty());
}

#[test]
fn post_terminal_selection_type_rejects_every_earlier_phase_name() {
    for optimization in Optimization::ALL {
        let selected = OptimizationSelections::new([optimization]).unwrap();
        let result = PostTerminalOptimizationSelections::new(selected);
        assert_eq!(
            result.is_ok(),
            optimization.execution_phase() != OptimizationExecutionPhase::Psi,
            "post-Terminal classification drifted for {}",
            optimization.build_case_name()
        );
    }
}

#[test]
fn partition_subtract_splits_overlap_and_remainder_in_catalog_order() {
    let selected = OptimizationSelections::new([
        Optimization::ControlFlowCleanup,
        Optimization::CopyPropagation,
        Optimization::X86RelaxConditionalBranchesToRel8,
    ])
    .unwrap();
    let requested_disabled = OptimizationSelections::new([
        Optimization::CopyPropagation,
        Optimization::ProofCheckElision,
    ])
    .unwrap();

    let (actually_disabled, effective) = selected.partition_subtract(&requested_disabled);
    assert_eq!(
        actually_disabled.as_slice(),
        &[Optimization::CopyPropagation]
    );
    assert_eq!(
        effective.as_slice(),
        &[
            Optimization::ControlFlowCleanup,
            Optimization::X86RelaxConditionalBranchesToRel8,
        ]
    );

    let (none_disabled, unchanged) =
        selected.partition_subtract(&OptimizationSelections::default());
    assert!(none_disabled.is_empty());
    assert_eq!(unchanged, selected);

    let (all_disabled, empty_effective) = selected.partition_subtract(&selected);
    assert_eq!(all_disabled, selected);
    assert!(empty_effective.is_empty());
}

#[test]
fn default_enabled_includes_proven_suite_and_excludes_ipra_and_target_specific_rules() {
    let defaults = OptimizationSelections::default_enabled();
    // Shared with the hosted selection test. Includes every enabled rule in catalog order.
    assert_eq!(
        defaults.identity().bytes(),
        [
            192, 158, 38, 29, 173, 144, 44, 46, 242, 247, 230, 198, 11, 173, 157, 42, 161, 77, 57,
            253, 32, 58, 106, 255, 75, 206, 123, 168, 167, 58, 163, 74
        ]
    );
    assert_eq!(
        defaults.as_slice().len(),
        Optimization::DEFAULT_ENABLED.len()
    );
    for &optimization in Optimization::DEFAULT_ENABLED {
        assert!(optimization.is_default_enabled(), "{optimization:?}");
        assert!(defaults.contains(optimization), "{optimization:?}");
    }
    // Owner ruling (2026-12-18): IPRA remains disabled by default.
    assert!(!Optimization::InterproceduralRegisterAllocation.is_default_enabled());
    assert!(!defaults.contains(Optimization::InterproceduralRegisterAllocation));
    // Target-specific x86-64 rules and mutually exclusive legacy recovery rules stay opt-in.
    for excluded in [
        Optimization::X86RelaxConditionalBranchesToRel8,
        Optimization::X86SelectXorZeroI64Materialization,
        Optimization::X86ScaledIndexedLoad,
        Optimization::X86ThreadDirectBranches,
        Optimization::X86ElideFallthroughJumps,
        Optimization::SharedEntryFixedViewCopyAfterCompareBeforeBranch,
        Optimization::ActiveResidentImmediateU64MultiUseRematerialization,
    ] {
        assert!(!excluded.is_default_enabled(), "{excluded:?}");
        assert!(!defaults.contains(excluded), "{excluded:?}");
    }
    // `OptimizationSelections::default()` remains the empty set for identity phases and overlays.
    assert!(OptimizationSelections::default().is_empty());
}
