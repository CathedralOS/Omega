// Project the `ValidatedPostAllocationOptimizationManifest` published at the
// end of every register-allocation path.
//
// Every allocation procedure (baseline, fixed-view copy, rematerialization, and
// runtime spill) calls `project_post_allocation_optimization_manifest` to pair
// the program's Omega 04 `SelectedOptimizationRecord` history with the recovery
// transformations allocation applied and the final live-range, legality, and
// register-home statistics. The resulting record is wrapped in `Arc` so later
// stages share and compare the exact manifest rather than a digest of it.
//
// This module only populates the `RegisterHomes` manifest stage; frame,
// emission, and publication sections remain `Unavailable` until downstream
// stages advance them. Cross-stage validation and statistics counting live in
// `reconstruction.rs`.
pub(crate) mod reconstruction;

use crate::allocation::AssignedRegisterHomes;
use selected_instruction_analyses::{
    SelectedOptimizationRecord, ValidatedAllocationLegality, ValidatedLiveRanges,
};
use selected_instructions::StagedOptimizedCustodyCore;

pub use register_homes::post_allocation_manifest::{
    PostAllocationManifestStage, PostAllocationOptimizationManifest,
    PostAllocationOptimizationManifestError, PostAllocationSelectedTransformation,
    PostAllocationSpillStatus, PostAllocationStatistics, PostAllocationUnavailableData,
};

/// The allocation manifest: the program's Omega 04 `history` followed by
/// the `recovery` rewrites allocation applied, and the final analyses and
/// homes. Every allocation path projects its manifest here.
pub(crate) fn project_post_allocation_optimization_manifest(
    upstream: StagedOptimizedCustodyCore,
    history: &SelectedOptimizationRecord,
    recovery: &[PostAllocationSelectedTransformation],
    ranges: &ValidatedLiveRanges,
    legality: &ValidatedAllocationLegality,
    homes: &AssignedRegisterHomes,
) -> Result<ValidatedPostAllocationOptimizationManifest, PostAllocationOptimizationManifestError> {
    let record = reconstruction::expected_record(
        upstream,
        history.selected_lowering_output.clone(),
        history.pre_allocation_output.clone(),
        &history.followed_by(recovery),
        ranges,
        legality,
        homes,
    )?;
    Ok(ValidatedPostAllocationOptimizationManifest {
        record: std::sync::Arc::new(record),
    })
}

/// The manifest allocation published. Later records share this exact
/// manifest and compare it, not a digest of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedPostAllocationOptimizationManifest {
    record: std::sync::Arc<PostAllocationOptimizationManifest>, // Immutable shared manifest compared by value across downstream stages.
}

impl ValidatedPostAllocationOptimizationManifest {
    pub(crate) fn from_streamed_record(
        record: std::sync::Arc<PostAllocationOptimizationManifest>,
    ) -> Self {
        Self { record }
    }

    receipt_accessor_rows!(borrow ValidatedPostAllocationOptimizationManifest {
        record: &std::sync::Arc<PostAllocationOptimizationManifest>,
    });
}
