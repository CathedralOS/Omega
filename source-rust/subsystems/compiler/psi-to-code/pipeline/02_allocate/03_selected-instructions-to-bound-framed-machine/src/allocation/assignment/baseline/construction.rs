// Support submodule for `baseline`: runs register-home assignment and projects
// the post-allocation optimization manifest for direct and post-fixed-view-copy staging.
use crate::allocation::assign_register_homes;
use crate::allocation::assignment::post_allocation_manifest::project_post_allocation_optimization_manifest;
use register_homes::PostAllocationSelectedTransformation;

use crate::allocation::StagedOptimizedSelectedReanalysis;
use selected_instruction_analyses::StagedOptimizedAllocationLegality;

use super::custody::custody_receipt;
use super::{
    OptimizedPostCopyRegisterHomeCustodyError, OptimizedRegisterHomeCustodyError,
    StagedOptimizedRegisterHomes, StagedOptimizedRegisterHomesAfterFixedViewCopies,
};

pub(crate) fn stage_register_homes_with_assignment(
    legality: StagedOptimizedAllocationLegality,
    homes: crate::allocation::AssignedRegisterHomes,
) -> Result<StagedOptimizedRegisterHomes, OptimizedRegisterHomeCustodyError> {
    let upstream = legality.custody();
    let manifest = project_post_allocation_optimization_manifest(
        upstream.core(),
        legality.record(),
        &[],
        legality.ranges(),
        legality.legality(),
        &homes,
    )
    .map_err(OptimizedRegisterHomeCustodyError::Manifest)?;
    let custody = custody_receipt(upstream, homes.receipt());
    Ok(StagedOptimizedRegisterHomes {
        legality,
        homes,
        manifest,
        custody,
    })
}

pub(crate) fn assign_optimized_register_homes_after_fixed_view_copies(
    reanalysis: &StagedOptimizedSelectedReanalysis,
) -> Result<crate::allocation::AssignedRegisterHomes, crate::allocation::RegisterHomeError> {
    let environment = reanalysis.register_environment();
    assign_register_homes(reanalysis.legality(), reanalysis.ranges(), environment)
}

pub(crate) fn stage_register_homes_after_fixed_view_copies_with_assignment(
    reanalysis: StagedOptimizedSelectedReanalysis,
    homes: crate::allocation::AssignedRegisterHomes,
) -> Result<
    StagedOptimizedRegisterHomesAfterFixedViewCopies,
    OptimizedPostCopyRegisterHomeCustodyError,
> {
    let source = reanalysis.custody();
    let _environment = reanalysis.register_environment();
    let manifest = project_post_allocation_optimization_manifest(
        source.source().core(),
        reanalysis
            .transformation_stage()
            .source_legality_stage()
            .record(),
        &[PostAllocationSelectedTransformation::FixedViewCopy],
        reanalysis.ranges(),
        reanalysis.legality(),
        &homes,
    )
    .map_err(OptimizedPostCopyRegisterHomeCustodyError::Manifest)?;
    let custody =
        crate::allocation::assignment::PostHomeCustodyReceipt::new(source, homes.receipt());
    Ok(StagedOptimizedRegisterHomesAfterFixedViewCopies {
        reanalysis,
        homes,
        manifest,
        custody,
    })
}
