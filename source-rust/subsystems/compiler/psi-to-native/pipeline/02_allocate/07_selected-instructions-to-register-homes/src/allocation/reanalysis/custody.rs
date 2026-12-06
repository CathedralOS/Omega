use crate::allocation::ValidatedAllocationLegality;

use crate::allocation::StagedOptimizedFixedViewCopyCustodyReceipt;

use super::StagedOptimizedSelectedReanalysisCustodyReceipt;

pub(crate) fn selected_reanalysis_custody_receipt(
    source: StagedOptimizedFixedViewCopyCustodyReceipt,
    legality: &ValidatedAllocationLegality,
) -> StagedOptimizedSelectedReanalysisCustodyReceipt {
    StagedOptimizedSelectedReanalysisCustodyReceipt {
        source,
        allocator_availability: legality.receipt().allocator_availability(),
    }
}
