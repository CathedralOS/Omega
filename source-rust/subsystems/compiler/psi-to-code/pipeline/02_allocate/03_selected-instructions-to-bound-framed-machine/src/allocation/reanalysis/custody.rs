// Seals `StagedOptimizedSelectedReanalysisCustodyReceipt` by pairing the upstream fixed-view copy receipt with the re-analyzed allocator availability identity.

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
