// Combines the upstream legality custody receipt with the fixed-view copy
// receipt into a single staged custody record.

use crate::allocation::FixedViewCopyReceipt;

use crate::allocation::StagedOptimizedAllocationLegalityCustodyReceipt;

use super::StagedOptimizedFixedViewCopyCustodyReceipt;

pub(crate) fn fixed_view_copy_custody_receipt(
    upstream: StagedOptimizedAllocationLegalityCustodyReceipt,
    copies: FixedViewCopyReceipt,
) -> StagedOptimizedFixedViewCopyCustodyReceipt {
    StagedOptimizedFixedViewCopyCustodyReceipt {
        core: upstream.core(),
        allocator_availability: upstream.allocator_availability(),
        policy: copies.policy(),
        usage: copies.usage(),
        function_count: copies.function_count(),
        copy_count: copies.copy_count(),
    }
}
