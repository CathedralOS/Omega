// Builds a `StagedOptimizedAllocationLegalityCustodyReceipt` by pairing the
// upstream live-range custody core with the materialized availability identity.

use register_homes::AllocatorAvailabilityIdentity;

use crate::StagedOptimizedLiveRangeCustodyReceipt;

use super::StagedOptimizedAllocationLegalityCustodyReceipt;

pub(super) fn custody_receipt(
    upstream: StagedOptimizedLiveRangeCustodyReceipt,
    allocator_availability: AllocatorAvailabilityIdentity,
) -> StagedOptimizedAllocationLegalityCustodyReceipt {
    StagedOptimizedAllocationLegalityCustodyReceipt {
        core: upstream.core(),
        allocator_availability,
    }
}
