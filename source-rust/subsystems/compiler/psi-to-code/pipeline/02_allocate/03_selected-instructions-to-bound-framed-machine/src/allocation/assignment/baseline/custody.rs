// Support submodule for `baseline`: constructs `StagedOptimizedRegisterHomeCustodyReceipt`
// from upstream legality custody and home-assignment counts.
use crate::allocation::RegisterHomeReceipt;

use selected_instruction_analyses::StagedOptimizedAllocationLegalityCustodyReceipt;

use super::StagedOptimizedRegisterHomeCustodyReceipt;

pub(crate) fn custody_receipt(
    upstream: StagedOptimizedAllocationLegalityCustodyReceipt,
    homes: RegisterHomeReceipt,
) -> StagedOptimizedRegisterHomeCustodyReceipt {
    StagedOptimizedRegisterHomeCustodyReceipt {
        core: upstream.core(),
        allocator_availability: upstream.allocator_availability(),
        function_count: homes.function_count(),
        assignment_count: homes.assignment_count(),
    }
}
