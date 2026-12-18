// Binary-searches the sorted canonical `VirtualInterferences` table for
// pairwise virtual-register interference.

use selected_instructions::VirtualRegisterId;

use selected_instructions::{VirtualInterference, VirtualInterferences};

pub(crate) fn registers_interfere(
    left: VirtualRegisterId,
    right: VirtualRegisterId,
    interference: &VirtualInterferences,
) -> bool {
    let (lower, higher) = if left < right {
        (left, right)
    } else {
        (right, left)
    };
    interference
        .binary_search(&VirtualInterference { lower, higher })
        .is_ok()
}
