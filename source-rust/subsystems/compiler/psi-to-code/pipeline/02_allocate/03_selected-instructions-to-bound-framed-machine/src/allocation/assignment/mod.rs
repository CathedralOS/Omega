// Register-home assignment and recovery share one manifest carrying the
// selected optimization history into post-allocation lowering.

macro_rules! assignment_context_accessors {
    () => {
        pub const fn homes(&self) -> &crate::allocation::AssignedRegisterHomes {
            &self.homes
        }
        pub const fn post_allocation_manifest(
            &self,
        ) -> &crate::allocation::ValidatedPostAllocationOptimizationManifest {
            &self.manifest
        }
    };
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PostHomeCustodyReceipt<Source> {
    source: Source, // Upstream stage custody receipt (e.g. reanalysis or rematerialization).
    function_count: usize, // Number of functions in the assigned home plan.
    assignment_count: usize, // Total virtual-register home assignments across all functions.
}

impl<Source> PostHomeCustodyReceipt<Source> {
    receipt_accessor_rows!(borrow PostHomeCustodyReceipt {
        source: &Source,
    });
    receipt_accessor_rows!(ref PostHomeCustodyReceipt {
        function_count: usize,
        assignment_count: usize,
    });
}

#[path = "baseline/baseline.rs"]
pub(crate) mod baseline;
pub(super) use crate::allocation::home_assignment;
#[path = "post_allocation_manifest/post_allocation_manifest.rs"]
pub(crate) mod post_allocation_manifest;
pub(crate) mod recovery;
#[path = "runtime_spill/runtime_spill.rs"]
pub(crate) mod runtime_spill;
pub(crate) mod same_home;
