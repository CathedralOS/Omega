// We define the aggregate resource ceilings for complete package lock recovery,
// shared across all targets and child sections without per-section resets.

use crate::resolution::graph::CanonicalSourceClosureSubjectLimits;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct PackageLockRecoveryLimits {
    pub maximum_bytes: usize,
    pub maximum_owned_bytes: usize, // Counts requested recovery allocations and verification scratch while input stays borrowed.
    pub maximum_targets: usize,
    pub maximum_packages: usize,
    pub maximum_dependency_requests: usize,
    pub maximum_policy_elements: usize,
    pub maximum_identity_nodes: usize, // Scales at 2 productions/byte because a 17-package application exceeded a fixed 1,048,576-node cap.
    pub maximum_decisions: usize,
}

impl Default for PackageLockRecoveryLimits {
    fn default() -> Self {
        Self {
            maximum_bytes: 128 * 1024 * 1024,
            maximum_owned_bytes: 256 * 1024 * 1024,
            maximum_targets: 32,
            maximum_packages: 16 * 1024,
            maximum_dependency_requests: 256 * 1024,
            maximum_policy_elements: 1024 * 1024,
            maximum_identity_nodes: 2 * 128 * 1024 * 1024,
            maximum_decisions: 65_536,
        }
    }
}

impl PackageLockRecoveryLimits {
    pub(super) fn source_limits(self) -> CanonicalSourceClosureSubjectLimits {
        CanonicalSourceClosureSubjectLimits {
            maximum_record_bytes: 64 * 1024 * 1024,
            maximum_packages: self.maximum_packages,
            maximum_dependency_requests: self.maximum_dependency_requests,
            maximum_identity_bytes: 1024 * 1024,
            maximum_request_bytes: 1024 * 1024,
        }
    }

    crate::bounded_limits!(
        pub(super) fn;
        maximum_bytes,
        maximum_owned_bytes,
        maximum_targets,
        maximum_packages,
        maximum_dependency_requests,
        maximum_policy_elements,
        maximum_identity_nodes,
        maximum_decisions,
    );
}
