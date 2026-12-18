// Support module defining the shared byte, sequence, owned-storage, and nesting ceilings for canonical policy encoding and recovery.

/// Recovery clamps each caller-supplied ceiling to its format default. Input,
/// field and owned storage each allow up to 64 MiB so retained package
/// policies can carry large semantic dependency lists.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PackagePolicyRecoveryLimits {
    pub(in crate::encoding) maximum_bytes: usize, // Input bytes; clamped to 64 MiB.
    pub(in crate::encoding) maximum_field_bytes: usize, // Field bytes; clamped to 64 MiB.
    pub(in crate::encoding) maximum_sequence_elements: usize, // Elements; clamped to 65,536.
    pub(in crate::encoding) maximum_owned_bytes: usize, // Owned bytes; clamped to 64 MiB.
    pub(in crate::encoding) maximum_depth: usize, // Nesting depth; clamped to 128.
}

impl PackagePolicyRecoveryLimits {
    pub const fn new(
        maximum_bytes: usize,
        maximum_field_bytes: usize,
        maximum_sequence_elements: usize,
        maximum_owned_bytes: usize,
        maximum_depth: usize,
    ) -> Self {
        Self {
            maximum_bytes,
            maximum_field_bytes,
            maximum_sequence_elements,
            maximum_owned_bytes,
            maximum_depth,
        }
    }

    // Callers may tighten any ceiling below the format default, but `min` prevents raising a limit above it.
    #[cfg(any(test, feature = "full-policy-recovery"))]
    pub(in crate::encoding) fn bounded(self) -> Self {
        let default = Self::default();
        Self::new(
            self.maximum_bytes.min(default.maximum_bytes),
            self.maximum_field_bytes.min(default.maximum_field_bytes),
            self.maximum_sequence_elements
                .min(default.maximum_sequence_elements),
            self.maximum_owned_bytes.min(default.maximum_owned_bytes),
            self.maximum_depth.min(default.maximum_depth),
        )
    }
}

impl Default for PackagePolicyRecoveryLimits {
    fn default() -> Self {
        Self::new(
            64 * 1024 * 1024,
            64 * 1024 * 1024,
            65_536,
            64 * 1024 * 1024,
            128,
        )
    }
}
