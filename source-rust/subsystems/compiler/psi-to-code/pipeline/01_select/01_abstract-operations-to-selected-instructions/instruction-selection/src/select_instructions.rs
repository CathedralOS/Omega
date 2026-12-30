// Streaming selection binds a prepared execution plan to its installation and
// register environment. Workers select one function at a time and join the
// resulting publication facts after the final wave.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "../../graph_scratch.rs"]
mod graph_scratch;

mod input;
mod installation_resources;
mod instruction_selection;
mod selected;
pub mod streaming;

#[cfg(feature = "test-support")]
pub mod test_support;

pub use input::SelectionInput;
pub use selected::OptimizedSelectionPipelineError;
pub use selected_instruction_body::SelectedInstructionBody;

pub use legalized_operations::function_ranges::FunctionRanges;
#[cfg(feature = "test-support")]
use legalized_operations::function_ranges::SingleRange;

pub(crate) fn issue_joined_body_facts(
    semantic: target_vocabulary::publication::SemanticEmissionFacts,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
    installations: installation_admission::PlannedInstallationResources,
) -> std::sync::Arc<physical_program::NativeBodyFacts> {
    std::sync::Arc::new(
        physical_program::NativeBodyFacts::retain_selected_body_facts(
            semantic,
            private_references,
            installations,
        ),
    )
}

/// Computes `(allow_opportunistic_vector_registers, allow_vector128_copy)`.
///
/// Freestanding `UefiX64` and no-vector interrupt entry policies disable both.
/// Hosted targets keep `allow_opportunistic_vector_registers = true` even when
/// `SelectedPackedVectorPromotion` is absent so `SelectedAcyclicCallInlining`
/// can still normalize explicitly authored packed SIMD wrappers, while gating
/// opportunistic Stage-01 128-bit VEX copies/zero-fill on
/// `SelectedPackedVectorPromotion`.
pub(crate) fn compute_vector_register_policy(
    permits_opportunistic_vector_registers: bool,
    profile: Option<target::TargetProfile>,
    selected_packed_vector_promotion: bool,
) -> (bool, bool) {
    let allow_opportunistic_vector_registers = permits_opportunistic_vector_registers
        && !matches!(profile, Some(target::TargetProfile::UefiX64));
    let allow_vector128_copy =
        allow_opportunistic_vector_registers && selected_packed_vector_promotion;
    (allow_opportunistic_vector_registers, allow_vector128_copy)
}

#[cfg(test)]
mod vector_policy_tests {
    use super::compute_vector_register_policy;
    use target::TargetProfile;

    #[test]
    fn hosted_default_keeps_baseline_simd_eligible_without_opportunistic_vector128_copy() {
        // Positive: hosted default build (no SelectedPackedVectorPromotion) keeps
        // baseline SIMD normalization enabled while keeping Stage-01 VEX copies off.
        assert_eq!(
            compute_vector_register_policy(true, Some(TargetProfile::MacosX64), false),
            (true, false)
        );
        assert_eq!(
            compute_vector_register_policy(true, Some(TargetProfile::LinuxX64), true),
            (true, true)
        );
        // Negative twins: freestanding UefiX64 and no-vector interrupt policies
        // forbid both flags regardless of SelectedPackedVectorPromotion.
        assert_eq!(
            compute_vector_register_policy(true, Some(TargetProfile::UefiX64), true),
            (false, false)
        );
        assert_eq!(
            compute_vector_register_policy(false, Some(TargetProfile::MacosX64), true),
            (false, false)
        );
    }
}
