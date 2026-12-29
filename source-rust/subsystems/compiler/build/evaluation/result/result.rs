// We represent the completed outcome of a checked Build activation: its
// normalized configuration, ordered preparation results, declaration requests,
// constant observations, and any pending consent or diagnostic failure.
//
// `EvaluatedBuild` separates what a Build produced (configuration, staged
// outputs, provider choices, dependency validation subjects) from what the
// invocation cost (`source_completion_accounting` and `evaluation_usage`).
// `same_product_and_observations` compares two independent executions by their
// semantic outputs and observations, using `Arc::ptr_eq` as a fast path before
// structural comparison so a source graph can share one Product across
// equivalent registrations even when their session sponsors report different
// resource peaks.

// Provenance:
// - Normalized settings, retained Terminal Psi custody, and source-free entry
//   rejoining live in `configuration.rs`.
// - Diagnostic refusals, source-completion accounting retention, and pending
//   consent pauses live in `failure.rs`.

#![forbid(unsafe_code)]

#[doc(hidden)]
pub mod bundled_record;
mod configuration;
mod failure;
pub use configuration::{ComputedBuildConfig, ExecutedBuildEntry};
pub use failure::CompileFailure;

// One frozen package occurrence that an executed registration asks the driver
// to validate; a preparation can select a library its successor never forwards.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DependencyValidationSubject {
    pub purpose: package_compilation::build_declarations::DependencyPurpose,
    pub inputs: package_compilation::PackageCompilationInputs,
    pub configuration: std::sync::Arc<ComputedBuildConfig>,
}

#[derive(Clone)]
pub struct EvaluatedBuild {
    pub preparations: Vec<(
        package_compilation::build_declarations::BuildEntryPath,
        std::sync::Arc<ComputedBuildConfig>,
    )>, // Completed, independently admitted preparations in execution order.
    pub configuration: std::sync::Arc<ComputedBuildConfig>,
    pub restricted_build_requests: Vec<build_consent::RestrictedBuildRequest>,
    pub base_source_consumption_commitment:
        Option<source_provenance::PackageSourceConsumptionCommitment>,
    pub constants: BuildConstants,
    pub interpreter_providers: package_compilation::InterpretedProviderSelections,
    pub subject_validation: BuildSubjectValidation,
    pub dependency_validation: Vec<DependencyValidationSubject>,
    pub source_completion_accounting: source_completion_accounting::SourceCompletionAccounting, // Invocation work cost, never Product materialization evidence.
}

impl EvaluatedBuild {
    /// Drops review-only retained Build program code (`accepted_builds`) once
    /// Product compilation starts and no package review can inspect them.
    pub fn release_review_only_builds(&mut self) {
        fn clear_config(config: &mut std::sync::Arc<ComputedBuildConfig>) {
            if let Some(unique) = std::sync::Arc::get_mut(config)
                && !unique.accepted_builds.is_empty()
            {
                unique.accepted_builds = Vec::new();
            }
        }
        clear_config(&mut self.configuration);
        for (_, config) in &mut self.preparations {
            clear_config(config);
        }
        for subject in &mut self.dependency_validation {
            clear_config(&mut subject.configuration);
        }
    }

    // Two independently executed registrations can share one Product when their
    // Build choices, staged outputs, and accepted demands agree.
    pub fn same_product_and_observations(&self, other: &Self) -> bool {
        (std::sync::Arc::ptr_eq(&self.configuration, &other.configuration)
            || self
                .configuration
                .same_product_and_observations(&other.configuration))
            && self.preparations.len() == other.preparations.len()
            && self.preparations.iter().zip(&other.preparations).all(
                |((entry, result), (other_entry, other_result))| {
                    entry == other_entry
                        && (std::sync::Arc::ptr_eq(result, other_result)
                            || result.same_product_and_observations(other_result))
                },
            )
            && self.restricted_build_requests == other.restricted_build_requests
            && self.base_source_consumption_commitment == other.base_source_consumption_commitment
            && self.subject_validation == other.subject_validation
            && self.constants == other.constants
            && self.interpreter_providers == other.interpreter_providers
            && self.dependency_validation.len() == other.dependency_validation.len()
            && self
                .dependency_validation
                .iter()
                .zip(&other.dependency_validation)
                .all(|(left, right)| {
                    left.purpose == right.purpose
                        && left.inputs == right.inputs
                        && (std::sync::Arc::ptr_eq(&left.configuration, &right.configuration)
                            || left
                                .configuration
                                .same_product_and_observations(&right.configuration))
                })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildSubjectValidation {
    EntryOnly,
    /// The complete Build still needs checking under the owner its return established.
    NeedsOwnerCheck,
    Checked,
}

/// What the Build admission's constants owe a Product frontier typed after
/// Build ran. That frontier holds the Build source again with its constants
/// unsettled, so whatever the admission evaluated has to be settled there
/// too. Both fields are read from the admission itself: the fold from what
/// it did, the names from the module it accepted.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BuildConstants {
    /// The admission folded a constant under Build's own provider plans.
    pub folded_under_providers: bool,
    /// The constants the accepted Build module names
    /// (`SideTableBuildJudgment::constants_read`), each with its declaration
    /// and the value the judged source recorded for it.
    pub read: Vec<source_compiler::representations::ConstantRead>,
}
