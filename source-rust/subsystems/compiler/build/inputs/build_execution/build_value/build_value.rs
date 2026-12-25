// We own the `BuildPlan` value lifecycle for a Build activation: admitting the
// toolchain's `BuildPlan` declaration once, constructing the initial
// `BuildTimeValue` lent to the script as `@mutable BuildPlan`, and decoding
// the post-execution `EvaluatedBuildSettings` and `OptimizationReportRequest`.
//
// Two invariants make field-by-field host decoding sound:
// 1. Vocabulary custody: the program declares the toolchain's `BuildPlan`
//    exactly once, with exact toolchain types for `x86_deployment_features`,
//    `optimizations`, `product` (bound to its single storage lifetime),
//    `package_root`, and `directories`. Optional prelude facets (`identifier`,
//    `BuildLog`, `BuildDeclarations`, `ElfInterpreterSelection`,
//    `CpuFeaturePolicies`, `BuildTests`, `ProofWorkPolicy`) are recorded on
//    `BuildValueAdmission` so older builds without those facets default cleanly.
// 2. Unforgeable seal: `BuildPlan` carries exactly one `seal` field of the
//    non-`[copy]` toolchain `BuildSeal` type in a toolchain domain governed by
//    an access policy (`wiki/spec/resources/access.md`). Because the
//    lowered-form checker admits no source issuer and no zero-established or
//    literal value of a record holding that seal, the only `BuildPlan` a script
//    can mutate is the one the host lent it.

// Provenance:
// - `BuildPlan` and `BuildSeal` summary validation: `activation.rs`.
// - Initial `BuildTimeValue` construction: `initial.rs`.
// - Post-execution setting extraction: `configuration.rs`, `cpu_features.rs`,
//   and `optimization.rs`.

mod activation;
mod configuration;
mod cpu_features;
mod initial;
mod optimization;
#[cfg(test)]
mod tests;

pub use crate::normalized_build_settings::{EvaluatedBuildSettings, X86DeploymentClaim};
pub use activation::{BuildActivationFieldSummary, BuildActivationSummary};
pub use configuration::extract_build_settings;

use build_model::values::BuildTimeValue;
use diagnostics::Diagnostic;

#[derive(Debug, Clone, Copy)]
pub struct BuildValueAdmission {
    // Optional `BuildPlan` facets present in the admitted prelude; false omits
    // the field from `initial_value()` and lets extraction fall back to defaults.
    identifier: bool,
    log: bool,
    declarations: bool,
    elf_interpreter: bool,
    cpu_features: bool,
    tests: bool,
    proof: bool,
}

impl BuildValueAdmission {
    /// Admit a Build value directly from a source-free [`BuildActivationSummary`]
    /// without holding legacy `TypedTrees`.
    pub fn admit_from_summary(summary: &BuildActivationSummary) -> Result<Self, Vec<Diagnostic>> {
        activation::admit_toolchain_build_activation_from_summary(summary)?;
        let has = |name: &str| summary.facets.iter().any(|facet| facet.as_ref() == name);
        Ok(Self {
            identifier: summary.has_identifier_field,
            log: has("BuildLog"),
            declarations: has("BuildDeclarations"),
            elf_interpreter: has("ElfInterpreterSelection"),
            cpu_features: has("CpuFeaturePolicies"),
            tests: has("BuildTests"),
            proof: has("ProofWorkPolicy"),
        })
    }

    pub fn initial_value(&self) -> BuildTimeValue {
        initial::initial_value(self)
    }

    pub fn extract(
        self,
        value: &BuildTimeValue,
    ) -> Result<
        (
            EvaluatedBuildSettings,
            crate::optimization_requests::OptimizationReportRequest,
        ),
        String,
    > {
        configuration::extract_build_settings(value)
    }
}
