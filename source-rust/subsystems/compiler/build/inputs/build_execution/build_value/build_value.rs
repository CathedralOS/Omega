//! Build checks its toolchain field types once, then uses the admitted fields
//! to issue the initial Build value and read the settings after execution.

mod activation;
mod configuration;
mod cpu_features;
mod initial;
mod optimization;

pub use crate::normalized_build_settings::{EvaluatedBuildSettings, X86DeploymentClaim};
pub use activation::{BuildActivationFieldSummary, BuildActivationSummary};
pub use configuration::extract_build_settings;

use build_model::values::BuildTimeValue;
use diagnostics::Diagnostic;

#[derive(Debug, Clone, Copy)]
pub struct BuildValueAdmission {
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
        let has = |name: &str| summary.facets.iter().any(|facet| facet == name);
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
