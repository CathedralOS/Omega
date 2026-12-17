//! Build checks its toolchain field types once, then uses the admitted fields
//! to issue the initial Build value and read the settings after execution.

mod activation;
mod configuration;
mod cpu_features;
mod initial;
mod optimization;
#[cfg(feature = "legacy-typed-trees")]
mod vocabulary;

pub use crate::normalized_build_settings::{EvaluatedBuildSettings, X86DeploymentClaim};
pub use activation::{BuildActivationFieldSummary, BuildActivationSummary};
pub use configuration::extract_build_settings;
#[cfg(feature = "legacy-typed-trees")]
pub(super) use vocabulary::is_exact_toolchain_build_prelude_data;

use build_model::values::BuildTimeValue;
use diagnostics::Diagnostic;
#[cfg(feature = "legacy-typed-trees")]
use source_compiler::representations::source_state::{TypedTrees, data::DataMember};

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

    /// Admit a Build value from a [`source_compiler::TypedBuildInterval`] without
    /// requiring callers to reach into `interval.program`.
    #[cfg(feature = "legacy-typed-trees")]
    pub fn admit_from_interval(
        interval: &source_compiler::TypedBuildInterval,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::admit(interval.program.as_ref())
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub fn admit(typed: &TypedTrees) -> Result<Self, Vec<Diagnostic>> {
        let build = activation::admit_toolchain_build_activation(typed)?;
        let identifier = typed.data_members(build).iter().any(|member| {
            matches!(member, DataMember::Field(field) if field.name.as_str() == "identifier")
        });
        let has = |name| vocabulary::has_exact_toolchain_build_facet(typed, name);
        Ok(Self {
            identifier,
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
