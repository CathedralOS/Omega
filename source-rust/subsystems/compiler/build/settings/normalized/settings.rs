// Defines `EvaluatedBuildSettings`, the normalized target and runtime choices
// produced from a returned `BuildPlan`.
//
// Each field holds a validated, target-independent or per-target setting ready
// for downstream compilation: hosted presentation intent, application
// identifier, PE subsystem word, root optimization selections, x86 deployment
// feature claims, per-target CPU feature overrides, explicit ELF `PT_INTERP`
// plans, test disablement, and proof index-expansion limits.
// `X86DeploymentClaim` expands into `target::X86FeatureSet` only when the
// requested `TargetProfile` has an `x86_64` native realization, and admits a
// scalar FMA provider only for AVX+FMA3 claims on x86_64 profiles.

// Scope boundary: this module owns only the settled settings data model and
// per-target policy lookups. Raw `BuildPlan` readback lives in
// `settings/settings.rs`, and subtractive release rollback lives in
// `settings/optimizations/`.

#![forbid(unsafe_code)]

use optimization_selections::OptimizationSelections;
use target::{ApplicationIdentifier, HostedApplicationIntent};

/// Default summand limit for automatic compatibility-proof product expansion
/// (`wiki/spec/build/configuration.md#proof-work-policy`).
pub const DEFAULT_PROOF_INDEX_EXPANSION_TERMS: u64 = 64;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EvaluatedBuildSettings {
    pub application_intent: Option<HostedApplicationIntent>, // Authored hosted presentation intent, independent of PE loader metadata.
    pub application_identifier: Option<ApplicationIdentifier>, // Build-validated authored application identifier (`None` when omitted or empty).
    pub subsystem: u16, // PE optional-header Subsystem word (console 3 when unstated).
    pub optimizations: OptimizationSelections, // Exact root-build optimization selections.
    pub x86_deployment_claim: X86DeploymentClaim, // Authored x86 deployment-feature claim admitted per realized x86 profile.
    pub cpu_features: Vec<CpuFeatureRow>, // Per-target CPU feature policy overrides authored on top of `x86_deployment_claim`.
    pub elf_interpreters: ElfInterpreterSelections, // Authored per-target ELF loader selections (`PT_INTERP`).
    pub tests_disabled: bool, // Authored `builder.tests.disabled`: registered groups stay checked but are reported disabled, never run or passed.
    pub proof_index_expansion_terms: u64, // Authored `builder.proof.index_expansion_terms` (positive, default 64).
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct CpuFeatureRow {
    pub profile: target::TargetProfile, // Target profile this override row applies to.
    pub features: Vec<(target::CpuFeature, target::CpuFeaturePolicy)>, // Explicit feature allow/forbid overrides for `profile`.
}

impl CpuFeatureRow {
    pub fn policies(
        &self,
        preset: X86DeploymentClaim,
    ) -> Result<Option<target::TargetCpuFeaturePolicies>, String> {
        target::target_cpu_feature_policies(
            self.profile,
            preset.x86_features(self.profile),
            &self.features,
        )
    }
}

impl EvaluatedBuildSettings {
    pub fn cpu_feature_policies_for(
        &self,
        profile: target::TargetProfile,
    ) -> Result<Option<target::TargetCpuFeaturePolicies>, String> {
        let overrides = self
            .cpu_features
            .iter()
            .find(|row| row.profile == profile)
            .map_or(&[][..], |row| row.features.as_slice());
        target::target_cpu_feature_policies(
            profile,
            self.x86_deployment_claim.x86_features(profile),
            overrides,
        )
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ElfInterpreterSelections {
    explicit: Vec<target::NormalizedElfInterpreterPlan>, // At most one normalized `PT_INTERP` pathname per ELF target profile.
}

impl ElfInterpreterSelections {
    pub fn explicit(
        &self,
        target: target::TargetProfile,
    ) -> Option<&target::NormalizedElfInterpreterPlan> {
        self.explicit.iter().find(|plan| plan.target() == target)
    }

    pub fn effective(
        &self,
        target: target::TargetProfile,
    ) -> Option<target::NormalizedElfInterpreterPlan> {
        self.explicit(target)
            .cloned()
            .or_else(|| target::declared_elf_interpreter_default(target))
    }

    pub fn set_explicit(&mut self, plan: target::NormalizedElfInterpreterPlan) {
        if let Some(previous) = self
            .explicit
            .iter_mut()
            .find(|entry| entry.target() == plan.target())
        {
            *previous = plan;
        } else {
            self.explicit.push(plan);
        }
    }

    pub fn explicit_plans(&self) -> &[target::NormalizedElfInterpreterPlan] {
        &self.explicit
    }
}

impl Default for EvaluatedBuildSettings {
    fn default() -> Self {
        Self {
            application_intent: Some(HostedApplicationIntent::Console),
            application_identifier: None,
            subsystem: 3,
            optimizations: OptimizationSelections::default_enabled(),
            x86_deployment_claim: X86DeploymentClaim::Baseline,
            cpu_features: Vec::new(),
            elf_interpreters: ElfInterpreterSelections::default(),
            tests_disabled: false,
            proof_index_expansion_terms: DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
        }
    }
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub enum X86DeploymentClaim {
    #[default]
    Baseline,
    AvxFma3,
    AvxVnni,
    AvxFma3AvxVnni,
    AesNi,
    ShaNi,
    AesNiShaNi,
    CompareExchange16Bytes,
    Avx512Vnni,
    Avx512F,
}

fn has_x86_realization(profile: target::TargetProfile) -> bool {
    profile
        .native_realization()
        .is_some_and(|native| native.architecture == target::Architecture::X86_64)
}

impl X86DeploymentClaim {
    pub fn x86_features(self, profile: target::TargetProfile) -> target::X86FeatureSet {
        if !has_x86_realization(profile) {
            return target::X86FeatureSet::EMPTY;
        }
        match self {
            Self::Baseline => target::X86FeatureSet::EMPTY,
            Self::AvxFma3 => {
                target::X86FeatureSet::from_slice(&target::X86_SCALAR_FMA_REQUIRED_FEATURES)
            }
            Self::Avx512F => target::X86FeatureSet::from_feature(target::X86TargetFeature::Avx512f),
            Self::Avx512Vnni => target::X86FeatureSet::from_slice(&[
                target::X86TargetFeature::Avx512vl,
                target::X86TargetFeature::Avx512Vnni,
            ]),
            Self::AvxVnni => target::X86FeatureSet::from_feature(target::X86TargetFeature::AvxVnni),
            Self::AesNi => target::X86FeatureSet::from_feature(target::X86TargetFeature::AesNi),
            Self::ShaNi => target::X86FeatureSet::from_feature(target::X86TargetFeature::ShaNi),
            Self::AesNiShaNi => target::X86FeatureSet::from_slice(&[
                target::X86TargetFeature::AesNi,
                target::X86TargetFeature::ShaNi,
            ]),
            Self::CompareExchange16Bytes => target::X86FeatureSet::from_feature(
                target::X86TargetFeature::CompareExchange16Bytes,
            ),
            Self::AvxFma3AvxVnni => {
                target::X86FeatureSet::from_slice(&target::X86_SCALAR_FMA_REQUIRED_FEATURES)
                    .with(target::X86TargetFeature::AvxVnni)
            }
        }
    }

    pub fn admit_for(
        self,
        profile: Option<target::TargetProfile>,
    ) -> Result<Option<target::AdmittedX86ScalarFmaProvider>, String> {
        match (self, profile) {
            (
                Self::Baseline
                | Self::AvxVnni
                | Self::Avx512Vnni
                | Self::Avx512F
                | Self::AesNi
                | Self::ShaNi
                | Self::AesNiShaNi
                | Self::CompareExchange16Bytes,
                _,
            )
            | (_, None) => Ok(None),
            (Self::AvxFma3 | Self::AvxFma3AvxVnni, Some(profile))
                if !has_x86_realization(profile) =>
            {
                Ok(None)
            }
            (Self::AvxFma3 | Self::AvxFma3AvxVnni, Some(profile)) => {
                target::AdmittedX86ScalarFmaProvider::from_deployment_claim(
                    profile,
                    &target::X86_SCALAR_FMA_REQUIRED_FEATURES,
                )
                .map(Some)
                .map_err(|error| {
                    format!(
                        "Build.x86_deployment_features cannot admit AVX+FMA3 for exact profile `{}`: {error:?}",
                        profile.target_name()
                    )
                })
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use target::TargetProfile::{LinuxArm64, LinuxX64};

    #[test]
    fn loader_selection_only_overrides_its_named_target() {
        let defaults = EvaluatedBuildSettings::default();
        let arm_loader = defaults.elf_interpreters.effective(LinuxArm64).unwrap();
        let custom = b"/runtime/ld-omega.so";
        let mut choices = ElfInterpreterSelections::default();
        choices.set_explicit(
            target::normalize_elf_interpreter_plan(custom.to_vec(), LinuxX64).unwrap(),
        );
        assert_eq!(
            choices.explicit(LinuxX64).unwrap().interpreter_path(),
            custom
        );
        assert_eq!(choices.explicit(LinuxArm64), None);
        assert_eq!(choices.effective(LinuxArm64).unwrap(), arm_loader);
    }
}
