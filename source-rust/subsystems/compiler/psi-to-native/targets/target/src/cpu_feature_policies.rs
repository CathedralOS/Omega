//! Per-target CPU feature policies, normalized through the ISA catalogs.

use crate::{
    Aarch64FeatureSet, Aarch64TargetFeature, TargetBaselineFeatures, TargetProfile, X86FeatureSet,
    X86TargetFeature, target_profile_baseline_features,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CpuFeaturePolicy {
    Runtime,
    Guaranteed,
    Disabled,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum CpuFeature {
    X86_64(X86TargetFeature),
    Aarch64(Aarch64TargetFeature),
}

impl CpuFeature {
    pub const fn name(self) -> &'static str {
        match self {
            Self::X86_64(feature) => feature.name(),
            Self::Aarch64(feature) => feature.name(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetCpuFeaturePolicies {
    X86_64 {
        guaranteed: X86FeatureSet,
        disabled: X86FeatureSet,
    },
    Aarch64 {
        guaranteed: Aarch64FeatureSet,
        disabled: Aarch64FeatureSet,
    },
}

impl TargetCpuFeaturePolicies {
    pub fn for_profile(
        profile: TargetProfile,
        x86_preset: X86FeatureSet,
        overrides: &[(CpuFeature, CpuFeaturePolicy)],
    ) -> Result<Option<Self>, String> {
        let baseline = target_profile_baseline_features(profile);
        let mut explicit_features = Vec::with_capacity(overrides.len());
        let mut policies = baseline.map(|baseline| match baseline {
            TargetBaselineFeatures::X86_64(features) => Self::X86_64 {
                guaranteed: features,
                disabled: X86FeatureSet::EMPTY,
            },
            TargetBaselineFeatures::Aarch64(features) => Self::Aarch64 {
                guaranteed: features,
                disabled: Aarch64FeatureSet::EMPTY,
            },
        });
        for &(feature, policy) in overrides {
            if explicit_features.contains(&feature) {
                return Err(format!(
                    "target `{}` repeats the CPU feature policy for `{}`",
                    profile.target_name(),
                    feature.name()
                ));
            }
            explicit_features.push(feature);
            match (&mut policies, feature) {
                (
                    Some(Self::X86_64 {
                        guaranteed,
                        disabled,
                    }),
                    CpuFeature::X86_64(feature),
                ) => match policy {
                    CpuFeaturePolicy::Guaranteed => *guaranteed = guaranteed.with(feature),
                    CpuFeaturePolicy::Disabled => {
                        *guaranteed = guaranteed.without(feature);
                        *disabled = disabled.with(feature);
                    }
                    CpuFeaturePolicy::Runtime => *guaranteed = guaranteed.without(feature),
                },
                (
                    Some(Self::Aarch64 {
                        guaranteed,
                        disabled,
                    }),
                    CpuFeature::Aarch64(feature),
                ) => match policy {
                    CpuFeaturePolicy::Guaranteed => *guaranteed = guaranteed.with(feature),
                    CpuFeaturePolicy::Disabled => {
                        *guaranteed = guaranteed.without(feature);
                        *disabled = disabled.with(feature);
                    }
                    CpuFeaturePolicy::Runtime => *guaranteed = guaranteed.without(feature),
                },
                _ => {
                    return Err(format!(
                        "CPU feature `{}` belongs to a different architecture than target `{}`",
                        feature.name(),
                        profile.target_name()
                    ));
                }
            }
        }
        let conflict = match &mut policies {
            Some(Self::X86_64 {
                guaranteed,
                disabled,
            }) => {
                *guaranteed = guaranteed.union(x86_preset).with_implied();
                disabled
                    .iter()
                    .find(|&feature| guaranteed.contains(feature))
                    .map(X86TargetFeature::name)
            }
            Some(Self::Aarch64 {
                guaranteed,
                disabled,
            }) => {
                *guaranteed = guaranteed.with_implied();
                disabled
                    .iter()
                    .find(|&feature| guaranteed.contains(feature))
                    .map(Aarch64TargetFeature::name)
            }
            None => None,
        };
        if let Some(feature) = conflict {
            return Err(format!(
                "target `{}` both guarantees and disables CPU feature `{feature}`",
                profile.target_name()
            ));
        }
        Ok(policies)
    }

    pub fn policy(self, feature: CpuFeature) -> Option<CpuFeaturePolicy> {
        let (is_guaranteed, is_disabled) = match (self, feature) {
            (
                Self::X86_64 {
                    guaranteed,
                    disabled,
                },
                CpuFeature::X86_64(feature),
            ) => (
                guaranteed.contains(feature),
                X86FeatureSet::from_feature(feature)
                    .with_implied()
                    .iter()
                    .any(|required| disabled.contains(required)),
            ),
            (
                Self::Aarch64 {
                    guaranteed,
                    disabled,
                },
                CpuFeature::Aarch64(feature),
            ) => (
                guaranteed.contains(feature),
                Aarch64FeatureSet::from_feature(feature)
                    .with_implied()
                    .iter()
                    .any(|required| disabled.contains(required)),
            ),
            _ => return None,
        };
        Some(if is_guaranteed {
            CpuFeaturePolicy::Guaranteed
        } else if is_disabled {
            CpuFeaturePolicy::Disabled
        } else {
            CpuFeaturePolicy::Runtime
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn target_baseline_and_three_policy_states_are_distinct() {
        let policies = TargetCpuFeaturePolicies::for_profile(
            TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[
                (
                    CpuFeature::X86_64(X86TargetFeature::Avx2),
                    CpuFeaturePolicy::Guaranteed,
                ),
                (
                    CpuFeature::X86_64(X86TargetFeature::Avx512f),
                    CpuFeaturePolicy::Disabled,
                ),
            ],
        )
        .unwrap()
        .unwrap();

        for feature in [
            X86TargetFeature::Sse2,
            X86TargetFeature::Ssse3,
            X86TargetFeature::Avx,
        ] {
            assert_eq!(
                policies.policy(CpuFeature::X86_64(feature)),
                Some(CpuFeaturePolicy::Guaranteed)
            );
        }
        assert_eq!(
            policies.policy(CpuFeature::X86_64(X86TargetFeature::Avx512bw)),
            Some(CpuFeaturePolicy::Disabled)
        );
        assert_eq!(
            policies.policy(CpuFeature::X86_64(X86TargetFeature::Pclmulqdq)),
            Some(CpuFeaturePolicy::Runtime)
        );
        assert_eq!(
            policies.policy(CpuFeature::Aarch64(Aarch64TargetFeature::Neon)),
            None
        );
    }

    #[test]
    fn target_policies_refuse_a_guarantee_with_a_disabled_prerequisite() {
        let refusal = TargetCpuFeaturePolicies::for_profile(
            TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[
                (
                    CpuFeature::X86_64(X86TargetFeature::Avx2),
                    CpuFeaturePolicy::Guaranteed,
                ),
                (
                    CpuFeature::X86_64(X86TargetFeature::Sse4_1),
                    CpuFeaturePolicy::Disabled,
                ),
            ],
        )
        .unwrap_err();
        assert!(refusal.contains("both guarantees and disables CPU feature `sse4_1`"));
    }

    #[test]
    fn aarch64_can_disable_its_default_feature() {
        let neon = CpuFeature::Aarch64(Aarch64TargetFeature::Neon);
        let dot_product = CpuFeature::Aarch64(Aarch64TargetFeature::DotProd);
        let policies = TargetCpuFeaturePolicies::for_profile(
            TargetProfile::LinuxArm64,
            X86FeatureSet::EMPTY,
            &[(neon, CpuFeaturePolicy::Disabled)],
        )
        .unwrap()
        .unwrap();
        assert_eq!(policies.policy(neon), Some(CpuFeaturePolicy::Disabled));
        assert_eq!(
            policies.policy(dot_product),
            Some(CpuFeaturePolicy::Disabled)
        );
    }

    #[test]
    fn target_policy_rows_refuse_foreign_features() {
        let refusal = TargetCpuFeaturePolicies::for_profile(
            TargetProfile::LinuxArm64,
            X86FeatureSet::EMPTY,
            &[(
                CpuFeature::X86_64(X86TargetFeature::Avx2),
                CpuFeaturePolicy::Runtime,
            )],
        )
        .unwrap_err();
        assert!(refusal.contains("different architecture"));
    }
}
