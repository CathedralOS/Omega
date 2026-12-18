// Normalizes per-target CPU feature policies (guaranteed, disabled, runtime) against each profile's baseline ISA catalog.

use crate::{
    Aarch64FeatureSet, Aarch64TargetFeature, CpuFeature, CpuFeaturePolicy, TargetBaselineFeatures,
    TargetCpuFeaturePolicies, TargetProfile, X86FeatureSet, X86TargetFeature,
    target_profile_baseline_features,
};

pub fn target_cpu_feature_policies(
    profile: TargetProfile,
    x86_preset: X86FeatureSet,
    overrides: &[(CpuFeature, CpuFeaturePolicy)],
) -> Result<Option<TargetCpuFeaturePolicies>, String> {
    let baseline = target_profile_baseline_features(profile);
    let mut explicit_features = Vec::with_capacity(overrides.len());
    let mut policies = Some(match baseline {
        Some(TargetBaselineFeatures::X86_64(features)) => TargetCpuFeaturePolicies::X86_64 {
            guaranteed: features,
            disabled: X86FeatureSet::EMPTY,
        },
        Some(TargetBaselineFeatures::Aarch64(features)) => TargetCpuFeaturePolicies::Aarch64 {
            guaranteed: features,
            disabled: Aarch64FeatureSet::EMPTY,
        },
        None => TargetCpuFeaturePolicies::None,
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
                Some(TargetCpuFeaturePolicies::X86_64 {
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
                Some(TargetCpuFeaturePolicies::Aarch64 {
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
    // Expand `guaranteed` with the x86 preset and implied prerequisites before
    // checking `disabled`, so guaranteeing a feature whose prerequisite was
    // explicitly disabled surfaces as a direct conflict.
    let conflict = match &mut policies {
        Some(TargetCpuFeaturePolicies::X86_64 {
            guaranteed,
            disabled,
        }) => {
            *guaranteed = guaranteed.union(x86_preset).with_implied();
            disabled
                .iter()
                .find(|&feature| guaranteed.contains(feature))
                .map(X86TargetFeature::name)
        }
        Some(TargetCpuFeaturePolicies::Aarch64 {
            guaranteed,
            disabled,
        }) => {
            *guaranteed = guaranteed.with_implied();
            disabled
                .iter()
                .find(|&feature| guaranteed.contains(feature))
                .map(Aarch64TargetFeature::name)
        }
        Some(TargetCpuFeaturePolicies::None) | None => None,
    };
    if let Some(feature) = conflict {
        return Err(format!(
            "target `{}` both guarantees and disables CPU feature `{feature}`",
            profile.target_name()
        ));
    }
    Ok(policies)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn query_resolution_folds_policy_and_uses_only_the_supplied_runtime_features() {
        use language_core::cpu_features::CpuFeatureSet;

        let guaranteed = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let disabled = CpuFeature::X86_64(X86TargetFeature::Avx512f);
        let runtime = CpuFeature::X86_64(X86TargetFeature::Pclmulqdq);
        let policies = target_cpu_feature_policies(
            TargetProfile::LinuxX64,
            X86FeatureSet::EMPTY,
            &[
                (guaranteed, CpuFeaturePolicy::Guaranteed),
                (disabled, CpuFeaturePolicy::Disabled),
            ],
        )
        .unwrap()
        .unwrap();
        let empty = CpuFeatureSet::X86_64(X86FeatureSet::EMPTY);
        let available = CpuFeatureSet::X86_64(X86FeatureSet::from_slice(&[
            X86TargetFeature::Avx512f,
            X86TargetFeature::Pclmulqdq,
        ]));
        assert_eq!(policies.supports(guaranteed, Some(empty)), Some(true));
        assert_eq!(policies.supports(disabled, Some(available)), Some(false));
        assert_eq!(policies.supports(runtime, Some(available)), Some(true));
        assert_eq!(policies.supports(runtime, Some(empty)), Some(false));
        assert_eq!(policies.supports(runtime, None), None);
        assert_eq!(
            policies.supports(
                runtime,
                Some(CpuFeatureSet::Aarch64(Aarch64FeatureSet::EMPTY))
            ),
            None,
        );
    }

    #[test]
    fn target_baseline_and_three_policy_states_are_distinct() {
        let policies = target_cpu_feature_policies(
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
        let refusal = target_cpu_feature_policies(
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
        let policies = target_cpu_feature_policies(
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
        let refusal = target_cpu_feature_policies(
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

    #[test]
    fn non_x86_non_arm_targets_rule_out_x86_and_arm_features() {
        let policies =
            target_cpu_feature_policies(TargetProfile::AlphaBootstrap, X86FeatureSet::EMPTY, &[])
                .unwrap()
                .unwrap();
        assert_eq!(policies, TargetCpuFeaturePolicies::None);
        assert_eq!(
            policies.policy(CpuFeature::X86_64(X86TargetFeature::Sse2)),
            None
        );
        assert_eq!(
            policies.policy(CpuFeature::Aarch64(Aarch64TargetFeature::Neon)),
            None
        );
    }
}
