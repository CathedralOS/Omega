// Constructs initial `CpuFeaturePolicies` arrays and decodes per-profile CPU feature policies for `build_value`.

use build_model::values::BuildTimeValue;
use language_core::cpu_features::CpuFeatureArchitecture;
use target::{
    Aarch64TargetFeature, CpuFeature, CpuFeaturePolicy, TargetBaselineFeatures, TargetProfile,
    X86TargetFeature, target_profile_baseline_features,
};

use crate::normalized_build_settings::{CpuFeatureRow, X86DeploymentClaim};

pub(super) fn initial_value() -> BuildTimeValue {
    let fields = TargetProfile::ALL
        .into_iter()
        .filter_map(|profile| {
            let feature_count = match target_profile_baseline_features(profile)? {
                TargetBaselineFeatures::X86_64(_) => X86TargetFeature::ALL.len(),
                TargetBaselineFeatures::Aarch64(_) => Aarch64TargetFeature::ALL.len(),
            };
            let unset = BuildTimeValue::Case {
                variant: Box::from("Unset"),
                payload: Vec::new(),
            };
            Some((
                Box::from(profile.target_name()),
                BuildTimeValue::Array(vec![unset; feature_count]),
            ))
        })
        .collect();
    BuildTimeValue::Struct {
        type_name: Box::from("CpuFeaturePolicies"),
        fields,
    }
}

pub(super) fn extract(
    value: &BuildTimeValue,
    preset: X86DeploymentClaim,
) -> Result<Vec<CpuFeatureRow>, String> {
    let BuildTimeValue::Struct { fields, .. } = value else {
        return Err("Build.cpu_features must be a CPU feature policy record".to_owned());
    };
    let mut rows = Vec::new();
    for (name, value) in fields {
        let profile = TargetProfile::ALL
            .into_iter()
            .find(|profile| profile.target_name() == name.as_ref())
            .ok_or_else(|| format!("unknown CPU feature target row `{name}`"))?;
        let baseline = target_profile_baseline_features(profile)
            .ok_or_else(|| format!("target `{name}` has no CPU feature policy schema"))?;
        let BuildTimeValue::Array(settings) = value else {
            return Err(format!("CPU feature policy row `{name}` must be an array"));
        };
        let features = settings
            .iter()
            .filter_map(|setting| extract_setting(setting, baseline).transpose())
            .collect::<Result<Vec<_>, _>>()?;
        if !features.is_empty() {
            let row = CpuFeatureRow { profile, features };
            // Validate immediately against the Build-wide x86 preset so
            // contradictions (e.g. preset guarantees AVX while row disables it)
            // fail closed during extraction rather than downstream in codegen.
            row.policies(preset)?;
            rows.push(row);
        }
    }
    Ok(rows)
}

fn extract_setting(
    setting: &BuildTimeValue,
    baseline: TargetBaselineFeatures,
) -> Result<Option<(CpuFeature, CpuFeaturePolicy)>, String> {
    let (tag, payload) = case(setting)?;
    if tag == "Unset" && payload.is_empty() {
        return Ok(None);
    }
    let [(_, feature), (_, policy)] = payload else {
        return Err("a CPU feature policy setting must carry a feature and a policy".to_owned());
    };
    if tag != "Set" {
        return Err(format!("unknown CPU feature setting `{tag}`"));
    }
    let name = unit_case(feature)?;
    let architecture = match baseline {
        TargetBaselineFeatures::X86_64(_) => CpuFeatureArchitecture::X86_64,
        TargetBaselineFeatures::Aarch64(_) => CpuFeatureArchitecture::Aarch64,
    };
    let feature = CpuFeature::from_source_case(architecture, name)
        .ok_or_else(|| format!("CPU feature `{name}` is invalid for this target architecture"))?;
    let policy = match unit_case(policy)? {
        "Runtime" => CpuFeaturePolicy::Runtime,
        "Guaranteed" => CpuFeaturePolicy::Guaranteed,
        "Disabled" => CpuFeaturePolicy::Disabled,
        unknown => return Err(format!("unknown CPU feature policy `{unknown}`")),
    };
    Ok(Some((feature, policy)))
}

fn case(value: &BuildTimeValue) -> Result<(&str, &[(Box<str>, BuildTimeValue)]), String> {
    let BuildTimeValue::Case { variant, payload } = value else {
        return Err("CPU feature policy must be a case".to_owned());
    };
    Ok((variant, payload))
}

fn unit_case(value: &BuildTimeValue) -> Result<&str, String> {
    let (tag, payload) = case(value)?;
    if !payload.is_empty() {
        return Err(format!(
            "CPU feature policy case `{tag}` cannot carry a payload"
        ));
    }
    Ok(tag)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unit(variant: &str) -> BuildTimeValue {
        BuildTimeValue::Case {
            variant: Box::from(variant),
            payload: Vec::new(),
        }
    }

    fn setting(feature: &str, policy: &str) -> BuildTimeValue {
        setting_case("Set", feature, unit(policy))
    }

    fn setting_case(tag: &str, feature: &str, policy: BuildTimeValue) -> BuildTimeValue {
        BuildTimeValue::Case {
            variant: Box::from(tag),
            payload: vec![
                (Box::from("feature"), unit(feature)),
                (Box::from("policy"), policy),
            ],
        }
    }

    fn rows(native_rows: &[(&str, Vec<BuildTimeValue>)]) -> BuildTimeValue {
        BuildTimeValue::Struct {
            type_name: Box::from("CpuFeaturePolicies"),
            fields: native_rows
                .iter()
                .map(|(name, policies)| (Box::from(*name), BuildTimeValue::Array(policies.clone())))
                .collect(),
        }
    }

    #[test]
    fn returned_feature_cases_require_exact_names() {
        let baseline = target_profile_baseline_features(TargetProfile::LinuxX64).unwrap();
        assert!(
            extract_setting(&setting("Avx2", "Runtime"), baseline)
                .unwrap()
                .is_some()
        );
        assert!(extract_setting(&unit("Other::Unset"), baseline).is_err());
        let foreign_setting = setting_case("Other::Set", "Avx2", unit("Runtime"));
        assert!(extract_setting(&foreign_setting, baseline).is_err());
        assert!(extract_setting(&setting("Other::Avx2", "Runtime"), baseline).is_err());
        assert!(extract_setting(&setting("Avx2", "Other::Runtime"), baseline).is_err());
    }

    #[test]
    fn invalid_feature_precedes_malformed_policy() {
        let baseline = target_profile_baseline_features(TargetProfile::LinuxX64).unwrap();
        let malformed = setting_case("Set", "Neon", setting("Avx2", "Runtime"));
        let error = extract_setting(&malformed, baseline).unwrap_err();
        assert!(error.contains("CPU feature `Neon` is invalid"), "{error}");
    }

    #[test]
    fn build_decodes_per_profile_feature_policies_and_preserves_legacy_presets() {
        let value = rows(&[
            ("linux_x86_64", vec![setting("Avx2", "Guaranteed")]),
            (
                "windows_x86_64",
                vec![setting("Avx2", "Disabled"), setting("Pclmulqdq", "Runtime")],
            ),
        ]);
        let decoded = extract(&value, X86DeploymentClaim::AvxFma3).unwrap();
        let avx2 = CpuFeature::X86_64(X86TargetFeature::Avx2);
        let fma = CpuFeature::X86_64(X86TargetFeature::Fma3);
        let linux = decoded[0]
            .policies(X86DeploymentClaim::AvxFma3)
            .unwrap()
            .unwrap();
        let windows = decoded[1]
            .policies(X86DeploymentClaim::AvxFma3)
            .unwrap()
            .unwrap();
        assert_eq!(linux.policy(avx2), Some(CpuFeaturePolicy::Guaranteed));
        assert_eq!(windows.policy(avx2), Some(CpuFeaturePolicy::Disabled));
        assert_eq!(windows.policy(fma), Some(CpuFeaturePolicy::Guaranteed));
        assert_eq!(
            windows.policy(CpuFeature::X86_64(X86TargetFeature::Pclmulqdq)),
            Some(CpuFeaturePolicy::Runtime)
        );
    }

    #[test]
    fn full_x86_feature_row_keeps_bmi_policies_independent() {
        let settings = X86TargetFeature::ALL
            .into_iter()
            .map(|feature| {
                let policy = if feature == X86TargetFeature::Bmi1 {
                    "Disabled"
                } else {
                    "Guaranteed"
                };
                setting(feature.source_case(), policy)
            })
            .collect();
        let value = rows(&[("linux_x86_64", settings)]);
        let decoded = extract(&value, X86DeploymentClaim::Baseline).unwrap();
        let [row] = decoded.as_slice() else {
            panic!("expected a single x86 feature row");
        };
        assert_eq!(row.features.len(), X86TargetFeature::ALL.len());
        let policies = row.policies(X86DeploymentClaim::Baseline).unwrap().unwrap();
        assert_eq!(
            policies.policy(CpuFeature::X86_64(X86TargetFeature::Bmi2)),
            Some(CpuFeaturePolicy::Guaranteed)
        );
        assert_eq!(
            policies.policy(CpuFeature::X86_64(X86TargetFeature::Bmi1)),
            Some(CpuFeaturePolicy::Disabled)
        );
    }

    #[test]
    fn rejected_cpu_feature_row_discards_partial_overrides() {
        for second in [setting("Avx", "Unknown"), setting("Avx2", "Runtime")] {
            let value = rows(&[("linux_x86_64", vec![setting("Avx2", "Runtime"), second])]);
            assert!(extract(&value, X86DeploymentClaim::Baseline).is_err());
        }
    }

    #[test]
    fn build_refuses_an_architecture_mismatch_and_a_contradiction() {
        let wrong_architecture = rows(&[("linux_arm64", vec![setting("Avx2", "Runtime")])]);
        assert!(
            extract(&wrong_architecture, X86DeploymentClaim::Baseline)
                .unwrap_err()
                .contains("invalid for this target architecture")
        );
        let contradiction = rows(&[("linux_x86_64", vec![setting("Avx", "Disabled")])]);
        assert!(
            extract(&contradiction, X86DeploymentClaim::AvxFma3)
                .unwrap_err()
                .contains("both guarantees and disables CPU feature `avx`")
        );
    }
}
