// Splices `BuildTarget` cases, canonical target constants,
// `build_selection_target`, and `CpuFeaturePolicies` into the toolchain Build
// prelude from `ProductTarget::ALL`.

use semantic_vocabulary::source_selections::ProductTarget;
use std::fmt::Write;

pub(super) fn declarations() -> String {
    let mut declarations = String::from("public data BuildTarget [copy] {\n");
    for target in ProductTarget::ALL {
        writeln!(declarations, "    case {};", target.source_case()).unwrap();
    }
    declarations.push_str("}\n");
    for target in ProductTarget::ALL {
        writeln!(
            declarations,
            "public const {}: BuildTarget = BuildTarget::{};",
            target.canonical_name(),
            target.source_case()
        )
        .unwrap();
    }
    declarations.push_str(
        "public machine build_selection_target(target: BuildTarget) -> u64 {\n    transition target {\n",
    );
    for target in ProductTarget::ALL {
        writeln!(
            declarations,
            "        BuildTarget::{} -> {}u64,",
            target.source_case(),
            target.code()
        )
        .unwrap();
    }
    declarations.push_str("    }\n}\n");
    declarations.push_str("public data CpuFeaturePolicies {\n");
    for profile in target::TargetProfile::ALL {
        let (feature_module, feature_count) =
            match target::target_profile_baseline_features(profile) {
                Some(target::TargetBaselineFeatures::X86_64(_)) => {
                    ("x86_features", target::X86TargetFeature::ALL.len())
                }
                Some(target::TargetBaselineFeatures::Aarch64(_)) => {
                    ("aarch64_features", target::Aarch64TargetFeature::ALL.len())
                }
                // Targets without a baseline CPU feature vocabulary (e.g. Wasm)
                // do not get a `CpuFeaturePolicies` field.
                None => continue,
            };
        writeln!(
            declarations,
            "    {}: [CpuFeatureSetting<|{feature_module}|::Feature>; {feature_count}];",
            profile.target_name(),
        )
        .unwrap();
    }
    declarations.push_str("}\n");
    declarations
}
