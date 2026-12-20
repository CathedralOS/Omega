// Target-profile facts (address width, CPU feature policies, and selected
// opaque representations) shared across side-table lowering judgments.

use language_core::cpu_features::{
    Aarch64FeatureSet, CpuFeature, CpuFeaturePolicy, TargetCpuFeaturePolicies, X86FeatureSet,
    packed_primitive_features,
};
use language_core::sealed_intrinsics::PackedIntegerPrimitive;
use semantic_vocabulary::IntegerType;

#[derive(Debug, Clone)]
pub struct SideTableOpaqueRepresentationInput {
    pub opaque_symbol_id: u32,
    pub carrier_symbol_id: u32,
    pub carrier_type_reference: Option<syntax_trees::types::TypeReferenceHandle>,
    pub application: application_identity::opaque_representations::SelectedOpaqueApplication,
}

#[derive(Clone, Copy)]
pub struct SideTableTarget<'a> {
    pub address_type: IntegerType,
    /// Checked numeric implementations required by any selected target.
    pub numeric_support: &'a [&'a language_core::float_operations::NumericTargetCapabilities],
    /// Each row describes a selected target. An absent row keeps portable obligations.
    pub cpu_feature_policies: &'a [Option<TargetCpuFeaturePolicies>], // Empty or containing `None` keeps portable obligations.
    /// Build-selected opaque representations lowered alongside their opaque declarations.
    pub opaque_representations: &'a [SideTableOpaqueRepresentationInput],
    /// Target-selected services that supply their own boundary calling signatures.
    pub native_services: &'a [super::NativeServiceInput<'a>],
}

impl Default for SideTableTarget<'_> {
    fn default() -> Self {
        Self {
            address_type: IntegerType::supported_address_representation(),
            cpu_feature_policies: &[],
            numeric_support: &[],
            opaque_representations: &[],
            native_services: &[],
        }
    }
}

impl SideTableTarget<'_> {
    /// A missing policy row is unknown. A known row rules out another ISA's features.
    // We fold a feature query to `Some(bool)` only when every selected target
    // agrees statically; any `Runtime` or missing row leaves the query dynamic.
    pub(super) fn cpu_support(self, feature: CpuFeature) -> Option<bool> {
        let mut values =
            self.cpu_feature_policies
                .iter()
                .map(|row| match (*row)?.policy(feature) {
                    Some(CpuFeaturePolicy::Guaranteed) => Some(true),
                    Some(CpuFeaturePolicy::Runtime) => None,
                    Some(CpuFeaturePolicy::Disabled) | None => Some(false),
                });
        let first = values.next()??;
        values.all(|value| value == Some(first)).then_some(first)
    }

    pub(super) fn packed_obligations(
        self,
        primitive: PackedIntegerPrimitive,
    ) -> Vec<(CpuFeature, CpuFeaturePolicy)> {
        let required = packed_primitive_features(primitive);
        let mut obligations = Vec::new();
        let mut require = |feature, policy| {
            if policy != CpuFeaturePolicy::Guaranteed && !obligations.contains(&(feature, policy)) {
                obligations.push((feature, policy));
            }
        };
        let portable =
            self.cpu_feature_policies.is_empty() || self.cpu_feature_policies.contains(&None);
        let baseline = |feature| match feature {
            CpuFeature::X86_64(extension) => X86FeatureSet::BASELINE_X86_64.contains(extension),
            CpuFeature::Aarch64(extension) => {
                Aarch64FeatureSet::BASELINE_AARCH64.contains(extension)
            }
        };
        for feature in required
            .x86_64
            .iter()
            .map(CpuFeature::X86_64)
            .chain(required.aarch64.iter().map(CpuFeature::Aarch64))
        {
            for row in self.cpu_feature_policies.iter().flatten() {
                let Some(policy) = row.policy(feature) else {
                    continue;
                };
                require(feature, policy);
                // If the ISA baseline is itself optional, absence of that baseline
                // must trap even when the extension's portable guard is false.
                if policy == CpuFeaturePolicy::Runtime {
                    for prerequisite in feature
                        .implied()
                        .filter(|&other| other != feature && baseline(other))
                    {
                        if let Some(policy) = row.policy(prerequisite) {
                            require(prerequisite, policy);
                        }
                    }
                }
            }
            if portable && !baseline(feature) {
                require(feature, CpuFeaturePolicy::Runtime);
            }
        }
        obligations
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::cpu_features::{Aarch64TargetFeature, X86TargetFeature};

    const NEON: CpuFeature = CpuFeature::Aarch64(Aarch64TargetFeature::Neon);
    const ARM: TargetCpuFeaturePolicies = TargetCpuFeaturePolicies::Aarch64 {
        guaranteed: Aarch64FeatureSet::BASELINE_AARCH64,
        disabled: Aarch64FeatureSet::EMPTY,
    };
    const DISABLED: TargetCpuFeaturePolicies = TargetCpuFeaturePolicies::Aarch64 {
        guaranteed: Aarch64FeatureSet::EMPTY,
        disabled: Aarch64FeatureSet::BASELINE_AARCH64,
    };

    fn target(rows: &[Option<TargetCpuFeaturePolicies>]) -> SideTableTarget<'_> {
        SideTableTarget {
            cpu_feature_policies: rows,
            ..Default::default()
        }
    }

    #[test]
    fn only_unanimous_static_queries_fold() {
        let runtime = CpuFeature::Aarch64(Aarch64TargetFeature::DotProd);
        assert_eq!(target(&[]).cpu_support(NEON), None);
        assert_eq!(target(&[Some(ARM), None]).cpu_support(NEON), None);
        assert_eq!(target(&[Some(ARM), Some(DISABLED)]).cpu_support(NEON), None);
        assert_eq!(target(&[Some(ARM)]).cpu_support(runtime), None);
        assert_eq!(target(&[Some(ARM)]).cpu_support(NEON), Some(true));
        assert_eq!(target(&[Some(DISABLED)]).cpu_support(NEON), Some(false));
        let other = CpuFeature::X86_64(X86TargetFeature::Sse2);
        assert_eq!(
            target(&[Some(ARM), Some(DISABLED)]).cpu_support(other),
            Some(false)
        );
    }

    #[test]
    fn runtime_extension_keeps_its_optional_baseline_obligation() {
        let optional = TargetCpuFeaturePolicies::Aarch64 {
            guaranteed: Aarch64FeatureSet::EMPTY,
            disabled: Aarch64FeatureSet::EMPTY,
        };
        let requirements =
            target(&[Some(optional)]).packed_obligations(PackedIntegerPrimitive::UdotU8x16ToU32x4);
        let dot_product = CpuFeature::Aarch64(Aarch64TargetFeature::DotProd);
        assert!(requirements.contains(&(dot_product, CpuFeaturePolicy::Runtime)));
        assert!(requirements.contains(&(NEON, CpuFeaturePolicy::Runtime)));
        assert_eq!(requirements.len(), 2);
    }

    #[test]
    fn packed_requirements_respect_selected_rows_and_preserve_unknowns() {
        let conversion = PackedIntegerPrimitive::ConvertF16x4ToF32x4;
        let runtime = (
            CpuFeature::X86_64(X86TargetFeature::F16c),
            CpuFeaturePolicy::Runtime,
        );
        assert!(
            target(&[Some(ARM)])
                .packed_obligations(conversion)
                .is_empty()
        );
        assert_eq!(
            target(&[Some(DISABLED)]).packed_obligations(conversion),
            [(NEON, CpuFeaturePolicy::Disabled)]
        );
        assert_eq!(target(&[]).packed_obligations(conversion), [runtime]);
        assert_eq!(
            target(&[Some(ARM), None]).packed_obligations(conversion),
            [runtime]
        );
    }
}
