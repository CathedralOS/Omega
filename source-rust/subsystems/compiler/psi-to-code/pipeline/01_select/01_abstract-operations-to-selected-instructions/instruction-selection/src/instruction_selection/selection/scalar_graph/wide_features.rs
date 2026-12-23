use legalized_operations::LegalizedScalarInstructionKind as Kind;
use selected_instructions::{SelectedBlockId, SelectedFunction};
use semantic_vocabulary::{
    PackedFloatBinaryOperation, PackedFloatTernaryOperation, PackedIntegerTernaryOperation,
};
use target::{X86FeatureSet, X86TargetFeature};

pub(crate) fn wide_x86_feature(kind: &Kind) -> Option<X86TargetFeature> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "Dispatches wide-vector packed operations that benefit from proven AVX/AVX2/AVX-512 features"
    )]
    match kind {
        Kind::PackedFloatBinary {
            operation: PackedFloatBinaryOperation::AddF32x16 | PackedFloatBinaryOperation::MulF32x16,
            ..
        }
        | Kind::PackedFloatTernary {
            operation: PackedFloatTernaryOperation::FmaF32x16,
            ..
        } => Some(X86TargetFeature::Avx512f),
        Kind::PackedIntegerTernary {
            operation: PackedIntegerTernaryOperation::UsdotAddU8I8x64ToI32x16,
            ..
        } => Some(X86TargetFeature::Avx512Vnni),
        _ if super::structural::scalars::packed_int256::is_int256_op(kind) => {
            Some(X86TargetFeature::Avx2)
        }
        _ if super::structural::scalars::packed_f32x8::is_f32x8_op(kind) => {
            Some(X86TargetFeature::Avx)
        }
        _ => None,
    }
}

/// Indexed by legalized block position. Capture facts before jump contraction
/// can merge sources or turn a single incoming edge into a Source block.
pub(crate) fn local_features(
    function: &SelectedFunction,
    positions: &[usize],
    deployment: X86FeatureSet,
) -> Vec<X86FeatureSet> {
    use selected_instruction_analyses::feature_availability::analyze_feature_availability;
    use selected_instructions::{RegisterOperation, SelectedInstructionKind};
    if !function.instructions().any(|row| {
        matches!(row.kind,
            SelectedInstructionKind::RegisterAccess {
                operation: RegisterOperation::CpuFeatureProbe(target::CpuFeature::X86_64(feature))
            } if X86FeatureSet::from_feature(feature).with_implied().contains(X86TargetFeature::Avx)
        )
    }) {
        return Vec::new();
    }
    let policies = target::TargetCpuFeaturePolicies::X86_64 {
        guaranteed: deployment.with_implied(),
        disabled: X86FeatureSet::EMPTY,
    };
    let facts = analyze_feature_availability(function, policies);
    positions
        .iter()
        .map(|&position| facts.x86_features_at_block(SelectedBlockId(position as u32)))
        .collect()
}

#[derive(Clone, Copy)]
pub(crate) struct WideFeatures<'proof> {
    pub(crate) entry: X86FeatureSet,
    pub(crate) blocks: &'proof [X86FeatureSet],
}

impl WideFeatures<'_> {
    pub(crate) fn at(self, source_index: usize) -> X86FeatureSet {
        self.blocks
            .get(source_index)
            .map_or(self.entry, |&local| self.entry.union(local))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use X86TargetFeature::{Avx512Vnni, Avx512bw, Avx512f};

    #[test]
    fn float_and_dot_have_distinct_block_and_entry_requirements() {
        let baseline = X86FeatureSet::BASELINE_X86_64;
        let foundation = X86FeatureSet::from_feature(Avx512bw).with_implied();
        let dot = X86FeatureSet::from_feature(Avx512Vnni).with_implied();
        let float_block = 0;
        let dot_block = 1;
        let join = 2;
        let mut proofs = WideFeatures {
            entry: baseline,
            blocks: &[foundation, dot, baseline],
        };
        assert!(proofs.at(float_block).contains(Avx512f));
        assert!(!proofs.at(float_block).contains(Avx512Vnni));
        assert!(proofs.at(dot_block).contains(Avx512f));
        assert!(proofs.at(dot_block).contains(Avx512Vnni));
        assert!(!proofs.at(dot_block).contains(Avx512bw));
        assert_eq!(proofs.at(join), baseline);
        proofs.entry = foundation;
        assert!(proofs.at(join).contains(Avx512f));
        assert!(!proofs.at(join).contains(Avx512Vnni));
        assert!(proofs.at(dot_block).contains(Avx512bw));
        assert_eq!(proofs.at(3), foundation);
    }
}
