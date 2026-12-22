// ZMM instructions already require AVX-512 at selection. Short operands
// have legacy encodings too, so allocation needs proof for the whole value.
use crate::feature_availability::{analyze_feature_availability, compute_x86_entry_feature};
use selected_instructions::{
    RegisterOperation, SelectedInstructionKind as Kind, SelectedInstructionPlan,
};
use target::{
    Architecture, CpuFeature, X86FeatureSet,
    X86TargetFeature::{Avx512bw, Avx512f, Avx512vl},
    target_cpu_feature_policies,
};

pub(crate) struct EvexVl<'a> {
    plan: &'a SelectedInstructionPlan,
    entry: Vec<X86FeatureSet>,
}

impl<'a> EvexVl<'a> {
    pub(crate) fn new(plan: &'a SelectedInstructionPlan) -> Self {
        let deployment = plan.contracts.x86_deployment_features().with_implied();
        let mut entry = Vec::new();
        let has_probe = |function: &selected_instructions::SelectedFunction| {
            function.instructions().any(|row| {
                matches!(
                    row.kind,
                    Kind::RegisterAccess {
                        operation: RegisterOperation::CpuFeatureProbe(CpuFeature::X86_64(Avx512vl))
                    }
                )
            })
        };
        let needs_evex_scan = plan.target.architecture == Architecture::X86_64
            && (deployment.contains(Avx512vl)
                || if plan.functions.len() >= 2 && worker_budget::current_workers() > 1 {
                    use worker_budget::prelude::*;
                    (0..plan.functions.len())
                        .into_par_iter()
                        .any(|index| has_probe(&plan.functions[index]))
                } else {
                    plan.functions.iter().any(has_probe)
                });
        if needs_evex_scan {
            let functions: Vec<_> = plan.functions.iter().collect();
            let vl = compute_x86_entry_feature(&functions, &plan.contracts, Avx512vl);
            let bw = compute_x86_entry_feature(&functions, &plan.contracts, Avx512bw);
            entry = vl
                .into_iter()
                .zip(bw)
                .map(|(vl, bw)| {
                    let features = if vl {
                        deployment.with(Avx512vl)
                    } else {
                        deployment
                    };
                    if bw {
                        features.with(Avx512bw)
                    } else {
                        features
                    }
                })
                .collect();
        }
        Self { plan, entry }
    }

    pub(crate) fn entry_features(&self, index: usize) -> Option<X86FeatureSet> {
        self.entry.get(index).copied()
    }

    pub(crate) fn eligible(&self, index: usize) -> Vec<bool> {
        let Some(entry) = self.entry_features(index) else {
            return Vec::new();
        };
        let function = &self.plan.functions[index];
        let features = entry.with_implied();
        let facts = if function.instructions().any(|row| {
            matches!(
                row.kind,
                Kind::RegisterAccess {
                    operation: RegisterOperation::CpuFeatureProbe(_)
                }
            )
        }) {
            let policies = target_cpu_feature_policies(
                self.plan
                    .contracts
                    .profile()
                    .unwrap_or(target::TargetProfile::LinuxX64),
                features,
                &[],
            );
            let Ok(Some(policies)) = policies else {
                return Vec::new();
            };
            Some(analyze_feature_availability(function, policies))
        } else if features.contains(Avx512vl) {
            None
        } else {
            return Vec::new();
        };
        eligible_registers(function, |block| {
            facts
                .as_ref()
                .map_or(features, |facts| facts.x86_features_at_block(block))
        })
    }
}

/// High short views require an encodable form at every occurrence, including
/// uses outside the loop whose pressure is being estimated.
pub fn eligible_registers(
    function: &selected_instructions::SelectedFunction,
    features_at: impl Fn(selected_instructions::SelectedBlockId) -> X86FeatureSet,
) -> Vec<bool> {
    let length = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    let mut eligible = vec![None; length];
    for block in &function.blocks {
        let features = features_at(block.id);
        for instruction in block.instructions.iter().chain(std::iter::once(
            selected_instructions::terminator_instruction(&block.terminator),
        )) {
            let allowed = supports(features, instruction.kind);
            for operand in &instruction.operands {
                let Some(slot) = eligible.get_mut(operand.virtual_register.0 as usize) else {
                    return Vec::new();
                };
                let admitted = allowed && operand.fixed_view.is_none();
                *slot = Some(admitted && *slot != Some(false));
            }
        }
    }
    eligible
        .into_iter()
        .map(|value| value == Some(true))
        .collect()
}

pub(crate) fn supports(features: X86FeatureSet, kind: Kind) -> bool {
    features.contains(Avx512f)
        && features.contains(Avx512vl)
        && kind
            .evex_vl_requirement()
            .is_some_and(|feature| features.contains(feature))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn short_registers_require_vl_and_an_encodable_form_at_every_use() {
        let foundation = X86FeatureSet::from_feature(Avx512f).with_implied();
        let vl = foundation.with(Avx512vl);
        let full = vl.with(Avx512bw);
        for features in [X86FeatureSet::EMPTY, foundation, foundation.with(Avx512bw)] {
            assert!(!supports(features, Kind::PackedCopy128Reg));
            assert!(!supports(features, Kind::PackedAddF32x8Reg));
        }
        assert!(supports(vl, Kind::PackedLoad256 { byte_offset: 64 }));
        assert!(supports(vl, Kind::PackedAddF32x4Reg));
        assert!(!supports(vl, Kind::PackedAddI16x16Reg));
        assert!(supports(full, Kind::PackedAddI16x16Reg));
        assert!(!supports(
            full,
            Kind::PackedPermute2x128I16x16Reg { imm: 0 }
        ));
        assert!(!supports(full, Kind::PackedCmpEqU8x16Reg));
    }
}
