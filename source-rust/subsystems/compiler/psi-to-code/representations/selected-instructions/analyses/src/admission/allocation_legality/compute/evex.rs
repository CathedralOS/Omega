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
    pub(crate) fn new_pair(
        prev_plan: &'a SelectedInstructionPlan,
        next_plan: &'a SelectedInstructionPlan,
    ) -> (Self, Self) {
        let prev_deployment = prev_plan.contracts.x86_deployment_features().with_implied();
        let next_deployment = next_plan.contracts.x86_deployment_features().with_implied();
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
        if prev_plan.target.architecture != Architecture::X86_64
            && next_plan.target.architecture != Architecture::X86_64
        {
            return (
                Self {
                    plan: prev_plan,
                    entry: Vec::new(),
                },
                Self {
                    plan: next_plan,
                    entry: Vec::new(),
                },
            );
        }
        let mut next_has_probe = next_deployment.contains(Avx512vl);
        let mut prev_has_probe = prev_deployment.contains(Avx512vl);
        if !next_has_probe || !prev_has_probe {
            let shared_len = prev_plan.functions.len().min(next_plan.functions.len());
            for index in 0..shared_len {
                let shared = prev_plan
                    .functions
                    .shares_function_storage(&next_plan.functions, index);
                if shared {
                    if !next_has_probe && !prev_has_probe {
                        if has_probe(&next_plan.functions[index]) {
                            next_has_probe = true;
                            prev_has_probe = true;
                            break;
                        }
                    } else if !next_has_probe {
                        if has_probe(&next_plan.functions[index]) {
                            next_has_probe = true;
                            break;
                        }
                    } else if has_probe(&prev_plan.functions[index]) {
                        prev_has_probe = true;
                        break;
                    }
                } else {
                    if !next_has_probe && has_probe(&next_plan.functions[index]) {
                        next_has_probe = true;
                    }
                    if !prev_has_probe && has_probe(&prev_plan.functions[index]) {
                        prev_has_probe = true;
                    }
                    if next_has_probe && prev_has_probe {
                        break;
                    }
                }
            }
            if !prev_has_probe {
                for index in shared_len..prev_plan.functions.len() {
                    if has_probe(&prev_plan.functions[index]) {
                        prev_has_probe = true;
                        break;
                    }
                }
            }
            if !next_has_probe {
                for index in shared_len..next_plan.functions.len() {
                    if has_probe(&next_plan.functions[index]) {
                        next_has_probe = true;
                        break;
                    }
                }
            }
        }
        let build =
            |plan: &'a SelectedInstructionPlan, deployment: X86FeatureSet, active: bool| -> Self {
                let mut entry = Vec::new();
                if plan.target.architecture == Architecture::X86_64 && active {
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
            };
        (
            build(prev_plan, prev_deployment, prev_has_probe),
            build(next_plan, next_deployment, next_has_probe),
        )
    }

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
            && (deployment.contains(Avx512vl) || plan.functions.iter().any(has_probe));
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

    pub(crate) fn eligible_into(
        &self,
        index: usize,
        out: &mut Vec<bool>,
        scratch: &mut Vec<Option<bool>>,
    ) {
        out.clear();
        let Some(entry) = self.entry_features(index) else {
            return;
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
                return;
            };
            Some(analyze_feature_availability(function, policies))
        } else if features.contains(Avx512vl) {
            None
        } else {
            return;
        };
        eligible_registers_into(
            function,
            |block| {
                facts
                    .as_ref()
                    .map_or(features, |facts| facts.x86_features_at_block(block))
            },
            out,
            scratch,
        );
    }

    pub(crate) fn eligible(&self, index: usize) -> Vec<bool> {
        let mut out = Vec::new();
        let mut scratch = Vec::new();
        self.eligible_into(index, &mut out, &mut scratch);
        out
    }
}

/// High short views require an encodable form at every occurrence, including
/// uses outside the loop whose pressure is being estimated.
pub fn eligible_registers(
    function: &selected_instructions::SelectedFunction,
    features_at: impl Fn(selected_instructions::SelectedBlockId) -> X86FeatureSet,
) -> Vec<bool> {
    let mut out = Vec::new();
    let mut scratch = Vec::new();
    eligible_registers_into(function, features_at, &mut out, &mut scratch);
    out
}

fn eligible_registers_into(
    function: &selected_instructions::SelectedFunction,
    features_at: impl Fn(selected_instructions::SelectedBlockId) -> X86FeatureSet,
    out: &mut Vec<bool>,
    scratch: &mut Vec<Option<bool>>,
) {
    out.clear();
    let length = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or(0);
    scratch.clear();
    scratch.resize(length, None);
    for block in &function.blocks {
        let features = features_at(block.id);
        for instruction in block.instructions.iter().chain(std::iter::once(
            selected_instructions::terminator_instruction(&block.terminator),
        )) {
            let allowed = supports(features, instruction.kind);
            for operand in &instruction.operands {
                let Some(slot) = scratch.get_mut(operand.virtual_register.0 as usize) else {
                    return;
                };
                let admitted = allowed && operand.fixed_view.is_none();
                *slot = Some(admitted && *slot != Some(false));
            }
        }
    }
    out.reserve(length);
    out.extend(scratch.iter().map(|&value| value == Some(true)));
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
