// Function-relative layout optimization catalog, target guards, and error types shared by layout and replay.

use crate::ResolvedMachineLayout;
use optimization_core::{
    Optimization, OptimizationCatalogDescriptor, OptimizationExecutionPhase,
    OptimizationPhaseMismatch, OptimizationPhaseSelections,
};
use register_model::ValidatedPhysicalRegisterModel;
use selected_instructions::{SelectedBlockId, SelectedInstructionId};
use target::{Architecture, NativeTarget};
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86BranchRelaxationWorkAxis {
    RuleEvaluations,
    Candidates,
    ValidationSteps,
    Commits,
    Iterations,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedX86BranchRelaxationError {
    UnsupportedTarget(NativeTarget),
    BudgetExceeded(X86BranchRelaxationWorkAxis),
    DuplicateInstruction(SelectedInstructionId),
    MissingTargetBlock(SelectedBlockId),
    OffsetOverflow,
    BranchFallthroughMismatch(SelectedInstructionId),
    MalformedBranch(SelectedInstructionId),
    BranchEffectsMismatch(SelectedInstructionId),
    NonDecreasingByteMeasure,
    X86_64(X86BranchFormError),
    ArtifactMismatch,
}

impl std::fmt::Display for OptimizedX86BranchRelaxationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            formatter,
            "optimized x86 branch relaxation failed: {self:?}"
        )
    }
}

impl std::error::Error for OptimizedX86BranchRelaxationError {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum X86BranchFormError {
    AlternativeMismatch,
    MalformedEncoding,
    EncodedFormMismatch,
    BranchDisplacementOutsideI8,
    BranchDisplacementOutsideI32,
}

pub fn validate_roots(
    source: &ResolvedMachineLayout,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    ensure_x86_target(source.target(), physical)
}

pub fn ensure_x86_target(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
) -> Result<(), OptimizedX86BranchRelaxationError> {
    if target.architecture != Architecture::X86_64
        || physical.model().architecture != Architecture::X86_64
    {
        return Err(OptimizedX86BranchRelaxationError::UnsupportedTarget(target));
    }
    Ok(())
}

pub type FunctionRelativeLayoutRuleCatalogEntry =
    OptimizationCatalogDescriptor<Option<Architecture>>;

/// Thread destinations before choosing their branch widths. Elide jumps after shortening.
/// PGO block layout and post-allocation peepholes apply during framed fragment emission
/// across all target architectures.
pub const FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG: [FunctionRelativeLayoutRuleCatalogEntry; 6] = [
    FunctionRelativeLayoutRuleCatalogEntry::new(
        Optimization::X86ThreadDirectBranches,
        Some(Architecture::X86_64),
    ),
    FunctionRelativeLayoutRuleCatalogEntry::new(
        Optimization::X86RelaxConditionalBranchesToRel8,
        Some(Architecture::X86_64),
    ),
    FunctionRelativeLayoutRuleCatalogEntry::new(
        Optimization::X86ElideFallthroughJumps,
        Some(Architecture::X86_64),
    ),
    FunctionRelativeLayoutRuleCatalogEntry::new(Optimization::PgoBlockLayout, None),
    FunctionRelativeLayoutRuleCatalogEntry::new(Optimization::PostAllocPeephole, None),
    FunctionRelativeLayoutRuleCatalogEntry::new(Optimization::TailCallTrampolineBypass, None),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FunctionRelativeLayoutCatalogError {
    WrongPhase(OptimizationPhaseMismatch),
    UnsupportedSelection(Optimization),
    UnsupportedTarget {
        optimization: Optimization, // Optimization rule rejected for the target architecture.
        required: Architecture,     // Architecture required by the catalog entry.
        actual: Architecture,       // Architecture supplied by the compilation target.
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ResolvedLayoutOptimizationError {
    Catalog(FunctionRelativeLayoutCatalogError),
    Relaxation(OptimizedX86BranchRelaxationError),
    CurrentProgramMismatch,
    SelectionMismatch,
}

impl std::fmt::Display for ResolvedLayoutOptimizationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "resolved-layout optimization failed: {self:?}")
    }
}

impl std::error::Error for ResolvedLayoutOptimizationError {}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SelectedLayoutRules {
    pub relax_conditional_branches: bool,
    pub thread_direct_branches: bool,
    pub elide_fallthrough_jumps: bool,
    pub pgo_block_layout: bool,
    pub post_alloc_peephole: bool,
    pub tail_call_trampoline_bypass: bool,
}

/// Check every selected layout rule against the target before transforming a body.
pub fn selected_layout_rules(
    selections: &OptimizationPhaseSelections,
    architecture: Architecture,
) -> Result<SelectedLayoutRules, FunctionRelativeLayoutCatalogError> {
    let phase = selections
        .require_phase(OptimizationExecutionPhase::FunctionRelativeLayout)
        .map_err(FunctionRelativeLayoutCatalogError::WrongPhase)?;
    let mut rules = SelectedLayoutRules::default();
    for &optimization in phase.as_slice() {
        let descriptor = FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG
            .iter()
            .find(|entry| entry.optimization() == optimization)
            .ok_or(FunctionRelativeLayoutCatalogError::UnsupportedSelection(
                optimization,
            ))?;
        if let Some(required) = *descriptor.payload()
            && architecture != required
        {
            return Err(FunctionRelativeLayoutCatalogError::UnsupportedTarget {
                optimization,
                required,
                actual: architecture,
            });
        }
        if optimization == Optimization::X86RelaxConditionalBranchesToRel8 {
            rules.relax_conditional_branches = true;
        } else if optimization == Optimization::X86ThreadDirectBranches {
            rules.thread_direct_branches = true;
        } else if optimization == Optimization::X86ElideFallthroughJumps {
            rules.elide_fallthrough_jumps = true;
        } else if optimization == Optimization::PgoBlockLayout {
            rules.pgo_block_layout = true;
        } else if optimization == Optimization::PostAllocPeephole {
            rules.post_alloc_peephole = true;
        } else if optimization == Optimization::TailCallTrampolineBypass {
            rules.tail_call_trampoline_bypass = true;
        } else {
            return Err(FunctionRelativeLayoutCatalogError::UnsupportedSelection(
                optimization,
            ));
        }
    }
    Ok(rules)
}

#[cfg(test)]
mod tests {
    use super::*;
    use optimization_core::OptimizationSelections;

    #[test]
    fn layout_rules_are_independently_selectable_and_reject_an_unsupported_target() {
        let rules = [
            Optimization::X86RelaxConditionalBranchesToRel8,
            Optimization::X86ThreadDirectBranches,
            Optimization::X86ElideFallthroughJumps,
        ];
        for bits in 0..8 {
            let selected = rules
                .into_iter()
                .enumerate()
                .filter_map(|(index, rule)| (bits & (1 << index) != 0).then_some(rule));
            let phase = OptimizationSelections::new(selected)
                .unwrap()
                .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
            assert_eq!(
                selected_layout_rules(&phase, Architecture::X86_64),
                Ok(SelectedLayoutRules {
                    relax_conditional_branches: bits & 1 != 0,
                    thread_direct_branches: bits & 2 != 0,
                    elide_fallthrough_jumps: bits & 4 != 0,
                    pgo_block_layout: false,
                    post_alloc_peephole: false,
                    tail_call_trampoline_bypass: false,
                })
            );
            let expected = match phase.selections().as_slice().first() {
                Some(&optimization) => Err(FunctionRelativeLayoutCatalogError::UnsupportedTarget {
                    optimization,
                    required: Architecture::X86_64,
                    actual: Architecture::Aarch64,
                }),
                None => Ok(SelectedLayoutRules::default()),
            };
            assert_eq!(
                selected_layout_rules(&phase, Architecture::Aarch64),
                expected
            );
        }

        let target_independent = OptimizationSelections::new([
            Optimization::PgoBlockLayout,
            Optimization::PostAllocPeephole,
            Optimization::TailCallTrampolineBypass,
        ])
        .unwrap()
        .project_phase(OptimizationExecutionPhase::FunctionRelativeLayout);
        for architecture in [Architecture::X86_64, Architecture::Aarch64] {
            assert_eq!(
                selected_layout_rules(&target_independent, architecture),
                Ok(SelectedLayoutRules {
                    pgo_block_layout: true,
                    post_alloc_peephole: true,
                    tail_call_trampoline_bypass: true,
                    ..Default::default()
                })
            );
        }
    }
}
