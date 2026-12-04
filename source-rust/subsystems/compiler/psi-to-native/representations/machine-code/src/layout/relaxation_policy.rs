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
    NonContiguousBlock(SelectedBlockId),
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

pub type FunctionRelativeLayoutRuleCatalogEntry = OptimizationCatalogDescriptor<Architecture>;

/// Thread destinations before choosing their branch widths. Elide jumps after shortening.
pub const FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG: [FunctionRelativeLayoutRuleCatalogEntry; 3] = [
    FunctionRelativeLayoutRuleCatalogEntry::new(
        Optimization::X86ThreadDirectBranches,
        Architecture::X86_64,
    ),
    FunctionRelativeLayoutRuleCatalogEntry::new(
        Optimization::X86RelaxConditionalBranchesToRel8,
        Architecture::X86_64,
    ),
    FunctionRelativeLayoutRuleCatalogEntry::new(
        Optimization::X86ElideFallthroughJumps,
        Architecture::X86_64,
    ),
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
}

/// Check every selected layout rule against the target before transforming a body.
pub fn selected_layout_rules(
    selections: &OptimizationPhaseSelections,
    architecture: Architecture,
) -> Result<SelectedLayoutRules, FunctionRelativeLayoutCatalogError> {
    let phase = selections
        .require_phase(OptimizationExecutionPhase::FunctionRelativeLayout)
        .map_err(FunctionRelativeLayoutCatalogError::WrongPhase)?;
    for &optimization in phase.as_slice() {
        let descriptor = FUNCTION_RELATIVE_LAYOUT_RULE_CATALOG
            .iter()
            .find(|entry| entry.optimization() == optimization)
            .ok_or(FunctionRelativeLayoutCatalogError::UnsupportedSelection(
                optimization,
            ))?;
        let required = *descriptor.payload();
        if architecture != required {
            return Err(FunctionRelativeLayoutCatalogError::UnsupportedTarget {
                optimization,
                required,
                actual: architecture,
            });
        }
    }
    Ok(SelectedLayoutRules {
        relax_conditional_branches: phase.contains(Optimization::X86RelaxConditionalBranchesToRel8),
        thread_direct_branches: phase.contains(Optimization::X86ThreadDirectBranches),
        elide_fallthrough_jumps: phase.contains(Optimization::X86ElideFallthroughJumps),
    })
}

pub fn x86_rel8_selected(
    selections: &OptimizationPhaseSelections,
    architecture: Architecture,
) -> Result<bool, FunctionRelativeLayoutCatalogError> {
    Ok(selected_layout_rules(selections, architecture)?.relax_conditional_branches)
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
    }
}
