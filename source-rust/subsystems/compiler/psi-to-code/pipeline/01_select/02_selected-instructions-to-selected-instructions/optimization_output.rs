// Define `SelectedInstructionOptimizationError`, formatting budget/iteration exhaustion with only the exceeded axes and exposing unimplemented-target queries.

use crate::selected_rewrites::{
    OptimizedAllocationLegalityCustodyError, OptimizedLiteralFoldCustodyError,
    OptimizedLiveRangeCustodyError, OptimizedLivenessCustodyError,
    OptimizedPreAllocationCustodyError, StructuralRewriteError,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedInstructionOptimizationError {
    Liveness(OptimizedLivenessCustodyError),
    LiveRanges(OptimizedLiveRangeCustodyError),
    Legality(OptimizedAllocationLegalityCustodyError),
    Rewrite(OptimizedLiteralFoldCustodyError),
    PreAllocation(OptimizedPreAllocationCustodyError),
    StructuralRewrite(StructuralRewriteError),
    InvariantViolation(selected_instructions::SelectedFunctionInvariantError),
    SimdLowering(crate::simd_lowering_verifier::SimdLoweringViolation),
    UnsupportedComposition,
}

impl std::fmt::Display for SelectedInstructionOptimizationError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        use crate::selected_rewrites::LiteralFoldError;
        use OptimizedLiteralFoldCustodyError as Lowering;
        use OptimizedPreAllocationCustodyError as Allocation;
        let (phase, required, budget) = match self {
            Self::Rewrite(
                Lowering::SelectedLoweringBudgetExceeded { required, budget }
                | Lowering::Fold(LiteralFoldError::BudgetExceeded { required, budget }),
            ) => ("SelectedLowering", required, budget),
            Self::PreAllocation(Allocation::PreAllocationBudgetExceeded { required, budget }) => {
                ("PreAllocation", required, budget)
            }
            Self::Rewrite(Lowering::SelectedLoweringIterationBoundExceeded { bound }) => {
                return write!(
                    formatter,
                    "SelectedLowering exhausted its iteration limit of {bound}"
                );
            }
            Self::PreAllocation(Allocation::PreAllocationIterationBoundExceeded { bound }) => {
                return write!(
                    formatter,
                    "PreAllocation exhausted its iteration limit of {bound}"
                );
            }
            Self::Liveness(_)
            | Self::LiveRanges(_)
            | Self::Legality(_)
            | Self::Rewrite(_)
            | Self::PreAllocation(_)
            | Self::StructuralRewrite(_)
            | Self::InvariantViolation(_)
            | Self::SimdLowering(_)
            | Self::UnsupportedComposition => {
                return write!(
                    formatter,
                    "selected-instruction optimization failed: {self:?}"
                );
            }
        };
        write!(formatter, "{phase} exhausted its optimization budget")?;
        for (axis, demand, limit) in [
            (
                "rule evaluations",
                required.rule_evaluations,
                budget.rule_evaluations(),
            ),
            ("candidates", required.candidates, budget.candidates()),
            (
                "validation steps",
                required.validation_steps,
                budget.validation_steps(),
            ),
            ("commits", required.commits, budget.commits()),
            ("iterations", required.iterations, budget.iterations()),
        ] {
            if demand > limit {
                write!(formatter, ", {axis} required {demand} (limit {limit})")?;
            }
        }
        Ok(())
    }
}

impl std::error::Error for SelectedInstructionOptimizationError {}

impl SelectedInstructionOptimizationError {
    /// The selected optimization that this target has no implementation of, when that
    /// is why the run failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        use crate::selected_rewrites::{LiteralFoldError, OptimizedLiteralFoldCustodyError};
        match self {
            Self::Rewrite(OptimizedLiteralFoldCustodyError::Fold(
                LiteralFoldError::UnsupportedTarget { optimization },
            ))
            | Self::StructuralRewrite(StructuralRewriteError::UnsupportedTarget { optimization }) => {
                Some(*optimization)
            }
            Self::Liveness(_)
            | Self::LiveRanges(_)
            | Self::Legality(_)
            | Self::Rewrite(_)
            | Self::PreAllocation(_)
            | Self::StructuralRewrite(_)
            | Self::InvariantViolation(_)
            | Self::SimdLowering(_)
            | Self::UnsupportedComposition => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use optimization_core::{OptimizationWorkBudget, OptimizationWorkUsage};

    #[test]
    fn exhaustion_names_only_the_exceeded_axes_and_preserves_the_phase() {
        let budget = OptimizationWorkBudget::new(3, 4, 8, 2, 1).unwrap();
        let required = OptimizationWorkUsage {
            rule_evaluations: 3,
            candidates: 5,
            validation_steps: 9,
            ..Default::default()
        };
        let lowering = SelectedInstructionOptimizationError::Rewrite(
            OptimizedLiteralFoldCustodyError::SelectedLoweringBudgetExceeded { required, budget },
        );
        let allocation = SelectedInstructionOptimizationError::PreAllocation(
            OptimizedPreAllocationCustodyError::PreAllocationBudgetExceeded { required, budget },
        );
        for (phase, error) in [
            ("SelectedLowering", lowering),
            ("PreAllocation", allocation),
        ] {
            assert_eq!(
                error.to_string(),
                format!(
                    "{phase} exhausted its optimization budget, candidates required 5 (limit 4), validation steps required 9 (limit 8)"
                )
            );
        }
        assert!(
            !SelectedInstructionOptimizationError::UnsupportedComposition
                .to_string()
                .contains("exhausted")
        );
    }
}
