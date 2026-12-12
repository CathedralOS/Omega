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
    UnsupportedComposition,
}

failed_display!(
    SelectedInstructionOptimizationError,
    "selected-instruction optimization failed"
);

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
            | Self::UnsupportedComposition => None,
        }
    }
}
