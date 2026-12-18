// Aggregates the phase-specific selected-instruction rule catalogs into
// `SELECTED_STAGE_RULE_CATALOG` for phase-scoped membership lookups.

use optimization_core::{Optimization, OptimizationExecutionPhase};

use selected_instruction_analyses::{
    ALLOCATION_RECOVERY_RULE_CATALOG, AllocationRecoveryRuleCatalogEntry,
};

use super::{
    PRE_ALLOCATION_RULE_CATALOG, PreAllocationRuleCatalogEntry, SELECTED_LOWERING_RULE_CATALOG,
    SelectedLoweringRuleCatalogEntry,
};

#[derive(Debug, Clone, Copy)]
pub(crate) enum SelectedStageRuleRows {
    SelectedLowering(&'static [SelectedLoweringRuleCatalogEntry]),
    PreAllocation(&'static [PreAllocationRuleCatalogEntry]),
    AllocationRecovery(&'static [AllocationRecoveryRuleCatalogEntry]),
}

impl SelectedStageRuleRows {
    pub fn contains(&self, optimization: Optimization) -> bool {
        match self {
            Self::SelectedLowering(rows) => rows
                .iter()
                .any(|entry| entry.optimization() == optimization),
            Self::PreAllocation(rows) => rows
                .iter()
                .any(|entry| entry.optimization() == optimization),
            Self::AllocationRecovery(rows) => rows
                .iter()
                .any(|entry| entry.optimization() == optimization),
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct SelectedStageRuleCatalogSlice {
    phase: OptimizationExecutionPhase,
    rows: SelectedStageRuleRows,
}

impl SelectedStageRuleCatalogSlice {
    pub const fn new(phase: OptimizationExecutionPhase, rows: SelectedStageRuleRows) -> Self {
        Self { phase, rows }
    }

    receipt_accessor_rows!(ref SelectedStageRuleCatalogSlice {
        phase: OptimizationExecutionPhase,
        rows: SelectedStageRuleRows,
    });
}

pub(crate) const SELECTED_STAGE_RULE_CATALOG: [SelectedStageRuleCatalogSlice; 3] = [
    SelectedStageRuleCatalogSlice::new(
        OptimizationExecutionPhase::SelectedLowering,
        SelectedStageRuleRows::SelectedLowering(&SELECTED_LOWERING_RULE_CATALOG),
    ),
    SelectedStageRuleCatalogSlice::new(
        OptimizationExecutionPhase::PreAllocation,
        SelectedStageRuleRows::PreAllocation(&PRE_ALLOCATION_RULE_CATALOG),
    ),
    SelectedStageRuleCatalogSlice::new(
        OptimizationExecutionPhase::AllocationRecovery,
        SelectedStageRuleRows::AllocationRecovery(&ALLOCATION_RECOVERY_RULE_CATALOG),
    ),
];

pub(crate) fn selected_stage_rule_rows(
    phase: OptimizationExecutionPhase,
) -> Option<SelectedStageRuleRows> {
    SELECTED_STAGE_RULE_CATALOG
        .iter()
        .find(|slice| slice.phase() == phase)
        .map(|slice| slice.rows())
}

pub(crate) fn selected_stage_catalog_contains(
    phase: OptimizationExecutionPhase,
    optimization: Optimization,
) -> bool {
    selected_stage_rule_rows(phase).is_some_and(|rows| rows.contains(optimization))
}
