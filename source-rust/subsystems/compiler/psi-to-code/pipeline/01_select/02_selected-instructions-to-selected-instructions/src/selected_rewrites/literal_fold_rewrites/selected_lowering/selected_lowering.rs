// Entry point for the `SelectedLowering` optimization phase. We validate that the caller's
// `OptimizationPhaseSelections` target `SelectedLowering`, fold every enabled entry in
// `SELECTED_LOWERING_RULE_CATALOG` into a single `LiteralFoldPolicy`, and re-export the
// catalog and `literal_fold` driver to `selected_rewrites`.

pub(crate) mod catalog;
#[path = "literal_fold/literal_fold.rs"]
pub(crate) mod literal_fold;

use optimization_core::{
    OptimizationExecutionPhase, OptimizationPhaseSelections, OptimizationSelections,
};

pub(crate) use catalog::{
    SELECTED_LOWERING_RULE_CATALOG, SelectedLoweringRuleCatalogEntry,
    SelectedLoweringRuleCatalogError, enabled_pair_rules_by_optimization,
};
pub use literal_fold::ValidatedLiteralFold;
pub(crate) use literal_fold::fold_selected_incoming_literal;
pub(crate) use literal_fold::{
    FunctionLiteralFold, LiteralFoldAction, LiteralFoldError, LiteralFoldPlan, LiteralFoldPolicy,
    LiteralFoldValidationReceipt, PairResultDisposition, PairUnitDefRelation,
    SelectedInstructionPairRule,
};

pub(crate) fn resolve_selected_lowering_rules(
    selections: &OptimizationPhaseSelections,
) -> Result<(OptimizationSelections, LiteralFoldPolicy), SelectedLoweringRuleCatalogError> {
    let phase = super::required_stage_phase(
        selections,
        OptimizationExecutionPhase::SelectedLowering,
        SelectedLoweringRuleCatalogError::WrongPhase,
        || SelectedLoweringRuleCatalogError::MissingSelection,
        SelectedLoweringRuleCatalogError::UnsupportedSelection,
    )?;
    let policy = SELECTED_LOWERING_RULE_CATALOG
        .iter()
        .filter(|entry| phase.contains(entry.optimization()))
        .fold(LiteralFoldPolicy::empty(), |policy, entry| {
            policy.union(entry.payload().policy())
        });
    Ok((phase, policy))
}
