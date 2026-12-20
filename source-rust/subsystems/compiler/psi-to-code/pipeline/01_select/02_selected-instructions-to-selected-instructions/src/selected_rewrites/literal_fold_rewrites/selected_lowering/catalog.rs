// We define `SELECTED_LOWERING_RULE_CATALOG`, the single ordered table of all
// `SelectedLowering` optimizations. Catalog order is execution order: whole-
// program structural rewrites (scalar cleanup, acyclic call inlining, packed
// vector promotion, AEGraph search policies, reduction reassociation, and
// pressure-aware scheduling) run first, followed by the declarative literal-fold
// pair-rule rows that fold to a fixed point.
//
// `enabled_pair_rules_by_optimization` projects a `LiteralFoldPolicy` bitset
// onto its active `(Optimization, SelectedInstructionPairRule)` stream; unit
// tests live in `catalog/tests.rs`.

use optimization_core::{Optimization, OptimizationCatalogDescriptor, OptimizationPhaseMismatch};

use super::super::RegisterAllocationRuleTargetApplicability;
use super::{LiteralFoldPolicy, SelectedInstructionPairRule};
use crate::selected_rewrites::structural_rewrites::StructuralRewrite;

/// A pair-rule row names its literal folds; a structural row names the
/// whole-program rewrite that runs before them and has no pairs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct SelectedLoweringRuleCatalogPayload {
    target: RegisterAllocationRuleTargetApplicability,
    policy: LiteralFoldPolicy,
    pairs: &'static [SelectedInstructionPairRule],
    structural: Option<StructuralRewrite>,
}

impl SelectedLoweringRuleCatalogPayload {
    receipt_accessor_rows!(SelectedLoweringRuleCatalogPayload {
        policy: LiteralFoldPolicy,
        pairs: &'static [SelectedInstructionPairRule],
        structural: Option<StructuralRewrite>,
    });
}

pub(crate) type SelectedLoweringRuleCatalogEntry =
    OptimizationCatalogDescriptor<SelectedLoweringRuleCatalogPayload>;

const fn row(
    optimization: Optimization,
    policy: LiteralFoldPolicy,
    pairs: &'static [SelectedInstructionPairRule],
) -> SelectedLoweringRuleCatalogEntry {
    SelectedLoweringRuleCatalogEntry::new(
        optimization,
        SelectedLoweringRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            policy,
            pairs,
            structural: None,
        },
    )
}

/// Target applicability of a structural row is the rewrite's own
/// (`StructuralRewrite::supports`), checked before dispatch.
const fn structural_row(
    optimization: Optimization,
    rewrite: StructuralRewrite,
) -> SelectedLoweringRuleCatalogEntry {
    SelectedLoweringRuleCatalogEntry::new(
        optimization,
        SelectedLoweringRuleCatalogPayload {
            target: RegisterAllocationRuleTargetApplicability::TargetIndependent,
            policy: LiteralFoldPolicy::empty(),
            pairs: &[],
            structural: Some(rewrite),
        },
    )
}

/// Catalog order is execution order: the structural rewrites run first,
/// scalar cleanup, inlining before promotion, then the pair rules fold to a fixed point.
pub(crate) const SELECTED_LOWERING_RULE_CATALOG: [SelectedLoweringRuleCatalogEntry; 33] = [
    structural_row(
        Optimization::SelectedScalarCleanup,
        StructuralRewrite::ScalarCleanup,
    ),
    structural_row(
        Optimization::SelectedAcyclicCallInlining,
        StructuralRewrite::AcyclicCallInlining,
    ),
    structural_row(
        Optimization::SelectedPackedVectorPromotion,
        StructuralRewrite::PackedVectorPromotion,
    ),
    structural_row(
        Optimization::SelectedBoundedExactExtraction,
        StructuralRewrite::GraphSearch(crate::aegraph::dp_extract::SearchPolicy {
            exact: true,
            revisit: false,
            extended: false,
            lookback: false,
        }),
    ),
    structural_row(
        Optimization::SelectedPlacementRevisiting,
        StructuralRewrite::GraphSearch(crate::aegraph::dp_extract::SearchPolicy {
            exact: false,
            revisit: true,
            extended: false,
            lookback: false,
        }),
    ),
    structural_row(
        Optimization::SelectedExtendedSearchBudget,
        StructuralRewrite::GraphSearch(crate::aegraph::dp_extract::SearchPolicy {
            exact: false,
            revisit: false,
            extended: true,
            lookback: false,
        }),
    ),
    structural_row(
        Optimization::SelectedRegionLookback,
        StructuralRewrite::GraphSearch(crate::aegraph::dp_extract::SearchPolicy {
            exact: false,
            revisit: false,
            extended: false,
            lookback: true,
        }),
    ),
    structural_row(
        Optimization::SelectedReductionReassociation,
        StructuralRewrite::ReductionReassociation,
    ),
    structural_row(
        Optimization::SelectedLoopOptimization,
        StructuralRewrite::LoopOptimization,
    ),
    structural_row(
        Optimization::SelectedPressureAwareScheduling,
        StructuralRewrite::PressureAwareScheduling,
    ),
    row(
        Optimization::SelectedIncomingU12ExactAddImmediate,
        LiteralFoldPolicy::EXACT_ADD,
        &[
            SelectedInstructionPairRule::EXACT_ADD_IMMEDIATE_U12,
            SelectedInstructionPairRule::EXACT_ADD_LEFT_IMMEDIATE_U12,
        ],
    ),
    row(
        Optimization::SelectedIncomingU12ExactSubtractImmediate,
        LiteralFoldPolicy::EXACT_SUBTRACT,
        &[SelectedInstructionPairRule::EXACT_SUBTRACT_IMMEDIATE_U12],
    ),
    row(
        Optimization::SelectedIncomingU12CompareImmediate,
        LiteralFoldPolicy::COMPARE,
        &[
            SelectedInstructionPairRule::COMPARE_IMMEDIATE_U12,
            SelectedInstructionPairRule::COMPARE_LEFT_IMMEDIATE_U12,
            SelectedInstructionPairRule::COMPARE_ZERO,
            SelectedInstructionPairRule::COMPARE_LEFT_ZERO,
        ],
    ),
    row(
        Optimization::SelectedIncomingLiteralExtensionElimination,
        LiteralFoldPolicy::EXTENSION,
        &SelectedInstructionPairRule::EXTENSION_LITERAL_FOLDS,
    ),
    row(
        Optimization::SelectedIncomingU12Load8IndexedOffset,
        LiteralFoldPolicy::LOAD8_INDEXED,
        &[SelectedInstructionPairRule::LOAD8_INDEXED_U12],
    ),
    row(
        Optimization::SelectedIncomingLiteralCopyMaterialization,
        LiteralFoldPolicy::COPY,
        &[SelectedInstructionPairRule::COPY_LITERAL_FOLD],
    ),
    row(
        Optimization::SelectedIncomingU12ByteViewAddressOffset,
        LiteralFoldPolicy::BYTE_VIEW_ADDRESS,
        &[
            SelectedInstructionPairRule::BYTE_VIEW_ADDRESS_OFFSET_U12,
            SelectedInstructionPairRule::BYTE_VIEW_ADDRESS_BACKING_U12,
        ],
    ),
    row(
        Optimization::SelectedIncomingExactDivideIdentityCopy,
        LiteralFoldPolicy::EXACT_DIVIDE,
        &[SelectedInstructionPairRule::EXACT_DIVIDE_ONE_COPY],
    ),
    row(
        Optimization::SelectedIncomingWrappingRemainderOneZeroMaterialization,
        LiteralFoldPolicy::WRAPPING_REMAINDER,
        &[SelectedInstructionPairRule::WRAPPING_REMAINDER_ONE_MATERIALIZE],
    ),
    row(
        Optimization::SelectedIncomingBitwiseAndZeroMaterialization,
        LiteralFoldPolicy::BITWISE_AND_ZERO,
        &SelectedInstructionPairRule::BITWISE_AND_ZERO_FOLDS,
    ),
    row(
        Optimization::SelectedIncomingBitwiseXorZeroIdentityCopy,
        LiteralFoldPolicy::BITWISE_XOR_ZERO,
        &SelectedInstructionPairRule::BITWISE_XOR_ZERO_COPIES,
    ),
    row(
        Optimization::SelectedIncomingWrappingAddZeroIdentityCopy,
        LiteralFoldPolicy::WRAPPING_ADD_ZERO,
        &SelectedInstructionPairRule::WRAPPING_ADD_ZERO_COPIES,
    ),
    row(
        Optimization::SelectedIncomingBitwiseAndOnesIdentityCopy,
        LiteralFoldPolicy::BITWISE_AND_ONES,
        &SelectedInstructionPairRule::BITWISE_AND_ONES_COPIES,
    ),
    row(
        Optimization::SelectedIncomingWrappingRemainderZeroDividendZeroMaterialization,
        LiteralFoldPolicy::WRAPPING_REMAINDER_ZERO,
        &[SelectedInstructionPairRule::WRAPPING_REMAINDER_ZERO_DIVIDEND_MATERIALIZE],
    ),
    row(
        Optimization::SelectedIncomingExactDivideZeroDividendZeroMaterialization,
        LiteralFoldPolicy::EXACT_DIVIDE_ZERO,
        &[SelectedInstructionPairRule::EXACT_DIVIDE_ZERO_DIVIDEND_MATERIALIZE],
    ),
    row(
        Optimization::SelectedIncomingSaturatingAddZeroIdentityCopy,
        LiteralFoldPolicy::SATURATING_ADD_ZERO,
        &SelectedInstructionPairRule::SATURATING_ADD_ZERO_COPIES,
    ),
    row(
        Optimization::SelectedIncomingSaturatingSubtractZeroIdentityCopy,
        LiteralFoldPolicy::SATURATING_SUBTRACT_ZERO,
        &SelectedInstructionPairRule::SATURATING_SUBTRACT_ZERO_COPIES,
    ),
    row(
        Optimization::SelectedIncomingSaturatingDivideOneIdentityCopy,
        LiteralFoldPolicy::SATURATING_DIVIDE_ONE,
        &SelectedInstructionPairRule::SATURATING_DIVIDE_ONE_COPIES,
    ),
    row(
        Optimization::SelectedIncomingSaturatingDivideZeroDividendZeroMaterialization,
        LiteralFoldPolicy::SATURATING_DIVIDE_ZERO,
        &SelectedInstructionPairRule::SATURATING_DIVIDE_ZERO_DIVIDEND_MATERIALIZATIONS,
    ),
    row(
        Optimization::SelectedIncomingSaturatingSubtractZeroMinuendZeroMaterialization,
        LiteralFoldPolicy::SATURATING_SUBTRACT_ZERO_MINUEND,
        &SelectedInstructionPairRule::SATURATING_SUBTRACT_ZERO_MINUEND_MATERIALIZATIONS,
    ),
    row(
        Optimization::SelectedIncomingSaturatingAddUpperBoundMaterialization,
        LiteralFoldPolicy::SATURATING_ADD_UPPER_BOUND,
        &SelectedInstructionPairRule::SATURATING_ADD_UPPER_BOUND_MATERIALIZATIONS,
    ),
    row(
        Optimization::SelectedIncomingWrappingRemainderMinusOneZeroMaterialization,
        LiteralFoldPolicy::WRAPPING_REMAINDER_MINUS_ONE,
        &[SelectedInstructionPairRule::WRAPPING_REMAINDER_MINUS_ONE_MATERIALIZE],
    ),
    row(
        Optimization::SelectedIncomingSaturatingSubtractUpperBoundSubtrahendZeroMaterialization,
        LiteralFoldPolicy::SATURATING_SUBTRACT_UPPER_BOUND,
        &SelectedInstructionPairRule::SATURATING_SUBTRACT_UPPER_BOUND_MATERIALIZATIONS,
    ),
];

/// The enabled pair rules, each with the optimization whose catalog row enables it.
pub(crate) fn enabled_pair_rules_by_optimization(
    policy: LiteralFoldPolicy,
) -> impl Iterator<Item = (Optimization, SelectedInstructionPairRule)> {
    SELECTED_LOWERING_RULE_CATALOG
        .into_iter()
        .filter(move |entry| policy.contains(entry.payload().policy()))
        .flat_map(|entry| {
            let optimization = entry.optimization();
            entry
                .payload()
                .pairs()
                .iter()
                .map(move |rule| (optimization, *rule))
        })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum SelectedLoweringRuleCatalogError {
    WrongPhase(OptimizationPhaseMismatch),
    MissingSelection,
    UnsupportedSelection(Optimization),
}

#[cfg(test)]
mod tests;
