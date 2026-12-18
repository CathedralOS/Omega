// Registers the 10 pre-allocation rewrite rules in `PRE_ALLOCATION_RULE_CATALOG`,
// pairing each `Optimization` with its `PreAllocationPolicy` bit and candidate surface.

use optimization_core::{Optimization, OptimizationCatalogDescriptor, OptimizationPhaseMismatch};

use super::PreAllocationPolicy;
use super::execution::{
    PreAllocationCandidateSurface, PreAllocationRuleAdmission, address_fold_candidate,
    constant_boolean_candidate, constant_branch_candidate, copied_call_operand_candidate,
    copy_removal_candidate, dead_compare_candidate, equivalent_compare_candidate,
    extension_removal_candidate, is_boolean_reader, is_branch_reader, is_call_consumer,
    is_compare_publisher, is_copy_i64, is_extension_candidate, is_fold_consumer, is_load_candidate,
    redundant_compare_candidate, stored_load_forwarding_candidate,
};

#[derive(Debug, Clone, Copy)]
pub(crate) struct PreAllocationRuleCatalogPayload {
    policy: PreAllocationPolicy,
    admission: PreAllocationRuleAdmission,
}

impl PreAllocationRuleCatalogPayload {
    receipt_accessor_rows!(PreAllocationRuleCatalogPayload {
        policy: PreAllocationPolicy,
    });

    pub const fn admission(&self) -> &PreAllocationRuleAdmission {
        &self.admission
    }
}

pub(crate) type PreAllocationRuleCatalogEntry =
    OptimizationCatalogDescriptor<PreAllocationRuleCatalogPayload>;

const fn row(
    optimization: Optimization,
    policy: PreAllocationPolicy,
    admission: PreAllocationRuleAdmission,
) -> PreAllocationRuleCatalogEntry {
    PreAllocationRuleCatalogEntry::new(
        optimization,
        PreAllocationRuleCatalogPayload { policy, admission },
    )
}

pub(crate) const PRE_ALLOCATION_RULE_CATALOG: [PreAllocationRuleCatalogEntry; 10] = [
    row(
        Optimization::SelectedSameBlockCopyI64Removal,
        PreAllocationPolicy::SAME_BLOCK_COPY_I64,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_copy_i64),
            copy_removal_candidate,
        ),
    ),
    row(
        Optimization::SelectedRedundantExtensionRemoval,
        PreAllocationPolicy::REDUNDANT_EXTENSION,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_extension_candidate),
            extension_removal_candidate,
        ),
    ),
    row(
        Optimization::SelectedAddressOffsetFold,
        PreAllocationPolicy::ADDRESS_FOLD,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_fold_consumer),
            address_fold_candidate,
        ),
    ),
    row(
        Optimization::SelectedConstantBooleanFold,
        PreAllocationPolicy::CONSTANT_BOOLEAN,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_boolean_reader),
            constant_boolean_candidate,
        ),
    ),
    row(
        Optimization::SelectedConstantBranchFold,
        PreAllocationPolicy::CONSTANT_BRANCH,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::terminator(is_branch_reader),
            constant_branch_candidate,
        ),
    ),
    row(
        Optimization::SelectedDeadCompareRemoval,
        PreAllocationPolicy::DEAD_COMPARE,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_compare_publisher),
            dead_compare_candidate,
        ),
    ),
    row(
        Optimization::SelectedRedundantCompareRemoval,
        PreAllocationPolicy::REDUNDANT_COMPARE,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_compare_publisher),
            redundant_compare_candidate,
        ),
    ),
    row(
        Optimization::SelectedEquivalentCompareRemoval,
        PreAllocationPolicy::EQUIVALENT_COMPARE,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_compare_publisher),
            equivalent_compare_candidate,
        ),
    ),
    row(
        Optimization::SelectedCopiedCallOperandFold,
        PreAllocationPolicy::COPIED_CALL_OPERAND,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_call_consumer),
            copied_call_operand_candidate,
        ),
    ),
    row(
        Optimization::SelectedStoredLoadForwarding,
        PreAllocationPolicy::STORED_LOAD_FORWARDING,
        PreAllocationRuleAdmission::new(
            PreAllocationCandidateSurface::body(is_load_candidate),
            stored_load_forwarding_candidate,
        ),
    ),
];

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PreAllocationRuleCatalogError {
    WrongPhase(OptimizationPhaseMismatch),
    MissingSelection,
    UnsupportedSelection(Optimization),
}
