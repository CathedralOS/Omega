// Builds the pressure-phase and completed custody receipts for staged
// active-resident rematerialization.

use crate::allocation::AssignedRegisterHomes;
use crate::allocation::ValidatedPressureRematerialization;
use selected_instruction_analyses::{
    ValidatedAllocationLegality, ValidatedRecoveryClassifications, ValidatedSpillChoices,
};

use selected_instruction_analyses::StagedOptimizedAllocationLegalityCustodyReceipt;

use super::{
    StagedOptimizedActiveResidentRematerializationCustodyReceipt,
    StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt,
};

pub(crate) fn pressure_custody_receipt(
    source: StagedOptimizedAllocationLegalityCustodyReceipt,
    choices: &ValidatedSpillChoices,
    classifications: &ValidatedRecoveryClassifications,
    rematerialization: &ValidatedPressureRematerialization,
    legality: &ValidatedAllocationLegality,
) -> StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt {
    StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt {
        source,
        choice_policy: choices.receipt().policy(),
        choice_usage: choices.receipt().usage(),
        classification_policy: classifications.receipt().policy(),
        classification_usage: classifications.receipt().usage(),
        rematerialization_policy: rematerialization.receipt().policy(),
        rematerialization_usage: rematerialization.receipt().usage(),
        budget: rematerialization.plan().budget,
        function_count: rematerialization.receipt().function_count(),
        virtual_register_count: legality.receipt().virtual_register_count(),
        applied_count: rematerialization.receipt().applied_count(),
        rewritten_use_count: rematerialization.receipt().rewritten_use_count(),
    }
}

pub(crate) fn custody_receipt(
    prefix: StagedOptimizedActiveResidentRematerializationPressureCustodyReceipt,
    homes: &AssignedRegisterHomes,
) -> StagedOptimizedActiveResidentRematerializationCustodyReceipt {
    StagedOptimizedActiveResidentRematerializationCustodyReceipt {
        prefix,
        assignment_count: homes.receipt().assignment_count(),
    }
}
