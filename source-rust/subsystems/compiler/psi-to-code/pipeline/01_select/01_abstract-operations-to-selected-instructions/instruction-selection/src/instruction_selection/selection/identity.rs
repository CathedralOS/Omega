// Projects the preparation receipt from a `BoundExecutionPlan` into a
// `SelectedInstructionValidationReceipt` for downstream validation.

use crate::input::BoundExecutionPlan;
use crate::instruction_selection::selection::model::SelectedInstructionValidationReceipt;

pub(crate) fn receipt(legalized: &BoundExecutionPlan<'_>) -> SelectedInstructionValidationReceipt {
    let preparation = legalized.receipt();
    SelectedInstructionValidationReceipt {
        optimization_unit: preparation.optimization_unit(),
        work_schedule: preparation.work_schedule(),
    }
}
