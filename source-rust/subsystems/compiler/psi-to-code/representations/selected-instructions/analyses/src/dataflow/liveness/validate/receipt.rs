// Stamps a `LivenessValidationReceipt` from a computed `LivenessPlan` to construct `ValidatedLiveness`.

use crate::liveness::{LivenessValidationReceipt, ValidatedLiveness};
use selected_instructions::LivenessPlan;

pub(crate) fn admit_validated_liveness(plan: LivenessPlan) -> ValidatedLiveness {
    let receipt = LivenessValidationReceipt {
        optimization_unit: plan.optimization_unit,
        work_schedule: plan.work_schedule,
    };
    ValidatedLiveness {
        plan: plan.into(),
        receipt,
    }
}
