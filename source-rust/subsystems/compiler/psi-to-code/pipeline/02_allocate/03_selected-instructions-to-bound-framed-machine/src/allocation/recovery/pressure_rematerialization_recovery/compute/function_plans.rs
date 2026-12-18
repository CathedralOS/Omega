// Walks functions in lockstep across selected code, live ranges, and recovery classifications to derive and apply actions.

use register_model::RegisterInstructionConstraint;
use selected_instructions::SelectedInstructionPlan;

use crate::allocation::{
    FunctionPressureRematerialization, PressureRematerializationError,
    PressureRematerializationPolicy,
};
use register_homes::RecoveryClassificationPlan;
use selected_instructions::LiveRangePlan;

use super::{application, candidate_action, selected_structure};

pub(crate) fn build_functions(
    selected: &SelectedInstructionPlan,
    ranges: &LiveRangePlan,
    recovery: &RecoveryClassificationPlan,
    row: &RegisterInstructionConstraint,
    policy: PressureRematerializationPolicy,
) -> Result<
    (
        Vec<FunctionPressureRematerialization>,
        SelectedInstructionPlan,
    ),
    PressureRematerializationError,
> {
    let mut transformed = selected.clone();
    let mut functions = Vec::with_capacity(transformed.functions.len());
    for index in 0..transformed.functions.len() {
        let source = &selected.functions[index];
        let range_function = ranges
            .functions
            .get(index)
            .ok_or(PressureRematerializationError::FunctionMismatch { function: index })?;
        let recovery_function = recovery
            .functions
            .get(index)
            .ok_or(PressureRematerializationError::FunctionMismatch { function: index })?;
        if source.machine != range_function.machine || source.machine != recovery_function.machine {
            return Err(PressureRematerializationError::FunctionMismatch { function: index });
        }
        selected_structure::validate_dense(index, source)?;
        let action = match &recovery_function.classification {
            None => None,
            Some(candidate) => {
                candidate_action::derive(index, source, range_function, candidate, row, policy)?
            }
        };
        if let Some(action) = &action {
            application::apply(index, &mut transformed.functions[index], action, row)?;
        }
        functions.push(FunctionPressureRematerialization {
            machine: source.machine,
            action,
        });
    }
    Ok((functions, transformed))
}
