use super::{Error, MachineId, PlanningSource};
pub(super) fn frame<'a>(
    source: &'a PlanningSource<'_>,
    machine: MachineId,
) -> Result<Option<&'a machine_code::FunctionTargetFrameLayout>, Error> {
    let mut rows = source
        .frames
        .functions
        .iter()
        .filter(|row| row.machine == machine);
    match (rows.next(), rows.next()) {
        (Some(row), None) => Ok(Some(row)),
        _ => Err(Error::Mismatch(
            "shared frame has no unique function geometry",
        )),
    }
}
pub(super) fn function_facts<'a>(
    source: &'a PlanningSource<'_>,
    machine: MachineId,
) -> Result<&'a target_vocabulary::publication::EmissionFunctionFacts, Error> {
    let mut rows = source
        .semantic
        .functions
        .iter()
        .filter(|row| row.machine == machine);
    match (rows.next(), rows.next()) {
        (Some(row), None) => Ok(row),
        _ => Err(Error::Mismatch(
            "shared function has no unique current source",
        )),
    }
}
pub(super) fn function_abi<'a>(
    source: &'a PlanningSource<'_>,
    machine: MachineId,
) -> Result<&'a target_vocabulary::function_abi::LegalizedFunctionAbi, Error> {
    source
        .program
        .contracts
        .function_abi(machine)
        .ok_or(Error::Mismatch(
            "shared function has no current calling contract",
        ))
}
pub(super) fn call_target_matches(
    expected: operation_operands::calls::AbstractCallTarget,
    actual: target_vocabulary::NativeCallTarget,
) -> bool {
    match (expected, actual) {
        (
            operation_operands::calls::AbstractCallTarget::Machine(expected),
            target_vocabulary::NativeCallTarget::Machine(actual),
        ) => expected == actual,
        (
            operation_operands::calls::AbstractCallTarget::Dynamic {
                selector,
                interface,
                slot,
            },
            target_vocabulary::NativeCallTarget::Dynamic {
                selector: other,
                interface: other_interface,
                slot: other_slot,
            },
        ) => selector == other && interface == other_interface && slot == other_slot,
        _ => false,
    }
}
