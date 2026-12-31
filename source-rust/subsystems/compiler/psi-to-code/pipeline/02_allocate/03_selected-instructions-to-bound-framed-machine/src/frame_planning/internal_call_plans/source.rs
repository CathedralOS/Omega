// Machine-keyed lookup helpers over frame layouts, emission function facts, and calling contracts for internal-call planning.

use super::{Error, MachineId, PlanningSource};
// Probe `machine.get() - 1` first for 1-based dense machine tables before
// falling back to binary search (when sorted) or a uniqueness scan (when unsorted).
fn find_unique_by_machine<T>(
    rows: &[T],
    strictly_sorted: bool,
    machine: MachineId,
    key: impl Fn(&T) -> MachineId,
) -> Option<&T> {
    if strictly_sorted {
        if let Some(direct_index) = (machine.get() as usize).checked_sub(1)
            && let Some(row) = rows.get(direct_index)
            && key(row) == machine
        {
            return Some(row);
        }
        return rows
            .binary_search_by_key(&machine, key)
            .ok()
            .map(|row_index| &rows[row_index]);
    }
    let mut matching = rows.iter().filter(|row| key(row) == machine);
    match (matching.next(), matching.next()) {
        (Some(row), None) => Some(row),
        _ => None,
    }
}

pub(super) fn frame<'a>(
    source: &'a PlanningSource<'_>,
    machine: MachineId,
) -> Result<Option<&'a machine_code::FunctionTargetFrameLayout>, Error> {
    match source.frames {
        super::FrameLookup::Single(frame) => {
            if frame.machine == machine {
                Ok(Some(frame))
            } else {
                Err(Error::Mismatch(
                    "shared frame has no unique function geometry",
                ))
            }
        }
        super::FrameLookup::Slice {
            functions,
            strictly_sorted,
        } => find_unique_by_machine(functions, strictly_sorted, machine, |row| row.machine)
            .map(Some)
            .ok_or(Error::Mismatch(
                "shared frame has no unique function geometry",
            )),
    }
}
pub(super) fn function_facts<'a>(
    source: &'a PlanningSource<'_>,
    machine: MachineId,
) -> Result<&'a target_vocabulary::publication::EmissionFunctionFacts, Error> {
    let original = source.contracts.original_machine(machine);
    find_unique_by_machine(
        &source.semantic.functions,
        source.semantic_strictly_sorted,
        original,
        |row| row.machine,
    )
    .ok_or(Error::Mismatch(
        "shared function has no unique current source",
    ))
}
pub(super) fn function_abi<'a>(
    source: &'a PlanningSource<'_>,
    machine: MachineId,
) -> Result<&'a target_vocabulary::function_abi::LegalizedFunctionAbi, Error> {
    source
        .contracts
        .function_abi(machine)
        .ok_or(Error::Mismatch(
            "shared function has no current calling contract",
        ))
}
pub(super) fn call_target_matches(
    source: &PlanningSource<'_>,
    expected: operation_operands::calls::AbstractCallTarget,
    actual: target_vocabulary::AbstractCallTarget,
) -> bool {
    match (expected, actual) {
        (
            operation_operands::calls::AbstractCallTarget::Machine(expected),
            target_vocabulary::AbstractCallTarget::Machine(actual),
        ) => expected == source.contracts.original_machine(actual),
        _ => false,
    }
}
