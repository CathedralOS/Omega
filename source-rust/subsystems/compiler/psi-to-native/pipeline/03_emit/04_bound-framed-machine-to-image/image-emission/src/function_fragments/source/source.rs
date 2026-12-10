pub(super) fn profile(
    source: &crate::object_input::ObjectEmissionInput,
) -> Option<target::TargetProfile> {
    source.emission_facts().physical.contracts.profile()
}

use super::Error;
use crate::object_input::ObjectEmissionInput;
use machine_code::function_metadata::FunctionTemporaryStack;
use machine_code::{FunctionFragmentEmissionPlan, FunctionTargetFrameLayout};
use semantic_vocabulary::MachineId;

mod stack_calls;

#[cfg(test)]
pub(super) use abstract_operations::requires_graph_storage_replay;
pub(super) use stack_calls::{CallStackEdge, stack_calls};

pub(super) fn fragments(source: &ObjectEmissionInput) -> &FunctionFragmentEmissionPlan {
    source.fragments()
}

/// The optimized program's function for `machine`, which must be unique.
pub(super) fn function_facts(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::publication::EmissionFunctionFacts, Error> {
    let mut functions = source
        .emission_facts()
        .semantic
        .program
        .functions
        .iter()
        .filter(|function| function.machine == machine);
    match (functions.next(), functions.next()) {
        (Some(function), None) => Ok(function),
        _ => Err(Error::Mismatch(
            "shared function has no unique current source",
        )),
    }
}

/// Callable reach was evaluated during preparation against the exact optimized
/// program and invocation roots; the driver carried the program entry's summary.
pub(super) fn callable_invocations(
    source: &ObjectEmissionInput,
) -> Result<&terminal_semantics::callable_values::ReachableCallableInvocations, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .execution()
        .map(target_vocabulary::NativeExecutionFacts::callable_invocations)
        .ok_or(Error::Mismatch(
            "current program has no prepared callable invocation context",
        ))
}

pub(super) fn publication_function(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::NativeFunctionPublication, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .publication()
        .function(machine)
        .ok_or(Error::Mismatch("current function has no publication facts"))
}

/// The target calling contract retained by the current physical program.
pub(super) fn function_abi(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<&target_vocabulary::function_abi::LegalizedFunctionAbi, Error> {
    source
        .emission_facts()
        .physical
        .contracts
        .function_abi(machine)
        .ok_or(Error::Mismatch(
            "shared function has no current calling contract",
        ))
}

pub(super) fn frame(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<Option<&FunctionTargetFrameLayout>, Error> {
    let layout = source.frame_layout();
    let mut rows = layout.functions.iter().filter(|row| row.machine == machine);
    match (rows.next(), rows.next()) {
        (Some(row), None) => Ok(Some(row)),
        _ => Err(Error::Mismatch(
            "shared frame has no unique function geometry",
        )),
    }
}

pub(super) fn fragment_metadata(
    source: &ObjectEmissionInput,
    machine: MachineId,
) -> Result<
    (
        Option<semantic_vocabulary::StructuralTypeId>,
        &target_vocabulary::TerminalPsiProvenance,
    ),
    Error,
> {
    let plan = fragments(source);
    if let Some(function) = plan.function(machine) {
        return Ok((function.attachment, &function.provenance));
    }
    Err(Error::Mismatch("missing placed fragment"))
}

pub(super) fn temporary_stack_index(
    rows: &[FunctionTemporaryStack],
    machine: MachineId,
) -> Result<usize, Error> {
    rows.binary_search_by_key(&machine, |row| row.machine)
        .map_err(|_| Error::Mismatch("missing selected function for temporary stack replay"))
}

fn ordered_temporary_stack_rows(
    mut rows: Vec<FunctionTemporaryStack>,
    duplicate: &'static str,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    rows.sort_unstable_by_key(|row| row.machine);
    if rows
        .windows(2)
        .any(|pair| pair[0].machine == pair[1].machine)
    {
        return Err(Error::Mismatch(duplicate));
    }
    Ok(rows)
}

pub(super) fn temporary_stack_bytes_by_function(
    source: &ObjectEmissionInput,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    ordered_temporary_stack_rows(
        source.emission_facts().physical.temporary_stack.clone(),
        "temporary stack plan repeats a function",
    )
}

pub(super) fn decoded_temporary_stack_bytes_by_function(
    source: &ObjectEmissionInput,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let mut peaks = ordered_temporary_stack_rows(
        source
            .emission_facts()
            .physical
            .cpu
            .functions
            .iter()
            .map(|function| FunctionTemporaryStack {
                machine: function.machine,
                byte_count: 0,
            })
            .collect(),
        "encoding instruction roster changed for temporary stack replay",
    )?;
    let mut rows = source.readback().instruction_effects.iter();
    let roster = &source.emission_facts().physical.cpu.instruction_roster;
    let mut seen = Vec::with_capacity(roster.len());
    for &(machine, instruction) in roster {
        let row = rows.next().ok_or(Error::Mismatch(
            "missing encoding row for temporary stack replay",
        ))?;
        if row.machine != machine
            || row.instruction != instruction
            || !insert_unique_sorted(&mut seen, (machine, instruction))
        {
            return Err(Error::Mismatch(
                "encoding instruction roster changed for temporary stack replay",
            ));
        }
        let index = temporary_stack_index(&peaks, machine)?;
        if let Some(effects) = row.effects() {
            let peak = &mut peaks[index].byte_count;
            *peak = (*peak).max(temporary_stack_peak(std::iter::once(effects)));
        }
    }
    if rows.next().is_some() {
        return Err(Error::Mismatch(
            "extra encoding row for temporary stack replay",
        ));
    }
    Ok(peaks)
}

fn insert_unique_sorted<T: Ord>(values: &mut Vec<T>, value: T) -> bool {
    if values.last().is_none_or(|last| *last < value) {
        values.push(value);
        return true;
    }
    match values.binary_search(&value) {
        Ok(_) => false,
        Err(index) => {
            values.insert(index, value);
            true
        }
    }
}

pub(super) fn replayed_temporary_stack_bytes_by_function(
    replay: &crate::FragmentReplay,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let originals = replay.original_encoding().ok_or(Error::Mismatch(
        "original physical instructions were not retained (ReplayUnavailable)",
    ))?;
    let encoding = &originals.encoding;
    temporary_stack_bytes_for_selected_functions(
        originals.physical.functions.iter(),
        encoding.rows(),
        encoding.encoded(),
    )
}

#[cfg(test)]
fn temporary_stack_bytes_for_function(
    machine: MachineId,
    selected: &selected_instructions::SelectedFunctions,
    rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<u32, Error> {
    selected.function(machine).ok_or(Error::Mismatch(
        "missing selected function for temporary stack replay",
    ))?;
    let peaks = temporary_stack_bytes_for_selected_functions(selected.iter(), rows, encoded)?;
    Ok(peaks[temporary_stack_index(&peaks, machine)?].byte_count)
}

fn temporary_stack_bytes_for_selected_functions<'function>(
    selected: impl IntoIterator<Item = &'function selected_instructions::SelectedFunction>,
    rows: &[machine_code::SelectedFormEncodingRow],
    encoded: &machine_code::SelectedFormEncodedRowStore,
) -> Result<Vec<FunctionTemporaryStack>, Error> {
    let mut encoded_rows = rows.iter();
    let mut peaks = Vec::new();
    let mut identities = Vec::new();
    let mut effects = Vec::new();
    for function in selected {
        identities.clear();
        effects.clear();
        for block in &function.blocks {
            for instruction in block.instructions.iter().chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            )) {
                let row = encoded_rows.next().ok_or(Error::Mismatch(
                    "missing encoding row for temporary stack replay",
                ))?;
                if row.instruction != instruction.id
                    || !insert_unique_sorted(&mut identities, row.instruction)
                {
                    return Err(Error::Mismatch(
                        "encoding instruction roster changed for temporary stack replay",
                    ));
                }
                if let Some(footprint) = encoded.footprint(row.footprint) {
                    effects.push(&footprint.encoded);
                }
            }
        }
        peaks.push(FunctionTemporaryStack {
            machine: function.machine,
            byte_count: temporary_stack_peak(effects.iter().copied()),
        });
    }
    if encoded_rows.next().is_some() {
        return Err(Error::Mismatch(
            "extra encoding row for temporary stack replay",
        ));
    }
    ordered_temporary_stack_rows(
        peaks,
        "encoding instruction roster changed for temporary stack replay",
    )
}

fn temporary_stack_peak<'effects>(
    effects: impl Iterator<Item = &'effects selected_instructions::MachineEncodedEffects>,
) -> u32 {
    effects
        .filter_map(|effects| match effects.stack {
            selected_instructions::MachineEncodedStackEffect::TemporaryBytesV1 {
                byte_count,
                ..
            } => Some(u32::from(byte_count)),
            _ => None,
        })
        .max()
        .unwrap_or(0)
}

#[cfg(test)]
mod tests;
