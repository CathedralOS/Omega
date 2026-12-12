/*
We project placed native text sections (`StagedOptimizedFixedFrameTextSection`) into per-machine entry offsets and canonical instruction regions (`NativeCodeLayout`) to answer `code_layout<Machine>()` queries. We collect every non-empty instruction span and applied frame prologue/epilogue span attributed to the requested `MachineId`, verify that function-relative and section-relative coordinates agree within the fragment's byte envelope, and coalesce only overlapping or directly adjacent spans so unattributed gaps, padding, and transitive callees remain excluded.
*/

use machine_code::{FunctionAppliedFrameProtocol, PlacedFunctionFragment};
use selected_instructions::SelectedImageAddressReference;
use semantic_vocabulary::MachineId;
use std::sync::Arc;

use machine_code::code_layout::{NativeCodeLayout, NativeCodeLayoutError, NativeCodeRegion};

fn build_machine_index<T>(
    items: &[T],
    machine_of: impl Fn(&T) -> MachineId,
) -> Vec<(MachineId, usize)> {
    let mut entries = items
        .iter()
        .enumerate()
        .map(|(item_index, item)| (machine_of(item), item_index))
        .collect::<Vec<_>>();
    if entries.len() > 1 && !entries.is_sorted_by_key(|&(machine, _)| machine) {
        entries.sort_unstable_by_key(|&(machine, _)| machine);
    }
    entries
}

fn lookup_unique_by_machine(
    entries: &[(MachineId, usize)],
    machine: MachineId,
) -> Result<Option<usize>, NativeCodeLayoutError> {
    let start_index = entries.partition_point(|&(candidate, _)| candidate < machine);
    let Some(&(found_machine, item_index)) = entries.get(start_index) else {
        return Ok(None);
    };
    if found_machine != machine {
        return Ok(None);
    }
    if entries
        .get(start_index + 1)
        .is_some_and(|&(next_machine, _)| next_machine == machine)
    {
        return Err(NativeCodeLayoutError::AmbiguousRealization(machine));
    }
    Ok(Some(item_index))
}

pub(crate) fn requested_native_code_layouts(
    text: &machine_code::RelocationFreeTextSectionPlacement,
    frames: &[FunctionAppliedFrameProtocol],
) -> Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError> {
    if text.unresolved_image_addresses.is_empty() {
        return Ok(Arc::from([]));
    }
    let mut layouts = Vec::<NativeCodeLayout>::new();
    let mut seen_machines = Vec::<MachineId>::new();
    let mut functions_by_machine: Option<Vec<(MachineId, usize)>> = None;
    let mut frames_by_machine: Option<Vec<(MachineId, usize)>> = None;
    for address in &text.unresolved_image_addresses {
        let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference else {
            continue;
        };
        let Err(insert_index) = seen_machines.binary_search(&machine) else {
            continue;
        };
        seen_machines.insert(insert_index, machine);
        let functions_index = functions_by_machine.get_or_insert_with(|| {
            build_machine_index(&text.functions, |fragment| fragment.machine)
        });
        let frames_index = frames_by_machine
            .get_or_insert_with(|| build_machine_index(frames, |frame| frame.machine));
        layouts.push(describe_native_code_layout_from_records(
            text,
            frames,
            functions_index,
            frames_index,
            machine,
        )?);
    }
    Ok(layouts.into())
}

fn describe_native_code_layout_from_records(
    text: &machine_code::RelocationFreeTextSectionPlacement,
    applied_frames: &[FunctionAppliedFrameProtocol],
    functions_by_machine: &[(MachineId, usize)],
    frames_by_machine: &[(MachineId, usize)],
    machine: MachineId,
) -> Result<NativeCodeLayout, NativeCodeLayoutError> {
    let fragment_index = lookup_unique_by_machine(functions_by_machine, machine)?
        .ok_or(NativeCodeLayoutError::UnavailableRealization(machine))?;
    let fragment = &text.functions[fragment_index];
    let entry = fragment.section_offset;
    let frame_index = lookup_unique_by_machine(frames_by_machine, machine)?
        .ok_or(NativeCodeLayoutError::MissingFrameAttribution(machine))?;
    let frame = &applied_frames[frame_index];
    let span_capacity = fragment
        .blocks
        .iter()
        .map(|block| block.instructions.len())
        .sum::<usize>()
        + 1
        + frame.epilogues.len();
    let mut regions = Vec::with_capacity(span_capacity);
    append_fragment_spans(fragment, frame, text.byte_count, &mut regions)?;
    let regions = canonical_regions(machine, regions)?;
    let entry_covered = regions
        .partition_point(|region| region.section_offset <= entry)
        .checked_sub(1)
        .is_some_and(|index| {
            let region = regions[index];
            entry - region.section_offset < region.length
        });
    if !entry_covered {
        return Err(NativeCodeLayoutError::MissingEntryInstruction(machine));
    }
    Ok(NativeCodeLayout {
        machine,
        entry_section_offset: entry,
        regions,
    })
}

fn code_region(section_offset: u64, length: u64) -> NativeCodeRegion {
    NativeCodeRegion {
        section_offset,
        length,
    }
}

fn append_fragment_spans(
    fragment: &PlacedFunctionFragment,
    frame: &FunctionAppliedFrameProtocol,
    text_length: u64,
    regions: &mut Vec<NativeCodeRegion>,
) -> Result<(), NativeCodeLayoutError> {
    let machine = fragment.machine;
    let invalid = || NativeCodeLayoutError::InvalidInstructionSpan(machine);
    let function_end = fragment
        .section_offset
        .checked_add(fragment.byte_count)
        .filter(|end| *end <= text_length)
        .ok_or_else(invalid)?;
    let mut append = |function_offset: u64, section_offset: u64, length: u64| {
        if fragment.section_offset.checked_add(function_offset) != Some(section_offset)
            || section_offset
                .checked_add(length)
                .is_none_or(|end| end > function_end)
        {
            return Err(invalid());
        }
        if length != 0 {
            regions.push(code_region(section_offset, length));
        }
        Ok(())
    };
    for instruction in fragment.instructions() {
        append(
            instruction.function_offset,
            instruction.section_offset,
            instruction.byte_count,
        )?;
    }
    let prologue_offset = fragment
        .section_offset
        .checked_add(frame.prologue_function_offset)
        .ok_or_else(invalid)?;
    append(
        frame.prologue_function_offset,
        prologue_offset,
        frame.prologue_byte_count,
    )?;
    for epilogue in &frame.epilogues {
        let offset = fragment
            .section_offset
            .checked_add(epilogue.function_offset)
            .ok_or_else(invalid)?;
        append(epilogue.function_offset, offset, epilogue.byte_count)?;
    }
    Ok(())
}

fn canonical_regions(
    machine: MachineId,
    mut spans: Vec<NativeCodeRegion>,
) -> Result<Vec<NativeCodeRegion>, NativeCodeLayoutError> {
    if !spans.is_sorted_by_key(|span| span.section_offset) {
        spans.sort_unstable_by_key(|span| span.section_offset);
    }
    let mut write = 0usize;
    let mut previous_end = 0u64;
    for read in 0..spans.len() {
        let span = spans[read];
        let end = span
            .section_offset
            .checked_add(span.length)
            .ok_or(NativeCodeLayoutError::InvalidInstructionSpan(machine))?;
        if write > 0 && span.section_offset <= previous_end {
            previous_end = previous_end.max(end);
            let previous = &mut spans[write - 1];
            previous.length = previous_end - previous.section_offset;
            continue;
        }
        spans[write] = span;
        write += 1;
        previous_end = end;
    }
    spans.truncate(write);
    Ok(spans)
}

#[cfg(test)]
mod tests;
