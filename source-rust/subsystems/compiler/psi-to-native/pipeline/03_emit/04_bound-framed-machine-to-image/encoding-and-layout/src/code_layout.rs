/*
We project placed native text sections (`StagedOptimizedFixedFrameTextSection`) into per-machine entry offsets and canonical instruction regions (`NativeCodeLayout`) to answer `code_layout<Machine>()` queries. We collect every non-empty instruction span and applied frame prologue/epilogue span attributed to the requested `MachineId`, verify that function-relative and section-relative coordinates agree within the fragment's byte envelope, and coalesce only overlapping or directly adjacent spans so unattributed gaps, padding, and transitive callees remain excluded.
*/

use machine_code::{FunctionAppliedFrameProtocol, PlacedFunctionFragment};
use selected_instructions::SelectedImageAddressReference;
use semantic_vocabulary::MachineId;
use std::sync::Arc;

use machine_code::code_layout::{NativeCodeLayout, NativeCodeLayoutError, NativeCodeRegion};

pub(crate) fn requested_native_code_layouts(
    text: &machine_code::RelocationFreeTextSectionPlacement,
    frames: &[FunctionAppliedFrameProtocol],
) -> Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError> {
    if text.unresolved_image_addresses.is_empty() {
        return Ok(Arc::from([]));
    }
    let mut layouts = Vec::<NativeCodeLayout>::new();
    for address in &text.unresolved_image_addresses {
        if let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference
            && !layouts.iter().any(|layout| layout.machine == machine)
        {
            layouts.push(describe_native_code_layout_from_records(
                text, frames, machine,
            )?);
        }
    }
    Ok(layouts.into())
}

fn describe_native_code_layout_from_records(
    text: &machine_code::RelocationFreeTextSectionPlacement,
    applied_frames: &[FunctionAppliedFrameProtocol],
    machine: MachineId,
) -> Result<NativeCodeLayout, NativeCodeLayoutError> {
    let mut fragments = text
        .functions
        .iter()
        .filter(|fragment| fragment.machine == machine);
    let fragment = fragments
        .next()
        .ok_or(NativeCodeLayoutError::UnavailableRealization(machine))?;
    if fragments.next().is_some() {
        return Err(NativeCodeLayoutError::AmbiguousRealization(machine));
    }
    let entry = fragment.section_offset;
    let mut frames = applied_frames
        .iter()
        .filter(|frame| frame.machine == machine);
    let frame = frames
        .next()
        .ok_or(NativeCodeLayoutError::MissingFrameAttribution(machine))?;
    if frames.next().is_some() {
        return Err(NativeCodeLayoutError::AmbiguousRealization(machine));
    }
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
