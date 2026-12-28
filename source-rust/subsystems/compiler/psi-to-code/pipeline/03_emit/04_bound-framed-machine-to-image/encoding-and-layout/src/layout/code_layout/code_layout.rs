// We project placed native text sections (`RelocationFreeTextSectionPlacement`)
// into per-machine entry offsets and canonical instruction regions
// (`NativeCodeLayout`) to answer `code_layout<Machine>()` queries. For each
// distinct `SelectedImageAddressReference::NativeCodeLayout` in
// `unresolved_image_addresses`, we collect every non-empty instruction span and
// applied frame prologue/epilogue span attributed to that `MachineId`, verify
// that function-relative and section-relative coordinates agree within the
// fragment's byte envelope, coalesce overlapping or directly adjacent spans,
// and confirm the entry offset is covered.

// We coalesce only overlapping or directly adjacent attributed spans so
// unattributed gaps, inter-function padding, and transitive callees stay
// excluded.

// Span-coalescing and `MachineIndex` tests live in `tests.rs`; `SeenMachineSet`
// tests live at the bottom of this file.

use machine_code::{FunctionAppliedFrameProtocol, PlacedFunctionFragment};
use selected_instructions::SelectedImageAddressReference;
use semantic_vocabulary::MachineId;
use std::sync::Arc;

use machine_code::code_layout::{NativeCodeLayout, NativeCodeLayoutError, NativeCodeRegion};

enum MachineIndex<'a, T> {
    Direct(&'a [T]),
    Sorted(Vec<(MachineId, usize)>),
}

impl<'a, T> MachineIndex<'a, T> {
    fn build(items: &'a [T], machine_of: impl Fn(&T) -> MachineId) -> Self {
        if items.is_sorted_by_key(&machine_of) {
            return Self::Direct(items);
        }
        let mut entries = items
            .iter()
            .enumerate()
            .map(|(item_index, item)| (machine_of(item), item_index))
            .collect::<Vec<_>>();
        entries.sort_unstable_by_key(|&(machine, _)| machine);
        Self::Sorted(entries)
    }

    fn lookup_unique(
        &self,
        machine: MachineId,
        machine_of: impl Fn(&T) -> MachineId,
    ) -> Result<Option<usize>, NativeCodeLayoutError> {
        match self {
            Self::Direct(items) => {
                let start_index = items.partition_point(|item| machine_of(item) < machine);
                let Some(found) = items.get(start_index) else {
                    return Ok(None);
                };
                if machine_of(found) != machine {
                    return Ok(None);
                }
                if items
                    .get(start_index + 1)
                    .is_some_and(|next| machine_of(next) == machine)
                {
                    return Err(NativeCodeLayoutError::AmbiguousRealization(machine));
                }
                Ok(Some(start_index))
            }
            Self::Sorted(entries) => {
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
        }
    }
}

pub(crate) fn requested_native_code_layouts(
    text: &machine_code::RelocationFreeTextSectionPlacement,
    frames: &[FunctionAppliedFrameProtocol],
) -> Result<Arc<[NativeCodeLayout]>, NativeCodeLayoutError> {
    if text.unresolved_image_addresses.is_empty() {
        return Ok(Arc::from([]));
    }
    let mut layouts = Vec::<NativeCodeLayout>::new();
    let mut seen_machines = SeenMachineSet::default();
    let mut functions_by_machine: Option<MachineIndex<'_, PlacedFunctionFragment>> = None;
    let mut frames_by_machine: Option<MachineIndex<'_, FunctionAppliedFrameProtocol>> = None;
    for address in &text.unresolved_image_addresses {
        let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference else {
            continue;
        };
        if !seen_machines.insert(machine) {
            continue;
        }
        let functions_index = functions_by_machine.get_or_insert_with(|| {
            MachineIndex::build(&text.functions, |fragment| fragment.machine)
        });
        let frames_index = frames_by_machine
            .get_or_insert_with(|| MachineIndex::build(frames, |frame| frame.machine));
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
    functions_by_machine: &MachineIndex<'_, PlacedFunctionFragment>,
    frames_by_machine: &MachineIndex<'_, FunctionAppliedFrameProtocol>,
    machine: MachineId,
) -> Result<NativeCodeLayout, NativeCodeLayoutError> {
    let fragment_index = functions_by_machine
        .lookup_unique(machine, |fragment| fragment.machine)?
        .ok_or(NativeCodeLayoutError::UnavailableRealization(machine))?;
    let fragment = &text.functions[fragment_index];
    let entry = fragment.section_offset;
    let frame_index = frames_by_machine
        .lookup_unique(machine, |frame| frame.machine)?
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

#[derive(Default)]
pub(crate) struct SeenMachineSet {
    inline_words: [u64; 4], // 256-bit inline bitset for `MachineId < 256` (zero heap allocation).
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Power-of-two linear-probing table for IDs >= 256; `0` is empty (`MachineId` is non-zero).
    overflow_count: usize, // Occupied overflow slots; grows at 75% load factor (`(count + 1) * 4 >= cap * 3`).
}

impl SeenMachineSet {
    #[inline]
    pub(crate) fn insert(&mut self, machine: MachineId) -> bool {
        let machine_raw = machine.get();
        if machine_raw < 256 {
            let word_index = (machine_raw >> 6) as usize;
            let bit_mask = 1u64 << (machine_raw & 63);
            let word = &mut self.inline_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            return true;
        }
        self.insert_overflow(machine_raw)
    }

    fn insert_overflow(&mut self, machine_raw: u64) -> bool {
        debug_assert!(machine_raw >= 256);
        let capacity = self.overflow_slots.as_ref().map_or(0, |slots| slots.len());
        if capacity == 0 {
            self.grow_overflow(32);
        } else if (self.overflow_count + 1) * 4 >= capacity * 3 {
            self.grow_overflow(capacity * 2);
        }
        let slots = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
            .expect("overflow machine table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_machine_raw(machine_raw) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = machine_raw;
                self.overflow_count += 1;
                return true;
            }
            if existing == machine_raw {
                return false;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn grow_overflow(&mut self, next_capacity: usize) {
        let mut next_slots = vec![0u64; next_capacity];
        let slot_mask = next_capacity - 1;
        if let Some(previous_slots) = self.overflow_slots.take() {
            for existing in previous_slots.iter().copied().filter(|&raw| raw != 0) {
                let mut slot_position = (mix_machine_raw(existing) as usize) & slot_mask;
                while next_slots[slot_position] != 0 {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                next_slots[slot_position] = existing;
            }
        }
        self.overflow_slots = Some(std::sync::Arc::from(next_slots));
    }
}

#[inline]
fn mix_machine_raw(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod seen_machine_set_tests {
    use super::SeenMachineSet;
    use semantic_vocabulary::MachineId;

    #[test]
    fn seen_machine_set_tracks_inline_and_overflow_ids() {
        let mut seen = SeenMachineSet::default();
        for raw in [255u64, 1, 64, 128, 63, 191, 2, 127] {
            assert!(seen.insert(MachineId::new(raw).unwrap()));
        }
        assert!(seen.overflow_slots.is_none());
        for raw in [1u64, 63, 64, 128, 255] {
            assert!(!seen.insert(MachineId::new(raw).unwrap()));
        }
        for offset in (0..48u64).rev() {
            let sparse_raw = 10_000 + offset * 7;
            assert!(seen.insert(MachineId::new(sparse_raw).unwrap()));
        }
        assert!(
            seen.overflow_slots
                .as_ref()
                .is_some_and(|slots| slots.len() >= 64)
        );
        for offset in [0u64, 15, 24, 47] {
            let sparse_raw = 10_000 + offset * 7;
            assert!(!seen.insert(MachineId::new(sparse_raw).unwrap()));
        }
    }
}
