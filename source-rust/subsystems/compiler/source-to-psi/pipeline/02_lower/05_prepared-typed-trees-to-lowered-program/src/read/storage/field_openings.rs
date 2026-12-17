//! Witnesses carried by a field use in its authored machine. Folding a body
//! retains that member and expression in SourceOrigin. The lowering that
//! materializes the operation supplies its actual structural place.
use crate::SourceOrigin;
use crate::body::{Regions, ValueType};
use crate::source_state::package_openings::PackageOpeningHandle;
use semantic_vocabulary::{MachineId, StructuralTypeId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FieldOpening {
    pub opening: PackageOpeningHandle,
    pub witnesses: Vec<StructuralTypeId>,
}

type FieldOpeningKey = (MachineId, u32, u32);

#[derive(Debug, Clone, Default)]
pub(crate) struct FieldOpenings {
    entries: Vec<(FieldOpeningKey, FieldOpening)>,
    slots: Vec<Option<usize>>,
}

impl FieldOpenings {
    const INLINE_LIMIT: usize = 16;

    fn key_hash(key: FieldOpeningKey) -> usize {
        let member_bits = key.0.get();
        let arena_bits = u64::from(key.1);
        let generation_bits = u64::from(key.2);
        let mut mixed =
            member_bits ^ (arena_bits << 17) ^ (generation_bits << 29) ^ (member_bits >> 13);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, (entry_key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::key_hash(*entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn find_entry_index(&self, key: FieldOpeningKey) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            let entry_index = self.slots[slot_index]?;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    // Frozen syntax keeps the authored range instead of a typed expression
    // handle. Each lowering uses just one key space, scoped to its machine.
    pub(crate) fn record_projection(
        &mut self,
        machine: MachineId,
        source: SourceOrigin,
        opening: FieldOpening,
    ) -> bool {
        let SourceOrigin::Authored(span) = source else {
            return false;
        };
        let (Ok(start), Ok(end)) = (u32::try_from(span.span.start), u32::try_from(span.span.end))
        else {
            return false;
        };
        self.record_key((machine, start, end), opening)
    }

    pub(crate) fn get(&self, machine: MachineId, source: SourceOrigin) -> Option<&FieldOpening> {
        let SourceOrigin::Authored(span) = source else {
            return None;
        };
        self.get_key((
            machine,
            span.span.start.try_into().ok()?,
            span.span.end.try_into().ok()?,
        ))
    }

    fn get_key(&self, key: FieldOpeningKey) -> Option<&FieldOpening> {
        self.find_entry_index(key)
            .map(|entry_index| &self.entries[entry_index].1)
    }

    fn record_key(&mut self, key: FieldOpeningKey, opening: FieldOpening) -> bool {
        if self.slots.is_empty() {
            if let Some(entry_index) = self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key)
            {
                return self.entries[entry_index].1 == opening;
            }
            self.entries.push((key, opening));
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return true;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index].0 == key {
                        return self.entries[entry_index].1 == opening;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push((key, opening));
                    self.slots[slot_index] = Some(entry_index);
                    return true;
                }
            }
        }
    }
}
