// Support module for `native-artifact`: reads and validates root machine layout descriptors from a completed image's initialized data so only verified text addresses and extents enter the interpreter.

use semantic_vocabulary::MachineId;
struct RuntimeImageSections<'image> {
    text_address: u64,  // Virtual base address of the linked `.text` section.
    text: &'image [u8], // Linked `.text` bytes; defines the valid `[text_address, text_end)` range.
    data_address: u64,  // Virtual base address of the linked initialized `.data` section.
    data: &'image [u8], // Linked `.data` bytes containing the serialized layout descriptors.
}

#[derive(Debug)]
pub struct RuntimeCodeLayout {
    pub machine: MachineId,       // Root Terminal machine owning this descriptor.
    pub entry: u64,               // Validated entry address within one of `regions`.
    pub regions: Vec<(u64, u64)>, // Strictly ascending, non-overlapping `(base, length)` text spans.
}

impl crate::RetainedNativeArtifact {
    /// Read linked descriptors from the completed image for machines in this
    /// root. Private object machine indexes belong to their own namespaces.
    pub fn inspect_root_code_layouts(&self) -> Result<Vec<RuntimeCodeLayout>, String> {
        let artifact = self.psi_artifact();
        let descriptions = self
            .inspect_native_code_layouts()
            .map_err(|error| error.to_string())?;
        let output = self.image().output();
        let sections = RuntimeImageSections {
            text_address: output.final_image_layout.text_address,
            text: &output.final_text_bytes,
            data_address: output.final_image_layout.data_address,
            data: &output.final_data_bytes,
        };
        let root_identity = artifact.view().identity();
        let mut results = Vec::new();
        let mut seen_machines = UniqueKeySet::default();
        let mut seen_offsets = UniqueKeySet::default();
        for row in &descriptions {
            if !belongs_to_root(row, root_identity) {
                continue;
            }
            if artifact.view().module().machine(row.machine).is_none()
                || !seen_machines.insert(row.machine.get())
                || !seen_offsets.insert(row.data_section_offset as u64)
            {
                return Err(
                    "native layout descriptor has no unique root machine and placement".into(),
                );
            }
            results.push(
                sections
                    .read_attributed_descriptor(row)
                    .map_err(str::to_owned)?,
            );
        }
        Ok(results)
    }
}

// Tracks unique `u64` keys with a 256-bit inline bitmap for small dense keys
// (`< 256`) and an open-addressed power-of-two overflow table for keys `>= 256`.
// Using `0` as the empty-slot sentinel in `overflow_slots` is collision-free
// because every overflow key is strictly `>= 256`.
#[derive(Default)]
struct UniqueKeySet {
    inline_words: [u64; 4], // Bitset for keys in `0..256`; avoids heap allocation on small images.
    overflow_slots: Option<std::sync::Arc<[u64]>>, // Power-of-two linear-probing table; grows at 75% load (`(n+1)*4 >= cap*3`).
    overflow_count: usize, // Number of non-zero keys currently stored in `overflow_slots`.
}

impl UniqueKeySet {
    #[inline]
    fn insert(&mut self, key: u64) -> bool {
        if key < 256 {
            let word_index = (key >> 6) as usize;
            let bit_mask = 1u64 << (key & 63);
            let word = &mut self.inline_words[word_index];
            if (*word & bit_mask) != 0 {
                return false;
            }
            *word |= bit_mask;
            return true;
        }
        self.insert_overflow(key)
    }

    fn insert_overflow(&mut self, key: u64) -> bool {
        debug_assert!(key >= 256);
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
            .expect("overflow key table initialized");
        let slot_mask = slots.len() - 1;
        let mut slot_position = (mix_u64_key(key) as usize) & slot_mask;
        loop {
            let existing = slots[slot_position];
            if existing == 0 {
                slots[slot_position] = key;
                self.overflow_count += 1;
                return true;
            }
            if existing == key {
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
                let mut slot_position = (mix_u64_key(existing) as usize) & slot_mask;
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
fn mix_u64_key(mut value: u64) -> u64 {
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58476d1ce4e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d049bb133111eb);
    value ^ (value >> 31)
}

fn belongs_to_root(
    row: &image_emission::LinkedNativeCodeLayout,
    root: terminal_psi::TerminalPsiIdentity,
) -> bool {
    row.private_function.is_none() && row.terminal_psi == root
}

impl RuntimeImageSections<'_> {
    fn read_attributed_descriptor(
        &self,
        row: &image_emission::LinkedNativeCodeLayout,
    ) -> Result<RuntimeCodeLayout, &'static str> {
        let decoded = self.read_descriptor(row.machine, row.data_section_offset)?;
        if decoded.entry != row.entry
            || !decoded.regions.iter().copied().eq(row
                .regions
                .iter()
                .map(|region| (region.base, region.length)))
        {
            return Err(
                "completed descriptor differs from its machine's placed instruction attribution",
            );
        }
        Ok(decoded)
    }

    // Descriptor wire layout at an 8-byte aligned `offset` in `.data`:
    //   [0..8]   entry: u64          (must fall inside `[text_address, text_end)` and one region)
    //   [8..16]  region_address: u64 (must equal `data_address + offset + 24`, immediately after header)
    //   [16..24] count: u64          (number of 16-byte `(base: u64, length: u64)` region entries)
    //   [24..]   regions             (strictly ascending, non-empty, non-overlapping spans inside `.text`)
    fn read_descriptor(
        &self,
        machine: MachineId,
        offset: usize,
    ) -> Result<RuntimeCodeLayout, &'static str> {
        const INVALID: &str = "completed image has a malformed native layout descriptor";
        fn word(bytes: &mut &[u8]) -> Option<u64> {
            let (value, remaining) = bytes.split_first_chunk::<8>()?;
            *bytes = remaining;
            Some(u64::from_le_bytes(*value))
        }
        if !offset.is_multiple_of(8) {
            return Err(INVALID);
        }
        let mut data = self.data.get(offset..).ok_or(INVALID)?;
        let text_end = self
            .text_address
            .checked_add(u64::try_from(self.text.len()).map_err(|_| INVALID)?)
            .ok_or(INVALID)?;
        let entry = word(&mut data).ok_or(INVALID)?;
        let region_address = word(&mut data).ok_or(INVALID)?;
        let count = usize::try_from(word(&mut data).ok_or(INVALID)?).map_err(|_| INVALID)?;
        let expected_address = self
            .data_address
            .checked_add(u64::try_from(offset).map_err(|_| INVALID)?)
            .and_then(|base| base.checked_add(24))
            .ok_or(INVALID)?;
        if region_address != expected_address
            || entry == 0
            || !(self.text_address..text_end).contains(&entry)
        {
            return Err(INVALID);
        }
        let mut data = data
            .get(..count.checked_mul(16).ok_or(INVALID)?)
            .ok_or(INVALID)?;
        let mut regions = Vec::with_capacity(count);
        let mut previous_end = None;
        let mut includes_entry = false;
        while !data.is_empty() {
            let base = word(&mut data).ok_or(INVALID)?;
            let length = word(&mut data).ok_or(INVALID)?;
            let end = base.checked_add(length).ok_or(INVALID)?;
            if length == 0
                || base == 0
                || base < self.text_address
                || end > text_end
                || previous_end.is_some_and(|previous| base <= previous)
            {
                return Err(INVALID);
            }
            previous_end = Some(end);
            includes_entry |= (base..end).contains(&entry);
            regions.push((base, length));
        }
        if !includes_entry {
            return Err(INVALID);
        }
        Ok(RuntimeCodeLayout {
            machine,
            entry,
            regions,
        })
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod unique_key_set_tests {
    use super::UniqueKeySet;

    #[test]
    fn unique_key_set_tracks_inline_and_overflow_keys() {
        let mut seen = UniqueKeySet::default();
        for key in [0u64, 24, 48, 255, 64, 128, 192] {
            assert!(seen.insert(key));
        }
        assert!(seen.overflow_slots.is_none());
        for duplicate in [0u64, 24, 128, 255] {
            assert!(!seen.insert(duplicate));
        }
        for step in (0..40u64).rev() {
            assert!(seen.insert(512 + step * 24));
        }
        assert!(
            seen.overflow_slots
                .as_ref()
                .is_some_and(|slots| slots.len() >= 64)
        );
        for duplicate_step in [0u64, 12, 25, 39] {
            assert!(!seen.insert(512 + duplicate_step * 24));
        }
    }
}
