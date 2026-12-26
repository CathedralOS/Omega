// Each native provider table owns its dense, append-only rows. This index
// stores only one-based row numbers. Zero ends a probe. Replacing a value
// keeps the row's key and position, so only appends touch the index.

use std::num::NonZeroU32;

const INLINE_LOOKUP_LIMIT: usize = 16;

pub(super) fn mix_u64(mut value: u64) -> u64 {
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

#[derive(Default)]
pub(super) struct EntryIndex {
    slots: std::sync::Arc<[Option<NonZeroU32>]>,
}

impl EntryIndex {
    pub(super) fn find<T>(
        &self,
        entries: &[T],
        hash: impl FnOnce() -> u64,
        matches: impl Fn(&T) -> bool,
    ) -> Option<usize> {
        if self.slots.is_empty() {
            return entries.iter().position(matches);
        }
        let mask = self.slots.len() - 1;
        let mut position = hash() as usize & mask;
        loop {
            let row = self.slots[position]?.get() as usize - 1;
            if matches(&entries[row]) {
                return Some(row);
            }
            position = (position + 1) & mask;
        }
    }

    pub(super) fn index_append<T>(&mut self, entries: &[T], hash: impl Fn(&T) -> u64) {
        let count = entries.len();
        if count <= INLINE_LOOKUP_LIMIT {
            return;
        }
        if u32::try_from(count).is_err() {
            self.slots = std::sync::Arc::default();
            return;
        }
        if count <= self.slots.len() / 2 {
            self.place(hash(&entries[count - 1]), count - 1);
            return;
        }

        // A half-full table always has an empty slot to end a probe. Keep
        // linear lookup if the capacity cannot fit.
        let Some(capacity) = count
            .checked_mul(2)
            .and_then(usize::checked_next_power_of_two)
        else {
            self.slots = std::sync::Arc::default();
            return;
        };
        let mut slots = vec![None; capacity];
        let mask = capacity - 1;
        for (row, entry) in entries.iter().enumerate() {
            let mut position = hash(entry) as usize & mask;
            while slots[position].is_some() {
                position = (position + 1) & mask;
            }
            slots[position] = NonZeroU32::new((row + 1) as u32);
        }
        self.slots = std::sync::Arc::from(slots);
    }

    fn place(&mut self, hash: u64, row: usize) {
        let slots =
            std::sync::Arc::get_mut(&mut self.slots).expect("entry index is uniquely owned");
        let mask = slots.len() - 1;
        let mut position = hash as usize & mask;
        while slots[position].is_some() {
            position = (position + 1) & mask;
        }
        slots[position] = NonZeroU32::new((row + 1) as u32);
    }

    #[cfg(test)]
    pub(super) fn slot_count(&self) -> usize {
        self.slots.len()
    }
}

#[cfg(test)]
mod tests {
    use super::EntryIndex;

    #[test]
    fn colliding_rows_survive_promotion_wraparound_and_growth() {
        let mut index = EntryIndex::default();
        let mut rows = [0u32; 96];
        for count in 1..=rows.len() {
            rows[count - 1] = count as u32;
            let active = &rows[..count];
            index.index_append(active, |_| u64::MAX);
            let expected = match count {
                1..=16 => 0,
                17..=32 => 64,
                33..=64 => 128,
                _ => 256,
            };
            assert_eq!(index.slot_count(), expected);
            for (row, key) in active.iter().enumerate() {
                assert_eq!(
                    index.find(active, || u64::MAX, |entry| entry == key),
                    Some(row)
                );
            }
            assert_eq!(index.find(active, || u64::MAX, |entry| *entry == 0), None);
        }
    }
}
