// Stage 05 keeps rows in encounter order. A separate probe table becomes
// worthwhile after sixteen rows. Small collections search the rows directly.

const EMPTY: u32 = u32::MAX;
const INLINE_LIMIT: usize = 16;

#[derive(Default)]
pub(crate) struct IndexSlots {
    slots: Vec<u32>,
}

#[derive(Clone, Copy)]
pub(crate) enum Probe {
    Found(usize),
    Vacant(usize),
    Missing,
}

impl IndexSlots {
    pub(in crate::lower) fn clear(&mut self) {
        self.slots.clear();
    }

    pub(crate) fn find<Row>(
        &self,
        rows: &[Row],
        hash: impl FnOnce() -> usize,
        matches: impl Fn(&Row) -> bool,
    ) -> Probe {
        if self.slots.is_empty() {
            return rows
                .iter()
                .position(matches)
                .map_or(Probe::Missing, Probe::Found);
        }
        let mask = self.slots.len() - 1;
        let mut slot = hash() & mask;
        loop {
            let row = self.slots[slot];
            if row == EMPTY {
                return Probe::Vacant(slot);
            }
            if matches(&rows[row as usize]) {
                return Probe::Found(row as usize);
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Publish a new row after a miss. Replacements and duplicate requests
    /// never change the index, even just below the growth threshold.
    pub(crate) fn index_append<Row>(
        &mut self,
        rows: &[Row],
        location: Probe,
        hash: impl Fn(&Row) -> usize,
    ) {
        if rows.len() <= INLINE_LIMIT {
            return;
        }
        if let Probe::Vacant(slot) = location
            && (rows.len() as u64) * 10 < (self.slots.len() as u64) * 7
        {
            self.slots[slot] = row_number(rows.len() - 1);
            return;
        }
        let capacity = (self.slots.len() * 2).max(64);
        self.slots.clear();
        self.slots.resize(capacity, EMPTY);
        let mask = capacity - 1;
        for (row, entry) in rows.iter().enumerate() {
            let mut slot = hash(entry) & mask;
            while self.slots[slot] != EMPTY {
                slot = (slot + 1) & mask;
            }
            self.slots[slot] = row_number(row);
        }
    }

    #[cfg(test)]
    pub(in crate::lower) fn len(&self) -> usize {
        self.slots.len()
    }
}

fn row_number(index: usize) -> u32 {
    assert!(index < EMPTY as usize, "lowering row index exhausted");
    index as u32
}
