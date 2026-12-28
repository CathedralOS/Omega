//! CSR storage for the variable-width columns of executable machines.
//!
//! A builder owns its unfinished rows. At the module boundary, move each
//! column into one allocation in machine/block order. Clones of a finished
//! program share those columns. An optimizer editing one range detaches just
//! its rows, including when the original program is still being checked.

use crate::{Block, TerminalModule};
use std::ops::{Deref, DerefMut};
use std::sync::Arc;

pub struct ModuleSlab<T> {
    rows: Vec<T>,
}

#[derive(Clone)]
pub struct SlabRange<T>(Storage<T>);

enum Storage<T> {
    Building(Vec<T>),
    Sealed {
        slab: Arc<ModuleSlab<T>>,
        start: usize,
        len: usize,
    },
}

impl<T: Clone> Clone for Storage<T> {
    fn clone(&self) -> Self {
        match self {
            Self::Building(rows) => Self::Building(rows.clone()),
            Self::Sealed { slab, start, len } => Self::Sealed {
                slab: Arc::clone(slab),
                start: *start,
                len: *len,
            },
        }
    }
}

impl<T> Default for SlabRange<T> {
    fn default() -> Self {
        Vec::new().into()
    }
}

impl<T> From<Vec<T>> for SlabRange<T> {
    fn from(rows: Vec<T>) -> Self {
        Self(Storage::Building(rows))
    }
}

impl<T> FromIterator<T> for SlabRange<T> {
    fn from_iter<I: IntoIterator<Item = T>>(rows: I) -> Self {
        Vec::from_iter(rows).into()
    }
}

impl<T> Deref for SlabRange<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        match &self.0 {
            Storage::Building(rows) => rows,
            Storage::Sealed { slab, start, len } => &slab.rows[*start..*start + *len],
        }
    }
}

impl<T: Clone> DerefMut for SlabRange<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.edit()
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for SlabRange<T> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_slice().fmt(formatter)
    }
}

impl<T: PartialEq> PartialEq for SlabRange<T> {
    fn eq(&self, other: &Self) -> bool {
        **self == **other
    }
}

impl<T: Eq> Eq for SlabRange<T> {}

impl<T> SlabRange<T> {
    pub fn as_slice(&self) -> &[T] {
        self
    }

    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Building(rows) => rows.len(),
            Storage::Sealed { len, .. } => *len,
        }
    }

    /// True when this range owns a non-empty `Building` vector (e.g. after an
    /// optimizer edit detached it from a shared `ModuleSlab`).
    pub fn is_building_non_empty(&self) -> bool {
        matches!(&self.0, Storage::Building(rows) if !rows.is_empty())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

impl<T: Clone> SlabRange<T> {
    fn edit(&mut self) -> &mut Vec<T> {
        match &mut self.0 {
            Storage::Building(_) => {}
            Storage::Sealed { slab, start, len } => {
                let rows = slab.rows[*start..*start + *len].to_vec();
                self.0 = Storage::Building(rows);
            }
        }
        let Storage::Building(rows) = &mut self.0 else {
            unreachable!("detached range")
        };
        rows
    }

    pub fn push(&mut self, row: T) {
        self.edit().push(row);
    }

    pub fn truncate(&mut self, len: usize) {
        if self.len() > len {
            self.edit().truncate(len);
        }
    }

    pub fn clear(&mut self) {
        *self = Self::default();
    }

    pub fn retain(&mut self, keep: impl FnMut(&T) -> bool) {
        self.edit().retain(keep);
    }

    pub fn pop(&mut self) -> Option<T> {
        self.edit().pop()
    }

    pub fn drain(&mut self, range: impl std::ops::RangeBounds<usize>) -> std::vec::Drain<'_, T> {
        self.edit().drain(range)
    }

    pub fn splice<I: IntoIterator<Item = T>>(
        &mut self,
        range: impl std::ops::RangeBounds<usize>,
        replace: I,
    ) -> std::vec::Splice<'_, I::IntoIter> {
        self.edit().splice(range, replace)
    }

    pub fn remove(&mut self, index: usize) -> T {
        self.edit().remove(index)
    }

    pub fn insert(&mut self, index: usize, row: T) {
        self.edit().insert(index, row);
    }
}

impl<T: Clone> Extend<T> for SlabRange<T> {
    fn extend<I: IntoIterator<Item = T>>(&mut self, rows: I) {
        self.edit().extend(rows);
    }
}

impl<'rows, T> IntoIterator for &'rows SlabRange<T> {
    type Item = &'rows T;
    type IntoIter = std::slice::Iter<'rows, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'rows, T: Clone> IntoIterator for &'rows mut SlabRange<T> {
    type Item = &'rows mut T;
    type IntoIter = std::slice::IterMut<'rows, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: Clone> IntoIterator for SlabRange<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<T: Clone> SlabRange<T> {
    pub fn into_vec(self) -> Vec<T> {
        match self.0 {
            Storage::Building(rows) => rows,
            Storage::Sealed { .. } => self.to_vec(),
        }
    }
}

impl<T: Clone> ModuleSlab<T> {
    fn pack<'rows>(ranges: impl Iterator<Item = &'rows mut SlabRange<T>>)
    where
        T: 'rows,
    {
        let mut ranges: Vec<_> = ranges.filter(|range| !range.is_empty()).collect();
        if ranges.is_empty() {
            return;
        }
        let mut rows = Vec::with_capacity(ranges.iter().map(|range| range.len()).sum());
        let mut ends = Vec::with_capacity(ranges.len());
        for range in &mut ranges {
            rows.extend(std::mem::take(*range));
            ends.push(rows.len());
        }
        let slab = Arc::new(Self { rows });
        let mut start = 0;
        for (range, end) in ranges.into_iter().zip(ends) {
            range.0 = Storage::Sealed {
                slab: Arc::clone(&slab),
                start,
                len: end - start,
            };
            start = end;
        }
    }
}

impl TerminalModule {
    /// Pack one contiguous slice of machines into dedicated wave slabs so
    /// worker-allocated vectors are consolidated immediately and can be
    /// released per wave during Format 330 streaming publication.
    pub fn pack_machines_slice(machines: &mut [crate::TerminalMachine]) {
        if machines.is_empty() {
            return;
        }
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block: &mut Block| &mut block.operations),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block| &mut block.parameters),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .flat_map(|machine| &mut machine.blocks)
                .map(|block| &mut block.structural_parameters),
        );
        ModuleSlab::pack(machines.iter_mut().map(|machine| &mut machine.blocks));
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.structural_places),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.call_formations),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.block_entry_claims),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.loan_completions),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.content_identity_reshuffles),
        );
        ModuleSlab::pack(
            machines
                .iter_mut()
                .map(|machine| &mut machine.content_partition_compositions),
        );
    }

    /// Freeze block children before moving the blocks themselves, partitioned
    /// into independent wave-sized slabs so Stage 07 streaming drops each wave
    /// immediately as its Format 330 bytes are emitted.
    pub fn pack_machine_columns_in_waves(&mut self, wave_size: usize) {
        let chunk = wave_size.max(1);
        for wave in self.machines.chunks_mut(chunk) {
            Self::pack_machines_slice(wave);
        }
    }

    /// Re-packs only wave slices containing at least one detached `Building`
    /// range (such as waves touched by Stage 06 `apply_closure`) so untouched
    /// sealed waves stay zero-cost while mutated waves release old pinned slabs.
    pub fn pack_mutated_machine_waves(&mut self, wave_size: usize) {
        let chunk = wave_size.max(1);
        for wave in self.machines.chunks_mut(chunk) {
            let needs_repack = wave.iter().any(|machine| {
                machine.blocks.is_building_non_empty()
                    || machine.structural_places.is_building_non_empty()
                    || machine.call_formations.is_building_non_empty()
                    || machine.block_entry_claims.is_building_non_empty()
                    || machine.loan_completions.is_building_non_empty()
                    || machine.content_identity_reshuffles.is_building_non_empty()
                    || machine
                        .content_partition_compositions
                        .is_building_non_empty()
                    || machine.blocks.iter().any(|block| {
                        block.operations.is_building_non_empty()
                            || block.parameters.is_building_non_empty()
                            || block.structural_parameters.is_building_non_empty()
                    })
            });
            if needs_repack {
                Self::pack_machines_slice(wave);
            }
        }
    }

    /// Freeze block children before moving the blocks themselves. Machine,
    /// block and operation IDs remain local to their original owner.
    pub fn pack_machine_columns(&mut self) {
        self.pack_machine_columns_in_waves(256);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sharing_and_edits_preserve_empty_and_adjacent_ranges() {
        let mut ranges = [vec![10, 11].into(), SlabRange::default(), vec![12].into()];
        ModuleSlab::pack(ranges.iter_mut());
        let [left, empty, right] = &ranges;
        assert!(empty.is_empty());
        assert_eq!(left.as_ptr().wrapping_add(left.len()), right.as_ptr());
        let snapshot = ranges.clone();
        ranges[0][0] = 100;
        ranges[1].push(90);
        ranges[2].push(13);
        assert_eq!(snapshot[0].as_slice(), &[10, 11]);
        assert!(snapshot[1].is_empty());
        assert_eq!(snapshot[2].as_slice(), &[12]);
        assert_eq!(ranges[2].as_slice(), &[12, 13]);
    }
}
