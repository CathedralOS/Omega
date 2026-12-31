// Support module for `tables`: splits a machine's `ValueRow` table into
// independently `Arc`-shareable `produced` and `observation_tail` halves while
// preserving one contiguous dense 1-based `ValueId` space. Two entries to the
// same local loop can differ in produced scalars and still share the same
// storage observation tail. Wave packing consolidates both halves across a
// wave into a single `PackedValuesSlab` while deduplicating shared `Arc` sections.

use super::{ExactPlaceId, MachineTables, values::ValueOrigin};
use arena::{FlatFnvMap, IdTable, NumericId};
use semantic_vocabulary::ValueId;
use std::sync::Arc;

use super::{
    Checked, Construct, MachineId, checked_row, shared_rows::SharedRowSet, values::ValueRow,
};

/// Storage snapshots repeat the same type and boundary across many leaves.
/// Store the exact place and a machine-local descriptor index in the hot
/// columns. The full-width table remains available for wider identities and
/// for edits. Neither representation changes a logical ValueId.
#[derive(Debug, Clone)]
pub(super) struct Observations {
    rows: super::indices::Indices<2>, // Exact place and descriptor index.
    descriptors: Vec<ValueRow>,
    rehomed: bool,
}

impl PartialEq for Observations {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows && self.descriptors == other.descriptors
    }
}

impl Eq for Observations {}

impl std::hash::Hash for Observations {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.rows.hash(state);
        self.descriptors.hash(state);
    }
}

impl Observations {
    fn pack(source: &[ValueRow]) -> Option<Self> {
        let mut descriptors = Vec::new();
        let mut index = std::collections::HashMap::<_, _, arena::BuildIndexHasher>::default();
        let mut rows = Vec::with_capacity(source.len());
        for &source_row in source {
            let mut descriptor = source_row;
            let place = match &mut descriptor.origin {
                ValueOrigin::StorageContent { place, .. }
                | ValueOrigin::StorageCase { place, .. } => {
                    std::mem::replace(place, ExactPlaceId::new(1).expect("first place"))
                }
                ValueOrigin::Operation(_)
                | ValueOrigin::BlockParameter { .. }
                | ValueOrigin::MachineParameter { .. }
                | ValueOrigin::MachineResult => return None,
            };
            let next = u32::try_from(descriptors.len()).ok()?;
            let slot = *index.entry(descriptor).or_insert_with(|| {
                descriptors.push(descriptor);
                next
            });
            rows.push([u32::try_from(place.get()).ok()?, slot]);
        }
        descriptors.shrink_to_fit();
        (std::mem::size_of_val(rows.as_slice()) + std::mem::size_of_val(descriptors.as_slice())
            < std::mem::size_of_val(source))
        .then(|| Self {
            rows: super::indices::Indices::new(rows),
            descriptors,
            rehomed: false,
        })
    }

    #[inline]
    fn row(&self, offset: usize) -> ValueRow {
        let [raw, slot] = self.rows.get(offset).expect("observation offset");
        let mut row = self.descriptors[slot as usize];
        match &mut row.origin {
            ValueOrigin::StorageContent { place, .. } | ValueOrigin::StorageCase { place, .. } => {
                *place = ExactPlaceId::new(u64::from(raw)).expect("packed place");
            }
            ValueOrigin::Operation(_)
            | ValueOrigin::BlockParameter { .. }
            | ValueOrigin::MachineParameter { .. }
            | ValueOrigin::MachineResult => unreachable!("only storage descriptors are packed"),
        }
        row
    }
}

#[derive(Debug, Clone, Copy)]
struct PackedValuesEntry {
    produced_start: u32,
    produced_len: u32,
    tail_start: u32,
    tail_len: u32,
}

#[derive(Debug)]
struct PackedValuesSlab {
    entries: Box<[PackedValuesEntry]>,
    rows: Box<[ValueRow]>,
}

#[derive(Debug, Clone)]
enum ValueRowsStorage {
    Empty,
    /// Only `produced` is populated (`observation_tail` is empty, e.g. pure-scalar
    /// machines or machines whose observations were compacted into `packed`).
    Produced(Arc<Vec<ValueRow>>),
    /// Both `produced` and an uncompacted `observation_tail` (or only `observation_tail`)
    /// are present before wave packing.
    Split(Box<(Arc<Vec<ValueRow>>, Arc<Vec<ValueRow>>)>),
    /// Wave-packed immutable slice into a shared 256-machine `PackedValuesSlab`.
    Packed {
        slab: Arc<PackedValuesSlab>,
        entry: u32,
    },
}

#[derive(Debug, Clone)]
pub struct MachineValues {
    rows: ValueRowsStorage,
    packed: Option<Arc<Observations>>,
}

const _: () = assert!(std::mem::size_of::<MachineValues>() == 24);

impl std::hash::Hash for MachineValues {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.len().hash(state);
        for row in self.values() {
            row.hash(state);
        }
    }
}

impl Default for MachineValues {
    fn default() -> Self {
        Self {
            rows: ValueRowsStorage::Empty,
            packed: None,
        }
    }
}

impl MachineValues {
    #[inline]
    fn produced_slice(&self) -> &[ValueRow] {
        match &self.rows {
            ValueRowsStorage::Empty => &[],
            ValueRowsStorage::Produced(produced) => produced.as_slice(),
            ValueRowsStorage::Split(pair) => pair.0.as_slice(),
            ValueRowsStorage::Packed { slab, entry } => {
                let meta = slab.entries[*entry as usize];
                let start = meta.produced_start as usize;
                &slab.rows[start..start + meta.produced_len as usize]
            }
        }
    }

    #[inline]
    fn tail_slice(&self) -> &[ValueRow] {
        match &self.rows {
            ValueRowsStorage::Empty | ValueRowsStorage::Produced(_) => &[],
            ValueRowsStorage::Split(pair) => pair.1.as_slice(),
            ValueRowsStorage::Packed { slab, entry } => {
                let meta = slab.entries[*entry as usize];
                let start = meta.tail_start as usize;
                &slab.rows[start..start + meta.tail_len as usize]
            }
        }
    }

    #[inline]
    pub fn is_packed(&self) -> bool {
        let rows_packed = match &self.rows {
            ValueRowsStorage::Empty | ValueRowsStorage::Packed { .. } => true,
            ValueRowsStorage::Produced(rows) => rows.is_empty() && rows.capacity() == 0,
            ValueRowsStorage::Split(_) => false,
        };
        rows_packed && self.packed.as_ref().is_none_or(|obs| obs.rehomed)
    }

    pub fn len(&self) -> usize {
        self.produced_slice().len() + self.tail_len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn tail_len(&self) -> usize {
        self.packed
            .as_ref()
            .map_or(self.tail_slice().len(), |table| table.rows.len())
    }

    fn edit_produced(&mut self) -> &mut Vec<ValueRow> {
        match &mut self.rows {
            ValueRowsStorage::Empty => {
                self.rows = ValueRowsStorage::Produced(Arc::new(Vec::new()));
            }
            ValueRowsStorage::Produced(_) | ValueRowsStorage::Split(_) => {}
            ValueRowsStorage::Packed { slab, entry } => {
                let meta = slab.entries[*entry as usize];
                let produced = slab.rows[meta.produced_start as usize
                    ..meta.produced_start as usize + meta.produced_len as usize]
                    .to_vec();
                let tail = slab.rows
                    [meta.tail_start as usize..meta.tail_start as usize + meta.tail_len as usize]
                    .to_vec();
                self.rows = if tail.is_empty() {
                    ValueRowsStorage::Produced(Arc::new(produced))
                } else {
                    ValueRowsStorage::Split(Box::new((Arc::new(produced), Arc::new(tail))))
                };
            }
        }
        match &mut self.rows {
            ValueRowsStorage::Produced(produced) => Arc::make_mut(produced),
            ValueRowsStorage::Split(pair) => Arc::make_mut(&mut pair.0),
            ValueRowsStorage::Empty | ValueRowsStorage::Packed { .. } => {
                unreachable!("detached produced rows above")
            }
        }
    }

    fn edit_tail(&mut self) -> &mut Vec<ValueRow> {
        let unpacked_observations = self.packed.take().map(|table| {
            (0..table.rows.len())
                .map(|slot| table.row(slot))
                .collect::<Vec<_>>()
        });
        match std::mem::replace(&mut self.rows, ValueRowsStorage::Empty) {
            ValueRowsStorage::Empty => {
                let tail = unpacked_observations.unwrap_or_default();
                self.rows =
                    ValueRowsStorage::Split(Box::new((Arc::new(Vec::new()), Arc::new(tail))));
            }
            ValueRowsStorage::Produced(produced) => {
                let tail = unpacked_observations.unwrap_or_default();
                self.rows = ValueRowsStorage::Split(Box::new((produced, Arc::new(tail))));
            }
            ValueRowsStorage::Split(mut pair) => {
                if let Some(tail) = unpacked_observations {
                    pair.1 = Arc::new(tail);
                }
                self.rows = ValueRowsStorage::Split(pair);
            }
            ValueRowsStorage::Packed { slab, entry } => {
                let meta = slab.entries[entry as usize];
                let produced = slab.rows[meta.produced_start as usize
                    ..meta.produced_start as usize + meta.produced_len as usize]
                    .to_vec();
                let tail = unpacked_observations.unwrap_or_else(|| {
                    slab.rows[meta.tail_start as usize
                        ..meta.tail_start as usize + meta.tail_len as usize]
                        .to_vec()
                });
                self.rows = ValueRowsStorage::Split(Box::new((Arc::new(produced), Arc::new(tail))));
            }
        }
        let ValueRowsStorage::Split(pair) = &mut self.rows else {
            unreachable!("detached tail rows above")
        };
        Arc::make_mut(&mut pair.1)
    }

    pub fn push(&mut self, row: ValueRow) -> ValueId {
        let id = ValueId::new(self.len() as u64 + 1).expect("issued value IDs are nonzero");
        // A checking pass can append a derived value after observations. It
        // stays at the end of the same logical table.
        if self.tail_len() == 0 && !row.origin.is_storage_observation() {
            self.edit_produced().push(row);
        } else {
            self.edit_tail().push(row);
        }
        id
    }

    pub fn get(&self, id: ValueId) -> Option<ValueRow> {
        let offset = usize::try_from(id.get() - 1).ok()?;
        let produced = self.produced_slice();
        match offset.checked_sub(produced.len()) {
            Some(tail_index) => match &self.packed {
                Some(table) => (tail_index < table.rows.len()).then(|| table.row(tail_index)),
                None => self.tail_slice().get(tail_index).copied(),
            },
            None => produced.get(offset).copied(),
        }
    }

    pub fn checked(
        &self,
        id: ValueId,
        machine: MachineId,
        concerns: Construct,
    ) -> Checked<ValueRow> {
        checked_row(self.get(id), machine, concerns)
    }

    pub fn get_mut(&mut self, id: ValueId) -> Option<&mut ValueRow> {
        let offset = usize::try_from(id.get() - 1).ok()?;
        let produced_len = self.produced_slice().len();
        match offset.checked_sub(produced_len) {
            Some(slot_index) if slot_index < self.tail_len() => {
                self.edit_tail().get_mut(slot_index)
            }
            Some(_) => None,
            None => self.edit_produced().get_mut(offset),
        }
    }

    pub fn identity_at(&self, index: usize) -> Option<ValueId> {
        (index < self.len()).then(|| ValueId::new(index as u64 + 1).expect("nonzero value ID"))
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = ValueId> + DoubleEndedIterator {
        (0..self.len())
            .map(|row_index| ValueId::new(row_index as u64 + 1).expect("nonzero value ID"))
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = ValueRow> + '_ {
        self.produced_slice()
            .iter()
            .copied()
            .chain(self.tail_slice().iter().copied())
            .chain(
                self.packed
                    .iter()
                    .flat_map(|table| (0..table.rows.len()).map(|slot| table.row(slot))),
            )
    }

    pub fn iter(&self) -> impl Iterator<Item = (ValueId, ValueRow)> + '_ {
        self.keys().zip(self.values())
    }

    pub fn map<T>(&self, mut derive: impl FnMut(ValueId, &ValueRow) -> T) -> IdTable<ValueId, T> {
        IdTable::from_rows(self.iter().map(|(id, row)| (id, derive(id, &row))))
            .expect("issued value IDs are dense")
    }

    pub fn compact(&mut self) {
        fn trim_arc_vec(section: &mut Arc<Vec<ValueRow>>) {
            if let Some(rows) = Arc::get_mut(section) {
                let len = rows.len();
                let cap = rows.capacity();
                if cap >= 16 && cap > len + len / 8 {
                    rows.shrink_to_fit();
                }
            }
        }
        match &mut self.rows {
            ValueRowsStorage::Empty | ValueRowsStorage::Packed { .. } => {}
            ValueRowsStorage::Produced(produced) => {
                if produced.is_empty() {
                    self.rows = ValueRowsStorage::Empty;
                } else {
                    trim_arc_vec(produced);
                }
            }
            ValueRowsStorage::Split(pair) => {
                if self.packed.is_none()
                    && pair.1.len() >= 16
                    && let Some(packed) = Observations::pack(&pair.1)
                {
                    self.packed = Some(Arc::new(packed));
                    let produced = std::mem::replace(&mut pair.0, Arc::new(Vec::new()));
                    self.rows = if produced.is_empty() {
                        ValueRowsStorage::Empty
                    } else {
                        let mut produced = produced;
                        trim_arc_vec(&mut produced);
                        ValueRowsStorage::Produced(produced)
                    };
                    return;
                }
                if pair.1.is_empty() {
                    let mut produced = std::mem::replace(&mut pair.0, Arc::new(Vec::new()));
                    self.rows = if produced.is_empty() {
                        ValueRowsStorage::Empty
                    } else {
                        trim_arc_vec(&mut produced);
                        ValueRowsStorage::Produced(produced)
                    };
                    return;
                }
                trim_arc_vec(&mut pair.0);
                trim_arc_vec(&mut pair.1);
            }
        }
    }

    pub(super) fn share_observations(&mut self, sections: &mut SharedRowSet<Observations>) {
        if let Some(table) = &mut self.packed {
            sections.share(table);
        }
    }

    pub(super) fn share(&mut self, sections: &mut SharedRowSet<Vec<ValueRow>>) {
        match &mut self.rows {
            ValueRowsStorage::Empty | ValueRowsStorage::Packed { .. } => {}
            ValueRowsStorage::Produced(produced) => {
                if produced.is_empty() {
                    self.rows = ValueRowsStorage::Empty;
                } else {
                    sections.share(produced);
                }
            }
            ValueRowsStorage::Split(pair) => {
                if !pair.0.is_empty() {
                    sections.share(&mut pair.0);
                }
                if pair.1.is_empty() {
                    let produced = std::mem::replace(&mut pair.0, Arc::new(Vec::new()));
                    self.rows = if produced.is_empty() {
                        ValueRowsStorage::Empty
                    } else {
                        ValueRowsStorage::Produced(produced)
                    };
                } else {
                    sections.share(&mut pair.1);
                }
            }
        }
    }

    /// Wave-packs all unpacked `MachineValues` across `machines` into a single
    /// `PackedValuesSlab`, preserving `LoopCheckingRows` sharing by deduplicating
    /// shared `Arc<Vec<ValueRow>>` pointers onto identical slab ranges and
    /// re-homing any packed `Observations` once.
    pub(super) fn pack_wave(machines: &mut [MachineTables], state: &mut MachineValueRehomeState) {
        if machines.iter().all(|machine| machine.values.is_packed()) {
            return;
        }
        let mut entries: Vec<PackedValuesEntry> = Vec::new();
        let mut slab_rows: Vec<ValueRow> = Vec::new();
        let mut wave_shared_sections: FlatFnvMap<usize, (u32, u32)> = FlatFnvMap::default();
        let mut pending: Vec<(usize, u32)> = Vec::new();

        let mut pack_section = |section: &Arc<Vec<ValueRow>>| -> (u32, u32) {
            if section.is_empty() {
                return (0, 0);
            }
            let source_ptr = Arc::as_ptr(section) as usize;
            if let Some(&range) = wave_shared_sections.get(source_ptr) {
                return range;
            }
            let start =
                u32::try_from(slab_rows.len()).expect("value rows wave slab offset fits in u32");
            let len = u32::try_from(section.len()).expect("value rows wave slab count fits in u32");
            slab_rows.extend_from_slice(section.as_slice());
            if Arc::strong_count(section) > 1 {
                wave_shared_sections.insert(source_ptr, (start, len));
            }
            (start, len)
        };

        for (machine_index, machine) in machines.iter_mut().enumerate() {
            let values = &mut machine.values;
            if let Some(packed) = &mut values.packed
                && !packed.rehomed
            {
                rehome_observations(packed, &mut state.shared_observations);
            }
            match &values.rows {
                ValueRowsStorage::Empty | ValueRowsStorage::Packed { .. } => continue,
                ValueRowsStorage::Produced(produced) => {
                    if produced.is_empty() {
                        values.rows = ValueRowsStorage::Empty;
                        continue;
                    }
                    let (produced_start, produced_len) = pack_section(produced);
                    let entry_index = u32::try_from(entries.len())
                        .expect("value rows wave slab entries fit in u32");
                    entries.push(PackedValuesEntry {
                        produced_start,
                        produced_len,
                        tail_start: 0,
                        tail_len: 0,
                    });
                    values.rows = ValueRowsStorage::Empty;
                    pending.push((machine_index, entry_index));
                }
                ValueRowsStorage::Split(pair) => {
                    if pair.0.is_empty() && pair.1.is_empty() {
                        values.rows = ValueRowsStorage::Empty;
                        continue;
                    }
                    let (produced_start, produced_len) = pack_section(&pair.0);
                    let (tail_start, tail_len) = pack_section(&pair.1);
                    let entry_index = u32::try_from(entries.len())
                        .expect("value rows wave slab entries fit in u32");
                    entries.push(PackedValuesEntry {
                        produced_start,
                        produced_len,
                        tail_start,
                        tail_len,
                    });
                    values.rows = ValueRowsStorage::Empty;
                    pending.push((machine_index, entry_index));
                }
            }
        }

        if pending.is_empty() {
            return;
        }
        let slab = Arc::new(PackedValuesSlab {
            entries: entries.into_boxed_slice(),
            rows: slab_rows.into_boxed_slice(),
        });
        for (machine_index, entry) in pending {
            machines[machine_index].values.rows = ValueRowsStorage::Packed {
                slab: Arc::clone(&slab),
                entry,
            };
        }
    }

    #[cfg(test)]
    fn shares_produced(&self, other: &Self) -> bool {
        match (&self.rows, &other.rows) {
            (ValueRowsStorage::Produced(l), ValueRowsStorage::Produced(r)) => Arc::ptr_eq(l, r),
            (ValueRowsStorage::Split(l), ValueRowsStorage::Split(r)) => Arc::ptr_eq(&l.0, &r.0),
            (ValueRowsStorage::Produced(l), ValueRowsStorage::Split(r))
            | (ValueRowsStorage::Split(r), ValueRowsStorage::Produced(l)) => Arc::ptr_eq(l, &r.0),
            (
                ValueRowsStorage::Packed {
                    slab: ls,
                    entry: le,
                },
                ValueRowsStorage::Packed {
                    slab: rs,
                    entry: re,
                },
            ) => {
                let lm = ls.entries[*le as usize];
                let rm = rs.entries[*re as usize];
                Arc::ptr_eq(ls, rs)
                    && lm.produced_start == rm.produced_start
                    && lm.produced_len == rm.produced_len
            }
            (
                ValueRowsStorage::Empty
                | ValueRowsStorage::Produced(_)
                | ValueRowsStorage::Split(_)
                | ValueRowsStorage::Packed { .. },
                _,
            ) => false,
        }
    }

    #[cfg(test)]
    fn shares_observation_tail(&self, other: &Self) -> bool {
        match (&self.rows, &other.rows) {
            (ValueRowsStorage::Split(l), ValueRowsStorage::Split(r)) => Arc::ptr_eq(&l.1, &r.1),
            (
                ValueRowsStorage::Packed {
                    slab: ls,
                    entry: le,
                },
                ValueRowsStorage::Packed {
                    slab: rs,
                    entry: re,
                },
            ) => {
                let lm = ls.entries[*le as usize];
                let rm = rs.entries[*re as usize];
                Arc::ptr_eq(ls, rs) && lm.tail_start == rm.tail_start && lm.tail_len == rm.tail_len
            }
            (
                ValueRowsStorage::Empty
                | ValueRowsStorage::Produced(_)
                | ValueRowsStorage::Split(_)
                | ValueRowsStorage::Packed { .. },
                _,
            ) => false,
        }
    }
}

#[derive(Default)]
pub(super) struct MachineValueRehomeState {
    shared_observations: FlatFnvMap<usize, Arc<Observations>>,
}

fn rehome_observations(
    packed: &mut Arc<Observations>,
    shared_observations: &mut FlatFnvMap<usize, Arc<Observations>>,
) {
    let source_ptr = Arc::as_ptr(packed) as usize;
    if let Some(existing) = shared_observations.get(source_ptr) {
        *packed = Arc::clone(existing);
        return;
    }
    let is_shared = Arc::strong_count(packed) > 1;
    let mut owned = if !is_shared {
        let placeholder = Arc::new(Observations {
            rows: super::indices::Indices::Narrow(Box::new([])),
            descriptors: Vec::new(),
            rehomed: true,
        });
        let taken = std::mem::replace(packed, placeholder);
        match Arc::try_unwrap(taken) {
            Ok(owned) => owned,
            Err(still_shared) => (*still_shared).clone(),
        }
    } else {
        (**packed).clone()
    };
    owned.rows.rehome_exact();
    let mut descriptors = Vec::with_capacity(owned.descriptors.len());
    descriptors.append(&mut owned.descriptors);
    owned.descriptors = descriptors;
    owned.rehomed = true;
    let fresh = Arc::new(owned);
    if is_shared {
        shared_observations.insert(source_ptr, Arc::clone(&fresh));
    }
    *packed = fresh;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExactPlaceId, NumericId, values::ValueOrigin};
    use semantic_vocabulary::ScalarType;
    use std::hash::BuildHasher;

    fn row(origin: ValueOrigin) -> ValueRow {
        ValueRow {
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            origin,
            rigid: None,
        }
    }

    #[test]
    fn default_and_empty_sections_stay_zero_alloc_without_hashing() {
        let mut shared_values = MachineValues::default();
        let default_values = MachineValues::default();
        assert!(matches!(shared_values.rows, ValueRowsStorage::Empty));
        assert!(matches!(default_values.rows, ValueRowsStorage::Empty));
        assert!(shared_values.is_packed());
        let mut sections = SharedRowSet::default();
        shared_values.share(&mut sections);
        assert!(sections.is_empty());
        assert!(matches!(shared_values.rows, ValueRowsStorage::Empty));
    }

    #[test]
    fn compact_observations_preserve_case_boundary_type_and_copy_on_write() {
        use semantic_vocabulary::{OperationId, StructuralCaseId};
        let mut values = MachineValues::default();
        values.push(row(ValueOrigin::MachineParameter { position: 0 }));
        for position in 1..=1024 {
            let place = ExactPlaceId::new(position).unwrap();
            let after = OperationId::new(position % 3);
            values.push(row(ValueOrigin::StorageContent { place, after }));
            values.push(row(ValueOrigin::StorageCase {
                place,
                after,
                case: StructuralCaseId::new(1 + position % 7).unwrap(),
            }));
        }
        let expected: Vec<_> = values.iter().collect();
        values.compact();
        assert!(values.packed.is_some());
        assert!(matches!(values.rows, ValueRowsStorage::Produced(_)));
        assert!(values.iter().eq(expected.iter().copied()));
        let mut edited = values.clone();
        let changed = expected[33].0;
        *edited.get_mut(changed).unwrap() = row(ValueOrigin::MachineResult);
        assert_ne!(edited.get(changed), values.get(changed));
        let appended = edited.push(row(ValueOrigin::MachineResult));
        assert!(values.get(appended).is_none());
        for (id, expected_row) in expected {
            assert_eq!(values.get(id), Some(expected_row));
        }
    }

    #[test]
    fn observation_indices_never_truncate_wide_exact_places() {
        for last in [
            u64::from(u16::MAX),
            u64::from(u16::MAX) + 1,
            u64::from(u32::MAX) + 1,
        ] {
            let mut values = MachineValues::default();
            for raw in (last - 127)..=last {
                values.push(row(ValueOrigin::StorageContent {
                    place: ExactPlaceId::new(raw).unwrap(),
                    after: None,
                }));
            }
            let expected = values.iter().collect::<Vec<_>>();
            values.compact();
            assert!(values.iter().eq(expected));
        }
    }

    #[test]
    fn equal_observations_keep_the_ids_of_each_entry() {
        let first = row(ValueOrigin::MachineParameter { position: 0 });
        let second = row(ValueOrigin::MachineParameter { position: 1 });
        let observed = row(ValueOrigin::StorageContent {
            place: ExactPlaceId::new(1).unwrap(),
            after: None,
        });
        let mut short = MachineValues::default();
        let mut long = MachineValues::default();
        short.push(first);
        long.push(first);
        long.push(second);
        let short_observation = short.push(observed);
        let long_observation = long.push(observed);
        let mut sections = SharedRowSet::default();
        short.share(&mut sections);
        long.share(&mut sections);
        assert!(!short.shares_produced(&long));
        assert!(short.shares_observation_tail(&long));
        assert_ne!(short_observation, long_observation);
        assert_eq!(short.get(short_observation), long.get(long_observation));
        assert_eq!(long.get(short_observation), Some(second));

        let appended = long.push(row(ValueOrigin::MachineResult));
        assert_eq!(long.identity_at(3), Some(appended));
        assert!(short.get(appended).is_none());
        *short.get_mut(short_observation).unwrap() = second;
        assert_eq!(long.get(long_observation), Some(observed));
        assert_eq!(short.get(short_observation), Some(second));
        assert_eq!(
            long.map(|_, row| row.origin).get(appended),
            Some(&ValueOrigin::MachineResult)
        );
    }

    #[test]
    fn wave_pack_deduplicates_shared_sections_rehomes_observations_and_supports_cow() {
        let first = row(ValueOrigin::MachineParameter { position: 0 });
        let second = row(ValueOrigin::MachineParameter { position: 1 });
        let observed = row(ValueOrigin::StorageContent {
            place: ExactPlaceId::new(1).unwrap(),
            after: None,
        });
        let mut short = MachineValues::default();
        let mut long = MachineValues::default();
        short.push(first);
        long.push(first);
        long.push(second);
        let short_obs_id = short.push(observed);
        let long_obs_id = long.push(observed);
        let mut sections = SharedRowSet::default();
        short.share(&mut sections);
        long.share(&mut sections);

        let mut compacted = MachineValues::default();
        for pos in 1..=64u64 {
            compacted.push(row(ValueOrigin::StorageContent {
                place: ExactPlaceId::new(pos).unwrap(),
                after: None,
            }));
        }
        compacted.compact();

        let hashes_before = [
            arena::BuildIndexHasher.hash_one(&short),
            arena::BuildIndexHasher.hash_one(&long),
            arena::BuildIndexHasher.hash_one(&compacted),
        ];

        let mut machines = vec![
            MachineTables {
                values: short,
                ..MachineTables::default()
            },
            MachineTables {
                values: long,
                ..MachineTables::default()
            },
            MachineTables {
                values: compacted,
                ..MachineTables::default()
            },
            MachineTables::default(),
        ];

        let mut state = MachineValueRehomeState::default();
        MachineValues::pack_wave(&mut machines, &mut state);
        assert!(machines.iter().all(|m| m.values.is_packed()));
        assert!(
            machines[0]
                .values
                .shares_observation_tail(&machines[1].values)
        );
        assert!(!machines[0].values.shares_produced(&machines[1].values));
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&machines[0].values),
            hashes_before[0]
        );
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&machines[1].values),
            hashes_before[1]
        );
        assert_eq!(
            arena::BuildIndexHasher.hash_one(&machines[2].values),
            hashes_before[2]
        );

        // COW edit on packed machine leaves sibling untouched.
        *machines[0].values.get_mut(short_obs_id).unwrap() = second;
        assert_eq!(machines[0].values.get(short_obs_id), Some(second));
        assert_eq!(machines[1].values.get(long_obs_id), Some(observed));
    }
}
