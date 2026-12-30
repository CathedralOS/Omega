// Support module for `tables`: splits a machine's `ValueRow` table into
// independently `Arc`-shareable `produced` and `observation_tail` halves while
// preserving one contiguous dense 1-based `ValueId` space. Two entries to the
// same local loop can differ in produced scalars and still share the same
// storage observation tail.

use super::{ExactPlaceId, values::ValueOrigin};
use arena::{FlatFnvMap, IdTable, NumericId};
use semantic_vocabulary::ValueId;
use std::sync::{Arc, OnceLock};

use super::{
    Checked, Construct, MachineId, checked_row, shared_rows::SharedRowSet, values::ValueRow,
};

fn empty_value_rows() -> Arc<Vec<ValueRow>> {
    static EMPTY: OnceLock<Arc<Vec<ValueRow>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

/// Storage snapshots repeat the same type and boundary across many leaves.
/// Store the exact place and a machine-local descriptor index in the hot
/// columns. The full-width table remains available for wider identities and
/// for edits. Neither representation changes a logical ValueId.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(super) struct Observations {
    rows: super::indices::Indices<2>, // Exact place and descriptor index.
    descriptors: Vec<ValueRow>,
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

#[derive(Debug, Clone)]
pub struct MachineValues {
    produced: Arc<Vec<ValueRow>>, // Scalar producers minted before the first storage observation (`ValueId` 1..=produced.len()).
    packed: Option<Arc<Observations>>,
    observation_tail: Arc<Vec<ValueRow>>, // Storage observations and any late derived values appended afterward.
}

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
        let empty = empty_value_rows();
        Self {
            produced: Arc::clone(&empty),
            observation_tail: empty,
            packed: None,
        }
    }
}

impl MachineValues {
    pub fn len(&self) -> usize {
        self.produced.len() + self.tail_len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn tail_len(&self) -> usize {
        self.packed
            .as_ref()
            .map_or(self.observation_tail.len(), |table| table.rows.len())
    }

    fn edit_tail(&mut self) -> &mut Arc<Vec<ValueRow>> {
        if let Some(table) = self.packed.take() {
            self.observation_tail =
                Arc::new((0..table.rows.len()).map(|slot| table.row(slot)).collect());
        }
        &mut self.observation_tail
    }

    pub fn push(&mut self, row: ValueRow) -> ValueId {
        let id = ValueId::new(self.len() as u64 + 1).expect("issued value IDs are nonzero");
        // A checking pass can append a derived value after observations. It
        // stays at the end of the same logical table.
        let section = if self.tail_len() == 0 && !row.origin.is_storage_observation() {
            &mut self.produced
        } else {
            self.edit_tail()
        };
        Arc::make_mut(section).push(row);
        id
    }

    pub fn get(&self, id: ValueId) -> Option<ValueRow> {
        let offset = usize::try_from(id.get() - 1).ok()?;
        match offset.checked_sub(self.produced.len()) {
            Some(tail_index) => match &self.packed {
                Some(table) => (tail_index < table.rows.len()).then(|| table.row(tail_index)),
                None => self.observation_tail.get(tail_index).copied(),
            },
            None => self.produced.get(offset).copied(),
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
        let (section, slot_index) = match offset.checked_sub(self.produced.len()) {
            Some(slot_index) if slot_index < self.tail_len() => (self.edit_tail(), slot_index),
            Some(_) => return None,
            None => (&mut self.produced, offset),
        };
        Arc::make_mut(section).get_mut(slot_index)
    }

    pub fn identity_at(&self, index: usize) -> Option<ValueId> {
        (index < self.len()).then(|| ValueId::new(index as u64 + 1).expect("nonzero value ID"))
    }

    pub fn keys(&self) -> impl ExactSizeIterator<Item = ValueId> + DoubleEndedIterator {
        (0..self.len())
            .map(|row_index| ValueId::new(row_index as u64 + 1).expect("nonzero value ID"))
    }

    pub fn values(&self) -> impl DoubleEndedIterator<Item = ValueRow> + '_ {
        self.produced
            .iter()
            .copied()
            .chain(self.observation_tail.iter().copied())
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
        if self.observation_tail.len() >= 16
            && let Some(packed) = Observations::pack(&self.observation_tail)
        {
            self.packed = Some(Arc::new(packed));
            self.observation_tail = empty_value_rows();
        }
        for section in [&mut self.produced, &mut self.observation_tail] {
            if let Some(rows) = Arc::get_mut(section) {
                let len = rows.len();
                let cap = rows.capacity();
                if cap >= 16 && cap > len + len / 8 {
                    rows.shrink_to_fit();
                }
            }
        }
    }

    pub(super) fn share_observations(&mut self, sections: &mut SharedRowSet<Observations>) {
        if let Some(table) = &mut self.packed {
            sections.share(table);
        }
    }

    pub(super) fn share(&mut self, sections: &mut SharedRowSet<Vec<ValueRow>>) {
        for section in [&mut self.produced, &mut self.observation_tail] {
            if section.is_empty() {
                *section = empty_value_rows();
                continue;
            }
            sections.share(section);
        }
    }

    pub(super) fn rehome_preserving_sharing(&mut self, state: &mut MachineValueRehomeState) {
        rehome_value_section(&mut self.produced, &mut state.shared_rows);
        rehome_value_section(&mut self.observation_tail, &mut state.shared_rows);
        if let Some(packed) = &mut self.packed {
            let source_ptr = Arc::as_ptr(packed) as usize;
            if let Some(existing) = state.shared_observations.get(source_ptr) {
                *packed = Arc::clone(existing);
                return;
            }
            let is_shared = Arc::strong_count(packed) > 1;
            let mut owned = if !is_shared {
                let placeholder = Arc::new(Observations {
                    rows: super::indices::Indices::Narrow(Box::new([])),
                    descriptors: Vec::new(),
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
            let fresh = Arc::new(owned);
            if is_shared {
                state
                    .shared_observations
                    .insert(source_ptr, Arc::clone(&fresh));
            }
            *packed = fresh;
        }
    }
}

#[derive(Default)]
pub(super) struct MachineValueRehomeState {
    shared_rows: FlatFnvMap<usize, Arc<Vec<ValueRow>>>,
    shared_observations: FlatFnvMap<usize, Arc<Observations>>,
}

fn rehome_value_section(
    section: &mut Arc<Vec<ValueRow>>,
    shared_rows: &mut FlatFnvMap<usize, Arc<Vec<ValueRow>>>,
) {
    if section.is_empty() {
        *section = empty_value_rows();
        return;
    }
    let source_ptr = Arc::as_ptr(section) as usize;
    if let Some(existing) = shared_rows.get(source_ptr) {
        *section = Arc::clone(existing);
        return;
    }
    if Arc::strong_count(section) == 1 {
        let taken = std::mem::replace(section, empty_value_rows());
        let mut rows = match Arc::try_unwrap(taken) {
            Ok(rows) => rows,
            Err(still_shared) => (*still_shared).clone(),
        };
        let mut moved = Vec::with_capacity(rows.len());
        moved.append(&mut rows);
        *section = Arc::new(moved);
        return;
    }
    let mut copied = Vec::with_capacity(section.len());
    copied.extend_from_slice(section.as_slice());
    let fresh = Arc::new(copied);
    shared_rows.insert(source_ptr, Arc::clone(&fresh));
    *section = fresh;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExactPlaceId, NumericId, values::ValueOrigin};
    use semantic_vocabulary::ScalarType;

    fn row(origin: ValueOrigin) -> ValueRow {
        ValueRow {
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            origin,
            rigid: None,
        }
    }

    #[test]
    fn default_and_empty_sections_share_singleton_without_hashing() {
        let mut shared_values = MachineValues::default();
        let default_values = MachineValues::default();
        assert!(Arc::ptr_eq(
            &shared_values.produced,
            &default_values.produced
        ));
        assert!(Arc::ptr_eq(
            &shared_values.produced,
            &shared_values.observation_tail
        ));
        assert!(Arc::ptr_eq(
            &shared_values.observation_tail,
            &default_values.observation_tail
        ));
        let mut sections = SharedRowSet::default();
        shared_values.share(&mut sections);
        assert!(sections.is_empty());
        assert!(Arc::ptr_eq(
            &shared_values.produced,
            &default_values.produced
        ));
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
        assert!(!Arc::ptr_eq(&short.produced, &long.produced));
        assert!(Arc::ptr_eq(&short.observation_tail, &long.observation_tail));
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
}
