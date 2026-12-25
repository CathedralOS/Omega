// Support module for `tables`: splits a machine's `ValueRow` table into
// independently `Arc`-shareable `produced` and `observation_tail` halves while
// preserving one contiguous dense 1-based `ValueId` space. Two entries to the
// same local loop can differ in produced scalars and still share the same
// storage observation tail.

use arena::IdTable;
use semantic_vocabulary::ValueId;
use std::sync::{Arc, OnceLock};

use super::{
    Checked, Construct, MachineId, checked_row, shared_rows::SharedRowSet, values::ValueRow,
};

fn empty_value_rows() -> Arc<Vec<ValueRow>> {
    static EMPTY: OnceLock<Arc<Vec<ValueRow>>> = OnceLock::new();
    Arc::clone(EMPTY.get_or_init(|| Arc::new(Vec::new())))
}

#[derive(Debug, Clone)]
pub struct MachineValues {
    produced: Arc<Vec<ValueRow>>, // Scalar producers minted before the first storage observation (`ValueId` 1..=produced.len()).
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
        }
    }
}

impl MachineValues {
    pub fn len(&self) -> usize {
        self.produced.len() + self.observation_tail.len()
    }

    pub fn is_empty(&self) -> bool {
        self.produced.is_empty() && self.observation_tail.is_empty()
    }

    pub fn push(&mut self, row: ValueRow) -> ValueId {
        let id = ValueId::new(self.len() as u64 + 1).expect("issued value IDs are nonzero");
        // A checking pass can append a derived value after observations. It
        // stays at the end of the same logical table.
        let section = if self.observation_tail.is_empty() && !row.origin.is_storage_observation() {
            &mut self.produced
        } else {
            &mut self.observation_tail
        };
        Arc::make_mut(section).push(row);
        id
    }

    pub fn get(&self, id: ValueId) -> Option<&ValueRow> {
        let offset = usize::try_from(id.get() - 1).ok()?;
        match offset.checked_sub(self.produced.len()) {
            Some(tail_index) => self.observation_tail.get(tail_index),
            None => self.produced.get(offset),
        }
    }

    pub fn checked(
        &self,
        id: ValueId,
        machine: MachineId,
        concerns: Construct,
    ) -> Checked<&ValueRow> {
        checked_row(self.get(id), machine, concerns)
    }

    pub fn get_mut(&mut self, id: ValueId) -> Option<&mut ValueRow> {
        let offset = usize::try_from(id.get() - 1).ok()?;
        let (section, slot_index) = match offset.checked_sub(self.produced.len()) {
            Some(slot_index) if slot_index < self.observation_tail.len() => {
                (&mut self.observation_tail, slot_index)
            }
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

    pub fn values(&self) -> impl DoubleEndedIterator<Item = &ValueRow> {
        self.produced.iter().chain(self.observation_tail.iter())
    }

    pub fn iter(&self) -> impl Iterator<Item = (ValueId, &ValueRow)> {
        self.keys().zip(self.values())
    }

    pub fn map<T>(&self, mut derive: impl FnMut(ValueId, &ValueRow) -> T) -> IdTable<ValueId, T> {
        IdTable::from_rows(self.iter().map(|(id, row)| (id, derive(id, row))))
            .expect("issued value IDs are dense")
    }

    pub fn compact(&mut self) {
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

    pub(super) fn share(&mut self, sections: &mut SharedRowSet<Vec<ValueRow>>) {
        for section in [&mut self.produced, &mut self.observation_tail] {
            if section.is_empty() {
                *section = empty_value_rows();
                continue;
            }
            sections.share(section);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ExactPlaceId, NumericId, values::ValueOrigin};
    use semantic_vocabulary::ScalarType;

    fn row(origin: ValueOrigin) -> ValueRow {
        ValueRow {
            scalar_type: ScalarType::Boolean,
            origin,
            rigid: None,
        }
    }

    #[test]
    fn default_and_empty_sections_share_singleton_without_hashing() {
        let mut a = MachineValues::default();
        let b = MachineValues::default();
        assert!(Arc::ptr_eq(&a.produced, &b.produced));
        assert!(Arc::ptr_eq(&a.produced, &a.observation_tail));
        assert!(Arc::ptr_eq(&a.observation_tail, &b.observation_tail));
        let mut sections = SharedRowSet::default();
        a.share(&mut sections);
        assert!(sections.is_empty());
        assert!(Arc::ptr_eq(&a.produced, &b.produced));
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
        assert_eq!(long.get(short_observation), Some(&second));

        let appended = long.push(row(ValueOrigin::MachineResult));
        assert_eq!(long.identity_at(3), Some(appended));
        assert!(short.get(appended).is_none());
        *short.get_mut(short_observation).unwrap() = second;
        assert_eq!(long.get(long_observation), Some(&observed));
        assert_eq!(short.get(short_observation), Some(&second));
        assert_eq!(
            long.map(|_, row| row.origin).get(appended),
            Some(&ValueOrigin::MachineResult)
        );
    }
}
