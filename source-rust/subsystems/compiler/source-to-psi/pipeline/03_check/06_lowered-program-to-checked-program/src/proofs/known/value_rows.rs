//! One row per value that a proof context's facts name, not one per value of
//! the machine.
//!
//! A machine's value namespace can be very large. system's Windows removal walk
//! lends a `[WindowsRemovalFrame; 4096]` through every join of its nested
//! machines, and each join snapshots every element, so one checked machine
//! has about 66,000 values. The facts of one proof context name a few
//! hundred of them. The prover used to give every context, and every case
//! branch it opened, dense rows over the whole namespace: 400 to 600 contexts
//! per machine, each allocating and filling several 66,000-row tables. In a
//! copy of that walk each machine took 1.2–2.3 GB and 7–9 seconds to check,
//! and checking system for four targets at once reached 48.7 GB.
//!
//! `ValueRows` keeps a dense row for each value in the context's sorted
//! family, found by binary search, and a sorted overflow for any other value
//! a query writes. Every value of the namespace still reads as present: a
//! value without a row reads as `default`, exactly as a freshly filled dense
//! row would, and a value outside the namespace reads as absent.

use std::ops::Range;
use std::sync::Arc;

use semantic_vocabulary::{Proposition, ValueId};

use super::ProofValues;

/// The values a context's facts name, sorted and without repeats, inside
/// the namespace of values the proof owner supplies.
#[derive(Clone, Debug, Default)]
pub(crate) struct ValueFamily {
    namespace: Range<u64>,
    members: Arc<[ValueId]>,
    /// When `Some(base)`, `members` is strictly contiguous `[base..base + members.len())`,
    /// enabling O(1) direct indexing without binary search or dereferencing `members`.
    contiguous_base: Option<u64>,
}

impl ValueFamily {
    /// Every value `propositions` name. A proposition whose visit is
    /// incomplete adds what it exposed; any value it hides still gets a
    /// row in the overflow the first time a query writes it.
    pub(crate) fn of<'a>(
        values: &dyn ProofValues,
        propositions: impl IntoIterator<Item = &'a Proposition>,
    ) -> Self {
        let namespace = match values.identity(0) {
            Some(first) => first.get()..first.get().saturating_add(values.count() as u64),
            None => 0..0,
        };
        let mut members = Vec::new();
        for proposition in propositions {
            proposition.visit_value_ids(|value| {
                if namespace.contains(&value.get()) {
                    members.push(value);
                }
            });
        }
        if members.len() > 1 {
            members.sort_unstable();
            members.dedup();
        }
        let contiguous_base = if !members.is_empty() {
            let first = members[0].get();
            let last = members[members.len() - 1].get();
            (last - first == (members.len() - 1) as u64).then_some(first)
        } else {
            None
        };
        Self {
            namespace,
            members: members.into(),
            contiguous_base,
        }
    }

    #[inline]
    pub(crate) fn index(&self, value: ValueId) -> Option<usize> {
        if let Some(base) = self.contiguous_base {
            let offset = value.get().checked_sub(base)?;
            return usize::try_from(offset)
                .ok()
                .filter(|&idx| idx < self.members.len());
        }
        self.members.binary_search(&value).ok()
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.members.len()
    }

    #[inline]
    pub(crate) fn member(&self, position: usize) -> ValueId {
        self.members[position]
    }

    #[inline]
    pub(crate) fn contains_in_namespace(&self, value: ValueId) -> bool {
        self.namespace.contains(&value.get())
    }

    pub(crate) fn rows<T: Clone>(&self, default: T) -> ValueRows<T> {
        ValueRows {
            family: self.clone(),
            rows: vec![default.clone(); self.members.len()],
            overflow: Vec::new(),
            overflow_slots: None,
            default,
        }
    }
}

const OVERFLOW_INLINE_THRESHOLD: usize = 16;

fn overflow_value_hash(value: ValueId) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(value) as usize
}

fn place_overflow_slot(slots: &mut [Option<usize>], value: ValueId, entry_index: usize) {
    let mask = slots.len() - 1;
    let mut slot_position = overflow_value_hash(value) & mask;
    loop {
        if slots[slot_position].is_none() {
            slots[slot_position] = Some(entry_index);
            return;
        }
        slot_position = (slot_position + 1) & mask;
    }
}

/// A row for each value of the namespace; see the module comment.
#[derive(Clone, Debug)]
pub(crate) struct ValueRows<T> {
    family: ValueFamily,
    /// One row per family member, in member order.
    rows: Vec<T>,
    /// Rows written for values outside the family, append-only.
    overflow: Vec<(ValueId, T)>,
    /// Open-addressed slot index over `overflow`, allocated only past
    /// `OVERFLOW_INLINE_THRESHOLD` so small contexts stay compact.
    overflow_slots: Option<Box<[Option<usize>]>>,
    default: T,
}

impl<T: Clone + Default> Default for ValueRows<T> {
    /// An empty namespace: every value reads as absent.
    fn default() -> Self {
        ValueFamily::default().rows(T::default())
    }
}

impl<T: Clone> ValueRows<T> {
    fn find_overflow_position(&self, value: ValueId) -> Option<usize> {
        if self.overflow.is_empty() {
            return None;
        }
        let Some(slots) = self.overflow_slots.as_deref() else {
            return self
                .overflow
                .iter()
                .position(|(existing, _)| *existing == value);
        };
        let mask = slots.len() - 1;
        let mut slot_position = overflow_value_hash(value) & mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.overflow[entry_index].0 == value {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_overflow_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity].into_boxed_slice();
        for (entry_index, &(existing, _)) in self.overflow.iter().enumerate() {
            place_overflow_slot(&mut slots, existing, entry_index);
        }
        self.overflow_slots = Some(slots);
    }

    pub(crate) fn get(&self, value: ValueId) -> Option<&T> {
        if !self.family.namespace.contains(&value.get()) {
            return None;
        }
        if let Some(position) = self.family.index(value) {
            return self.rows.get(position);
        }
        Some(match self.find_overflow_position(value) {
            Some(position) => &self.overflow[position].1,
            None => &self.default,
        })
    }

    pub(crate) fn get_mut(&mut self, value: ValueId) -> Option<&mut T> {
        if !self.family.namespace.contains(&value.get()) {
            return None;
        }
        if let Some(position) = self.family.index(value) {
            return self.rows.get_mut(position);
        }
        if let Some(position) = self.find_overflow_position(value) {
            return Some(&mut self.overflow[position].1);
        }
        let entry_index = self.overflow.len();
        self.overflow.push((value, self.default.clone()));
        let entry_count = self.overflow.len();
        if entry_count > OVERFLOW_INLINE_THRESHOLD {
            match self.overflow_slots.as_deref_mut() {
                None => {
                    let capacity = entry_count
                        .saturating_mul(2)
                        .max(OVERFLOW_INLINE_THRESHOLD * 2)
                        .next_power_of_two();
                    self.rebuild_overflow_slots(capacity);
                }
                Some(slots) if entry_count.saturating_mul(4) >= slots.len().saturating_mul(3) => {
                    let capacity = slots.len().saturating_mul(2);
                    self.rebuild_overflow_slots(capacity);
                }
                Some(slots) => {
                    place_overflow_slot(slots, value, entry_index);
                }
            }
        }
        Some(&mut self.overflow[entry_index].1)
    }

    /// Fresh rows over the same family, each reading `default`.
    pub(crate) fn like<U: Clone>(&self, default: U) -> ValueRows<U> {
        self.family.rows(default)
    }

    pub(crate) fn family(&self) -> &ValueFamily {
        &self.family
    }

    /// How many rows this table holds: one per family member, and one per
    /// other value a query wrote.
    #[cfg(test)]
    pub(crate) fn row_count(&self) -> usize {
        self.rows.len() + self.overflow.len()
    }

    /// Each family member and its row, in value order. Values outside the
    /// family are not listed.
    pub(crate) fn members(&self) -> impl Iterator<Item = (ValueId, &T)> {
        self.family.members.iter().copied().zip(&self.rows)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Namespace(std::ops::RangeInclusive<u64>);

    impl ProofValues for Namespace {
        fn count(&self) -> usize {
            self.0.clone().count()
        }
        fn identity(&self, position: usize) -> Option<ValueId> {
            ValueId::new(self.0.start() + position as u64).filter(|id| self.0.contains(&id.get()))
        }
        fn scalar_type(&self, _: ValueId) -> Option<semantic_vocabulary::ScalarType> {
            None
        }
    }

    fn value(raw: u64) -> ValueId {
        ValueId::new(raw).unwrap()
    }

    fn named(raw: u64) -> Proposition {
        Proposition::Equal(
            semantic_vocabulary::ScalarTerm::value(
                value(raw),
                semantic_vocabulary::ScalarType::Boolean,
            ),
            semantic_vocabulary::ScalarTerm::Boolean(true),
        )
    }

    #[test]
    fn a_value_without_a_row_reads_as_a_fresh_dense_row() {
        // Facts name 7 and 3 out of the namespace 1..=100 000.
        let facts = [named(7), named(3), named(7)];
        let family = ValueFamily::of(&Namespace(1..=100_000), &facts);
        let mut rows = family.rows(None::<usize>);
        assert_eq!(rows.rows.len(), 2, "only the named values get dense rows");
        assert_eq!(rows.get(value(50_000)), Some(&None));
        assert_eq!(rows.get(value(100_001)), None);
        *rows.get_mut(value(7)).unwrap() = Some(1);
        *rows.get_mut(value(90_000)).unwrap() = Some(2);
        *rows.get_mut(value(40)).unwrap() = Some(3);
        assert_eq!(rows.get(value(7)), Some(&Some(1)));
        assert_eq!(rows.get(value(90_000)), Some(&Some(2)));
        assert_eq!(rows.get(value(40)), Some(&Some(3)));
        assert_eq!(rows.get(value(3)), Some(&None));
        assert!(rows.get_mut(value(100_001)).is_none());
        let flags = rows.like(false);
        assert_eq!(flags.get(value(7)), Some(&false));
        assert_eq!(flags.get(value(90_000)), Some(&false));
        assert_eq!(
            rows.members()
                .map(|(value, _)| value.get())
                .collect::<Vec<_>>(),
            [3, 7]
        );
    }

    #[test]
    fn an_empty_namespace_has_no_values() {
        let rows = ValueRows::<Option<usize>>::default();
        assert_eq!(rows.get(value(1)), None);
    }

    #[test]
    fn contiguous_family_uses_direct_index_and_handles_overflow() {
        let facts = [named(12), named(10), named(11), named(11)];
        let family = ValueFamily::of(&Namespace(1..=100), &facts);
        assert_eq!(family.contiguous_base, Some(10));
        assert_eq!(family.index(value(10)), Some(0));
        assert_eq!(family.index(value(12)), Some(2));
        assert_eq!(family.index(value(9)), None);
        assert_eq!(family.index(value(13)), None);
        let mut rows = family.rows(0usize);
        *rows.get_mut(value(11)).unwrap() = 42;
        assert_eq!(rows.get(value(11)), Some(&42));
        assert_eq!(rows.get(value(50)), Some(&0));
        *rows.get_mut(value(50)).unwrap() = 99;
        assert_eq!(rows.get(value(50)), Some(&99));
    }

    #[test]
    fn overflow_rows_handle_inline_overwrite_and_open_spill() {
        let facts = [named(1), named(2)];
        let family = ValueFamily::of(&Namespace(1..=10_000), &facts);
        let mut rows = family.rows(0usize);

        // First 16 overflow writes stay inline with zero slot allocation.
        for offset in (100u64..116u64).rev() {
            *rows.get_mut(value(offset)).unwrap() = offset as usize * 3;
        }
        assert!(rows.overflow_slots.is_none());
        assert_eq!(rows.overflow.len(), 16);
        *rows.get_mut(value(105)).unwrap() = 777;
        assert_eq!(rows.overflow.len(), 16);

        // Overflow writes 17..40 spill into open-addressed slots in descending order.
        for offset in (200u64..224u64).rev() {
            *rows.get_mut(value(offset)).unwrap() = offset as usize * 5;
        }
        assert!(rows.overflow_slots.is_some());
        assert_eq!(rows.overflow.len(), 40);
        *rows.get_mut(value(210)).unwrap() = 888;
        assert_eq!(rows.overflow.len(), 40);

        for offset in 100u64..116u64 {
            let expected = if offset == 105 {
                777
            } else {
                offset as usize * 3
            };
            assert_eq!(rows.get(value(offset)), Some(&expected));
        }
        for offset in 200u64..224u64 {
            let expected = if offset == 210 {
                888
            } else {
                offset as usize * 5
            };
            assert_eq!(rows.get(value(offset)), Some(&expected));
        }
        assert_eq!(rows.get(value(5000)), Some(&0));
        assert_eq!(rows.get(value(10_001)), None);
    }
}
