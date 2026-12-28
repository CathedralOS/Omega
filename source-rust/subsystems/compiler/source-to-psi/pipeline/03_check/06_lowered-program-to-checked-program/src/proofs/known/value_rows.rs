// Stores sparse per-context `ValueRows` indexed by `ValueFamily` (contiguous,
// dense, or hashed) plus a small-table overflow so proof contexts allocate only
// for values their facts name instead of the whole machine namespace.
//
// In `system`'s Windows removal walk, a `[WindowsRemovalFrame; 4096]` lent
// through nested joins snapshots ~66,000 values per machine while each proof
// context names a few hundred. Dense whole-namespace tables across 400-600
// contexts took 1.2-2.3 GB and 7-9 s per machine (48.7 GB across four targets).
// Keeping dense rows only for `ValueFamily` members (with unwritten namespace
// values reading as `default` and out-of-namespace values as `None`) bounds
// per-context tables to the active value family.

use std::ops::Range;
use std::sync::Arc;

use semantic_vocabulary::{Proposition, ValueId};

use super::ProofValues;

const DENSE_INDEX_MAX_SPAN: usize = 2048;
const SMALL_DENSE_MAX_SPAN: usize = 256;
const INDEX_MIN_MEMBERS: usize = 9;
const EMPTY_SLOT: u32 = u32::MAX;

#[inline]
fn family_value_hash(value: ValueId) -> usize {
    (value.get().wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize
}

#[derive(Clone, Debug, Default)]
enum FamilyIndex {
    #[default]
    None,
    /// `members` is strictly contiguous `[base..base + members.len())`.
    Contiguous(u64),
    /// Direct lookup table indexed by `value.get() - base` for compact sparse
    /// spans (`span <= DENSE_INDEX_MAX_SPAN`); `EMPTY_SLOT` marks absent ids.
    Dense { base: u64, slots: Arc<[u32]> },
    /// Open-addressed hash table for wide sparse spans; each slot stores
    /// `(raw_value_id, member_index)` with `EMPTY_SLOT` marking empty slots so
    /// probes avoid a second lookup into `members`.
    Hashed { slots: Arc<[(u64, u32)]> },
}

/// The values a context's facts name, sorted and without repeats, inside
/// the namespace of values the proof owner supplies.
#[derive(Clone, Debug, Default)]
pub(crate) struct ValueFamily {
    namespace: Range<u64>,
    members: Arc<[ValueId]>,
    index: FamilyIndex,
}

impl ValueFamily {
    /// Every value `propositions` name. A proposition whose visit is
    /// incomplete adds what it exposed; any value it hides still gets a
    /// row in the overflow the first time a query writes it.
    #[cfg(test)]
    pub(crate) fn of<'v, 'a>(
        values: impl Into<ProofValues<'v>>,
        propositions: impl IntoIterator<Item = &'a Proposition>,
    ) -> Self {
        let mut scratch = Vec::new();
        Self::of_into(values.into(), propositions, &mut scratch)
    }

    /// Build the value family reusing `scratch` to collect named IDs.
    pub(crate) fn for_known_with_scratch<'v, 'a>(
        values: ProofValues<'v>,
        propositions: impl IntoIterator<Item = &'a Proposition>,
        scratch: &mut Vec<ValueId>,
    ) -> Self {
        Self::of_into(values, propositions, scratch)
    }

    fn of_into<'v, 'a>(
        values: ProofValues<'v>,
        propositions: impl IntoIterator<Item = &'a Proposition>,
        members: &mut Vec<ValueId>,
    ) -> Self {
        let namespace = match values.identity(0) {
            Some(first) => first.get()..first.get().saturating_add(values.count() as u64),
            None => 0..0,
        };
        members.clear();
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
        let index = if members.is_empty() {
            FamilyIndex::None
        } else {
            let first = members[0].get();
            let last = members[members.len() - 1].get();
            let span_minus_one = last - first;
            if span_minus_one == (members.len() - 1) as u64 {
                FamilyIndex::Contiguous(first)
            } else if members.len() >= EMPTY_SLOT as usize {
                FamilyIndex::None
            } else if let Ok(span) = usize::try_from(span_minus_one.saturating_add(1))
                && ((members.len() >= 2 && span <= SMALL_DENSE_MAX_SPAN)
                    || (members.len() >= INDEX_MIN_MEMBERS && span <= DENSE_INDEX_MAX_SPAN))
            {
                let mut slots = vec![EMPTY_SLOT; span];
                for (member_position, member) in members.iter().enumerate() {
                    slots[(member.get() - first) as usize] = member_position as u32;
                }
                FamilyIndex::Dense {
                    base: first,
                    slots: slots.into(),
                }
            } else if members.len() < INDEX_MIN_MEMBERS {
                FamilyIndex::None
            } else {
                let capacity = members.len().saturating_mul(2).max(16).next_power_of_two();
                let mask = capacity - 1;
                let mut slots = vec![(0u64, EMPTY_SLOT); capacity];
                for (member_position, &member) in members.iter().enumerate() {
                    let mut slot = family_value_hash(member) & mask;
                    while slots[slot].1 != EMPTY_SLOT {
                        slot = (slot + 1) & mask;
                    }
                    slots[slot] = (member.get(), member_position as u32);
                }
                FamilyIndex::Hashed {
                    slots: slots.into(),
                }
            }
        };
        Self {
            namespace,
            members: Arc::from(members.as_slice()),
            index,
        }
    }

    #[inline]
    pub(crate) fn index(&self, value: ValueId) -> Option<usize> {
        match &self.index {
            FamilyIndex::Contiguous(base) => {
                let offset = value.get().checked_sub(*base)?;
                usize::try_from(offset)
                    .ok()
                    .filter(|&member_index| member_index < self.members.len())
            }
            FamilyIndex::Dense { base, slots } => {
                let offset = value.get().checked_sub(*base)?;
                let slot_index = usize::try_from(offset).ok()?;
                let member_position = *slots.get(slot_index)?;
                (member_position != EMPTY_SLOT).then_some(member_position as usize)
            }
            FamilyIndex::Hashed { slots } => {
                let raw = value.get();
                let mask = slots.len() - 1;
                let mut slot = family_value_hash(value) & mask;
                loop {
                    let (stored, member_position) = slots[slot];
                    if member_position == EMPTY_SLOT {
                        return None;
                    }
                    if stored == raw {
                        return Some(member_position as usize);
                    }
                    slot = (slot + 1) & mask;
                }
            }
            FamilyIndex::None => {
                if self.members.len() <= INDEX_MIN_MEMBERS {
                    for (member_position, &member) in self.members.iter().enumerate() {
                        if member >= value {
                            return (member == value).then_some(member_position);
                        }
                    }
                    None
                } else {
                    self.members.binary_search(&value).ok()
                }
            }
        }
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
            rows: vec![default.clone(); self.len()],
            overflow: arena::InlineProbeTable::new(),
            default,
        }
    }
}

fn overflow_value_hash(value: ValueId) -> u64 {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(value)
}

/// A row for each value of the namespace; see the module comment.
#[derive(Clone, Debug)]
pub(crate) struct ValueRows<T> {
    family: ValueFamily,
    /// One row per family member, in member order.
    rows: Vec<T>,
    /// Rows written for values outside the family, append-only with lazy open-addressed lookup.
    overflow: arena::InlineProbeTable<(ValueId, T)>,
    default: T,
}

impl<T: Clone + Default> Default for ValueRows<T> {
    /// An empty namespace: every value reads as absent.
    fn default() -> Self {
        ValueFamily::default().rows(T::default())
    }
}

impl<T: Clone> ValueRows<T> {
    pub(crate) fn get(&self, value: ValueId) -> Option<&T> {
        if let Some(position) = self.family.index(value) {
            return self.rows.get(position);
        }
        if !self.family.namespace.contains(&value.get()) {
            return None;
        }
        Some(
            self.overflow
                .get(overflow_value_hash(value), |&(existing, _)| {
                    existing == value
                })
                .map_or(&self.default, |(_, row)| row),
        )
    }

    pub(crate) fn get_mut(&mut self, value: ValueId) -> Option<&mut T> {
        if let Some(position) = self.family.index(value) {
            return self.rows.get_mut(position);
        }
        if !self.family.namespace.contains(&value.get()) {
            return None;
        }
        let default = &self.default;
        let (entry_index, _) = self.overflow.insert_or_get_index(
            overflow_value_hash(value),
            |&(existing, _)| existing == value,
            || (value, default.clone()),
        );
        self.overflow
            .get_by_index_mut(entry_index)
            .map(|(_, row)| row)
    }

    /// Fresh rows over the same family, each reading `default`.
    pub(crate) fn like<U: Clone>(&self, default: U) -> ValueRows<U> {
        self.family.rows(default)
    }

    /// Counterexample candidates branch by cloning their tentative assignments.
    /// Keep the full namespace, but allocate a row only on first write. The
    /// existing overflow index supplies lookup and ordered matching for these
    /// values, including values outside the original fact family.
    pub(crate) fn sparse_like<U: Clone>(&self, default: U) -> ValueRows<U> {
        ValueFamily {
            namespace: self.family.namespace.clone(),
            ..ValueFamily::default()
        }
        .rows(default)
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

    /// Values satisfying a predicate that excludes the default row. Include
    /// writes outside the fact family and preserve namespace order for
    /// searches that assign different candidates to successive values.
    pub(crate) fn matching_ids(&self, matches: impl Fn(&T) -> bool) -> Vec<ValueId> {
        debug_assert!(!matches(&self.default));
        let mut ids: Vec<_> = self
            .members()
            .filter_map(|(id, row)| matches(row).then_some(id))
            .collect();
        if !self.overflow.is_empty() {
            ids.extend(
                self.overflow
                    .iter()
                    .filter_map(|(id, row)| matches(row).then_some(*id)),
            );
            ids.sort_unstable();
        }
        ids
    }

    /// Each family member and its row, in value order. Values outside the
    /// family are not listed.
    pub(crate) fn members(&self) -> impl Iterator<Item = (ValueId, &T)> {
        self.rows
            .iter()
            .enumerate()
            .map(|(slot, row)| (self.family.member(slot), row))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Namespace(std::ops::RangeInclusive<u64>);

    impl<'a> From<&'a Namespace> for ProofValues<'a> {
        fn from(namespace: &'a Namespace) -> Self {
            Self::Range {
                start: *namespace.0.start(),
                count: namespace.0.clone().count(),
            }
        }
    }

    fn value(raw: u64) -> ValueId {
        ValueId::new(raw).unwrap()
    }

    fn named(raw: u64) -> Proposition {
        Proposition::Equal(
            semantic_vocabulary::ScalarTerm::value(
                value(raw),
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ),
            semantic_vocabulary::ScalarTerm::Boolean(true),
        )
    }

    #[test]
    fn sparse_matches_follow_namespace_order_including_overflow() {
        let family = ValueFamily::of(&Namespace(17..=100_000), &[named(37), named(42)]);
        let mut rows = family.rows(None);
        for raw in [91_000, 37, 27, 17, 64, 50, 99, 23, 66, 39, 100_000] {
            *rows.get_mut(value(raw)).unwrap() = Some(raw);
        }
        *rows.get_mut(value(64)).unwrap() = None;
        let expected: Vec<_> = (17..=100_000)
            .map(value)
            .filter(|&id| rows.get(id).unwrap().is_some())
            .collect();
        assert_eq!(rows.matching_ids(Option::is_some), expected);
    }

    #[test]
    fn candidate_rows_clone_only_writes_and_keep_namespace_order() {
        let facts: Vec<_> = (17..=4096).map(named).collect();
        let family = ValueFamily::of(&Namespace(17..=100_000), &facts);
        let template = family.rows(None::<usize>);
        let mut candidate = template.sparse_like(None);
        assert_eq!(candidate.row_count(), 0);
        for raw in [90_000, 1024, 42, 17, 128, 4096, 256, 33, 77, 84] {
            *candidate.get_mut(value(raw)).unwrap() = Some(raw);
        }
        let mut branch = candidate.clone();
        assert_eq!(branch.row_count(), 10);
        *branch.get_mut(value(42)).unwrap() = None;
        assert_eq!(candidate.get(value(42)), Some(&Some(42)));
        assert_eq!(branch.get(value(43)), Some(&None));
        assert_eq!(branch.get(value(16)), None);
        assert_eq!(branch.get_mut(value(100_001)), None);
        assert_eq!(
            branch.matching_ids(Option::is_some),
            [17, 33, 77, 84, 128, 256, 1024, 4096, 90_000].map(value)
        );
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
        assert!(matches!(family.index, FamilyIndex::Contiguous(10)));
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
    fn sparse_families_use_dense_or_hashed_indexes_accurately() {
        // Compact sparse span (`span <= 2048`) selects `FamilyIndex::Dense`.
        let dense_ids: Vec<u64> = (0..12).map(|value_index| 10 + value_index * 7).collect();
        let dense_facts: Vec<_> = dense_ids.iter().map(|&id| named(id)).collect();
        let dense = ValueFamily::of(&Namespace(1..=10_000), &dense_facts);
        assert!(matches!(dense.index, FamilyIndex::Dense { base: 10, .. }));
        for (pos, &id) in dense_ids.iter().enumerate() {
            assert_eq!(dense.index(value(id)), Some(pos));
            assert_eq!(dense.index(value(id + 1)), None);
        }
        assert_eq!(dense.index(value(9)), None);
        assert_eq!(dense.index(value(500)), None);

        // Wide sparse span (`span > 2048`) selects `FamilyIndex::Hashed`.
        let hashed_ids: Vec<u64> = (0..12).map(|value_index| 5 + value_index * 500).collect();
        let hashed_facts: Vec<_> = hashed_ids.iter().map(|&id| named(id)).collect();
        let hashed = ValueFamily::of(&Namespace(1..=100_000), &hashed_facts);
        assert!(matches!(hashed.index, FamilyIndex::Hashed { .. }));
        for (pos, &id) in hashed_ids.iter().enumerate() {
            assert_eq!(hashed.index(value(id)), Some(pos));
            assert_eq!(hashed.index(value(id + 1)), None);
        }
        assert_eq!(hashed.index(value(4)), None);
        assert_eq!(hashed.index(value(99_999)), None);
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
        assert!(!rows.overflow.is_promoted());
        assert_eq!(rows.overflow.len(), 16);
        *rows.get_mut(value(105)).unwrap() = 777;
        assert_eq!(rows.overflow.len(), 16);

        // Overflow writes 17..40 spill into open-addressed slots in descending order.
        for offset in (200u64..224u64).rev() {
            *rows.get_mut(value(offset)).unwrap() = offset as usize * 5;
        }
        assert!(rows.overflow.is_promoted());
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
