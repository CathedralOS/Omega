//! Persistent descriptor snapshots. The machine inventory fixes the dense IDs
//! of whole places and their initial projections. A snapshot indexes those IDs
//! directly and keeps only newly discovered projections in a sorted spill.
//! Both kinds name immutable rows in the same analysis, so changing a slot
//! never clones a neighbor's path or origin set.

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::sync::Arc;

use crate::descriptors::descriptor_lifetimes::{
    DescriptorContentsStep, DescriptorLocation, DescriptorPathSegment,
};
use semantic_vocabulary::PlaceId;

mod tables;
use tables::{Inventory, Tables};
mod batch;
pub(super) use batch::{merge_sorted_owned, sort_and_dedup_last_wins};
#[cfg(test)]
mod tests;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct LocationId(u32);

impl LocationId {
    pub(super) fn at(index: usize) -> Self {
        Self(
            index
                .try_into()
                .expect("descriptor location count exceeds u32"),
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ValueId(u32);

impl ValueId {
    const ABSENT: Self = Self(0);
    pub(super) const UNKNOWN: Self = Self(1);

    pub(super) fn append<Value>(values: &mut Vec<Value>, value: Value) -> Self {
        let id = Self::known(values.len());
        values.push(value);
        id
    }

    fn known(index: usize) -> Self {
        Self(
            u32::try_from(index)
                .ok()
                .and_then(|index| index.checked_add(2))
                .expect("descriptor value count exceeds u32"),
        )
    }
}

const BLOCK: usize = 128;

/// Short inventories copy just the flat u32 buffer. Large snapshots share
/// untouched blocks. No row owns a reference or has a destructor.
#[derive(Clone)]
enum DenseValues {
    Flat(Vec<ValueId>),
    Blocks(Vec<Arc<[ValueId]>>),
}

impl DenseValues {
    fn new(values: Vec<ValueId>) -> Self {
        if values.len() <= BLOCK {
            Self::Flat(values)
        } else {
            Self::Blocks(values.chunks(BLOCK).map(Arc::from).collect())
        }
    }

    #[inline]
    fn get(&self, index: usize) -> ValueId {
        match self {
            Self::Flat(ids) => ids[index],
            Self::Blocks(blocks) => blocks[index / BLOCK][index % BLOCK],
        }
    }

    fn set(&mut self, index: usize, value: ValueId) {
        match self {
            Self::Flat(ids) => ids[index] = value,
            Self::Blocks(blocks) => {
                Arc::make_mut(&mut blocks[index / BLOCK])[index % BLOCK] = value
            }
        }
    }
}

#[derive(Clone)]
struct Snapshot<Value> {
    tables: Arc<Tables<Value>>,
    dense: DenseValues,
    // Discovery order can differ between branches. Only key order is observable.
    extra: Vec<(LocationId, ValueId)>,
    len: usize,
}

#[derive(Clone)]
pub(crate) struct LocationMap<Value> {
    // A copied flow position shares its entire history until the first edit.
    snapshot: Option<Arc<Snapshot<Value>>>,
}

impl<Value> Default for LocationMap<Value> {
    fn default() -> Self {
        Self { snapshot: None }
    }
}

impl<Value: std::fmt::Debug> std::fmt::Debug for LocationMap<Value> {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        output.debug_map().entries(self.iter()).finish()
    }
}

impl<Value: PartialEq> PartialEq for LocationMap<Value> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}
impl<Value: Eq> Eq for LocationMap<Value> {}

impl<Value> Snapshot<Value> {
    fn lookup(
        &self,
        root: PlaceId,
        compare: impl Fn(&[DescriptorPathSegment]) -> Ordering,
    ) -> Option<(LocationId, ValueId)> {
        let inventory = &self.tables.inventory;
        let range = inventory.range(root);
        let start = range.start;
        if let Ok(offset) = inventory.keys[range].binary_search_by(|key| compare(&key.path)) {
            let index = start + offset;
            return Some((LocationId::at(index), self.dense.get(index)));
        }
        self.extra
            .binary_search_by(|&(id, _)| {
                let key = self.tables.key(id);
                key.root.cmp(&root).then_with(|| compare(&key.path))
            })
            .ok()
            .map(|index| self.extra[index])
    }

    fn put(&mut self, id: LocationId, value: ValueId) -> bool {
        let index = id.0 as usize;
        let previous = if index < self.tables.inventory.keys.len() {
            let previous = self.dense.get(index);
            if previous != value {
                self.dense.set(index, value);
            }
            previous
        } else {
            let key = self.tables.key(id);
            match self
                .extra
                .binary_search_by(|&(candidate, _)| self.tables.key(candidate).cmp(key))
            {
                Ok(index) if value == ValueId::ABSENT => self.extra.remove(index).1,
                Ok(index) => std::mem::replace(&mut self.extra[index].1, value),
                Err(index) => {
                    assert_ne!(value, ValueId::ABSENT);
                    self.extra.insert(index, (id, value));
                    ValueId::ABSENT
                }
            }
        };
        if previous == ValueId::ABSENT {
            self.len += 1;
        } else if value == ValueId::ABSENT {
            self.len -= 1;
        }
        previous == ValueId::ABSENT
    }

    fn rows<'view>(
        &'view self,
        start: Option<(PlaceId, &[DescriptorPathSegment])>,
    ) -> impl Iterator<Item = (LocationId, ValueId)> + use<'view, Value> {
        let inventory = &self.tables.inventory;
        let (mut dense, mut extra) = match start {
            None => (0, self.extra.as_slice()),
            Some((root, path)) => {
                let range = inventory.range(root);
                let dense = range.start
                    + inventory.keys[range].partition_point(|key| key.path.as_slice() < path);
                let split = self.extra.partition_point(|&(id, _)| {
                    let key = self.tables.key(id);
                    (key.root, key.path.as_slice()) < (root, path)
                });
                (dense, &self.extra[split..])
            }
        };
        std::iter::from_fn(move || {
            loop {
                let next = inventory.keys.get(dense);
                if let Some((&row, rest)) = extra.split_first()
                    && (dense == inventory.keys.len()
                        || self.tables.key(row.0) < &inventory.keys[dense])
                {
                    extra = rest;
                    return Some(row);
                }
                next?;
                let index = dense;
                dense += 1;
                let value = self.dense.get(index);
                if value != ValueId::ABSENT {
                    return Some((LocationId::at(index), value));
                }
            }
        })
    }
}

impl<Value> LocationMap<Value> {
    #[cfg(test)]
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn key(&self, id: LocationId) -> &DescriptorLocation {
        self.snapshot.as_ref().expect("interned key").tables.key(id)
    }

    pub(super) fn ids(&self) -> impl Iterator<Item = LocationId> {
        self.snapshot
            .iter()
            .flat_map(|snapshot| snapshot.rows(None).map(|(key, _)| key))
    }

    pub(super) fn is_empty(&self) -> bool {
        self.snapshot.as_ref().map_or(0, |snapshot| snapshot.len) == 0
    }

    pub(super) fn get(&self, location: &DescriptorLocation) -> Option<&Value> {
        self.get_by_parts(location.root, &location.path)
    }

    fn get_by(
        &self,
        root: PlaceId,
        compare: impl Fn(&[DescriptorPathSegment]) -> Ordering,
    ) -> Option<&Value> {
        let snapshot = self.snapshot.as_ref()?;
        let (_, value) = snapshot.lookup(root, compare)?;
        (value != ValueId::ABSENT).then(|| snapshot.tables.value(value))
    }

    pub(super) fn get_by_parts(
        &self,
        root: PlaceId,
        path: &[DescriptorPathSegment],
    ) -> Option<&Value> {
        self.get_by(root, |stored| stored.cmp(path))
    }

    pub(super) fn get_by_steps(
        &self,
        root: PlaceId,
        steps: &[DescriptorContentsStep],
    ) -> Option<&Value> {
        self.get_by(root, |path| {
            for (segment, step) in path.iter().zip(steps) {
                let DescriptorContentsStep::Address(address) = step else {
                    // A dynamic element cannot be an exact address.
                    return Ordering::Less;
                };
                let order = segment.cmp(address);
                if !order.is_eq() {
                    return order;
                }
            }
            path.len().cmp(&steps.len())
        })
    }

    pub(super) fn get_whole(&self, root: PlaceId) -> Option<&Value> {
        let snapshot = self.snapshot.as_ref()?;
        let inventory = &snapshot.tables.inventory;
        let first = inventory.range(root).start;
        if inventory
            .keys
            .get(first)
            .is_some_and(|key| key.root == root && key.path.is_empty())
        {
            let id = snapshot.dense.get(first);
            return (id != ValueId::ABSENT).then(|| snapshot.tables.value(id));
        }
        if snapshot.extra.is_empty() {
            return None;
        }
        self.get_by_parts(root, &[])
    }

    fn rows<'view>(
        &'view self,
        start: Option<(PlaceId, &[DescriptorPathSegment])>,
    ) -> impl Iterator<Item = (&'view DescriptorLocation, &'view Value)> + use<'view, Value> {
        self.snapshot
            .as_ref()
            .map(|snapshot| {
                snapshot.rows(start).map(move |(key, value)| {
                    (snapshot.tables.key(key), snapshot.tables.value(value))
                })
            })
            .into_iter()
            .flatten()
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        self.rows(None)
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &DescriptorLocation> {
        self.iter().map(|(key, _)| key)
    }

    pub(super) fn rows_for_root(
        &self,
        root: PlaceId,
    ) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        self.rows(Some((root, &[])))
            .take_while(move |(key, _)| key.root == root)
    }

    pub(super) fn projected_rows(
        &self,
        root: PlaceId,
    ) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        self.rows_for_root(root)
            .skip_while(|(key, _)| key.path.is_empty())
    }

    pub(super) fn projected_rows_starting_with(
        &self,
        root: PlaceId,
        first: Option<DescriptorPathSegment>,
    ) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        self.rows(Some((root, first.as_slice())))
            .skip_while(move |(key, _)| key.root == root && key.path.is_empty())
            .take_while(move |(key, _)| key.root == root && key.path.starts_with(first.as_slice()))
    }

    pub(super) fn descendants<'map>(
        &'map self,
        prefix: impl Borrow<DescriptorLocation> + 'map,
    ) -> impl Iterator<Item = (&'map DescriptorLocation, &'map Value)> {
        let start = prefix.borrow();
        self.rows(Some((start.root, &start.path)))
            .take_while(move |(key, _)| prefix.borrow().contains(key))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct SubtreeChange {
    pub(super) inserted_root: bool,
    pub(super) removed_descendants: bool,
}

/// A join reuses the arriving handle when both states belong to this analysis.
/// Independently prepared maps can have equal IDs for unrelated keys or values.
pub(super) enum Join<Value> {
    Keep,
    Arriving,
    Set(Value),
}

impl<Value> Snapshot<Value> {
    // Compare dense IDs in blocks, interleaving only the extra rows that
    // precede a changed key. Discovery order never decides join order.
    fn differences(&self, other: &Self, mut visit: impl FnMut(LocationId, ValueId, ValueId)) {
        // Both spills are sorted by location. Branches usually share long
        // runs of identical handles. Advance over those without looking up
        // paths in the append tables or building a temporary merged snapshot.
        let mut left = self.extra.as_slice();
        let mut right = other.extra.as_slice();
        let mut extra = std::iter::from_fn(|| {
            loop {
                let order = match (left.first(), right.first()) {
                    (Some(first), Some(second)) if first == second => {
                        left = &left[1..];
                        right = &right[1..];
                        continue;
                    }
                    (Some((first, _)), Some((second, _))) if first == second => Ordering::Equal,
                    (Some((first, _)), Some((second, _))) => {
                        self.tables.key(*first).cmp(self.tables.key(*second))
                    }
                    (Some(_), None) => Ordering::Less,
                    (None, Some(_)) => Ordering::Greater,
                    (None, None) => return None,
                };
                return Some(match order {
                    Ordering::Less => {
                        let &(id, value) = left.split_off_first()?;
                        (id, value, ValueId::ABSENT)
                    }
                    Ordering::Greater => {
                        let &(id, value) = right.split_off_first()?;
                        (id, ValueId::ABSENT, value)
                    }
                    Ordering::Equal => {
                        let &(id, value) = left.split_off_first()?;
                        (id, value, right.split_off_first()?.1)
                    }
                });
            }
        })
        .peekable();
        let mut compare = |start: usize, previous: &[ValueId], arriving: &[ValueId]| {
            if previous == arriving {
                return;
            }
            for (offset, (&before, &after)) in previous.iter().zip(arriving).enumerate() {
                if before == after {
                    continue;
                }
                let index = start + offset;
                while let Some((id, old, new)) = extra
                    .next_if(|&(id, _, _)| self.tables.key(id) < &self.tables.inventory.keys[index])
                {
                    visit(id, old, new);
                }
                visit(LocationId::at(index), before, after);
            }
        };
        match (&self.dense, &other.dense) {
            (DenseValues::Flat(before), DenseValues::Flat(after)) => compare(0, before, after),
            (DenseValues::Blocks(before), DenseValues::Blocks(after)) => {
                for (index, (previous, arriving)) in before.iter().zip(after).enumerate() {
                    if !Arc::ptr_eq(previous, arriving) {
                        compare(index * BLOCK, previous, arriving);
                    }
                }
            }
            (DenseValues::Blocks(_), DenseValues::Flat(_))
            | (DenseValues::Flat(_), DenseValues::Blocks(_)) => {
                unreachable!("same inventory has one block layout")
            }
        }
        for (id, before, after) in extra {
            visit(id, before, after);
        }
    }
}

impl<Value: Clone + PartialEq> LocationMap<Value> {
    pub(super) fn join(
        &self,
        other: &Self,
        mut decide: impl FnMut(&DescriptorLocation, Option<&Value>, Option<&Value>) -> Join<Value>,
        mut changed: impl FnMut(&Self, LocationId, &Value, bool),
    ) -> Option<Self> {
        let mut result = None;
        if let (Some(left), Some(right)) = (&self.snapshot, &other.snapshot)
            && Arc::ptr_eq(&left.tables, &right.tables)
        {
            if Arc::ptr_eq(left, right) {
                return None;
            }
            let tables = &left.tables;
            left.differences(right, |id, before, after| {
                let previous = (before != ValueId::ABSENT).then(|| tables.value(before));
                let arriving = (after != ValueId::ABSENT).then(|| tables.value(after));
                if previous == arriving {
                    return;
                }
                let value = match decide(tables.key(id), previous, arriving) {
                    Join::Keep => return,
                    Join::Arriving => after,
                    Join::Set(value) => tables.store(value),
                };
                assert_ne!(value, ValueId::ABSENT);
                let result = result.get_or_insert_with(|| self.clone());
                let inserted = result
                    .snapshot
                    .as_mut()
                    .map(Arc::make_mut)
                    .expect("cloned snapshot")
                    .put(id, value);
                changed(result, id, tables.value(value), inserted);
            });
        } else {
            self.for_each_difference(other, |key, previous, arriving| {
                let value = match decide(key, previous, arriving) {
                    Join::Keep => return,
                    Join::Arriving => arriving.expect("incoming row").clone(),
                    Join::Set(value) => value,
                };
                let result = result.get_or_insert_with(|| self.clone());
                let (id, change) = result.write(key.clone(), value, false);
                changed(
                    result,
                    id,
                    result.get(key).expect("joined row"),
                    change.inserted_root,
                );
            });
        }
        result
    }

    fn for_each_difference(
        &self,
        other: &Self,
        mut visit: impl FnMut(&DescriptorLocation, Option<&Value>, Option<&Value>),
    ) {
        let mut left = self.iter().peekable();
        let mut right = other.iter().peekable();
        while let (Some(&(key, previous)), Some(&(next, arriving))) = (left.peek(), right.peek()) {
            match key.cmp(next) {
                Ordering::Less => {
                    visit(key, Some(previous), None);
                    left.next();
                }
                Ordering::Greater => {
                    visit(next, None, Some(arriving));
                    right.next();
                }
                Ordering::Equal => {
                    if previous != arriving {
                        visit(key, Some(previous), Some(arriving));
                    }
                    left.next();
                    right.next();
                }
            }
        }
        for (key, value) in left {
            visit(key, Some(value), None);
        }
        for (key, value) in right {
            visit(key, None, Some(value));
        }
    }
}
