//! Checking a later write must preserve the storage origins remembered for
//! earlier operations. Share unchanged groups of roots between saved states
//! so a write copies its group instead of the entire machine's map.

use std::borrow::Borrow;
use std::collections::{BTreeMap, btree_map};
use std::ops::Bound::{Included, Unbounded};
use std::sync::Arc;

use crate::descriptors::descriptor_lifetimes::DescriptorLocation;

// A step that changes one root's row copies that root's whole page, and the
// saved state that later drops the copy frees all of it. Replay changes a
// few roots per step, so small pages keep both cheap; the page list stays
// short because it holds only pages that have rows. In two alternating
// release checks of popcount (2026-11-25), four roots per page used about 4%
// less CPU than 64.
const ROOTS_PER_PAGE: u64 = 4;
type Page<Value> = (u64, Arc<BTreeMap<DescriptorLocation, Value>>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LocationMap<Value> {
    // Sorted page coordinates preserve ordinary location ordering. Keeping
    // only actual pages also bounds storage for sparse, untrusted root IDs.
    pages: Vec<Page<Value>>,
}

impl<Value> Default for LocationMap<Value> {
    fn default() -> Self {
        Self { pages: Vec::new() }
    }
}

impl<Value> LocationMap<Value> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    fn page(&self, location: &DescriptorLocation) -> Result<usize, usize> {
        let page = (location.root.get() - 1) / ROOTS_PER_PAGE;
        self.pages.binary_search_by_key(&page, |(page, _)| *page)
    }

    pub(super) fn get(&self, location: &DescriptorLocation) -> Option<&Value> {
        self.pages.get(self.page(location).ok()?)?.1.get(location)
    }

    pub(super) fn contains_key(&self, location: &DescriptorLocation) -> bool {
        self.get(location).is_some()
    }

    /// All descendants are consecutive in the page ordered by (root, path).
    pub(super) fn descendants<'a>(
        &'a self,
        prefix: impl Borrow<DescriptorLocation> + 'a,
    ) -> impl Iterator<Item = (&'a DescriptorLocation, &'a Value)> {
        let start = prefix.borrow();
        let rows = self
            .page(start)
            .ok()
            .map(|index| self.pages[index].1.range((Included(start), Unbounded)));
        rows.into_iter()
            .flatten()
            .take_while(move |(location, _)| prefix.borrow().contains(location))
    }

    pub(super) fn iter(&self) -> Iter<'_, Value> {
        Iter {
            pages: self.pages.iter(),
            current: None,
        }
    }

    /// Visit differing rows in location order. Shared pages have identical rows.
    pub(super) fn for_each_difference(
        &self,
        other: &Self,
        mut visit: impl FnMut(&DescriptorLocation, Option<&Value>, Option<&Value>),
    ) where
        Value: PartialEq,
    {
        let left = self.pages.iter().map(|(number, page)| (number, page));
        let right = other.pages.iter().map(|(number, page)| (number, page));
        visit_ordered_pairs(left, right, |_, a, b| match (a, b) {
            (Some(a), Some(b)) if Arc::ptr_eq(a, b) => {}
            (Some(a), Some(b)) => {
                visit_ordered_pairs(a.iter(), b.iter(), |key, left, right| {
                    if left != right {
                        visit(key, left, right);
                    }
                });
            }
            (Some(page), None) => {
                for (key, value) in page.iter() {
                    visit(key, Some(value), None);
                }
            }
            (None, Some(page)) => {
                for (key, value) in page.iter() {
                    visit(key, None, Some(value));
                }
            }
            (None, None) => unreachable!(),
        });
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = &DescriptorLocation> {
        self.iter().map(|(location, _)| location)
    }
}

/// Walk two ordered maps once, pairing entries with the same key.
fn visit_ordered_pairs<'a, K: 'a + Ord, V: 'a>(
    mut left: impl Iterator<Item = (&'a K, &'a V)>,
    mut right: impl Iterator<Item = (&'a K, &'a V)>,
    mut visit: impl FnMut(&'a K, Option<&'a V>, Option<&'a V>),
) {
    let mut a = left.next();
    let mut b = right.next();
    while let (Some((left_key, left_value)), Some((right_key, right_value))) = (a, b) {
        match left_key.cmp(right_key) {
            std::cmp::Ordering::Less => {
                visit(left_key, Some(left_value), None);
                a = left.next();
            }
            std::cmp::Ordering::Greater => {
                visit(right_key, None, Some(right_value));
                b = right.next();
            }
            std::cmp::Ordering::Equal => {
                visit(left_key, Some(left_value), Some(right_value));
                a = left.next();
                b = right.next();
            }
        }
    }
    for (key, value) in a.into_iter().chain(left) {
        visit(key, Some(value), None);
    }
    for (key, value) in b.into_iter().chain(right) {
        visit(key, None, Some(value));
    }
}

impl<Value: Clone + PartialEq> LocationMap<Value> {
    pub(super) fn remove(&mut self, location: &DescriptorLocation) -> Option<Value> {
        let index = self.page(location).ok()?;
        let page = Arc::make_mut(&mut self.pages[index].1);
        let removed = page.remove(location);
        if page.is_empty() {
            self.pages.remove(index);
        }
        removed
    }

    pub(super) fn get_mut(&mut self, location: &DescriptorLocation) -> Option<&mut Value> {
        let index = self.page(location).ok()?;
        let page = &mut self.pages.get_mut(index)?.1;
        if !page.contains_key(location) {
            return None;
        }
        Arc::make_mut(page).get_mut(location)
    }

    pub(super) fn insert(&mut self, location: DescriptorLocation, value: Value) -> Option<Value> {
        let index = match self.page(&location) {
            Ok(index) => index,
            Err(index) => {
                self.pages.insert(
                    index,
                    (
                        (location.root.get() - 1) / ROOTS_PER_PAGE,
                        Arc::new(BTreeMap::new()),
                    ),
                );
                index
            }
        };
        let page = &mut self.pages[index].1;
        // A saved state shares this page. Rewriting a value it already holds
        // leaves the map unchanged, so keep sharing instead of copying the page.
        if Arc::get_mut(page).is_none()
            && let Some(existing) = page.get(&location)
            && *existing == value
        {
            return Some(value);
        }
        Arc::make_mut(page).insert(location, value)
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool) {
        self.pages.retain_mut(|(_, page)| {
            if let Some(page) = Arc::get_mut(page) {
                page.retain(|location, value| keep(location, value));
                return !page.is_empty();
            }
            // A saved state shares this page. Copy only the rows that stay,
            // and only once a row leaves; an unchanged page stays shared.
            let mut rows = page.iter();
            let mut kept = 0;
            let removed = rows.by_ref().find(|(location, value)| {
                let stays = keep(location, value);
                kept += usize::from(stays);
                !stays
            });
            if removed.is_none() {
                return true;
            }
            let mut copy = page
                .iter()
                .take(kept)
                .map(|(location, value)| (location.clone(), value.clone()))
                .collect::<Vec<_>>();
            copy.extend(
                rows.filter(|(location, value)| keep(location, value))
                    .map(|(location, value)| (location.clone(), value.clone())),
            );
            if copy.is_empty() {
                return false;
            }
            *page = Arc::new(copy.into_iter().collect());
            true
        });
    }

    /// Intersects two maps by key, reusing shared pages in O(1) when both
    /// branches point at the exact same `Arc` page and skipping pages absent
    /// from either side.
    pub(super) fn intersect_with(
        &self,
        other: &Self,
        mut merge: impl FnMut(&Value, &Value) -> Value,
    ) -> Self {
        let mut pages = Vec::new();
        let mut left_index = 0;
        let mut right_index = 0;
        while left_index < self.pages.len() && right_index < other.pages.len() {
            let (left_num, left_page) = &self.pages[left_index];
            let (right_num, right_page) = &other.pages[right_index];
            match left_num.cmp(right_num) {
                std::cmp::Ordering::Less => left_index += 1,
                std::cmp::Ordering::Greater => right_index += 1,
                std::cmp::Ordering::Equal => {
                    if Arc::ptr_eq(left_page, right_page) {
                        pages.push((*left_num, Arc::clone(left_page)));
                    } else {
                        let mut merged = BTreeMap::new();
                        for (location, left_value) in left_page.iter() {
                            if let Some(right_value) = right_page.get(location) {
                                merged.insert(location.clone(), merge(left_value, right_value));
                            }
                        }
                        if !merged.is_empty() {
                            pages.push((*left_num, Arc::new(merged)));
                        }
                    }
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        Self { pages }
    }
}

impl<Value: Clone + PartialEq> Extend<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn extend<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(&mut self, items: Items) {
        for (location, value) in items {
            self.insert(location, value);
        }
    }
}

impl<Value: Clone + PartialEq> FromIterator<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn from_iter<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(items: Items) -> Self {
        let mut locations = Self::new();
        locations.extend(items);
        locations
    }
}

impl<Value: Clone + PartialEq, const COUNT: usize> From<[(DescriptorLocation, Value); COUNT]>
    for LocationMap<Value>
{
    fn from(items: [(DescriptorLocation, Value); COUNT]) -> Self {
        items.into_iter().collect()
    }
}

pub(crate) struct Iter<'map, Value> {
    pages: std::slice::Iter<'map, Page<Value>>,
    current: Option<btree_map::Iter<'map, DescriptorLocation, Value>>,
}

impl<'map, Value> Iterator for Iter<'map, Value> {
    type Item = (&'map DescriptorLocation, &'map Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(value) = self.current.as_mut().and_then(Iterator::next) {
                return Some(value);
            }
            self.current = Some(self.pages.next()?.1.iter());
        }
    }
}

impl<'map, Value> IntoIterator for &'map LocationMap<Value> {
    type Item = (&'map DescriptorLocation, &'map Value);
    type IntoIter = Iter<'map, Value>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

pub(crate) struct IntoIter<Value> {
    pages: std::vec::IntoIter<Page<Value>>,
    current: Option<btree_map::IntoIter<DescriptorLocation, Value>>,
}

impl<Value: Clone> Iterator for IntoIter<Value> {
    type Item = (DescriptorLocation, Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some(value) = self.current.as_mut().and_then(Iterator::next) {
                return Some(value);
            }
            let (_, page) = self.pages.next()?;
            let page = Arc::try_unwrap(page).unwrap_or_else(|shared| (*shared).clone());
            self.current = Some(page.into_iter());
        }
    }
}

impl<Value: Clone> IntoIterator for LocationMap<Value> {
    type Item = (DescriptorLocation, Value);
    type IntoIter = IntoIter<Value>;

    fn into_iter(self) -> Self::IntoIter {
        IntoIter {
            pages: self.pages.into_iter(),
            current: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
    use semantic_vocabulary::{PlaceId, StructuralFieldId};
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn root(id: u64) -> DescriptorLocation {
        DescriptorLocation::whole(PlaceId::new(id).unwrap())
    }

    #[test]
    fn whole_root_finds_projected_rows_without_a_whole_root_entry() {
        let child = |id| {
            let mut location = root(id);
            location.path.push(DescriptorPathSegment::FixedIndex(0));
            location
        };
        let rows: LocationMap<_> = [1, 2, 3, 5, u64::MAX]
            .map(|id| (child(id), id))
            .into_iter()
            .collect();
        for id in [1, 2, 3, 5, u64::MAX] {
            assert_eq!(
                rows.descendants(root(id)).collect::<Vec<_>>(),
                [(&child(id), &id)]
            );
        }
        for missing in [4, 6, 9] {
            assert!(rows.descendants(root(missing)).next().is_none());
        }
    }

    #[derive(Debug)]
    struct Counted {
        value: u64,
        copies: Arc<AtomicUsize>,
    }

    impl Clone for Counted {
        fn clone(&self) -> Self {
            self.copies.fetch_add(1, Ordering::Relaxed);
            Self {
                value: self.value,
                copies: Arc::clone(&self.copies),
            }
        }
    }

    impl PartialEq for Counted {
        fn eq(&self, other: &Self) -> bool {
            self.value == other.value
        }
    }

    fn counted_roots(
        ids: std::ops::RangeInclusive<u64>,
        copies: &Arc<AtomicUsize>,
    ) -> LocationMap<Counted> {
        ids.map(|id| {
            (
                root(id),
                Counted {
                    value: id,
                    copies: Arc::clone(copies),
                },
            )
        })
        .collect()
    }

    #[test]
    fn rewriting_a_held_value_keeps_the_saved_page_shared() {
        let page = ROOTS_PER_PAGE;
        let held = page + 2;
        let copies = Arc::new(AtomicUsize::new(0));
        let before = counted_roots(1..=2 * page, &copies);
        let mut after = before.clone();
        after.insert(
            root(held),
            Counted {
                value: held,
                copies: Arc::clone(&copies),
            },
        );
        assert_eq!(copies.load(Ordering::Relaxed), 0);
        assert!(Arc::ptr_eq(&before.pages[1].1, &after.pages[1].1));
        // A different value still copies only its own page.
        after.insert(
            root(held),
            Counted {
                value: 7,
                copies: Arc::clone(&copies),
            },
        );
        assert_eq!(copies.load(Ordering::Relaxed), page as usize);
        assert!(Arc::ptr_eq(&before.pages[0].1, &after.pages[0].1));
        assert_eq!(before.get(&root(held)).unwrap().value, held);
        assert_eq!(after.get(&root(held)).unwrap().value, 7);
    }

    #[test]
    fn retaining_from_a_saved_state_copies_only_the_rows_that_stay() {
        let page = ROOTS_PER_PAGE;
        let copies = Arc::new(AtomicUsize::new(0));
        let before = counted_roots(1..=3 * page, &copies);
        let mut after = before.clone();
        let mut asked = Vec::new();
        // Page 0 keeps every row, page 1 loses its odd roots and page 2 empties.
        after.retain(|location, _| {
            let id = location.root.get();
            asked.push(id);
            id <= page || (id <= 2 * page && id % 2 == 0)
        });
        assert_eq!(
            asked,
            (1..=3 * page).collect::<Vec<_>>(),
            "each row is asked once, in order"
        );
        let halved = (page / 2) as usize;
        assert_eq!(copies.load(Ordering::Relaxed), halved);
        assert!(Arc::ptr_eq(&before.pages[0].1, &after.pages[0].1));
        assert_eq!(after.pages.len(), 2);
        assert_eq!(
            after.keys().map(|key| key.root.get()).collect::<Vec<_>>(),
            (1..=page)
                .chain((page + 2..=2 * page).step_by(2))
                .collect::<Vec<_>>()
        );
        assert_eq!(before.iter().count(), 3 * page as usize);
        // `before` still holds page 0, so dropping root 2 copies its other rows.
        after.retain(|location, _| location.root.get() != 2);
        let rest = page as usize - 1;
        assert_eq!(copies.load(Ordering::Relaxed), halved + rest);
        // Once no saved state holds a page, retain filters it in place.
        drop(before);
        after.retain(|location, _| location.root.get() > page);
        assert_eq!(copies.load(Ordering::Relaxed), halved + rest);
        assert_eq!(after.pages.len(), 1);
    }

    #[test]
    fn changing_one_snapshot_keeps_history_without_copying_every_root() {
        let copies = Arc::new(AtomicUsize::new(0));
        let before = (1..=1024)
            .map(|id| {
                (
                    root(id),
                    Counted {
                        value: id,
                        copies: Arc::clone(&copies),
                    },
                )
            })
            .collect::<LocationMap<_>>();
        let mut after = before.clone();
        assert_eq!(copies.load(Ordering::Relaxed), 0);
        after.get_mut(&root(65)).unwrap().value = 700;
        assert_eq!(copies.load(Ordering::Relaxed), ROOTS_PER_PAGE as usize);
        let mut differences = Vec::new();
        after.for_each_difference(&before, |key, a, b| {
            differences.push((key.clone(), a.unwrap().value, b.unwrap().value));
        });
        assert_eq!(differences, [(root(65), 700, 65)]);
        assert_eq!(before.get(&root(65)).unwrap().value, 65);
        assert_eq!(after.get(&root(65)).unwrap().value, 700);
        assert_eq!(after.get(&root(64)).unwrap().value, 64);
        assert!(Arc::ptr_eq(&before.pages[0].1, &after.pages[0].1));
        assert!(Arc::ptr_eq(&before.pages[2].1, &after.pages[2].1));
        // Saving another state lets a field change without changing the whole
        // root beside it or either earlier state.
        let mut projected = root(65);
        projected.path.push(DescriptorPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        ));
        let mut last = after.clone();
        last.insert(
            projected.clone(),
            Counted {
                value: 9,
                copies: Arc::clone(&copies),
            },
        );
        assert!(before.get(&projected).is_none());
        assert!(after.get(&projected).is_none());
        assert_eq!(last.get(&projected).unwrap().value, 9);
        assert_eq!(last.get(&root(65)).unwrap().value, 700);
    }

    #[test]
    fn sparse_roots_and_removal_keep_canonical_contents() {
        let mut locations = LocationMap::from([
            (root(u64::MAX), Some(7)),
            (root(65), None),
            (root(1), Some(9)),
        ]);
        assert_eq!(locations.pages.len(), 3);
        let before = locations.clone();
        locations.retain(|location, _| location.root.get() != 65);
        assert_eq!(before.get(&root(65)), Some(&None));
        assert_eq!(locations.get(&root(65)), None);
        let mut differences = Vec::new();
        before.for_each_difference(&locations, |key, a, b| {
            differences.push((key.clone(), a.copied(), b.copied()));
        });
        assert_eq!(differences, [(root(65), Some(None), None)]);
        assert_eq!(
            locations
                .iter()
                .map(|(key, value)| (key.root.get(), *value))
                .collect::<Vec<_>>(),
            [(1, Some(9)), (u64::MAX, Some(7))]
        );
        locations.retain(|_, _| false);
        assert_eq!(locations, LocationMap::new());
        assert_eq!(
            before
                .into_iter()
                .map(|(key, value)| (key.root.get(), value))
                .collect::<Vec<_>>(),
            [(1, Some(9)), (65, None), (u64::MAX, Some(7))]
        );
    }
}
