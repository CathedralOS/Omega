//! Checking a later write must preserve the storage origins remembered for
//! earlier operations. Share unchanged groups of roots between saved states
//! so a write copies its group instead of the entire machine's map.

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::sync::Arc;

use semantic_vocabulary::PlaceId;

use crate::descriptors::descriptor_lifetimes::DescriptorLocation;

// A step that changes one root's row copies that root's whole page, and the
// saved state that later drops the copy frees all of it. Replay changes a
// few roots per step, so small pages keep both cheap; the page list stays
// short because it holds only pages that have rows. Each page holds a flat
// sorted Vec instead of a BTreeMap so 1–6 entry pages avoid B-tree node
// allocation, pointer chasing, and tree-rebuilding on copy-on-write.
const ROOTS_PER_PAGE: u64 = 4;
type PageRows<Value> = Vec<(DescriptorLocation, Value)>;
type Page<Value> = (u64, Arc<PageRows<Value>>);

#[derive(Clone, Debug)]
pub(crate) struct LocationMap<Value> {
    // Sorted page coordinates preserve ordinary location ordering. Keeping
    // only actual pages also bounds storage for sparse, untrusted root IDs.
    pages: Vec<Page<Value>>,
}

impl<Value: PartialEq> PartialEq for LocationMap<Value> {
    fn eq(&self, other: &Self) -> bool {
        self.pages.len() == other.pages.len()
            && self
                .pages
                .iter()
                .zip(&other.pages)
                .all(|((ln, lp), (rn, rp))| ln == rn && (Arc::ptr_eq(lp, rp) || lp == rp))
    }
}

impl<Value: Eq> Eq for LocationMap<Value> {}

impl<Value> Default for LocationMap<Value> {
    fn default() -> Self {
        Self { pages: Vec::new() }
    }
}

impl<Value> LocationMap<Value> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.pages.is_empty()
    }

    fn page_for_root(&self, root: PlaceId) -> Result<usize, usize> {
        let page = (root.get() - 1) / ROOTS_PER_PAGE;
        self.pages.binary_search_by_key(&page, |(page, _)| *page)
    }

    fn page(&self, location: &DescriptorLocation) -> Result<usize, usize> {
        self.page_for_root(location.root)
    }

    pub(super) fn get(&self, location: &DescriptorLocation) -> Option<&Value> {
        let rows = &self.pages.get(self.page(location).ok()?)?.1;
        let idx = rows.binary_search_by(|(key, _)| key.cmp(location)).ok()?;
        Some(&rows[idx].1)
    }

    /// Look up `DescriptorLocation::whole(root)` without constructing a
    /// `DescriptorLocation` value. Empty paths sort before non-empty paths for
    /// the same root, so `(root, false)` uniquely identifies the whole root.
    pub(super) fn get_whole(&self, root: PlaceId) -> Option<&Value> {
        let rows = &self.pages.get(self.page_for_root(root).ok()?)?.1;
        let idx = rows
            .binary_search_by(|(key, _)| (key.root, !key.path.is_empty()).cmp(&(root, false)))
            .ok()?;
        Some(&rows[idx].1)
    }

    /// Borrow all non-empty projected rows stored under `root` in path order.
    pub(super) fn projected_rows(&self, root: PlaceId) -> &[(DescriptorLocation, Value)] {
        let Ok(index) = self.page_for_root(root) else {
            return &[];
        };
        let rows = self.pages[index].1.as_slice();
        let start = rows.partition_point(|(key, _)| {
            key.root < root || (key.root == root && key.path.is_empty())
        });
        let mut end = start;
        while end < rows.len() && rows[end].0.root == root {
            end += 1;
        }
        &rows[start..end]
    }

    /// All descendants are consecutive in the page ordered by (root, path).
    pub(super) fn descendants<'a>(
        &'a self,
        prefix: impl Borrow<DescriptorLocation> + 'a,
    ) -> impl Iterator<Item = (&'a DescriptorLocation, &'a Value)> {
        let start = prefix.borrow();
        let slice = self
            .page(start)
            .ok()
            .map(|index| {
                let rows = self.pages[index].1.as_slice();
                let pos = rows.partition_point(|(key, _)| key < start);
                &rows[pos..]
            })
            .unwrap_or(&[]);
        slice
            .iter()
            .map(|(location, value)| (location, value))
            .take_while(move |(location, _)| prefix.borrow().contains(location))
    }

    pub(super) fn iter(&self) -> Iter<'_, Value> {
        Iter {
            pages: self.pages.iter(),
            current: [].iter(),
        }
    }

    /// Visit differing rows in location order using `same` to skip equal entries.
    fn for_each_difference_with(
        &self,
        other: &Self,
        mut same: impl FnMut(&Value, &Value) -> bool,
        mut visit: impl FnMut(&DescriptorLocation, Option<&Value>, Option<&Value>),
    ) {
        let left = self.pages.iter().map(|(number, page)| (number, page));
        let right = other.pages.iter().map(|(number, page)| (number, page));
        visit_ordered_pairs(left, right, |_, a, b| match (a, b) {
            (Some(a), Some(b)) if Arc::ptr_eq(a, b) => {}
            (Some(a), Some(b)) => {
                visit_ordered_pairs(
                    a.iter().map(|(k, v)| (k, v)),
                    b.iter().map(|(k, v)| (k, v)),
                    |key, left, right| match (left, right) {
                        (Some(l), Some(r)) if same(l, r) => {}
                        _ => visit(key, left, right),
                    },
                );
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

    #[cfg(test)]
    pub(super) fn for_each_difference(
        &self,
        other: &Self,
        visit: impl FnMut(&DescriptorLocation, Option<&Value>, Option<&Value>),
    ) where
        Value: PartialEq,
    {
        self.for_each_difference_with(other, |left, right| left == right, visit);
    }
}

impl<V: Eq> LocationMap<Arc<V>> {
    /// Visit differing `Arc<V>` rows in location order, skipping both shared
    /// pages and unchanged sibling `Arc` entries inside a detached page via
    /// pointer identity.
    pub(super) fn for_each_difference_shared(
        &self,
        other: &Self,
        visit: impl FnMut(&DescriptorLocation, Option<&Arc<V>>, Option<&Arc<V>>),
    ) {
        self.for_each_difference_with(
            other,
            |left, right| Arc::ptr_eq(left, right) || left == right,
            visit,
        );
    }

    /// Insert or update an `Arc<V>` entry, checking pointer equality before
    /// deep value equality or copy-on-write page detachment.
    pub(super) fn insert_shared_tracking_new(
        &mut self,
        location: DescriptorLocation,
        value: Arc<V>,
        on_new: impl FnOnce(&DescriptorLocation),
    ) -> Option<Arc<V>> {
        let index = match self.page(&location) {
            Ok(index) => index,
            Err(index) => {
                on_new(&location);
                let page_num = (location.root.get() - 1) / ROOTS_PER_PAGE;
                self.pages
                    .insert(index, (page_num, Arc::new(vec![(location, value)])));
                return None;
            }
        };
        let page = &mut self.pages[index].1;
        match page.binary_search_by(|(key, _)| key.cmp(&location)) {
            Ok(pos) => {
                if Arc::ptr_eq(&page[pos].1, &value)
                    || (Arc::get_mut(page).is_none() && *page[pos].1 == *value)
                {
                    return Some(value);
                }
                Some(std::mem::replace(&mut Arc::make_mut(page)[pos].1, value))
            }
            Err(pos) => {
                on_new(&location);
                Arc::make_mut(page).insert(pos, (location, value));
                None
            }
        }
    }

    /// Insert or update an `Arc<V>` slot from an owned `V`, allocating via
    /// `wrap` only when the key is new or its stored value actually changes.
    pub(super) fn insert_value_tracking_new(
        &mut self,
        location: DescriptorLocation,
        value: V,
        wrap: impl FnOnce(V) -> Arc<V>,
        on_new: impl FnOnce(&DescriptorLocation),
    ) {
        let index = match self.page(&location) {
            Ok(index) => index,
            Err(index) => {
                on_new(&location);
                let page_num = (location.root.get() - 1) / ROOTS_PER_PAGE;
                self.pages
                    .insert(index, (page_num, Arc::new(vec![(location, wrap(value))])));
                return;
            }
        };
        let page = &mut self.pages[index].1;
        match page.binary_search_by(|(key, _)| key.cmp(&location)) {
            Ok(pos) => {
                if *page[pos].1 == value {
                    return;
                }
                Arc::make_mut(page)[pos].1 = wrap(value);
            }
            Err(pos) => {
                on_new(&location);
                Arc::make_mut(page).insert(pos, (location, wrap(value)));
            }
        }
    }

    /// Replace `root` with `value` and drain all strict descendants, checking
    /// `Arc::ptr_eq` and value equality before allocating or copying the page.
    pub(super) fn replace_subtree_value(
        &mut self,
        root: DescriptorLocation,
        value: V,
        wrap: impl FnOnce(V) -> Arc<V>,
        on_new_root: impl FnOnce(&DescriptorLocation),
    ) -> bool {
        let index = match self.page(&root) {
            Ok(index) => index,
            Err(index) => {
                on_new_root(&root);
                let page_num = (root.root.get() - 1) / ROOTS_PER_PAGE;
                self.pages
                    .insert(index, (page_num, Arc::new(vec![(root, wrap(value))])));
                return false;
            }
        };
        let page = &mut self.pages[index].1;
        let start = page.partition_point(|(key, _)| key < &root);
        let has_exact = page.get(start).is_some_and(|(key, _)| key == &root);
        let desc_start = start + usize::from(has_exact);
        let mut desc_end = desc_start;
        while desc_end < page.len() && root.contains(&page[desc_end].0) {
            desc_end += 1;
        }
        let had_descendants = desc_end > desc_start;
        if !had_descendants && has_exact && *page[start].1 == value {
            return false;
        }
        if !has_exact {
            on_new_root(&root);
        }
        let shared = wrap(value);
        let mutable = Arc::make_mut(page);
        if had_descendants {
            mutable.drain(desc_start..desc_end);
        }
        if has_exact {
            mutable[start].1 = shared;
        } else {
            mutable.insert(start, (root, shared));
        }
        had_descendants
    }
}

impl<Value> LocationMap<Value> {
    pub(super) fn keys(&self) -> impl Iterator<Item = &DescriptorLocation> {
        self.iter().map(|(location, _)| location)
    }

    /// Construct a `LocationMap` directly from per-root entries, sorting once
    /// and packing consecutive roots into pages without per-slot `Vec::insert`.
    pub(super) fn from_root_entries(
        mut roots: Vec<(PlaceId, Option<Value>, Vec<(DescriptorLocation, Value)>)>,
    ) -> Self {
        roots.sort_by_key(|(root, _, _)| *root);
        let mut pages: Vec<Page<Value>> =
            Vec::with_capacity(roots.len().div_ceil(ROOTS_PER_PAGE as usize));
        for (root, whole, mut projected) in roots {
            if !projected.is_empty() {
                projected.sort_by(|(a, _), (b, _)| a.path.cmp(&b.path));
                let mut deduped: Vec<(DescriptorLocation, Value)> =
                    Vec::with_capacity(projected.len());
                for entry in projected {
                    if let Some(last) = deduped.last_mut()
                        && last.0.path == entry.0.path
                    {
                        *last = entry;
                    } else {
                        deduped.push(entry);
                    }
                }
                projected = deduped;
            }
            let page_num = (root.get() - 1) / ROOTS_PER_PAGE;
            let total = usize::from(whole.is_some()) + projected.len();
            if total == 0 {
                continue;
            }
            let target_rows: &mut PageRows<Value> = if let Some((last_num, last_page)) =
                pages.last_mut()
                && *last_num == page_num
            {
                Arc::get_mut(last_page).expect("newly constructed page has unique ownership")
            } else {
                pages.push((page_num, Arc::new(Vec::with_capacity(total))));
                Arc::get_mut(&mut pages.last_mut().unwrap().1)
                    .expect("newly constructed page has unique ownership")
            };
            let duplicate_root = target_rows
                .last()
                .is_some_and(|(last_loc, _)| last_loc.root >= root);
            if !duplicate_root {
                if let Some(val) = whole {
                    target_rows.push((DescriptorLocation::whole(root), val));
                }
                target_rows.extend(projected);
            } else {
                if let Some(val) = whole {
                    let loc = DescriptorLocation::whole(root);
                    match target_rows.binary_search_by(|(k, _)| k.cmp(&loc)) {
                        Ok(pos) => target_rows[pos].1 = val,
                        Err(pos) => target_rows.insert(pos, (loc, val)),
                    }
                }
                for (loc, val) in projected {
                    match target_rows.binary_search_by(|(k, _)| k.cmp(&loc)) {
                        Ok(pos) => target_rows[pos].1 = val,
                        Err(pos) => target_rows.insert(pos, (loc, val)),
                    }
                }
            }
        }
        Self { pages }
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
            Ordering::Less => {
                visit(left_key, Some(left_value), None);
                a = left.next();
            }
            Ordering::Greater => {
                visit(right_key, None, Some(right_value));
                b = right.next();
            }
            Ordering::Equal => {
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
        let pos = self.pages[index]
            .1
            .binary_search_by(|(key, _)| key.cmp(location))
            .ok()?;
        let page = Arc::make_mut(&mut self.pages[index].1);
        let (_, removed) = page.remove(pos);
        if page.is_empty() {
            self.pages.remove(index);
        }
        Some(removed)
    }

    #[cfg(test)]
    pub(super) fn get_mut(&mut self, location: &DescriptorLocation) -> Option<&mut Value> {
        let index = self.page(location).ok()?;
        let pos = self.pages[index]
            .1
            .binary_search_by(|(key, _)| key.cmp(location))
            .ok()?;
        Some(&mut Arc::make_mut(&mut self.pages[index].1)[pos].1)
    }

    pub(super) fn insert(&mut self, location: DescriptorLocation, value: Value) -> Option<Value> {
        self.insert_tracking_new(location, value, |_| {})
    }

    /// Insert or update `location`, invoking `on_new` only when the key was
    /// not previously present. Avoids a separate `contains_key` lookup.
    pub(super) fn insert_tracking_new(
        &mut self,
        location: DescriptorLocation,
        value: Value,
        on_new: impl FnOnce(&DescriptorLocation),
    ) -> Option<Value> {
        let index = match self.page(&location) {
            Ok(index) => index,
            Err(index) => {
                on_new(&location);
                let page_num = (location.root.get() - 1) / ROOTS_PER_PAGE;
                self.pages
                    .insert(index, (page_num, Arc::new(vec![(location, value)])));
                return None;
            }
        };
        let page = &mut self.pages[index].1;
        match page.binary_search_by(|(key, _)| key.cmp(&location)) {
            Ok(pos) => {
                // A saved state shares this page. Rewriting a value it already holds
                // leaves the map unchanged, so keep sharing instead of copying the page.
                if Arc::get_mut(page).is_none() && page[pos].1 == value {
                    return Some(value);
                }
                Some(std::mem::replace(&mut Arc::make_mut(page)[pos].1, value))
            }
            Err(pos) => {
                on_new(&location);
                Arc::make_mut(page).insert(pos, (location, value));
                None
            }
        }
    }

    /// Replace `root` with `value` and remove all strict descendants of `root`
    /// in a single contiguous drain. Returns `true` if any strict descendants
    /// were removed.
    #[cfg(test)]
    pub(super) fn replace_subtree(
        &mut self,
        root: DescriptorLocation,
        value: Value,
        on_new_root: impl FnOnce(&DescriptorLocation),
    ) -> bool {
        let index = match self.page(&root) {
            Ok(index) => index,
            Err(index) => {
                on_new_root(&root);
                let page_num = (root.root.get() - 1) / ROOTS_PER_PAGE;
                self.pages
                    .insert(index, (page_num, Arc::new(vec![(root, value)])));
                return false;
            }
        };
        let page = &mut self.pages[index].1;
        let start = page.partition_point(|(key, _)| key < &root);
        let has_exact = page.get(start).is_some_and(|(key, _)| key == &root);
        let desc_start = start + usize::from(has_exact);
        let mut desc_end = desc_start;
        while desc_end < page.len() && root.contains(&page[desc_end].0) {
            desc_end += 1;
        }
        let had_descendants = desc_end > desc_start;
        if !had_descendants && has_exact && Arc::get_mut(page).is_none() && page[start].1 == value {
            return false;
        }
        if !has_exact {
            on_new_root(&root);
        }
        let mutable = Arc::make_mut(page);
        if had_descendants {
            mutable.drain(desc_start..desc_end);
        }
        if has_exact {
            mutable[start].1 = value;
        } else {
            mutable.insert(start, (root, value));
        }
        had_descendants
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool) {
        self.pages.retain_mut(|(_, page)| {
            if let Some(page) = Arc::get_mut(page) {
                page.retain(|(location, value)| keep(location, value));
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
            let mut copy = Vec::with_capacity(page.len() - 1);
            copy.extend(
                page.iter()
                    .take(kept)
                    .map(|(location, value)| (location.clone(), value.clone())),
            );
            copy.extend(
                rows.filter(|(location, value)| keep(location, value))
                    .map(|(location, value)| (location.clone(), value.clone())),
            );
            if copy.is_empty() {
                return false;
            }
            *page = Arc::new(copy);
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
        let mut pages = Vec::with_capacity(self.pages.len().min(other.pages.len()));
        let mut left_index = 0;
        let mut right_index = 0;
        while left_index < self.pages.len() && right_index < other.pages.len() {
            let (left_num, left_page) = &self.pages[left_index];
            let (right_num, right_page) = &other.pages[right_index];
            match left_num.cmp(right_num) {
                Ordering::Less => left_index += 1,
                Ordering::Greater => right_index += 1,
                Ordering::Equal => {
                    if Arc::ptr_eq(left_page, right_page) {
                        pages.push((*left_num, Arc::clone(left_page)));
                    } else {
                        let mut merged = Vec::with_capacity(left_page.len().min(right_page.len()));
                        let (mut li, mut ri) = (0, 0);
                        while li < left_page.len() && ri < right_page.len() {
                            match left_page[li].0.cmp(&right_page[ri].0) {
                                Ordering::Less => li += 1,
                                Ordering::Greater => ri += 1,
                                Ordering::Equal => {
                                    merged.push((
                                        left_page[li].0.clone(),
                                        merge(&left_page[li].1, &right_page[ri].1),
                                    ));
                                    li += 1;
                                    ri += 1;
                                }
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

    /// Merge a strictly sorted, deduplicated batch of entries into `self` in
    /// O(N + M) per touched page instead of repeated O(N) `Vec::insert` shifts.
    /// Existing keys are overwritten by the incoming values, matching `insert`.
    pub(super) fn extend_sorted(&mut self, entries: Vec<(DescriptorLocation, Value)>) {
        debug_assert!(entries.windows(2).all(|w| w[0].0 < w[1].0));
        if entries.is_empty() {
            return;
        }
        if entries.len() <= 4 {
            for (location, value) in entries {
                self.insert(location, value);
            }
            return;
        }
        let mut iter = entries.into_iter().peekable();
        let mut page_cursor = 0usize;
        while let Some((first_loc, _)) = iter.peek() {
            let page_num = (first_loc.root.get() - 1) / ROOTS_PER_PAGE;
            let mut chunk = Vec::new();
            while let Some((loc, _)) = iter.peek() {
                if (loc.root.get() - 1) / ROOTS_PER_PAGE != page_num {
                    break;
                }
                chunk.push(iter.next().expect("peeked entry"));
            }
            let rel = self.pages[page_cursor..]
                .binary_search_by_key(&page_num, |(existing_num, _)| *existing_num);
            match rel {
                Err(offset) => {
                    let index = page_cursor + offset;
                    self.pages.insert(index, (page_num, Arc::new(chunk)));
                    page_cursor = index + 1;
                }
                Ok(offset) => {
                    let index = page_cursor + offset;
                    let page = &mut self.pages[index].1;
                    // When a saved state shares this page and every incoming
                    // entry already matches its stored value, keep sharing.
                    if Arc::strong_count(page) > 1 && page_already_matches(page.as_slice(), &chunk)
                    {
                        page_cursor = index + 1;
                        continue;
                    }
                    let merged = if let Some(existing) = Arc::get_mut(page) {
                        let old = std::mem::take(existing);
                        merge_sorted_owned(old, chunk)
                    } else {
                        merge_sorted_cloned(page.as_slice(), chunk)
                    };
                    *page = Arc::new(merged);
                    page_cursor = index + 1;
                }
            }
        }
    }

    /// Replace each root in a strictly sorted, deduplicated batch and drain all
    /// strict descendants of each root from existing rows, in O(N + M) per
    /// touched page instead of repeated O(N) `replace_subtree` shifts.
    pub(super) fn replace_subtrees_sorted(&mut self, entries: Vec<(DescriptorLocation, Value)>) {
        debug_assert!(entries.windows(2).all(|w| w[0].0 < w[1].0));
        if entries.is_empty() {
            return;
        }
        let mut iter = entries.into_iter().peekable();
        let mut page_cursor = 0usize;
        while let Some((first_loc, _)) = iter.peek() {
            let page_num = (first_loc.root.get() - 1) / ROOTS_PER_PAGE;
            let mut chunk = Vec::new();
            while let Some((loc, _)) = iter.peek() {
                if (loc.root.get() - 1) / ROOTS_PER_PAGE != page_num {
                    break;
                }
                chunk.push(iter.next().expect("peeked entry"));
            }
            let rel = self.pages[page_cursor..]
                .binary_search_by_key(&page_num, |(existing_num, _)| *existing_num);
            match rel {
                Err(offset) => {
                    let index = page_cursor + offset;
                    self.pages.insert(index, (page_num, Arc::new(chunk)));
                    page_cursor = index + 1;
                }
                Ok(offset) => {
                    let index = page_cursor + offset;
                    let page = &mut self.pages[index].1;
                    let merged = if let Some(existing) = Arc::get_mut(page) {
                        let old = std::mem::take(existing);
                        replace_subtrees_owned(old, chunk)
                    } else {
                        replace_subtrees_cloned(page.as_slice(), chunk)
                    };
                    *page = Arc::new(merged);
                    page_cursor = index + 1;
                }
            }
        }
    }
}

fn replace_subtrees_owned<Value>(
    existing: Vec<(DescriptorLocation, Value)>,
    incoming: Vec<(DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut left = existing.into_iter().peekable();
    let mut right = incoming.into_iter().peekable();
    let mut active_prefixes: Vec<DescriptorLocation> = Vec::new();
    while let (Some((lk, _)), Some((rk, _))) = (left.peek(), right.peek()) {
        while active_prefixes
            .last()
            .is_some_and(|prefix| !prefix.contains(lk))
        {
            active_prefixes.pop();
        }
        if !active_prefixes.is_empty() {
            let _ = left.next();
            continue;
        }
        match lk.cmp(rk) {
            Ordering::Less => merged.push(left.next().expect("peeked")),
            Ordering::Greater => {
                let (k, v) = right.next().expect("peeked");
                while active_prefixes
                    .last()
                    .is_some_and(|prefix| !prefix.contains(&k))
                {
                    active_prefixes.pop();
                }
                active_prefixes.push(k.clone());
                merged.push((k, v));
            }
            Ordering::Equal => {
                let _ = left.next();
                let (k, v) = right.next().expect("peeked");
                while active_prefixes
                    .last()
                    .is_some_and(|prefix| !prefix.contains(&k))
                {
                    active_prefixes.pop();
                }
                active_prefixes.push(k.clone());
                merged.push((k, v));
            }
        }
    }
    for (lk, lv) in left {
        while active_prefixes
            .last()
            .is_some_and(|prefix| !prefix.contains(&lk))
        {
            active_prefixes.pop();
        }
        if active_prefixes.is_empty() {
            merged.push((lk, lv));
        }
    }
    merged.extend(right);
    merged
}

fn replace_subtrees_cloned<Value: Clone>(
    existing: &[(DescriptorLocation, Value)],
    incoming: Vec<(DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut left = existing.iter().peekable();
    let mut right = incoming.into_iter().peekable();
    let mut active_prefixes: Vec<DescriptorLocation> = Vec::new();
    while let (Some((lk, _)), Some((rk, _))) = (left.peek(), right.peek()) {
        while active_prefixes
            .last()
            .is_some_and(|prefix| !prefix.contains(lk))
        {
            active_prefixes.pop();
        }
        if !active_prefixes.is_empty() {
            let _ = left.next();
            continue;
        }
        match lk.cmp(rk) {
            Ordering::Less => {
                let (k, v) = left.next().expect("peeked");
                merged.push((k.clone(), v.clone()));
            }
            Ordering::Greater => {
                let (k, v) = right.next().expect("peeked");
                while active_prefixes
                    .last()
                    .is_some_and(|prefix| !prefix.contains(&k))
                {
                    active_prefixes.pop();
                }
                active_prefixes.push(k.clone());
                merged.push((k, v));
            }
            Ordering::Equal => {
                let _ = left.next();
                let (k, v) = right.next().expect("peeked");
                while active_prefixes
                    .last()
                    .is_some_and(|prefix| !prefix.contains(&k))
                {
                    active_prefixes.pop();
                }
                active_prefixes.push(k.clone());
                merged.push((k, v));
            }
        }
    }
    for (lk, lv) in left {
        while active_prefixes
            .last()
            .is_some_and(|prefix| !prefix.contains(lk))
        {
            active_prefixes.pop();
        }
        if active_prefixes.is_empty() {
            merged.push((lk.clone(), lv.clone()));
        }
    }
    merged.extend(right);
    merged
}

fn page_already_matches<Value: PartialEq>(
    existing: &[(DescriptorLocation, Value)],
    incoming: &[(DescriptorLocation, Value)],
) -> bool {
    let mut ei = 0usize;
    for (inc_loc, inc_val) in incoming {
        while ei < existing.len() && existing[ei].0 < *inc_loc {
            ei += 1;
        }
        if ei >= existing.len() || existing[ei].0 != *inc_loc || existing[ei].1 != *inc_val {
            return false;
        }
        ei += 1;
    }
    true
}

fn merge_sorted_owned<Value>(
    existing: Vec<(DescriptorLocation, Value)>,
    incoming: Vec<(DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut left = existing.into_iter().peekable();
    let mut right = incoming.into_iter().peekable();
    while let (Some((lk, _)), Some((rk, _))) = (left.peek(), right.peek()) {
        match lk.cmp(rk) {
            Ordering::Less => merged.push(left.next().expect("peeked")),
            Ordering::Greater => merged.push(right.next().expect("peeked")),
            Ordering::Equal => {
                let _ = left.next();
                merged.push(right.next().expect("peeked"));
            }
        }
    }
    merged.extend(left);
    merged.extend(right);
    merged
}

fn merge_sorted_cloned<Value: Clone>(
    existing: &[(DescriptorLocation, Value)],
    incoming: Vec<(DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut left = existing.iter().peekable();
    let mut right = incoming.into_iter().peekable();
    while let (Some((lk, _)), Some((rk, _))) = (left.peek(), right.peek()) {
        match lk.cmp(rk) {
            Ordering::Less => {
                let (k, v) = left.next().expect("peeked");
                merged.push((k.clone(), v.clone()));
            }
            Ordering::Greater => merged.push(right.next().expect("peeked")),
            Ordering::Equal => {
                let _ = left.next();
                merged.push(right.next().expect("peeked"));
            }
        }
    }
    merged.extend(left.map(|(k, v)| (k.clone(), v.clone())));
    merged.extend(right);
    merged
}

impl<Value: Clone + PartialEq> Extend<(DescriptorLocation, Value)> for LocationMap<Value> {
    fn extend<Items: IntoIterator<Item = (DescriptorLocation, Value)>>(&mut self, items: Items) {
        let mut entries: Vec<(DescriptorLocation, Value)> = items.into_iter().collect();
        if entries.len() <= 4 {
            for (location, value) in entries {
                self.insert(location, value);
            }
            return;
        }
        // Stable sort + keep last-write-wins matches sequential `insert`.
        entries.sort_by(|(a, _), (b, _)| a.cmp(b));
        let mut deduped: Vec<(DescriptorLocation, Value)> = Vec::with_capacity(entries.len());
        for entry in entries {
            if let Some(last) = deduped.last_mut()
                && last.0 == entry.0
            {
                *last = entry;
            } else {
                deduped.push(entry);
            }
        }
        self.extend_sorted(deduped);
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
    current: std::slice::Iter<'map, (DescriptorLocation, Value)>,
}

impl<'map, Value> Iterator for Iter<'map, Value> {
    type Item = (&'map DescriptorLocation, &'map Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((location, value)) = self.current.next() {
                return Some((location, value));
            }
            self.current = self.pages.next()?.1.iter();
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
    current: Option<std::vec::IntoIter<(DescriptorLocation, Value)>>,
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

    fn field(id: u64, f: u64) -> DescriptorLocation {
        let mut loc = root(id);
        loc.path.push(DescriptorPathSegment::Field(
            StructuralFieldId::new(f).unwrap(),
        ));
        loc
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
            assert_eq!(rows.get_whole(PlaceId::new(missing).unwrap()), None);
        }
        assert_eq!(rows.get_whole(PlaceId::new(1).unwrap()), None);
        let mut with_whole = rows.clone();
        with_whole.insert(root(1), 100);
        with_whole.insert(root(5), 500);
        assert_eq!(with_whole.get_whole(PlaceId::new(1).unwrap()), Some(&100));
        assert_eq!(with_whole.get_whole(PlaceId::new(5).unwrap()), Some(&500));
        assert_eq!(with_whole.get_whole(PlaceId::new(2).unwrap()), None);
        assert_eq!(with_whole.get(&child(1)), Some(&1));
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
    fn replace_subtree_drains_strict_descendants_and_keeps_siblings() {
        let mut deep = field(1, 1);
        deep.path.push(DescriptorPathSegment::FixedIndex(0));
        let mut deeper = field(1, 1);
        deeper.path.push(DescriptorPathSegment::FixedIndex(1));
        let sibling = field(1, 2);

        let mut map = LocationMap::from([
            (root(1), 10),
            (field(1, 1), 11),
            (deep.clone(), 110),
            (deeper.clone(), 111),
            (sibling.clone(), 12),
        ]);
        let before = map.clone();
        let mut newly_added = false;
        assert!(map.replace_subtree(field(1, 1), 99, |_| newly_added = true));
        assert!(!newly_added);
        assert_eq!(map.get(&root(1)), Some(&10));
        assert_eq!(map.get(&field(1, 1)), Some(&99));
        assert_eq!(map.get(&deep), None);
        assert_eq!(map.get(&deeper), None);
        assert_eq!(map.get(&sibling), Some(&12));
        assert!(map.replace_subtree(root(1), 77, |_| newly_added = true));
        assert!(!newly_added);
        assert_eq!(map.get_whole(PlaceId::new(1).unwrap()), Some(&77));
        assert!(map.projected_rows(PlaceId::new(1).unwrap()).is_empty());
        assert_eq!(before.get(&deep), Some(&110));
        assert_eq!(before.get(&sibling), Some(&12));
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

    #[test]
    fn extend_sorted_matches_sequential_insert_and_preserves_shared_pages() {
        let mut base = LocationMap::new();
        for i in 1..=12u64 {
            base.insert(field(1, i), i);
        }
        let saved = base.clone();
        // Re-inserting identical values across >4 entries keeps the shared page untouched.
        let identical: Vec<_> = (2..=8u64).map(|i| (field(1, i), i)).collect();
        base.extend_sorted(identical);
        assert!(Arc::ptr_eq(&base.pages[0].1, &saved.pages[0].1));

        // Updating existing keys, inserting new keys across multiple pages, and
        // deduplicating via `Extend` must agree with sequential `insert`.
        let updates: Vec<_> = vec![
            (field(1, 2), 200),
            (field(1, 13), 130),
            (field(1, 2), 201),
            (field(5, 1), 51),
            (field(5, 2), 52),
            (field(9, 1), 91),
            (field(9, 2), 92),
        ];
        let mut expected = saved.clone();
        for (loc, val) in &updates {
            expected.insert(loc.clone(), *val);
        }
        base.extend(updates);
        assert_eq!(base, expected);
        assert_eq!(saved.get(&field(1, 2)), Some(&2));
    }

    #[test]
    fn replace_subtrees_sorted_matches_sequential_replace_subtree() {
        let indexed = |r: u64, f: u64, idx: u64| {
            let mut loc = field(r, f);
            loc.path.push(DescriptorPathSegment::FixedIndex(idx));
            loc
        };
        let mut base = LocationMap::new();
        for r in [1u64, 5] {
            base.insert(root(r), r * 1000);
            for f in 1..=4u64 {
                base.insert(field(r, f), r * 100 + f);
                for idx in 0..3u64 {
                    base.insert(indexed(r, f, idx), r * 100 + f * 10 + idx);
                }
            }
        }
        let saved = base.clone();
        let replacements = vec![
            (field(1, 1), 901),
            (field(1, 3), 903),
            (indexed(1, 3, 1), 9031),
            (field(5, 2), 952),
            (field(5, 4), 954),
            (field(9, 1), 991),
        ];
        let mut expected = saved.clone();
        for (loc, val) in &replacements {
            expected.replace_subtree(loc.clone(), *val, |_| {});
        }
        base.replace_subtrees_sorted(replacements);
        assert_eq!(base, expected);
        assert_eq!(saved.get(&indexed(1, 1, 0)), Some(&110));
    }
}
