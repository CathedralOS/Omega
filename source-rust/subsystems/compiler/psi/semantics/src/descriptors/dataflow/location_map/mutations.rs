use std::cmp::Ordering;
use std::sync::Arc;

use semantic_vocabulary::PlaceId;

use crate::descriptors::descriptor_lifetimes::DescriptorLocation;

use super::pages::{chunk_index_for, push_split_chunks, push_split_chunks_iter};
use super::{
    CHUNK_SPLIT_THRESHOLD, CHUNK_TARGET, ChunkRows, LocationMap, Page, PageData, ROOTS_PER_PAGE,
    StoredLocation, SubtreeChange, cmp_stored, eq_stored, extend_sorted_page, intersect_page_data,
    replace_subtrees_page, retain_chunk, retain_shared_slice, wrap_entries,
};

fn insert_into_page<Value: Clone, Incoming>(
    page: &mut Arc<PageData<Value>>,
    location: StoredLocation,
    incoming: Incoming,
    is_unchanged: impl FnOnce(&Value, &Incoming, bool) -> bool,
    on_unchanged: impl FnOnce(Incoming) -> Option<Value>,
    make_value: impl FnOnce(Incoming) -> Value,
    on_new: impl FnOnce(&DescriptorLocation),
) -> Option<Value> {
    match page.as_ref() {
        PageData::Flat(rows) => {
            match rows.binary_search_by(|(key, _)| cmp_stored(key, &location)) {
                Ok(pos) => {
                    let shared = Arc::strong_count(page) > 1;
                    if is_unchanged(&rows[pos].1, &incoming, shared) {
                        return on_unchanged(incoming);
                    }
                    let PageData::Flat(rows_mut) = Arc::make_mut(page) else {
                        unreachable!();
                    };
                    Some(std::mem::replace(
                        &mut rows_mut[pos].1,
                        make_value(incoming),
                    ))
                }
                Err(pos) => {
                    on_new(location.as_ref());
                    let PageData::Flat(rows_mut) = Arc::make_mut(page) else {
                        unreachable!();
                    };
                    rows_mut.insert(pos, (location, make_value(incoming)));
                    if rows_mut.len() > CHUNK_SPLIT_THRESHOLD {
                        let owned = std::mem::take(rows_mut);
                        *Arc::get_mut(page).expect("uniquely owned after make_mut") =
                            PageData::from_sorted_rows(owned);
                    }
                    None
                }
            }
        }
        PageData::Chunked(chunks) => {
            let ci = chunk_index_for(chunks, location.as_ref());
            match chunks[ci].binary_search_by(|(key, _)| cmp_stored(key, &location)) {
                Ok(pos) => {
                    let shared = Arc::strong_count(page) > 1 || Arc::strong_count(&chunks[ci]) > 1;
                    if is_unchanged(&chunks[ci][pos].1, &incoming, shared) {
                        return on_unchanged(incoming);
                    }
                    let PageData::Chunked(chunks_mut) = Arc::make_mut(page) else {
                        unreachable!();
                    };
                    let chunk_mut = Arc::make_mut(&mut chunks_mut[ci]);
                    Some(std::mem::replace(
                        &mut chunk_mut[pos].1,
                        make_value(incoming),
                    ))
                }
                Err(pos) => {
                    on_new(location.as_ref());
                    let PageData::Chunked(chunks_mut) = Arc::make_mut(page) else {
                        unreachable!();
                    };
                    let chunk_mut = Arc::make_mut(&mut chunks_mut[ci]);
                    chunk_mut.insert(pos, (location, make_value(incoming)));
                    if chunk_mut.len() > CHUNK_SPLIT_THRESHOLD {
                        let split_at = chunk_mut.len() / 2;
                        let right = chunk_mut.split_off(split_at);
                        chunks_mut.insert(ci + 1, Arc::new(right));
                    }
                    None
                }
            }
        }
    }
}

fn replace_subtree_on_page<Value: Clone, Incoming>(
    page: &mut Arc<PageData<Value>>,
    root: StoredLocation,
    incoming: Incoming,
    is_same: impl FnOnce(&Value, &Incoming, bool) -> bool,
    make_value: impl FnOnce(Incoming) -> Value,
    on_keys_changed: impl FnOnce(&DescriptorLocation, SubtreeChange),
) {
    match page.as_ref() {
        PageData::Flat(rows) => {
            let start = rows.partition_point(|(key, _)| key.as_ref() < root.as_ref());
            let has_exact = rows
                .get(start)
                .is_some_and(|(key, _)| eq_stored(key, &root));
            let desc_start = start + usize::from(has_exact);
            let mut desc_end = desc_start;
            while desc_end < rows.len() && root.contains(rows[desc_end].0.as_ref()) {
                desc_end += 1;
            }
            let had_descendants = desc_end > desc_start;
            if !had_descendants
                && has_exact
                && is_same(&rows[start].1, &incoming, Arc::strong_count(page) > 1)
            {
                return;
            }
            if !has_exact || had_descendants {
                on_keys_changed(
                    root.as_ref(),
                    SubtreeChange {
                        inserted_root: !has_exact,
                        removed_descendants: had_descendants,
                    },
                );
            }
            let value = make_value(incoming);
            let PageData::Flat(mutable) = Arc::make_mut(page) else {
                unreachable!();
            };
            if had_descendants {
                mutable.drain(desc_start..desc_end);
            }
            if has_exact {
                mutable[start].1 = value;
            } else {
                mutable.insert(start, (root, value));
                if mutable.len() > CHUNK_SPLIT_THRESHOLD {
                    let owned = std::mem::take(mutable);
                    *Arc::get_mut(page).expect("uniquely owned after make_mut") =
                        PageData::from_sorted_rows(owned);
                }
            }
        }
        PageData::Chunked(chunks) => {
            let first_ci = chunk_index_for(chunks, root.as_ref());
            let raw_start =
                chunks[first_ci].partition_point(|(key, _)| key.as_ref() < root.as_ref());
            // Fast path: `root` is strictly greater than every key on this page.
            if raw_start == chunks[first_ci].len() && first_ci + 1 == chunks.len() {
                on_keys_changed(root.as_ref(), SubtreeChange::INSERT);
                let value = make_value(incoming);
                let PageData::Chunked(chunks_mut) = Arc::make_mut(page) else {
                    unreachable!();
                };
                let chunk_mut = Arc::make_mut(&mut chunks_mut[first_ci]);
                chunk_mut.push((root, value));
                if chunk_mut.len() > CHUNK_SPLIT_THRESHOLD {
                    let split_at = chunk_mut.len() / 2;
                    let right = chunk_mut.split_off(split_at);
                    chunks_mut.push(Arc::new(right));
                }
                return;
            }
            let (start_ci, start_pos) = if raw_start < chunks[first_ci].len() {
                (first_ci, raw_start)
            } else {
                (first_ci + 1, 0)
            };
            let has_exact = eq_stored(&chunks[start_ci][start_pos].0, &root);
            let (desc_ci, desc_pos) = if has_exact {
                if start_pos + 1 < chunks[start_ci].len() {
                    (start_ci, start_pos + 1)
                } else {
                    (start_ci + 1, 0)
                }
            } else {
                (start_ci, start_pos)
            };
            let (mut end_ci, mut end_pos) = (desc_ci, desc_pos);
            while end_ci < chunks.len() {
                let chunk = &chunks[end_ci];
                if end_pos == 0 && root.contains(chunk[chunk.len() - 1].0.as_ref()) {
                    end_ci += 1;
                    continue;
                }
                while end_pos < chunk.len() && root.contains(chunk[end_pos].0.as_ref()) {
                    end_pos += 1;
                }
                if end_pos == chunk.len() {
                    end_ci += 1;
                    end_pos = 0;
                } else {
                    break;
                }
            }
            let had_descendants = (end_ci, end_pos) != (desc_ci, desc_pos);
            if !had_descendants && has_exact {
                let shared =
                    Arc::strong_count(page) > 1 || Arc::strong_count(&chunks[start_ci]) > 1;
                if is_same(&chunks[start_ci][start_pos].1, &incoming, shared) {
                    return;
                }
            }
            if !has_exact || had_descendants {
                on_keys_changed(
                    root.as_ref(),
                    SubtreeChange {
                        inserted_root: !has_exact,
                        removed_descendants: had_descendants,
                    },
                );
            }
            let value = make_value(incoming);
            let PageData::Chunked(chunks_mut) = Arc::make_mut(page) else {
                unreachable!();
            };
            if !had_descendants {
                let chunk_mut = Arc::make_mut(&mut chunks_mut[start_ci]);
                if has_exact {
                    chunk_mut[start_pos].1 = value;
                } else {
                    chunk_mut.insert(start_pos, (root, value));
                    if chunk_mut.len() > CHUNK_SPLIT_THRESHOLD {
                        let split_at = chunk_mut.len() / 2;
                        let right = chunk_mut.split_off(split_at);
                        chunks_mut.insert(start_ci + 1, Arc::new(right));
                    }
                }
            } else if end_ci == start_ci {
                let chunk_mut = Arc::make_mut(&mut chunks_mut[start_ci]);
                chunk_mut.drain(desc_pos..end_pos);
                if has_exact {
                    chunk_mut[start_pos].1 = value;
                } else {
                    chunk_mut.insert(start_pos, (root, value));
                }
            } else {
                if desc_ci == start_ci {
                    let chunk_mut = Arc::make_mut(&mut chunks_mut[start_ci]);
                    chunk_mut.truncate(desc_pos);
                    if has_exact {
                        chunk_mut[start_pos].1 = value;
                    } else {
                        chunk_mut.push((root, value));
                    }
                } else {
                    Arc::make_mut(&mut chunks_mut[start_ci])[start_pos].1 = value;
                }
                if end_ci < chunks_mut.len() && end_pos > 0 {
                    Arc::make_mut(&mut chunks_mut[end_ci]).drain(..end_pos);
                }
                if end_ci > start_ci + 1 {
                    chunks_mut.drain((start_ci + 1)..end_ci);
                }
            }
        }
    }
}

impl<V: Eq> LocationMap<Arc<V>> {
    /// Visit differing `Arc<V>` rows in location order, skipping both shared
    /// pages, shared chunks, and unchanged sibling `Arc` entries inside a
    /// detached chunk via pointer identity.
    pub(in crate::descriptors::dataflow) fn for_each_difference_shared_key(
        &self,
        other: &Self,
        visit: impl FnMut(&StoredLocation, Option<&Arc<V>>, Option<&Arc<V>>),
    ) {
        self.for_each_difference_with(
            other,
            |left, right| Arc::ptr_eq(left, right) || left == right,
            visit,
        );
    }

    /// Insert or update an `Arc<V>` entry using a pre-shared key, checking
    /// pointer equality before deep value equality or copy-on-write page
    /// detachment.
    pub(in crate::descriptors::dataflow) fn insert_shared_key_tracking_new(
        &mut self,
        location: StoredLocation,
        value: Arc<V>,
        on_new: impl FnOnce(&DescriptorLocation),
    ) -> Option<Arc<V>> {
        let index = match self.page(location.as_ref()) {
            Ok(index) => index,
            Err(index) => {
                on_new(location.as_ref());
                let page_num = (location.root.get() - 1) / ROOTS_PER_PAGE;
                self.pages.insert(
                    index,
                    (page_num, Arc::new(PageData::Flat(vec![(location, value)]))),
                );
                return None;
            }
        };
        insert_into_page(
            &mut self.pages[index].1,
            location,
            value,
            |existing, incoming, shared| {
                Arc::ptr_eq(existing, incoming)
                    || (shared && *existing.as_ref() == *incoming.as_ref())
            },
            Some,
            |incoming| incoming,
            on_new,
        )
    }

    /// Insert or update an `Arc<V>` slot from an owned `V`, allocating via
    /// `wrap` only when the key is new or its stored value actually changes.
    pub(in crate::descriptors::dataflow) fn insert_value_tracking_new(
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
                self.pages.insert(
                    index,
                    (
                        page_num,
                        Arc::new(PageData::Flat(vec![(Arc::new(location), wrap(value))])),
                    ),
                );
                return;
            }
        };
        let _ = insert_into_page(
            &mut self.pages[index].1,
            Arc::new(location),
            value,
            |existing, incoming, _shared| *existing.as_ref() == *incoming,
            |_| None,
            wrap,
            on_new,
        );
    }

    /// Compare before allocating the replacement or copying a shared page.
    pub(in crate::descriptors::dataflow) fn replace_subtree_value(
        &mut self,
        root: DescriptorLocation,
        value: V,
        wrap: impl FnOnce(V) -> Arc<V>,
        on_keys_changed: impl FnOnce(&DescriptorLocation, SubtreeChange),
    ) {
        self.replace_subtree_with(
            root,
            value,
            |existing, incoming, _shared| *existing.as_ref() == *incoming,
            wrap,
            on_keys_changed,
        );
    }
}

impl<Value> LocationMap<Value> {
    pub(in crate::descriptors::dataflow) fn keys(
        &self,
    ) -> impl Iterator<Item = &DescriptorLocation> {
        self.iter().map(|(location, _)| location)
    }

    /// Construct a `LocationMap` directly from per-root entries whose
    /// `projected` lists are already strictly sorted and deduplicated in path
    /// order. Large pages automatically split into chunks with large roots
    /// isolated from neighboring scalar roots.
    pub(in crate::descriptors::dataflow) fn from_sorted_root_entries(
        mut roots: Vec<(PlaceId, Option<Value>, Vec<(DescriptorLocation, Value)>)>,
    ) -> Self {
        if roots.len() > 1 && !roots.windows(2).all(|w| w[0].0 < w[1].0) {
            roots.sort_by_key(|(root, _, _)| *root);
        }
        let mut pages: Vec<Page<Value>> =
            Vec::with_capacity(roots.len().div_ceil(ROOTS_PER_PAGE as usize));
        let mut iter = roots.into_iter().peekable();
        while let Some((first_root, _, _)) = iter.peek() {
            let page_num = (first_root.get() - 1) / ROOTS_PER_PAGE;
            let mut page_roots: Vec<(PlaceId, Option<Value>, Vec<(DescriptorLocation, Value)>)> =
                Vec::with_capacity(ROOTS_PER_PAGE as usize);
            let mut total_rows = 0usize;
            let mut has_duplicate_root = false;
            while let Some((root, _, _)) = iter.peek() {
                if (root.get() - 1) / ROOTS_PER_PAGE != page_num {
                    break;
                }
                let entry = iter.next().expect("peeked root");
                debug_assert!(entry.2.windows(2).all(|w| w[0].0.root == entry.0
                    && w[1].0.root == entry.0
                    && w[0].0.path < w[1].0.path));
                if page_roots
                    .last()
                    .is_some_and(|(prev, _, _)| *prev == entry.0)
                {
                    has_duplicate_root = true;
                }
                total_rows += usize::from(entry.1.is_some()) + entry.2.len();
                page_roots.push(entry);
            }
            if total_rows == 0 {
                continue;
            }
            let page_data = if has_duplicate_root {
                let mut rows: ChunkRows<Value> = Vec::with_capacity(total_rows);
                for (root, whole, projected) in page_roots {
                    if let Some(val) = whole {
                        let loc = DescriptorLocation::whole(root);
                        match rows.binary_search_by(|(k, _)| k.as_ref().cmp(&loc)) {
                            Ok(pos) => rows[pos].1 = val,
                            Err(pos) => rows.insert(pos, (Arc::new(loc), val)),
                        }
                    }
                    for (loc, val) in projected {
                        match rows.binary_search_by(|(k, _)| k.as_ref().cmp(&loc)) {
                            Ok(pos) => rows[pos].1 = val,
                            Err(pos) => rows.insert(pos, (Arc::new(loc), val)),
                        }
                    }
                }
                PageData::from_sorted_rows(rows)
            } else if total_rows <= CHUNK_SPLIT_THRESHOLD {
                let mut rows: ChunkRows<Value> = Vec::with_capacity(total_rows);
                for (root, whole, projected) in page_roots {
                    if let Some(val) = whole {
                        rows.push((Arc::new(DescriptorLocation::whole(root)), val));
                    }
                    rows.extend(projected.into_iter().map(|(loc, val)| (Arc::new(loc), val)));
                }
                PageData::Flat(rows)
            } else {
                // Isolate large roots into their own `CHUNK_TARGET`-sized chunks
                // so updates to a neighboring scalar root on the same 4-root page
                // never clone the large root's rows.
                let mut chunks: Vec<Arc<ChunkRows<Value>>> =
                    Vec::with_capacity(total_rows.div_ceil(CHUNK_TARGET) + 2);
                let mut small_buf: ChunkRows<Value> = Vec::new();
                for (root, whole, projected) in page_roots {
                    let root_len = usize::from(whole.is_some()) + projected.len();
                    if root_len == 0 {
                        continue;
                    }
                    if root_len > CHUNK_TARGET {
                        if !small_buf.is_empty() {
                            push_split_chunks(&mut chunks, std::mem::take(&mut small_buf));
                        }
                        let whole_iter = whole
                            .into_iter()
                            .map(|val| (Arc::new(DescriptorLocation::whole(root)), val));
                        let proj_iter =
                            projected.into_iter().map(|(loc, val)| (Arc::new(loc), val));
                        push_split_chunks_iter(&mut chunks, root_len, whole_iter.chain(proj_iter));
                    } else {
                        if small_buf.len() + root_len > CHUNK_TARGET && !small_buf.is_empty() {
                            chunks.push(Arc::new(std::mem::take(&mut small_buf)));
                        }
                        if let Some(val) = whole {
                            small_buf.push((Arc::new(DescriptorLocation::whole(root)), val));
                        }
                        small_buf
                            .extend(projected.into_iter().map(|(loc, val)| (Arc::new(loc), val)));
                    }
                }
                if !small_buf.is_empty() {
                    push_split_chunks(&mut chunks, small_buf);
                }
                PageData::Chunked(chunks)
            };
            pages.push((page_num, Arc::new(page_data)));
        }
        Self {
            pages: pages.into(),
        }
    }
}

/// Walk two ordered maps once, pairing entries with the same key.
pub(super) fn visit_ordered_pairs<'a, K: 'a + Ord, V: 'a>(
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
    pub(in crate::descriptors::dataflow) fn remove(
        &mut self,
        location: &DescriptorLocation,
    ) -> Option<Value> {
        let index = self.page(location).ok()?;
        let page = &mut self.pages[index].1;
        let removed = match page.as_ref() {
            PageData::Flat(rows) => {
                let pos = rows
                    .binary_search_by(|(key, _)| key.as_ref().cmp(location))
                    .ok()?;
                let PageData::Flat(rows_mut) = Arc::make_mut(page) else {
                    unreachable!();
                };
                let (_, removed) = rows_mut.remove(pos);
                let empty = rows_mut.is_empty();
                (removed, empty)
            }
            PageData::Chunked(chunks) => {
                let after = chunks.partition_point(|chunk| chunk[0].0.as_ref() <= location);
                if after == 0 {
                    return None;
                }
                let ci = after - 1;
                let pos = chunks[ci]
                    .binary_search_by(|(key, _)| key.as_ref().cmp(location))
                    .ok()?;
                let PageData::Chunked(chunks_mut) = Arc::make_mut(page) else {
                    unreachable!();
                };
                let chunk_mut = Arc::make_mut(&mut chunks_mut[ci]);
                let (_, removed) = chunk_mut.remove(pos);
                if chunk_mut.is_empty() {
                    chunks_mut.remove(ci);
                }
                let empty = chunks_mut.is_empty();
                (removed, empty)
            }
        };
        if removed.1 {
            self.pages.remove(index);
        }
        Some(removed.0)
    }

    #[cfg(test)]
    pub(in crate::descriptors::dataflow) fn get_mut(
        &mut self,
        location: &DescriptorLocation,
    ) -> Option<&mut Value> {
        let index = self.page(location).ok()?;
        let page = &mut self.pages[index].1;
        match page.as_ref() {
            PageData::Flat(rows) => {
                let pos = rows
                    .binary_search_by(|(key, _)| key.as_ref().cmp(location))
                    .ok()?;
                let PageData::Flat(rows_mut) = Arc::make_mut(page) else {
                    unreachable!();
                };
                Some(&mut rows_mut[pos].1)
            }
            PageData::Chunked(chunks) => {
                let after = chunks.partition_point(|chunk| chunk[0].0.as_ref() <= location);
                if after == 0 {
                    return None;
                }
                let ci = after - 1;
                let pos = chunks[ci]
                    .binary_search_by(|(key, _)| key.as_ref().cmp(location))
                    .ok()?;
                let PageData::Chunked(chunks_mut) = Arc::make_mut(page) else {
                    unreachable!();
                };
                Some(&mut Arc::make_mut(&mut chunks_mut[ci])[pos].1)
            }
        }
    }

    pub(in crate::descriptors::dataflow) fn insert(
        &mut self,
        location: DescriptorLocation,
        value: Value,
    ) -> Option<Value> {
        self.insert_tracking_new(location, value, |_| {})
    }

    /// Insert or update `location`, invoking `on_new` only when the key was
    /// not previously present. Avoids a separate `contains_key` lookup.
    pub(in crate::descriptors::dataflow) fn insert_tracking_new(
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
                self.pages.insert(
                    index,
                    (
                        page_num,
                        Arc::new(PageData::Flat(vec![(Arc::new(location), value)])),
                    ),
                );
                return None;
            }
        };
        insert_into_page(
            &mut self.pages[index].1,
            Arc::new(location),
            value,
            |existing, incoming, shared| shared && existing == incoming,
            Some,
            |incoming| incoming,
            on_new,
        )
    }

    pub(super) fn replace_subtree_with<Incoming>(
        &mut self,
        root: DescriptorLocation,
        incoming: Incoming,
        is_same: impl FnOnce(&Value, &Incoming, bool) -> bool,
        make_value: impl FnOnce(Incoming) -> Value,
        on_keys_changed: impl FnOnce(&DescriptorLocation, SubtreeChange),
    ) {
        match self.page(&root) {
            Ok(index) => replace_subtree_on_page(
                &mut self.pages[index].1,
                Arc::new(root),
                incoming,
                is_same,
                make_value,
                on_keys_changed,
            ),
            Err(index) => {
                on_keys_changed(&root, SubtreeChange::INSERT);
                let page_number = (root.root.get() - 1) / ROOTS_PER_PAGE;
                let page = PageData::Flat(vec![(Arc::new(root), make_value(incoming))]);
                self.pages.insert(index, (page_number, Arc::new(page)));
            }
        }
    }

    #[cfg(test)]
    pub(super) fn replace_subtree(
        &mut self,
        root: DescriptorLocation,
        value: Value,
    ) -> SubtreeChange {
        let mut change = SubtreeChange::default();
        self.replace_subtree_with(
            root,
            value,
            |existing, incoming, shared| shared && existing == incoming,
            |incoming| incoming,
            |_, keys| change = keys,
        );
        change
    }

    /// Retain rows only on pages touched by `roots`, leaving all other pages
    /// untouched in O(R log P). Rows belonging to unrelated roots sharing a
    /// touched page are always kept without invoking `keep`.
    pub(in crate::descriptors::dataflow) fn retain_for_roots(
        &mut self,
        roots: &[PlaceId],
        mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool,
    ) {
        if self.pages.is_empty() || roots.is_empty() {
            return;
        }
        let sorted_roots: std::borrow::Cow<'_, [PlaceId]> =
            if roots.len() <= 1 || roots.windows(2).all(|w| w[0] < w[1]) {
                std::borrow::Cow::Borrowed(roots)
            } else {
                let mut sorted: Vec<PlaceId> = roots.to_vec();
                sorted.sort_unstable();
                sorted.dedup();
                std::borrow::Cow::Owned(sorted)
            };
        let mut drop_pages: Vec<usize> = Vec::new();
        let mut root_cursor = 0usize;
        while root_cursor < sorted_roots.len() {
            let page_num = (sorted_roots[root_cursor].get() - 1) / ROOTS_PER_PAGE;
            let mut root_end = root_cursor + 1;
            while root_end < sorted_roots.len()
                && (sorted_roots[root_end].get() - 1) / ROOTS_PER_PAGE == page_num
            {
                root_end += 1;
            }
            let page_roots = &sorted_roots[root_cursor..root_end];
            root_cursor = root_end;
            let Ok(index) = self.pages.search(page_num) else {
                continue;
            };
            let page = &mut self.pages[index].1;
            let mut keep_row = |location: &DescriptorLocation, value: &Value| {
                !page_roots.contains(&location.root) || keep(location, value)
            };
            let chunk_touches_roots = |chunk: &[(StoredLocation, Value)]| {
                let first_root = chunk[0].0.root;
                let last_root = chunk[chunk.len() - 1].0.root;
                page_roots
                    .iter()
                    .any(|&root| root >= first_root && root <= last_root)
            };
            let keep_page = if let Some(page_mut) = Arc::get_mut(page) {
                match page_mut {
                    PageData::Flat(rows) => {
                        rows.retain(|(location, value)| keep_row(location, value));
                        !rows.is_empty()
                    }
                    PageData::Chunked(chunks) => {
                        chunks.retain_mut(|chunk| {
                            !chunk_touches_roots(chunk) || retain_chunk(chunk, &mut keep_row)
                        });
                        !chunks.is_empty()
                    }
                }
            } else {
                match page.as_ref() {
                    PageData::Flat(rows) => {
                        if let Some(copy) = retain_shared_slice(rows, &mut keep_row) {
                            if copy.is_empty() {
                                false
                            } else {
                                *page = Arc::new(PageData::Flat(copy));
                                true
                            }
                        } else {
                            true
                        }
                    }
                    PageData::Chunked(chunks) => {
                        let mut new_chunks: Option<Vec<Arc<ChunkRows<Value>>>> = None;
                        for (ci, chunk) in chunks.iter().enumerate() {
                            let filtered = if chunk_touches_roots(chunk) {
                                retain_shared_slice(chunk, &mut keep_row)
                            } else {
                                None
                            };
                            match filtered {
                                None => {
                                    if let Some(ref mut out) = new_chunks {
                                        out.push(Arc::clone(chunk));
                                    }
                                }
                                Some(copy) => {
                                    let out = new_chunks.get_or_insert_with(|| {
                                        chunks[..ci].iter().map(Arc::clone).collect()
                                    });
                                    if !copy.is_empty() {
                                        out.push(Arc::new(copy));
                                    }
                                }
                            }
                        }
                        if let Some(out) = new_chunks {
                            if out.is_empty() {
                                false
                            } else {
                                *page = Arc::new(PageData::Chunked(out));
                                true
                            }
                        } else {
                            true
                        }
                    }
                }
            };
            if !keep_page {
                drop_pages.push(index);
            }
        }
        for index in drop_pages.into_iter().rev() {
            self.pages.remove(index);
        }
    }

    pub(in crate::descriptors::dataflow) fn retain(
        &mut self,
        mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool,
    ) {
        self.pages.retain_mut(|(_, page)| {
            if let Some(page_mut) = Arc::get_mut(page) {
                match page_mut {
                    PageData::Flat(rows) => {
                        rows.retain(|(location, value)| keep(location, value));
                        return !rows.is_empty();
                    }
                    PageData::Chunked(chunks) => {
                        chunks.retain_mut(|chunk| retain_chunk(chunk, &mut keep));
                        return !chunks.is_empty();
                    }
                }
            }
            match page.as_ref() {
                PageData::Flat(rows) => {
                    let Some(copy) = retain_shared_slice(rows, &mut keep) else {
                        return true;
                    };
                    if copy.is_empty() {
                        return false;
                    }
                    *page = Arc::new(PageData::Flat(copy));
                    true
                }
                PageData::Chunked(chunks) => {
                    let mut new_chunks: Option<Vec<Arc<ChunkRows<Value>>>> = None;
                    for (ci, chunk) in chunks.iter().enumerate() {
                        match retain_shared_slice(chunk, &mut keep) {
                            None => {
                                if let Some(ref mut out) = new_chunks {
                                    out.push(Arc::clone(chunk));
                                }
                            }
                            Some(copy) => {
                                let out = new_chunks.get_or_insert_with(|| {
                                    chunks[..ci].iter().map(Arc::clone).collect()
                                });
                                if !copy.is_empty() {
                                    out.push(Arc::new(copy));
                                }
                            }
                        }
                    }
                    let Some(out) = new_chunks else {
                        return true;
                    };
                    if out.is_empty() {
                        return false;
                    }
                    *page = Arc::new(PageData::Chunked(out));
                    true
                }
            }
        });
    }

    /// Intersects two maps by key, reusing shared pages and chunks in O(1) when
    /// both branches point at the exact same `Arc` and skipping pages absent
    /// from either side.
    pub(in crate::descriptors::dataflow) fn intersect_with(
        &self,
        other: &Self,
        mut merge: impl FnMut(&Value, &Value) -> Value,
    ) -> Self {
        if self.pages.is_empty() || other.pages.is_empty() {
            return Self::default();
        }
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
                    } else if let Some(merged) =
                        intersect_page_data(left_page.as_ref(), right_page.as_ref(), &mut merge)
                    {
                        pages.push((*left_num, Arc::new(merged)));
                    }
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        Self {
            pages: pages.into(),
        }
    }

    /// Merge a strictly sorted, deduplicated batch of entries into `self` in
    /// O(N + M) per touched chunk instead of repeated O(N) `Vec::insert` shifts.
    /// Existing keys are overwritten by the incoming values, matching `insert`.
    pub(in crate::descriptors::dataflow) fn extend_sorted(
        &mut self,
        entries: Vec<(DescriptorLocation, Value)>,
    ) {
        debug_assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
        if entries.is_empty() {
            return;
        }
        if entries.len() == 1 {
            let (location, value) = entries.into_iter().next().expect("len == 1");
            self.insert(location, value);
            return;
        }
        self.apply_sorted_pages(wrap_entries(entries), extend_sorted_page);
    }

    /// Replace each root in a strictly sorted, deduplicated batch and drain all
    /// strict descendants of each root from existing rows, in O(N + M) per
    /// touched chunk instead of repeated O(N) `replace_subtree` shifts.
    pub(in crate::descriptors::dataflow) fn replace_subtrees_sorted(
        &mut self,
        entries: Vec<(DescriptorLocation, Value)>,
    ) {
        debug_assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
        self.apply_sorted_pages(wrap_entries(entries), replace_subtrees_page);
    }

    pub(super) fn apply_sorted_pages(
        &mut self,
        entries: ChunkRows<Value>,
        update_existing: impl Fn(&mut Arc<PageData<Value>>, ChunkRows<Value>),
    ) {
        let Some((first, _)) = entries.first() else {
            return;
        };
        let page_number =
            |location: &DescriptorLocation| (location.root.get() - 1) / ROOTS_PER_PAGE;
        let mut apply_page = |number, rows| match self.pages.search(number) {
            Ok(index) => {
                update_existing(&mut self.pages[index].1, rows);
            }
            Err(index) => {
                self.pages
                    .insert(index, (number, Arc::new(PageData::from_sorted_rows(rows))));
            }
        };

        // A batch within one page already owns the exact rows that page needs.
        let first_page = page_number(first);
        if page_number(&entries[entries.len() - 1].0) == first_page {
            apply_page(first_page, entries);
            return;
        }
        let mut remaining = entries.into_iter().peekable();
        while let Some((first, _)) = remaining.peek() {
            let number = page_number(first);
            let mut rows = Vec::new();
            while let Some(row) = remaining.next_if(|(location, _)| page_number(location) == number)
            {
                rows.push(row);
            }
            apply_page(number, rows);
        }
    }
}
