// Anchor module for the persistent copy-on-write `LocationMap<Value>` keyed by
// `DescriptorLocation` (sorted by `(root, path)`).
//
// Dataflow snapshots must preserve earlier operations' slot origins when later
// writes mutate a few roots. We group up to `ROOTS_PER_PAGE` (4) contiguous
// `PlaceId`s into an `Arc<PageData<Value>>` stored in a radix-split `Directory`
// (`directory.rs`) so untouched branches and pages stay shared across states.
// Small pages (<= `CHUNK_SPLIT_THRESHOLD` = 32 rows) live in a single sorted
// `PageData::Flat` Vec; larger pages (such as big structs with hundreds of
// projected fields) split into `Arc`-shared `PageData::Chunked` slices of
// ~`CHUNK_TARGET` (16) rows, isolating large roots from neighboring scalar roots
// so a single-slot edit copies only one ~16-row chunk.
//
// Diffs (`for_each_difference_shared`) and intersections (`intersect_with`)
// short-circuit on `Arc::ptr_eq` at directory branches, pages, chunks, and
// individual `Arc<V>` entries.

// Scope boundary: `LocationMap` is a pure ordered CoW map over `DescriptorLocation`
// keys with subtree-replacement primitives; it knows nothing about alias indices,
// descriptor types, or dataflow lattice semantics (those live in `engine/state.rs`).

use std::borrow::Borrow;
use std::cmp::Ordering;
use std::sync::Arc;

mod directory;
use directory::Directory;

use semantic_vocabulary::PlaceId;

use crate::descriptors::descriptor_lifetimes::{
    DescriptorContentsStep, DescriptorLocation, DescriptorPathSegment,
};

// A step that changes one root's row copies that root's whole page, and the
// saved state that later drops the copy frees all of it. Analysis changes a
// few roots per step, so small pages keep both cheap; the page list stays
// short because it holds only pages that have rows. Each small page holds a
// flat sorted Vec so 1–32 entry pages avoid extra indirection, while pages
// exceeding `CHUNK_SPLIT_THRESHOLD` rows split into sorted `Arc` chunks of
// ~`CHUNK_TARGET` rows so large structs never force full-page CoW copies.
const ROOTS_PER_PAGE: u64 = 4;
const CHUNK_SPLIT_THRESHOLD: usize = 32;
const CHUNK_TARGET: usize = 16;

pub(super) type StoredLocation = Arc<DescriptorLocation>;
type ChunkRows<Value> = Vec<(StoredLocation, Value)>;

#[inline]
fn cmp_stored(left: &StoredLocation, right: &StoredLocation) -> Ordering {
    if Arc::ptr_eq(left, right) {
        Ordering::Equal
    } else {
        left.as_ref().cmp(right.as_ref())
    }
}

#[inline]
fn eq_stored(left: &StoredLocation, right: &StoredLocation) -> bool {
    Arc::ptr_eq(left, right) || left.as_ref() == right.as_ref()
}

#[inline]
fn wrap_entries<Value>(entries: Vec<(DescriptorLocation, Value)>) -> ChunkRows<Value> {
    entries
        .into_iter()
        .map(|(location, value)| (Arc::new(location), value))
        .collect()
}

#[derive(Clone, Debug)]
pub(super) enum PageData<Value> {
    Flat(ChunkRows<Value>),
    /// Non-empty sorted list of non-empty sorted chunks whose key ranges are
    /// strictly increasing: `chunks[i].last().0 < chunks[i + 1].first().0`.
    Chunked(Vec<Arc<ChunkRows<Value>>>),
}

type PageSlot<Value> = Arc<PageData<Value>>;
type Page<Value> = (u64, PageSlot<Value>);

#[inline]
fn chunk_index_for<Value>(
    chunks: &[Arc<ChunkRows<Value>>],
    location: &DescriptorLocation,
) -> usize {
    let after = chunks.partition_point(|chunk| chunk[0].0.as_ref() <= location);
    after.saturating_sub(1)
}

fn push_split_chunks<Value>(out: &mut Vec<Arc<ChunkRows<Value>>>, rows: ChunkRows<Value>) {
    let total = rows.len();
    if total == 0 {
        return;
    }
    if total <= CHUNK_SPLIT_THRESHOLD {
        out.push(Arc::new(rows));
        return;
    }
    push_split_chunks_iter(out, total, rows.into_iter());
}

fn push_split_chunks_iter<Value>(
    out: &mut Vec<Arc<ChunkRows<Value>>>,
    total: usize,
    mut iter: impl Iterator<Item = (StoredLocation, Value)>,
) {
    if total == 0 {
        return;
    }
    let chunk_count = if total <= CHUNK_SPLIT_THRESHOLD {
        1
    } else {
        total.div_ceil(CHUNK_TARGET)
    };
    let base_size = total / chunk_count;
    let remainder = total % chunk_count;
    for chunk_index in 0..chunk_count {
        let len = base_size + usize::from(chunk_index < remainder);
        let mut chunk = Vec::with_capacity(len);
        for _ in 0..len {
            chunk.push(iter.next().expect("exact chunk count"));
        }
        out.push(Arc::new(chunk));
    }
}

impl<Value> PageData<Value> {
    fn from_sorted_rows(rows: ChunkRows<Value>) -> Self {
        if rows.len() <= CHUNK_SPLIT_THRESHOLD {
            Self::Flat(rows)
        } else {
            let mut chunks = Vec::with_capacity(rows.len().div_ceil(CHUNK_TARGET));
            push_split_chunks(&mut chunks, rows);
            Self::Chunked(chunks)
        }
    }

    fn iter(&self) -> PageRowsIter<'_, Value> {
        match self {
            Self::Flat(rows) => PageRowsIter {
                chunks: [].iter(),
                current: rows.iter(),
            },
            Self::Chunked(chunks) => {
                let mut iter = chunks.iter();
                let current = iter.next().map_or([].iter(), |chunk| chunk.iter());
                PageRowsIter {
                    chunks: iter,
                    current,
                }
            }
        }
    }

    #[inline]
    fn get_by(&self, compare: impl Fn(&DescriptorLocation) -> Ordering) -> Option<&Value> {
        let rows = match self {
            Self::Flat(rows) => rows,
            Self::Chunked(chunks) => {
                let after =
                    chunks.partition_point(|chunk| compare(&chunk[0].0) != Ordering::Greater);
                chunks[after.checked_sub(1)?].as_ref()
            }
        };
        let index = rows.binary_search_by(|(key, _)| compare(key)).ok()?;
        Some(&rows[index].1)
    }

    #[inline]
    fn get(&self, location: &DescriptorLocation) -> Option<&Value> {
        self.get_by(|key| key.cmp(location))
    }

    #[inline]
    pub(super) fn get_by_parts(
        &self,
        root: PlaceId,
        path: &[DescriptorPathSegment],
    ) -> Option<&Value> {
        self.get_by(|key| {
            key.root
                .cmp(&root)
                .then_with(|| key.path.as_slice().cmp(path))
        })
    }

    /// Compare address steps in stored path order without materializing a path.
    /// A dynamic element sorts after all addresses and cannot be an exact hit.
    #[inline]
    pub(super) fn get_by_steps(
        &self,
        root: PlaceId,
        steps: &[DescriptorContentsStep],
    ) -> Option<&Value> {
        self.get_by(|key| {
            key.root.cmp(&root).then_with(|| {
                for (segment, step) in key.path.iter().zip(steps) {
                    let DescriptorContentsStep::Address(address) = step else {
                        return Ordering::Less;
                    };
                    let order = segment.cmp(address);
                    if order != Ordering::Equal {
                        return order;
                    }
                }
                key.path.len().cmp(&steps.len())
            })
        })
    }

    #[inline]
    fn get_whole(&self, root: PlaceId) -> Option<&Value> {
        self.get_by(|key| (key.root, !key.path.is_empty()).cmp(&(root, false)))
    }

    fn iter_from(&self, start: &DescriptorLocation) -> PageRowsIter<'_, Value> {
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| key.as_ref() < start);
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| chunk[chunk.len() - 1].0.as_ref() < start);
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index =
                    chunks[chunk_index].partition_point(|(key, _)| key.as_ref() < start);
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    fn rows_from(&self, root: PlaceId) -> PageRowsIter<'_, Value> {
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| key.root < root);
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| chunk[chunk.len() - 1].0.root < root);
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index = chunks[chunk_index].partition_point(|(key, _)| key.root < root);
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    fn projected_from(&self, root: PlaceId) -> PageRowsIter<'_, Value> {
        let before_projected =
            |key: &DescriptorLocation| key.root < root || (key.root == root && key.path.is_empty());
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| before_projected(key));
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| before_projected(&chunk[chunk.len() - 1].0));
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index =
                    chunks[chunk_index].partition_point(|(key, _)| before_projected(key));
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    fn projected_from_first_segment(
        &self,
        root: PlaceId,
        first_seg: crate::descriptors::descriptor_lifetimes::DescriptorPathSegment,
    ) -> PageRowsIter<'_, Value> {
        let before_seg = |key: &DescriptorLocation| match key.root.cmp(&root) {
            Ordering::Less => true,
            Ordering::Greater => false,
            Ordering::Equal => !key.path.first().is_some_and(|seg| *seg >= first_seg),
        };
        match self {
            Self::Flat(rows) => {
                let start_index = rows.partition_point(|(key, _)| before_seg(key));
                PageRowsIter {
                    chunks: [].iter(),
                    current: rows[start_index..].iter(),
                }
            }
            Self::Chunked(chunks) => {
                let chunk_index =
                    chunks.partition_point(|chunk| before_seg(&chunk[chunk.len() - 1].0));
                if chunk_index >= chunks.len() {
                    return PageRowsIter::empty();
                }
                let start_index = chunks[chunk_index].partition_point(|(key, _)| before_seg(key));
                PageRowsIter {
                    chunks: chunks[chunk_index + 1..].iter(),
                    current: chunks[chunk_index][start_index..].iter(),
                }
            }
        }
    }

    fn eq_rows(&self, other: &Self) -> bool
    where
        Value: PartialEq,
    {
        match (self, other) {
            (Self::Flat(left), Self::Flat(right)) => {
                left.len() == right.len()
                    && left.iter().zip(right.iter()).all(
                        |((left_key, left_value), (right_key, right_value))| {
                            eq_stored(left_key, right_key) && left_value == right_value
                        },
                    )
            }
            (Self::Chunked(left_chunks), Self::Chunked(right_chunks)) => {
                let (mut left_chunk_index, mut left_offset) = (0usize, 0usize);
                let (mut right_chunk_index, mut right_offset) = (0usize, 0usize);
                while left_chunk_index < left_chunks.len() && right_chunk_index < right_chunks.len()
                {
                    if left_offset == 0
                        && right_offset == 0
                        && Arc::ptr_eq(
                            &left_chunks[left_chunk_index],
                            &right_chunks[right_chunk_index],
                        )
                    {
                        left_chunk_index += 1;
                        right_chunk_index += 1;
                        continue;
                    }
                    let l_chunk = left_chunks[left_chunk_index].as_slice();
                    let r_chunk = right_chunks[right_chunk_index].as_slice();
                    let step = (l_chunk.len() - left_offset).min(r_chunk.len() - right_offset);
                    if !l_chunk[left_offset..left_offset + step]
                        .iter()
                        .zip(&r_chunk[right_offset..right_offset + step])
                        .all(|((left_key, left_value), (right_key, right_value))| {
                            eq_stored(left_key, right_key) && left_value == right_value
                        })
                    {
                        return false;
                    }
                    left_offset += step;
                    right_offset += step;
                    if left_offset == l_chunk.len() {
                        left_chunk_index += 1;
                        left_offset = 0;
                    }
                    if right_offset == r_chunk.len() {
                        right_chunk_index += 1;
                        right_offset = 0;
                    }
                }
                left_chunk_index == left_chunks.len() && right_chunk_index == right_chunks.len()
            }
            _ => {
                let mut left = self.iter();
                let mut right = other.iter();
                loop {
                    match (left.next(), right.next()) {
                        (None, None) => return true,
                        (Some((left_key, left_value)), Some((right_key, right_value)))
                            if eq_stored(left_key, right_key) && left_value == right_value => {}
                        _ => return false,
                    }
                }
            }
        }
    }
}

impl<Value: PartialEq> PartialEq for PageData<Value> {
    fn eq(&self, other: &Self) -> bool {
        self.eq_rows(other)
    }
}

impl<Value: Eq> Eq for PageData<Value> {}

pub(crate) struct PageRowsIter<'a, Value> {
    chunks: std::slice::Iter<'a, Arc<ChunkRows<Value>>>,
    current: std::slice::Iter<'a, (StoredLocation, Value)>,
}

impl<'a, Value> PageRowsIter<'a, Value> {
    #[inline]
    fn empty() -> Self {
        Self {
            chunks: [].iter(),
            current: [].iter(),
        }
    }
}

impl<'a, Value> Iterator for PageRowsIter<'a, Value> {
    type Item = (&'a StoredLocation, &'a Value);

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.current.next() {
                return Some((key, value));
            }
            self.current = self.chunks.next()?.iter();
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct LocationMap<Value> {
    pages: Directory<Value>, // Radix-split CoW directory of non-empty pages keyed by `(root - 1) / ROOTS_PER_PAGE`; sparse IDs allocate only occupied pages.
}

impl<Value: PartialEq> PartialEq for LocationMap<Value> {
    fn eq(&self, other: &Self) -> bool {
        self.pages.len() == other.pages.len()
            && self
                .pages
                .iter()
                .zip(other.pages.iter())
                .all(|((ln, lp), (rn, rp))| ln == rn && (Arc::ptr_eq(lp, rp) || lp == rp))
    }
}

impl<Value: Eq> Eq for LocationMap<Value> {}

impl<Value> Default for LocationMap<Value> {
    fn default() -> Self {
        Self {
            pages: Directory::Leaf(Vec::new()),
        }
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
        self.pages.search(page)
    }

    fn page(&self, location: &DescriptorLocation) -> Result<usize, usize> {
        self.page_for_root(location.root)
    }

    pub(super) fn get(&self, location: &DescriptorLocation) -> Option<&Value> {
        self.pages.get(self.page(location).ok()?)?.1.get(location)
    }

    #[inline]
    pub(super) fn get_by_parts(
        &self,
        root: PlaceId,
        path: &[DescriptorPathSegment],
    ) -> Option<&Value> {
        self.pages
            .get(self.page_for_root(root).ok()?)?
            .1
            .get_by_parts(root, path)
    }

    #[inline]
    pub(super) fn page_data_for_root(&self, root: PlaceId) -> Option<&PageData<Value>> {
        self.pages
            .get(self.page_for_root(root).ok()?)
            .map(|(_, page)| page.as_ref())
    }

    /// Look up `DescriptorLocation::whole(root)` without constructing a
    /// `DescriptorLocation` value. Empty paths sort before non-empty paths for
    /// the same root, so `(root, false)` uniquely identifies the whole root.
    pub(super) fn get_whole(&self, root: PlaceId) -> Option<&Value> {
        self.pages
            .get(self.page_for_root(root).ok()?)?
            .1
            .get_whole(root)
    }

    /// Borrow all rows (whole and projected) stored under `root` in path order.
    pub(super) fn rows_for_root(
        &self,
        root: PlaceId,
    ) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        let iter = match self.page_for_root(root) {
            Ok(index) => self.pages[index].1.rows_from(root),
            Err(_) => PageRowsIter::empty(),
        };
        iter.map(|(location, value)| (location.as_ref(), value))
            .take_while(move |(location, _)| location.root == root)
    }

    /// Borrow all non-empty projected rows stored under `root` in path order.
    pub(super) fn projected_rows(
        &self,
        root: PlaceId,
    ) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        let iter = match self.page_for_root(root) {
            Ok(index) => self.pages[index].1.projected_from(root),
            Err(_) => PageRowsIter::empty(),
        };
        iter.map(|(location, value)| (location.as_ref(), value))
            .take_while(move |(location, _)| location.root == root)
    }

    /// Borrow all non-empty projected rows stored under `root` whose first path
    /// segment equals `first_seg` (or all projected rows under `root` when
    /// `first_seg` is `None`), skipping unrelated fields of large structs.
    pub(super) fn projected_rows_starting_with(
        &self,
        root: PlaceId,
        first_seg: Option<crate::descriptors::descriptor_lifetimes::DescriptorPathSegment>,
    ) -> impl Iterator<Item = (&DescriptorLocation, &Value)> {
        let iter = match self.page_for_root(root) {
            Ok(index) => match first_seg {
                Some(seg) => self.pages[index].1.projected_from_first_segment(root, seg),
                None => self.pages[index].1.projected_from(root),
            },
            Err(_) => PageRowsIter::empty(),
        };
        iter.map(|(location, value)| (location.as_ref(), value))
            .take_while(move |(location, _)| {
                location.root == root
                    && if let Some(seg) = first_seg {
                        location.path.first() == Some(&seg)
                    } else {
                        true
                    }
            })
    }

    /// All descendants are consecutive in the page ordered by (root, path).
    pub(super) fn descendants<'a>(
        &'a self,
        prefix: impl Borrow<DescriptorLocation> + 'a,
    ) -> impl Iterator<Item = (&'a DescriptorLocation, &'a Value)> {
        let start = prefix.borrow();
        let iter = match self.page(start) {
            Ok(index) => self.pages[index].1.iter_from(start),
            Err(_) => PageRowsIter::empty(),
        };
        iter.map(|(location, value)| (location.as_ref(), value))
            .take_while(move |(location, _)| prefix.borrow().contains(location))
    }

    pub(super) fn iter(&self) -> Iter<'_, Value> {
        Iter {
            pages: self.pages.iter(),
            current: PageRowsIter::empty(),
        }
    }

    /// Visit differing rows in location order using `same` to skip equal entries.
    fn for_each_difference_with(
        &self,
        other: &Self,
        mut same: impl FnMut(&Value, &Value) -> bool,
        mut visit: impl FnMut(&StoredLocation, Option<&Value>, Option<&Value>),
    ) {
        self.pages
            .for_each_difference(&other.pages, &mut |_, left_page, right_page| match (
                left_page, right_page,
            ) {
                (Some(left_page), Some(right_page)) => {
                    visit_page_differences(
                        left_page.as_ref(),
                        right_page.as_ref(),
                        &mut same,
                        &mut visit,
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
        mut visit: impl FnMut(&DescriptorLocation, Option<&Value>, Option<&Value>),
    ) where
        Value: PartialEq,
    {
        self.for_each_difference_with(
            other,
            |left, right| left == right,
            |key, left, right| visit(key.as_ref(), left, right),
        );
    }
}

fn visit_page_differences<Value>(
    left: &PageData<Value>,
    right: &PageData<Value>,
    same: &mut impl FnMut(&Value, &Value) -> bool,
    visit: &mut impl FnMut(&StoredLocation, Option<&Value>, Option<&Value>),
) {
    match (left, right) {
        (PageData::Chunked(lc), PageData::Chunked(rc)) => {
            let (mut li, mut lo) = (0usize, 0usize);
            let (mut ri, mut ro) = (0usize, 0usize);
            while li < lc.len() && ri < rc.len() {
                if lo == 0 && ro == 0 && Arc::ptr_eq(&lc[li], &rc[ri]) {
                    li += 1;
                    ri += 1;
                    continue;
                }
                let (lk, lv) = &lc[li][lo];
                let (rk, rv) = &rc[ri][ro];
                match cmp_stored(lk, rk) {
                    Ordering::Less => {
                        visit(lk, Some(lv), None);
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                    }
                    Ordering::Greater => {
                        visit(rk, None, Some(rv));
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                    Ordering::Equal => {
                        if !same(lv, rv) {
                            visit(lk, Some(lv), Some(rv));
                        }
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                }
            }
            while li < lc.len() {
                for (k, v) in &lc[li][lo..] {
                    visit(k, Some(v), None);
                }
                li += 1;
                lo = 0;
            }
            while ri < rc.len() {
                for (k, v) in &rc[ri][ro..] {
                    visit(k, None, Some(v));
                }
                ri += 1;
                ro = 0;
            }
        }
        _ => {
            visit_ordered_pairs(left.iter(), right.iter(), |key, l, r| match (l, r) {
                (Some(lv), Some(rv)) if same(lv, rv) => {}
                _ => visit(key, l, r),
            });
        }
    }
}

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

/// Report key changes while the replacement root can still be borrowed.
/// Replacing an existing value alone leaves the alias index unchanged.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct SubtreeChange {
    pub(super) inserted_root: bool,
    pub(super) removed_descendants: bool,
}

impl SubtreeChange {
    const INSERT: Self = Self {
        inserted_root: true,
        removed_descendants: false,
    };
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
    pub(super) fn for_each_difference_shared_key(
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
    pub(super) fn insert_shared_key_tracking_new(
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
    pub(super) fn replace_subtree_value(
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
    pub(super) fn keys(&self) -> impl Iterator<Item = &DescriptorLocation> {
        self.iter().map(|(location, _)| location)
    }

    /// Construct a `LocationMap` directly from per-root entries whose
    /// `projected` lists are already strictly sorted and deduplicated in path
    /// order. Large pages automatically split into chunks with large roots
    /// isolated from neighboring scalar roots.
    pub(super) fn from_sorted_root_entries(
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
    pub(super) fn get_mut(&mut self, location: &DescriptorLocation) -> Option<&mut Value> {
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

    fn replace_subtree_with<Incoming>(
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
    fn replace_subtree(&mut self, root: DescriptorLocation, value: Value) -> SubtreeChange {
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
    pub(super) fn retain_for_roots(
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

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&DescriptorLocation, &Value) -> bool) {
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
    pub(super) fn intersect_with(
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
    pub(super) fn extend_sorted(&mut self, entries: Vec<(DescriptorLocation, Value)>) {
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
    pub(super) fn replace_subtrees_sorted(&mut self, entries: Vec<(DescriptorLocation, Value)>) {
        debug_assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
        self.apply_sorted_pages(wrap_entries(entries), replace_subtrees_page);
    }

    fn apply_sorted_pages(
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

fn retain_chunk<Value: Clone>(
    chunk: &mut Arc<ChunkRows<Value>>,
    keep: &mut impl FnMut(&DescriptorLocation, &Value) -> bool,
) -> bool {
    if let Some(rows) = Arc::get_mut(chunk) {
        rows.retain(|(location, value)| keep(location, value));
        return !rows.is_empty();
    }
    let Some(copy) = retain_shared_slice(chunk, keep) else {
        return true;
    };
    if copy.is_empty() {
        return false;
    }
    *chunk = Arc::new(copy);
    true
}

/// Filter a shared slice, returning `None` when every row stays (so the caller
/// can keep its existing `Arc`) or `Some(kept_rows)` when at least one row leaves.
fn retain_shared_slice<Value: Clone>(
    rows: &[(StoredLocation, Value)],
    keep: &mut impl FnMut(&DescriptorLocation, &Value) -> bool,
) -> Option<ChunkRows<Value>> {
    let mut iter = rows.iter();
    let mut kept = 0;
    let removed = iter.by_ref().find(|(location, value)| {
        let stays = keep(location, value);
        kept += usize::from(stays);
        !stays
    });
    removed?;
    let mut copy = Vec::with_capacity(rows.len() - 1);
    copy.extend(
        rows.iter()
            .take(kept)
            .map(|(location, value)| (Arc::clone(location), value.clone())),
    );
    copy.extend(
        iter.filter(|(location, value)| keep(location, value))
            .map(|(location, value)| (Arc::clone(location), value.clone())),
    );
    Some(copy)
}

fn intersect_page_data<Value: Clone>(
    left: &PageData<Value>,
    right: &PageData<Value>,
    merge: &mut impl FnMut(&Value, &Value) -> Value,
) -> Option<PageData<Value>> {
    match (left, right) {
        (PageData::Flat(left_rows), PageData::Flat(right_rows)) => {
            let mut merged = Vec::with_capacity(left_rows.len().min(right_rows.len()));
            let (mut li, mut ri) = (0, 0);
            while li < left_rows.len() && ri < right_rows.len() {
                match cmp_stored(&left_rows[li].0, &right_rows[ri].0) {
                    Ordering::Less => li += 1,
                    Ordering::Greater => ri += 1,
                    Ordering::Equal => {
                        merged.push((
                            Arc::clone(&left_rows[li].0),
                            merge(&left_rows[li].1, &right_rows[ri].1),
                        ));
                        li += 1;
                        ri += 1;
                    }
                }
            }
            (!merged.is_empty()).then(|| PageData::from_sorted_rows(merged))
        }
        (PageData::Chunked(lc), PageData::Chunked(rc)) => {
            let mut out_chunks: Vec<Arc<ChunkRows<Value>>> = Vec::new();
            let mut buf: ChunkRows<Value> = Vec::new();
            let (mut li, mut lo) = (0usize, 0usize);
            let (mut ri, mut ro) = (0usize, 0usize);
            while li < lc.len() && ri < rc.len() {
                if lo == 0 && ro == 0 && Arc::ptr_eq(&lc[li], &rc[ri]) {
                    if !buf.is_empty() {
                        push_split_chunks(&mut out_chunks, std::mem::take(&mut buf));
                    }
                    out_chunks.push(Arc::clone(&lc[li]));
                    li += 1;
                    ri += 1;
                    continue;
                }
                let (lk, lv) = &lc[li][lo];
                let (rk, rv) = &rc[ri][ro];
                match cmp_stored(lk, rk) {
                    Ordering::Less => {
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                    }
                    Ordering::Greater => {
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                    Ordering::Equal => {
                        buf.push((Arc::clone(lk), merge(lv, rv)));
                        lo += 1;
                        if lo == lc[li].len() {
                            li += 1;
                            lo = 0;
                        }
                        ro += 1;
                        if ro == rc[ri].len() {
                            ri += 1;
                            ro = 0;
                        }
                    }
                }
            }
            if !buf.is_empty() {
                push_split_chunks(&mut out_chunks, buf);
            }
            if out_chunks.is_empty() {
                None
            } else {
                Some(PageData::Chunked(out_chunks))
            }
        }
        _ => {
            let mut merged = Vec::new();
            let mut left_iter = left.iter().peekable();
            let mut right_iter = right.iter().peekable();
            while let (Some(&(lk, lv)), Some(&(rk, rv))) = (left_iter.peek(), right_iter.peek()) {
                match cmp_stored(lk, rk) {
                    Ordering::Less => {
                        let _ = left_iter.next();
                    }
                    Ordering::Greater => {
                        let _ = right_iter.next();
                    }
                    Ordering::Equal => {
                        merged.push((Arc::clone(lk), merge(lv, rv)));
                        let _ = left_iter.next();
                        let _ = right_iter.next();
                    }
                }
            }
            (!merged.is_empty()).then(|| PageData::from_sorted_rows(merged))
        }
    }
}

fn chunk_incoming_count<Value>(
    rest: &[(StoredLocation, Value)],
    next_first: Option<&StoredLocation>,
) -> usize {
    if rest.is_empty() {
        return 0;
    }
    match next_first {
        Some(next_first) if cmp_stored(&rest[0].0, next_first) != Ordering::Less => 0,
        Some(next_first) => rest.partition_point(|(loc, _)| cmp_stored(loc, next_first).is_lt()),
        None => rest.len(),
    }
}

fn extend_sorted_page<Value: Clone + PartialEq>(
    page: &mut Arc<PageData<Value>>,
    incoming: ChunkRows<Value>,
) {
    if incoming.is_empty() {
        return;
    }
    if matches!(page.as_ref(), PageData::Flat(_)) {
        if let Some(data) = Arc::get_mut(page) {
            let PageData::Flat(rows) = data else {
                unreachable!()
            };
            let merged = merge_sorted_owned_rows(std::mem::take(rows), incoming.into_iter());
            *data = PageData::from_sorted_rows(merged);
        } else {
            let PageData::Flat(existing) = page.as_ref() else {
                unreachable!()
            };
            if !page_already_matches(existing, &incoming) {
                let merged = merge_sorted_cloned(existing, incoming.into_iter());
                *page = Arc::new(PageData::from_sorted_rows(merged));
            }
        }
        return;
    }
    let start_ci = {
        let PageData::Chunked(chunks) = page.as_ref() else {
            unreachable!();
        };
        chunk_index_for(chunks, incoming[0].0.as_ref())
    };
    let mut inc = incoming.into_iter();
    if Arc::strong_count(page) == 1 {
        let PageData::Chunked(chunks_mut) = Arc::get_mut(page).expect("unique page") else {
            unreachable!();
        };
        let tail = chunks_mut.split_off(start_ci);
        let mut tail_iter = tail.into_iter().peekable();
        while let Some(mut chunk) = tail_iter.next() {
            let rest = inc.as_slice();
            if rest.is_empty() {
                chunks_mut.push(chunk);
                chunks_mut.extend(tail_iter);
                break;
            }
            let count = chunk_incoming_count(rest, tail_iter.peek().map(|c| &c[0].0));
            if count == 0 {
                chunks_mut.push(chunk);
                continue;
            }
            if Arc::strong_count(&chunk) > 1
                && page_already_matches(chunk.as_slice(), &rest[..count])
            {
                let _ = inc.nth(count - 1);
                chunks_mut.push(chunk);
                continue;
            }
            let merged = if let Some(existing) = Arc::get_mut(&mut chunk) {
                merge_sorted_owned_rows(std::mem::take(existing), inc.by_ref().take(count))
            } else {
                merge_sorted_cloned(chunk.as_slice(), inc.by_ref().take(count))
            };
            push_split_chunks(chunks_mut, merged);
        }
        return;
    }
    let PageData::Chunked(chunks) = page.as_ref() else {
        unreachable!();
    };
    let mut new_chunks: Option<Vec<Arc<ChunkRows<Value>>>> = None;
    for ci in start_ci..chunks.len() {
        let rest = inc.as_slice();
        if rest.is_empty() {
            if let Some(ref mut out) = new_chunks {
                out.extend(chunks[ci..].iter().map(Arc::clone));
            }
            break;
        }
        let chunk = &chunks[ci];
        let count = chunk_incoming_count(rest, chunks.get(ci + 1).map(|c| &c[0].0));
        if count == 0 {
            if let Some(ref mut out) = new_chunks {
                out.push(Arc::clone(chunk));
            }
            continue;
        }
        if page_already_matches(chunk.as_slice(), &rest[..count]) {
            let _ = inc.nth(count - 1);
            if let Some(ref mut out) = new_chunks {
                out.push(Arc::clone(chunk));
            }
            continue;
        }
        let out = new_chunks.get_or_insert_with(|| chunks[..ci].iter().map(Arc::clone).collect());
        let merged = merge_sorted_cloned(chunk.as_slice(), inc.by_ref().take(count));
        push_split_chunks(out, merged);
    }
    if let Some(out) = new_chunks {
        *page = Arc::new(PageData::Chunked(out));
    }
}

/// A replacement can extend into the next chunk only if it covers that
/// chunk's first key. Borrow the prefix from that key on the next step.
/// Depth zero is a whole-root replacement, distinct from no coverage.
#[derive(Default)]
struct SubtreeCoverage {
    depth: Option<usize>, // Path length of an active subtree replacement crossing into the next chunk (`Some(0)` = whole root; `None` = no active replacement).
}

impl SubtreeCoverage {
    fn advance<Value>(
        &mut self,
        chunk: &[(StoredLocation, Value)],
        replacements: &[(StoredLocation, Value)],
        next_first: Option<&StoredLocation>,
    ) -> usize {
        let mut skipped = 0;
        if let Some(depth) = self.depth {
            let first = &chunk[0].0;
            let prefix = &first.path[..depth];
            let covered =
                |key: &StoredLocation| key.root == first.root && key.path.starts_with(prefix);
            // An outer replacement still spans the boundary even if this
            // chunk restores a more deeply nested key.
            if next_first.is_some_and(covered) {
                return chunk.len();
            }
            skipped = chunk.partition_point(|(key, _)| covered(key));
        }
        self.depth = next_first.and_then(|next| {
            replacements
                .iter()
                .find(|(key, _)| key.contains(next))
                .map(|(key, _)| key.path.len())
        });
        skipped
    }
}

fn replace_subtrees_page<Value: Clone + PartialEq>(
    page: &mut Arc<PageData<Value>>,
    incoming: ChunkRows<Value>,
) {
    let Some((first, _)) = incoming.first() else {
        return;
    };
    let start = match page.as_ref() {
        PageData::Flat(rows) => {
            if replace_slice_already_matches(rows, &incoming, None) {
                return;
            }
            let merged = if let Some(PageData::Flat(owned)) = Arc::get_mut(page) {
                replace_subtree_rows(
                    std::mem::take(owned).into_iter(),
                    incoming.into_iter(),
                    std::convert::identity,
                )
            } else {
                let PageData::Flat(shared) = page.as_ref() else {
                    unreachable!();
                };
                replace_subtree_rows(shared.iter(), incoming.into_iter(), Clone::clone)
            };
            *page = Arc::new(PageData::from_sorted_rows(merged));
            return;
        }
        PageData::Chunked(chunks) => chunk_index_for(chunks, first.as_ref()),
    };

    let mut replacements = incoming.into_iter();
    let mut coverage = SubtreeCoverage::default();
    if let Some(PageData::Chunked(chunks)) = Arc::get_mut(page) {
        let mut tail = chunks.split_off(start).into_iter().peekable();
        while let Some(chunk) = tail.next() {
            let remaining = replacements.as_slice();
            if remaining.is_empty() && coverage.depth.is_none() {
                chunks.push(chunk);
                chunks.extend(tail);
                break;
            }
            let next_first = tail.peek().map(|next| &next[0].0);
            let count = chunk_incoming_count(remaining, next_first);
            let batch = &remaining[..count];
            let skipped = coverage.advance(&chunk, batch, next_first);
            if skipped == 0
                && (count == 0 || replace_slice_already_matches(&chunk, batch, next_first))
            {
                if count > 0 {
                    replacements.nth(count - 1);
                }
                chunks.push(chunk);
                continue;
            }
            let updates = replacements.by_ref().take(count);
            let merged = match Arc::try_unwrap(chunk) {
                Ok(owned) => replace_subtree_rows(
                    owned.into_iter().skip(skipped),
                    updates,
                    std::convert::identity,
                ),
                Err(shared) => {
                    replace_subtree_rows(shared[skipped..].iter(), updates, Clone::clone)
                }
            };
            push_split_chunks(chunks, merged);
        }
        return;
    }

    let PageData::Chunked(chunks) = page.as_ref() else {
        unreachable!();
    };
    let mut new_chunks: Option<Vec<Arc<ChunkRows<Value>>>> = None;
    for index in start..chunks.len() {
        let remaining = replacements.as_slice();
        if remaining.is_empty() && coverage.depth.is_none() {
            if let Some(output) = &mut new_chunks {
                output.extend_from_slice(&chunks[index..]);
            }
            break;
        }
        let chunk = &chunks[index];
        let next_first = chunks.get(index + 1).map(|next| &next[0].0);
        let count = chunk_incoming_count(remaining, next_first);
        let batch = &remaining[..count];
        let skipped = coverage.advance(chunk, batch, next_first);
        if skipped == 0 && replace_slice_already_matches(chunk, batch, next_first) {
            if count > 0 {
                replacements.nth(count - 1);
            }
            if let Some(output) = &mut new_chunks {
                output.push(Arc::clone(chunk));
            }
            continue;
        }
        let output = new_chunks.get_or_insert_with(|| {
            let mut output = Vec::with_capacity(chunks.len());
            output.extend_from_slice(&chunks[..index]);
            output
        });
        let merged = replace_subtree_rows(
            chunk[skipped..].iter(),
            replacements.by_ref().take(count),
            Clone::clone,
        );
        push_split_chunks(output, merged);
    }
    if let Some(output) = new_chunks {
        *page = Arc::new(PageData::Chunked(output));
    }
}

/// An exact value match is unchanged only if the next key, even across
/// a chunk boundary, is outside the replaced subtree.
fn replace_slice_already_matches<Value: PartialEq>(
    existing: &[(StoredLocation, Value)],
    incoming: &[(StoredLocation, Value)],
    next_chunk_first: Option<&StoredLocation>,
) -> bool {
    let mut rows = existing.iter();
    incoming.iter().all(|update| {
        rows.find(|(key, _)| cmp_stored(key, &update.0) != Ordering::Less)
            .is_some_and(|(key, value)| eq_stored(key, &update.0) && value == &update.1)
            && !rows
                .as_slice()
                .first()
                .map(|(key, _)| key)
                .or(next_chunk_first)
                .is_some_and(|next| update.0.contains(next))
    })
}

/// Consume only the old rows in each replacement's subtree. Later incoming
/// rows always survive, including writes nested under an earlier replacement.
fn replace_subtree_rows<Value, Row: Borrow<(StoredLocation, Value)>>(
    existing: impl ExactSizeIterator<Item = Row>,
    replacements: impl ExactSizeIterator<Item = (StoredLocation, Value)>,
    retain: impl Fn(Row) -> (StoredLocation, Value),
) -> ChunkRows<Value> {
    let mut merged = Vec::with_capacity(existing.len() + replacements.len());
    let mut existing = existing.peekable();
    for replacement in replacements {
        while let Some(row) =
            existing.next_if(|row| cmp_stored(&row.borrow().0, &replacement.0).is_lt())
        {
            merged.push(retain(row));
        }
        while existing
            .next_if(|row| replacement.0.contains(&row.borrow().0))
            .is_some()
        {}
        merged.push(replacement);
    }
    merged.extend(existing.map(retain));
    merged
}

fn page_already_matches<Value: PartialEq>(
    existing: &[(StoredLocation, Value)],
    incoming: &[(StoredLocation, Value)],
) -> bool {
    let mut rows = existing.iter();
    incoming.iter().all(|update| {
        rows.find(|(key, _)| cmp_stored(key, &update.0) != Ordering::Less)
            .is_some_and(|(key, value)| eq_stored(key, &update.0) && value == &update.1)
    })
}

/// Apply updates in input order for each location, as sequential insertion would.
/// Only unordered batches need a stable sort. Compact equal runs in the same buffer.
pub(super) fn sort_and_dedup_last_wins<Value>(entries: &mut Vec<(DescriptorLocation, Value)>) {
    let Some(first_repeat_or_inversion) =
        entries.windows(2).position(|pair| pair[0].0 >= pair[1].0)
    else {
        return;
    };
    if !entries[first_repeat_or_inversion..].is_sorted_by(|earlier, later| earlier.0 <= later.0) {
        entries.sort_by(|left, right| left.0.cmp(&right.0));
    }
    // dedup_by passes the row it would discard first.
    entries.dedup_by(|later, earlier| {
        if later.0 != earlier.0 {
            return false;
        }
        std::mem::swap(earlier, later);
        true
    });
}

pub(super) fn merge_sorted_owned<Value>(
    mut existing: Vec<(DescriptorLocation, Value)>,
    incoming: impl ExactSizeIterator<Item = (DescriptorLocation, Value)>,
) -> Vec<(DescriptorLocation, Value)> {
    let mut incoming = incoming.peekable();
    let Some((first, _)) = incoming.peek() else {
        return existing;
    };
    if !existing.last().is_some_and(|(last, _)| last >= first) {
        existing.extend(incoming);
        return existing;
    }
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut existing = existing.into_iter().peekable();
    while let (Some(previous), Some((key, _))) = (existing.peek(), incoming.peek()) {
        match previous.0.cmp(key) {
            Ordering::Less => merged.push(existing.next().expect("peeked")),
            Ordering::Greater => merged.push(incoming.next().expect("peeked")),
            Ordering::Equal => {
                existing.next();
                merged.push(incoming.next().expect("peeked"));
            }
        }
    }
    merged.extend(existing);
    merged.extend(incoming);
    merged
}

fn merge_sorted_owned_rows<Value>(
    mut existing: ChunkRows<Value>,
    incoming: impl ExactSizeIterator<Item = (StoredLocation, Value)>,
) -> ChunkRows<Value> {
    let mut incoming = incoming.peekable();
    let Some((first, _)) = incoming.peek() else {
        return existing;
    };
    if !existing
        .last()
        .is_some_and(|(last, _)| !cmp_stored(last, first).is_lt())
    {
        existing.extend(incoming);
        return existing;
    }
    merge_sorted_rows(existing.into_iter(), incoming, std::convert::identity)
}

fn merge_sorted_cloned<Value: Clone>(
    existing: &[(StoredLocation, Value)],
    incoming: impl ExactSizeIterator<Item = (StoredLocation, Value)>,
) -> ChunkRows<Value> {
    merge_sorted_rows(existing.iter(), incoming.peekable(), Clone::clone)
}

// Move owned rows or clone retained shared rows only after resolving equal keys.
fn merge_sorted_rows<Value, Row: Borrow<(StoredLocation, Value)>>(
    existing: impl ExactSizeIterator<Item = Row>,
    mut incoming: std::iter::Peekable<impl ExactSizeIterator<Item = (StoredLocation, Value)>>,
    retain: impl Fn(Row) -> (StoredLocation, Value),
) -> ChunkRows<Value> {
    let mut merged = Vec::with_capacity(existing.len() + incoming.len());
    let mut existing = existing.peekable();
    while let (Some(previous), Some((key, _))) = (existing.peek(), incoming.peek()) {
        match cmp_stored(&previous.borrow().0, key) {
            Ordering::Less => merged.push(retain(existing.next().expect("peeked"))),
            Ordering::Greater => merged.push(incoming.next().expect("peeked")),
            Ordering::Equal => {
                existing.next();
                merged.push(incoming.next().expect("peeked"));
            }
        }
    }
    merged.extend(existing.map(retain));
    merged.extend(incoming);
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
        sort_and_dedup_last_wins(&mut entries);
        self.extend_sorted(entries);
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
    pages: directory::Pages<'map, Value>,
    current: PageRowsIter<'map, Value>,
}

impl<'map, Value> Iterator for Iter<'map, Value> {
    type Item = (&'map DescriptorLocation, &'map Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.current.next() {
                return Some((key.as_ref(), value));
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
    chunks: Option<std::vec::IntoIter<Arc<ChunkRows<Value>>>>,
    current: Option<std::vec::IntoIter<(StoredLocation, Value)>>,
}

impl<Value: Clone> Iterator for IntoIter<Value> {
    type Item = (DescriptorLocation, Value);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            if let Some((key, value)) = self.current.as_mut().and_then(Iterator::next) {
                let key = Arc::try_unwrap(key).unwrap_or_else(|shared| (*shared).clone());
                return Some((key, value));
            }
            if let Some(chunk) = self.chunks.as_mut().and_then(Iterator::next) {
                let rows = Arc::try_unwrap(chunk).unwrap_or_else(|shared| (*shared).clone());
                self.current = Some(rows.into_iter());
                continue;
            }
            let (_, page) = self.pages.next()?;
            let page = Arc::try_unwrap(page).unwrap_or_else(|shared| (*shared).clone());
            match page {
                PageData::Flat(rows) => {
                    self.chunks = None;
                    self.current = Some(rows.into_iter());
                }
                PageData::Chunked(chunks) => {
                    self.chunks = Some(chunks.into_iter());
                    self.current = None;
                }
            }
        }
    }
}

impl<Value: Clone> IntoIterator for LocationMap<Value> {
    type Item = (DescriptorLocation, Value);
    type IntoIter = IntoIter<Value>;

    fn into_iter(self) -> Self::IntoIter {
        IntoIter {
            pages: self.pages.into_pages().into_iter(),
            chunks: None,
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
    fn historical_maps_share_untouched_directory_branches() {
        let before: LocationMap<_> = (1..=4096).map(|id| (root(id), id)).collect();
        let mut after = before.clone();
        after.insert(root(1), 17);
        assert_eq!(before.get(&root(1)), Some(&1));
        assert_eq!(after.get(&root(1)), Some(&17));
        // An edit on the first page must not even copy distant page handles.
        let last = before.pages.len() - 1;
        assert!(std::ptr::eq(&before.pages[last], &after.pages[last]));
        assert_eq!(after.get(&root(4096)), Some(&4096));
    }

    #[test]
    fn sparse_directory_preserves_order_through_growth_and_removal() {
        let mut map = LocationMap::new();
        let mut keys = Vec::new();
        for step in 0..192u64 {
            let id = 1 + 4 * ((step * 73) % 192);
            for key in [id, u64::MAX - id] {
                assert_eq!(map.insert(root(key), key), None);
                keys.push(key);
            }
        }
        let saved = map.clone();
        for key in keys.iter().copied().step_by(2) {
            assert_eq!(map.remove(&root(key)), Some(key));
            assert_eq!(saved.get(&root(key)), Some(&key));
        }
        keys.sort_unstable();
        let sorted: Vec<_> = keys.into_iter().map(|key| (root(key), key)).collect();
        assert_eq!(saved.clone().into_iter().collect::<Vec<_>>(), sorted);
        let mut retained = saved;
        retained.retain(|location, _| location.root.get() > 1024);
        assert_eq!(map, retained);
        for (key, value) in retained {
            assert_eq!(map.remove(&key), Some(value));
        }
        assert!(map.is_empty());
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
        let pruned = SubtreeChange {
            inserted_root: false,
            removed_descendants: true,
        };
        assert_eq!(map.replace_subtree(field(1, 1), 99), pruned);
        assert_eq!(map.get(&root(1)), Some(&10));
        assert_eq!(map.get(&field(1, 1)), Some(&99));
        assert_eq!(map.get(&deep), None);
        assert_eq!(map.get(&deeper), None);
        assert_eq!(map.get(&sibling), Some(&12));
        assert_eq!(map.replace_subtree(root(1), 77), pruned);
        assert_eq!(map.get_whole(PlaceId::new(1).unwrap()), Some(&77));
        assert!(
            map.projected_rows(PlaceId::new(1).unwrap())
                .next()
                .is_none()
        );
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
    fn update_compaction_keeps_the_last_write_per_exact_location() {
        let mut nested = field(1, 2);
        nested.path.push(DescriptorPathSegment::FixedIndex(1));
        let mut updates = vec![
            (root(3), 10),
            (nested.clone(), 20),
            (field(1, 2), 30),
            (root(1), 40),
            (root(3), 50),
            (field(1, 2), 60),
            (field(1, 1), 70),
            (nested.clone(), 80),
            (root(3), 90),
        ];
        let buffer = updates.as_ptr();
        let expected = [
            (root(1), 40),
            (field(1, 1), 70),
            (field(1, 2), 60),
            (nested, 80),
            (root(3), 90),
        ];
        sort_and_dedup_last_wins(&mut updates);
        assert_eq!(updates, expected);
        assert_eq!(updates.as_ptr(), buffer);
        sort_and_dedup_last_wins(&mut updates);
        assert_eq!(updates, expected);

        updates.extend([(root(3), 100), (root(3), 110)]);
        sort_and_dedup_last_wins(&mut updates);
        assert_eq!(updates.len(), expected.len());
        assert_eq!(updates.last(), Some(&(root(3), 110)));
    }

    #[test]
    fn sorted_batches_reuse_single_page_storage_and_keep_every_row() {
        let mut initial = Vec::with_capacity(16);
        initial.extend((1..=8).map(|number| (field(1, number), number)));
        let mut locations = LocationMap::new();
        locations.extend_sorted(initial);
        let page = Arc::as_ptr(&locations.pages[0].1);
        locations.extend_sorted((9..=16).map(|number| (field(1, number), number)).collect());
        assert_eq!(Arc::as_ptr(&locations.pages[0].1), page);
        let PageData::Flat(rows) = locations.pages[0].1.as_ref() else {
            panic!("sixteen rows fit on a flat page");
        };
        assert_eq!(rows.len(), 16);
        for number in 1..=16 {
            assert_eq!(locations.get(&field(1, number)), Some(&number));
        }

        let saved = locations.clone();
        locations.extend_sorted(
            (8..=18)
                .map(|number| (field(1, number), number + 100))
                .collect(),
        );
        let common = saved.intersect_with(&locations, |left, right| left | right);
        for number in 1..=16 {
            assert_eq!(saved.get(&field(1, number)), Some(&number));
            let current = if number < 8 { number } else { number + 100 };
            assert_eq!(locations.get(&field(1, number)), Some(&current));
            assert_eq!(common.get(&field(1, number)), Some(&(number | current)));
        }
        assert_eq!(locations.get(&field(1, 18)), Some(&118));
        assert_eq!(common.get(&field(1, 17)), None);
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
            expected.replace_subtree(loc.clone(), *val);
        }
        base.replace_subtrees_sorted(replacements);
        assert_eq!(base, expected);
        assert_eq!(saved.get(&indexed(1, 1, 0)), Some(&110));

        // Unchanged leaf replacements on a shared page keep the page Arc shared.
        let shared_copy = base.clone();
        base.replace_subtrees_sorted(vec![(field(1, 1), 901), (field(5, 2), 952)]);
        assert_eq!(base, shared_copy);
        assert!(Arc::ptr_eq(&base.pages[0].1, &shared_copy.pages[0].1));
        assert!(Arc::ptr_eq(&base.pages[1].1, &shared_copy.pages[1].1));
    }

    #[test]
    fn retain_for_roots_matches_retain_and_preserves_untouched_pages() {
        let mut map = LocationMap::new();
        for r in [1u64, 2, 5, 9] {
            map.insert(root(r), r * 10);
            map.insert(field(r, 1), r * 10 + 1);
            map.insert(field(r, 2), r * 10 + 2);
        }
        assert_eq!(map.rows_for_root(PlaceId::new(2).unwrap()).count(), 3);
        assert!(map.rows_for_root(PlaceId::new(3).unwrap()).next().is_none());

        let saved = map.clone();
        let target_roots = [PlaceId::new(2).unwrap(), PlaceId::new(9).unwrap()];
        let mut expected = saved.clone();
        expected.retain(|loc, val| !target_roots.contains(&loc.root) || *val % 2 == 0);
        map.retain_for_roots(&target_roots, |_, val| *val % 2 == 0);
        assert_eq!(map, expected);
        // Page for root 5 (page index 1) was untouched and stays Arc-shared.
        assert!(Arc::ptr_eq(&map.pages[1].1, &saved.pages[1].1));

        // Chunked page: untouched chunks stay Arc-shared and rows_for_root spans chunks.
        let p1 = PlaceId::new(1).unwrap();
        let p2 = PlaceId::new(2).unwrap();
        let p3 = PlaceId::new(3).unwrap();
        let large_projected: Vec<_> = (1..=200u64).map(|f| (field(2, f), f)).collect();
        let mut chunked = LocationMap::from_sorted_root_entries(vec![
            (p1, Some(10), Vec::new()),
            (p2, Some(20), large_projected),
            (p3, Some(30), Vec::new()),
        ]);
        assert!(matches!(chunked.pages[0].1.as_ref(), PageData::Chunked(_)));
        assert_eq!(chunked.rows_for_root(p2).count(), 201);
        let chunked_saved = chunked.clone();
        let mut chunked_expected = chunked_saved.clone();
        chunked_expected.retain(|loc, val| loc.root != p1 || *val % 2 != 0);
        chunked.retain_for_roots(&[p1], |_, val| *val % 2 != 0);
        assert_eq!(chunked, chunked_expected);
        if let (PageData::Chunked(after_chunks), PageData::Chunked(before_chunks)) = (
            chunked.pages[0].1.as_ref(),
            chunked_saved.pages[0].1.as_ref(),
        ) {
            assert!(Arc::ptr_eq(
                after_chunks.last().unwrap(),
                before_chunks.last().unwrap()
            ));
        }
    }

    #[test]
    fn chunked_large_aggregate_isolates_neighbor_and_single_slot_writes() {
        let copies = Arc::new(AtomicUsize::new(0));
        let make = |v: u64| Counted {
            value: v,
            copies: Arc::clone(&copies),
        };
        let p1 = PlaceId::new(1).unwrap();
        let p2 = PlaceId::new(2).unwrap();
        let p3 = PlaceId::new(3).unwrap();
        let large_projected: Vec<_> = (1..=200u64).map(|f| (field(2, f), make(f))).collect();
        let before = LocationMap::from_sorted_root_entries(vec![
            (p1, Some(make(10)), Vec::new()),
            (p2, Some(make(20)), large_projected),
            (p3, Some(make(30)), Vec::new()),
        ]);
        assert!(matches!(before.pages[0].1.as_ref(), PageData::Chunked(_)));
        copies.store(0, Ordering::Relaxed);

        // Mutating scalar neighbor `p1` on the same 4-root page copies only `p1`'s
        // tiny chunk (1 row), never touching `p2`'s 200 projected slots.
        let mut after_neighbor = before.clone();
        after_neighbor.insert(root(1), make(11));
        assert_eq!(copies.load(Ordering::Relaxed), 1);
        assert_eq!(after_neighbor.get_whole(p1).unwrap().value, 11);
        assert_eq!(after_neighbor.get(&field(2, 150)).unwrap().value, 150);

        // Mutating 1 slot inside `p2` copies only one ~16-row chunk, not all 201 rows.
        copies.store(0, Ordering::Relaxed);
        let mut after_slot = before.clone();
        after_slot.insert(field(2, 123), make(999));
        let copied = copies.load(Ordering::Relaxed);
        assert!(
            copied <= CHUNK_SPLIT_THRESHOLD,
            "expected single-chunk copy <= {CHUNK_SPLIT_THRESHOLD}, got {copied}"
        );
        assert_eq!(after_slot.get(&field(2, 123)).unwrap().value, 999);
        assert_eq!(before.get(&field(2, 123)).unwrap().value, 123);

        // `for_each_difference` reports only the single changed slot across chunked pages.
        let mut diffs = Vec::new();
        after_slot.for_each_difference(&before, |k, a, b| {
            diffs.push((k.clone(), a.unwrap().value, b.unwrap().value));
        });
        assert_eq!(diffs, [(field(2, 123), 999, 123)]);

        // `projected_rows`, `projected_rows_starting_with`, and `descendants`
        // traverse chunk boundaries in order.
        assert_eq!(before.projected_rows(p2).count(), 200);
        assert_eq!(
            before
                .projected_rows_starting_with(
                    p2,
                    Some(DescriptorPathSegment::Field(
                        StructuralFieldId::new(123).unwrap()
                    ))
                )
                .count(),
            1
        );
        assert_eq!(before.descendants(root(2)).count(), 201);
        assert_eq!(before.projected_rows(p1).count(), 0);
    }

    #[test]
    fn subtree_coverage_crosses_chunks_and_expires_at_siblings_and_new_roots() {
        let indexed = |place, index| {
            let mut key = field(place, 1);
            key.path.push(DescriptorPathSegment::FixedIndex(index));
            key
        };
        let make_map = || {
            let mut map = LocationMap::new();
            for place in 1..=3 {
                for index in 0..96 {
                    map.insert(indexed(place, index), index);
                }
                map.insert(field(place, 2), 100);
            }
            map
        };
        let replacements = vec![
            (field(1, 1), 200),
            (indexed(1, 25), 201),
            (indexed(1, 78), 202),
            (root(2), 300),
            (indexed(2, 36), 301),
            (indexed(3, 2), 400),
        ];
        let mut expected = make_map();
        for (key, value) in &replacements {
            expected.replace_subtree(key.clone(), *value);
        }
        for shared in [false, true] {
            let mut actual = make_map();
            let saved = shared.then(|| actual.clone());
            actual.replace_subtrees_sorted(replacements.clone());
            assert_eq!(actual, expected);
            assert_eq!(actual.get(&indexed(1, 25)), Some(&201));
            assert_eq!(actual.get(&indexed(1, 77)), None);
            assert_eq!(actual.get(&field(1, 2)), Some(&100));
            assert_eq!(actual.get(&field(2, 2)), None);
            assert_eq!(actual.get(&indexed(3, 0)), Some(&0));
            if let Some(snapshot) = saved {
                assert_eq!(snapshot, make_map());
            }
        }
    }

    #[test]
    fn chunked_replace_subtree_and_batch_ops_agree_with_reference_map() {
        let indexed = |r: u64, f: u64, idx: u64| {
            let mut loc = field(r, f);
            loc.path.push(DescriptorPathSegment::FixedIndex(idx));
            loc
        };
        let mut map = LocationMap::new();
        let mut reference = std::collections::BTreeMap::new();
        for r in [1u64, 2, 3] {
            map.insert(root(r), r * 10_000);
            reference.insert(root(r), r * 10_000);
            for f in 1..=12u64 {
                map.insert(field(r, f), r * 1000 + f);
                reference.insert(field(r, f), r * 1000 + f);
                for idx in 0..5u64 {
                    map.insert(indexed(r, f, idx), r * 1000 + f * 10 + idx);
                    reference.insert(indexed(r, f, idx), r * 1000 + f * 10 + idx);
                }
            }
        }
        assert!(matches!(map.pages[0].1.as_ref(), PageData::Chunked(_)));

        // Whole-root replacement drains multiple full chunks on root 2.
        let saved = map.clone();
        assert!(map.replace_subtree(root(2), 42).removed_descendants);
        reference.retain(|k, _| !root(2).contains(k));
        reference.insert(root(2), 42);
        let actual: Vec<_> = map.iter().map(|(k, v)| (k.clone(), *v)).collect();
        let expected: Vec<_> = reference.iter().map(|(k, v)| (k.clone(), *v)).collect();
        assert_eq!(actual, expected);

        // Batch `replace_subtrees_sorted` across chunks matches sequential replacement.
        let mut batch_map = saved.clone();
        let mut seq_map = saved.clone();
        let replacements = vec![
            (field(1, 2), 701),
            (field(1, 9), 702),
            (root(2), 703),
            (field(3, 1), 704),
            (indexed(3, 6, 2), 705),
        ];
        batch_map.replace_subtrees_sorted(replacements.clone());
        for (k, v) in replacements {
            seq_map.replace_subtree(k, v);
        }
        assert_eq!(batch_map, seq_map);

        // No-op `replace_subtrees_sorted` preserves shared page pointer.
        let saved_after = batch_map.clone();
        batch_map.replace_subtrees_sorted(vec![(field(1, 2), 701), (root(2), 703)]);
        assert!(Arc::ptr_eq(&batch_map.pages[0].1, &saved_after.pages[0].1));

        // `intersect_with` assumes idempotent `merge` (matching `Arc::ptr_eq` reuse)
        // and agrees with key-by-key intersection across differing chunk layouts.
        let merged = saved.intersect_with(&batch_map, |a, b| (*a).min(*b));
        let mut expected_intersect = Vec::new();
        for (k, av) in saved.iter() {
            if let Some(bv) = batch_map.get(k) {
                expected_intersect.push((k.clone(), (*av).min(*bv)));
            }
        }
        let actual_intersect: Vec<_> = merged.iter().map(|(k, v)| (k.clone(), *v)).collect();
        assert_eq!(actual_intersect, expected_intersect);

        // `retain` across chunked pages preserves remaining order and empties removed chunks.
        let mut retained = saved.clone();
        retained.retain(|k, _| k.root.get() != 2);
        let expected_retained: Vec<_> = saved
            .iter()
            .filter(|(k, _)| k.root.get() != 2)
            .map(|(k, v)| (k.clone(), *v))
            .collect();
        assert_eq!(
            retained
                .iter()
                .map(|(k, v)| (k.clone(), *v))
                .collect::<Vec<_>>(),
            expected_retained
        );

        // `get_by_parts` matches `get` across flat and chunked pages, including
        // misses before the first entry, between entries, and after the last.
        let mut flat = LocationMap::new();
        flat.insert(field(2, 2), 22);
        flat.insert(indexed(2, 2, 1), 221);
        for target in [
            root(1),
            root(2),
            field(2, 1),
            field(2, 2),
            indexed(2, 2, 1),
            field(2, 3),
            root(5),
        ] {
            assert_eq!(
                flat.get_by_parts(target.root, &target.path),
                flat.get(&target)
            );
        }
        for (k, v) in saved.iter() {
            assert_eq!(saved.get_by_parts(k.root, &k.path), Some(v));
        }
        for miss in [
            root(4),
            field(1, 99),
            indexed(2, 5, 99),
            field(3, 99),
            root(99),
        ] {
            assert_eq!(saved.get_by_parts(miss.root, &miss.path), saved.get(&miss));
        }
    }

    #[test]
    fn chunked_batch_extend_and_replace_match_oracle_for_unique_and_shared_pages() {
        let indexed = |id: u64, f: u64, idx: u64| DescriptorLocation {
            root: PlaceId::new(id).expect("non-zero place"),
            path: vec![
                DescriptorPathSegment::Field(
                    semantic_vocabulary::StructuralFieldId::new(f).expect("non-zero field"),
                ),
                DescriptorPathSegment::FixedIndex(idx),
            ],
        };
        let to_vec =
            |m: &LocationMap<usize>| -> Vec<_> { m.iter().map(|(k, v)| (k.clone(), *v)).collect() };
        let mut base = LocationMap::new();
        let mut oracle = std::collections::BTreeMap::new();
        for f in 1..=8u64 {
            for idx in 0..24u64 {
                let loc = indexed(1, f, idx);
                let val = (f * 100 + idx) as usize;
                base.insert(loc.clone(), val);
                oracle.insert(loc, val);
            }
        }
        assert!(matches!(base.pages[0].1.as_ref(), PageData::Chunked(_)));
        for batch in [
            vec![(indexed(1, 1, 0), 9001), (indexed(1, 1, 1), 9002)],
            vec![(indexed(1, 4, 10), 9003), (indexed(1, 5, 2), 9004)],
            vec![(indexed(1, 8, 20), 9005), (indexed(1, 8, 99), 9006)],
        ] {
            for (k, v) in &batch {
                oracle.insert(k.clone(), *v);
            }
            let snap = base.clone();
            let mut shared = snap.clone();
            shared.extend_sorted(batch.clone());
            let mut unique = LocationMap::from_iter(to_vec(&snap));
            unique.extend_sorted(batch.clone());
            base = shared.clone();
            let expected: Vec<_> = oracle.iter().map(|(k, v)| (k.clone(), *v)).collect();
            assert_eq!(to_vec(&shared), expected);
            assert_eq!(to_vec(&unique), expected);
            let before_noop = base.clone();
            base.extend_sorted(batch);
            assert!(Arc::ptr_eq(&base.pages[0].1, &before_noop.pages[0].1));
        }
        let replace_batch = vec![
            (field(1, 2), 5555),
            (field(1, 5), 6666),
            (indexed(1, 8, 20), 7777),
        ];
        for (k, v) in &replace_batch {
            oracle.retain(|existing, _| !k.contains(existing));
            oracle.insert(k.clone(), *v);
        }
        let snap = base.clone();
        let mut shared = snap.clone();
        shared.replace_subtrees_sorted(replace_batch.clone());
        let mut unique = LocationMap::from_iter(to_vec(&snap));
        unique.replace_subtrees_sorted(replace_batch.clone());
        let expected: Vec<_> = oracle.iter().map(|(k, v)| (k.clone(), *v)).collect();
        assert_eq!(to_vec(&shared), expected);
        assert_eq!(to_vec(&unique), expected);
        let after_replace = shared.clone();
        shared.replace_subtrees_sorted(replace_batch);
        assert!(Arc::ptr_eq(&shared.pages[0].1, &after_replace.pages[0].1));
    }
}
