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

mod batch;
mod directory;
mod mutations;
mod pages;
#[cfg(test)]
mod tests;

use batch::{
    extend_sorted_page, intersect_page_data, replace_subtrees_page, retain_chunk,
    retain_shared_slice,
};
pub(super) use batch::{merge_sorted_owned, sort_and_dedup_last_wins};
use directory::Directory;
use pages::visit_page_differences;

use semantic_vocabulary::PlaceId;

use crate::descriptors::descriptor_lifetimes::{DescriptorLocation, DescriptorPathSegment};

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

pub(crate) struct PageRowsIter<'a, Value> {
    chunks: std::slice::Iter<'a, Arc<ChunkRows<Value>>>,
    current: std::slice::Iter<'a, (StoredLocation, Value)>,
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

pub(crate) struct Iter<'map, Value> {
    pages: directory::Pages<'map, Value>,
    current: PageRowsIter<'map, Value>,
}

pub(crate) struct IntoIter<Value> {
    pages: std::vec::IntoIter<Page<Value>>,
    chunks: Option<std::vec::IntoIter<Arc<ChunkRows<Value>>>>,
    current: Option<std::vec::IntoIter<(StoredLocation, Value)>>,
}
