//! Saved descriptor states share the directory as well as individual pages.
//! Split large sorted leaves on the highest differing page-number bit. Each
//! descent consumes at least one bit, even for sparse or adversarial IDs.

use super::Page;
use std::ops::{Index, IndexMut};
use std::sync::Arc;

const LEAF_CAPACITY: usize = 32;

#[derive(Clone, Debug)]
pub(super) enum Directory<Value> {
    Leaf(Vec<Page<Value>>), // Strictly sorted by page number; splits into a `Branch` when length exceeds `LEAF_CAPACITY` (32).
    Branch {
        split: u64, // Aligned power-of-two boundary from `boundary(low, high)`; all `left` pages are `< split` and all `right` pages are `>= split`.
        len: usize, // Cached total page count across `left` and `right` for O(1) indexed descent.
        left: Arc<Self>, // Non-empty subtree; collapsing an emptied child replaces the branch with its sibling.
        right: Arc<Self>, // Non-empty subtree.
    },
}

fn boundary(low: u64, high: u64) -> u64 {
    let bit = (low ^ high).ilog2();
    (high >> bit) << bit
}

impl<Value> From<Vec<Page<Value>>> for Directory<Value> {
    fn from(mut pages: Vec<Page<Value>>) -> Self {
        let len = pages.len();
        if len <= LEAF_CAPACITY {
            return Self::Leaf(pages);
        }
        let split = boundary(pages[0].0, pages[len - 1].0);
        let right = pages.split_off(pages.partition_point(|page| page.0 < split));
        Self::Branch {
            split,
            len,
            left: Arc::new(pages.into()),
            right: Arc::new(right.into()),
        }
    }
}

impl<Value> Directory<Value> {
    pub(super) fn len(&self) -> usize {
        match self {
            Self::Leaf(pages) => pages.len(),
            Self::Branch { len, .. } => *len,
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub(super) fn search(&self, number: u64) -> Result<usize, usize> {
        match self {
            Self::Leaf(pages) => pages.binary_search_by_key(&number, |page| page.0),
            Self::Branch {
                split, left, right, ..
            } => {
                if number < *split {
                    return left.search(number);
                }
                let offset = left.len();
                right
                    .search(number)
                    .map(|index| offset + index)
                    .map_err(|index| offset + index)
            }
        }
    }

    pub(super) fn get(&self, index: usize) -> Option<&Page<Value>> {
        match self {
            Self::Leaf(pages) => pages.get(index),
            Self::Branch { left, right, .. } => {
                if index < left.len() {
                    left.get(index)
                } else {
                    right.get(index - left.len())
                }
            }
        }
    }

    pub(super) fn iter(&self) -> Pages<'_, Value> {
        let mut pages = Pages {
            pending: Vec::new(),
            current: [].iter(),
        };
        pages.descend(self);
        pages
    }

    pub(super) fn for_each_page(&self, visit: &mut impl FnMut(u64, &super::PageSlot<Value>)) {
        match self {
            Self::Leaf(pages) => {
                for (number, page) in pages {
                    visit(*number, page);
                }
            }
            Self::Branch { left, right, .. } => {
                left.for_each_page(visit);
                right.for_each_page(visit);
            }
        }
    }

    /// Visit differing `(page_number, left_page, right_page)` entries in
    /// ascending page-number order, skipping identical shared `Arc<Directory>`
    /// subtrees and identical `Arc<PageData>` pages via pointer identity.
    pub(super) fn for_each_difference(
        &self,
        other: &Self,
        visit: &mut impl FnMut(u64, Option<&super::PageSlot<Value>>, Option<&super::PageSlot<Value>>),
    ) {
        match (self, other) {
            (Self::Leaf(left), Self::Leaf(right)) => diff_page_slices(left, right, visit),
            (
                Self::Branch {
                    split: left_split,
                    left: ll,
                    right: lr,
                    ..
                },
                Self::Branch {
                    split: right_split,
                    left: rl,
                    right: rr,
                    ..
                },
            ) if left_split == right_split => {
                if !Arc::ptr_eq(ll, rl) {
                    ll.for_each_difference(rl, visit);
                }
                if !Arc::ptr_eq(lr, rr) {
                    lr.for_each_difference(rr, visit);
                }
            }
            (Self::Branch { .. }, Self::Leaf(right)) => {
                diff_dir_and_slice(self, right, false, visit);
            }
            (Self::Leaf(left), Self::Branch { .. }) => {
                diff_dir_and_slice(other, left, true, visit);
            }
            (Self::Branch { .. }, Self::Branch { .. }) => {
                let mut left_iter = self.iter();
                let mut right_iter = other.iter();
                let mut left_next = left_iter.next();
                let mut right_next = right_iter.next();
                loop {
                    match (left_next, right_next) {
                        (Some((ln, lp)), Some((rn, rp))) => match ln.cmp(rn) {
                            std::cmp::Ordering::Less => {
                                visit(*ln, Some(lp), None);
                                left_next = left_iter.next();
                            }
                            std::cmp::Ordering::Greater => {
                                visit(*rn, None, Some(rp));
                                right_next = right_iter.next();
                            }
                            std::cmp::Ordering::Equal => {
                                if !Arc::ptr_eq(lp, rp) {
                                    visit(*ln, Some(lp), Some(rp));
                                }
                                left_next = left_iter.next();
                                right_next = right_iter.next();
                            }
                        },
                        (Some((ln, lp)), None) => {
                            visit(*ln, Some(lp), None);
                            left_next = left_iter.next();
                        }
                        (None, Some((rn, rp))) => {
                            visit(*rn, None, Some(rp));
                            right_next = right_iter.next();
                        }
                        (None, None) => break,
                    }
                }
            }
        }
    }
}

fn diff_page_slices<Value>(
    left: &[Page<Value>],
    right: &[Page<Value>],
    visit: &mut impl FnMut(u64, Option<&super::PageSlot<Value>>, Option<&super::PageSlot<Value>>),
) {
    let (mut li, mut ri) = (0usize, 0usize);
    while li < left.len() && ri < right.len() {
        let (ln, lp) = &left[li];
        let (rn, rp) = &right[ri];
        match ln.cmp(rn) {
            std::cmp::Ordering::Less => {
                visit(*ln, Some(lp), None);
                li += 1;
            }
            std::cmp::Ordering::Greater => {
                visit(*rn, None, Some(rp));
                ri += 1;
            }
            std::cmp::Ordering::Equal => {
                if !Arc::ptr_eq(lp, rp) {
                    visit(*ln, Some(lp), Some(rp));
                }
                li += 1;
                ri += 1;
            }
        }
    }
    for (ln, lp) in &left[li..] {
        visit(*ln, Some(lp), None);
    }
    for (rn, rp) in &right[ri..] {
        visit(*rn, None, Some(rp));
    }
}

fn diff_dir_and_slice<Value>(
    dir: &Directory<Value>,
    slice: &[Page<Value>],
    slice_is_left: bool,
    visit: &mut impl FnMut(u64, Option<&super::PageSlot<Value>>, Option<&super::PageSlot<Value>>),
) {
    if slice.is_empty() {
        dir.for_each_page(&mut |number, page| {
            if slice_is_left {
                visit(number, None, Some(page));
            } else {
                visit(number, Some(page), None);
            }
        });
        return;
    }
    match dir {
        Directory::Leaf(pages) => {
            if slice_is_left {
                diff_page_slices(slice, pages, visit);
            } else {
                diff_page_slices(pages, slice, visit);
            }
        }
        Directory::Branch {
            split, left, right, ..
        } => {
            let mid = slice.partition_point(|page| page.0 < *split);
            diff_dir_and_slice(left, &slice[..mid], slice_is_left, visit);
            diff_dir_and_slice(right, &slice[mid..], slice_is_left, visit);
        }
    }
}

impl<Value> Index<usize> for Directory<Value> {
    type Output = Page<Value>;
    fn index(&self, index: usize) -> &Self::Output {
        self.get(index).expect("existing descriptor page")
    }
}

impl<Value: Clone> IndexMut<usize> for Directory<Value> {
    fn index_mut(&mut self, index: usize) -> &mut Self::Output {
        match self {
            Self::Leaf(pages) => &mut pages[index],
            Self::Branch { left, right, .. } => {
                if index < left.len() {
                    &mut Arc::make_mut(left)[index]
                } else {
                    &mut Arc::make_mut(right)[index - left.len()]
                }
            }
        }
    }
}

impl<Value: Clone> Directory<Value> {
    pub(super) fn insert(&mut self, index: usize, page: Page<Value>) {
        match self {
            Self::Leaf(pages) => {
                pages.insert(index, page);
                if pages.len() > LEAF_CAPACITY {
                    *self = std::mem::take(pages).into();
                }
            }
            Self::Branch {
                split,
                len,
                left,
                right,
            } => {
                // An insertion outside this prefix needs a new parent. The
                // lowest set bit of split is the current branching bit.
                let difference = *split ^ page.0;
                if difference > 0 && difference.ilog2() > split.trailing_zeros() {
                    let parent = boundary((*split).min(page.0), (*split).max(page.0));
                    let total = *len + 1;
                    let mut first = Self::Leaf(vec![page]);
                    let mut second = std::mem::replace(self, Self::Leaf(Vec::new()));
                    if index != 0 {
                        std::mem::swap(&mut first, &mut second);
                    }
                    *self = Self::Branch {
                        split: parent,
                        len: total,
                        left: Arc::new(first),
                        right: Arc::new(second),
                    };
                } else {
                    *len += 1;
                    if page.0 < *split {
                        Arc::make_mut(left).insert(index, page);
                    } else {
                        Arc::make_mut(right).insert(index - left.len(), page);
                    }
                }
            }
        }
    }

    pub(super) fn remove(&mut self, index: usize) {
        match self {
            Self::Leaf(pages) => {
                pages.remove(index);
            }
            Self::Branch {
                len, left, right, ..
            } => {
                *len -= 1;
                if index < left.len() {
                    Arc::make_mut(left).remove(index);
                } else {
                    Arc::make_mut(right).remove(index - left.len());
                }
                if left.is_empty() {
                    *self = (**right).clone();
                } else if right.is_empty() {
                    *self = (**left).clone();
                }
            }
        }
    }

    pub(super) fn into_pages(self) -> Vec<Page<Value>> {
        match self {
            Self::Leaf(pages) => pages,
            Self::Branch { .. } => self.iter().cloned().collect(),
        }
    }

    pub(super) fn retain_mut(&mut self, keep: impl FnMut(&mut Page<Value>) -> bool) {
        if let Self::Leaf(pages) = self {
            pages.retain_mut(keep);
        } else {
            let mut pages = std::mem::replace(self, Self::Leaf(Vec::new())).into_pages();
            pages.retain_mut(keep);
            *self = pages.into();
        }
    }
}

pub(super) struct Pages<'map, Value> {
    pending: Vec<&'map Directory<Value>>,
    current: std::slice::Iter<'map, Page<Value>>,
}

impl<'map, Value> Pages<'map, Value> {
    fn descend(&mut self, mut node: &'map Directory<Value>) {
        loop {
            match node {
                Directory::Leaf(rows) => {
                    self.current = rows.iter();
                    return;
                }
                Directory::Branch { left, right, .. } => {
                    self.pending.push(right);
                    node = left;
                }
            }
        }
    }
}

impl<'map, Value> Iterator for Pages<'map, Value> {
    type Item = &'map Page<Value>;
    fn next(&mut self) -> Option<Self::Item> {
        if let Some(page) = self.current.next() {
            return Some(page);
        }
        let next = self.pending.pop()?;
        self.descend(next);
        self.current.next()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptors::dataflow::DescriptorLocation;
    use crate::descriptors::dataflow::location_map::PageData;
    use semantic_vocabulary::PlaceId;

    fn make_page(number: u64, value: u64) -> Page<u64> {
        let root = PlaceId::new(number + 1).expect("non-zero place id");
        (
            number,
            Arc::new(PageData::Flat(vec![(
                Arc::new(DescriptorLocation::whole(root)),
                value,
            )])),
        )
    }

    fn collect_diff(left: &Directory<u64>, right: &Directory<u64>) -> Vec<(u64, bool, bool)> {
        let mut out = Vec::new();
        left.for_each_difference(right, &mut |number, a, b| {
            out.push((number, a.is_some(), b.is_some()));
        });
        out
    }

    #[test]
    fn directory_diff_skips_shared_subtrees_and_matches_across_branch_and_leaf_shapes() {
        // Branch vs Branch with shared subtrees and one mutated page.
        let base_pages: Vec<_> = (0u64..80).map(|n| make_page(n, n)).collect();
        let left = Directory::from(base_pages);
        let mut right = left.clone();
        let changed_idx = right.search(53).expect("page 53 exists");
        right[changed_idx] = make_page(53, 999);
        assert_eq!(collect_diff(&left, &right), vec![(53, true, true)]);
        assert!(collect_diff(&left, &left).is_empty());

        // Branch vs Leaf (both directions).
        let small = Directory::from(vec![make_page(5, 5), make_page(60, 600), make_page(90, 90)]);
        let branch_vs_leaf = collect_diff(&left, &small);
        assert_eq!(branch_vs_leaf.len(), 81);
        assert!(branch_vs_leaf.contains(&(5, true, true)));
        assert!(branch_vs_leaf.contains(&(60, true, true)));
        assert!(branch_vs_leaf.contains(&(90, false, true)));
        let leaf_vs_branch = collect_diff(&small, &left);
        assert_eq!(leaf_vs_branch.len(), 81);
        assert!(leaf_vs_branch.contains(&(90, true, false)));

        // Branch vs Branch with different top splits.
        let shifted = Directory::from((64u64..144).map(|n| make_page(n, n)).collect::<Vec<_>>());
        let shifted_diff = collect_diff(&left, &shifted);
        assert_eq!(shifted_diff.len(), 144);
        assert!(shifted_diff.windows(2).all(|pair| pair[0].0 < pair[1].0));
    }
}
