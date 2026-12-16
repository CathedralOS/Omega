//! Saved descriptor states share the directory as well as individual pages.
//! Split large sorted leaves on the highest differing page-number bit. Each
//! descent consumes at least one bit, even for sparse or adversarial IDs.

use super::Page;
use std::ops::{Index, IndexMut};
use std::sync::Arc;

const LEAF_CAPACITY: usize = 32;

#[derive(Clone, Debug)]
pub(super) enum Directory<Value> {
    Leaf(Vec<Page<Value>>),
    Branch {
        split: u64,
        len: usize,
        left: Arc<Self>,
        right: Arc<Self>,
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
