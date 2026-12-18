// Copy-on-write paged `BranchFacts` maps that share unmodified 32-row pages
// across control-flow forks and skip pointer-equal pages on join.

use super::Facts;
use semantic_vocabulary::{BlockId, PlaceId, ValueId};
use std::rc::Rc;

const ROWS_PER_PAGE: u64 = 32;

#[derive(Clone, Copy)]
enum Membership {
    Either,
    Both,
}

pub(in super::super) trait PageKey: Copy + Ord {
    fn page(self) -> u64;
}
macro_rules! semantic_key {
    ($id:ty) => {
        impl PageKey for $id {
            fn page(self) -> u64 {
                self.get() / ROWS_PER_PAGE
            }
        }
    };
}
semantic_key!(BlockId);
semantic_key!(PlaceId);
semantic_key!(ValueId);
impl PageKey for usize {
    fn page(self) -> u64 {
        self as u64 / ROWS_PER_PAGE
    }
}

type Page<K, V> = Rc<Facts<K, V>>;

#[derive(Clone)]
pub(in super::super) struct BranchFacts<K, V> {
    first: Option<Page<K, V>>, // Page 0 (`id / 32 == 0`) stored inline to skip the outer map for small IDs.
    later: Option<Page<u64, Page<K, V>>>, // Sparse pages >= 1 keyed by `key.page()`.
}

impl<K, V> Default for BranchFacts<K, V> {
    fn default() -> Self {
        Self {
            first: None,
            later: None,
        }
    }
}

impl<K: PageKey, V: Clone> BranchFacts<K, V> {
    pub fn get(&self, key: &K) -> Option<&V> {
        let page = match key.page() {
            0 => self.first.as_ref()?,
            n => self.later.as_ref()?.get(&n)?,
        };
        page.get(key)
    }

    fn page_mut(&mut self, key: K) -> &mut Facts<K, V> {
        let page = match key.page() {
            0 => self.first.get_or_insert_with(Rc::default),
            n => Rc::make_mut(self.later.get_or_insert_with(Rc::default))
                .get_or_insert_with(n, Rc::default),
        };
        Rc::make_mut(page)
    }

    pub fn get_or_insert_with(&mut self, key: K, default: impl FnOnce() -> V) -> &mut V {
        self.page_mut(key).get_or_insert_with(key, default)
    }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.page_mut(key).insert(key, value)
    }

    pub fn remove(&mut self, key: &K) {
        if self.get(key).is_some() {
            self.page_mut(*key).remove(key);
        }
    }

    pub fn entries(&self) -> impl Iterator<Item = (&K, &V)> {
        self.first.iter().flat_map(|page| page.entries()).chain(
            self.later
                .iter()
                .flat_map(|outer| outer.entries().flat_map(|(_, page)| page.entries())),
        )
    }

    pub fn extend(&mut self, other: Self) {
        self.join(&other, Membership::Either, |left, right| {
            left.clone_from(right);
            true
        });
    }

    pub fn intersect(&mut self, other: &Self, merge: impl FnMut(&mut V, &V) -> bool) {
        self.join(other, Membership::Both, merge);
    }

    pub fn union(&mut self, other: &Self, mut merge: impl FnMut(&mut V, &V)) {
        self.join(other, Membership::Either, |left, right| {
            merge(left, right);
            true
        });
    }

    fn join(
        &mut self,
        other: &Self,
        membership: Membership,
        mut merge: impl FnMut(&mut V, &V) -> bool,
    ) {
        combine_options(&mut self.first, &other.first, membership, |left, right| {
            combine_rows(left, right, membership, &mut merge)
        });
        combine_options(&mut self.later, &other.later, membership, |left, right| {
            combine_rows(left, right, membership, |left_page, right_page| {
                if !Rc::ptr_eq(left_page, right_page) {
                    combine_rows(Rc::make_mut(left_page), right_page, membership, &mut merge);
                }
                !left_page.is_empty()
            });
        });
    }
}

fn combine_options<K: Ord + Clone, V: Clone>(
    left: &mut Option<Page<K, V>>,
    right: &Option<Page<K, V>>,
    membership: Membership,
    merge: impl FnOnce(&mut Facts<K, V>, &Facts<K, V>),
) {
    match (left.as_mut(), right) {
        (Some(current), Some(other)) if !Rc::ptr_eq(current, other) => {
            merge(Rc::make_mut(current), other);
            if current.is_empty() {
                *left = None;
            }
        }
        (None, Some(_)) if matches!(membership, Membership::Either) => left.clone_from(right),
        (_, None) if matches!(membership, Membership::Both) => *left = None,
        _ => {}
    }
}

fn combine_rows<K: Ord + Copy, V: Clone>(
    left: &mut Facts<K, V>,
    right: &Facts<K, V>,
    membership: Membership,
    mut merge: impl FnMut(&mut V, &V) -> bool,
) {
    let right_rows = right.as_slice();
    if right_rows.is_empty() {
        if matches!(membership, Membership::Both) {
            left.clear();
        }
        return;
    }
    if matches!(membership, Membership::Either) {
        if left.is_empty() {
            left.clone_from(right);
            return;
        }
        // Two-pointer linear merge: zero allocation when `right` introduces no new keys,
        // otherwise merges into a single preallocated sorted Vec in O(L + R).
        let left_rows = left.rows_mut();
        let mut li = 0;
        let mut ri = 0;
        let mut missing_indices: Vec<usize> = Vec::new();
        while li < left_rows.len() && ri < right_rows.len() {
            match left_rows[li].0.cmp(&right_rows[ri].0) {
                std::cmp::Ordering::Less => li += 1,
                std::cmp::Ordering::Greater => {
                    missing_indices.push(ri);
                    ri += 1;
                }
                std::cmp::Ordering::Equal => {
                    merge(&mut left_rows[li].1, &right_rows[ri].1);
                    li += 1;
                    ri += 1;
                }
            }
        }
        while ri < right_rows.len() {
            missing_indices.push(ri);
            ri += 1;
        }
        if !missing_indices.is_empty() {
            let old_left = std::mem::take(left_rows);
            left_rows.reserve(old_left.len() + missing_indices.len());
            let mut left_iter = old_left.into_iter().peekable();
            let mut miss_iter = missing_indices.into_iter().peekable();
            while let (Some(l), Some(&mi)) = (left_iter.peek(), miss_iter.peek()) {
                if l.0 < right_rows[mi].0 {
                    left_rows.push(left_iter.next().unwrap());
                } else {
                    let (rk, rv) = &right_rows[miss_iter.next().unwrap()];
                    left_rows.push((*rk, rv.clone()));
                }
            }
            left_rows.extend(left_iter);
            for mi in miss_iter {
                let (rk, rv) = &right_rows[mi];
                left_rows.push((*rk, rv.clone()));
            }
        }
    } else {
        // Two-pointer monotonic cursor over sorted `right_rows` (O(L + R)).
        let mut ri = 0;
        left.retain(|key, value| {
            while ri < right_rows.len() && right_rows[ri].0 < *key {
                ri += 1;
            }
            ri < right_rows.len() && right_rows[ri].0 == *key && merge(value, &right_rows[ri].1)
        });
    }
}
