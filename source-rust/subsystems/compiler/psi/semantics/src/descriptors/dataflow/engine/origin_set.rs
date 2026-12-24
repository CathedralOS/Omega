//! Compact sorted set of descriptor [`Origin`] values.
//!
//! Almost every descriptor slot holds a single origin. Storing empty and singleton
//! sets inline avoids allocating a `BTreeMap` node per slot while keeping exact
//! sorted set semantics and linear-time merges for multi-origin joins.

use super::Origin;
use std::cmp::Ordering;

#[derive(Clone, Debug, Default)]
pub(crate) enum OriginSet {
    #[default]
    Empty,
    One(Origin),
    /// Strictly sorted and deduplicated, always containing at least two items.
    Many(Vec<Origin>),
}

impl OriginSet {
    pub(crate) fn new() -> Self {
        Self::Empty
    }

    pub(crate) fn singleton(origin: Origin) -> Self {
        Self::One(origin)
    }

    pub(crate) fn as_slice(&self) -> &[Origin] {
        match self {
            Self::Empty => &[],
            Self::One(origin) => std::slice::from_ref(origin),
            Self::Many(origins) => origins.as_slice(),
        }
    }

    pub(crate) fn iter(&self) -> std::slice::Iter<'_, Origin> {
        self.as_slice().iter()
    }

    pub(crate) fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        matches!(self, Self::Empty)
    }

    pub(crate) fn first(&self) -> Option<&Origin> {
        self.as_slice().first()
    }

    pub(crate) fn contains(&self, origin: &Origin) -> bool {
        match self {
            Self::Empty => false,
            Self::One(existing) => existing == origin,
            Self::Many(origins) => origins.binary_search(origin).is_ok(),
        }
    }

    pub(crate) fn insert(&mut self, origin: Origin) -> bool {
        match self {
            Self::Empty => {
                *self = Self::One(origin);
                true
            }
            Self::One(existing) => match origin.cmp(existing) {
                Ordering::Equal => false,
                ordering => {
                    let Self::One(prev) = std::mem::replace(self, Self::Empty) else {
                        unreachable!();
                    };
                    let pair = if ordering == Ordering::Less {
                        vec![origin, prev]
                    } else {
                        vec![prev, origin]
                    };
                    *self = Self::Many(pair);
                    true
                }
            },
            Self::Many(origins) => {
                if !origins.last().is_some_and(|last| *last >= origin) {
                    origins.push(origin);
                    return true;
                }
                match origins.binary_search(&origin) {
                    Ok(_) => false,
                    Err(index) => {
                        origins.insert(index, origin);
                        true
                    }
                }
            }
        }
    }

    pub(crate) fn into_first(self) -> Option<Origin> {
        match self {
            Self::Empty => None,
            Self::One(origin) => Some(origin),
            Self::Many(origins) => origins.into_iter().next(),
        }
    }

    pub(crate) fn is_subset(&self, other: &Self) -> bool {
        let left = self.as_slice();
        let right = other.as_slice();
        if left.is_empty() {
            return true;
        }
        if left.len() > right.len() {
            return false;
        }
        if left.len() == 1 {
            return other.contains(&left[0]);
        }
        let mut right_index = 0usize;
        for (left_index, item) in left.iter().enumerate() {
            // Both slices are strictly sorted, so once fewer elements remain in `right`
            // than in `left`, no suffix of `right` can contain the rest of `left`.
            if left.len() - left_index > right.len() - right_index {
                return false;
            }
            while right_index < right.len() && right[right_index] < *item {
                right_index += 1;
            }
            if right_index == right.len() || right[right_index] != *item {
                return false;
            }
            right_index += 1;
        }
        true
    }

    /// State joins and replacement merges own both inputs. Move nested
    /// paths and reuse an existing set when only one key is added.
    pub(in crate::descriptors::dataflow) fn into_union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Empty, set) | (set, Self::Empty) => set,
            (Self::One(origin), mut set) | (mut set, Self::One(origin)) => {
                set.insert(origin);
                set
            }
            (Self::Many(left), Self::Many(right)) if left == right => Self::Many(left),
            (Self::Many(left), Self::Many(right)) => {
                Self::merge_sorted(left.into_iter(), right.into_iter(), std::convert::identity)
            }
        }
    }

    /// Slot snapshots share their inputs. Clone only the origins in the union.
    pub(crate) fn union_with(&self, other: &Self) -> Self {
        match (self, other) {
            (Self::Empty, set) | (set, Self::Empty) => set.clone(),
            (Self::One(left), Self::One(right)) => match left.cmp(right) {
                Ordering::Equal => self.clone(),
                Ordering::Less => Self::Many(vec![left.clone(), right.clone()]),
                Ordering::Greater => Self::Many(vec![right.clone(), left.clone()]),
            },
            (Self::One(origin), Self::Many(origins)) | (Self::Many(origins), Self::One(origin)) => {
                let Err(position) = origins.binary_search(origin) else {
                    return Self::Many(origins.clone());
                };
                let mut merged = Vec::with_capacity(origins.len() + 1);
                merged.extend_from_slice(&origins[..position]);
                merged.push(origin.clone());
                merged.extend_from_slice(&origins[position..]);
                Self::Many(merged)
            }
            (Self::Many(left), Self::Many(right)) => {
                Self::merge_sorted(left.iter(), right.iter(), Origin::clone)
            }
        }
    }

    fn merge_sorted<Element: Ord>(
        left: impl ExactSizeIterator<Item = Element>,
        right: impl ExactSizeIterator<Item = Element>,
        materialize: impl Fn(Element) -> Origin,
    ) -> Self {
        let mut merged = Vec::with_capacity(left.len() + right.len());
        let mut left = left.peekable();
        let mut right = right.peekable();
        while let (Some(first), Some(second)) = (left.peek(), right.peek()) {
            let next = match first.cmp(second) {
                Ordering::Less => left.next(),
                Ordering::Greater => right.next(),
                Ordering::Equal => {
                    right.next();
                    left.next()
                }
            };
            merged.push(materialize(next.expect("both origin sets have a head")));
        }
        merged.extend(left.chain(right).map(materialize));
        Self::Many(merged)
    }

    fn from_sorted_unique(mut origins: Vec<Origin>) -> Self {
        match origins.len() {
            0 => Self::Empty,
            1 => Self::One(origins.pop().expect("len == 1")),
            _ => Self::Many(origins),
        }
    }
}

impl PartialEq for OriginSet {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for OriginSet {}

impl PartialOrd for OriginSet {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OriginSet {
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl From<Origin> for OriginSet {
    fn from(origin: Origin) -> Self {
        Self::One(origin)
    }
}

impl<const N: usize> From<[Origin; N]> for OriginSet {
    fn from(values: [Origin; N]) -> Self {
        let mut iter = values.into_iter();
        let Some(first) = iter.next() else {
            return Self::Empty;
        };
        let Some(second) = iter.next() else {
            return Self::One(first);
        };
        let mut origins = Vec::with_capacity(N);
        origins.push(first);
        origins.push(second);
        origins.extend(iter);
        if origins.windows(2).any(|pair| pair[0] >= pair[1]) {
            origins.sort_unstable();
            origins.dedup();
        }
        Self::from_sorted_unique(origins)
    }
}

impl FromIterator<Origin> for OriginSet {
    fn from_iter<T: IntoIterator<Item = Origin>>(iter: T) -> Self {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            return Self::Empty;
        };
        let Some(second) = iter.next() else {
            return Self::One(first);
        };
        let (lower, _) = iter.size_hint();
        let mut origins = Vec::with_capacity(lower.saturating_add(2));
        origins.push(first);
        origins.push(second);
        origins.extend(iter);
        if origins.windows(2).any(|pair| pair[0] >= pair[1]) {
            origins.sort_unstable();
            origins.dedup();
        }
        Self::from_sorted_unique(origins)
    }
}

impl Extend<Origin> for OriginSet {
    fn extend<T: IntoIterator<Item = Origin>>(&mut self, iter: T) {
        let mut iter = iter.into_iter();
        let Some(first) = iter.next() else {
            return;
        };
        let Some(second) = iter.next() else {
            self.insert(first);
            return;
        };
        let (lower, _) = iter.size_hint();
        let mut origins = match std::mem::take(self) {
            Self::Empty => Vec::with_capacity(lower.saturating_add(2)),
            Self::One(existing) => {
                let mut vec = Vec::with_capacity(lower.saturating_add(3));
                vec.push(existing);
                vec
            }
            Self::Many(mut vec) => {
                vec.reserve(lower.saturating_add(2));
                vec
            }
        };
        origins.push(first);
        origins.push(second);
        origins.extend(iter);
        if origins.windows(2).any(|pair| pair[0] >= pair[1]) {
            origins.sort_unstable();
            origins.dedup();
        }
        *self = Self::from_sorted_unique(origins);
    }
}

pub(crate) enum IntoIter {
    Empty,
    One(Option<Origin>),
    Many(std::vec::IntoIter<Origin>),
}

impl Iterator for IntoIter {
    type Item = Origin;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Empty => None,
            Self::One(slot) => slot.take(),
            Self::Many(iter) => iter.next(),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Empty => (0, Some(0)),
            Self::One(slot) => {
                let len = usize::from(slot.is_some());
                (len, Some(len))
            }
            Self::Many(iter) => iter.size_hint(),
        }
    }
}

impl IntoIterator for OriginSet {
    type Item = Origin;
    type IntoIter = IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        match self {
            Self::Empty => IntoIter::Empty,
            Self::One(origin) => IntoIter::One(Some(origin)),
            Self::Many(origins) => IntoIter::Many(origins.into_iter()),
        }
    }
}

impl<'a> IntoIterator for &'a OriginSet {
    type Item = &'a Origin;
    type IntoIter = std::slice::Iter<'a, Origin>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::OriginSet;
    use crate::descriptors::dataflow::engine::Origin;
    use crate::descriptors::dataflow::{DescriptorLocation, PlaceId};
    use std::collections::BTreeSet;

    fn origin(place: u64) -> Origin {
        Origin::Storage(DescriptorLocation::whole(PlaceId::new(place).unwrap()))
    }

    #[test]
    fn owned_and_shared_unions_preserve_every_distinct_origin() {
        for (left_keys, right_keys) in [
            (&[][..], &[2, 4][..]),
            (&[4], &[4]),
            (&[2], &[4]),
            (&[2, 4], &[3]),
            (&[1, 3, 5, 7, 9], &[2, 4, 6, 8]),
            (&[1, 3, 5, 7, 9], &[3, 5, 6, 8, 10, 12]),
            (&[1, 2, 3], &[1, 2, 3]),
        ] {
            let left: OriginSet = left_keys.iter().copied().map(origin).collect();
            let right: OriginSet = right_keys.iter().copied().map(origin).collect();
            let expected: BTreeSet<_> = left_keys
                .iter()
                .chain(right_keys)
                .copied()
                .map(origin)
                .collect();
            assert!(left.union_with(&right).iter().eq(expected.iter()));
            assert!(right.union_with(&left).iter().eq(expected.iter()));
            assert!(
                left.clone()
                    .into_union(right.clone())
                    .iter()
                    .eq(expected.iter())
            );
            assert!(right.into_union(left).iter().eq(expected.iter()));
        }
    }

    #[test]
    fn origin_set_matches_btree_set_for_insert_union_subset_pop_and_ordering() {
        let mut set = OriginSet::new();
        assert!(set.is_empty());
        assert_eq!(OriginSet::new().into_first(), None);

        assert!(set.insert(origin(3)));
        assert!(!set.insert(origin(3)));
        assert!(matches!(set, OriginSet::One(_)));
        assert_eq!(set.len(), 1);
        assert_eq!(set.first(), Some(&origin(3)));

        assert!(set.insert(origin(1)));
        assert!(set.insert(origin(2)));
        assert!(!set.insert(origin(2)));
        assert_eq!(set.as_slice(), &[origin(1), origin(2), origin(3)]);

        let other = OriginSet::from([origin(2), origin(4), origin(2)]);
        assert_eq!(other.as_slice(), &[origin(2), origin(4)]);
        assert!(!other.is_subset(&set));
        assert!(OriginSet::from([origin(1), origin(3)]).is_subset(&set));
        assert!(OriginSet::singleton(origin(2)).is_subset(&set));
        assert!(OriginSet::new().is_subset(&set));

        let merged = set.union_with(&other);
        assert_eq!(
            merged.as_slice(),
            &[origin(1), origin(2), origin(3), origin(4)]
        );

        // Ordering matches lexicographical BTreeSet ordering even across variants.
        let one_high = OriginSet::singleton(origin(5));
        let many_low = OriginSet::from([origin(1), origin(9)]);
        assert_eq!(
            one_high.cmp(&many_low),
            BTreeSet::from([origin(5)]).cmp(&BTreeSet::from([origin(1), origin(9)]))
        );

        assert_eq!(
            OriginSet::singleton(origin(5)).into_first(),
            Some(origin(5))
        );
        assert_eq!(set.into_first(), Some(origin(1)));
    }
}
