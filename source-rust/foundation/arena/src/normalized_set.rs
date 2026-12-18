// Canonical finite sets over ordered caller-owned identities, stored as a
// sorted, deduplicated `Vec<Id>` so empty sets allocate nothing and unions or
// subset checks run as linear merges.

use std::cmp::Ordering;

// Always strictly ascending (sorted and deduplicated).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NormalizedIdentitySet<Id>(Vec<Id>);

impl<Id> Default for NormalizedIdentitySet<Id> {
    #[inline]
    fn default() -> Self {
        Self(Vec::new())
    }
}

impl<Id: Copy + Ord> NormalizedIdentitySet<Id> {
    #[inline]
    pub const fn none() -> Self {
        Self(Vec::new())
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    #[inline]
    pub fn as_slice(&self) -> &[Id] {
        &self.0
    }

    // Check both endpoints first to reject out-of-range queries and hit
    // boundary elements before binary-searching the interior.
    #[inline]
    pub fn contains_id(&self, identity: Id) -> bool {
        let Some(&first) = self.0.first() else {
            return false;
        };
        match first.cmp(&identity) {
            Ordering::Equal => return true,
            Ordering::Greater => return false,
            Ordering::Less => {}
        }
        let last_index = self.0.len() - 1;
        if last_index == 0 {
            return false;
        }
        match self.0[last_index].cmp(&identity) {
            Ordering::Equal => true,
            Ordering::Less => false,
            Ordering::Greater => {
                last_index > 1 && self.0[1..last_index].binary_search(&identity).is_ok()
            }
        }
    }

    // Scan once before sorting so already-ordered inputs skip `sort_unstable`.
    pub fn from_normalized_identities(identities: impl IntoIterator<Item = Id>) -> Self {
        let mut items: Vec<Id> = identities.into_iter().collect();
        if items.len() > 1 {
            let mut already_sorted = true;
            let mut has_duplicates = false;
            for pair in items.windows(2) {
                match pair[0].cmp(&pair[1]) {
                    Ordering::Less => {}
                    Ordering::Equal => has_duplicates = true,
                    Ordering::Greater => {
                        already_sorted = false;
                        break;
                    }
                }
            }
            if !already_sorted {
                items.sort_unstable();
                items.dedup();
            } else if has_duplicates {
                items.dedup();
            }
        }
        Self(items)
    }

    pub fn union(&self, other: &Self) -> Self {
        if self.0.is_empty() {
            return other.clone();
        }
        if other.0.is_empty() {
            return self.clone();
        }
        if self.0.len() == other.0.len() && self.0 == other.0 {
            return self.clone();
        }
        if self.0[self.0.len() - 1] < other.0[0] {
            let mut merged = Vec::with_capacity(self.0.len() + other.0.len());
            merged.extend_from_slice(&self.0);
            merged.extend_from_slice(&other.0);
            return Self(merged);
        }
        if other.0[other.0.len() - 1] < self.0[0] {
            let mut merged = Vec::with_capacity(self.0.len() + other.0.len());
            merged.extend_from_slice(&other.0);
            merged.extend_from_slice(&self.0);
            return Self(merged);
        }
        let mut merged = Vec::with_capacity(self.0.len() + other.0.len());
        let (mut left_index, mut right_index) = (0usize, 0usize);
        while left_index < self.0.len() && right_index < other.0.len() {
            let left_identity = self.0[left_index];
            let right_identity = other.0[right_index];
            match left_identity.cmp(&right_identity) {
                Ordering::Less => {
                    merged.push(left_identity);
                    left_index += 1;
                }
                Ordering::Greater => {
                    merged.push(right_identity);
                    right_index += 1;
                }
                Ordering::Equal => {
                    merged.push(left_identity);
                    left_index += 1;
                    right_index += 1;
                }
            }
        }
        if left_index < self.0.len() {
            merged.extend_from_slice(&self.0[left_index..]);
        }
        if right_index < other.0.len() {
            merged.extend_from_slice(&other.0[right_index..]);
        }
        Self(merged)
    }

    pub fn contains(&self, required: &Self) -> bool {
        if required.0.is_empty() {
            return true;
        }
        if required.0.len() > self.0.len() {
            return false;
        }
        if required.0.len() == self.0.len() {
            return self.0 == required.0;
        }
        if required.0[0] < self.0[0] || required.0[required.0.len() - 1] > self.0[self.0.len() - 1]
        {
            return false;
        }
        if required.0.len() == 1 {
            return self.contains_id(required.0[0]);
        }
        let mut superset_index = 0usize;
        let mut remaining_required = required.0.len();
        for &required_identity in &required.0 {
            if self.0.len() - superset_index < remaining_required {
                return false;
            }
            while superset_index < self.0.len() && self.0[superset_index] < required_identity {
                superset_index += 1;
            }
            if superset_index == self.0.len() || self.0[superset_index] != required_identity {
                return false;
            }
            superset_index += 1;
            remaining_required -= 1;
        }
        true
    }

    #[inline]
    pub fn identities(
        &self,
    ) -> impl DoubleEndedIterator<Item = Id> + ExactSizeIterator + std::iter::FusedIterator + '_
    {
        self.0.iter().copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_vec_normalized_set_preserves_order_union_and_subset() {
        let left_set = NormalizedIdentitySet::from_normalized_identities([9u32, 3, 9, 1, 5]);
        let right_set = NormalizedIdentitySet::from_normalized_identities([7u32, 3, 11, 5]);
        assert_eq!(left_set.identities().collect::<Vec<_>>(), vec![1, 3, 5, 9]);
        let union = left_set.union(&right_set);
        assert_eq!(
            union.identities().collect::<Vec<_>>(),
            vec![1, 3, 5, 7, 9, 11]
        );
        assert!(union.contains(&left_set));
        assert!(union.contains(&right_set));
        assert!(!left_set.contains(&right_set));
        assert!(left_set.contains(&NormalizedIdentitySet::none()));
        assert_eq!(left_set.union(&NormalizedIdentitySet::none()), left_set);
        assert_eq!(NormalizedIdentitySet::none().union(&right_set), right_set);
        // Equal-set, disjoint-range, singleton binary-search, and min/max bound fast paths.
        assert_eq!(left_set.union(&left_set), left_set);
        let low = NormalizedIdentitySet::from_normalized_identities([1u32, 2, 3]);
        let high = NormalizedIdentitySet::from_normalized_identities([10u32, 20, 30]);
        assert_eq!(
            low.union(&high).identities().collect::<Vec<_>>(),
            vec![1, 2, 3, 10, 20, 30]
        );
        assert_eq!(
            high.union(&low).identities().collect::<Vec<_>>(),
            vec![1, 2, 3, 10, 20, 30]
        );
        assert!(union.contains(&NormalizedIdentitySet::from_normalized_identities([5u32])));
        assert!(!union.contains(&NormalizedIdentitySet::from_normalized_identities([4u32])));
        assert!(!union.contains(&NormalizedIdentitySet::from_normalized_identities([0u32])));
        assert!(!union.contains(&NormalizedIdentitySet::from_normalized_identities([99u32])));
        assert_eq!(union.len(), 6);
        assert!(!union.is_empty());
        assert!(NormalizedIdentitySet::<u32>::none().is_empty());
        assert_eq!(union.as_slice(), &[1, 3, 5, 7, 9, 11]);
        assert!(union.contains_id(7));
        assert!(!union.contains_id(6));
        assert!(left_set.contains(&left_set));
        assert!(!left_set.contains(&right_set));
        assert_eq!(union.identities().len(), 6);
        assert_eq!(
            union.identities().rev().collect::<Vec<_>>(),
            vec![11, 9, 7, 5, 3, 1]
        );
    }
}
