//! Canonical finite sets over ordered caller-owned identities.
//!
//! Backed by a sorted, deduplicated contiguous `Vec<Id>` so empty sets perform
//! zero heap allocation, unions and subset checks run as O(n + m) linear
//! merges, and equality reduces to a flat slice comparison.

use std::cmp::Ordering;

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

    pub fn from_normalized_identities(identities: impl IntoIterator<Item = Id>) -> Self {
        let mut items: Vec<Id> = identities.into_iter().collect();
        if items.len() > 1 {
            items.sort_unstable();
            items.dedup();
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
        let mut merged = Vec::with_capacity(self.0.len() + other.0.len());
        let (mut left_index, mut right_index) = (0usize, 0usize);
        while left_index < self.0.len() && right_index < other.0.len() {
            let left = self.0[left_index];
            let right = other.0[right_index];
            match left.cmp(&right) {
                Ordering::Less => {
                    merged.push(left);
                    left_index += 1;
                }
                Ordering::Greater => {
                    merged.push(right);
                    right_index += 1;
                }
                Ordering::Equal => {
                    merged.push(left);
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
        if required.0.len() > self.0.len() {
            return false;
        }
        let mut superset_index = 0usize;
        for &needed in &required.0 {
            while superset_index < self.0.len() && self.0[superset_index] < needed {
                superset_index += 1;
            }
            if superset_index == self.0.len() || self.0[superset_index] != needed {
                return false;
            }
            superset_index += 1;
        }
        true
    }

    #[inline]
    pub fn identities(&self) -> impl Iterator<Item = Id> + '_ {
        self.0.iter().copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_vec_normalized_set_preserves_order_union_and_subset() {
        let a = NormalizedIdentitySet::from_normalized_identities([9u32, 3, 9, 1, 5]);
        let b = NormalizedIdentitySet::from_normalized_identities([7u32, 3, 11, 5]);
        assert_eq!(a.identities().collect::<Vec<_>>(), vec![1, 3, 5, 9]);
        let u = a.union(&b);
        assert_eq!(u.identities().collect::<Vec<_>>(), vec![1, 3, 5, 7, 9, 11]);
        assert!(u.contains(&a));
        assert!(u.contains(&b));
        assert!(!a.contains(&b));
        assert!(a.contains(&NormalizedIdentitySet::none()));
        assert_eq!(a.union(&NormalizedIdentitySet::none()), a);
        assert_eq!(NormalizedIdentitySet::none().union(&b), b);
    }
}
