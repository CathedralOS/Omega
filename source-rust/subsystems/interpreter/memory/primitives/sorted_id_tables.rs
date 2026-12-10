/*
    Flat sorted-slice tables for sparse dense-ID collections (`ClaimId`,
    `BoundaryMachineId`, `PlaceId`) in interpreter frames and boundary supplies.

    Most frames carry zero or a handful of live claims, boundary supplies, or
    block-binding places. Keeping rows in a sorted contiguous `Vec` avoids heap
    allocations for empty frames, keeps deterministic ascending key order, and
    avoids per-node `BTreeMap` / `BTreeSet` allocation overhead during frame
    clones and calls.
*/

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SortedIdMap<K, V> {
    rows: Vec<(K, V)>,
}

impl<K, V> Default for SortedIdMap<K, V> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}

impl<K: Ord, V> SortedIdMap<K, V> {
    pub(crate) const fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        let index = self.rows.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
        Some(&self.rows[index].1)
    }

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.rows.binary_search_by(|(k, _)| k.cmp(key)).is_ok()
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.rows.last().is_none_or(|(last, _)| *last < key) {
            self.rows.push((key, value));
            return None;
        }
        match self.rows.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(index) => Some(std::mem::replace(&mut self.rows[index].1, value)),
            Err(index) => {
                self.rows.insert(index, (key, value));
                None
            }
        }
    }

    pub(crate) fn or_insert(&mut self, key: K, value: V) -> &mut V {
        if self.rows.last().is_none_or(|(last, _)| *last < key) {
            self.rows.push((key, value));
            return &mut self.rows.last_mut().expect("pushed entry").1;
        }
        match self.rows.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(index) => &mut self.rows[index].1,
            Err(index) => {
                self.rows.insert(index, (key, value));
                &mut self.rows[index].1
            }
        }
    }

    pub(crate) fn remove(&mut self, key: &K) -> Option<V> {
        let index = self.rows.binary_search_by(|(k, _)| k.cmp(key)).ok()?;
        Some(self.rows.remove(index).1)
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.rows.retain_mut(|(k, v)| keep(k, v));
    }

    pub(crate) fn keys(&self) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> &K> {
        self.rows.iter().map(|(k, _)| k)
    }

    pub(crate) fn values(&self) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> &V> {
        self.rows.iter().map(|(_, v)| v)
    }

    pub(crate) fn iter(
        &self,
    ) -> std::iter::Map<std::slice::Iter<'_, (K, V)>, fn(&(K, V)) -> (&K, &V)> {
        self.rows.iter().map(|(k, v)| (k, v))
    }
}

impl<K: Ord, V> std::ops::Index<&K> for SortedIdMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("no entry found for key")
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for SortedIdMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut rows: Vec<(K, V)> = iter.into_iter().collect();
        if rows.len() > 1 && !rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            // Stable sort preserves insertion order among equal keys so we can
            // retain the last value for each key, matching repeated `insert`.
            rows.sort_by(|a, b| a.0.cmp(&b.0));
            let mut deduped: Vec<(K, V)> = Vec::with_capacity(rows.len());
            for (key, value) in rows {
                if let Some(last) = deduped.last_mut()
                    && last.0 == key
                {
                    last.1 = value;
                } else {
                    deduped.push((key, value));
                }
            }
            rows = deduped;
        }
        Self { rows }
    }
}

impl<K: Ord, V> Extend<(K, V)> for SortedIdMap<K, V> {
    fn extend<T: IntoIterator<Item = (K, V)>>(&mut self, iter: T) {
        for (key, value) in iter {
            self.insert(key, value);
        }
    }
}

impl<K, V> IntoIterator for SortedIdMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.into_iter()
    }
}

impl<'a, K, V> IntoIterator for &'a SortedIdMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter().map(|(k, v)| (k, v))
    }
}

impl<K: Ord, V, const N: usize> From<[(K, V); N]> for SortedIdMap<K, V> {
    fn from(items: [(K, V); N]) -> Self {
        items.into_iter().collect()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct SortedIdSet<K> {
    rows: Vec<K>,
}

impl<K> Default for SortedIdSet<K> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}

impl<K: Ord> SortedIdSet<K> {
    pub(crate) const fn new() -> Self {
        Self { rows: Vec::new() }
    }

    pub(crate) fn len(&self) -> usize {
        self.rows.len()
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub(crate) fn contains(&self, key: &K) -> bool {
        self.rows.binary_search(key).is_ok()
    }

    pub(crate) fn insert(&mut self, key: K) -> bool {
        if self.rows.last().is_none_or(|last| *last < key) {
            self.rows.push(key);
            return true;
        }
        match self.rows.binary_search(&key) {
            Ok(_) => false,
            Err(index) => {
                self.rows.insert(index, key);
                true
            }
        }
    }

    pub(crate) fn remove(&mut self, key: &K) -> bool {
        let Ok(index) = self.rows.binary_search(key) else {
            return false;
        };
        self.rows.remove(index);
        true
    }
}

impl<K: Ord> FromIterator<K> for SortedIdSet<K> {
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        let mut rows: Vec<K> = iter.into_iter().collect();
        if rows.len() > 1 {
            rows.sort_unstable();
            rows.dedup();
        }
        Self { rows }
    }
}

impl<'a, K> IntoIterator for &'a SortedIdSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::{SortedIdMap, SortedIdSet};

    #[test]
    fn sorted_id_map_preserves_order_and_overwrites() {
        let mut map = SortedIdMap::new();
        assert!(map.is_empty());
        assert_eq!(map.insert(3u32, "c"), None);
        assert_eq!(map.insert(1u32, "a"), None);
        assert_eq!(map.insert(2u32, "b"), None);
        assert_eq!(map.insert(2u32, "B"), Some("b"));
        assert_eq!(map.get(&2), Some(&"B"));
        assert_eq!(*map.or_insert(2, "ignored"), "B");
        assert_eq!(*map.or_insert(4, "d"), "d");
        let keys: Vec<_> = map.keys().copied().collect();
        assert_eq!(keys, vec![1, 2, 3, 4]);
        assert_eq!(map.remove(&2), Some("B"));
        assert!(!map.contains_key(&2));
        map.retain(|&k, _| k != 3);
        assert_eq!(map.len(), 2);
    }

    #[test]
    fn sorted_id_set_deduplicates_in_sorted_order() {
        let mut set: SortedIdSet<u32> = [5, 2, 5, 1].into_iter().collect();
        assert!(!set.insert(2));
        assert!(set.insert(3));
        assert!(set.contains(&3));
        let values: Vec<_> = (&set).into_iter().copied().collect();
        assert_eq!(values, vec![1, 2, 3, 5]);
    }
}
