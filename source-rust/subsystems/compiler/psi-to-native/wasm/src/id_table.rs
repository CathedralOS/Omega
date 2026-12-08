//! Flat sorted table keyed by Omega semantic IDs (`Vec<(K, V)>`).
//!
//! Avoids heap-node `BTreeMap`/`HashMap` overhead on small/dense IDs while preserving
//! deterministic `Ord`-sorted lookup and bounded memory even for sparse test IDs.

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FlatIdMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for FlatIdMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K: Copy + Ord, V> FlatIdMap<K, V> {
    pub(crate) fn new() -> Self {
        Self::default()
    }

    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self.entries.binary_search_by_key(&key, |(k, _)| *k) {
            Ok(idx) => Some(std::mem::replace(&mut self.entries[idx].1, value)),
            Err(idx) => {
                self.entries.insert(idx, (key, value));
                None
            }
        }
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        self.entries
            .binary_search_by_key(key, |(k, _)| *k)
            .ok()
            .map(|idx| &self.entries[idx].1)
    }

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.entries.binary_search_by_key(key, |(k, _)| *k).is_ok()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &(K, V)> {
        self.entries.iter()
    }

    pub(crate) fn or_insert(&mut self, key: K, default: V) -> &mut V {
        match self.entries.binary_search_by_key(&key, |(k, _)| *k) {
            Ok(idx) => &mut self.entries[idx].1,
            Err(idx) => {
                self.entries.insert(idx, (key, default));
                &mut self.entries[idx].1
            }
        }
    }
}

impl<K: Copy + Ord, V> std::ops::Index<&K> for FlatIdMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("FlatIdMap missing key")
    }
}

impl<K: Copy + Ord, V> FromIterator<(K, V)> for FlatIdMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        let mut map = Self::new();
        for (k, v) in iter {
            map.insert(k, v);
        }
        map
    }
}
