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

/// General flat sorted-vector map for owned keys (`String`, composite tuples).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for FlatMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K, V> FlatMap<K, V> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

impl<K: Ord, V> FlatMap<K, V> {
    pub fn get<Q: Ord + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        self.entries
            .binary_search_by(|(existing, _)| existing.borrow().cmp(key))
            .ok()
            .map(|idx| &self.entries[idx].1)
    }

    pub fn contains_key<Q: Ord + ?Sized>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.entries
            .binary_search_by(|(existing, _)| existing.borrow().cmp(key))
            .is_ok()
    }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        match self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(idx) => Some(std::mem::replace(&mut self.entries[idx].1, value)),
            Err(idx) => {
                self.entries.insert(idx, (key, value));
                None
            }
        }
    }

    pub fn or_insert_with(&mut self, key: K, init: impl FnOnce() -> V) -> &mut V {
        match self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(idx) => &mut self.entries[idx].1,
            Err(idx) => {
                self.entries.insert(idx, (key, init()));
                &mut self.entries[idx].1
            }
        }
    }
}

impl<K: Ord, V> std::ops::Index<&K> for FlatMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("FlatMap missing key")
    }
}

impl<K, V> IntoIterator for FlatMap<K, V> {
    type Item = (K, V);
    type IntoIter = std::vec::IntoIter<(K, V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.entries.into_iter()
    }
}

impl<'a, K, V> IntoIterator for &'a FlatMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        fn split<K, V>(entry: &(K, V)) -> (&K, &V) {
            (&entry.0, &entry.1)
        }
        self.entries.iter().map(split)
    }
}

/// Flat sorted-vector set for owned ordered keys.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatSet<K> {
    items: Vec<K>,
}

impl<K> Default for FlatSet<K> {
    fn default() -> Self {
        Self { items: Vec::new() }
    }
}

impl<K> FlatSet<K> {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn len(&self) -> usize {
        self.items.len()
    }
}

impl<K: Ord> FlatSet<K> {
    pub fn contains<Q: Ord + ?Sized>(&self, value: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.items
            .binary_search_by(|existing| existing.borrow().cmp(value))
            .is_ok()
    }

    pub fn insert(&mut self, value: K) -> bool {
        match self.items.binary_search(&value) {
            Ok(_) => false,
            Err(idx) => {
                self.items.insert(idx, value);
                true
            }
        }
    }
}

impl<K> IntoIterator for FlatSet<K> {
    type Item = K;
    type IntoIter = std::vec::IntoIter<K>;

    fn into_iter(self) -> Self::IntoIter {
        self.items.into_iter()
    }
}

impl<'a, K> IntoIterator for &'a FlatSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.items.iter()
    }
}
