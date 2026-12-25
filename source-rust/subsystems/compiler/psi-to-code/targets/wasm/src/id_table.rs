// Implements flat sorted-vector maps and sets (`FlatIdMap`, `FlatMap`, `FlatSet`) keyed by Omega semantic IDs and owned `Ord` keys.

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct FlatIdMap<K, V> {
    entries: Vec<(K, V)>, // Strictly ascending by `K`; no duplicate keys.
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

    // Most compiler ID tables are populated in ascending ID order; checking the tail first
    // turns sequential inserts into O(1) pushes without a binary search or element shift.
    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        if let Some((last_key, last_value)) = self.entries.last_mut() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.entries.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.entries.push((key, value));
            return None;
        }
        match self
            .entries
            .binary_search_by_key(&key, |(entry_key, _)| *entry_key)
        {
            Ok(entry_index) => Some(std::mem::replace(&mut self.entries[entry_index].1, value)),
            Err(entry_index) => {
                self.entries.insert(entry_index, (key, value));
                None
            }
        }
    }

    pub(crate) fn get(&self, key: &K) -> Option<&V> {
        self.entries
            .binary_search_by_key(key, |(entry_key, _)| *entry_key)
            .ok()
            .map(|entry_index| &self.entries[entry_index].1)
    }

    pub(crate) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.entries
            .binary_search_by_key(key, |(entry_key, _)| *entry_key)
            .ok()
            .map(|entry_index| &mut self.entries[entry_index].1)
    }

    pub(crate) fn contains_key(&self, key: &K) -> bool {
        self.entries
            .binary_search_by_key(key, |(entry_key, _)| *entry_key)
            .is_ok()
    }

    pub(crate) fn iter(&self) -> impl Iterator<Item = &(K, V)> {
        self.entries.iter()
    }

    pub(crate) fn or_insert(&mut self, key: K, default: V) -> &mut V {
        if let Some((last_key, _)) = self.entries.last() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.entries.push((key, default));
                    let last_index = self.entries.len() - 1;
                    return &mut self.entries[last_index].1;
                }
                std::cmp::Ordering::Equal => {
                    let last_index = self.entries.len() - 1;
                    return &mut self.entries[last_index].1;
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.entries.push((key, default));
            return &mut self.entries[0].1;
        }
        match self
            .entries
            .binary_search_by_key(&key, |(entry_key, _)| *entry_key)
        {
            Ok(entry_index) => &mut self.entries[entry_index].1,
            Err(entry_index) => {
                self.entries.insert(entry_index, (key, default));
                &mut self.entries[entry_index].1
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
        let mut entries: Vec<(K, V)> = iter.into_iter().collect();
        if entries.len() <= 1 {
            return Self { entries };
        }
        let strictly_ascending = entries.windows(2).all(|pair| pair[0].0 < pair[1].0);
        if strictly_ascending {
            return Self { entries };
        }
        // Stable sort preserves arrival order among equal keys so coalescing
        // keeps the last inserted value, matching `insert` semantics in O(N log N).
        entries.sort_by_key(|(key, _)| *key);
        let mut write_index = 0usize;
        for read_index in 0..entries.len() {
            if write_index > 0 && entries[write_index - 1].0 == entries[read_index].0 {
                entries.swap(write_index - 1, read_index);
            } else {
                if write_index != read_index {
                    entries.swap(write_index, read_index);
                }
                write_index += 1;
            }
        }
        entries.truncate(write_index);
        Self { entries }
    }
}

/// General flat sorted-vector map for owned keys (`String`, composite tuples).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlatMap<K, V> {
    entries: Vec<(K, V)>, // Strictly ascending by `K`; no duplicate keys.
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
            .map(|entry_index| &self.entries[entry_index].1)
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
        if let Some((last_key, last_value)) = self.entries.last_mut() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.entries.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.entries.push((key, value));
            return None;
        }
        match self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(entry_index) => Some(std::mem::replace(&mut self.entries[entry_index].1, value)),
            Err(entry_index) => {
                self.entries.insert(entry_index, (key, value));
                None
            }
        }
    }

    pub fn or_insert_with(&mut self, key: K, init: impl FnOnce() -> V) -> &mut V {
        if let Some((last_key, _)) = self.entries.last() {
            match key.cmp(last_key) {
                std::cmp::Ordering::Greater => {
                    self.entries.push((key, init()));
                    let last_index = self.entries.len() - 1;
                    return &mut self.entries[last_index].1;
                }
                std::cmp::Ordering::Equal => {
                    let last_index = self.entries.len() - 1;
                    return &mut self.entries[last_index].1;
                }
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.entries.push((key, init()));
            return &mut self.entries[0].1;
        }
        match self
            .entries
            .binary_search_by(|(existing, _)| existing.cmp(&key))
        {
            Ok(entry_index) => &mut self.entries[entry_index].1,
            Err(entry_index) => {
                self.entries.insert(entry_index, (key, init()));
                &mut self.entries[entry_index].1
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
    items: Vec<K>, // Strictly ascending; no duplicates.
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
        if let Some(last_item) = self.items.last() {
            match value.cmp(last_item) {
                std::cmp::Ordering::Greater => {
                    self.items.push(value);
                    return true;
                }
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Less => {}
            }
        } else {
            self.items.push(value);
            return true;
        }
        match self.items.binary_search(&value) {
            Ok(_) => false,
            Err(item_index) => {
                self.items.insert(item_index, value);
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

#[cfg(test)]
mod tests {
    use super::{FlatIdMap, FlatMap, FlatSet};

    #[test]
    fn flat_id_map_ascending_and_from_iter_last_wins() {
        let mut map = FlatIdMap::new();
        assert_eq!(map.insert(1u32, "a"), None);
        assert_eq!(map.insert(3u32, "c"), None);
        assert_eq!(map.insert(2u32, "b"), None);
        assert_eq!(map.insert(3u32, "c2"), Some("c"));
        assert_eq!(*map.or_insert(4u32, "d"), "d");
        assert_eq!(*map.or_insert(4u32, "ignored"), "d");
        assert_eq!(map.get(&1), Some(&"a"));
        assert_eq!(map.get(&2), Some(&"b"));
        assert_eq!(map.get(&3), Some(&"c2"));
        assert_eq!(map.get(&4), Some(&"d"));

        let built: FlatIdMap<u32, &str> = [(3, "old3"), (1, "one"), (3, "new3"), (2, "two")]
            .into_iter()
            .collect();
        let collected: Vec<(u32, &str)> = built.iter().copied().collect();
        assert_eq!(collected, vec![(1, "one"), (2, "two"), (3, "new3")]);
    }

    #[test]
    fn flat_map_and_set_ascending_tail_and_out_of_order() {
        let mut map = FlatMap::new();
        assert_eq!(map.insert("a".to_string(), 1u32), None);
        assert_eq!(map.insert("c".to_string(), 3u32), None);
        assert_eq!(map.insert("b".to_string(), 2u32), None);
        assert_eq!(map.insert("c".to_string(), 30u32), Some(3u32));
        assert_eq!(*map.or_insert_with("d".to_string(), || 4u32), 4u32);
        assert_eq!(*map.or_insert_with("d".to_string(), || 99u32), 4u32);
        assert_eq!(map.get("a"), Some(&1u32));
        assert_eq!(map.get("b"), Some(&2u32));
        assert_eq!(map.get("c"), Some(&30u32));
        assert_eq!(map.get("d"), Some(&4u32));

        let mut set = FlatSet::new();
        assert!(set.insert("a".to_string()));
        assert!(set.insert("c".to_string()));
        assert!(!set.insert("c".to_string()));
        assert!(set.insert("b".to_string()));
        assert!(!set.insert("b".to_string()));
        assert_eq!(set.len(), 3);
    }
}
