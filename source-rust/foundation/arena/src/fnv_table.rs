//! Flat open-addressed FNV-1a lookup tables over dense entry arrays.
//!
//! Each table stores live key-value pairs contiguously in `entries: Vec<...>`
//! and indexes them with a power-of-two `buckets: Vec<u32>` where `0` marks an
//! empty slot and `entry_index + 1` points into `entries`. This eliminates
//! `HashMap` SipHash / SwissTable overhead, preserves deterministic insertion
//! order, and avoids heap-allocating `String` keys when names are already
//! borrowed from a frozen syntax arena.

const FNV1A_64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01b3;
const MIN_BUCKET_CAPACITY: usize = 16;

/// Mixes one `u32` (little-endian) into a running 64-bit FNV-1a state.
#[inline]
pub const fn fnv1a_mix_u32(mut hash: u64, value: u32) -> u64 {
    let bytes = value.to_le_bytes();
    hash ^= bytes[0] as u64;
    hash = hash.wrapping_mul(FNV1A_64_PRIME);
    hash ^= bytes[1] as u64;
    hash = hash.wrapping_mul(FNV1A_64_PRIME);
    hash ^= bytes[2] as u64;
    hash = hash.wrapping_mul(FNV1A_64_PRIME);
    hash ^= bytes[3] as u64;
    hash.wrapping_mul(FNV1A_64_PRIME)
}

/// Mixes one `u64` (little-endian) into a running 64-bit FNV-1a state.
#[inline]
pub const fn fnv1a_mix_u64(hash: u64, value: u64) -> u64 {
    let low = value as u32;
    let high = (value >> 32) as u32;
    fnv1a_mix_u32(fnv1a_mix_u32(hash, low), high)
}

/// Mixes a byte slice into a running 64-bit FNV-1a state.
#[inline]
pub fn fnv1a_mix_bytes(mut hash: u64, bytes: &[u8]) -> u64 {
    for &byte in bytes {
        hash ^= byte as u64;
        hash = hash.wrapping_mul(FNV1A_64_PRIME);
    }
    hash
}

/// Computes the 64-bit FNV-1a hash of a byte slice.
#[inline]
pub fn fnv1a_hash_bytes(bytes: &[u8]) -> u64 {
    fnv1a_mix_bytes(FNV1A_64_OFFSET_BASIS, bytes)
}

/// Computes the 64-bit FNV-1a hash of a scoped UTF-8 string `(scope, text)`.
#[inline]
pub fn fnv1a_hash_scoped_str(scope: u32, text: &str) -> u64 {
    fnv1a_mix_bytes(fnv1a_mix_u32(FNV1A_64_OFFSET_BASIS, scope), text.as_bytes())
}

/// Copyable dense key hashed directly with 64-bit FNV-1a.
pub trait FnvKey: Copy + Eq {
    fn fnv1a_hash(self) -> u64;
}

impl FnvKey for u32 {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        fnv1a_mix_u32(FNV1A_64_OFFSET_BASIS, self)
    }
}

impl FnvKey for u64 {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        fnv1a_mix_u64(FNV1A_64_OFFSET_BASIS, self)
    }
}

impl FnvKey for usize {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        fnv1a_mix_u64(FNV1A_64_OFFSET_BASIS, self as u64)
    }
}

impl FnvKey for (u32, u32) {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        fnv1a_mix_u32(fnv1a_mix_u32(FNV1A_64_OFFSET_BASIS, self.0), self.1)
    }
}

impl FnvKey for (u32, u64) {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        fnv1a_mix_u64(fnv1a_mix_u32(FNV1A_64_OFFSET_BASIS, self.0), self.1)
    }
}

impl FnvKey for (u64, u64) {
    #[inline]
    fn fnv1a_hash(self) -> u64 {
        fnv1a_mix_u64(fnv1a_mix_u64(FNV1A_64_OFFSET_BASIS, self.0), self.1)
    }
}

/// Flat open-addressed FNV-1a map from dense copyable keys to values.
#[derive(Debug, Clone)]
pub struct FlatFnvMap<K: FnvKey, V> {
    entries: Vec<(K, V)>,
    /// Power-of-two probe table storing `entry_index + 1`, or `0` for empty.
    buckets: Vec<u32>,
}

impl<K: FnvKey, V> Default for FlatFnvMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<K: FnvKey, V> FlatFnvMap<K, V> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        if capacity == 0 {
            return Self::new();
        }
        let bucket_count = capacity
            .saturating_mul(2)
            .next_power_of_two()
            .max(MIN_BUCKET_CAPACITY);
        Self {
            entries: Vec::with_capacity(capacity),
            buckets: vec![0u32; bucket_count],
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn as_entries(&self) -> &[(K, V)] {
        &self.entries
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, (K, V)> {
        self.entries.iter()
    }

    #[inline]
    pub fn values(&self) -> impl Iterator<Item = &V> + '_ {
        self.entries.iter().map(|(_, value)| value)
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.entries.is_empty() {
            return;
        }
        self.entries.clear();
        self.buckets.fill(0);
    }

    #[inline]
    fn find_entry_index(&self, key: K) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (key.fnv1a_hash() as usize) & mask;
        loop {
            let encoded = self.buckets[slot];
            if encoded == 0 {
                return None;
            }
            let entry_index = (encoded - 1) as usize;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub fn contains_key(&self, key: K) -> bool {
        self.find_entry_index(key).is_some()
    }

    #[inline]
    pub fn get(&self, key: K) -> Option<&V> {
        let entry_index = self.find_entry_index(key)?;
        Some(&self.entries[entry_index].1)
    }

    #[inline]
    pub fn get_mut(&mut self, key: K) -> Option<&mut V> {
        let entry_index = self.find_entry_index(key)?;
        Some(&mut self.entries[entry_index].1)
    }

    fn grow(&mut self) {
        let new_bucket_count = if self.buckets.is_empty() {
            MIN_BUCKET_CAPACITY
        } else {
            self.buckets
                .len()
                .checked_mul(2)
                .expect("flat FNV table bucket capacity overflow")
        };
        let mut new_buckets = vec![0u32; new_bucket_count];
        let mask = new_bucket_count - 1;
        for (entry_index, (key, _)) in self.entries.iter().enumerate() {
            let encoded = u32::try_from(entry_index + 1)
                .expect("flat FNV table entry count exceeds u32::MAX");
            let mut slot = (key.fnv1a_hash() as usize) & mask;
            while new_buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = encoded;
        }
        self.buckets = new_buckets;
    }

    /// Inserts or replaces the value for `key`, returning the previous value if present.
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (key.fnv1a_hash() as usize) & mask;
        loop {
            let encoded = self.buckets[slot];
            if encoded == 0 {
                let entry_index = self.entries.len();
                let next_encoded = u32::try_from(entry_index + 1)
                    .expect("flat FNV table entry count exceeds u32::MAX");
                self.entries.push((key, value));
                self.buckets[slot] = next_encoded;
                return None;
            }
            let entry_index = (encoded - 1) as usize;
            if self.entries[entry_index].0 == key {
                return Some(std::mem::replace(&mut self.entries[entry_index].1, value));
            }
            slot = (slot + 1) & mask;
        }
    }
}

/// Flat open-addressed FNV-1a map keyed by `(scope: u32, name: &'a str)`.
///
/// Lookups accept any `&str` lifetime with zero heap allocation.
#[derive(Debug, Clone)]
pub struct FlatStrFnvMap<'a, V> {
    entries: Vec<(u32, &'a str, V)>,
    /// Power-of-two probe table storing `entry_index + 1`, or `0` for empty.
    buckets: Vec<u32>,
}

impl<V> Default for FlatStrFnvMap<'_, V> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, V> FlatStrFnvMap<'a, V> {
    #[inline]
    pub const fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        if capacity == 0 {
            return Self::new();
        }
        let bucket_count = capacity
            .saturating_mul(2)
            .next_power_of_two()
            .max(MIN_BUCKET_CAPACITY);
        Self {
            entries: Vec::with_capacity(capacity),
            buckets: vec![0u32; bucket_count],
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    pub fn as_entries(&self) -> &[(u32, &'a str, V)] {
        &self.entries
    }

    #[inline]
    pub fn iter(&self) -> std::slice::Iter<'_, (u32, &'a str, V)> {
        self.entries.iter()
    }

    #[inline]
    pub fn clear(&mut self) {
        if self.entries.is_empty() {
            return;
        }
        self.entries.clear();
        self.buckets.fill(0);
    }

    #[inline]
    fn find_entry_index(&self, scope: u32, name: &str) -> Option<usize> {
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (fnv1a_hash_scoped_str(scope, name) as usize) & mask;
        loop {
            let encoded = self.buckets[slot];
            if encoded == 0 {
                return None;
            }
            let entry_index = (encoded - 1) as usize;
            let (entry_scope, entry_name, _) = &self.entries[entry_index];
            if *entry_scope == scope && *entry_name == name {
                return Some(entry_index);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub fn contains_key(&self, scope: u32, name: &str) -> bool {
        self.find_entry_index(scope, name).is_some()
    }

    #[inline]
    pub fn get(&self, scope: u32, name: &str) -> Option<&V> {
        let entry_index = self.find_entry_index(scope, name)?;
        Some(&self.entries[entry_index].2)
    }

    #[inline]
    pub fn get_mut(&mut self, scope: u32, name: &str) -> Option<&mut V> {
        let entry_index = self.find_entry_index(scope, name)?;
        Some(&mut self.entries[entry_index].2)
    }

    fn grow(&mut self) {
        let new_bucket_count = if self.buckets.is_empty() {
            MIN_BUCKET_CAPACITY
        } else {
            self.buckets
                .len()
                .checked_mul(2)
                .expect("flat string FNV table bucket capacity overflow")
        };
        let mut new_buckets = vec![0u32; new_bucket_count];
        let mask = new_bucket_count - 1;
        for (entry_index, (scope, name, _)) in self.entries.iter().enumerate() {
            let encoded = u32::try_from(entry_index + 1)
                .expect("flat string FNV table entry count exceeds u32::MAX");
            let mut slot = (fnv1a_hash_scoped_str(*scope, name) as usize) & mask;
            while new_buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = encoded;
        }
        self.buckets = new_buckets;
    }

    /// Inserts or replaces the value for `(scope, name)`, returning the previous value if present.
    pub fn insert(&mut self, scope: u32, name: &'a str, value: V) -> Option<V> {
        if self.buckets.is_empty() || (self.entries.len() + 1) * 2 > self.buckets.len() {
            self.grow();
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (fnv1a_hash_scoped_str(scope, name) as usize) & mask;
        loop {
            let encoded = self.buckets[slot];
            if encoded == 0 {
                let entry_index = self.entries.len();
                let next_encoded = u32::try_from(entry_index + 1)
                    .expect("flat string FNV table entry count exceeds u32::MAX");
                self.entries.push((scope, name, value));
                self.buckets[slot] = next_encoded;
                return None;
            }
            let entry_index = (encoded - 1) as usize;
            if self.entries[entry_index].0 == scope && self.entries[entry_index].1 == name {
                return Some(std::mem::replace(&mut self.entries[entry_index].2, value));
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flat_fnv_map_inserts_updates_grows_and_clears() {
        let mut map = FlatFnvMap::<(u32, u32), u64>::new();
        assert!(map.is_empty());
        assert_eq!(map.get((1, 2)), None);

        for index in 0..200u32 {
            assert_eq!(map.insert((index, index * 3), u64::from(index) + 10), None);
        }
        assert_eq!(map.len(), 200);
        for index in 0..200u32 {
            assert_eq!(map.get((index, index * 3)), Some(&(u64::from(index) + 10)));
            assert!(map.contains_key((index, index * 3)));
        }
        assert_eq!(map.get((999, 0)), None);

        assert_eq!(map.insert((42, 126), 9999), Some(52));
        assert_eq!(map.get((42, 126)), Some(&9999));
        assert_eq!(map.len(), 200);

        if let Some(slot) = map.get_mut((7, 21)) {
            *slot = 777;
        }
        assert_eq!(map.get((7, 21)), Some(&777));

        map.clear();
        assert!(map.is_empty());
        assert_eq!(map.get((42, 126)), None);
        assert_eq!(map.insert((42, 126), 123), None);
        assert_eq!(map.get((42, 126)), Some(&123));
    }

    #[test]
    fn flat_str_fnv_map_separates_scopes_and_borrows_lookups() {
        let mut map = FlatStrFnvMap::<u32>::with_capacity(8);
        assert_eq!(map.insert(1, "alpha", 10), None);
        assert_eq!(map.insert(2, "alpha", 20), None);
        assert_eq!(map.insert(1, "beta", 30), None);

        let transient = String::from("alpha");
        assert_eq!(map.get(1, transient.as_str()), Some(&10));
        assert_eq!(map.get(2, transient.as_str()), Some(&20));
        assert_eq!(map.get(3, transient.as_str()), None);
        assert_eq!(map.get(1, "beta"), Some(&30));

        assert_eq!(map.insert(1, "alpha", 11), Some(10));
        assert_eq!(map.get(1, "alpha"), Some(&11));
        assert_eq!(map.len(), 3);

        map.clear();
        assert!(map.is_empty());
        assert_eq!(map.get(1, "alpha"), None);
    }
}
