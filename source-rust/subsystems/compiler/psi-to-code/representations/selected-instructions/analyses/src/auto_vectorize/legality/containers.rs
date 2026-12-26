// Compact dense bitset (`VregSet`), flat vreg table (`VregTable`), and
// inline-16-to-open-addressed map (`SmallMap`) used during loop analysis.

use super::*;

/// Exclusive upper bound (`max(id) + 1`) for dense tables indexed by `VirtualRegisterId`.
pub(in crate::auto_vectorize) fn vreg_table_len(function: &SelectedFunction) -> usize {
    function
        .virtual_registers
        .iter()
        .map(|register| register.id.0 as usize + 1)
        .max()
        .unwrap_or(0)
}

/// First unused `SelectedBlockId` strictly above all existing blocks in `function`.
pub(in crate::auto_vectorize) fn next_block_id(
    function: &SelectedFunction,
) -> Result<u32, VectorizationError> {
    function
        .blocks
        .iter()
        .map(|block| block.id.0)
        .max()
        .map_or(Ok(0), |max_id| {
            max_id
                .checked_add(1)
                .ok_or(VectorizationError::MalformedLoop)
        })
}

/// First unused `VirtualRegisterId` strictly above all existing virtual registers in `function`.
pub(in crate::auto_vectorize) fn next_vreg_id(
    function: &SelectedFunction,
) -> Result<u32, VectorizationError> {
    function
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(Ok(0), |max_id| {
            max_id
                .checked_add(1)
                .ok_or(VectorizationError::MalformedLoop)
        })
}

/// Dense packed bitset indexed by `VirtualRegisterId`.
pub(in crate::auto_vectorize) struct VregSet {
    words: Vec<u64>, // 64 vregs per word; bits at `index >= len` are ignored.
    len: usize,      // Exclusive upper bound on valid `VirtualRegisterId` indices.
}

impl VregSet {
    pub(in crate::auto_vectorize) fn new(len: usize) -> Self {
        Self {
            words: vec![0; len.div_ceil(64)],
            len,
        }
    }
    pub(in crate::auto_vectorize) fn insert(&mut self, id: VirtualRegisterId) {
        let index = id.0 as usize;
        if index < self.len {
            self.words[index >> 6] |= 1u64 << (index & 63);
        }
    }
    pub(in crate::auto_vectorize) fn contains(&self, id: &VirtualRegisterId) -> bool {
        let index = id.0 as usize;
        index < self.len && ((self.words[index >> 6] >> (index & 63)) & 1) != 0
    }
}

/// Dense flat table indexed by `VirtualRegisterId`.
pub(in crate::auto_vectorize) struct VregTable<T>(Vec<Option<T>>);

impl<T: Copy> VregTable<T> {
    pub(in crate::auto_vectorize) fn new(len: usize) -> Self {
        Self(vec![None; len])
    }
    pub(in crate::auto_vectorize) fn insert(&mut self, id: VirtualRegisterId, value: T) {
        if let Some(slot) = self.0.get_mut(id.0 as usize) {
            *slot = Some(value);
        }
    }
    pub(in crate::auto_vectorize) fn get(&self, id: &VirtualRegisterId) -> Option<&T> {
        self.0.get(id.0 as usize).and_then(Option::as_ref)
    }
    pub(in crate::auto_vectorize) fn contains_key(&self, id: &VirtualRegisterId) -> bool {
        self.get(id).is_some()
    }
}

pub(in crate::auto_vectorize) struct SplitMixHasher(u64);

impl std::hash::Hasher for SplitMixHasher {
    fn finish(&self) -> u64 {
        let mut mixed = self.0;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(byte);
        }
    }

    fn write_u32(&mut self, value: u32) {
        self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ u64::from(value);
    }

    fn write_u64(&mut self, value: u64) {
        self.0 = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ value;
    }
}

#[inline]
pub(in crate::auto_vectorize) fn hash_small_map_key<K: std::hash::Hash>(key: &K) -> u64 {
    let mut hasher = SplitMixHasher(0x243f_6a88_85a3_08d3);
    key.hash(&mut hasher);
    std::hash::Hasher::finish(&hasher)
}

/// Inline-16-to-open-addressed associative table for non-dense keys.
pub(in crate::auto_vectorize) struct SmallMap<K, V> {
    pub(in crate::auto_vectorize) entries: arena::InlineProbeTable<(K, V)>,
}

impl<K: Eq + std::hash::Hash, V> SmallMap<K, V> {
    pub(in crate::auto_vectorize) fn new() -> Self {
        Self {
            entries: arena::InlineProbeTable::new(),
        }
    }

    pub(in crate::auto_vectorize) fn insert(&mut self, key: K, value: V) {
        let key_hash = hash_small_map_key(&key);
        if let Some((_, existing_value)) = self
            .entries
            .get_mut(key_hash, |(existing_key, _)| existing_key == &key)
        {
            *existing_value = value;
        } else {
            let _ = self.entries.push_unchecked(key_hash, (key, value));
        }
    }

    pub(in crate::auto_vectorize) fn get(&self, key: &K) -> Option<&V> {
        let key_hash = hash_small_map_key(key);
        self.entries
            .get(key_hash, |(existing_key, _)| existing_key == key)
            .map(|(_, value)| value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn vreg_set_tracks_word_boundaries_and_ignores_out_of_bounds() {
        let mut empty = VregSet::new(0);
        empty.insert(VirtualRegisterId(0));
        assert!(!empty.contains(&VirtualRegisterId(0)));

        let mut set = VregSet::new(130);
        for id in [0u32, 63, 64, 65, 127, 129, 130, u32::MAX] {
            set.insert(VirtualRegisterId(id));
        }
        assert!(set.contains(&VirtualRegisterId(0)));
        assert!(!set.contains(&VirtualRegisterId(1)));
        assert!(set.contains(&VirtualRegisterId(63)));
        assert!(set.contains(&VirtualRegisterId(64)));
        assert!(set.contains(&VirtualRegisterId(65)));
        assert!(!set.contains(&VirtualRegisterId(66)));
        assert!(set.contains(&VirtualRegisterId(127)));
        assert!(!set.contains(&VirtualRegisterId(128)));
        assert!(set.contains(&VirtualRegisterId(129)));
        assert!(!set.contains(&VirtualRegisterId(130)));
        assert!(!set.contains(&VirtualRegisterId(u32::MAX)));
    }
}
