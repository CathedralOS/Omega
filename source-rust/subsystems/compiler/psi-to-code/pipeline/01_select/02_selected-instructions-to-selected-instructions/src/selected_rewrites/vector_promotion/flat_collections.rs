// Defines the compact dense sets/maps (`VregSet`, `VregMap`, `InstSet`, `InstMap`,
// `FlatMap`, `FlatSet`) and `BlockCtx` symbolic state used during per-block vector promotion.

use super::*;

#[derive(Clone, Default)]
pub(super) struct VregSet {
    words: Vec<u64>,             // 64-bit membership bitset indexed by `vreg.0 >> 6`.
    ids: Vec<VirtualRegisterId>, // Insertion-ordered list for deterministic iteration.
}

impl VregSet {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn clear(&mut self) {
        for id in self.ids.drain(..) {
            let word_index = (id.0 as usize) >> 6;
            if let Some(word) = self.words.get_mut(word_index) {
                *word = 0;
            }
        }
    }

    // Share one monomorphization of cleanup across promotion rounds.
    pub(super) fn membership(&self) -> impl Fn(VirtualRegisterId) -> bool + Copy + '_ {
        move |register| self.contains(&register)
    }

    pub(super) fn contains(&self, key: &VirtualRegisterId) -> bool {
        let vreg_index = key.0 as usize;
        let word_index = vreg_index >> 6;
        let bit_mask = 1u64 << (vreg_index & 63);
        self.words
            .get(word_index)
            .is_some_and(|word| (*word & bit_mask) != 0)
    }

    pub(super) fn insert(&mut self, key: VirtualRegisterId) -> bool {
        let vreg_index = key.0 as usize;
        let word_index = vreg_index >> 6;
        if word_index >= self.words.len() {
            self.words.resize(word_index + 1, 0);
        }
        let bit_mask = 1u64 << (vreg_index & 63);
        if (self.words[word_index] & bit_mask) == 0 {
            self.words[word_index] |= bit_mask;
            self.ids.push(key);
            true
        } else {
            false
        }
    }
}

impl IntoIterator for VregSet {
    type Item = VirtualRegisterId;
    type IntoIter = std::vec::IntoIter<VirtualRegisterId>;

    fn into_iter(self) -> Self::IntoIter {
        self.ids.into_iter()
    }
}

#[derive(Clone)]
pub(super) struct VregMap<T> {
    inner: FlatMap<VirtualRegisterId, T>,
}

impl<T> Default for VregMap<T> {
    fn default() -> Self {
        Self {
            inner: FlatMap::new(),
        }
    }
}

impl<T> VregMap<T> {
    pub(super) fn clear(&mut self) {
        self.inner.clear();
    }

    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn len(&self) -> usize {
        self.inner.entries.len()
    }

    pub(super) fn contains_key(&self, key: &VirtualRegisterId) -> bool {
        self.inner.contains_key(key)
    }

    pub(super) fn get(&self, key: &VirtualRegisterId) -> Option<&T> {
        self.inner.get(key)
    }

    pub(super) fn insert(&mut self, key: VirtualRegisterId, value: T) {
        self.inner.insert(key, value);
    }

    pub(super) fn insert_if_vacant(&mut self, key: VirtualRegisterId, value: T) {
        if !self.inner.contains_key(&key) {
            self.inner.insert(key, value);
        }
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (VirtualRegisterId, &T)> {
        self.inner.entries.iter().map(|(key, value)| (*key, value))
    }
}

impl<T: Copy> VregMap<T> {}

#[derive(Clone, Default)]
pub(super) struct InstSet {
    words: Vec<u64>,
}

impl InstSet {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn clear(&mut self) {
        self.words.fill(0);
    }

    pub(super) fn is_empty(&self) -> bool {
        self.words.iter().all(|&word| word == 0)
    }

    pub(super) fn membership(&self) -> impl Fn(SelectedInstructionId) -> bool + Copy + '_ {
        move |instruction| self.contains(&instruction)
    }

    pub(super) fn contains(&self, key: &SelectedInstructionId) -> bool {
        let instruction_index = key.0 as usize;
        let word_index = instruction_index >> 6;
        let bit_mask = 1u64 << (instruction_index & 63);
        self.words
            .get(word_index)
            .is_some_and(|word| (*word & bit_mask) != 0)
    }

    pub(super) fn insert(&mut self, key: SelectedInstructionId) -> bool {
        let instruction_index = key.0 as usize;
        let word_index = instruction_index >> 6;
        if word_index >= self.words.len() {
            self.words.resize(word_index + 1, 0);
        }
        let bit_mask = 1u64 << (instruction_index & 63);
        let was_present = (self.words[word_index] & bit_mask) != 0;
        self.words[word_index] |= bit_mask;
        !was_present
    }
}

#[derive(Clone)]
pub(super) struct InstMap<T> {
    inner: FlatMap<SelectedInstructionId, T>,
}

impl<T> Default for InstMap<T> {
    fn default() -> Self {
        Self {
            inner: FlatMap::new(),
        }
    }
}

impl<T> InstMap<T> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn get(&self, key: &SelectedInstructionId) -> Option<&T> {
        self.inner.get(key)
    }

    pub(super) fn insert(&mut self, key: SelectedInstructionId, value: T) {
        self.inner.insert(key, value);
    }
}

/// Associative rows whose backing storage belongs to a worker. A new
/// function or memory barrier forgets the keys. Reinitialize each row only
/// when the current analysis claims it, retaining its high-water capacity.
pub(super) struct ScratchRows<Key, Value> {
    indices: FlatMap<Key, usize>,
    rows: ScratchArena<ScratchArena<Value>>,
}

impl<Key, Value> Default for ScratchRows<Key, Value> {
    fn default() -> Self {
        Self {
            indices: FlatMap::default(),
            rows: ScratchArena::default(),
        }
    }
}

impl<Key: Ord, Value: Copy> ScratchRows<Key, Value> {
    pub(super) fn clear(&mut self) {
        self.indices.clear();
    }

    pub(super) fn get(&self, key: &Key) -> Option<&[Value]> {
        self.indices
            .get(key)
            .map(|&index| self.rows.entries[index].entries.as_slice())
    }

    pub(super) fn get_mut(&mut self, key: &Key) -> Option<&mut Vec<Value>> {
        let index = *self.indices.get(key)?;
        Some(&mut self.rows.entries[index].entries)
    }

    pub(super) fn row(&mut self, key: Key) -> &mut Vec<Value> {
        let next = self.indices.entries.len();
        let index = *self.indices.entry(key).or_insert(next);
        if index == next {
            if index == self.rows.entries.len() {
                self.rows.entries.push(ScratchArena::default());
            }
            return self.rows.entries[index].reset();
        }
        &mut self.rows.entries[index].entries
    }

    pub(super) fn clear_row(&mut self, key: &Key) {
        if let Some(row) = self.get_mut(key) {
            row.clear();
        }
    }
}

pub(super) type SlotMap<T> = FlatMap<LocalStorageSlotId, T>;

pub(super) struct FlatMapEntry<'a, K, V> {
    entries: &'a mut Vec<(K, V)>,
    key: K,
    position: Result<usize, usize>,
}

impl<'a, K, V> FlatMapEntry<'a, K, V> {
    pub(super) fn or_insert(self, default: V) -> &'a mut V {
        match self.position {
            Ok(entry_index) => &mut self.entries[entry_index].1,
            Err(insert_index) => {
                self.entries.insert(insert_index, (self.key, default));
                &mut self.entries[insert_index].1
            }
        }
    }
}

impl<'a, K, V: Default> FlatMapEntry<'a, K, V> {
    pub(super) fn or_default(self) -> &'a mut V {
        match self.position {
            Ok(entry_index) => &mut self.entries[entry_index].1,
            Err(insert_index) => {
                self.entries.insert(insert_index, (self.key, V::default()));
                &mut self.entries[insert_index].1
            }
        }
    }
}

#[derive(Clone)]
pub(super) struct FlatMap<K, V> {
    entries: Vec<(K, V)>,
}

impl<K, V> Default for FlatMap<K, V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<K: Ord, V> FlatMap<K, V> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn contains_key(&self, key: &K) -> bool {
        self.entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .is_ok()
    }

    pub(super) fn get(&self, key: &K) -> Option<&V> {
        self.entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|entry_index| &self.entries[entry_index].1)
    }

    pub(super) fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        self.entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|entry_index| &mut self.entries[entry_index].1)
    }

    pub(super) fn insert(&mut self, key: K, value: V) {
        if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            self.entries.push((key, value));
            return;
        }
        match self
            .entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(entry_index) => self.entries[entry_index].1 = value,
            Err(insert_index) => self.entries.insert(insert_index, (key, value)),
        }
    }

    /// Merges strictly ascending keys with a cloned `value` in O(len + batch.len()).
    pub(super) fn insert_sorted_same_value(&mut self, batch: &[K], value: V)
    where
        K: Copy,
        V: Clone,
    {
        if batch.is_empty() {
            return;
        }
        if batch.len() == 1 {
            self.insert(batch[0], value);
            return;
        }
        let first_key = batch[0];
        if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < first_key)
        {
            self.entries.reserve(batch.len());
            for &key in batch {
                self.entries.push((key, value.clone()));
            }
            return;
        }
        let start = self
            .entries
            .partition_point(|(entry_key, _)| *entry_key < first_key);
        let mut merged = Vec::with_capacity(self.entries.len() + batch.len());
        merged.extend(self.entries.drain(..start));
        let mut existing = self.entries.drain(..).peekable();
        let mut batch_index = 0usize;
        while batch_index < batch.len() {
            let batch_key = batch[batch_index];
            match existing.peek() {
                Some((existing_key, _)) if *existing_key < batch_key => {
                    merged.push(existing.next().expect("peeked entry"));
                }
                Some((existing_key, _)) if *existing_key == batch_key => {
                    let _ = existing.next();
                    merged.push((batch_key, value.clone()));
                    batch_index += 1;
                }
                _ => {
                    merged.push((batch_key, value.clone()));
                    batch_index += 1;
                }
            }
        }
        merged.extend(existing);
        self.entries = merged;
    }

    pub(super) fn entry(&mut self, key: K) -> FlatMapEntry<'_, K, V> {
        let position = if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            Err(self.entries.len())
        } else {
            self.entries
                .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        };
        FlatMapEntry {
            entries: &mut self.entries,
            key,
            position,
        }
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
    }

    pub(super) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(super) fn remove(&mut self, key: &K) -> Option<V> {
        self.entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|entry_index| self.entries.remove(entry_index).1)
    }

    pub(super) fn retain(&mut self, mut keep: impl FnMut(&K, &mut V) -> bool) {
        self.entries.retain_mut(|(key, value)| keep(key, value));
    }

    pub(super) fn lookup_or_insert(&mut self, key: K, value: V) -> Option<V>
    where
        V: Copy,
    {
        if self
            .entries
            .last()
            .is_none_or(|(last_key, _)| *last_key < key)
        {
            self.entries.push((key, value));
            return None;
        }
        match self
            .entries
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(entry_index) => Some(self.entries[entry_index].1),
            Err(insert_index) => {
                self.entries.insert(insert_index, (key, value));
                None
            }
        }
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.entries
            .iter()
            .map(|(entry_key, entry_value)| (entry_key, entry_value))
    }

    #[inline]
    pub(super) fn range_from(&self, mut before: impl FnMut(&K) -> bool) -> &[(K, V)] {
        let start_index = self
            .entries
            .partition_point(|(entry_key, _)| before(entry_key));
        &self.entries[start_index..]
    }

    pub(super) fn keys(&self) -> impl Iterator<Item = K> + '_
    where
        K: Copy,
    {
        self.entries.iter().map(|(entry_key, _)| *entry_key)
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for FlatMap<K, V> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut entries: Vec<(K, V)> = iter.into_iter().collect();
        if entries.len() > 1 && !entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            if !entries.is_sorted_by(|left, right| left.0 <= right.0) {
                entries.sort_by(|left, right| left.0.cmp(&right.0));
            }
            let mut compacted: Vec<(K, V)> = Vec::with_capacity(entries.len());
            for (key, value) in entries {
                if let Some(last) = compacted.last_mut()
                    && last.0 == key
                {
                    last.1 = value;
                } else {
                    compacted.push((key, value));
                }
            }
            entries = compacted;
        }
        Self { entries }
    }
}

impl<K: Ord, V> std::ops::Index<&K> for FlatMap<K, V> {
    type Output = V;

    fn index(&self, key: &K) -> &Self::Output {
        self.get(key).expect("missing key in FlatMap")
    }
}

/// Worker-owned contiguous storage. Reset the append offset before each
/// use, retaining capacity and dropping any unconsumed records.
#[derive(Clone)]
pub(crate) struct ScratchArena<T> {
    entries: Vec<T>,
}

impl<T> Default for ScratchArena<T> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<T> ScratchArena<T> {
    pub(super) fn as_slice(&self) -> &[T] {
        &self.entries
    }

    pub(super) fn into_entries(self) -> Vec<T> {
        self.entries
    }

    pub(crate) fn retained(&mut self) -> &mut Vec<T> {
        &mut self.entries
    }

    pub(crate) fn reset(&mut self) -> &mut Vec<T> {
        self.entries.clear();
        &mut self.entries
    }

    pub(crate) fn filled(&mut self, len: usize, value: T) -> &mut [T]
    where
        T: Copy,
    {
        let entries = self.reset();
        entries.resize(len, value);
        entries
    }
}

#[derive(Clone)]
pub(super) struct FlatSet<K> {
    storage: ScratchArena<K>,
}

impl<K> Default for FlatSet<K> {
    fn default() -> Self {
        Self {
            storage: ScratchArena::default(),
        }
    }
}

impl<K: Ord> FlatSet<K> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.storage.entries.is_empty()
    }

    pub(super) fn clear(&mut self) {
        self.storage.entries.clear();
    }

    pub(super) fn contains(&self, key: &K) -> bool {
        self.storage.entries.binary_search(key).is_ok()
    }

    pub(super) fn insert(&mut self, key: K) -> bool {
        if self
            .storage
            .entries
            .last()
            .is_none_or(|last_key| *last_key < key)
        {
            self.storage.entries.push(key);
            return true;
        }
        match self.storage.entries.binary_search(&key) {
            Ok(_) => false,
            Err(insert_index) => {
                self.storage.entries.insert(insert_index, key);
                true
            }
        }
    }

    pub(super) fn iter(&self) -> std::slice::Iter<'_, K> {
        self.storage.entries.iter()
    }

    pub(super) fn extend<I: IntoIterator<Item = K>>(&mut self, iter: I) {
        self.storage.entries.extend(iter);
        if self.storage.entries.len() > 1 {
            if !self.storage.entries.is_sorted() {
                self.storage.entries.sort_unstable();
            }
            self.storage.entries.dedup();
        }
    }
}

impl<K: Ord> FromIterator<K> for FlatSet<K> {
    fn from_iter<I: IntoIterator<Item = K>>(iter: I) -> Self {
        let mut entries: Vec<K> = iter.into_iter().collect();
        if entries.len() > 1 {
            if !entries.is_sorted() {
                entries.sort_unstable();
            }
            entries.dedup();
        }
        Self {
            storage: ScratchArena { entries },
        }
    }
}

impl<K> IntoIterator for FlatSet<K> {
    type Item = K;
    type IntoIter = std::vec::IntoIter<K>;

    fn into_iter(self) -> Self::IntoIter {
        self.storage.entries.into_iter()
    }
}

impl<'a, K> IntoIterator for &'a FlatSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.storage.entries.iter()
    }
}

#[cfg(test)]
mod scratch_tests {
    use super::ScratchRows;

    #[test]
    fn reused_rows_do_not_leak_across_barriers_or_reordered_keys() {
        let mut rows = ScratchRows::default();
        rows.row(9).extend([1, 2]);
        rows.row(3).push(4);
        let capacity = rows.row(9).capacity();
        rows.clear_row(&3);
        assert!(rows.row(3).is_empty());
        assert_eq!(rows.get(&9), Some([1, 2].as_slice()));
        rows.clear();
        assert!(rows.get(&9).is_none());
        assert!(rows.row(3).is_empty());
        assert_eq!(rows.row(3).capacity(), capacity);
        rows.row(3).push(7);
        assert!(rows.row(9).is_empty());
        assert_eq!(rows.get(&3), Some([7].as_slice()));
    }
}
