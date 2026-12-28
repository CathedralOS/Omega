//! Growable bitset for dense file indices and [`SourceId`]s.
//!
//! Stores indices `0..256` inline in four `u64` words (32 bytes, zero heap
//! allocations) and spills transparently to a growable `Vec<u64>` beyond 256
//! files (zero hard caps). Supports O(words) union, intersection, difference,
//! subset checks, and bit-scan iteration for dependency graphs and topological
//! wave batching.

// Support module for `source_files`: dense bitset over file indices and `SourceId`s.

use source_text::SourceId;

const INLINE_WORDS: usize = 4;
const INLINE_BITS: usize = INLINE_WORDS * 64;

/// Compact growable bitset of dense file indices (`0..256` inline, `Vec<u64>`
/// spill beyond 256).
#[derive(Debug, Clone, Default)]
pub struct FileSet {
    inline_words: [u64; INLINE_WORDS], // Indices 0..256 stored inline with zero heap allocation.
    spill_words: Vec<u64>, // Indices >= 256; may keep trailing zero words after removals (trimmed by `active_spill_len`).
}

impl FileSet {
    #[inline]
    pub const fn new() -> Self {
        Self {
            inline_words: [0; INLINE_WORDS],
            spill_words: Vec::new(),
        }
    }

    /// Pre-size spill storage for `file_count` files (no allocation when `<= 256`).
    #[inline]
    pub fn with_capacity(file_count: usize) -> Self {
        let word_count = file_count.div_ceil(64);
        let spill_words = if word_count > INLINE_WORDS {
            Vec::with_capacity(word_count - INLINE_WORDS)
        } else {
            Vec::new()
        };
        Self {
            inline_words: [0; INLINE_WORDS],
            spill_words,
        }
    }

    /// Insert `file_index`; returns `true` if the index was not previously present.
    #[inline]
    pub fn insert(&mut self, file_index: usize) -> bool {
        let word_index = file_index >> 6;
        let mask = 1u64 << (file_index & 63);
        if word_index < INLINE_WORDS {
            let word = &mut self.inline_words[word_index];
            let inserted = (*word & mask) == 0;
            *word |= mask;
            inserted
        } else {
            self.insert_spilled(word_index - INLINE_WORDS, mask)
        }
    }

    #[cold]
    fn insert_spilled(&mut self, spill_index: usize, mask: u64) -> bool {
        if spill_index >= self.spill_words.len() {
            self.spill_words.resize(spill_index + 1, 0);
        }
        let word = &mut self.spill_words[spill_index];
        let inserted = (*word & mask) == 0;
        *word |= mask;
        inserted
    }

    /// Remove `file_index`; returns `true` if the index was previously present.
    #[inline]
    pub fn remove(&mut self, file_index: usize) -> bool {
        let word_index = file_index >> 6;
        let mask = 1u64 << (file_index & 63);
        if word_index < INLINE_WORDS {
            let word = &mut self.inline_words[word_index];
            let removed = (*word & mask) != 0;
            *word &= !mask;
            removed
        } else {
            let spill_index = word_index - INLINE_WORDS;
            if let Some(word) = self.spill_words.get_mut(spill_index) {
                let removed = (*word & mask) != 0;
                *word &= !mask;
                removed
            } else {
                false
            }
        }
    }

    /// Return `true` if `file_index` is in the set.
    #[inline]
    pub fn contains(&self, file_index: usize) -> bool {
        let word_index = file_index >> 6;
        let mask = 1u64 << (file_index & 63);
        if word_index < INLINE_WORDS {
            (self.inline_words[word_index] & mask) != 0
        } else {
            self.spill_words
                .get(word_index - INLINE_WORDS)
                .is_some_and(|&word| (word & mask) != 0)
        }
    }

    #[inline]
    pub fn insert_source(&mut self, source_id: SourceId) -> bool {
        self.insert(source_id.0)
    }

    #[inline]
    pub fn remove_source(&mut self, source_id: SourceId) -> bool {
        self.remove(source_id.0)
    }

    #[inline]
    pub fn contains_source(&self, source_id: SourceId) -> bool {
        self.contains(source_id.0)
    }

    /// Clear every bit while retaining any already-allocated spill capacity.
    #[inline]
    pub fn clear(&mut self) {
        self.inline_words = [0; INLINE_WORDS];
        if !self.spill_words.is_empty() {
            self.spill_words.clear();
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.inline_words.iter().all(|&word| word == 0)
            && self.spill_words.iter().all(|&word| word == 0)
    }

    #[inline]
    pub fn len(&self) -> usize {
        let inline_count: u32 = self.inline_words.iter().map(|word| word.count_ones()).sum();
        let spill_count: u32 = self.spill_words.iter().map(|word| word.count_ones()).sum();
        (inline_count + spill_count) as usize
    }

    /// `self |= other` in O(words).
    #[inline]
    pub fn union_with(&mut self, other: &Self) {
        for (destination, &source) in self.inline_words.iter_mut().zip(&other.inline_words) {
            *destination |= source;
        }
        let other_active = other.active_spill_len();
        if other_active > 0 {
            if self.spill_words.len() < other_active {
                self.spill_words.resize(other_active, 0);
            }
            for (destination, &source) in self.spill_words[..other_active]
                .iter_mut()
                .zip(&other.spill_words[..other_active])
            {
                *destination |= source;
            }
        }
    }

    /// `self &= other` in O(words).
    #[inline]
    pub fn intersect_with(&mut self, other: &Self) {
        for (destination, &source) in self.inline_words.iter_mut().zip(&other.inline_words) {
            *destination &= source;
        }
        let shared = self.spill_words.len().min(other.spill_words.len());
        for (destination, &source) in self.spill_words[..shared]
            .iter_mut()
            .zip(&other.spill_words[..shared])
        {
            *destination &= source;
        }
        if self.spill_words.len() > shared {
            self.spill_words.truncate(shared);
        }
    }

    /// `self &= !other` in O(words).
    #[inline]
    pub fn difference_with(&mut self, other: &Self) {
        for (destination, &source) in self.inline_words.iter_mut().zip(&other.inline_words) {
            *destination &= !source;
        }
        let shared = self.spill_words.len().min(other.spill_words.len());
        for (destination, &source) in self.spill_words[..shared]
            .iter_mut()
            .zip(&other.spill_words[..shared])
        {
            *destination &= !source;
        }
    }

    /// Return `true` if every member of `self` is also in `other`.
    #[inline]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        for (&lhs, &rhs) in self.inline_words.iter().zip(&other.inline_words) {
            if (lhs & !rhs) != 0 {
                return false;
            }
        }
        let shared = self.spill_words.len().min(other.spill_words.len());
        for (&lhs, &rhs) in self.spill_words[..shared]
            .iter()
            .zip(&other.spill_words[..shared])
        {
            if (lhs & !rhs) != 0 {
                return false;
            }
        }
        self.spill_words[shared..].iter().all(|&word| word == 0)
    }

    /// Return `true` if `self` and `other` share no members.
    #[inline]
    pub fn is_disjoint(&self, other: &Self) -> bool {
        for (&lhs, &rhs) in self.inline_words.iter().zip(&other.inline_words) {
            if (lhs & rhs) != 0 {
                return false;
            }
        }
        let shared = self.spill_words.len().min(other.spill_words.len());
        for (&lhs, &rhs) in self.spill_words[..shared]
            .iter()
            .zip(&other.spill_words[..shared])
        {
            if (lhs & rhs) != 0 {
                return false;
            }
        }
        true
    }

    /// Iterate over set file indices in ascending order in O(words + popcount).
    #[inline]
    pub fn iter(&self) -> FileSetIter<'_> {
        FileSetIter {
            set: self,
            next_word_index: 0,
            current_word: 0,
            current_word_base: 0,
        }
    }

    /// Iterate over set [`SourceId`]s in ascending order.
    #[inline]
    pub fn iter_sources(&self) -> impl Iterator<Item = SourceId> + '_ {
        self.iter().map(SourceId)
    }

    #[inline]
    fn active_spill_len(&self) -> usize {
        let mut spill_word_count = self.spill_words.len();
        while spill_word_count > 0 && self.spill_words[spill_word_count - 1] == 0 {
            spill_word_count -= 1;
        }
        spill_word_count
    }

    #[inline]
    fn word_count(&self) -> usize {
        INLINE_WORDS + self.spill_words.len()
    }

    #[inline]
    fn word_at(&self, word_index: usize) -> u64 {
        if word_index < INLINE_WORDS {
            self.inline_words[word_index]
        } else {
            self.spill_words[word_index - INLINE_WORDS]
        }
    }

    #[inline]
    pub const fn inline_capacity_bits() -> usize {
        INLINE_BITS
    }
}

impl PartialEq for FileSet {
    fn eq(&self, other: &Self) -> bool {
        if self.inline_words != other.inline_words {
            return false;
        }
        let left_length = self.active_spill_len();
        let right_length = other.active_spill_len();
        left_length == right_length
            && self.spill_words[..left_length] == other.spill_words[..right_length]
    }
}

impl Eq for FileSet {}

/// Ascending bit-scan iterator over a [`FileSet`].
pub struct FileSetIter<'a> {
    set: &'a FileSet,
    next_word_index: usize,
    current_word: u64,
    current_word_base: usize,
}

impl Iterator for FileSetIter<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        while self.current_word == 0 {
            if self.next_word_index >= self.set.word_count() {
                return None;
            }
            let word = self.set.word_at(self.next_word_index);
            self.current_word_base = self.next_word_index * 64;
            self.next_word_index += 1;
            self.current_word = word;
        }
        let bit = self.current_word.trailing_zeros() as usize;
        // Clear the lowest set bit so the next call advances directly to the next set index.
        self.current_word &= self.current_word - 1;
        Some(self.current_word_base + bit)
    }
}

#[cfg(test)]
mod tests {
    use super::FileSet;
    use source_text::SourceId;

    #[test]
    fn inline_fast_path_uses_zero_spill_storage() {
        let mut set = FileSet::new();
        assert!(set.is_empty());
        assert_eq!(set.len(), 0);
        for index in [0usize, 1, 63, 64, 128, 255] {
            assert!(set.insert(index));
            assert!(!set.insert(index));
        }
        assert!(set.spill_words.is_empty());
        assert_eq!(set.len(), 6);
        assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 1, 63, 64, 128, 255]);
        assert!(set.remove(64));
        assert!(!set.remove(64));
        assert!(!set.contains(64));
        assert_eq!(set.iter().collect::<Vec<_>>(), vec![0, 1, 63, 128, 255]);
    }

    #[test]
    fn spills_transparently_beyond_256_and_supports_set_algebra() {
        let mut left = FileSet::new();
        for index in [2usize, 255, 256, 513, 2048] {
            assert!(left.insert(index));
        }
        assert!(!left.spill_words.is_empty());
        assert_eq!(left.len(), 5);

        let mut right = FileSet::with_capacity(3000);
        for index in [2usize, 100, 256, 2048, 4097] {
            right.insert(index);
        }

        let mut union = left.clone();
        union.union_with(&right);
        assert_eq!(
            union.iter().collect::<Vec<_>>(),
            vec![2, 100, 255, 256, 513, 2048, 4097]
        );
        assert!(left.is_subset_of(&union));
        assert!(right.is_subset_of(&union));
        assert!(!left.is_subset_of(&right));

        let mut intersection = left.clone();
        intersection.intersect_with(&right);
        assert_eq!(intersection.iter().collect::<Vec<_>>(), vec![2, 256, 2048]);
        assert!(!left.is_disjoint(&right));

        let mut diff = left.clone();
        diff.difference_with(&right);
        assert_eq!(diff.iter().collect::<Vec<_>>(), vec![255, 513]);
        assert!(diff.is_disjoint(&right));

        // Semantic equality ignores trailing zero spill words after removals.
        let mut cleaned = FileSet::new();
        cleaned.insert(7);
        cleaned.insert(1024);
        cleaned.remove(1024);
        let mut inline_only = FileSet::new();
        inline_only.insert(7);
        assert_eq!(cleaned, inline_only);
    }

    #[test]
    fn topological_wave_batching_with_source_ids() {
        // 4-file diamond: 0 -> {1, 2} -> 3, plus a spilled file 300 depending on 3.
        let deps = [
            (SourceId(0), vec![]),
            (SourceId(1), vec![SourceId(0)]),
            (SourceId(2), vec![SourceId(0)]),
            (SourceId(3), vec![SourceId(1), SourceId(2)]),
            (SourceId(300), vec![SourceId(3)]),
        ];
        let mut remaining = FileSet::new();
        let mut dep_sets = Vec::new();
        for (source_id, required) in &deps {
            remaining.insert_source(*source_id);
            let mut dep_set = FileSet::new();
            for &dep in required {
                dep_set.insert_source(dep);
            }
            dep_sets.push((*source_id, dep_set));
        }

        let mut completed = FileSet::new();
        let mut waves = Vec::new();
        while !remaining.is_empty() {
            let mut wave = FileSet::new();
            for (source_id, dep_set) in &dep_sets {
                if remaining.contains_source(*source_id) && dep_set.is_subset_of(&completed) {
                    wave.insert_source(*source_id);
                }
            }
            assert!(!wave.is_empty(), "cycle detected");
            waves.push(wave.iter_sources().collect::<Vec<_>>());
            completed.union_with(&wave);
            remaining.difference_with(&wave);
        }

        assert_eq!(
            waves,
            vec![
                vec![SourceId(0)],
                vec![SourceId(1), SourceId(2)],
                vec![SourceId(3)],
                vec![SourceId(300)],
            ]
        );
    }
}
