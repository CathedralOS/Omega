// Provides `InlineBitset`, `CrossedEntries`, and `SumTagMask` with a 64-bit inline fast path, growable `Vec<u64>` spill, and dirty-gated resets.

/// Compact bitset backed by a single inline `u64` word for indices `0..64`
/// (single-instruction `&` / `|` / `tzcnt` operations, zero heap allocation)
/// that transparently spills to a growable `Vec<u64>` for indices `>= 64`.
///
/// Tracks `spill_dirty` so [`Self::clear_dirty`] resets untouched spill words
/// in O(1) without touching cold heap memory.
#[derive(Debug, Clone, Default)]
pub(crate) struct InlineBitset {
    inline: u64, // Bitmask for indices `0..64`; avoids heap allocation on the common path.
    spill: Vec<u64>, // Overflow words for indices `>= 64` (word `w` holds bits `64 + 64*w .. 128 + 64*w`).
    spill_dirty: bool, // True iff any bit `>= 64` has been set since construction or `clear_dirty`.
}

impl InlineBitset {
    #[inline]
    pub(crate) const fn new() -> Self {
        Self {
            inline: 0,
            spill: Vec::new(),
            spill_dirty: false,
        }
    }

    /// Creates a bitset with bits `0..count` set. Uses the single inline `u64`
    /// word for `count <= 64` (zero heap allocation) and spills transparently
    /// to `Vec<u64>` for `count > 64` (zero hard caps).
    #[inline]
    pub(crate) fn all_ones(count: usize) -> Self {
        if count == 0 {
            return Self::new();
        }
        if count <= 64 {
            let mask = if count == 64 {
                u64::MAX
            } else {
                (1u64 << count) - 1
            };
            return Self {
                inline: mask,
                spill: Vec::new(),
                spill_dirty: false,
            };
        }
        Self::all_ones_spill(count)
    }

    #[cold]
    fn all_ones_spill(count: usize) -> Self {
        let extra = count - 64;
        let full_words = extra >> 6;
        let rem_bits = extra & 63;
        let total_words = full_words + usize::from(rem_bits > 0);
        let mut spill = vec![u64::MAX; total_words];
        if rem_bits > 0 {
            spill[full_words] = (1u64 << rem_bits) - 1;
        }
        Self {
            inline: u64::MAX,
            spill,
            spill_dirty: true,
        }
    }

    /// Sets `bit_index` to `value` and returns its previous value.
    #[inline]
    pub(crate) fn set(&mut self, bit_index: usize, value: bool) -> bool {
        if value {
            !self.insert(bit_index)
        } else {
            self.remove(bit_index)
        }
    }

    /// Returns `true` iff every bit in `0..count` is set.
    #[inline]
    pub(crate) fn all_set(&self, count: usize) -> bool {
        if count == 0 {
            return true;
        }
        if count <= 64 {
            let mask = if count == 64 {
                u64::MAX
            } else {
                (1u64 << count) - 1
            };
            return (self.inline & mask) == mask;
        }
        self.all_set_spill(count)
    }

    #[cold]
    fn all_set_spill(&self, count: usize) -> bool {
        if self.inline != u64::MAX || !self.spill_dirty {
            return false;
        }
        let extra = count - 64;
        let full_words = extra >> 6;
        let rem_bits = extra & 63;
        let total_words = full_words + usize::from(rem_bits > 0);
        if self.spill.len() < total_words {
            return false;
        }
        for &word in &self.spill[..full_words] {
            if word != u64::MAX {
                return false;
            }
        }
        if rem_bits > 0 {
            let mask = (1u64 << rem_bits) - 1;
            if (self.spill[full_words] & mask) != mask {
                return false;
            }
        }
        true
    }

    /// Inserts `bit_index` and returns `true` if it was not previously set.
    #[inline]
    pub(crate) fn insert(&mut self, bit_index: usize) -> bool {
        if bit_index < 64 {
            let mask = 1u64 << bit_index;
            let newly_set = (self.inline & mask) == 0;
            self.inline |= mask;
            return newly_set;
        }
        self.insert_spill(bit_index)
    }

    #[cold]
    fn insert_spill(&mut self, bit_index: usize) -> bool {
        let word_index = (bit_index - 64) >> 6;
        let bit_offset = (bit_index - 64) & 63;
        if word_index >= self.spill.len() {
            self.spill.resize(word_index + 1, 0);
        }
        let mask = 1u64 << bit_offset;
        let word = &mut self.spill[word_index];
        let newly_set = (*word & mask) == 0;
        *word |= mask;
        self.spill_dirty = true;
        newly_set
    }

    /// Returns `true` iff `bit_index` is set.
    #[inline]
    pub(crate) fn contains(&self, bit_index: usize) -> bool {
        if bit_index < 64 {
            return (self.inline & (1u64 << bit_index)) != 0;
        }
        if !self.spill_dirty {
            return false;
        }
        let word_index = (bit_index - 64) >> 6;
        let bit_offset = (bit_index - 64) & 63;
        self.spill
            .get(word_index)
            .is_some_and(|&word| (word & (1u64 << bit_offset)) != 0)
    }

    /// Clears `bit_index` and returns `true` if it was previously set.
    #[inline]
    pub(crate) fn remove(&mut self, bit_index: usize) -> bool {
        if bit_index < 64 {
            let mask = 1u64 << bit_index;
            let was_set = (self.inline & mask) != 0;
            self.inline &= !mask;
            return was_set;
        }
        if !self.spill_dirty {
            return false;
        }
        let word_index = (bit_index - 64) >> 6;
        let bit_offset = (bit_index - 64) & 63;
        let Some(word) = self.spill.get_mut(word_index) else {
            return false;
        };
        let mask = 1u64 << bit_offset;
        let was_set = (*word & mask) != 0;
        *word &= !mask;
        was_set
    }

    /// O(dirty) reset: clears the inline word in one instruction and skips
    /// touching `spill` unless a bit `>= 64` was actually written.
    #[inline]
    pub(crate) fn clear_dirty(&mut self) {
        self.inline = 0;
        if self.spill_dirty {
            self.spill.fill(0);
            self.spill_dirty = false;
        }
    }

    /// Returns `true` iff no bits are set.
    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.inline == 0 && (!self.spill_dirty || self.spill.iter().all(|&word| word == 0))
    }

    /// Unions `other` into `self` in O(1) for `<= 64` bits (`|=`) and O(words)
    /// when spilled.
    #[inline]
    #[cfg(test)]
    pub(crate) fn union_with(&mut self, other: &Self) {
        self.inline |= other.inline;
        if other.spill_dirty {
            if self.spill.len() < other.spill.len() {
                self.spill.resize(other.spill.len(), 0);
            }
            for (dst, &src) in self.spill.iter_mut().zip(other.spill.iter()) {
                *dst |= src;
            }
            self.spill_dirty = true;
        }
    }

    /// Intersects `self` with `other` in O(1) for `<= 64` bits (`&=`) and
    /// O(words) when spilled.
    #[inline]
    #[cfg(test)]
    pub(crate) fn intersect_with(&mut self, other: &Self) {
        self.inline &= other.inline;
        if self.spill_dirty {
            if !other.spill_dirty {
                self.spill.fill(0);
                self.spill_dirty = false;
            } else {
                let common = self.spill.len().min(other.spill.len());
                for index in 0..common {
                    self.spill[index] &= other.spill[index];
                }
                for word in &mut self.spill[common..] {
                    *word = 0;
                }
            }
        }
    }

    /// If exactly one bit is set across inline and spill storage, returns its
    /// index in O(1) (`is_power_of_two` + `trailing_zeros`) on the `<= 64` fast path.
    #[inline]
    pub(crate) fn exact_singleton(&self) -> Option<usize> {
        if !self.spill_dirty {
            return self
                .inline
                .is_power_of_two()
                .then_some(self.inline.trailing_zeros() as usize);
        }
        let mut found: Option<usize> = None;
        if self.inline != 0 {
            if !self.inline.is_power_of_two() {
                return None;
            }
            found = Some(self.inline.trailing_zeros() as usize);
        }
        for (word_index, &word) in self.spill.iter().enumerate() {
            if word == 0 {
                continue;
            }
            if found.is_some() || !word.is_power_of_two() {
                return None;
            }
            found = Some(64 + (word_index << 6) + word.trailing_zeros() as usize);
        }
        found
    }

    /// Returns `true` iff `self` and `other` share at least one set bit.
    #[inline]
    #[cfg(test)]
    pub(crate) fn intersects(&self, other: &Self) -> bool {
        if (self.inline & other.inline) != 0 {
            return true;
        }
        if !self.spill_dirty || !other.spill_dirty {
            return false;
        }
        self.spill
            .iter()
            .zip(other.spill.iter())
            .any(|(&left, &right)| (left & right) != 0)
    }

    /// Iterates all set bit indices in ascending order using hardware `tzcnt`.
    #[inline]
    pub(crate) fn iter_ones(&self) -> InlineBitsetOnes<'_> {
        InlineBitsetOnes {
            current_word: self.inline,
            base_bit: 0,
            spill: if self.spill_dirty { &self.spill } else { &[] },
            next_spill_word: 0,
        }
    }
}

pub(crate) struct InlineBitsetOnes<'a> {
    current_word: u64,
    base_bit: usize,
    spill: &'a [u64],
    next_spill_word: usize,
}

impl Iterator for InlineBitsetOnes<'_> {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.current_word == 0 {
            if self.next_spill_word >= self.spill.len() {
                return None;
            }
            self.current_word = self.spill[self.next_spill_word];
            self.base_bit = 64 + (self.next_spill_word << 6);
            self.next_spill_word += 1;
        }
        let tz = self.current_word.trailing_zeros() as usize;
        // Clear the lowest set bit (`x & (x - 1)`) so the next iteration advances in one instruction.
        self.current_word &= self.current_word - 1;
        Some(self.base_bit + tz)
    }
}

/// Per-walk crossed-entry block set backed by [`InlineBitset`] plus the active
/// `block_count` domain bound so out-of-range indices preserve `Vec::get`
/// fail-closed semantics.
#[derive(Debug, Clone, Default)]
pub(crate) struct CrossedEntries {
    bits: InlineBitset, // Set of crossed 0-based block ordinals.
    block_count: usize, // Active domain upper bound so out-of-range queries fail closed.
}

impl CrossedEntries {
    #[inline]
    pub(crate) const fn new(block_count: usize) -> Self {
        Self {
            bits: InlineBitset::new(),
            block_count,
        }
    }

    #[inline]
    pub(crate) fn reset(&mut self, block_count: usize) {
        self.bits.clear_dirty();
        self.block_count = block_count;
    }

    #[inline]
    pub(crate) fn mark_crossed(&mut self, block_index: usize) {
        debug_assert!(block_index < self.block_count);
        self.bits.insert(block_index);
    }

    #[inline]
    pub(crate) fn is_crossed(&self, block_index: usize) -> bool {
        self.bits.contains(block_index)
    }

    /// Returns `true` iff `block_index` is in bounds and has not been crossed.
    /// Equivalent to `crossed_entries.get(block_index) == Some(&false)`.
    #[inline]
    pub(crate) fn is_uncrossed(&self, block_index: usize) -> bool {
        block_index < self.block_count && !self.bits.contains(block_index)
    }

    /// Materializes a `&[bool]` slice on the stack for `block_count <= 64`
    /// (zero heap allocation) or into a temporary `Vec<bool>` for `> 64`,
    /// bridging to external `terminal_semantics` APIs that accept `&[bool]`.
    pub(crate) fn with_bool_slice<R>(&self, callback: impl FnOnce(&[bool]) -> R) -> R {
        if self.block_count <= 64 {
            let mut inline_bools = [false; 64];
            for bit_index in self.bits.iter_ones() {
                if bit_index < self.block_count {
                    inline_bools[bit_index] = true;
                }
            }
            callback(&inline_bools[..self.block_count])
        } else {
            let mut spill_bools = vec![false; self.block_count];
            for bit_index in self.bits.iter_ones() {
                if bit_index < self.block_count {
                    spill_bools[bit_index] = true;
                }
            }
            callback(&spill_bools)
        }
    }
}

/// Possible-variant bitmask for a sum place (`place_tag_mask` fast path).
///
/// Uses a single inline `u64` word for sums with `<= 64` variants (single-instruction
/// `|`, `&`, `&!`, `is_power_of_two`, `trailing_zeros`), transparently spilling to
/// growable `Vec<u64>` when a sum has `> 64` variants (zero hard caps).
#[derive(Debug, Clone, Default)]
pub(crate) struct SumTagMask {
    bits: InlineBitset,
}

impl SumTagMask {
    #[inline]
    pub(crate) const fn empty() -> Self {
        Self {
            bits: InlineBitset::new(),
        }
    }

    /// Seeds a mask with all `variant_count` variants possible (`0..variant_count`).
    #[inline]
    #[cfg(test)]
    pub(crate) fn all_variants(variant_count: usize) -> Self {
        let mut mask = Self::empty();
        if variant_count == 0 {
            return mask;
        }
        if variant_count <= 64 {
            mask.bits.inline = if variant_count == 64 {
                u64::MAX
            } else {
                (1u64 << variant_count) - 1
            };
            return mask;
        }
        mask.bits.inline = u64::MAX;
        let extra = variant_count - 64;
        let full_words = extra >> 6;
        let rem_bits = extra & 63;
        let total_words = full_words + usize::from(rem_bits > 0);
        mask.bits.spill = vec![u64::MAX; total_words];
        if rem_bits > 0 {
            mask.bits.spill[full_words] = (1u64 << rem_bits) - 1;
        }
        mask.bits.spill_dirty = true;
        mask
    }

    #[inline]
    pub(crate) fn insert_variant(&mut self, variant_index: usize) {
        self.bits.insert(variant_index);
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn exclude_variant(&mut self, variant_index: usize) {
        self.bits.remove(variant_index);
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn join_with(&mut self, other: &Self) {
        self.bits.union_with(&other.bits);
    }

    #[inline]
    #[cfg(test)]
    pub(crate) fn intersect_with(&mut self, other: &Self) {
        self.bits.intersect_with(&other.bits);
    }

    #[inline]
    pub(crate) fn contains(&self, variant_index: usize) -> bool {
        self.bits.contains(variant_index)
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.bits.is_empty()
    }

    /// Returns `Some(variant_index)` iff exactly one variant bit is set.
    #[inline]
    pub(crate) fn exact_variant(&self) -> Option<usize> {
        self.bits.exact_singleton()
    }
}

#[cfg(test)]
mod tests {
    use super::{CrossedEntries, InlineBitset, SumTagMask};

    #[test]
    fn inline_bitset_handles_fast_path_boundary_and_spill_growth() {
        let mut set = InlineBitset::new();
        assert!(set.is_empty());

        // Inline fast path (0..64): zero spill allocation.
        assert!(set.insert(0));
        assert!(!set.insert(0));
        assert!(set.insert(63));
        assert!(set.contains(0));
        assert!(set.contains(63));
        assert!(!set.contains(64));
        assert!(set.spill.is_empty());
        assert!(!set.spill_dirty);

        // Exact spill boundary (64, 65) and far spill (200, 513).
        assert!(set.insert(64));
        assert!(set.insert(65));
        assert!(set.insert(200));
        assert!(set.insert(513));
        assert!(set.spill_dirty);
        assert_eq!(
            set.iter_ones().collect::<Vec<_>>(),
            vec![0, 63, 64, 65, 200, 513]
        );

        assert!(set.remove(63));
        assert!(!set.remove(63));
        assert!(set.remove(200));
        assert_eq!(set.iter_ones().collect::<Vec<_>>(), vec![0, 64, 65, 513]);

        // Intersection across inline and spill words.
        let mut other = InlineBitset::new();
        other.insert(513);
        assert!(set.intersects(&other));
        other.remove(513);
        other.insert(512);
        assert!(!set.intersects(&other));

        // O(dirty) reset clears both inline and spill while keeping capacity.
        let cap_before = set.spill.capacity();
        set.clear_dirty();
        assert!(set.is_empty());
        assert!(!set.spill_dirty);
        assert_eq!(set.spill.capacity(), cap_before);
        assert!(!set.contains(0));
        assert!(!set.contains(513));
    }

    #[test]
    fn crossed_entries_preserves_bounds_and_bool_slice_bridge() {
        let mut small = CrossedEntries::new(10);
        assert!(small.is_uncrossed(0));
        assert!(small.is_uncrossed(9));
        assert!(!small.is_uncrossed(10));
        small.mark_crossed(3);
        small.mark_crossed(7);
        assert!(small.is_crossed(3));
        assert!(!small.is_uncrossed(3));
        small.with_bool_slice(|slice| {
            assert_eq!(slice.len(), 10);
            assert!(slice[3] && slice[7]);
            assert!(!slice[0] && !slice[9]);
        });
        small.reset(10);
        assert!(small.is_uncrossed(3));

        let mut large = CrossedEntries::new(130);
        large.mark_crossed(2);
        large.mark_crossed(64);
        large.mark_crossed(129);
        assert!(!large.is_uncrossed(130));
        large.with_bool_slice(|slice| {
            assert_eq!(slice.len(), 130);
            assert!(slice[2] && slice[64] && slice[129]);
            assert!(!slice[63] && !slice[65]);
        });
    }

    #[test]
    fn stage06_fast_path_release_microbench() {
        use std::collections::BTreeMap;
        use std::hint::black_box;
        use std::time::Instant;

        const ITERATIONS: usize = 50_000;

        // 1. Loan candidate dedup/iteration (<=64 fast path): InlineBitset vs Vec + sort + dedup.
        let sample_loans = [17usize, 3, 42, 3, 17, 58, 1, 42, 9, 31, 9, 17];
        let mut vec_scratch: Vec<usize> = Vec::new();
        let start_vec = Instant::now();
        let mut vec_sum = 0usize;
        for _ in 0..ITERATIONS {
            vec_scratch.clear();
            for &loan in &sample_loans {
                vec_scratch.push(loan);
            }
            if !vec_scratch.is_sorted() {
                vec_scratch.sort_unstable();
            }
            vec_scratch.dedup();
            for &loan in &vec_scratch {
                vec_sum = vec_sum.wrapping_add(loan);
            }
        }
        let vec_ns = start_vec.elapsed().as_nanos() as f64 / ITERATIONS as f64;
        black_box(vec_sum);

        let mut bitset = InlineBitset::new();
        let start_bits = Instant::now();
        let mut bits_sum = 0usize;
        for _ in 0..ITERATIONS {
            bitset.clear_dirty();
            for &loan in &sample_loans {
                bitset.insert(loan);
            }
            for loan in bitset.iter_ones() {
                bits_sum = bits_sum.wrapping_add(loan);
            }
        }
        let bits_ns = start_bits.elapsed().as_nanos() as f64 / ITERATIONS as f64;
        assert_eq!(vec_sum, bits_sum);

        // 2. Crossed-entry per-query reset (32 blocks): CrossedEntries O(dirty) vs Vec<bool> alloc.
        let start_old_crossed = Instant::now();
        let mut old_crossed_hits = 0usize;
        for _ in 0..ITERATIONS {
            let mut crossed = vec![false; 32];
            crossed[2] = true;
            crossed[19] = true;
            if crossed.get(5) == Some(&false) && crossed[19] {
                old_crossed_hits += 1;
            }
            black_box(&crossed);
        }
        let old_crossed_ns = start_old_crossed.elapsed().as_nanos() as f64 / ITERATIONS as f64;

        let mut fast_crossed = CrossedEntries::new(32);
        let start_fast_crossed = Instant::now();
        let mut fast_crossed_hits = 0usize;
        for _ in 0..ITERATIONS {
            fast_crossed.reset(32);
            fast_crossed.mark_crossed(2);
            fast_crossed.mark_crossed(19);
            if fast_crossed.is_uncrossed(5) && fast_crossed.is_crossed(19) {
                fast_crossed_hits += 1;
            }
            black_box(&fast_crossed);
        }
        let fast_crossed_ns = start_fast_crossed.elapsed().as_nanos() as f64 / ITERATIONS as f64;
        assert_eq!(old_crossed_hits, fast_crossed_hits);

        // 3. LastRootWrites lookup (24 keys): flat sorted Vec vs BTreeMap.
        let mut btree: BTreeMap<(u64, u64), usize> = BTreeMap::new();
        let mut flat: Vec<((u64, u64), usize)> = Vec::new();
        for root_index in 1..=24u64 {
            btree.insert((root_index / 4 + 1, root_index), root_index as usize * 3);
            flat.push(((root_index / 4 + 1, root_index), root_index as usize * 3));
        }
        flat.sort_by_key(|&(key, _)| key);
        let start_btree = Instant::now();
        let mut btree_sum = 0usize;
        for iter in 0..ITERATIONS {
            let root_index = (iter as u64 % 24) + 1;
            if let Some(&pos) = btree.get(&(root_index / 4 + 1, root_index)) {
                btree_sum = btree_sum.wrapping_add(pos);
            }
        }
        let btree_ns = start_btree.elapsed().as_nanos() as f64 / ITERATIONS as f64;

        let start_flat = Instant::now();
        let mut flat_sum = 0usize;
        for iter in 0..ITERATIONS {
            let root_index = (iter as u64 % 24) + 1;
            let key = (root_index / 4 + 1, root_index);
            if let Ok(idx) = flat.binary_search_by_key(&key, |&(entry_key, _)| entry_key) {
                flat_sum = flat_sum.wrapping_add(flat[idx].1);
            }
        }
        let flat_ns = start_flat.elapsed().as_nanos() as f64 / ITERATIONS as f64;
        assert_eq!(btree_sum, flat_sum);

        eprintln!(
            "BENCH_STAGE06 loan_bits: old={vec_ns:.1}ns new={bits_ns:.1}ns speedup={:.2}x | \
             crossed_reset: old={old_crossed_ns:.1}ns new={fast_crossed_ns:.1}ns speedup={:.2}x | \
             last_root_writes: btree={btree_ns:.1}ns flat={flat_ns:.1}ns speedup={:.2}x",
            vec_ns / bits_ns.max(0.01),
            old_crossed_ns / fast_crossed_ns.max(0.01),
            btree_ns / flat_ns.max(0.01),
        );
    }

    #[test]
    fn sum_tag_mask_handles_inline_exact_and_spill_variants() {
        // Inline fast path (<=64 variants): zero spill allocation.
        let mut mask = SumTagMask::all_variants(4);
        assert!(mask.contains(0) && mask.contains(3) && !mask.contains(4));
        assert_eq!(mask.exact_variant(), None);
        mask.exclude_variant(0);
        mask.exclude_variant(1);
        mask.exclude_variant(3);
        assert_eq!(mask.exact_variant(), Some(2));
        mask.exclude_variant(2);
        assert!(mask.is_empty());
        assert_eq!(mask.exact_variant(), None);

        // Join & intersect across inline variants.
        let mut left = SumTagMask::empty();
        left.insert_variant(1);
        left.insert_variant(5);
        let mut right = SumTagMask::empty();
        right.insert_variant(5);
        right.insert_variant(9);
        let mut joined = left.clone();
        joined.join_with(&right);
        assert!(joined.contains(1) && joined.contains(5) && joined.contains(9));
        left.intersect_with(&right);
        assert_eq!(left.exact_variant(), Some(5));

        // Spill (>64 variants, e.g. 80 variants across 63/64/65 boundary).
        let mut big = SumTagMask::all_variants(80);
        assert!(big.contains(63) && big.contains(64) && big.contains(79) && !big.contains(80));
        let mut narrow = SumTagMask::empty();
        narrow.insert_variant(72);
        big.intersect_with(&narrow);
        assert_eq!(big.exact_variant(), Some(72));
        assert!(!big.is_empty());
        big.exclude_variant(72);
        assert!(big.is_empty());
    }

    #[test]
    fn sum_tag_mask_release_microbench() {
        use std::hint::black_box;
        use std::time::Instant;

        const ITERATIONS: usize = 50_000;
        const VARIANTS: usize = 16;

        // Baseline: Vec<bool> per-variant join + exclude + exact check.
        let start_vec = Instant::now();
        let mut vec_hits = 0usize;
        for _ in 0..ITERATIONS {
            let mut variant_flags = vec![true; VARIANTS];
            for (variant, alive) in variant_flags.iter_mut().enumerate() {
                if variant != 11 {
                    *alive = false;
                }
            }
            let mut single = None;
            for (variant_index, &alive) in variant_flags.iter().enumerate() {
                if alive {
                    single = if single.is_none() {
                        Some(variant_index)
                    } else {
                        None
                    };
                }
            }
            if single == Some(11) {
                vec_hits += 1;
            }
            black_box(&variant_flags);
        }
        let vec_ns = start_vec.elapsed().as_nanos() as f64 / ITERATIONS as f64;

        // Fast path: inline u64 SumTagMask.
        let start_mask = Instant::now();
        let mut mask_hits = 0usize;
        for _ in 0..ITERATIONS {
            let mut variant_mask = SumTagMask::all_variants(VARIANTS);
            for variant_index in 0..VARIANTS {
                if variant_index != 11 {
                    variant_mask.exclude_variant(variant_index);
                }
            }
            if variant_mask.exact_variant() == Some(11) {
                mask_hits += 1;
            }
            black_box(&variant_mask);
        }
        let mask_ns = start_mask.elapsed().as_nanos() as f64 / ITERATIONS as f64;

        assert_eq!(vec_hits, mask_hits);
        eprintln!(
            "BENCH_STAGE06_TAG_MASK (variants={VARIANTS}): vec_bool={vec_ns:.1}ns sum_tag_mask={mask_ns:.1}ns speedup={:.1}x",
            vec_ns / mask_ns.max(0.01),
        );
    }
}
