// Flat open-addressed FNV-1a hash table keyed by `(span, parent_decl)` with O(dirty) resets for per-scope and per-machine declaration lookups.

use std::num::NonZeroU32;

const FNV1A_64_OFFSET_BASIS: u64 = 0xcbf2_9ce4_8422_2325;
const FNV1A_64_PRIME: u64 = 0x0000_0100_0000_01b3;
const MIN_TABLE_CAPACITY: usize = 16;

/// Composite lookup key combining a source span `(span_start, span_len)` with
/// its enclosing declaration identifier `parent_decl`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct SpanDeclKey {
    pub span_start: u32,  // Byte offset of the source span start.
    pub span_len: u32,    // Byte length of the source span.
    pub parent_decl: u32, // Enclosing declaration ID disambiguating identical spans.
}

impl SpanDeclKey {
    #[inline]
    pub const fn new(span_start: u32, span_len: u32, parent_decl: u32) -> Self {
        Self {
            span_start,
            span_len,
            parent_decl,
        }
    }

    #[inline]
    pub const fn from_span_range(start: u32, end: u32, parent_decl: u32) -> Self {
        Self {
            span_start: start,
            span_len: end.saturating_sub(start),
            parent_decl,
        }
    }

    /// Computes the 64-bit FNV-1a hash of `(span_start, span_len, parent_decl)`.
    #[inline]
    pub const fn fnv1a_hash(self) -> u64 {
        let mut hash = FNV1A_64_OFFSET_BASIS;
        hash = fnv1a_mix_u32(hash, self.span_start);
        hash = fnv1a_mix_u32(hash, self.span_len);
        fnv1a_mix_u32(hash, self.parent_decl)
    }
}

#[inline]
const fn fnv1a_mix_u32(mut hash: u64, value: u32) -> u64 {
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

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
struct SpanDeclBucket {
    key: SpanDeclKey,
    /// `0` denotes an empty bucket; any nonzero `u32` is a live entry value.
    value: u32,
}

impl SpanDeclBucket {
    const EMPTY: Self = Self {
        key: SpanDeclKey {
            span_start: 0,
            span_len: 0,
            parent_decl: 0,
        },
        value: 0,
    };
}

/// Flat open-addressed FNV-1a hash table mapping [`SpanDeclKey`] to nonzero
/// `u32` declaration/symbol IDs (`0` = empty bucket).
///
/// - Lookup & insertion use power-of-2 bitmasking (`hash & mask`) and linear probing.
/// - Doubles automatically when load exceeds 70% (zero hard caps).
/// - [`Self::reset`] clears only `dirty_buckets` in O(dirty) time, keeping the
///   allocated backing buffer hot in cache across per-machine passes.
#[derive(Debug, Clone)]
pub struct SpanDeclHashTable {
    buckets: Vec<SpanDeclBucket>, // Power-of-two flat table; `value == 0` marks an empty slot.
    dirty_buckets: Vec<u32>, // Indices written since the last `reset()`, enabling O(dirty) clears.
    mask: usize,             // `buckets.len() - 1` for single-cycle bitmask indexing.
    occupied_count: usize,   // Live entry count; kept at or below 70% of `buckets.len()`.
}

impl Default for SpanDeclHashTable {
    fn default() -> Self {
        Self::with_capacity(64)
    }
}

impl SpanDeclHashTable {
    /// Allocates a flat open-addressed table with at least `requested_capacity`
    /// buckets (rounded up to a power of two, minimum 16).
    pub fn with_capacity(requested_capacity: usize) -> Self {
        let capacity = requested_capacity
            .max(MIN_TABLE_CAPACITY)
            .next_power_of_two();
        Self {
            buckets: vec![SpanDeclBucket::EMPTY; capacity],
            dirty_buckets: Vec::with_capacity(capacity.min(256)),
            mask: capacity - 1,
            occupied_count: 0,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.occupied_count
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.occupied_count == 0
    }

    #[inline]
    pub fn capacity(&self) -> usize {
        self.buckets.len()
    }

    #[inline]
    pub fn dirty_bucket_count(&self) -> usize {
        self.dirty_buckets.len()
    }

    /// Looks up `key` in O(1) expected time via FNV-1a + linear probing.
    #[inline]
    pub fn get(&self, key: SpanDeclKey) -> Option<NonZeroU32> {
        let mut probe_slot = (key.fnv1a_hash() as usize) & self.mask;
        loop {
            let bucket = self.buckets[probe_slot];
            if bucket.value == 0 {
                return None;
            }
            if bucket.key == key {
                return NonZeroU32::new(bucket.value);
            }
            probe_slot = (probe_slot + 1) & self.mask;
        }
    }

    /// Convenience lookup returning the raw nonzero `u32` value.
    #[inline]
    pub fn get_u32(&self, key: SpanDeclKey) -> Option<u32> {
        self.get(key).map(NonZeroU32::get)
    }

    /// Inserts or updates `key -> value`, doubling capacity automatically only
    /// when inserting a new key would exceed 70% load. Returns the previous
    /// value if `key` was present.
    pub fn insert(&mut self, key: SpanDeclKey, value: NonZeroU32) -> Option<NonZeroU32> {
        let raw_value = value.get();
        let hash = key.fnv1a_hash() as usize;
        let bucket_len = self.buckets.len();
        let mut probe_slot = hash & self.mask;
        loop {
            let bucket = &mut self.buckets[probe_slot];
            if bucket.value == 0 {
                // Integer cross-multiplication checks the 70% load threshold without division or floats.
                if (self.occupied_count + 1) * 10 > bucket_len * 7 {
                    self.grow();
                    return self.insert_fresh(hash, key, raw_value);
                }
                bucket.key = key;
                bucket.value = raw_value;
                self.dirty_buckets.push(probe_slot as u32);
                self.occupied_count += 1;
                return None;
            }
            if bucket.key == key {
                let previous = NonZeroU32::new(bucket.value);
                bucket.value = raw_value;
                return previous;
            }
            probe_slot = (probe_slot + 1) & self.mask;
        }
    }

    fn insert_fresh(
        &mut self,
        hash: usize,
        key: SpanDeclKey,
        raw_value: u32,
    ) -> Option<NonZeroU32> {
        let mut probe_slot = hash & self.mask;
        loop {
            let bucket = &mut self.buckets[probe_slot];
            if bucket.value == 0 {
                bucket.key = key;
                bucket.value = raw_value;
                self.dirty_buckets.push(probe_slot as u32);
                self.occupied_count += 1;
                return None;
            }
            probe_slot = (probe_slot + 1) & self.mask;
        }
    }

    /// Inserts a raw nonzero `u32` value. Returns `false` if `value == 0`
    /// (reserved as the empty-bucket sentinel).
    #[inline]
    pub fn insert_u32(&mut self, key: SpanDeclKey, value: u32) -> bool {
        let Some(nonzero) = NonZeroU32::new(value) else {
            return false;
        };
        let _ = self.insert(key, nonzero);
        true
    }

    /// Clears all live entries in O(dirty) time while retaining the backing
    /// power-of-2 bucket storage hot in cache.
    pub fn reset(&mut self) {
        if self.occupied_count == 0 {
            return;
        }
        // At 25% or higher occupancy, a contiguous `fill` beats scattering writes through `dirty_buckets`.
        if self.dirty_buckets.len() * 4 >= self.buckets.len() {
            self.buckets.fill(SpanDeclBucket::EMPTY);
        } else {
            for &dirty_slot in &self.dirty_buckets {
                self.buckets[dirty_slot as usize].value = 0;
            }
        }
        self.dirty_buckets.clear();
        self.occupied_count = 0;
    }

    fn grow(&mut self) {
        let new_capacity = self.buckets.len().checked_mul(2).expect("table overflow");
        let new_mask = new_capacity - 1;
        let mut new_buckets = vec![SpanDeclBucket::EMPTY; new_capacity];
        let mut new_dirty = Vec::with_capacity(self.occupied_count);

        for &dirty_slot in &self.dirty_buckets {
            let entry = self.buckets[dirty_slot as usize];
            if entry.value == 0 {
                continue;
            }
            let mut probe_slot = (entry.key.fnv1a_hash() as usize) & new_mask;
            while new_buckets[probe_slot].value != 0 {
                probe_slot = (probe_slot + 1) & new_mask;
            }
            new_buckets[probe_slot] = entry;
            new_dirty.push(probe_slot as u32);
        }

        self.buckets = new_buckets;
        self.dirty_buckets = new_dirty;
        self.mask = new_mask;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;
    use std::time::Instant;

    #[test]
    fn insert_lookup_overwrite_and_reject_zero() {
        let mut table = SpanDeclHashTable::with_capacity(16);
        assert!(table.is_empty());
        assert_eq!(table.capacity(), 16);

        let key_first = SpanDeclKey::new(10, 4, 1);
        let key_second = SpanDeclKey::from_span_range(20, 28, 1);
        let key_missing = SpanDeclKey::new(99, 3, 2);

        assert!(!table.insert_u32(key_first, 0));
        assert!(table.is_empty());

        assert!(table.insert_u32(key_first, 7));
        assert!(table.insert_u32(key_second, 11));
        assert_eq!(table.len(), 2);
        assert_eq!(table.get_u32(key_first), Some(7));
        assert_eq!(table.get_u32(key_second), Some(11));
        assert_eq!(table.get_u32(key_missing), None);

        let previous = table.insert(key_first, NonZeroU32::new(42).unwrap());
        assert_eq!(previous.map(NonZeroU32::get), Some(7));
        assert_eq!(table.len(), 2);
        assert_eq!(table.get_u32(key_first), Some(42));
    }

    #[test]
    fn overwrite_at_load_threshold_does_not_grow_capacity() {
        // Capacity 16 allows 11 entries at 70% load (11 * 10 <= 16 * 7 = 112).
        let mut table = SpanDeclHashTable::with_capacity(16);
        for index in 1..=11u32 {
            assert!(table.insert_u32(SpanDeclKey::new(index * 4, 4, 1), index));
        }
        assert_eq!(table.capacity(), 16);
        assert_eq!(table.len(), 11);

        // Overwriting an existing key must not spuriously double capacity.
        let existing = SpanDeclKey::new(4, 4, 1);
        let prev = table.insert(existing, NonZeroU32::new(99).unwrap());
        assert_eq!(prev.map(NonZeroU32::get), Some(1));
        assert_eq!(table.capacity(), 16);
        assert_eq!(table.len(), 11);
        assert_eq!(table.get_u32(existing), Some(99));

        // Inserting a genuinely new 12th key triggers growth to 32.
        assert!(table.insert_u32(SpanDeclKey::new(48, 4, 1), 12));
        assert_eq!(table.capacity(), 32);
        assert_eq!(table.len(), 12);
        assert_eq!(table.get_u32(existing), Some(99));
        assert_eq!(table.get_u32(SpanDeclKey::new(48, 4, 1)), Some(12));
    }

    #[test]
    fn grows_beyond_seventy_percent_load_without_hard_cap() {
        let mut table = SpanDeclHashTable::with_capacity(16);
        let entry_count = 5_000u32;
        for index in 1..=entry_count {
            let key = SpanDeclKey::new(index * 8, (index % 31) + 1, index % 17);
            assert!(table.insert_u32(key, index));
        }
        assert_eq!(table.len(), entry_count as usize);
        assert!(table.capacity().is_power_of_two());
        assert!(table.capacity() * 7 >= table.len() * 10);

        for index in 1..=entry_count {
            let key = SpanDeclKey::new(index * 8, (index % 31) + 1, index % 17);
            assert_eq!(table.get_u32(key), Some(index));
        }
    }

    #[test]
    fn dirty_reset_clears_all_entries_and_retains_capacity() {
        let mut table = SpanDeclHashTable::with_capacity(4096);
        let initial_capacity = table.capacity();

        for cycle in 0u32..50 {
            for offset in 1u32..=24 {
                let key = SpanDeclKey::new(cycle * 1000 + offset * 4, 4, cycle);
                assert!(table.insert_u32(key, offset));
            }
            assert_eq!(table.len(), 24);
            assert_eq!(table.dirty_bucket_count(), 24);

            for offset in 1u32..=24 {
                let key = SpanDeclKey::new(cycle * 1000 + offset * 4, 4, cycle);
                assert_eq!(table.get_u32(key), Some(offset));
            }

            table.reset();
            assert!(table.is_empty());
            assert_eq!(table.dirty_bucket_count(), 0);
            assert_eq!(table.capacity(), initial_capacity);

            for offset in 1u32..=24 {
                let key = SpanDeclKey::new(cycle * 1000 + offset * 4, 4, cycle);
                assert_eq!(table.get_u32(key), None);
            }
        }
    }

    #[test]
    fn benchmark_dirty_reset_fnv_table_vs_hashmap() {
        let cycles = 2_000u32;
        let entries_per_cycle = 24u32;

        let mut fnv_table = SpanDeclHashTable::with_capacity(4096);
        let mut fnv_checksum = 0u64;
        let fnv_started = Instant::now();
        for cycle in 0..cycles {
            for item in 1..=entries_per_cycle {
                let key = SpanDeclKey::new(cycle * 128 + item * 4, 4, cycle);
                let _ = fnv_table.insert_u32(key, item);
            }
            for item in 1..=entries_per_cycle {
                let key = SpanDeclKey::new(cycle * 128 + item * 4, 4, cycle);
                fnv_checksum =
                    fnv_checksum.wrapping_add(u64::from(fnv_table.get_u32(key).unwrap()));
            }
            fnv_table.reset();
        }
        let fnv_elapsed = fnv_started.elapsed();

        let mut std_map: HashMap<SpanDeclKey, u32> = HashMap::with_capacity(4096);
        let mut map_checksum = 0u64;
        let map_started = Instant::now();
        for cycle in 0..cycles {
            for item in 1..=entries_per_cycle {
                let key = SpanDeclKey::new(cycle * 128 + item * 4, 4, cycle);
                std_map.insert(key, item);
            }
            for item in 1..=entries_per_cycle {
                let key = SpanDeclKey::new(cycle * 128 + item * 4, 4, cycle);
                map_checksum = map_checksum.wrapping_add(u64::from(*std_map.get(&key).unwrap()));
            }
            std_map.clear();
        }
        let map_elapsed = map_started.elapsed();

        assert_eq!(fnv_checksum, map_checksum);
        eprintln!(
            "FNV_BENCH ({cycles}x{entries_per_cycle} on 4096 cap): fnv_dirty_reset={}us std_hashmap_clear={}us",
            fnv_elapsed.as_micros(),
            map_elapsed.as_micros()
        );
    }
}
