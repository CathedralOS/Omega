//! Advisory readback of scalar, SIMD and pair transfers. Keep unclassified
//! memory encodings visible. These counts are never used to verify effects.

// Scans emitted A64 instruction words to summarize load/store widths, stack and
// zero stores, adjacent repeat candidates, and contiguous single-base byte coverage.

#[derive(Default, Debug, PartialEq, Eq)]
pub struct Transfers {
    /// Buckets by total bytes transferred per instruction, from 1 to 32.
    pub loads: [u64; 6], // Bucket `k` counts transfers of `1 << k` bytes (1, 2, 4, 8, 16, 32)
    pub stores: [u64; 6],  // Same power-of-two width buckets as `loads`
    pub stack_stores: u64, // Stores whose base register is SP (register 31)
    pub zero_stores: u64,  // Scalar/pair stores reading XZR/WZR (not vector v31)
    /// Adjacent identical stores or a load stored straight back in place.
    /// These are review sites only. A write may be externally observable.
    pub repeat_candidates: u64,
    /// Known only for one uninterrupted group of fixed-offset stores.
    pub distinct_bytes: Option<u64>,
    /// Local backwards branches covering a zero store. A static loop
    /// candidate does not establish the number of iterations.
    pub zero_backedges: u64,
    pub unclassified: u64, // Words matching the A64 load/store major opcode that `transfer` does not decode
}

const INLINE_RANGE_CAPACITY: usize = 16;

// Avoids a heap allocation for the common case of <= 16 fixed-offset stores in a burst.
enum StoreRangeBuffer {
    Inline {
        entries: [(i64, i64); INLINE_RANGE_CAPACITY],
        len: usize,
    },
    Heap(Vec<(i64, i64)>),
}

impl StoreRangeBuffer {
    const fn new() -> Self {
        Self::Inline {
            entries: [(0, 0); INLINE_RANGE_CAPACITY],
            len: 0,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        match self {
            Self::Inline { len, .. } => *len == 0,
            Self::Heap(vec) => vec.is_empty(),
        }
    }

    #[inline]
    fn push(&mut self, range: (i64, i64)) {
        match self {
            Self::Inline { entries, len } => {
                if *len < INLINE_RANGE_CAPACITY {
                    entries[*len] = range;
                    *len += 1;
                } else {
                    let mut vec = Vec::with_capacity(INLINE_RANGE_CAPACITY * 2);
                    vec.extend_from_slice(entries);
                    vec.push(range);
                    *self = Self::Heap(vec);
                }
            }
            Self::Heap(vec) => vec.push(range),
        }
    }

    #[inline]
    fn as_mut_slice(&mut self) -> &mut [(i64, i64)] {
        match self {
            Self::Inline { entries, len } => &mut entries[..*len],
            Self::Heap(vec) => vec.as_mut_slice(),
        }
    }
}

impl Transfers {
    pub fn inspect(bytes: &[u8]) -> Option<Self> {
        let (words, tail) = bytes.as_chunks::<4>();
        if !tail.is_empty() {
            return None;
        }
        let mut totals = Self::default();
        let mut ranges = StoreRangeBuffer::new();
        let mut last = None;
        let mut last_zero = None;
        let mut previous_word = None;
        let mut one_base = true;
        for (word_index, word) in words.iter().enumerate() {
            let word = u32::from_le_bytes(*word);
            let prior = previous_word.replace(word);
            if word & 0x0a00_0000 != 0x0800_0000 {
                if let Some(distance) = backward_distance(word)
                    && last_zero
                        .is_some_and(|at| word_index - at <= distance && distance <= word_index)
                {
                    totals.zero_backedges += 1;
                }
                continue;
            }
            let Some((load, bucket, zero)) = transfer(word) else {
                totals.unclassified += 1;
                continue;
            };
            if load {
                totals.loads[bucket] += 1;
            } else {
                totals.stores[bucket] += 1;
                if zero {
                    last_zero = Some(word_index);
                }
                let base = (word >> 5) & 31;
                let width = 1_i64 << bucket;
                one_base &= last.is_none_or(|prev| prev == (word_index, base));
                last = Some((word_index + 1, base));
                if one_base && totals.unclassified == 0 {
                    if word & 0x3b00_0000 == 0x3900_0000 {
                        let offset = i64::from((word >> 10) & 4095) * width;
                        ranges.push((offset, offset + width));
                    } else if word & 0x3b80_0000 == 0x2900_0000 {
                        let offset = i64::from(((word << 10) as i32) >> 25) * (width / 2);
                        ranges.push((offset, offset + width));
                    } else {
                        one_base = false;
                    }
                }
                if prior.is_some_and(|prev| repeats(prev, word)) {
                    totals.repeat_candidates += 1;
                }
                totals.stack_stores += u64::from(base == 31);
                totals.zero_stores += u64::from(zero);
            }
        }
        if one_base && totals.unclassified == 0 && !ranges.is_empty() {
            let slice = ranges.as_mut_slice();
            if !slice.is_sorted() {
                slice.sort_unstable();
            }
            let mut end = i64::MIN;
            let mut unique = 0;
            for &(range_start, range_end) in slice.iter() {
                unique += (range_end - range_start.max(end)).max(0) as u64;
                end = end.max(range_end);
            }
            totals.distinct_bytes = Some(unique);
        }
        Some(totals)
    }
}

// Decodes negative PC-relative word offsets for A64 B (imm26), B.cond/CBZ/CBNZ (imm19), and TBZ/TBNZ (imm14).
fn backward_distance(word: u32) -> Option<usize> {
    let delta = if word & 0xfc00_0000 == 0x1400_0000 {
        ((word << 6) as i32) >> 6
    } else if word & 0xff00_0010 == 0x5400_0000 || word & 0x7e00_0000 == 0x3400_0000 {
        ((word << 8) as i32) >> 13
    } else if word & 0x7e00_0000 == 0x3600_0000 {
        ((word << 13) as i32) >> 18
    } else {
        return None;
    };
    (delta < 0).then_some(delta.unsigned_abs() as usize)
}

fn repeats(previous: u32, store: u32) -> bool {
    // Unsigned offsets and non-updating pairs have a stable effective address.
    let pair = store & 0x3b80_0000 == 0x2900_0000;
    if !pair && store & 0x3b00_0000 != 0x3900_0000 {
        return false;
    }
    if previous == store {
        return true;
    }
    if previous != store | (1 << 22) {
        return false;
    }
    if store & (1 << 26) != 0 {
        return true;
    }
    // A load into the base changes the following address. Loading into
    // XZR discards the value, so the following store writes a fresh zero.
    let retains = |register: u32| register != 31 && register != (store >> 5) & 31;
    retains(store & 31) && (!pair || retains((store >> 10) & 31))
}

fn transfer(word: u32) -> Option<(bool, usize, bool)> {
    let vector = word & (1 << 26) != 0;
    let zero = !vector && word & 31 == 31;
    let size = (word >> 30) as usize;
    match word & 0x3b00_0000 {
        // Pair address modes include non-temporal, pre- and post-indexed.
        0x2800_0000 | 0x2900_0000 => {
            let load = word & (1 << 22) != 0;
            let bucket = match (vector, size) {
                (true, 0..=2) => size + 3,
                (false, 0) => 3,
                (false, 1) if load => 3, // LDPSW
                (false, 2) => 4,
                _ => return None,
            };
            Some((load, bucket, zero && (word >> 10) & 31 == 31))
        }
        0x3900_0000 | 0x3800_0000 => {
            // Exclude atomic and authenticated forms from the register offset class.
            if word & (1 << 24) == 0 && word & (1 << 21) != 0 && word & 0xc00 != 0x800 {
                return None;
            }
            let opcode = (word >> 22) & 3;
            if vector && opcode >= 2 {
                return (size == 0).then_some((opcode == 3, 4, false));
            }
            if (size == 3 && opcode >= 2) || (size == 2 && opcode == 3) {
                return None;
            }
            Some((opcode != 0, size, zero))
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn count(words: &[u32]) -> Transfers {
        Transfers::inspect(
            &words
                .iter()
                .flat_map(|word| word.to_le_bytes())
                .collect::<Vec<_>>(),
        )
        .unwrap()
    }

    #[test]
    fn flags_same_address_only_without_intervening_writes_or_writeback() {
        assert_eq!(
            count(&[0xf940_0020, 0xf900_0020, 0xf900_0020]).repeat_candidates,
            2
        );
        for pair in [
            [0xf940_0000, 0xf900_0000],
            [0xf840_8420, 0xf800_8420],
            [0xf940_003f, 0xf900_003f],
            [0xf940_0020, 0xf900_0420],
        ] {
            assert_eq!(count(&pair).repeat_candidates, 0);
        }
    }

    #[test]
    fn distinct_ranges_require_one_stable_base_and_backedges_are_local() {
        let inspection = count(&[0xa93f_7c1f, 0xa900_7c1f, 0xa900_7c1f, 0x54ff_ffa1]);
        assert_eq!(inspection.distinct_bytes, Some(32));
        assert_eq!(inspection.zero_backedges, 1);
        assert_eq!(count(&[0xb900_0020, 0xb900_0040]).distinct_bytes, None);
        assert_eq!(
            count(&[0xb900_0020, 0x9100_1021, 0xb900_0020]).distinct_bytes,
            None
        );
    }

    #[test]
    fn same_payload_different_store_widths() {
        assert_eq!(count(&[0xb900_0020; 16]).stores, [0, 0, 16, 0, 0, 0]);
        assert_eq!(count(&[0xa900_0440; 4]).stores, [0, 0, 0, 0, 4, 0]);
    }

    #[test]
    fn preserves_unknowns_and_distinguishes_zero_register_from_vector_31() {
        let row = count(&[
            0xa900_7fff,
            0xad00_7fff,
            0x3d80_0020,
            0xf840_8420,
            0x39c0_0020,
            0x3940_0020,
            0xd65f_03c0,
            0xc85f_7c20,
            0xf980_0020,
        ]);
        assert_eq!(row.loads, [2, 0, 0, 1, 0, 0]);
        assert_eq!(row.stores, [0, 0, 0, 0, 2, 1]);
        assert_eq!(
            (row.stack_stores, row.zero_stores, row.unclassified),
            (2, 1, 2)
        );
        assert_eq!(Transfers::inspect(&[0, 1]), None);
    }

    #[test]
    fn inline_and_spilled_store_bursts_compute_exact_distinct_bytes() {
        // 16 ascending 8-byte stores (`str x0, [x1, #(i*8)]`): inline fast path + already-sorted.
        let ascending: Vec<u32> = (0u32..16)
            .map(|store_index| 0xf900_0020 | (store_index << 10))
            .collect();
        let asc = count(&ascending);
        assert_eq!(asc.stores, [0, 0, 0, 16, 0, 0]);
        assert_eq!(asc.distinct_bytes, Some(128));

        // 48 descending 8-byte stores with duplicates (24 unique slots -> 192 distinct bytes):
        // spills past INLINE_RANGE_CAPACITY and exercises unsorted sort_unstable + dedup union.
        let mut descending = Vec::with_capacity(48);
        for store_index in (0u32..24).rev() {
            let word = 0xf900_0020 | (store_index << 10);
            descending.push(word);
            descending.push(word);
        }
        let desc = count(&descending);
        assert_eq!(desc.stores, [0, 0, 0, 48, 0, 0]);
        assert_eq!(desc.repeat_candidates, 24);
        assert_eq!(desc.distinct_bytes, Some(192));
    }
}
