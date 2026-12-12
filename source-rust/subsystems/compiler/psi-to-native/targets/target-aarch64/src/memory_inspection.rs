//! Advisory readback of scalar, SIMD and pair transfers. Keep unclassified
//! memory encodings visible. These counts are never used to verify effects.

#[derive(Default, Debug, PartialEq, Eq)]
pub struct Transfers {
    /// Buckets by total bytes transferred per instruction, from 1 to 32.
    pub loads: [u64; 6],
    pub stores: [u64; 6],
    pub stack_stores: u64,
    pub zero_stores: u64,
    pub unclassified: u64,
}

impl Transfers {
    pub fn inspect(bytes: &[u8]) -> Option<Self> {
        let (words, tail) = bytes.as_chunks::<4>();
        if !tail.is_empty() {
            return None;
        }
        let mut totals = Self::default();
        for word in words {
            let word = u32::from_le_bytes(*word);
            if word & 0x0a00_0000 != 0x0800_0000 {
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
                totals.stack_stores += u64::from((word >> 5) & 31 == 31);
                totals.zero_stores += u64::from(zero);
            }
        }
        Some(totals)
    }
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
            let op = (word >> 22) & 3;
            if vector && op >= 2 {
                return (size == 0).then_some((op == 3, 4, false));
            }
            if (size == 3 && op >= 2) || (size == 2 && op == 3) {
                return None;
            }
            Some((op != 0, size, zero))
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
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<_>>(),
        )
        .unwrap()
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
}
