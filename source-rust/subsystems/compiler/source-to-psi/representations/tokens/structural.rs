//! One bit per **token**, after lexical fixups. Punctuation inside comments,
//! string literals and compound operators cannot appear as a delimiter here.

use crate::{CompactTokenKind, KeywordKind, PunctuationKind, TokenStream};

const fn punctuation(kind: PunctuationKind) -> u8 {
    CompactTokenKind::encode_punctuation(kind)
}

const OPEN: u8 = punctuation(PunctuationKind::LeftBrace);
const CLOSE: u8 = punctuation(PunctuationKind::RightBrace);
const _: () = {
    assert!(punctuation(PunctuationKind::LeftBracket) == OPEN + 1);
    assert!(punctuation(PunctuationKind::LeftParen) == OPEN + 2);
    assert!(punctuation(PunctuationKind::RightBracket) == CLOSE + 1);
    assert!(punctuation(PunctuationKind::RightParen) == CLOSE + 2);
};
const STOPS: [u8; 8] = [
    punctuation(PunctuationKind::Less),
    punctuation(PunctuationKind::Greater),
    punctuation(PunctuationKind::Comma),
    punctuation(PunctuationKind::Semicolon),
    punctuation(PunctuationKind::Arrow),
    punctuation(PunctuationKind::AndAnd),
    punctuation(PunctuationKind::PipePipe),
    CompactTokenKind::encode_keyword(KeywordKind::Match),
];

/// Compile-time 128-byte class lookup table for `CompactTokenKind` values (`0..128`):
/// - `0x00`: non-structural token
/// - `0x80`: closing delimiter or structural stop (`any = 1, opens = 0`)
/// - `0xC0`: opening delimiter (`any = 1, opens = 1`; doubling yields `0x80` in bit 7)
#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[repr(align(64))]
struct ClassTable128([u8; 128]);

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
static STRUCTURAL_CLASS_128: ClassTable128 = {
    let mut table = [0u8; 128];
    let mut code = 0usize;
    while code < 128 {
        let raw = code as u8;
        if raw >= OPEN && raw <= OPEN + 2 {
            table[code] = 0xC0;
        } else if TokenStructure::indexes_code(raw) {
            table[code] = 0x80;
        }
        code += 1;
    }
    ClassTable128(table)
};

#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
struct Word {
    any: u64,
    opens: u64,
}

/// Zero-overhead streaming iterator over structural token positions in a bounded cursor range.
pub struct StructuralEvents<'a> {
    words: &'a [Word],
    next_word: usize,
    end: usize,
    base: usize,
    bits: u64,
    opens: u64,
}

impl Iterator for StructuralEvents<'_> {
    type Item = (usize, bool);

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        while self.bits == 0 {
            let word = *self.words.get(self.next_word)?;
            self.base += 64;
            self.next_word += 1;
            let high = u64::MAX >> (self.base + 64).saturating_sub(self.end);
            self.bits = word.any & high;
            self.opens = word.opens;
        }
        let bit = self.bits.trailing_zeros();
        let opens = ((self.opens >> bit) & 1) != 0;
        self.bits &= self.bits - 1;
        Some((self.base + bit as usize, opens))
    }
}

/// Worker-owned structural columns in the same token coordinates as [`TokenStream`].
///
/// The terminal byte of a lossless token is already the next token's start; trivia-compacted
/// streams store exact exclusive token byte ends in `ends` alongside the 2-bit/token structural
/// bitmasks (`any`, `opens`) in `words`.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct TokenStructure {
    words: Vec<Word>,
    ends: Vec<u32>,
    compacted: bool,
}

impl TokenStructure {
    /// Returns `true` iff `code` is classified into the structural event bitmasks.
    #[inline(always)]
    pub const fn indexes_code(code: u8) -> bool {
        (code >= OPEN && code <= OPEN + 2)
            || (code >= CLOSE && code <= CLOSE + 2)
            || code == STOPS[0]
            || code == STOPS[1]
            || code == STOPS[2]
            || code == STOPS[3]
            || code == STOPS[4]
            || code == STOPS[5]
            || code == STOPS[6]
            || code == STOPS[7]
    }

    /// Indexes a lossless [`TokenStream`] whose adjacent starts already delimit every token.
    pub fn index_lossless(&mut self, tokens: &TokenStream<'_>) {
        self.compacted = false;
        self.ends.clear();
        self.index_kinds(tokens.kinds_raw());
    }

    /// Marks this structure as backing a trivia-compacted token stream and returns mutable access
    /// to its exact exclusive byte-end column for Stage 00 compaction.
    #[inline(always)]
    pub fn begin_compacted(&mut self) -> &mut Vec<u32> {
        self.compacted = true;
        &mut self.ends
    }

    /// Clears structural words and token ends while retaining backing allocations.
    pub fn clear(&mut self) {
        self.words.clear();
        self.ends.clear();
        self.compacted = false;
    }

    /// Returns the exact exclusive token byte ends for a compacted stream, or empty when lossless.
    #[inline(always)]
    pub fn ends(&self) -> &[u32] {
        &self.ends
    }

    /// Classifies 64 compact token kinds at a time using host SIMD into `any`/`opens` bitmasks.
    pub fn index_kinds(&mut self, kinds: &[u8]) {
        self.words.clear();
        let word_count = kinds.len().div_ceil(64);
        if word_count == 0 {
            return;
        }
        self.words.reserve(word_count);
        let (blocks, tail) = kinds.as_chunks::<64>();
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("avx512vbmi")
                && std::is_x86_feature_detected!("avx512bw")
            {
                // SAFETY: AVX-512 VBMI and BW were verified at runtime above.
                unsafe { index_kinds_avx512_vbmi(blocks, tail, &mut self.words) };
            } else if std::is_x86_feature_detected!("avx2") {
                // SAFETY: AVX2 was verified at runtime above.
                unsafe { index_kinds_avx2(blocks, tail, &mut self.words) };
            } else {
                // SAFETY: SSE2 is baseline on x86-64.
                unsafe { index_kinds_sse2(blocks, tail, &mut self.words) };
            }
        }
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        {
            // SAFETY: NEON is mandatory on little-endian AArch64.
            unsafe { index_kinds_neon(blocks, tail, &mut self.words) };
        }
        #[cfg(not(any(
            target_arch = "x86_64",
            all(target_arch = "aarch64", target_endian = "little")
        )))]
        {
            let _ = (blocks, tail);
            compile_error!(
                "tokens structural indexing requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
            );
        }
    }

    /// Returns `true` when paired with a trivia-compacted stream whose spans use `ends`.
    #[inline(always)]
    pub fn compacted(&self) -> bool {
        self.compacted
    }

    /// Recover the exact span end even when trivia separates semantic tokens.
    /// For lossless streams, `starts[index + 1]` is already the exclusive byte end.
    #[inline(always)]
    pub fn token_end(&self, starts: &[u32], index: usize) -> usize {
        if self.compacted {
            self.ends[index] as usize
        } else {
            starts[index + 1] as usize
        }
    }

    /// Yield raw token positions in a bounded cursor. Mask away the partial
    /// words at either end without changing the underlying stream.
    #[inline(always)]
    pub fn events(&self, start: usize, end: usize) -> StructuralEvents<'_> {
        if start >= end {
            return StructuralEvents {
                words: &[],
                next_word: 0,
                end: 0,
                base: 0,
                bits: 0,
                opens: 0,
            };
        }
        let first = start / 64;
        let last = end.div_ceil(64);
        let words = &self.words[first..last];
        let base = first * 64;
        let first_word = words[0];
        let low = u64::MAX << (start - base);
        let high = u64::MAX >> (base + 64).saturating_sub(end);
        StructuralEvents {
            words,
            next_word: 1,
            end,
            base,
            bits: first_word.any & low & high,
            opens: first_word.opens,
        }
    }
}

#[cfg(any(
    target_arch = "x86_64",
    all(target_arch = "aarch64", target_endian = "little")
))]
#[inline(always)]
fn padded_tail_block(tail: &[u8]) -> [u8; 64] {
    let mut padded = [CompactTokenKind::IDENTIFIER; 64];
    padded[..tail.len()].copy_from_slice(tail);
    padded
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512vbmi,avx512bw")]
unsafe fn index_kinds_avx512_vbmi(blocks: &[[u8; 64]], tail: &[u8], out: &mut Vec<Word>) {
    use std::arch::x86_64::*;
    // SAFETY: Caller verified AVX-512 VBMI + BW; `STRUCTURAL_CLASS_128` is 128 bytes
    // and every `block` has 64 accessible bytes.
    unsafe {
        let table_ptr = STRUCTURAL_CLASS_128.0.as_ptr();
        let table_lo = _mm512_loadu_si512(table_ptr.cast());
        let table_hi = _mm512_loadu_si512(table_ptr.add(64).cast());
        let classify_block = |block: &[u8; 64]| -> Word {
            let lanes = _mm512_loadu_si512(block.as_ptr().cast());
            let valid = !_mm512_movepi8_mask(lanes);
            let classified = _mm512_permutex2var_epi8(table_lo, lanes, table_hi);
            let any = _mm512_movepi8_mask(classified) & valid;
            let opens = _mm512_movepi8_mask(_mm512_add_epi8(classified, classified)) & valid;
            Word { any, opens }
        };
        for block in blocks {
            out.push(classify_block(block));
        }
        if !tail.is_empty() {
            let padded = padded_tail_block(tail);
            out.push(classify_block(&padded));
        }
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn index_kinds_avx2(blocks: &[[u8; 64]], tail: &[u8], out: &mut Vec<Word>) {
    use std::arch::x86_64::*;
    // SAFETY: Caller verified AVX2; every `block` has two complete 32-byte halves.
    unsafe {
        let open_base = _mm256_set1_epi8(OPEN as i8);
        let close_base = _mm256_set1_epi8(CLOSE as i8);
        let range_limit = _mm256_set1_epi8(2);
        let zero = _mm256_setzero_si256();
        let stop_vectors = [
            _mm256_set1_epi8(STOPS[0] as i8),
            _mm256_set1_epi8(STOPS[1] as i8),
            _mm256_set1_epi8(STOPS[2] as i8),
            _mm256_set1_epi8(STOPS[3] as i8),
            _mm256_set1_epi8(STOPS[4] as i8),
            _mm256_set1_epi8(STOPS[5] as i8),
            _mm256_set1_epi8(STOPS[6] as i8),
            _mm256_set1_epi8(STOPS[7] as i8),
        ];
        let classify_half = |ptr: *const u8| -> (u32, u32) {
            let lanes = _mm256_loadu_si256(ptr.cast());
            let open_vec = _mm256_cmpeq_epi8(
                _mm256_subs_epu8(_mm256_sub_epi8(lanes, open_base), range_limit),
                zero,
            );
            let close_vec = _mm256_cmpeq_epi8(
                _mm256_subs_epu8(_mm256_sub_epi8(lanes, close_base), range_limit),
                zero,
            );
            let mut any_vec = _mm256_or_si256(open_vec, close_vec);
            for stop_vec in stop_vectors {
                any_vec = _mm256_or_si256(any_vec, _mm256_cmpeq_epi8(lanes, stop_vec));
            }
            (
                _mm256_movemask_epi8(any_vec) as u32,
                _mm256_movemask_epi8(open_vec) as u32,
            )
        };
        let classify_block = |block: &[u8; 64]| -> Word {
            let (any_lo, open_lo) = classify_half(block.as_ptr());
            let (any_hi, open_hi) = classify_half(block.as_ptr().add(32));
            Word {
                any: (any_lo as u64) | ((any_hi as u64) << 32),
                opens: (open_lo as u64) | ((open_hi as u64) << 32),
            }
        };
        for block in blocks {
            out.push(classify_block(block));
        }
        if !tail.is_empty() {
            let padded = padded_tail_block(tail);
            out.push(classify_block(&padded));
        }
    }
}

#[cfg(target_arch = "x86_64")]
unsafe fn index_kinds_sse2(blocks: &[[u8; 64]], tail: &[u8], out: &mut Vec<Word>) {
    use std::arch::x86_64::*;
    // SAFETY: SSE2 is baseline on x86-64; every `block` has four complete 16-byte groups.
    unsafe {
        let open_base = _mm_set1_epi8(OPEN as i8);
        let close_base = _mm_set1_epi8(CLOSE as i8);
        let range_limit = _mm_set1_epi8(2);
        let zero = _mm_setzero_si128();
        let stop_vectors = [
            _mm_set1_epi8(STOPS[0] as i8),
            _mm_set1_epi8(STOPS[1] as i8),
            _mm_set1_epi8(STOPS[2] as i8),
            _mm_set1_epi8(STOPS[3] as i8),
            _mm_set1_epi8(STOPS[4] as i8),
            _mm_set1_epi8(STOPS[5] as i8),
            _mm_set1_epi8(STOPS[6] as i8),
            _mm_set1_epi8(STOPS[7] as i8),
        ];
        let classify_block = |block: &[u8; 64]| -> Word {
            let mut any = 0u64;
            let mut opens = 0u64;
            for (group_index, group) in block.as_chunks::<16>().0.iter().enumerate() {
                let lanes = _mm_loadu_si128(group.as_ptr().cast());
                let open_vec = _mm_cmpeq_epi8(
                    _mm_subs_epu8(_mm_sub_epi8(lanes, open_base), range_limit),
                    zero,
                );
                let close_vec = _mm_cmpeq_epi8(
                    _mm_subs_epu8(_mm_sub_epi8(lanes, close_base), range_limit),
                    zero,
                );
                let mut any_vec = _mm_or_si128(open_vec, close_vec);
                for stop_vec in stop_vectors {
                    any_vec = _mm_or_si128(any_vec, _mm_cmpeq_epi8(lanes, stop_vec));
                }
                let shift = group_index * 16;
                any |= (_mm_movemask_epi8(any_vec) as u64) << shift;
                opens |= (_mm_movemask_epi8(open_vec) as u64) << shift;
            }
            Word { any, opens }
        };
        for block in blocks {
            out.push(classify_block(block));
        }
        if !tail.is_empty() {
            let padded = padded_tail_block(tail);
            out.push(classify_block(&padded));
        }
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
unsafe fn index_kinds_neon(blocks: &[[u8; 64]], tail: &[u8], out: &mut Vec<Word>) {
    use std::arch::aarch64::*;
    // SAFETY: AArch64 hosted targets provide NEON. `STRUCTURAL_CLASS_128` has 128 bytes
    // and every `block` has four 16-byte groups.
    unsafe {
        let table_ptr = STRUCTURAL_CLASS_128.0.as_ptr();
        let table_lo = uint8x16x4_t(
            vld1q_u8(table_ptr),
            vld1q_u8(table_ptr.add(16)),
            vld1q_u8(table_ptr.add(32)),
            vld1q_u8(table_ptr.add(48)),
        );
        let table_hi = uint8x16x4_t(
            vld1q_u8(table_ptr.add(64)),
            vld1q_u8(table_ptr.add(80)),
            vld1q_u8(table_ptr.add(96)),
            vld1q_u8(table_ptr.add(112)),
        );
        let sixty_four = vdupq_n_u8(64);
        let weights = vld1q_u8([1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128].as_ptr());
        let classify_block = |block: &[u8; 64]| -> Word {
            let mut any = 0u64;
            let mut opens = 0u64;
            for (group_index, group) in block.as_chunks::<16>().0.iter().enumerate() {
                let lanes = vld1q_u8(group.as_ptr());
                let low_hits = vqtbl4q_u8(table_lo, lanes);
                let high_hits = vqtbl4q_u8(table_hi, vsubq_u8(lanes, sixty_four));
                let classified = vorrq_u8(low_hits, high_hits);
                let any_vec = vcltzq_s8(vreinterpretq_s8_u8(classified));
                let open_vec = vcltzq_s8(vreinterpretq_s8_u8(vaddq_u8(classified, classified)));
                let masked_any = vandq_u8(any_vec, weights);
                let masked_open = vandq_u8(open_vec, weights);
                let step_1 = vpaddq_u8(masked_any, masked_open);
                let step_2 = vpaddq_u8(step_1, step_1);
                let step_3 = vpaddq_u8(step_2, step_2);
                let packed = vgetq_lane_u32::<0>(vreinterpretq_u32_u8(step_3));
                let shift = group_index * 16;
                any |= ((packed & 0xFFFF) as u64) << shift;
                opens |= ((packed >> 16) as u64) << shift;
            }
            Word { any, opens }
        };
        for block in blocks {
            out.push(classify_block(block));
        }
        if !tail.is_empty() {
            let padded = padded_tail_block(tail);
            out.push(classify_block(&padded));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simd_classification_matches_every_compact_code_and_preserves_allocation_on_reuse() {
        let mut kinds = Vec::with_capacity(256);
        for code in 0u8..=255 {
            kinds.push(code);
        }
        let mut structure = TokenStructure::default();
        structure.index_kinds(&kinds);
        let allocation = structure.words.as_ptr();

        for start in [0, 1, 63, 64, 65, 128, 255, 256] {
            for end in [0, 1, 63, 64, 65, 128, 255, 256] {
                let expected = if start >= end {
                    Vec::new()
                } else {
                    (start..end)
                        .filter_map(|position| {
                            let code = kinds[position];
                            let opens = (OPEN..=OPEN + 2).contains(&code);
                            TokenStructure::indexes_code(code).then_some((position, opens))
                        })
                        .collect()
                };
                let actual: Vec<_> = structure.events(start, end).collect();
                assert_eq!(actual, expected, "{start}..{end}");
            }
        }

        #[cfg(target_arch = "x86_64")]
        {
            let (blocks, tail) = kinds.as_chunks::<64>();
            let mut sse2_words = Vec::new();
            // SAFETY: SSE2 is baseline on x86-64.
            unsafe { index_kinds_sse2(blocks, tail, &mut sse2_words) };
            assert_eq!(sse2_words, structure.words, "SSE2 mismatch");

            if std::is_x86_feature_detected!("avx2") {
                let mut avx2_words = Vec::new();
                // SAFETY: AVX2 was verified above.
                unsafe { index_kinds_avx2(blocks, tail, &mut avx2_words) };
                assert_eq!(avx2_words, structure.words, "AVX2 mismatch");
            }
            if std::is_x86_feature_detected!("avx512vbmi")
                && std::is_x86_feature_detected!("avx512bw")
            {
                let mut avx512_words = Vec::new();
                // SAFETY: AVX-512 VBMI and BW were verified above.
                unsafe { index_kinds_avx512_vbmi(blocks, tail, &mut avx512_words) };
                assert_eq!(avx512_words, structure.words, "AVX-512 VBMI mismatch");
            }
        }

        structure.clear();
        assert!(!structure.compacted());
        assert!(structure.ends().is_empty());
        structure.begin_compacted().extend_from_slice(&[1, 5, 6]);
        assert!(structure.compacted());
        assert_eq!(structure.token_end(&[0, 2, 5, 6], 1), 5);
        structure.index_kinds(&[OPEN, CompactTokenKind::IDENTIFIER, CLOSE]);
        assert_eq!(structure.words.as_ptr(), allocation);
        assert_eq!(
            structure.events(0, 3).collect::<Vec<_>>(),
            vec![(0, true), (2, false)]
        );

        structure.clear();
        let _ = structure.begin_compacted();
        assert!(structure.compacted());
        assert!(structure.ends().is_empty());
    }
}
