// Stage 00 x86-64 AVX2 + BMI1/BMI2/POPCNT Pass 2a (bitmask compaction) and Pass 2b (compact
// token kind classification).
//
// Pass 2a (`compact_masks_raw_avx2`) expands each non-zero 64-byte chunk bitmask byte-by-byte
// using branchless 256-bit `vpmovzxbd` over `COMPACT_SHUFFLE_LUT` plus hardware `popcnt`
// pointer advances (`~10.6 GiB/s` 1T on Coffee Lake, ~3.3x faster than 128-bit SSSE3).
//
// Pass 2b (`fill_kinds_avx2`) classifies 8 tokens per iteration with zero data-dependent branches
// in the hot loop:
// - `FAST_DISPATCH_REV[first_byte]` packs `base_kind` (bits `0..=7`), reversed exact length
//   bits `31 - len` for keywords and non-special 2-byte punctuation (bits `12..=29`), and the
//   `SPECIAL_WIDE_FIRST` flag in bit `31`.
// - Because every token has `len >= 1`, `vpsllvd(meta, min(len, 19))` always shifts bit `31`
//   off the top and shifts `base_kind` to at most bit `26 < 31`, so one `vmovmskps` extracts the
//   exact `prefix_mask` while `vmovmskps(meta & (len > 1))` extracts the exact `special_mask`.
// - `vpshufb + vpunpckldq + vmovq` writes all 8 default `base_kind` bytes in one 64-bit store.
// - Pending prefix (~12.9%) and special (~3.4%) indices compact branchlessly via `vpmovzxbd`
//   into 512-token L1-hot stack buffers and drain in tight loops (2-wide unrolled BMI2 `shlx`
//   prefix lookup + inline fast path for `//`, `..`, `<=`, `<<`, and decimal/hex integers).

#![allow(unsafe_code)]

use std::arch::x86_64::*;

use tokens::{CompactTokenKind, KeywordKind, PunctuationKind};

use crate::compact_prefixes::{FAST_TOKEN_KIND_U8, SPECIAL_WIDE_FIRST};
use crate::simd::COMPACT_SHUFFLE_LUT;

const DISPATCH_CAP_LEN: usize = 19;
const BLOCK_TOKEN_LIMIT: usize = 512;

#[repr(align(64))]
struct DispatchTable([u32; 256]);

/// Zero-overlap reversed-bit per-first-byte dispatch table (`1 KiB`, 16 L1d lines):
/// - bits `0..=7`: `FAST_TOKEN_KIND_U8[byte]` (final kind for 1-byte tokens, whitespace, and
///   every identifier whose `(first_byte, length)` cannot match any keyword)
/// - bits `12..=29`: bit `31 - len` (`len in 2..=18`) for keywords and non-special 2-byte punct
/// - bit  `31`:      `1` iff `SPECIAL_WIDE_FIRST[byte] != 0` (`"`, `0..=9`, `/`, `.`, `<`)
static FAST_DISPATCH_REV: DispatchTable = {
    let mut table = [0u32; 256];
    let mut byte_index = 0usize;
    while byte_index < 256 {
        let base_kind = FAST_TOKEN_KIND_U8[byte_index] as u32;
        assert!(base_kind < 0x80, "CompactTokenKind must fit in 7 bits");
        let mut entry = base_kind;
        if SPECIAL_WIDE_FIRST[byte_index] != 0 {
            entry |= 1u32 << 31;
        }
        table[byte_index] = entry;
        byte_index += 1;
    }

    let mut keywords = KeywordKind::IN_CODE_ORDER;
    while let [keyword, rest @ ..] = keywords {
        let spelling = keyword.lexeme().as_bytes();
        let length = spelling.len();
        assert!(
            length >= 2 && length < DISPATCH_CAP_LEN,
            "keyword length out of AVX2 dispatch bitmask range"
        );
        let first = spelling[0] as usize;
        assert!(
            SPECIAL_WIDE_FIRST[first] == 0,
            "keyword cannot start with a special wide byte"
        );
        table[first] |= 1u32 << (31 - length);
        keywords = rest;
    }

    let mut punctuation = PunctuationKind::IN_CODE_ORDER;
    while let [kind, rest @ ..] = punctuation {
        let spelling = kind.lexeme().as_bytes();
        let first = spelling[0] as usize;
        if spelling.len() >= 2 && SPECIAL_WIDE_FIRST[first] == 0 {
            assert!(
                spelling.len() == 2,
                "non-special multi-byte punctuation must have length 2"
            );
            table[first] |= 1u32 << (31 - 2);
        }
        punctuation = rest;
    }

    DispatchTable(table)
};

/// Branchless AVX2 + BMI1 + POPCNT Pass 2a bitmask compaction using 256-bit `vpmovzxbd`.
///
/// # Safety
/// - Caller must verify `avx2`, `bmi1`, and `popcnt` CPU features at runtime.
/// - `out` must have at least `total_set_bits + 17` writable `u32` slots.
#[target_feature(enable = "avx2,bmi1,popcnt")]
pub(crate) unsafe fn compact_masks_raw_avx2(
    masks: &[u64],
    base_offset: u32,
    mut out: *mut u32,
) -> usize {
    unsafe {
        let start = out;
        let lut_pointer = COMPACT_SHUFFLE_LUT.0.as_ptr();
        let step_8 = _mm256_set1_epi32(8);
        let step_64 = _mm256_set1_epi32(64);
        let mut chunk_base = _mm256_set1_epi32(base_offset as i32);

        for &mask in masks {
            if mask != 0 {
                let mut lane_base = chunk_base;
                let mask_bytes = mask.to_le_bytes();
                let mut byte_index = 0usize;
                while byte_index < 8 {
                    let byte_mask = mask_bytes[byte_index] as usize;
                    let expanded = _mm256_add_epi32(
                        _mm256_cvtepu8_epi32(_mm_loadl_epi64(lut_pointer.add(byte_mask).cast())),
                        lane_base,
                    );
                    _mm256_storeu_si256(out.cast(), expanded);
                    out = out.add((byte_mask as u32).count_ones() as usize);
                    lane_base = _mm256_add_epi32(lane_base, step_8);
                    byte_index += 1;
                }
            }
            chunk_base = _mm256_add_epi32(chunk_base, step_64);
        }
        out.offset_from(start) as usize
    }
}

/// Inline fast path for common special wide tokens (`//`, `..`, `<=`, `<<`, decimal and hex
/// integers), delegating strings, floats, binary/octal literals, block comments, and 3-byte
/// operators to `resolve_special`.
#[inline(always)]
unsafe fn resolve_special_fast(
    bytes_pointer: *const u8,
    token_index: usize,
    start: usize,
    end: usize,
    first: u8,
    resolve_special: &mut impl FnMut(usize, usize, usize, u8) -> u8,
) -> u8 {
    unsafe {
        let second = *bytes_pointer.add(start + 1);
        let width = end - start;
        if first.is_ascii_digit() {
            let is_radix = first == b'0' && matches!(second | 0x20, b'b' | b'o' | b'x');
            if !is_radix {
                let mut cursor = start + 1;
                while cursor < end {
                    let byte = *bytes_pointer.add(cursor);
                    if !byte.is_ascii_digit() && byte != b'_' {
                        if byte != b'.' && (byte | 0x20) != b'e' {
                            return CompactTokenKind::INT_BASE + (2 << 2) + 1;
                        }
                        return resolve_special(token_index, start, end, first);
                    }
                    cursor += 1;
                }
                return CompactTokenKind::INT_BASE + (2 << 2);
            }
            if (second | 0x20) == b'x' {
                if width == 2 {
                    return CompactTokenKind::INT_BASE + (3 << 2) + 2;
                }
                let mut cursor = start + 2;
                let mut saw_digit = false;
                while cursor < end {
                    let byte = *bytes_pointer.add(cursor);
                    if byte.is_ascii_hexdigit() {
                        saw_digit = true;
                        cursor += 1;
                    } else if byte == b'_' {
                        cursor += 1;
                    } else {
                        let flags = ((!saw_digit as u8) << 1) | 1;
                        return CompactTokenKind::INT_BASE + (3 << 2) + flags;
                    }
                }
                let flags = (!saw_digit as u8) << 1;
                return CompactTokenKind::INT_BASE + (3 << 2) + flags;
            }
            return resolve_special(token_index, start, end, first);
        }
        if first == b'/' && second == b'/' {
            return CompactTokenKind::COMMENT_LINE;
        }
        if width == 2 {
            if first == b'.' && second == b'.' {
                return CompactTokenKind::encode_punctuation(PunctuationKind::DotDot);
            }
            if first == b'<' {
                if second == b'=' {
                    return CompactTokenKind::encode_punctuation(PunctuationKind::LessEqual);
                }
                if second == b'<' {
                    return CompactTokenKind::encode_punctuation(PunctuationKind::LessLess);
                }
            }
        }
        resolve_special(token_index, start, end, first)
    }
}

/// AVX2 + BMI1 + BMI2 + POPCNT Pass 2b token kind classification.
///
/// # Safety
/// - Caller must verify `avx2`, `bmi1`, `bmi2`, and `popcnt` CPU features at runtime.
/// - `starts.len() > token_count`.
#[target_feature(enable = "avx2,bmi1,bmi2,popcnt")]
pub(crate) unsafe fn fill_kinds_avx2(
    bytes: &[u8],
    starts: &[u32],
    token_count: usize,
    kinds: &mut Vec<u8>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    mut resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    assert!(starts.len() > token_count);
    kinds.clear();
    kinds.reserve(token_count + 8);
    let source_len = bytes.len();
    let safe_limit = source_len.saturating_sub(8) as u32;
    let mut fast_count = token_count;
    while fast_count > 0 && starts[fast_count - 1] > safe_limit {
        fast_count -= 1;
    }

    // SAFETY:
    // - `starts.len() >= token_count + 1`, so `starts_ptr.add(i)` and `.add(i + 1)` are valid for `i < token_count`.
    // - For `i < fast_count`, `starts[i] <= source_len - 8`, so reading 8 unaligned bytes at `bytes_ptr.add(start)` is valid.
    // - `kinds` reserved `token_count + 8` slots, so 8-byte stores for `i + 8 <= fast_count` and byte writes are in-bounds.
    // - `prefix_buffer` and `special_buffer` hold `BLOCK_TOKEN_LIMIT + 8` slots so unconditional 8-wide `vpmovzxbd` stores
    //   never overrun even when all 512 tokens in a block are pending.
    unsafe {
        let starts_pointer = starts.as_ptr();
        let bytes_pointer = bytes.as_ptr();
        let kinds_pointer = kinds.as_mut_ptr();
        let table_pointer = FAST_DISPATCH_REV.0.as_ptr();
        let lut_pointer = COMPACT_SHUFFLE_LUT.0.as_ptr();

        let cap_vec = _mm256_set1_epi32(DISPATCH_CAP_LEN as i32);
        let one_vec = _mm256_set1_epi32(1);
        let step_8 = _mm256_set1_epi32(8);
        let pack_low_bytes = _mm256_setr_epi8(
            0, 4, 8, 12, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0, 4, 8, 12, -1, -1, -1,
            -1, -1, -1, -1, -1, -1, -1, -1, -1,
        );

        let mut prefix_buffer = [0u32; BLOCK_TOKEN_LIMIT + 8];
        let mut special_buffer = [0u32; BLOCK_TOKEN_LIMIT + 8];
        let mut block_start = 0usize;

        while block_start + 8 <= fast_count {
            let block_end = (block_start + BLOCK_TOKEN_LIMIT).min(fast_count) & !7;
            let prefix_start = prefix_buffer.as_mut_ptr();
            let special_start = special_buffer.as_mut_ptr();
            let mut prefix_out = prefix_start;
            let mut special_out = special_start;
            let mut token_indices = _mm256_set1_epi32(block_start as i32);

            // Phase 1: Zero data-dependent branches across 8-token groups.
            let mut cursor = block_start;
            while cursor < block_end {
                let starts_lo = _mm256_loadu_si256(starts_pointer.add(cursor).cast());
                let starts_hi = _mm256_loadu_si256(starts_pointer.add(cursor + 1).cast());
                let lengths = _mm256_sub_epi32(starts_hi, starts_lo);
                let capped_lengths = _mm256_min_epu32(lengths, cap_vec);

                let entry0 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor) as usize) as usize);
                let entry1 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 1) as usize) as usize);
                let entry2 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 2) as usize) as usize);
                let entry3 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 3) as usize) as usize);
                let entry4 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 4) as usize) as usize);
                let entry5 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 5) as usize) as usize);
                let entry6 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 6) as usize) as usize);
                let entry7 = *table_pointer
                    .add(*bytes_pointer.add(*starts_pointer.add(cursor + 7) as usize) as usize);

                let entries = _mm256_setr_epi32(
                    entry0 as i32,
                    entry1 as i32,
                    entry2 as i32,
                    entry3 as i32,
                    entry4 as i32,
                    entry5 as i32,
                    entry6 as i32,
                    entry7 as i32,
                );

                let shuffled = _mm256_shuffle_epi8(entries, pack_low_bytes);
                let packed_kinds = _mm_unpacklo_epi32(
                    _mm256_castsi256_si128(shuffled),
                    _mm256_extracti128_si256::<1>(shuffled),
                );
                _mm_storel_epi64(kinds_pointer.add(cursor).cast(), packed_kinds);

                let prefix_mask = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_sllv_epi32(
                    entries,
                    capped_lengths,
                ))) as u32;

                let special_mask = _mm256_movemask_ps(_mm256_castsi256_ps(_mm256_and_si256(
                    entries,
                    _mm256_cmpgt_epi32(lengths, one_vec),
                ))) as u32;

                let prefix_vec = _mm256_add_epi32(
                    _mm256_cvtepu8_epi32(_mm_loadl_epi64(
                        lut_pointer.add(prefix_mask as usize).cast(),
                    )),
                    token_indices,
                );
                _mm256_storeu_si256(prefix_out.cast(), prefix_vec);
                prefix_out = prefix_out.add(prefix_mask.count_ones() as usize);

                let special_vec = _mm256_add_epi32(
                    _mm256_cvtepu8_epi32(_mm_loadl_epi64(
                        lut_pointer.add(special_mask as usize).cast(),
                    )),
                    token_indices,
                );
                _mm256_storeu_si256(special_out.cast(), special_vec);
                special_out = special_out.add(special_mask.count_ones() as usize);

                token_indices = _mm256_add_epi32(token_indices, step_8);
                cursor += 8;
            }

            // Phase 2: Branch-free prefix drain (2-wide unrolled, BMI2 `shlx`).
            let mut prefix_cursor = prefix_start;
            while prefix_cursor.add(2) <= prefix_out {
                let token0 = *prefix_cursor as usize;
                let token1 = *prefix_cursor.add(1) as usize;
                prefix_cursor = prefix_cursor.add(2);

                let start0 = *starts_pointer.add(token0) as usize;
                let end0 = *starts_pointer.add(token0 + 1) as usize;
                let start1 = *starts_pointer.add(token1) as usize;
                let end1 = *starts_pointer.add(token1 + 1) as usize;

                let word0 =
                    std::ptr::read_unaligned(bytes_pointer.add(start0).cast::<u64>()).to_le();
                let word1 =
                    std::ptr::read_unaligned(bytes_pointer.add(start1).cast::<u64>()).to_le();
                let base0 = *table_pointer.add(word0 as u8 as usize) as u8;
                let base1 = *table_pointer.add(word1 as u8 as usize) as u8;

                *kinds_pointer.add(token0) = resolve_fast(word0, start0, end0 - start0, base0);
                *kinds_pointer.add(token1) = resolve_fast(word1, start1, end1 - start1, base1);
            }
            while prefix_cursor < prefix_out {
                let token_index = *prefix_cursor as usize;
                prefix_cursor = prefix_cursor.add(1);
                let start = *starts_pointer.add(token_index) as usize;
                let end = *starts_pointer.add(token_index + 1) as usize;
                let word = std::ptr::read_unaligned(bytes_pointer.add(start).cast::<u64>()).to_le();
                let base = *table_pointer.add(word as u8 as usize) as u8;
                *kinds_pointer.add(token_index) = resolve_fast(word, start, end - start, base);
            }

            // Phase 3: Special wide token drain (~3.4% of tokens).
            let mut special_cursor = special_start;
            while special_cursor < special_out {
                let token_index = *special_cursor as usize;
                special_cursor = special_cursor.add(1);
                let start = *starts_pointer.add(token_index) as usize;
                let end = *starts_pointer.add(token_index + 1) as usize;
                let first = *bytes_pointer.add(start);
                *kinds_pointer.add(token_index) = resolve_special_fast(
                    bytes_pointer,
                    token_index,
                    start,
                    end,
                    first,
                    &mut resolve_special,
                );
            }

            block_start = block_end;
        }

        // Scalar tail for the final `< 8` tokens before `fast_count`.
        let mut token_index = block_start;
        while token_index < fast_count {
            let start = *starts_pointer.add(token_index) as usize;
            let end = *starts_pointer.add(token_index + 1) as usize;
            let width = end - start;
            let first = *bytes_pointer.add(start);
            let entry = *table_pointer.add(first as usize);
            let kind = if width > 1 && (entry as i32) < 0 {
                resolve_special_fast(
                    bytes_pointer,
                    token_index,
                    start,
                    end,
                    first,
                    &mut resolve_special,
                )
            } else if ((entry << width.min(DISPATCH_CAP_LEN)) as i32) < 0 {
                let word = std::ptr::read_unaligned(bytes_pointer.add(start).cast::<u64>()).to_le();
                resolve_fast(word, start, width, entry as u8)
            } else {
                entry as u8
            };
            *kinds_pointer.add(token_index) = kind;
            token_index += 1;
        }

        kinds.set_len(fast_count);
    }

    fast_count
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokens::TokenScratch;

    #[test]
    fn avx2_pass2_matches_scalar_oracle_on_every_keyword_operator_and_literal_shape() {
        if !(std::is_x86_feature_detected!("avx2")
            && std::is_x86_feature_detected!("bmi1")
            && std::is_x86_feature_detected!("bmi2")
            && std::is_x86_feature_detected!("popcnt"))
        {
            return;
        }

        // Verify Pass 2a across all 256 byte patterns with non-zero base offset.
        let mut out = vec![0u32; 80];
        for pattern in 0u64..256 {
            let mask = pattern
                | ((pattern ^ 0x55) << 8)
                | (pattern.wrapping_mul(7) << 16)
                | ((pattern ^ 0xAA) << 32)
                | (pattern.rotate_left(3) << 48);
            let written = unsafe { compact_masks_raw_avx2(&[0, mask], 128, out.as_mut_ptr()) };
            let expected: Vec<u32> = (0u32..64)
                .filter(|&bit| ((mask >> bit) & 1) != 0)
                .map(|bit| 192 + bit)
                .collect();
            assert_eq!(&out[..written], expected.as_slice());
        }

        // Verify Pass 2b across every keyword (including 18-byte `calling_convention`), every
        // 1/2/3-byte punctuation token, numbers (decimal, suffixed, hex, empty hex, binary, octal,
        // float), comments, and strings with >= 600 tokens to cross the 512-token block boundary.
        let mut sample = String::new();
        for &keyword in KeywordKind::IN_CODE_ORDER {
            sample.push_str(keyword.lexeme());
            sample.push(' ');
            sample.push_str(keyword.lexeme());
            sample.push_str("_x ");
        }
        for &punct in PunctuationKind::IN_CODE_ORDER {
            sample.push_str(punct.lexeme());
            sample.push(' ');
        }
        for _ in 0..30 {
            sample.push_str(
                "0 1 42 0u64 255u8 1_000i32 0x 0x0 0xFF 0xdead_beefu64 0x_u8 0b1010 0o77 3.14 1e5 1.5e-3f64 \"hi\\n\" // line\n /* blk */ :: == != >= && || -> .. ..= << <<% <<| <<! <= + +% +| +! +=\n",
            );
        }

        let mut simd_scratch = TokenScratch::default();
        let mut scalar_scratch = TokenScratch::default();
        let simd_stream = crate::lex_unit_reusing(&sample, &mut simd_scratch).unwrap();
        let scalar_stream = crate::lex_unit_scalar_oracle(&sample, &mut scalar_scratch).unwrap();
        assert_eq!(simd_stream.starts(), scalar_stream.starts());
        assert_eq!(simd_stream.kinds_raw(), scalar_stream.kinds_raw());
    }
}
