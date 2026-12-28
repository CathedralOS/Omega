// Stage 00 AArch64 NEON Pass 2a (bitmask compaction) and Pass 2b (compact token kind
// classification).
//
// Pass 2a (`compact_masks_raw_neon`) expands each non-zero 64-byte chunk bitmask in
// 4-byte parallel groups with tree-reduced popcount offsets and branchless stores
// (~26 GiB/s 1T on Apple M4).
//
// Pass 2b (`fill_kinds_neon`) classifies 16 tokens per NEON iteration over
// 512-token L1-hot blocks with zero data-dependent branches and zero vector spills:
// - `FAST_DISPATCH_REV[first_byte]` (1 KiB, 16 L1d lines) packs:
//   - bits `0..=6`: `base_kind` (`FAST_TOKEN_KIND_U8[b]`)
//   - bits `8..=10`: 1-based index (`1..=6`) for single-form 2-byte operators
//     (`::`, `==`, `!=`, `>=`, `&&`, `||`), resolved directly in NEON via 1-reg `vqtbx1q_u8`
//   - bits `13..=29`: reversed exact length bits `31 - len` (`len in 2..=18`) for
//     keywords and multi-form 2-byte operators (`+`, `-`, `*`, `%`)
//   - bit `31`: `SPECIAL_WIDE_FIRST[b]` (`"`, `0..=9`, `/`, `.`, `<`)
// - `vshlq_u32` (`ushl.4s`) checks exact keyword/punct lengths across 16 tokens per
//   iteration, writing all 16 kinds in one 16-byte `vst1q_u8` store and extracting both
//   16-bit prefix/special masks in 5 instructions (`vpaddq_u8`).
// - Pending prefix (~8.6%) and special (~3.1%) bitmasks drain in 64-token `u64` chunks:
//   2-wide unrolled `resolve_fast` with constant `IDENTIFIER` fallback (zero STLF), plus
//   an inline fast path for `//`, `..`, `<=`, `<<`, and decimal/hex integers with a cold
//   trampoline for strings, floats, binary/octal literals, block comments, and 3-byte ops.

#![allow(unsafe_code)]

use std::arch::aarch64::*;
use std::mem::MaybeUninit;

use tokens::{
    CompactTokenKind, IntegerLiteralKind, KeywordKind, NumericBase, NumericLiteralKind,
    PunctuationKind, TokenKind,
};

use crate::compact_prefixes::{FAST_TOKEN_KIND_U8, SPECIAL_WIDE_FIRST};
use crate::simd::{COMPACT_SHUFFLE_LUT, POPCNT_LUT};

const DISPATCH_CAP_LEN: u32 = 19;
const BLOCK_TOKEN_LIMIT: usize = 512;

const COMPACT_DEC_INT: u8 = CompactTokenKind::INT_BASE + (2 << 2);
const COMPACT_DEC_INT_SUFFIX: u8 = CompactTokenKind::from_token_kind(TokenKind::NumericLiteral(
    NumericLiteralKind::Integer(IntegerLiteralKind {
        base: NumericBase::Decimal,
        empty_digits: false,
        has_suffix: true,
    }),
))
.0;
const COMPACT_DOT_DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::DotDot);
const COMPACT_LESS_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LessEqual);
const COMPACT_LESS_LESS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::LessLess);

const BIT_MASK: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];

/// Direct 16-byte `vqtbx1q_u8` table for the 6 unambiguous single-form 2-byte operators
/// (slots `0..=5`; out-of-range indices `>= 16` leave `base_kind` untouched in 1 insn).
const SINGLE_2OP_KINDS_16: [u8; 16] = [
    CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon),
    CompactTokenKind::encode_punctuation(PunctuationKind::EqualEqual),
    CompactTokenKind::encode_punctuation(PunctuationKind::ExclamationEqual),
    CompactTokenKind::encode_punctuation(PunctuationKind::GreaterEqual),
    CompactTokenKind::encode_punctuation(PunctuationKind::AndAnd),
    CompactTokenKind::encode_punctuation(PunctuationKind::PipePipe),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
];

const fn single_2op_code(byte: u8) -> u32 {
    match byte {
        b':' => 1,
        b'=' => 2,
        b'!' => 3,
        b'>' => 4,
        b'&' => 5,
        b'|' => 6,
        _ => 0,
    }
}

#[repr(align(64))]
struct DispatchTable([u32; 256]);

/// Zero-overlap reversed-bit per-first-byte dispatch table (`1 KiB`, 16 L1d lines):
/// - bits `0..=6`: `FAST_TOKEN_KIND_U8[byte]`
/// - bits `8..=10`: `1..=6` for single-form 2-byte ops (`::`, `==`, `!=`, `>=`, `&&`, `||`)
/// - bits `13..=29`: bit `31 - len` (`len in 2..=18`) for keywords and multi-form 2-byte punct
/// - bit `31`: `1` iff `SPECIAL_WIDE_FIRST[byte] != 0` (`"`, `0..=9`, `/`, `.`, `<`)
static FAST_DISPATCH_REV: DispatchTable = {
    let mut table = [0u32; 256];
    let mut byte_index = 0usize;
    while byte_index < 256 {
        let base_kind = FAST_TOKEN_KIND_U8[byte_index] as u32;
        assert!(base_kind < 0x80, "CompactTokenKind must fit in 7 bits");
        let mut entry = base_kind | (single_2op_code(byte_index as u8) << 8);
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
            length >= 2 && length < DISPATCH_CAP_LEN as usize,
            "keyword length out of NEON dispatch bitmask range"
        );
        let first = spelling[0] as usize;
        assert!(
            SPECIAL_WIDE_FIRST[first] == 0 && single_2op_code(first as u8) == 0,
            "keyword cannot start with a special wide or 2-op punctuation byte"
        );
        table[first] |= 1u32 << (31 - length);
        keywords = rest;
    }

    let mut punctuation = PunctuationKind::IN_CODE_ORDER;
    while let [kind, rest @ ..] = punctuation {
        let spelling = kind.lexeme().as_bytes();
        let first = spelling[0] as usize;
        if spelling.len() >= 2
            && SPECIAL_WIDE_FIRST[first] == 0
            && single_2op_code(first as u8) == 0
        {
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

#[inline(always)]
unsafe fn movemask_pair(
    first_mask: uint8x16_t,
    second_mask: uint8x16_t,
    bit_mask: uint8x16_t,
) -> u32 {
    unsafe {
        let masked_first = vandq_u8(first_mask, bit_mask);
        let masked_second = vandq_u8(second_mask, bit_mask);
        let pair_step_1 = vpaddq_u8(masked_first, masked_second);
        let pair_step_2 = vpaddq_u8(pair_step_1, pair_step_1);
        let pair_step_3 = vpaddq_u8(pair_step_2, pair_step_2);
        vgetq_lane_u32::<0>(vreinterpretq_u32_u8(pair_step_3))
    }
}

/// Branchless 8-byte lane compaction into `starts_out`.
#[inline(always)]
unsafe fn compact_lane_starts(
    lut_pointer: *const [u8; 8],
    byte_mask: usize,
    lane_base: uint32x4_t,
    starts_out: *mut u32,
) {
    unsafe {
        let shuf = vld1_u8((*lut_pointer.add(byte_mask)).as_ptr());
        let lut_u16 = vmovl_u8(shuf);
        let offsets_lo = vaddq_u32(vmovl_u16(vget_low_u16(lut_u16)), lane_base);
        let offsets_hi = vaddq_u32(vmovl_u16(vget_high_u16(lut_u16)), lane_base);
        vst1q_u32(starts_out, offsets_lo);
        vst1q_u32(starts_out.add(4), offsets_hi);
    }
}

/// Branchless AArch64 NEON Pass 2a bitmask compaction.
///
/// # Safety
/// - `out` must have at least `total_set_bits + 9` writable `u32` slots.
#[inline]
pub(crate) unsafe fn compact_masks_raw_neon(
    masks: &[u64],
    base_offset: u32,
    mut out: *mut u32,
) -> usize {
    unsafe {
        let start = out;
        let lut_pointer = COMPACT_SHUFFLE_LUT.0.as_ptr();
        let popcnt_pointer = POPCNT_LUT.as_ptr();
        let step_8 = vdupq_n_u32(8);
        let step_16 = vdupq_n_u32(16);
        let step_24 = vdupq_n_u32(24);
        let step_32 = vdupq_n_u32(32);
        let step_64 = vdupq_n_u32(64);
        let mut chunk_base = vdupq_n_u32(base_offset);

        for &mask in masks {
            if mask != 0 {
                let bytes = mask.to_le_bytes();

                let b0 = bytes[0] as usize;
                let b1 = bytes[1] as usize;
                let b2 = bytes[2] as usize;
                let b3 = bytes[3] as usize;
                let c0 = *popcnt_pointer.add(b0) as usize;
                let c1 = *popcnt_pointer.add(b1) as usize;
                let c2 = *popcnt_pointer.add(b2) as usize;
                let c3 = *popcnt_pointer.add(b3) as usize;
                let o1 = out.add(c0);
                let o2 = o1.add(c1);
                let o3 = o2.add(c2);
                let out_mid = o3.add(c3);

                compact_lane_starts(lut_pointer, b0, chunk_base, out);
                compact_lane_starts(lut_pointer, b1, vaddq_u32(chunk_base, step_8), o1);
                compact_lane_starts(lut_pointer, b2, vaddq_u32(chunk_base, step_16), o2);
                compact_lane_starts(lut_pointer, b3, vaddq_u32(chunk_base, step_24), o3);

                let hi_base = vaddq_u32(chunk_base, step_32);
                let b4 = bytes[4] as usize;
                let b5 = bytes[5] as usize;
                let b6 = bytes[6] as usize;
                let b7 = bytes[7] as usize;
                let c4 = *popcnt_pointer.add(b4) as usize;
                let c5 = *popcnt_pointer.add(b5) as usize;
                let c6 = *popcnt_pointer.add(b6) as usize;
                let c7 = *popcnt_pointer.add(b7) as usize;
                let o5 = out_mid.add(c4);
                let o6 = o5.add(c5);
                let o7 = o6.add(c6);
                out = o7.add(c7);

                compact_lane_starts(lut_pointer, b4, hi_base, out_mid);
                compact_lane_starts(lut_pointer, b5, vaddq_u32(hi_base, step_8), o5);
                compact_lane_starts(lut_pointer, b6, vaddq_u32(hi_base, step_16), o6);
                compact_lane_starts(lut_pointer, b7, vaddq_u32(hi_base, step_24), o7);
            }
            chunk_base = vaddq_u32(chunk_base, step_64);
        }

        out.offset_from(start) as usize
    }
}

/// Outlined cold trampoline for the ~0.26% of tokens that need full string decoding,
/// float/binary/octal scanning, block comments, or 3-byte operators, keeping the hot
/// special-drain loop free of call-induced spills.
#[cold]
#[inline(never)]
fn call_resolve_special_cold(
    token_index: usize,
    start: usize,
    end: usize,
    first: u8,
    resolve_special: &mut impl FnMut(usize, usize, usize, u8) -> u8,
) -> u8 {
    resolve_special(token_index, start, end, first)
}

/// Inline fast path for common special wide tokens (`//`, `..`, `<=`, `<<`, decimal and hex
/// integers), delegating strings, floats, binary/octal literals, block comments, and 3-byte
/// operators through `call_resolve_special_cold`.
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
            if second == b'u' || second == b'i' {
                return COMPACT_DEC_INT_SUFFIX;
            }
            if width == 2 && second.is_ascii_digit() {
                return COMPACT_DEC_INT;
            }
            let is_radix = first == b'0' && matches!(second | 0x20, b'b' | b'o' | b'x');
            if !is_radix {
                let mut cursor = start + 1;
                while cursor < end {
                    let byte = *bytes_pointer.add(cursor);
                    if !byte.is_ascii_digit() && byte != b'_' {
                        if byte != b'.' && (byte | 0x20) != b'e' {
                            return COMPACT_DEC_INT_SUFFIX;
                        }
                        return call_resolve_special_cold(
                            token_index,
                            start,
                            end,
                            first,
                            resolve_special,
                        );
                    }
                    cursor += 1;
                }
                return COMPACT_DEC_INT;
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
            return call_resolve_special_cold(token_index, start, end, first, resolve_special);
        }
        if first == b'/' && second == b'/' {
            return CompactTokenKind::COMMENT_LINE;
        }
        if width == 2 {
            if first == b'.' && second == b'.' {
                return COMPACT_DOT_DOT;
            }
            if first == b'<' {
                if second == b'=' {
                    return COMPACT_LESS_EQUAL;
                }
                if second == b'<' {
                    return COMPACT_LESS_LESS;
                }
            }
        }
        call_resolve_special_cold(token_index, start, end, first, resolve_special)
    }
}

#[inline(always)]
unsafe fn gather_4_dispatch(
    bytes_pointer: *const u8,
    table_pointer: *const u32,
    sp: *const u32,
) -> uint32x4_t {
    unsafe {
        let b0 = *bytes_pointer.add(*sp as usize) as usize;
        let b1 = *bytes_pointer.add(*sp.add(1) as usize) as usize;
        let b2 = *bytes_pointer.add(*sp.add(2) as usize) as usize;
        let b3 = *bytes_pointer.add(*sp.add(3) as usize) as usize;
        let mut vec = vld1q_dup_u32(table_pointer.add(b0));
        vec = vld1q_lane_u32::<1>(table_pointer.add(b1), vec);
        vec = vld1q_lane_u32::<2>(table_pointer.add(b2), vec);
        vld1q_lane_u32::<3>(table_pointer.add(b3), vec)
    }
}

#[derive(Clone, Copy)]
struct NeonBlockBuffers {
    bytes_ptr: *const u8,
    starts_ptr: *const u32,
    ends_ptr: *const u32,
    kinds_ptr: *mut u8,
    prefix_masks: *mut u16,
    special_masks: *mut u16,
}

/// Pure call-free, zero-spill 16-wide NEON leaf classifying `group_count * 16` tokens
/// into `kinds` (one 16-byte `vst1q_u8` store per iteration) and recording 16-bit prefix
/// and special fixup masks.
#[inline(never)]
unsafe fn classify_block_neon_16_leaf<const HAS_ENDS: bool>(
    buffers: NeonBlockBuffers,
    block_start: usize,
    group_count: usize,
) {
    let NeonBlockBuffers {
        bytes_ptr,
        starts_ptr,
        ends_ptr,
        kinds_ptr,
        prefix_masks,
        special_masks,
    } = buffers;
    unsafe {
        let table_pointer = FAST_DISPATCH_REV.0.as_ptr();
        let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
        let single_2op_tbl = vld1q_u8(SINGLE_2OP_KINDS_16.as_ptr());
        let cap_vec = vdupq_n_u32(DISPATCH_CAP_LEN);
        let one_8 = vdupq_n_u8(1);
        let two_8 = vdupq_n_u8(2);
        let mask_7 = vdupq_n_u8(7);

        let mut sp = starts_ptr.add(block_start);
        let mut ep = if HAS_ENDS {
            ends_ptr.add(block_start)
        } else {
            std::ptr::null()
        };
        let mut kp = kinds_ptr.add(block_start);
        let mut group_index = 0usize;

        while group_index < group_count {
            let s0 = vld1q_u32(sp);
            let s1 = vld1q_u32(sp.add(4));
            let s2 = vld1q_u32(sp.add(8));
            let s3 = vld1q_u32(sp.add(12));

            let (len0, len1, len2, len3) = if HAS_ENDS {
                let e0 = vld1q_u32(ep);
                let e1 = vld1q_u32(ep.add(4));
                let e2 = vld1q_u32(ep.add(8));
                let e3 = vld1q_u32(ep.add(12));
                ep = ep.add(16);
                (
                    vsubq_u32(e0, s0),
                    vsubq_u32(e1, s1),
                    vsubq_u32(e2, s2),
                    vsubq_u32(e3, s3),
                )
            } else {
                let s4 = vdupq_n_u32(*sp.add(16));
                (
                    vsubq_u32(vextq_u32::<1>(s0, s1), s0),
                    vsubq_u32(vextq_u32::<1>(s1, s2), s1),
                    vsubq_u32(vextq_u32::<1>(s2, s3), s2),
                    vsubq_u32(vextq_u32::<1>(s3, s4), s3),
                )
            };

            let v0 = gather_4_dispatch(bytes_ptr, table_pointer, sp);
            let v1 = gather_4_dispatch(bytes_ptr, table_pointer, sp.add(4));
            let v2 = gather_4_dispatch(bytes_ptr, table_pointer, sp.add(8));
            let v3 = gather_4_dispatch(bytes_ptr, table_pointer, sp.add(12));
            sp = sp.add(16);

            let len_u16_01 = vcombine_u16(vqmovn_u32(len0), vqmovn_u32(len1));
            let len_u16_23 = vcombine_u16(vqmovn_u32(len2), vqmovn_u32(len3));
            let lengths_u8 = vcombine_u8(vqmovn_u16(len_u16_01), vqmovn_u16(len_u16_23));
            let is_wide = vcgtq_u8(lengths_u8, one_8);
            let is_w2 = vceqq_u8(lengths_u8, two_8);

            let lo01 = vuzp1q_u16(vreinterpretq_u16_u32(v0), vreinterpretq_u16_u32(v1));
            let lo23 = vuzp1q_u16(vreinterpretq_u16_u32(v2), vreinterpretq_u16_u32(v3));
            let base_bytes = vuzp1q_u8(vreinterpretq_u8_u16(lo01), vreinterpretq_u8_u16(lo23));
            let op2_raw = vandq_u8(
                vuzp2q_u8(vreinterpretq_u8_u16(lo01), vreinterpretq_u8_u16(lo23)),
                mask_7,
            );
            let op2_idx = vsubq_u8(vandq_u8(op2_raw, is_w2), one_8);
            let final_kinds = vqtbx1q_u8(base_bytes, single_2op_tbl, op2_idx);
            vst1q_u8(kp, final_kinds);
            kp = kp.add(16);

            let p0 = vshlq_u32(v0, vreinterpretq_s32_u32(vminq_u32(len0, cap_vec)));
            let p1 = vshlq_u32(v1, vreinterpretq_s32_u32(vminq_u32(len1, cap_vec)));
            let p2 = vshlq_u32(v2, vreinterpretq_s32_u32(vminq_u32(len2, cap_vec)));
            let p3 = vshlq_u32(v3, vreinterpretq_s32_u32(vminq_u32(len3, cap_vec)));

            let p01 = vuzp2q_u16(vreinterpretq_u16_u32(p0), vreinterpretq_u16_u32(p1));
            let p23 = vuzp2q_u16(vreinterpretq_u16_u32(p2), vreinterpretq_u16_u32(p3));
            let p_top = vcltzq_s8(vreinterpretq_s8_u8(vuzp2q_u8(
                vreinterpretq_u8_u16(p01),
                vreinterpretq_u8_u16(p23),
            )));

            let hi01 = vuzp2q_u16(vreinterpretq_u16_u32(v0), vreinterpretq_u16_u32(v1));
            let hi23 = vuzp2q_u16(vreinterpretq_u16_u32(v2), vreinterpretq_u16_u32(v3));
            let s_top = vandq_u8(
                vcltzq_s8(vreinterpretq_s8_u8(vuzp2q_u8(
                    vreinterpretq_u8_u16(hi01),
                    vreinterpretq_u8_u16(hi23),
                ))),
                is_wide,
            );

            let pair_bits = movemask_pair(p_top, s_top, bit_mask);
            *prefix_masks.add(group_index) = pair_bits as u16;
            *special_masks.add(group_index) = (pair_bits >> 16) as u16;

            group_index += 1;
        }
    }
}

/// AArch64 NEON Pass 2b token kind classification.
///
/// # Safety
/// - `starts.len() > token_count`.
#[inline(always)]
unsafe fn find_next_boundary_u32(
    starts_masks_pointer: *const u64,
    mask_count: usize,
    mut chunk_index: usize,
    source_len: usize,
) -> u32 {
    unsafe {
        while chunk_index < mask_count {
            let mask = *starts_masks_pointer.add(chunk_index);
            if mask != 0 {
                return ((chunk_index << 6) + mask.trailing_zeros() as usize).min(source_len)
                    as u32;
            }
            chunk_index += 1;
        }
        source_len as u32
    }
}

/// Fused AArch64 Pass 2a compaction of `non_trivia_masks` into `starts` (plus trailing
/// `source_len` sentinel) and exact exclusive token ends into `ends`, followed by NEON
/// Pass 2b 16-wide token kind classification.
///
/// # Safety
/// - NEON is mandatory on AArch64.
/// - `starts_masks` and `non_trivia_masks` must have matching lengths covering `bytes.len()`.
pub(crate) unsafe fn compact_and_fill_non_trivia_with_ends_neon(
    input: crate::simd::NonTriviaInput<'_>,
    starts: &mut Vec<u32>,
    ends: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    let crate::simd::NonTriviaInput {
        bytes,
        starts_masks,
        non_trivia_masks,
        non_trivia_count,
    } = input;
    let source_len = bytes.len();
    starts.clear();
    ends.clear();
    starts.reserve(non_trivia_count + 1);
    ends.reserve(non_trivia_count);
    if non_trivia_count == 0 {
        starts.push(source_len as u32);
        kinds.clear();
        kinds.reserve(8);
        return 0;
    }

    let mask_count = non_trivia_masks.len().min(starts_masks.len());
    unsafe {
        let starts_masks_pointer = starts_masks.as_ptr();
        let nt_masks_pointer = non_trivia_masks.as_ptr();
        let mut starts_out = starts.as_mut_ptr();
        let mut ends_out = ends.as_mut_ptr();

        let mut chunk_index = 0usize;
        while chunk_index < mask_count {
            let nt_mask = *nt_masks_pointer.add(chunk_index);
            if nt_mask != 0 {
                let s_mask = *starts_masks_pointer.add(chunk_index);
                let chunk_base = (chunk_index << 6) as u32;
                // Peel the highest set bit so every earlier bit has a guaranteed subsequent
                // boundary inside `s_mask` (zero branch in the inner loop).
                let last_bit = 63 - nt_mask.leading_zeros() as usize;
                let mut remaining_bits = nt_mask ^ (1u64 << last_bit);
                while remaining_bits != 0 {
                    let bit = remaining_bits.trailing_zeros() as usize;
                    remaining_bits &= remaining_bits - 1;
                    let start = chunk_base + bit as u32;
                    let after = (s_mask >> bit) >> 1;
                    *starts_out = start;
                    *ends_out = start + 1 + after.trailing_zeros();
                    starts_out = starts_out.add(1);
                    ends_out = ends_out.add(1);
                }
                let last_start = chunk_base + last_bit as u32;
                let last_after = (s_mask >> last_bit) >> 1;
                let last_end = if last_after != 0 {
                    last_start + 1 + last_after.trailing_zeros()
                } else {
                    find_next_boundary_u32(
                        starts_masks_pointer,
                        mask_count,
                        chunk_index + 1,
                        source_len,
                    )
                };
                *starts_out = last_start;
                *ends_out = last_end;
                starts_out = starts_out.add(1);
                ends_out = ends_out.add(1);
            }
            chunk_index += 1;
        }

        let written = starts_out.offset_from(starts.as_mut_ptr()) as usize;
        debug_assert_eq!(written, non_trivia_count);
        *starts_out = source_len as u32;
        starts.set_len(written + 1);
        ends.set_len(written);

        fill_kinds_neon_inner::<true>(
            bytes,
            starts,
            ends.as_ptr(),
            written,
            kinds,
            resolve_fast,
            resolve_special,
        )
    }
}

pub(crate) unsafe fn fill_kinds_neon(
    bytes: &[u8],
    starts: &[u32],
    token_count: usize,
    kinds: &mut Vec<u8>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    unsafe {
        fill_kinds_neon_inner::<false>(
            bytes,
            starts,
            std::ptr::null(),
            token_count,
            kinds,
            resolve_fast,
            resolve_special,
        )
    }
}

#[inline(always)]
unsafe fn fill_kinds_neon_inner<const HAS_ENDS: bool>(
    bytes: &[u8],
    starts: &[u32],
    ends_ptr: *const u32,
    token_count: usize,
    kinds: &mut Vec<u8>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    mut resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    assert!(starts.len() > token_count);
    kinds.clear();
    kinds.reserve(token_count + 16);

    let source_len = bytes.len();
    if token_count == 0 {
        return 0;
    }

    let safe_limit = source_len.saturating_sub(8) as u32;
    let mut fast_count = token_count;
    while fast_count > 0 && starts[fast_count - 1] > safe_limit {
        fast_count -= 1;
    }

    unsafe {
        let starts_ptr = starts.as_ptr();
        let bytes_ptr = bytes.as_ptr();
        let kinds_ptr = kinds.as_mut_ptr();
        let table_ptr = FAST_DISPATCH_REV.0.as_ptr();

        #[repr(align(8))]
        struct BlockMasks(MaybeUninit<[u16; BLOCK_TOKEN_LIMIT / 16 + 4]>);
        let mut prefix_masks = BlockMasks(MaybeUninit::uninit());
        let mut special_masks = BlockMasks(MaybeUninit::uninit());
        let prefix_ptr = prefix_masks.0.as_mut_ptr().cast::<u16>();
        let special_ptr = special_masks.0.as_mut_ptr().cast::<u16>();

        let mut block_start = 0usize;
        while block_start + 16 <= fast_count {
            let block_end = (block_start + BLOCK_TOKEN_LIMIT).min(fast_count) & !15;
            let group_count = (block_end - block_start) / 16;
            let word_count = group_count.div_ceil(4);
            let clear_end = word_count * 4;
            let mut pad = group_count;
            while pad < clear_end {
                *prefix_ptr.add(pad) = 0;
                *special_ptr.add(pad) = 0;
                pad += 1;
            }

            classify_block_neon_16_leaf::<HAS_ENDS>(
                NeonBlockBuffers {
                    bytes_ptr,
                    starts_ptr,
                    ends_ptr,
                    kinds_ptr,
                    prefix_masks: prefix_ptr,
                    special_masks: special_ptr,
                },
                block_start,
                group_count,
            );

            // Phase 2: 2-wide unrolled prefix drain over 64-token u64 words.
            let prefix_words = prefix_ptr.cast::<u64>();
            let mut word_idx = 0usize;
            while word_idx < word_count {
                let mut bits = *prefix_words.add(word_idx);
                if bits != 0 {
                    let word_base = block_start + word_idx * 64;
                    while bits != 0 {
                        let i0 = bits.trailing_zeros() as usize;
                        let remaining_bits = bits & (bits - 1);
                        if remaining_bits != 0 {
                            let i1 = remaining_bits.trailing_zeros() as usize;
                            bits = remaining_bits & (remaining_bits - 1);
                            let t0 = word_base + i0;
                            let t1 = word_base + i1;
                            let s0 = *starts_ptr.add(t0) as usize;
                            let e0 = if HAS_ENDS {
                                *ends_ptr.add(t0)
                            } else {
                                *starts_ptr.add(t0 + 1)
                            } as usize;
                            let s1 = *starts_ptr.add(t1) as usize;
                            let e1 = if HAS_ENDS {
                                *ends_ptr.add(t1)
                            } else {
                                *starts_ptr.add(t1 + 1)
                            } as usize;
                            let w0 =
                                std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>()).to_le();
                            let w1 =
                                std::ptr::read_unaligned(bytes_ptr.add(s1).cast::<u64>()).to_le();
                            *kinds_ptr.add(t0) =
                                resolve_fast(w0, s0, e0 - s0, CompactTokenKind::IDENTIFIER);
                            *kinds_ptr.add(t1) =
                                resolve_fast(w1, s1, e1 - s1, CompactTokenKind::IDENTIFIER);
                        } else {
                            bits = 0;
                            let t0 = word_base + i0;
                            let s0 = *starts_ptr.add(t0) as usize;
                            let e0 = if HAS_ENDS {
                                *ends_ptr.add(t0)
                            } else {
                                *starts_ptr.add(t0 + 1)
                            } as usize;
                            let w0 =
                                std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>()).to_le();
                            *kinds_ptr.add(t0) =
                                resolve_fast(w0, s0, e0 - s0, CompactTokenKind::IDENTIFIER);
                        }
                    }
                }
                word_idx += 1;
            }

            // Phase 3: Special wide token drain (~3.1% of tokens).
            let special_words = special_ptr.cast::<u64>();
            let mut sw_idx = 0usize;
            while sw_idx < word_count {
                let mut bits = *special_words.add(sw_idx);
                if bits != 0 {
                    let word_base = block_start + sw_idx * 64;
                    while bits != 0 {
                        let local_idx = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        let tok_idx = word_base + local_idx;
                        let token_start = *starts_ptr.add(tok_idx) as usize;
                        let token_end = if HAS_ENDS {
                            *ends_ptr.add(tok_idx)
                        } else {
                            *starts_ptr.add(tok_idx + 1)
                        } as usize;
                        let first = *bytes_ptr.add(token_start);
                        *kinds_ptr.add(tok_idx) = resolve_special_fast(
                            bytes_ptr,
                            tok_idx,
                            token_start,
                            token_end,
                            first,
                            &mut resolve_special,
                        );
                    }
                }
                sw_idx += 1;
            }

            block_start = block_end;
        }

        // Scalar tail for the final `< 16` tokens before `fast_count`.
        let mut token_index = block_start;
        while token_index < fast_count {
            let start = *starts_ptr.add(token_index) as usize;
            let end = if HAS_ENDS {
                *ends_ptr.add(token_index)
            } else {
                *starts_ptr.add(token_index + 1)
            } as usize;
            let width = end - start;
            let first = *bytes_ptr.add(start);
            let entry = *table_ptr.add(first as usize);
            let kind = if width > 1 && (entry as i32) < 0 {
                resolve_special_fast(
                    bytes_ptr,
                    token_index,
                    start,
                    end,
                    first,
                    &mut resolve_special,
                )
            } else if width == 2 && ((entry >> 8) & 7) != 0 {
                SINGLE_2OP_KINDS_16[(((entry >> 8) & 7) - 1) as usize]
            } else if ((entry << width.min(DISPATCH_CAP_LEN as usize)) as i32) < 0 {
                let word = std::ptr::read_unaligned(bytes_ptr.add(start).cast::<u64>()).to_le();
                resolve_fast(word, start, width, CompactTokenKind::IDENTIFIER)
            } else {
                entry as u8
            };
            *kinds_ptr.add(token_index) = kind;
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
    fn neon_pass2_matches_scalar_oracle_on_every_keyword_operator_and_literal_shape() {
        let mut out = vec![0u32; 80];
        for pattern in 0u64..256 {
            let mask = pattern
                | ((pattern ^ 0x55) << 8)
                | (pattern.wrapping_mul(7) << 16)
                | ((pattern ^ 0xAA) << 32)
                | (pattern.rotate_left(3) << 48);
            let written = unsafe { compact_masks_raw_neon(&[0, mask], 128, out.as_mut_ptr()) };
            let expected: Vec<u32> = (0u32..64)
                .filter(|&bit| ((mask >> bit) & 1) != 0)
                .map(|bit| 192 + bit)
                .collect();
            assert_eq!(&out[..written], expected.as_slice());
        }

        let mut sample = String::from("\u{FEFF}");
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
        for _ in 0..40 {
            sample.push_str(
                "0 1 42 100 1024 0u64 16u8 255u8 1_000i32 0x 0x0 0xFF 0xdead_beefu64 0x_u8 0b1010 0o77 3.14 1e5 1.5e-3f64 \"hi\\n\" // line\n /* blk */ :: == != >= && || -> .. ..= << <<% <<| <<! <= + +% +| +! += - -% -| -! -= * *% *| *! *= % %% %| %! %=\n",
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
