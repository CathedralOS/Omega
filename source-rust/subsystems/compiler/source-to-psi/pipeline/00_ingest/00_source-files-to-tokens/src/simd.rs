//! In-register SIMD chunk classification and delimiter scanning.
//!
//! Stage 1 classifies 64-byte chunks strictly in vector registers into compact
//! `u64` bitmasks (`ws`, `ident_cont`, `digit`, `simple_punct`, `maybe_multi`),
//! without writing a transformed stream back to memory:
//! - AArch64 NEON: `vqtbl1q_u8` nibble-table lookup + `vtstq_u8` + `vpaddq_u8`
//!   bulk 64-bit movemask.
//! - x86-64 AVX2 / SSSE3 / SSE2: `_mm256_shuffle_epi8` / `_mm_shuffle_epi8` +
//!   `_mm256_movemask_epi8` / `_mm_movemask_epi8` (with runtime feature dispatch
//!   and baseline SSE2 fallback).
//! - Other targets: clean scalar fallback producing bit-identical masks.

/// 64-byte classification bitmasks produced by Stage 1.
///
/// Bit `i` (`0..64`) corresponds to byte `chunk[i]`:
/// - `ws`: ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
/// - `ident_cont`: ASCII identifier continuation (`'a'..='z'`, `'A'..='Z'`, `'0'..='9'`, `'_'`).
/// - `digit`: ASCII decimal digits (`'0'..='9'`).
/// - `simple_punct`: always-single-byte punctuation (`(),;{}[]@$^~?\'`).
/// - `maybe_multi`: punctuation that can start or continue a multi-byte op (`=!>|+-*%<.`).
/// - `colon`: ASCII `:` (only ever forms `:` or `::`, never pairs with other punctuation).
/// - `amp`: ASCII `&` (only ever forms `&` or `&&`, never pairs with other punctuation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ChunkMasks {
    pub ws: u64,
    pub ident_cont: u64,
    pub digit: u64,
    pub simple_punct: u64,
    pub maybe_multi: u64,
    pub colon: u64,
    pub amp: u64,
}

// Primary nibble classification tables (`ws`, `digit`, `ident_cont`).
//
// Each byte `b` is classified by `LO_TABLE[b & 0x0F] & HI_TABLE[b >> 4]`:
//   bit 0 (0x01): \t (0x09), \n (0x0A), \r (0x0D)       [hi = 0, lo in {9, A, D}]
//   bit 1 (0x02): ' ' (0x20)                             [hi = 2, lo = 0]
//   bit 2 (0x04): '0'..='9' (0x30..=0x39)                [hi = 3, lo in 0..=9]
//   bit 3 (0x08): 'A'..='O', 'a'..='o' (0x41..4F, 61..6F)[hi in {4, 6}, lo in 1..=F]
//   bit 4 (0x10): 'P'..='Z', 'p'..='z' (0x50..5A, 70..7A)[hi in {5, 7}, lo in 0..=A]
//   bit 5 (0x20): '_' (0x5F)                             [hi = 5, lo = F]
//
// `HI_TABLE[8..16]` are all zero, so every non-ASCII byte (>= 0x80) maps to 0.
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const LO_TABLE: [u8; 16] = [
    0x02 | 0x04 | 0x10,        // 0x_0: ' ', '0', 'P', 'p'
    0x04 | 0x08 | 0x10,        // 0x_1: '1', 'A', 'Q', 'a', 'q'
    0x04 | 0x08 | 0x10,        // 0x_2: '2', 'B', 'R', 'b', 'r'
    0x04 | 0x08 | 0x10,        // 0x_3: '3', 'C', 'S', 'c', 's'
    0x04 | 0x08 | 0x10,        // 0x_4: '4', 'D', 'T', 'd', 't'
    0x04 | 0x08 | 0x10,        // 0x_5: '5', 'E', 'U', 'e', 'u'
    0x04 | 0x08 | 0x10 | 0x80, // 0x_6: '&', '6', 'F', 'V', 'f', 'v'
    0x04 | 0x08 | 0x10,        // 0x_7: '7', 'G', 'W', 'g', 'w'
    0x04 | 0x08 | 0x10,        // 0x_8: '8', 'H', 'X', 'h', 'x'
    0x01 | 0x04 | 0x08 | 0x10, // 0x_9: '\t', '9', 'I', 'Y', 'i', 'y'
    0x01 | 0x08 | 0x10 | 0x40, // 0x_A: '\n', ':', 'J', 'Z', 'j', 'z'
    0x08,                      // 0x_B: 'K', 'k'
    0x08,                      // 0x_C: 'L', 'l'
    0x01 | 0x08,               // 0x_D: '\r', 'M', 'm'
    0x08,                      // 0x_E: 'N', 'n'
    0x08 | 0x20,               // 0x_F: 'O', 'o', '_'
];

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const HI_TABLE: [u8; 16] = [
    0x01,        // 0x0_: \t, \n, \r
    0x00,        // 0x1_
    0x02 | 0x80, // 0x2_: ' ', '&'
    0x04 | 0x40, // 0x3_: '0'..='9', ':'
    0x08,        // 0x4_: 'A'..='O'
    0x10 | 0x20, // 0x5_: 'P'..='Z', '_'
    0x08,        // 0x6_: 'a'..='o'
    0x10,        // 0x7_: 'p'..='z'
    0x00,        // 0x8_
    0x00,        // 0x9_
    0x00,        // 0xA_
    0x00,        // 0xB_
    0x00,        // 0xC_
    0x00,        // 0xD_
    0x00,        // 0xE_
    0x00,        // 0xF_
];

// Secondary nibble classification tables (`simple_punct` in bits 0..5, `maybe_multi` in bits 5..8).
//   simple_punct (0x1F): $ ' ( ) , ; ? @ [ \ ] ^ { } ~
//   maybe_multi  (0xE0): ! % & * + - . : < = > |
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const LO2_TABLE: [u8; 16] = [
    0x04, 0x20, 0x00, 0x00, 0x01, 0x20, 0x00, 0x01, 0x01, 0x01, 0x20, 0x3a, 0xc9, 0x78, 0x78, 0x02,
];

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const HI2_TABLE: [u8; 16] = [
    0x00, 0x00, 0x21, 0x42, 0x04, 0x08, 0x00, 0x90, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
];

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const WS_BITS: u8 = 0x01 | 0x02;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const DIGIT_BITS: u8 = 0x04;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const IDENT_CONT_BITS: u8 = 0x04 | 0x08 | 0x10 | 0x20;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const SIMPLE_PUNCT_BITS: u8 = 0x1F;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const MAYBE_MULTI_BITS: u8 = 0xE0;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const COLON_BITS: u8 = 0x40;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const AMP_BITS: u8 = 0x80;

/// Read an unaligned little-endian `u64` from `window[offset..offset + 8]` without bounds checks.
/// Caller guarantees `offset <= 64` (so `offset + 8 <= 72`).
#[inline(always)]
pub(crate) fn load_u64_le(window: &[u8; 72], offset: usize) -> u64 {
    debug_assert!(offset + 8 <= 72);
    // SAFETY: `offset <= 64` so `window.as_ptr().add(offset)` has at least 8 readable bytes.
    unsafe { std::ptr::read_unaligned(window.as_ptr().add(offset).cast::<u64>()).to_le() }
}

/// Read an unaligned little-endian `u16` from `window[offset..offset + 2]` without bounds checks.
/// Caller guarantees `offset <= 70` (so `offset + 2 <= 72`).
#[inline(always)]
pub(crate) fn load_u16_le(window: &[u8; 72], offset: usize) -> u16 {
    debug_assert!(offset + 2 <= 72);
    // SAFETY: `offset <= 70` so `window.as_ptr().add(offset)` has at least 2 readable bytes.
    unsafe { std::ptr::read_unaligned(window.as_ptr().add(offset).cast::<u16>()).to_le() }
}

/// Read a single byte from `window[offset]` without bounds checks.
/// Caller guarantees `offset < 72`.
#[inline(always)]
pub(crate) fn load_u8(window: &[u8; 72], offset: usize) -> u8 {
    debug_assert!(offset < 72);
    // SAFETY: `offset < 72`.
    unsafe { *window.as_ptr().add(offset) }
}

/// Single-loop 4x-unrolled Stage 2 drain for clean 64-byte chunks into SoA `kinds` and `offsets`
/// buffers, using 4 slack slots (`reserve(total + 4)`) to eliminate the scalar tail loop and
/// pack 4 `u8` kinds into one `u32` store per iteration.
#[inline(always)]
pub(crate) fn drain_clean_chunk_compact(
    window: &[u8; 72],
    chunk_start: u32,
    starts: u64,
    last_bit: u32,
    kinds: &mut Vec<u8>,
    offsets: &mut Vec<u32>,
    resolve: impl Fn(&[u8; 72], usize, u64, usize) -> u8,
) {
    let valid = starts & ((1u64 << last_bit) - 1);
    let total = valid.count_ones() as usize;
    if total == 0 {
        return;
    }

    // Reserve `total + 4` so the 4-wide unrolled loop can unconditionally write 4 tokens
    // without a tail loop; `set_len(base_len + total)` discards any <=3 slack writes.
    kinds.reserve(total + 4);
    offsets.reserve(total + 4);
    let base_len = kinds.len();
    debug_assert_eq!(base_len, offsets.len());

    // SAFETY: `kinds` and `offsets` have reserved at least `total + 4` spare slots.
    // The loop runs `ceil(total / 4)` iterations, writing at most `total + 3` elements,
    // and every `load_u64_le` masks its offset with `& 63` (`<= 63`, so `+ 8 <= 71 < 72`).
    unsafe {
        let mut kp = kinds.as_mut_ptr().add(base_len);
        let mut sp = offsets.as_mut_ptr().add(base_len);

        let last_mask = 1u64 << last_bit;
        let mut s = starts;
        let mut b0 = s.trailing_zeros() as usize;

        loop {
            let s1 = s & (s - 1);
            let b1 = s1.trailing_zeros() as usize;
            let s2 = s1 & (s1.wrapping_sub(1));
            let b2 = s2.trailing_zeros() as usize;
            let s3 = s2 & (s2.wrapping_sub(1));
            let b3 = s3.trailing_zeros() as usize;
            let s4 = s3 & (s3.wrapping_sub(1));
            let b4 = s4.trailing_zeros() as usize;

            let p0 = b0 & 63;
            let p1 = b1 & 63;
            let p2 = b2 & 63;
            let p3 = b3 & 63;

            let w0 = load_u64_le(window, p0);
            let w1 = load_u64_le(window, p1);
            let w2 = load_u64_le(window, p2);
            let w3 = load_u64_le(window, p3);

            let k0 = resolve(window, p0, w0, b1.wrapping_sub(b0));
            let k1 = resolve(window, p1, w1, b2.wrapping_sub(b1));
            let k2 = resolve(window, p2, w2, b3.wrapping_sub(b2));
            let k3 = resolve(window, p3, w3, b4.wrapping_sub(b3));

            let k_packed = (k0 as u32)
                | ((k1 as u32) << 8)
                | ((k2 as u32) << 16)
                | ((k3 as u32) << 24);
            std::ptr::write_unaligned(kp.cast::<u32>(), k_packed);

            *sp = chunk_start.wrapping_add(p0 as u32);
            *sp.add(1) = chunk_start.wrapping_add(p1 as u32);
            *sp.add(2) = chunk_start.wrapping_add(p2 as u32);
            *sp.add(3) = chunk_start.wrapping_add(p3 as u32);

            kp = kp.add(4);
            sp = sp.add(4);
            s = s4;
            b0 = b4;
            if s <= last_mask {
                break;
            }
        }

        kinds.set_len(base_len + total);
        offsets.set_len(base_len + total);
    }
}

/// Drains safe prefix tokens `[bit .. stop_bit)` in a complex chunk directly into SoA buffers.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn drain_run_compact(
    window: &[u8; 72],
    chunk_start: u32,
    mut s: u64,
    mut bit: usize,
    stop_bit: usize,
    kinds: &mut Vec<u8>,
    offsets: &mut Vec<u32>,
    resolve: impl Fn(&[u8; 72], usize, u64, usize) -> u8,
) -> (u64, usize) {
    let valid = s & ((1u64 << stop_bit) - 1);
    let total = valid.count_ones() as usize;
    if total == 0 {
        return (s, bit);
    }
    kinds.reserve(total);
    offsets.reserve(total);
    let base_len = kinds.len();
    debug_assert_eq!(base_len, offsets.len());

    // SAFETY: `kinds` and `offsets` reserved `total` slots, and the loop executes exactly `total`
    // iterations (one per set bit in `s` strictly below `stop_bit`).
    unsafe {
        let mut kp = kinds.as_mut_ptr().add(base_len);
        let mut sp = offsets.as_mut_ptr().add(base_len);
        while bit < stop_bit {
            let b = bit & 63;
            let rest = s & (s - 1);
            let next_b = rest.trailing_zeros() as usize;
            let word = load_u64_le(window, b);
            let tok_len = next_b.wrapping_sub(b);
            *kp = resolve(window, b, word, tok_len);
            *sp = chunk_start.wrapping_add(b as u32);
            kp = kp.add(1);
            sp = sp.add(1);
            s = rest;
            bit = next_b;
        }
        kinds.set_len(base_len + total);
        offsets.set_len(base_len + total);
    }
    (s, bit)
}

/// Classify a 64-byte slice into `ChunkMasks`.
#[inline(always)]
pub(crate) fn classify_chunk64(chunk: &[u8; 64]) -> ChunkMasks {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64; `chunk` is guaranteed 64 bytes.
        unsafe { aarch64_impl::classify_chunk64(chunk) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::classify_chunk64(chunk)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        scalar_impl::classify_chunk64(chunk)
    }
}

/// Find the first occurrence of `needle` in `bytes`.
#[inline]
pub(crate) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_impl::find_byte(needle, bytes) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::find_byte(needle, bytes)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        scalar_impl::find_byte(needle, bytes)
    }
}

/// Find the first occurrence of `a` or `b` in `bytes`.
#[inline]
pub(crate) fn find_byte2(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_impl::find_byte2(a, b, bytes) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::find_byte2(a, b, bytes)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        scalar_impl::find_byte2(a, b, bytes)
    }
}

/// Find the first occurrence of `a`, `b`, `c`, or `d` in `bytes`.
#[inline]
pub(crate) fn find_byte4(a: u8, b: u8, c: u8, d: u8, bytes: &[u8]) -> Option<usize> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_impl::find_byte4(a, b, c, d, bytes) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::find_byte4(a, b, c, d, bytes)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        scalar_impl::find_byte4(a, b, c, d, bytes)
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod aarch64_impl {
    use super::{
        AMP_BITS, COLON_BITS, ChunkMasks, DIGIT_BITS, HI_TABLE, HI2_TABLE, IDENT_CONT_BITS,
        LO_TABLE, LO2_TABLE, MAYBE_MULTI_BITS, SIMPLE_PUNCT_BITS, WS_BITS,
    };
    use std::arch::aarch64::{
        uint8x16_t, vandq_u8, vceqq_u8, vdupq_n_u8, vgetq_lane_u64, vld1q_u8, vmaxvq_u8, vorrq_u8,
        vpaddq_u8, vqtbl1q_u8, vreinterpretq_u64_u8, vshrq_n_u8, vtstq_u8,
    };

    const BIT_MASK: [u8; 16] = [
        0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40,
        0x80,
    ];

    /// Pack four 16-byte comparison masks (each lane `0xFF` or `0x00`) into one `u64`.
    #[inline(always)]
    unsafe fn movemask_bulk(
        p0: uint8x16_t,
        p1: uint8x16_t,
        p2: uint8x16_t,
        p3: uint8x16_t,
        bit_mask: uint8x16_t,
    ) -> u64 {
        unsafe {
            let t0 = vandq_u8(p0, bit_mask);
            let t1 = vandq_u8(p1, bit_mask);
            let t2 = vandq_u8(p2, bit_mask);
            let t3 = vandq_u8(p3, bit_mask);
            let sum0 = vpaddq_u8(t0, t1);
            let sum1 = vpaddq_u8(t2, t3);
            let sum0 = vpaddq_u8(sum0, sum1);
            let sum0 = vpaddq_u8(sum0, sum0);
            vgetq_lane_u64::<0>(vreinterpretq_u64_u8(sum0))
        }
    }

    /// Pack one 16-byte comparison mask (each lane `0xFF` or `0x00`) into a `u16`.
    #[inline(always)]
    unsafe fn movemask16(p: uint8x16_t, bit_mask: uint8x16_t) -> u16 {
        unsafe {
            let t = vandq_u8(p, bit_mask);
            let sum = vpaddq_u8(t, t);
            let sum = vpaddq_u8(sum, sum);
            let sum = vpaddq_u8(sum, sum);
            vgetq_lane_u64::<0>(vreinterpretq_u64_u8(sum)) as u16
        }
    }

    #[inline(always)]
    pub(super) unsafe fn classify_chunk64(chunk: &[u8; 64]) -> ChunkMasks {
        unsafe {
            let ptr = chunk.as_ptr();
            let v0 = vld1q_u8(ptr);
            let v1 = vld1q_u8(ptr.add(16));
            let v2 = vld1q_u8(ptr.add(32));
            let v3 = vld1q_u8(ptr.add(48));

            let nibble_mask = vdupq_n_u8(0x0F);
            let lo0 = vandq_u8(v0, nibble_mask);
            let lo1 = vandq_u8(v1, nibble_mask);
            let lo2 = vandq_u8(v2, nibble_mask);
            let lo3 = vandq_u8(v3, nibble_mask);
            let hi0 = vshrq_n_u8::<4>(v0);
            let hi1 = vshrq_n_u8::<4>(v1);
            let hi2 = vshrq_n_u8::<4>(v2);
            let hi3 = vshrq_n_u8::<4>(v3);

            let lo_tbl = vld1q_u8(LO_TABLE.as_ptr());
            let hi_tbl = vld1q_u8(HI_TABLE.as_ptr());
            let c0 = vandq_u8(vqtbl1q_u8(lo_tbl, lo0), vqtbl1q_u8(hi_tbl, hi0));
            let c1 = vandq_u8(vqtbl1q_u8(lo_tbl, lo1), vqtbl1q_u8(hi_tbl, hi1));
            let c2 = vandq_u8(vqtbl1q_u8(lo_tbl, lo2), vqtbl1q_u8(hi_tbl, hi2));
            let c3 = vandq_u8(vqtbl1q_u8(lo_tbl, lo3), vqtbl1q_u8(hi_tbl, hi3));

            let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
            let ws_bits = vdupq_n_u8(WS_BITS);
            let id_bits = vdupq_n_u8(IDENT_CONT_BITS);
            let dig_bits = vdupq_n_u8(DIGIT_BITS);
            let col_bits = vdupq_n_u8(COLON_BITS);
            let amp_bits = vdupq_n_u8(AMP_BITS);

            let ws = movemask_bulk(
                vtstq_u8(c0, ws_bits),
                vtstq_u8(c1, ws_bits),
                vtstq_u8(c2, ws_bits),
                vtstq_u8(c3, ws_bits),
                bit_mask,
            );
            let ident_cont = movemask_bulk(
                vtstq_u8(c0, id_bits),
                vtstq_u8(c1, id_bits),
                vtstq_u8(c2, id_bits),
                vtstq_u8(c3, id_bits),
                bit_mask,
            );
            let digit = movemask_bulk(
                vtstq_u8(c0, dig_bits),
                vtstq_u8(c1, dig_bits),
                vtstq_u8(c2, dig_bits),
                vtstq_u8(c3, dig_bits),
                bit_mask,
            );
            let colon = movemask_bulk(
                vtstq_u8(c0, col_bits),
                vtstq_u8(c1, col_bits),
                vtstq_u8(c2, col_bits),
                vtstq_u8(c3, col_bits),
                bit_mask,
            );
            let amp = movemask_bulk(
                vtstq_u8(c0, amp_bits),
                vtstq_u8(c1, amp_bits),
                vtstq_u8(c2, amp_bits),
                vtstq_u8(c3, amp_bits),
                bit_mask,
            );

            let lo2_tbl = vld1q_u8(LO2_TABLE.as_ptr());
            let hi2_tbl = vld1q_u8(HI2_TABLE.as_ptr());
            let p0 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo0), vqtbl1q_u8(hi2_tbl, hi0));
            let p1 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo1), vqtbl1q_u8(hi2_tbl, hi1));
            let p2 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo2), vqtbl1q_u8(hi2_tbl, hi2));
            let p3 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo3), vqtbl1q_u8(hi2_tbl, hi3));

            let sp_bits = vdupq_n_u8(SIMPLE_PUNCT_BITS);
            let mm_bits = vdupq_n_u8(MAYBE_MULTI_BITS);

            let simple_punct = movemask_bulk(
                vtstq_u8(p0, sp_bits),
                vtstq_u8(p1, sp_bits),
                vtstq_u8(p2, sp_bits),
                vtstq_u8(p3, sp_bits),
                bit_mask,
            );
            let maybe_multi = movemask_bulk(
                vtstq_u8(p0, mm_bits),
                vtstq_u8(p1, mm_bits),
                vtstq_u8(p2, mm_bits),
                vtstq_u8(p3, mm_bits),
                bit_mask,
            );

            ChunkMasks {
                ws,
                ident_cont,
                digit,
                simple_punct,
                maybe_multi,
                colon,
                amp,
            }
        }
    }

    #[inline]
    pub(super) unsafe fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
        unsafe {
            let len = bytes.len();
            let ptr = bytes.as_ptr();
            let vn = vdupq_n_u8(needle);
            let mut offset = 0usize;

            while offset + 64 <= len {
                let m0 = vceqq_u8(vld1q_u8(ptr.add(offset)), vn);
                let m1 = vceqq_u8(vld1q_u8(ptr.add(offset + 16)), vn);
                let m2 = vceqq_u8(vld1q_u8(ptr.add(offset + 32)), vn);
                let m3 = vceqq_u8(vld1q_u8(ptr.add(offset + 48)), vn);
                let any = vorrq_u8(vorrq_u8(m0, m1), vorrq_u8(m2, m3));
                if vmaxvq_u8(any) != 0 {
                    let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                    let mask = movemask_bulk(m0, m1, m2, m3, bit_mask);
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 64;
            }

            while offset + 16 <= len {
                let m = vceqq_u8(vld1q_u8(ptr.add(offset)), vn);
                if vmaxvq_u8(m) != 0 {
                    let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                    let mask = movemask16(m, bit_mask);
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 16;
            }

            while offset < len {
                if *bytes.get_unchecked(offset) == needle {
                    return Some(offset);
                }
                offset += 1;
            }
            None
        }
    }

    #[inline]
    pub(super) unsafe fn find_byte2(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
        unsafe {
            let len = bytes.len();
            let ptr = bytes.as_ptr();
            let va = vdupq_n_u8(a);
            let vb = vdupq_n_u8(b);
            let mut offset = 0usize;

            while offset + 64 <= len {
                let v0 = vld1q_u8(ptr.add(offset));
                let v1 = vld1q_u8(ptr.add(offset + 16));
                let v2 = vld1q_u8(ptr.add(offset + 32));
                let v3 = vld1q_u8(ptr.add(offset + 48));
                let m0 = vorrq_u8(vceqq_u8(v0, va), vceqq_u8(v0, vb));
                let m1 = vorrq_u8(vceqq_u8(v1, va), vceqq_u8(v1, vb));
                let m2 = vorrq_u8(vceqq_u8(v2, va), vceqq_u8(v2, vb));
                let m3 = vorrq_u8(vceqq_u8(v3, va), vceqq_u8(v3, vb));
                let any = vorrq_u8(vorrq_u8(m0, m1), vorrq_u8(m2, m3));
                if vmaxvq_u8(any) != 0 {
                    let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                    let mask = movemask_bulk(m0, m1, m2, m3, bit_mask);
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 64;
            }

            while offset + 16 <= len {
                let v = vld1q_u8(ptr.add(offset));
                let m = vorrq_u8(vceqq_u8(v, va), vceqq_u8(v, vb));
                if vmaxvq_u8(m) != 0 {
                    let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                    let mask = movemask16(m, bit_mask);
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 16;
            }

            while offset < len {
                let byte = *bytes.get_unchecked(offset);
                if byte == a || byte == b {
                    return Some(offset);
                }
                offset += 1;
            }
            None
        }
    }

    #[inline]
    pub(super) unsafe fn find_byte4(a: u8, b: u8, c: u8, d: u8, bytes: &[u8]) -> Option<usize> {
        unsafe {
            let len = bytes.len();
            let ptr = bytes.as_ptr();
            let va = vdupq_n_u8(a);
            let vb = vdupq_n_u8(b);
            let vc = vdupq_n_u8(c);
            let vd = vdupq_n_u8(d);
            let mut offset = 0usize;

            while offset + 16 <= len {
                let v = vld1q_u8(ptr.add(offset));
                let m = vorrq_u8(
                    vorrq_u8(vceqq_u8(v, va), vceqq_u8(v, vb)),
                    vorrq_u8(vceqq_u8(v, vc), vceqq_u8(v, vd)),
                );
                if vmaxvq_u8(m) != 0 {
                    let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                    let mask = movemask16(m, bit_mask);
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 16;
            }

            while offset < len {
                let byte = *bytes.get_unchecked(offset);
                if byte == a || byte == b || byte == c || byte == d {
                    return Some(offset);
                }
                offset += 1;
            }
            None
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86_64_impl {
    use super::{
        AMP_BITS, COLON_BITS, ChunkMasks, DIGIT_BITS, HI_TABLE, HI2_TABLE, IDENT_CONT_BITS,
        LO_TABLE, LO2_TABLE, MAYBE_MULTI_BITS, SIMPLE_PUNCT_BITS, WS_BITS,
    };
    use std::arch::x86_64::{
        __m128i, __m256i, _mm_and_si128, _mm_cmpeq_epi8, _mm_loadu_si128, _mm_movemask_epi8,
        _mm_or_si128, _mm_set1_epi8, _mm_setzero_si128, _mm_shuffle_epi8, _mm_srli_epi16,
        _mm256_and_si256, _mm256_broadcastsi128_si256, _mm256_cmpeq_epi8, _mm256_loadu_si256,
        _mm256_movemask_epi8, _mm256_set1_epi8, _mm256_setzero_si256, _mm256_shuffle_epi8,
        _mm256_srli_epi16,
    };

    #[inline(always)]
    pub(super) fn classify_chunk64(chunk: &[u8; 64]) -> ChunkMasks {
        if std::is_x86_feature_detected!("avx2") {
            // SAFETY: AVX2 checked at runtime; `chunk` is 64 bytes.
            unsafe { classify_chunk64_avx2(chunk) }
        } else if std::is_x86_feature_detected!("ssse3") {
            // SAFETY: SSSE3 checked at runtime; `chunk` is 64 bytes.
            unsafe { classify_chunk64_ssse3(chunk) }
        } else {
            super::scalar_impl::classify_chunk64(chunk)
        }
    }

    #[target_feature(enable = "avx2")]
    unsafe fn classify_chunk64_avx2(chunk: &[u8; 64]) -> ChunkMasks {
        unsafe {
            let ptr = chunk.as_ptr();
            let lo_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>()));
            let hi_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>()));
            let lo2_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(LO2_TABLE.as_ptr().cast::<__m128i>()));
            let hi2_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>()));
            let nibble_mask = _mm256_set1_epi8(0x0F);
            let ws_bits = _mm256_set1_epi8(WS_BITS as i8);
            let id_bits = _mm256_set1_epi8(IDENT_CONT_BITS as i8);
            let dig_bits = _mm256_set1_epi8(DIGIT_BITS as i8);
            let sp_bits = _mm256_set1_epi8(SIMPLE_PUNCT_BITS as i8);
            let mm_bits = _mm256_set1_epi8(MAYBE_MULTI_BITS as i8);
            let col_bits = _mm256_set1_epi8(COLON_BITS as i8);
            let amp_bits = _mm256_set1_epi8(AMP_BITS as i8);
            let zero = _mm256_setzero_si256();

            let v0 = _mm256_loadu_si256(ptr.cast::<__m256i>());
            let v1 = _mm256_loadu_si256(ptr.add(32).cast::<__m256i>());

            let lo0 = _mm256_and_si256(v0, nibble_mask);
            let lo1 = _mm256_and_si256(v1, nibble_mask);
            let hi0 = _mm256_and_si256(_mm256_srli_epi16::<4>(v0), nibble_mask);
            let hi1 = _mm256_and_si256(_mm256_srli_epi16::<4>(v1), nibble_mask);

            let c0 = _mm256_and_si256(
                _mm256_shuffle_epi8(lo_tbl, lo0),
                _mm256_shuffle_epi8(hi_tbl, hi0),
            );
            let c1 = _mm256_and_si256(
                _mm256_shuffle_epi8(lo_tbl, lo1),
                _mm256_shuffle_epi8(hi_tbl, hi1),
            );
            let p0 = _mm256_and_si256(
                _mm256_shuffle_epi8(lo2_tbl, lo0),
                _mm256_shuffle_epi8(hi2_tbl, hi0),
            );
            let p1 = _mm256_and_si256(
                _mm256_shuffle_epi8(lo2_tbl, lo1),
                _mm256_shuffle_epi8(hi2_tbl, hi1),
            );

            let m2 = |a, b, bits| -> u64 {
                let m0 = !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_and_si256(a, bits), zero))
                    as u32);
                let m1 = !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_and_si256(b, bits), zero))
                    as u32);
                (m0 as u64) | ((m1 as u64) << 32)
            };

            ChunkMasks {
                ws: m2(c0, c1, ws_bits),
                ident_cont: m2(c0, c1, id_bits),
                digit: m2(c0, c1, dig_bits),
                simple_punct: m2(p0, p1, sp_bits),
                maybe_multi: m2(p0, p1, mm_bits),
                colon: m2(c0, c1, col_bits),
                amp: m2(c0, c1, amp_bits),
            }
        }
    }

    #[target_feature(enable = "ssse3")]
    unsafe fn classify_chunk64_ssse3(chunk: &[u8; 64]) -> ChunkMasks {
        unsafe {
            let ptr = chunk.as_ptr();
            let lo_tbl = _mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>());
            let hi_tbl = _mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>());
            let lo2_tbl = _mm_loadu_si128(LO2_TABLE.as_ptr().cast::<__m128i>());
            let hi2_tbl = _mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>());
            let nibble_mask = _mm_set1_epi8(0x0F);
            let ws_bits = _mm_set1_epi8(WS_BITS as i8);
            let id_bits = _mm_set1_epi8(IDENT_CONT_BITS as i8);
            let dig_bits = _mm_set1_epi8(DIGIT_BITS as i8);
            let sp_bits = _mm_set1_epi8(SIMPLE_PUNCT_BITS as i8);
            let mm_bits = _mm_set1_epi8(MAYBE_MULTI_BITS as i8);
            let col_bits = _mm_set1_epi8(COLON_BITS as i8);
            let amp_bits = _mm_set1_epi8(AMP_BITS as i8);
            let zero = _mm_setzero_si128();

            let mut ws = 0u64;
            let mut ident_cont = 0u64;
            let mut digit = 0u64;
            let mut simple_punct = 0u64;
            let mut maybe_multi = 0u64;
            let mut colon = 0u64;
            let mut amp = 0u64;

            for lane in 0..4usize {
                let v = _mm_loadu_si128(ptr.add(lane * 16).cast::<__m128i>());
                let lo = _mm_and_si128(v, nibble_mask);
                let hi = _mm_and_si128(_mm_srli_epi16::<4>(v), nibble_mask);
                let c = _mm_and_si128(_mm_shuffle_epi8(lo_tbl, lo), _mm_shuffle_epi8(hi_tbl, hi));
                let p = _mm_and_si128(_mm_shuffle_epi8(lo2_tbl, lo), _mm_shuffle_epi8(hi2_tbl, hi));

                let sh = lane * 16;
                ws |= (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(c, ws_bits), zero)) as u16)
                    as u64)
                    << sh;
                ident_cont |= (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(c, id_bits), zero))
                    as u16) as u64)
                    << sh;
                digit |= (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(c, dig_bits), zero))
                    as u16) as u64)
                    << sh;
                simple_punct |=
                    (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(p, sp_bits), zero)) as u16)
                        as u64)
                        << sh;
                maybe_multi |= (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(p, mm_bits), zero))
                    as u16) as u64)
                    << sh;
                colon |= (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(c, col_bits), zero))
                    as u16) as u64)
                    << sh;
                amp |= (!(_mm_movemask_epi8(_mm_cmpeq_epi8(_mm_and_si128(c, amp_bits), zero))
                    as u16) as u64)
                    << sh;
            }
            ChunkMasks {
                ws,
                ident_cont,
                digit,
                simple_punct,
                maybe_multi,
                colon,
                amp,
            }
        }
    }

    #[inline]
    pub(super) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
        // SAFETY: SSE2 is mandatory on x86_64.
        unsafe {
            let len = bytes.len();
            let ptr = bytes.as_ptr();
            let vn = _mm_set1_epi8(needle as i8);
            let mut offset = 0usize;
            while offset + 16 <= len {
                let v = _mm_loadu_si128(ptr.add(offset).cast::<__m128i>());
                let mask = _mm_movemask_epi8(_mm_cmpeq_epi8(v, vn)) as u32;
                if mask != 0 {
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 16;
            }
            while offset < len {
                if *bytes.get_unchecked(offset) == needle {
                    return Some(offset);
                }
                offset += 1;
            }
            None
        }
    }

    #[inline]
    pub(super) fn find_byte2(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
        // SAFETY: SSE2 is mandatory on x86_64.
        unsafe {
            let len = bytes.len();
            let ptr = bytes.as_ptr();
            let va = _mm_set1_epi8(a as i8);
            let vb = _mm_set1_epi8(b as i8);
            let mut offset = 0usize;
            while offset + 16 <= len {
                let v = _mm_loadu_si128(ptr.add(offset).cast::<__m128i>());
                let m = _mm_or_si128(_mm_cmpeq_epi8(v, va), _mm_cmpeq_epi8(v, vb));
                let mask = _mm_movemask_epi8(m) as u32;
                if mask != 0 {
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 16;
            }
            while offset < len {
                let byte = *bytes.get_unchecked(offset);
                if byte == a || byte == b {
                    return Some(offset);
                }
                offset += 1;
            }
            None
        }
    }

    #[inline]
    pub(super) fn find_byte4(a: u8, b: u8, c: u8, d: u8, bytes: &[u8]) -> Option<usize> {
        // SAFETY: SSE2 is mandatory on x86_64.
        unsafe {
            let len = bytes.len();
            let ptr = bytes.as_ptr();
            let va = _mm_set1_epi8(a as i8);
            let vb = _mm_set1_epi8(b as i8);
            let vc = _mm_set1_epi8(c as i8);
            let vd = _mm_set1_epi8(d as i8);
            let mut offset = 0usize;
            while offset + 16 <= len {
                let v = _mm_loadu_si128(ptr.add(offset).cast::<__m128i>());
                let m = _mm_or_si128(
                    _mm_or_si128(_mm_cmpeq_epi8(v, va), _mm_cmpeq_epi8(v, vb)),
                    _mm_or_si128(_mm_cmpeq_epi8(v, vc), _mm_cmpeq_epi8(v, vd)),
                );
                let mask = _mm_movemask_epi8(m) as u32;
                if mask != 0 {
                    return Some(offset + mask.trailing_zeros() as usize);
                }
                offset += 16;
            }
            while offset < len {
                let byte = *bytes.get_unchecked(offset);
                if byte == a || byte == b || byte == c || byte == d {
                    return Some(offset);
                }
                offset += 1;
            }
            None
        }
    }
}

#[cfg(any(
    test,
    target_arch = "x86_64",
    not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    ))
))]
pub(crate) mod scalar_impl {
    use super::ChunkMasks;

    #[inline]
    pub(crate) fn classify_chunk64(chunk: &[u8; 64]) -> ChunkMasks {
        let mut ws = 0u64;
        let mut ident_cont = 0u64;
        let mut digit = 0u64;
        let mut simple_punct = 0u64;
        let mut maybe_multi = 0u64;
        let mut colon = 0u64;
        let mut amp = 0u64;
        for (i, &b) in chunk.iter().enumerate() {
            let bit = 1u64 << i;
            match b {
                b' ' | b'\t' | b'\r' | b'\n' => ws |= bit,
                b'0'..=b'9' => {
                    ident_cont |= bit;
                    digit |= bit;
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => ident_cont |= bit,
                b'(' | b')' | b',' | b';' | b'{' | b'}' | b'[' | b']' | b'@' | b'$' | b'^'
                | b'~' | b'?' | b'\\' | b'\'' => simple_punct |= bit,
                b':' => colon |= bit,
                b'&' => amp |= bit,
                b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.' => {
                    maybe_multi |= bit
                }
                _ => {}
            }
        }
        ChunkMasks {
            ws,
            ident_cont,
            digit,
            simple_punct,
            maybe_multi,
            colon,
            amp,
        }
    }

    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    #[inline]
    pub(super) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
        bytes.iter().position(|&b| b == needle)
    }

    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    #[inline]
    pub(super) fn find_byte2(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
        bytes.iter().position(|&byte| byte == a || byte == b)
    }

    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    #[inline]
    pub(super) fn find_byte4(a: u8, b: u8, c: u8, d: u8, bytes: &[u8]) -> Option<usize> {
        bytes
            .iter()
            .position(|&byte| byte == a || byte == b || byte == c || byte == d)
    }
}
