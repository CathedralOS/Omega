// AArch64 NEON / DotProd SIMD scanner backend for Stage 00.

use super::{
    CLS_COLON, CLS_FLOAT_ADJ, CLS_IDENT, CLS_MM, CLS_WS, COLON_BITS, DIGIT_BITS, FastScanState,
    HI_TABLE, HI2_TABLE, IDENT_CONT_BITS, LO_TABLE, MAYBE_MULTI_BITS, SOL_LO2_TABLE, SolChunkMasks,
    WS_BITS, ascii_class_byte, find_escaped, prefix_xor_u64,
};
use std::arch::aarch64::{
    uint8x16_t, uint8x16x2_t, vandq_u8, vbslq_u8, vceqq_u8, vdupq_n_u8, vextq_u8, vgetq_lane_u8,
    vgetq_lane_u64, vld1q_u8, vmaxvq_u8, vminq_u8, vminvq_u8, vmulq_u8, vorrq_u8, vpaddq_u8,
    vqtbl1q_u8, vqtbx2q_u8, vreinterpretq_u64_u8, vshrq_n_u8, vsriq_n_u8, vsubq_u8, vtstq_u8,
};

const BIT_MASK: [u8; 16] = [
    0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80,
];

#[inline(always)]
pub(super) unsafe fn short_radix_prefix_mask(bytes: &[u8; 65]) -> u64 {
    unsafe {
        let bytes_pointer = bytes.as_ptr();
        let zero = vdupq_n_u8(b'0');
        let case = vdupq_n_u8(0x20);
        let binary = vdupq_n_u8(b'b');
        let octal = vdupq_n_u8(b'o');
        let pair = |offset| {
            let first = vld1q_u8(bytes_pointer.add(offset));
            let next = vorrq_u8(vld1q_u8(bytes_pointer.add(offset + 1)), case);
            vandq_u8(
                vceqq_u8(first, zero),
                vorrq_u8(vceqq_u8(next, binary), vceqq_u8(next, octal)),
            )
        };
        let (p0, p1, p2, p3) = (pair(0), pair(16), pair(32), pair(48));
        let any = vorrq_u8(vorrq_u8(p0, p1), vorrq_u8(p2, p3));
        if vmaxvq_u8(any) == 0 {
            0
        } else {
            movemask_bulk(p0, p1, p2, p3, vld1q_u8(BIT_MASK.as_ptr()))
        }
    }
}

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
unsafe fn movemask16(mask_vec: uint8x16_t, bit_mask: uint8x16_t) -> u16 {
    unsafe {
        let masked_bits = vandq_u8(mask_vec, bit_mask);
        let sum = vpaddq_u8(masked_bits, masked_bits);
        let sum = vpaddq_u8(sum, sum);
        let sum = vpaddq_u8(sum, sum);
        vgetq_lane_u64::<0>(vreinterpretq_u64_u8(sum)) as u16
    }
}

/// Pack two 64-byte comparison masks (`a0..a3` and `b0..b3`) into `(u64, u64)`, sharing the
/// final `vpaddq_u8` across both halves of a 128-bit NEON register.
#[inline(always)]
unsafe fn movemask_pair(
    a0: uint8x16_t,
    a1: uint8x16_t,
    a2: uint8x16_t,
    a3: uint8x16_t,
    b0: uint8x16_t,
    b1: uint8x16_t,
    b2: uint8x16_t,
    b3: uint8x16_t,
    bit_mask: uint8x16_t,
) -> (u64, u64) {
    unsafe {
        let ta0 = vandq_u8(a0, bit_mask);
        let ta1 = vandq_u8(a1, bit_mask);
        let ta2 = vandq_u8(a2, bit_mask);
        let ta3 = vandq_u8(a3, bit_mask);
        let tb0 = vandq_u8(b0, bit_mask);
        let tb1 = vandq_u8(b1, bit_mask);
        let tb2 = vandq_u8(b2, bit_mask);
        let tb3 = vandq_u8(b3, bit_mask);
        let sa = vpaddq_u8(vpaddq_u8(ta0, ta1), vpaddq_u8(ta2, ta3));
        let sb = vpaddq_u8(vpaddq_u8(tb0, tb1), vpaddq_u8(tb2, tb3));
        let ab = vreinterpretq_u64_u8(vpaddq_u8(sa, sb));
        (vgetq_lane_u64::<0>(ab), vgetq_lane_u64::<1>(ab))
    }
}

#[inline(always)]
pub(super) unsafe fn classify_chunk64_sol(chunk: &[u8; 64]) -> SolChunkMasks {
    unsafe {
        let chunk_pointer = chunk.as_ptr();
        let v0 = vld1q_u8(chunk_pointer);
        let v1 = vld1q_u8(chunk_pointer.add(16));
        let v2 = vld1q_u8(chunk_pointer.add(32));
        let v3 = vld1q_u8(chunk_pointer.add(48));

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

        let lo2_tbl = vld1q_u8(SOL_LO2_TABLE.as_ptr());
        let hi2_tbl = vld1q_u8(HI2_TABLE.as_ptr());
        let p0 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo0), vqtbl1q_u8(hi2_tbl, hi0));
        let p1 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo1), vqtbl1q_u8(hi2_tbl, hi1));
        let p2 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo2), vqtbl1q_u8(hi2_tbl, hi2));
        let p3 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo3), vqtbl1q_u8(hi2_tbl, hi3));

        // Every valid non-complex byte sets at least one bit in `c | p`.
        // Only `"`, `/`, `#`, `` ` ``, control chars, and non-ASCII yield 0.
        let k0 = vorrq_u8(c0, p0);
        let k1 = vorrq_u8(c1, p1);
        let k2 = vorrq_u8(c2, p2);
        let k3 = vorrq_u8(c3, p3);
        let has_complex = vminvq_u8(vminq_u8(vminq_u8(k0, k1), vminq_u8(k2, k3))) == 0;

        let dig_bits = vdupq_n_u8(DIGIT_BITS);
        let c_any = vorrq_u8(vorrq_u8(c0, c1), vorrq_u8(c2, c3));
        let has_digit = vmaxvq_u8(vandq_u8(c_any, dig_bits)) != 0;

        let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
        let ws_bits = vdupq_n_u8(WS_BITS);
        let id_bits = vdupq_n_u8(IDENT_CONT_BITS);
        let mm_bits = vdupq_n_u8(MAYBE_MULTI_BITS);
        let col_bits = vdupq_n_u8(COLON_BITS);

        let (ws, ident_cont) = movemask_pair(
            vtstq_u8(c0, ws_bits),
            vtstq_u8(c1, ws_bits),
            vtstq_u8(c2, ws_bits),
            vtstq_u8(c3, ws_bits),
            vtstq_u8(c0, id_bits),
            vtstq_u8(c1, id_bits),
            vtstq_u8(c2, id_bits),
            vtstq_u8(c3, id_bits),
            bit_mask,
        );
        let (maybe_multi, colon) = movemask_pair(
            vtstq_u8(p0, mm_bits),
            vtstq_u8(p1, mm_bits),
            vtstq_u8(p2, mm_bits),
            vtstq_u8(p3, mm_bits),
            vtstq_u8(c0, col_bits),
            vtstq_u8(c1, col_bits),
            vtstq_u8(c2, col_bits),
            vtstq_u8(c3, col_bits),
            bit_mask,
        );

        SolChunkMasks {
            ws,
            ident_cont,
            maybe_multi,
            colon,
            has_complex,
            has_digit,
        }
    }
}

#[inline(always)]
pub(super) unsafe fn complex_mask64(chunk: &[u8; 64]) -> u64 {
    unsafe {
        let chunk_pointer = chunk.as_ptr();
        let v0 = vld1q_u8(chunk_pointer);
        let v1 = vld1q_u8(chunk_pointer.add(16));
        let v2 = vld1q_u8(chunk_pointer.add(32));
        let v3 = vld1q_u8(chunk_pointer.add(48));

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

        let lo2_tbl = vld1q_u8(SOL_LO2_TABLE.as_ptr());
        let hi2_tbl = vld1q_u8(HI2_TABLE.as_ptr());
        let p0 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo0), vqtbl1q_u8(hi2_tbl, hi0));
        let p1 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo1), vqtbl1q_u8(hi2_tbl, hi1));
        let p2 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo2), vqtbl1q_u8(hi2_tbl, hi2));
        let p3 = vandq_u8(vqtbl1q_u8(lo2_tbl, lo3), vqtbl1q_u8(hi2_tbl, hi3));

        let zero = vdupq_n_u8(0);
        let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
        movemask_bulk(
            vceqq_u8(vorrq_u8(c0, p0), zero),
            vceqq_u8(vorrq_u8(c1, p1), zero),
            vceqq_u8(vorrq_u8(c2, p2), zero),
            vceqq_u8(vorrq_u8(c3, p3), zero),
            bit_mask,
        )
    }
}

// Operator compatibility bitmasks aligned with `neon_class_byte` for zero-shift float
// detection:
// - `OP_POLICY` (`0x20`, on `+ - * %`) aligns directly with `NEON_EXP` (`0x20`, on `e E`).
// - `OP_RANGE` (`0x40`, strictly `'.'`) aligns directly with `NEON_DIGIT_US` (`0x40`, `0..9`, `_`).
// - `OP_RANGE | OP_SHIFT` (`0xC0`) detects `..` / `<<` triple candidates in one AND.
const OP_OR: u8 = 1 << 0;
const OP_EQUAL: u8 = 1 << 1;
const OP_ARROW: u8 = 1 << 2;
const OP_COLON: u8 = 1 << 3;
const OP_AND: u8 = 1 << 4;
const OP_POLICY: u8 = 1 << 5;
const OP_RANGE: u8 = 1 << 6;
const OP_SHIFT: u8 = 1 << 7;

/// Perfect 8-bit multiplicative hash multiplier mapping all 12 operator bytes
/// (`! % & * + - . : < = > |`) onto 12 disjoint slots of `0..16` via `((byte * 74) & 0xFF) >> 4`.
const OP_HASH_MUL: u8 = 74;

const fn op_first_byte(byte: u8) -> u8 {
    match byte {
        b'+' | b'*' | b'/' | b'%' => OP_POLICY | OP_EQUAL,
        b'-' => OP_POLICY | OP_EQUAL | OP_ARROW,
        b'=' | b'!' | b'>' => OP_EQUAL,
        b'<' => OP_EQUAL | OP_SHIFT,
        b':' => OP_COLON,
        b'.' => OP_RANGE,
        b'&' => OP_AND,
        b'|' => OP_OR,
        _ => 0,
    }
}

const fn op_second_byte(byte: u8) -> u8 {
    match byte {
        b'%' | b'!' => OP_POLICY,
        b'=' => OP_EQUAL,
        b'>' => OP_ARROW,
        b':' => OP_COLON,
        b'.' => OP_RANGE,
        b'<' => OP_SHIFT,
        b'&' => OP_AND,
        b'|' => OP_POLICY | OP_OR,
        _ => 0,
    }
}

const fn build_op_hash_table_16(is_first_byte: bool) -> [u8; 16] {
    const OP_BYTES: [u8; 12] = *b"!%&*+-.:<=>|";
    let mut table = [0u8; 16];
    let mut used = 0u16;
    let mut index = 0usize;
    while index < OP_BYTES.len() {
        let byte = OP_BYTES[index];
        let slot = (byte.wrapping_mul(OP_HASH_MUL) >> 4) as usize;
        assert!((used & (1u16 << slot)) == 0, "duplicate operator hash slot");
        used |= 1u16 << slot;
        table[slot] = if is_first_byte {
            op_first_byte(byte)
        } else {
            op_second_byte(byte)
        };
        index += 1;
    }
    table
}

const fn build_op_table_256(is_first_byte: bool) -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut index = 0usize;
    while index < 256 {
        let byte = index as u8;
        table[index] = if is_first_byte {
            op_first_byte(byte)
        } else {
            op_second_byte(byte)
        };
        index += 1;
    }
    table
}

/// In-register NEON class byte for `scan_run_neon_leaf`:
/// - `0x00`: special (`"`, `/`, `#`) or invalid/non-ASCII
/// - `0x04`: `NEON_OP` (all 12 operator bytes `! % & * + - . : < = > |`) — top nibble `0` so
///   `vsriq_n_u8::<4>(c, v * 74)` yields a valid `0..15` hash slot!
/// - `0x80`: `NEON_NON_OP` (all non-operator valid bytes) — top nibble `>= 8` so `sri #4`
///   yields `>= 128` and 1-register `vqtbl1q_u8` returns `0` automatically!
/// - `0x01`: `CLS_WS` (`' '`, `'\t'`, `'\r'`, `'\n'`)
/// - `0x02`: `CLS_IDENT` (`a-z`, `A-Z`, `0-9`, `_`)
/// - `0x08`: `NEON_BO` (`'b'`, `'B'`, `'o'`, `'O'`) — pairs directly with `NEON_ZERO >> 1` (`0x08`)
///   so `0b`/`0B`/`0o`/`0O` detection fires on ~0.01% of chunks with zero false positives
///   on `0x`, `0u64`, `00`, `100`, or `x0_1`!
/// - `0x10`: `NEON_ZERO` (strictly `'0'`) — omitted from `NEON_CARRY_NONSTART` so `prev_c`
///   carries `NEON_ZERO` ONLY when byte 63 was a `'0'` token start.
/// - `0x20`: `NEON_EXP` (`'e'`, `'E'`) — directly aligned with `OP_POLICY` (`0x20`).
/// - `0x40`: `NEON_DIGIT_US` (`'0'..='9'`, `'_'`) — directly aligned with `OP_RANGE` (`0x40`).
const NEON_OP: u8 = 0x04;
const NEON_BO: u8 = 0x08;
const NEON_ZERO: u8 = 0x10;
const NEON_EXP: u8 = 0x20;
const NEON_DIGIT_US: u8 = 0x40;
const NEON_NON_OP: u8 = 0x80;
const NEON_CARRY_NONSTART: u8 =
    CLS_WS | CLS_IDENT | NEON_BO | NEON_EXP | NEON_DIGIT_US | NEON_NON_OP;

const fn neon_class_byte(byte: u8) -> u8 {
    match byte {
        b' ' | b'\t' | b'\r' | b'\n' => NEON_NON_OP | CLS_WS,
        b'0' => NEON_NON_OP | CLS_IDENT | NEON_DIGIT_US | NEON_ZERO,
        b'1'..=b'9' | b'_' => NEON_NON_OP | CLS_IDENT | NEON_DIGIT_US,
        b'b' | b'B' | b'o' | b'O' => NEON_NON_OP | CLS_IDENT | NEON_BO,
        b'e' | b'E' => NEON_NON_OP | CLS_IDENT | NEON_EXP,
        b'a'..=b'z' | b'A'..=b'Z' => NEON_NON_OP | CLS_IDENT,
        b':' | b'.' | b'+' | b'-' | b'&' | b'!' | b'%' | b'*' | b'<' | b'=' | b'>' | b'|' => {
            NEON_OP
        }
        b'$' | b'\'' | b'(' | b')' | b',' | b';' | b'?' | b'@' | b'[' | b'\\' | b']' | b'^'
        | b'{' | b'}' | b'~' => NEON_NON_OP,
        _ => 0,
    }
}

const fn build_neon_table_16(base: u8) -> [u8; 16] {
    let mut table = [0u8; 16];
    let mut index = 0usize;
    while index < 16 {
        table[index] = neon_class_byte(base + index as u8);
        index += 1;
    }
    table
}

const fn build_neon_table_32(base: u8) -> [u8; 32] {
    let mut table = [0u8; 32];
    let mut index = 0usize;
    while index < 32 {
        table[index] = neon_class_byte(base + index as u8);
        index += 1;
    }
    table
}

const fn build_neon_class_256() -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut index = 0usize;
    while index < 256 {
        table[index] = neon_class_byte(index as u8);
        index += 1;
    }
    table
}

const fn build_ascii_class_256() -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut index = 0usize;
    while index < 256 {
        table[index] = ascii_class_byte(index as u8);
        index += 1;
    }
    table
}

static NEON_TBL_00_0F: [u8; 16] = build_neon_table_16(0x00);
static NEON_TBL_20_3F: [u8; 32] = build_neon_table_32(0x20);
static NEON_TBL_40_5F: [u8; 32] = build_neon_table_32(0x40);
static NEON_TBL_60_7F: [u8; 32] = build_neon_table_32(0x60);
static OP_FIRST_16: [u8; 16] = build_op_hash_table_16(true);
static OP_SECOND_16: [u8; 16] = build_op_hash_table_16(false);
static NEON_CLASS_256: [u8; 256] = build_neon_class_256();
static OP_FIRST_256: [u8; 256] = build_op_table_256(true);
static OP_SECOND_256: [u8; 256] = build_op_table_256(false);
static ASCII_CLASS_256: [u8; 256] = build_ascii_class_256();

#[inline(always)]
unsafe fn classify_16_tbx(
    input_vec: uint8x16_t,
    t00: uint8x16_t,
    t20: uint8x16x2_t,
    t40: uint8x16x2_t,
    t60: uint8x16x2_t,
    v20: uint8x16_t,
) -> uint8x16_t {
    unsafe {
        let class_vec = vqtbl1q_u8(t00, input_vec);
        let s1 = vsubq_u8(input_vec, v20);
        let class_vec = vqtbx2q_u8(class_vec, t20, s1);
        let s2 = vsubq_u8(s1, v20);
        let class_vec = vqtbx2q_u8(class_vec, t40, s2);
        let s3 = vsubq_u8(s2, v20);
        vqtbx2q_u8(class_vec, t60, s3)
    }
}

#[inline(always)]
unsafe fn or_lanes_u64(input_vec: uint8x16_t) -> u64 {
    unsafe {
        let lanes_u64 = vreinterpretq_u64_u8(input_vec);
        vgetq_lane_u64::<0>(lanes_u64) | vgetq_lane_u64::<1>(lanes_u64)
    }
}

#[inline(always)]
unsafe fn resolve_pairs_greedy_inline(
    bytes_pointer: *const u8,
    source_len: usize,
    chunk_start: usize,
    mut remaining_pairs: u64,
    active: u64,
) -> Option<u64> {
    unsafe {
        let mut op_cont = 0u64;
        while remaining_pairs != 0 {
            let bit_pos = remaining_pairs.trailing_zeros() as usize;
            let abs_pos = chunk_start + bit_pos;
            let pair = std::ptr::read_unaligned(bytes_pointer.add(abs_pos - 1).cast::<u16>())
                .to_le_bytes();
            let matched = *OP_FIRST_256.get_unchecked(pair[0] as usize)
                & *OP_SECOND_256.get_unchecked(pair[1] as usize);
            if matched != 0 {
                if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                    let next_abs = abs_pos + 1;
                    let third_active = bit_pos >= 63 || ((active >> (bit_pos + 1)) & 1) != 0;
                    let has_third = if third_active && next_abs < source_len {
                        let third_byte = *bytes_pointer.add(next_abs);
                        let third_cls = *OP_SECOND_256.get_unchecked(third_byte as usize);
                        ((matched & OP_RANGE) != 0 && (third_cls & OP_EQUAL) != 0)
                            || ((matched & OP_SHIFT) != 0 && (third_cls & OP_POLICY) != 0)
                    } else {
                        false
                    };
                    if has_third {
                        if bit_pos == 63 {
                            return None;
                        }
                        op_cont |= 3u64 << bit_pos;
                        remaining_pairs &= !(7u64 << bit_pos);
                        continue;
                    }
                }
                op_cont |= 1u64 << bit_pos;
                remaining_pairs &= !(3u64 << bit_pos);
            } else {
                remaining_pairs &= remaining_pairs - 1;
            }
        }
        Some(op_cont)
    }
}

#[inline(always)]
unsafe fn swar_has_triple_op_64(
    bytes_pointer: *const u8,
    source_len: usize,
    chunk_start: usize,
    has_range: bool,
    has_shift: bool,
) -> bool {
    unsafe {
        let chunk_pointer = bytes_pointer.add(chunk_start);
        if has_range {
            let mut w_idx = 0usize;
            while w_idx < 8 {
                let word = std::ptr::read_unaligned(chunk_pointer.add(w_idx * 8).cast::<u64>());
                let xor_word = word ^ 0x3D3D_3D3D_3D3D_3D3Du64;
                let mut eq = xor_word.wrapping_sub(0x0101_0101_0101_0101u64)
                    & !xor_word
                    & 0x8080_8080_8080_8080u64;
                while eq != 0 {
                    let lane = (eq.trailing_zeros() >> 3) as usize;
                    eq &= eq - 1;
                    let abs_pos = chunk_start + w_idx * 8 + lane;
                    if abs_pos >= 2
                        && *bytes_pointer.add(abs_pos - 1) == b'.'
                        && *bytes_pointer.add(abs_pos - 2) == b'.'
                    {
                        return true;
                    }
                }
                w_idx += 1;
            }
            if *chunk_pointer.add(63) == b'.'
                && *chunk_pointer.add(62) == b'.'
                && chunk_start + 64 < source_len
                && *bytes_pointer.add(chunk_start + 64) == b'='
            {
                return true;
            }
        }
        if has_shift {
            let mut byte_pos = 0usize;
            while byte_pos < 64 {
                if *chunk_pointer.add(byte_pos) == b'<' {
                    let abs_pos = chunk_start + byte_pos;
                    if abs_pos > 0 && *bytes_pointer.add(abs_pos - 1) == b'<' {
                        let next_abs = abs_pos + 1;
                        if next_abs < source_len
                            && matches!(*bytes_pointer.add(next_abs), b'%' | b'!' | b'|')
                        {
                            return true;
                        }
                    }
                }
                byte_pos += 1;
            }
        }
        false
    }
}

#[inline(always)]
unsafe fn chunk_has_real_float_boundary_gpr(
    bytes_pointer: *const u8,
    source_len: usize,
    chunk_start: usize,
    prev_c_b: u8,
    prev_f_b: u8,
    active: u64,
) -> bool {
    unsafe {
        let chunk_pointer = bytes_pointer.add(chunk_start);
        let mut prev_was_dig_us = (prev_c_b & NEON_DIGIT_US) != 0;
        let mut prev_was_exp = (prev_c_b & NEON_EXP) != 0;
        let mut prev_was_dot = (prev_f_b & OP_RANGE) != 0;
        let mut byte_pos = 0usize;
        while byte_pos < 64 {
            if ((active >> byte_pos) & 1) == 0 {
                prev_was_dig_us = false;
                prev_was_exp = false;
                prev_was_dot = false;
                byte_pos += 1;
                continue;
            }
            let curr = *chunk_pointer.add(byte_pos);
            let abs_pos = chunk_start + byte_pos;
            if curr == b'.' {
                if prev_was_dig_us {
                    let next = if abs_pos + 1 < source_len {
                        *bytes_pointer.add(abs_pos + 1)
                    } else {
                        0
                    };
                    if next != b'.' && !next.is_ascii_alphabetic() && next != b'_' {
                        return true;
                    }
                }
                prev_was_dig_us = false;
                prev_was_exp = false;
                prev_was_dot = true;
            } else if curr == b'+' || curr == b'-' {
                if prev_was_exp && abs_pos >= 2 {
                    let prev2 = *bytes_pointer.add(abs_pos - 2);
                    if prev2.is_ascii_digit() || prev2 == b'_' || prev2 == b'.' {
                        return true;
                    }
                }
                prev_was_dig_us = false;
                prev_was_exp = false;
                prev_was_dot = false;
            } else {
                if prev_was_dot && curr.is_ascii_digit() {
                    let prev2_dot = abs_pos >= 2 && *bytes_pointer.add(abs_pos - 2) == b'.';
                    let prev3_dot =
                        prev2_dot && abs_pos >= 3 && *bytes_pointer.add(abs_pos - 3) == b'.';
                    if !prev2_dot || prev3_dot {
                        return true;
                    }
                }
                prev_was_dig_us = curr.is_ascii_digit() || curr == b'_';
                prev_was_exp = (curr | 0x20) == b'e';
                prev_was_dot = false;
            }
            byte_pos += 1;
        }
        false
    }
}

#[inline(always)]
unsafe fn canonical_prev_class(
    bytes_pointer: *const u8,
    chunk_index: usize,
    prev_neon_class: u8,
) -> u8 {
    unsafe {
        if chunk_index == 0 || prev_neon_class == 0 {
            return 0;
        }
        let prev_byte = *bytes_pointer.add(chunk_index * 64 - 1);
        let full = *ASCII_CLASS_256.get_unchecked(prev_byte as usize);
        if (prev_neon_class & NEON_OP) != 0 {
            full
        } else {
            full & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
        }
    }
}

#[inline(always)]
unsafe fn neon_prev_state_from_canonical(state: &FastScanState) -> (u8, u8) {
    unsafe {
        if state.chunk_idx == 0 || state.previous_byte_class == 0 {
            return (0, 0);
        }
        let full = *NEON_CLASS_256.get_unchecked(state.prev_byte as usize);
        if (state.previous_byte_class & (CLS_COLON | CLS_MM)) != 0 {
            (full, *OP_FIRST_256.get_unchecked(state.prev_byte as usize))
        } else {
            (full & NEON_CARRY_NONSTART, 0)
        }
    }
}

enum NeonLeafExit {
    Done,
    ColdBridge,
    CheckRadix {
        chunk_start: usize,
        starts: u64,
        non_trivia: u64,
        next_previous_byte_class: u8,
        next_prev_in_string: u64,
        next_prev_escaped: u64,
        next_open_string_start: usize,
        next_prev_in_line_comment: u64,
        next_prev_slash: u64,
    },
    CheckRadixPrev {
        prev_chunk_start: usize,
        prev_starts: u64,
    },
}

/// Unified 100% call-free, ZERO-SPILL Apple M4 / AArch64 NEON Stage-1 scanner.
///
/// - 7-register `vqtbl1q_u8`+`vqtbx2q_u8` ASCII classifier (replaces spilling `vqtbl4q_u8`).
/// - 2-instruction `mul.16b`+`sri.16b` multiplicative-hash 1-register `vqtbl1q_u8` operator
///   resolution (`OP_HASH_MUL = 74`), resolving `ws`, `ident`, `::`, and all 11 multi-byte
///   operators (including cross-chunk pairs) branchlessly in one pass.
/// - Zero-shift single-accumulator float detection (`((f & ext_c) | (ext_f & c)) & 0x60`)
///   and exact `0b`/`0B`/`0o`/`0O` radix filter (`((ext_c >> 1) & c) & NEON_BO`, ~0.01%
///   taken on real code, 0% on pure-clean).
/// - Sibling special loop handles `"..."` strings (including `"foo/bar"` path strings),
///   `//` line comments (including `// "quoted"` comments and a whitespace-only fast path),
///   and single `/` division/policy operators (`/`, `/=`, `/%`, `/!`, `/|`) in-register.
#[inline(never)]
unsafe fn scan_run_neon_leaf<const WITH_NON_TRIVIA: bool>(
    bytes_pointer: *const u8,
    source_len: usize,
    full_chunks: usize,
    out_pointer: *mut u64,
    non_trivia_pointer: *mut u64,
    state: &mut FastScanState,
) -> NeonLeafExit {
    unsafe {
        let t00 = vld1q_u8(NEON_TBL_00_0F.as_ptr());
        let t20 = uint8x16x2_t(
            vld1q_u8(NEON_TBL_20_3F.as_ptr()),
            vld1q_u8(NEON_TBL_20_3F.as_ptr().add(16)),
        );
        let t40 = uint8x16x2_t(
            vld1q_u8(NEON_TBL_40_5F.as_ptr()),
            vld1q_u8(NEON_TBL_40_5F.as_ptr().add(16)),
        );
        let t60 = uint8x16x2_t(
            vld1q_u8(NEON_TBL_60_7F.as_ptr()),
            vld1q_u8(NEON_TBL_60_7F.as_ptr().add(16)),
        );
        let op_first_16 = vld1q_u8(OP_FIRST_16.as_ptr());
        let op_second_16 = vld1q_u8(OP_SECOND_16.as_ptr());
        let bit_mask = vld1q_u8(BIT_MASK.as_ptr());

        let v20 = vdupq_n_u8(0x20);
        let v74 = vdupq_n_u8(OP_HASH_MUL);
        let v01 = vdupq_n_u8(0x01);
        let v02 = vdupq_n_u8(CLS_IDENT);
        let v03 = vdupq_n_u8(CLS_WS | CLS_IDENT);
        let v04 = vdupq_n_u8(NEON_OP);
        let v08 = vdupq_n_u8(NEON_BO);
        let v10 = vdupq_n_u8(NEON_ZERO);
        let v40 = vdupq_n_u8(NEON_DIGIT_US);
        let v60 = vdupq_n_u8(NEON_DIGIT_US | NEON_EXP);
        let veb = vdupq_n_u8(NEON_CARRY_NONSTART);
        let vc0 = vdupq_n_u8(OP_RANGE | OP_SHIFT);
        let zero = vdupq_n_u8(0);

        let (init_prev_c, init_prev_f) = neon_prev_state_from_canonical(state);
        let mut prev_c = vdupq_n_u8(init_prev_c);
        let mut prev_f = vdupq_n_u8(init_prev_f);
        let mut chunk_index = state.chunk_idx;
        let mut token_count = state.token_count;
        let mut non_trivia_count = state.non_trivia_count;

        let mut prev_in_string = state.prev_in_string;
        let mut prev_escaped = state.prev_escaped;
        let mut open_string_start = state.open_string_start;
        let mut prev_in_line_comment = state.prev_in_line_comment;
        let mut prev_slash = state.prev_slash;

        let mut exit = NeonLeafExit::Done;

        'outer: while chunk_index < full_chunks {
            if (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                while chunk_index < full_chunks {
                    let chunk_start = chunk_index * 64;
                    let chunk_pointer = bytes_pointer.add(chunk_start);

                    // Half 0 (bytes 0..32)
                    let v0 = vld1q_u8(chunk_pointer);
                    let v1 = vld1q_u8(chunk_pointer.add(16));
                    let c0 = classify_16_tbx(v0, t00, t20, t40, t60, v20);
                    let c1 = classify_16_tbx(v1, t00, t20, t40, t60, v20);
                    if vminvq_u8(vminq_u8(c0, c1)) == 0 {
                        break;
                    }

                    // Lane 0 (bytes 0..16): extract scalar carries into GPRs so NEON `prev_c`
                    // and `prev_f` die right after `ext_c0`/`ext_f0` (0 stack spills!).
                    let prev_c_b = vgetq_lane_u8::<15>(prev_c);
                    let prev_f_b = vgetq_lane_u8::<15>(prev_f);
                    let idx0 = vsriq_n_u8::<4>(c0, vmulq_u8(v0, v74));
                    let f0 = vqtbl1q_u8(op_first_16, idx0);
                    let s0 = vqtbl1q_u8(op_second_16, idx0);
                    let ext_c0 = vextq_u8::<15>(prev_c, c0);
                    let ext_f0 = vextq_u8::<15>(prev_f, f0);
                    let p0 = vandq_u8(ext_f0, s0);
                    let nc0 = vceqq_u8(vorrq_u8(vandq_u8(vandq_u8(c0, ext_c0), v03), p0), zero);
                    let bm0 = vandq_u8(nc0, bit_mask);
                    let ws_bm0 = if WITH_NON_TRIVIA {
                        vandq_u8(vtstq_u8(c0, v01), bit_mask)
                    } else {
                        zero
                    };
                    let mut ov_acc = vminq_u8(p0, vextq_u8::<15>(zero, p0));
                    let mut p_acc = p0;
                    let mut flt_acc = vorrq_u8(vandq_u8(f0, ext_c0), vandq_u8(ext_f0, c0));
                    let mut z_acc = vandq_u8(vshrq_n_u8::<1>(ext_c0), c0);

                    // Lane 1 (bytes 16..32): `v1`, `c0`, `f0`, `p0`, `bm0` die here.
                    let idx1 = vsriq_n_u8::<4>(c1, vmulq_u8(v1, v74));
                    let f1 = vqtbl1q_u8(op_first_16, idx1);
                    let s1 = vqtbl1q_u8(op_second_16, idx1);
                    let ext_c1 = vextq_u8::<15>(c0, c1);
                    let ext_f1 = vextq_u8::<15>(f0, f1);
                    let p1 = vandq_u8(ext_f1, s1);
                    let nc1 = vceqq_u8(vorrq_u8(vandq_u8(vandq_u8(c1, ext_c1), v03), p1), zero);
                    let sum01 = vpaddq_u8(bm0, vandq_u8(nc1, bit_mask));
                    let ws_sum01 = if WITH_NON_TRIVIA {
                        vpaddq_u8(ws_bm0, vandq_u8(vtstq_u8(c1, v01), bit_mask))
                    } else {
                        zero
                    };
                    ov_acc = vorrq_u8(ov_acc, vminq_u8(p1, vextq_u8::<15>(p0, p1)));
                    p_acc = vorrq_u8(p_acc, p1);
                    flt_acc = vorrq_u8(
                        flt_acc,
                        vorrq_u8(vandq_u8(f1, ext_c1), vandq_u8(ext_f1, c1)),
                    );
                    z_acc = vorrq_u8(z_acc, vandq_u8(vshrq_n_u8::<1>(ext_c1), c1));

                    // Half 1 (bytes 32..64)
                    let v2 = vld1q_u8(chunk_pointer.add(32));
                    let v3 = vld1q_u8(chunk_pointer.add(48));
                    let c2 = classify_16_tbx(v2, t00, t20, t40, t60, v20);
                    let c3 = classify_16_tbx(v3, t00, t20, t40, t60, v20);
                    if vminvq_u8(vminq_u8(c2, c3)) == 0 {
                        break;
                    }

                    // Lane 2 (bytes 32..48): `v2`, `c1`, `f1`, `p1` die here.
                    let idx2 = vsriq_n_u8::<4>(c2, vmulq_u8(v2, v74));
                    let f2 = vqtbl1q_u8(op_first_16, idx2);
                    let s2 = vqtbl1q_u8(op_second_16, idx2);
                    let ext_c2 = vextq_u8::<15>(c1, c2);
                    let ext_f2 = vextq_u8::<15>(f1, f2);
                    let p2 = vandq_u8(ext_f2, s2);
                    let nc2 = vceqq_u8(vorrq_u8(vandq_u8(vandq_u8(c2, ext_c2), v03), p2), zero);
                    let bm2 = vandq_u8(nc2, bit_mask);
                    let ws_bm2 = if WITH_NON_TRIVIA {
                        vandq_u8(vtstq_u8(c2, v01), bit_mask)
                    } else {
                        zero
                    };
                    ov_acc = vorrq_u8(ov_acc, vminq_u8(p2, vextq_u8::<15>(p1, p2)));
                    p_acc = vorrq_u8(p_acc, p2);
                    flt_acc = vorrq_u8(
                        flt_acc,
                        vorrq_u8(vandq_u8(f2, ext_c2), vandq_u8(ext_f2, c2)),
                    );
                    z_acc = vorrq_u8(z_acc, vandq_u8(vshrq_n_u8::<1>(ext_c2), c2));

                    // Lane 3 (bytes 48..64): `v3`, `c2`, `f2`, `p2`, `bm2` die here.
                    let idx3 = vsriq_n_u8::<4>(c3, vmulq_u8(v3, v74));
                    let f3 = vqtbl1q_u8(op_first_16, idx3);
                    let s3 = vqtbl1q_u8(op_second_16, idx3);
                    let ext_c3 = vextq_u8::<15>(c2, c3);
                    let ext_f3 = vextq_u8::<15>(f2, f3);
                    let p3 = vandq_u8(ext_f3, s3);
                    let nc3 = vceqq_u8(vorrq_u8(vandq_u8(vandq_u8(c3, ext_c3), v03), p3), zero);
                    let sum23 = vpaddq_u8(bm2, vandq_u8(nc3, bit_mask));
                    let ws_sum23 = if WITH_NON_TRIVIA {
                        vpaddq_u8(ws_bm2, vandq_u8(vtstq_u8(c3, v01), bit_mask))
                    } else {
                        zero
                    };
                    ov_acc = vorrq_u8(ov_acc, vminq_u8(p3, vextq_u8::<15>(p2, p3)));
                    p_acc = vorrq_u8(p_acc, p3);
                    flt_acc = vorrq_u8(
                        flt_acc,
                        vorrq_u8(vandq_u8(f3, ext_c3), vandq_u8(ext_f3, c3)),
                    );
                    z_acc = vorrq_u8(z_acc, vandq_u8(vshrq_n_u8::<1>(ext_c3), c3));

                    let sum = vpaddq_u8(sum01, sum23);
                    let sv = vpaddq_u8(sum, sum);
                    let mut starts = vgetq_lane_u64::<0>(vreinterpretq_u64_u8(sv));
                    let ws_mask = if WITH_NON_TRIVIA {
                        let ws_sum = vpaddq_u8(ws_sum01, ws_sum23);
                        vgetq_lane_u64::<0>(vreinterpretq_u64_u8(vpaddq_u8(ws_sum, ws_sum)))
                    } else {
                        0
                    };

                    let mut next_prev_c = vbslq_u8(nc3, c3, vandq_u8(c3, veb));
                    let mut next_prev_f = vandq_u8(f3, nc3);

                    // Disjoint rare bit lanes in ONE `u64` (~4% taken on real code, 0% on pure-clean):
                    // - `0x01`: overlapping 2-byte operators (`:::`, `===`, `-->`, `...`)
                    // - `0x08`: `0b`/`0B`/`0o`/`0O` (`z_acc & NEON_BO`, ~0.01%!)
                    // - `0x10`: `e/E <-> + - * %` (`(flt_acc & 0x20) >> 1`)
                    // - `0x20`: `digit/_ <-> '.'` (`(flt_acc & 0x40) >> 1`)
                    // - `0xC0`: `..` or `<<` (`p_acc & 0xC0`)
                    let rare_v = vorrq_u8(
                        vorrq_u8(
                            vandq_u8(p_acc, vc0),
                            vshrq_n_u8::<1>(vandq_u8(flt_acc, v60)),
                        ),
                        vorrq_u8(
                            vandq_u8(vtstq_u8(ov_acc, ov_acc), v01),
                            vandq_u8(z_acc, v08),
                        ),
                    );
                    let rare_flags = or_lanes_u64(rare_v);

                    if rare_flags != 0 {
                        if (rare_flags & 0xC1C1_C1C1_C1C1_C1C1) != 0 {
                            let has_ov = (rare_flags & 0x0101_0101_0101_0101) != 0;
                            let need_full_resolve = has_ov
                                || swar_has_triple_op_64(
                                    bytes_pointer,
                                    source_len,
                                    chunk_start,
                                    (rare_flags & 0x4040_4040_4040_4040) != 0,
                                    (rare_flags & 0x8080_8080_8080_8080) != 0,
                                );
                            if need_full_resolve {
                                let mut pair_mask = 0u64;
                                let first_b = *chunk_pointer as usize;
                                if prev_f_b != 0
                                    && (prev_f_b & *OP_SECOND_256.get_unchecked(first_b)) != 0
                                {
                                    pair_mask |= 1u64;
                                }
                                let mut prev_op_f = *OP_FIRST_256.get_unchecked(first_b);
                                let mut byte_pos = 1usize;
                                while byte_pos < 64 {
                                    let byte = *chunk_pointer.add(byte_pos) as usize;
                                    if (prev_op_f & *OP_SECOND_256.get_unchecked(byte)) != 0 {
                                        pair_mask |= 1u64 << byte_pos;
                                    }
                                    prev_op_f = *OP_FIRST_256.get_unchecked(byte);
                                    byte_pos += 1;
                                }
                                let Some(resolved_cont) = resolve_pairs_greedy_inline(
                                    bytes_pointer,
                                    source_len,
                                    chunk_start,
                                    pair_mask,
                                    u64::MAX,
                                ) else {
                                    exit = NeonLeafExit::ColdBridge;
                                    break 'outer;
                                };
                                starts = (starts | pair_mask) & !resolved_cont;
                                if (starts as i64) < 0 {
                                    next_prev_c = c3;
                                    next_prev_f = f3;
                                } else {
                                    next_prev_c = vandq_u8(c3, veb);
                                    next_prev_f = zero;
                                }
                            }
                        }

                        // Check cross-chunk `0|b` / `0|o` BEFORE float bail.
                        if (rare_flags & 0x0808_0808_0808_0808) != 0
                            && (prev_c_b & NEON_ZERO) != 0
                            && chunk_index > 0
                        {
                            let first_lower = *chunk_pointer | 0x20;
                            if first_lower == b'b' || first_lower == b'o' {
                                let prev_starts = *out_pointer.add(chunk_index - 1);
                                if (prev_starts as i64) < 0 {
                                    exit = NeonLeafExit::CheckRadixPrev {
                                        prev_chunk_start: chunk_start - 64,
                                        prev_starts,
                                    };
                                    break 'outer;
                                }
                            }
                        }

                        if (rare_flags & 0x3030_3030_3030_3030) != 0
                            && chunk_has_real_float_boundary_gpr(
                                bytes_pointer,
                                source_len,
                                chunk_start,
                                prev_c_b,
                                prev_f_b,
                                u64::MAX,
                            )
                        {
                            exit = NeonLeafExit::ColdBridge;
                            break 'outer;
                        }

                        if (rare_flags & 0x0808_0808_0808_0808) != 0 {
                            let mut rem_starts = starts & !(1u64 << 63);
                            let mut has_bo = false;
                            while rem_starts != 0 {
                                let bit_pos = rem_starts.trailing_zeros() as usize;
                                rem_starts &= rem_starts - 1;
                                if *chunk_pointer.add(bit_pos) == b'0' {
                                    let second = *chunk_pointer.add(bit_pos + 1) | 0x20;
                                    if second == b'b' || second == b'o' {
                                        has_bo = true;
                                        break;
                                    }
                                }
                            }
                            if has_bo {
                                let last_class =
                                    *ASCII_CLASS_256.get_unchecked(*chunk_pointer.add(63) as usize);
                                let next_previous_byte_class = if (starts as i64) < 0 {
                                    last_class
                                } else {
                                    last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                                };
                                exit = NeonLeafExit::CheckRadix {
                                    chunk_start,
                                    starts,
                                    non_trivia: if WITH_NON_TRIVIA {
                                        starts & !ws_mask
                                    } else {
                                        0
                                    },
                                    next_previous_byte_class,
                                    next_prev_in_string: 0,
                                    next_prev_escaped: 0,
                                    next_open_string_start: 0,
                                    next_prev_in_line_comment: 0,
                                    next_prev_slash: 0,
                                };
                                break 'outer;
                            }
                        }
                    }

                    *out_pointer.add(chunk_index) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia = starts & !ws_mask;
                        *non_trivia_pointer.add(chunk_index) = non_trivia;
                        non_trivia_count += non_trivia.count_ones() as usize;
                    }
                    prev_c = next_prev_c;
                    prev_f = next_prev_f;
                    chunk_index += 1;
                }
                if chunk_index >= full_chunks {
                    break 'outer;
                }
            }

            // Sibling special loop inside the exact same register frame.
            let v_nl = vdupq_n_u8(b'\n');
            let v_quote = vdupq_n_u8(b'"');
            let v_slash = vdupq_n_u8(b'/');
            let v_hash = vdupq_n_u8(b'#');

            while chunk_index < full_chunks {
                let chunk_start = chunk_index * 64;
                let chunk_pointer = bytes_pointer.add(chunk_start);
                let v0 = vld1q_u8(chunk_pointer);
                let v1 = vld1q_u8(chunk_pointer.add(16));
                let v2 = vld1q_u8(chunk_pointer.add(32));
                let v3 = vld1q_u8(chunk_pointer.add(48));

                if prev_in_line_comment != 0 {
                    let nl_any = vorrq_u8(
                        vorrq_u8(vceqq_u8(v0, v_nl), vceqq_u8(v1, v_nl)),
                        vorrq_u8(vceqq_u8(v2, v_nl), vceqq_u8(v3, v_nl)),
                    );
                    if vmaxvq_u8(nl_any) == 0 {
                        *out_pointer.add(chunk_index) = 0;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = 0;
                        }
                        prev_c = zero;
                        prev_f = zero;
                        chunk_index += 1;
                        continue;
                    }
                }

                let c0 = classify_16_tbx(v0, t00, t20, t40, t60, v20);
                let c1 = classify_16_tbx(v1, t00, t20, t40, t60, v20);
                let c2 = classify_16_tbx(v2, t00, t20, t40, t60, v20);
                let c3 = classify_16_tbx(v3, t00, t20, t40, t60, v20);

                if vminvq_u8(vminq_u8(vminq_u8(c0, c1), vminq_u8(c2, c3))) != 0
                    && (prev_in_string | prev_in_line_comment | prev_slash) == 0
                {
                    continue 'outer;
                }

                if vmaxvq_u8(vorrq_u8(
                    vorrq_u8(vceqq_u8(v0, v_hash), vceqq_u8(v1, v_hash)),
                    vorrq_u8(vceqq_u8(v2, v_hash), vceqq_u8(v3, v_hash)),
                )) != 0
                {
                    exit = NeonLeafExit::ColdBridge;
                    break 'outer;
                }

                let q0 = vceqq_u8(v0, v_quote);
                let q1 = vceqq_u8(v1, v_quote);
                let q2 = vceqq_u8(v2, v_quote);
                let q3 = vceqq_u8(v3, v_quote);
                let sl0 = vceqq_u8(v0, v_slash);
                let sl1 = vceqq_u8(v1, v_slash);
                let sl2 = vceqq_u8(v2, v_slash);
                let sl3 = vceqq_u8(v3, v_slash);

                let (quote_mask, slash_mask) =
                    movemask_pair(q0, q1, q2, q3, sl0, sl1, sl2, sl3, bit_mask);

                let prev_cls_b = vgetq_lane_u8::<15>(prev_c);
                let prev_f_b = vgetq_lane_u8::<15>(prev_f);

                if (prev_cls_b & NEON_ZERO) != 0 && chunk_index > 0 {
                    let first_lower = *chunk_pointer | 0x20;
                    if first_lower == b'b' || first_lower == b'o' {
                        let prev_starts = *out_pointer.add(chunk_index - 1);
                        if (prev_starts as i64) < 0 {
                            exit = NeonLeafExit::CheckRadixPrev {
                                prev_chunk_start: chunk_start - 64,
                                prev_starts,
                            };
                            break 'outer;
                        }
                    }
                }

                let route_string = (prev_in_line_comment | prev_slash) == 0
                    && (prev_in_string != 0
                        || (quote_mask != 0
                            && (slash_mask == 0
                                || quote_mask.trailing_zeros() < slash_mask.trailing_zeros())));

                // Sub-path A: `"..."` string chunk (including `"foo/bar"` path strings) via `pmull`.
                if route_string {
                    let v_bs = vdupq_n_u8(b'\\');
                    let bs_mask = movemask_bulk(
                        vceqq_u8(v0, v_bs),
                        vceqq_u8(v1, v_bs),
                        vceqq_u8(v2, v_bs),
                        vceqq_u8(v3, v_bs),
                        bit_mask,
                    );

                    let mut next_prev_escaped = prev_escaped;
                    let escaped = if (bs_mask | prev_escaped) != 0 {
                        find_escaped(bs_mask, &mut next_prev_escaped)
                    } else {
                        0
                    };
                    let unescaped_quotes = quote_mask & !escaped;
                    let in_string = prefix_xor_u64(unescaped_quotes) ^ prev_in_string;
                    let string_interior = in_string | unescaped_quotes;
                    let string_starts = unescaped_quotes & in_string;

                    if ((bs_mask & in_string) != 0)
                        || prev_escaped != 0
                        || ((bs_mask & !in_string & (quote_mask >> 1)) != 0)
                    {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let v_cr = vdupq_n_u8(b'\r');
                    let nl_cr_mask = movemask_bulk(
                        vorrq_u8(vceqq_u8(v0, v_nl), vceqq_u8(v0, v_cr)),
                        vorrq_u8(vceqq_u8(v1, v_nl), vceqq_u8(v1, v_cr)),
                        vorrq_u8(vceqq_u8(v2, v_nl), vceqq_u8(v2, v_cr)),
                        vorrq_u8(vceqq_u8(v3, v_nl), vceqq_u8(v3, v_cr)),
                        bit_mask,
                    );
                    if (in_string & nl_cr_mask) != 0 {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let special_or_invalid = movemask_bulk(
                        vceqq_u8(c0, zero),
                        vceqq_u8(c1, zero),
                        vceqq_u8(c2, zero),
                        vceqq_u8(c3, zero),
                        bit_mask,
                    );
                    if (special_or_invalid & !string_interior) != 0 {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let active = !string_interior;
                    if active == 0 {
                        if (in_string as i64) < 0 && string_starts != 0 {
                            open_string_start =
                                chunk_start + (63 - string_starts.leading_zeros() as usize);
                        }
                        prev_in_string = ((in_string as i64) >> 63) as u64;
                        prev_escaped = next_prev_escaped;
                        prev_c = zero;
                        prev_f = zero;
                        *out_pointer.add(chunk_index) = string_starts;
                        token_count += string_starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = string_starts;
                            non_trivia_count += string_starts.count_ones() as usize;
                        }
                        chunk_index += 1;
                        continue;
                    }

                    let (ws_raw, id_raw) = movemask_pair(
                        vtstq_u8(c0, v01),
                        vtstq_u8(c1, v01),
                        vtstq_u8(c2, v01),
                        vtstq_u8(c3, v01),
                        vtstq_u8(c0, v02),
                        vtstq_u8(c1, v02),
                        vtstq_u8(c2, v02),
                        vtstq_u8(c3, v02),
                        bit_mask,
                    );
                    let p_id_raw = ((prev_cls_b & CLS_IDENT) >> 1) as u64;
                    if (string_starts & (((id_raw & active) << 1) | p_id_raw)) != 0 {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }
                    if (active & 1) != 0 {
                        let first = vgetq_lane_u8::<0>(c0);
                        if ((prev_cls_b & NEON_OP) != 0 && (first & (NEON_OP | CLS_IDENT)) != 0)
                            || ((prev_cls_b & CLS_IDENT) != 0
                                && matches!(*chunk_pointer, b'.' | b'+' | b'-'))
                        {
                            exit = NeonLeafExit::ColdBridge;
                            break 'outer;
                        }
                    }

                    let ws = ws_raw & active;
                    let id = id_raw & active;
                    let p_ws = (prev_cls_b & CLS_WS) as u64;
                    let ws_starts = ws & !((ws << 1) | p_ws);
                    let id_starts = id & !((id << 1) | p_id_raw);

                    let op_raw = movemask_bulk(
                        vtstq_u8(c0, v04),
                        vtstq_u8(c1, v04),
                        vtstq_u8(c2, v04),
                        vtstq_u8(c3, v04),
                        bit_mask,
                    ) & active;
                    let op_pair = op_raw & (op_raw << 1);
                    let op_cont = if op_pair != 0 {
                        let Some(cont) = resolve_pairs_greedy_inline(
                            bytes_pointer,
                            source_len,
                            chunk_start,
                            op_pair,
                            active,
                        ) else {
                            exit = NeonLeafExit::ColdBridge;
                            break 'outer;
                        };
                        cont
                    } else {
                        0
                    };

                    let starts =
                        ((ws_starts | id_starts | !(ws | id)) & active & !op_cont) | string_starts;

                    let (dig_us_raw, exp_raw) = movemask_pair(
                        vtstq_u8(c0, v40),
                        vtstq_u8(c1, v40),
                        vtstq_u8(c2, v40),
                        vtstq_u8(c3, v40),
                        vtstq_u8(c0, v20),
                        vtstq_u8(c1, v20),
                        vtstq_u8(c2, v20),
                        vtstq_u8(c3, v20),
                        bit_mask,
                    );
                    let dig_us = dig_us_raw & active;
                    let exp_m = exp_raw & active;
                    let p_dig = ((prev_cls_b & NEON_DIGIT_US) >> 6) as u64;
                    let p_exp = ((prev_cls_b & NEON_EXP) >> 5) as u64;
                    if ((op_raw & ((dig_us << 1) | (dig_us >> 1) | p_dig | (exp_m << 1) | p_exp))
                        != 0
                        || ((prev_f_b & OP_RANGE) != 0 && (dig_us & 1) != 0))
                        && chunk_has_real_float_boundary_gpr(
                            bytes_pointer,
                            source_len,
                            chunk_start,
                            prev_cls_b,
                            prev_f_b,
                            active,
                        )
                    {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let mut has_bo = false;
                    if (or_lanes_u64(vorrq_u8(vorrq_u8(c0, c1), vorrq_u8(c2, c3)))
                        & 0x1010_1010_1010_1010)
                        != 0
                    {
                        let z_raw = movemask_bulk(
                            vtstq_u8(c0, v10),
                            vtstq_u8(c1, v10),
                            vtstq_u8(c2, v10),
                            vtstq_u8(c3, v10),
                            bit_mask,
                        );
                        let mut z_starts =
                            starts & active & z_raw & (((id_raw & active) >> 1) | (1u64 << 63));
                        while z_starts != 0 {
                            let bit_pos = z_starts.trailing_zeros() as usize;
                            z_starts &= z_starts - 1;
                            let next_abs = chunk_start + bit_pos + 1;
                            if next_abs < source_len {
                                let second = *bytes_pointer.add(next_abs) | 0x20;
                                if second == b'b' || second == b'o' {
                                    has_bo = true;
                                    break;
                                }
                            }
                        }
                    }

                    let next_open = if (in_string as i64) < 0 && string_starts != 0 {
                        chunk_start + (63 - string_starts.leading_zeros() as usize)
                    } else {
                        open_string_start
                    };
                    let next_in_str = ((in_string as i64) >> 63) as u64;
                    if has_bo {
                        let last_class =
                            *ASCII_CLASS_256.get_unchecked(*chunk_pointer.add(63) as usize);
                        let next_previous_byte_class = if (active as i64) >= 0 {
                            0
                        } else if (starts as i64) < 0 {
                            last_class
                        } else {
                            last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                        };
                        exit = NeonLeafExit::CheckRadix {
                            chunk_start,
                            starts,
                            non_trivia: if WITH_NON_TRIVIA { starts & !ws } else { 0 },
                            next_previous_byte_class,
                            next_prev_in_string: next_in_str,
                            next_prev_escaped,
                            next_open_string_start: next_open,
                            next_prev_in_line_comment: 0,
                            next_prev_slash: 0,
                        };
                        break 'outer;
                    }

                    open_string_start = next_open;
                    prev_in_string = next_in_str;
                    prev_escaped = next_prev_escaped;
                    if (active as i64) >= 0 {
                        prev_c = zero;
                        prev_f = zero;
                    } else if (starts as i64) < 0 {
                        prev_c = c3;
                        prev_f = vdupq_n_u8(
                            *OP_FIRST_256.get_unchecked(*chunk_pointer.add(63) as usize),
                        );
                    } else {
                        prev_c = vandq_u8(c3, veb);
                        prev_f = zero;
                    }
                    *out_pointer.add(chunk_index) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia = starts & !ws;
                        *non_trivia_pointer.add(chunk_index) = non_trivia;
                        non_trivia_count += non_trivia.count_ones() as usize;
                    }
                    chunk_index += 1;
                    if prev_in_string == 0 {
                        continue 'outer;
                    }
                    continue;
                }

                // Sub-path B: `// ... \n` line comments (including `// "quoted"` comments)
                // and single `/` division/policy operators (`/`, `/=`, `/%`, `/!`, `/|`).
                if prev_in_string == 0
                    && (prev_in_line_comment != 0 || prev_slash != 0 || slash_mask != 0)
                {
                    let nl_mask = movemask_bulk(
                        vceqq_u8(v0, v_nl),
                        vceqq_u8(v1, v_nl),
                        vceqq_u8(v2, v_nl),
                        vceqq_u8(v3, v_nl),
                        bit_mask,
                    );

                    let mut in_lc = prev_in_line_comment;
                    let mut in_comment = 0u64;
                    let mut comment_starts = 0u64;
                    let mut next_prev_slash = 0u64;
                    let mut bail = false;

                    if prev_slash != 0 {
                        if (slash_mask & 1) != 0 {
                            in_lc = u64::MAX;
                        } else if matches!(
                            *bytes_pointer.add(chunk_start),
                            b'*' | b'%' | b'|' | b'!' | b'='
                        ) {
                            bail = true;
                        }
                    }

                    if !bail {
                        if in_lc != 0 {
                            if nl_mask == 0 {
                                in_comment = u64::MAX;
                            } else {
                                in_comment = nl_mask.isolate_lowest_one().wrapping_sub(1);
                                in_lc = 0;
                            }
                        }

                        let mut rem_slash = slash_mask & !in_comment;
                        while rem_slash != 0 {
                            let slash_offset = rem_slash.trailing_zeros() as usize;
                            if slash_offset < 63 && ((slash_mask >> (slash_offset + 1)) & 1) != 0 {
                                comment_starts |= 1u64 << slash_offset;
                                let after_nl = nl_mask & (u64::MAX << (slash_offset + 1));
                                if after_nl == 0 {
                                    in_comment |= u64::MAX << slash_offset;
                                    in_lc = u64::MAX;
                                    break;
                                } else {
                                    let end = after_nl.trailing_zeros() as usize;
                                    in_comment |= ((1u64 << end) - 1) & (u64::MAX << slash_offset);
                                    rem_slash &= u64::MAX << end;
                                }
                            } else if slash_offset == 63 {
                                if WITH_NON_TRIVIA
                                    && (chunk_start + 64 >= source_len
                                        || *bytes_pointer.add(chunk_start + 64) != b'/')
                                {
                                    bail = true;
                                    break;
                                }
                                comment_starts |= 1u64 << 63;
                                in_comment |= 1u64 << 63;
                                next_prev_slash = 1;
                                break;
                            } else {
                                let next_b = *bytes_pointer.add(chunk_start + slash_offset + 1);
                                if next_b == b'*' {
                                    bail = true;
                                    break;
                                }
                                rem_slash &= rem_slash - 1;
                            }
                        }
                    }

                    if bail {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let special_or_invalid = movemask_bulk(
                        vceqq_u8(c0, zero),
                        vceqq_u8(c1, zero),
                        vceqq_u8(c2, zero),
                        vceqq_u8(c3, zero),
                        bit_mask,
                    );
                    if (special_or_invalid & !in_comment & !slash_mask) != 0 {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let active = !in_comment;
                    if active == 0 {
                        prev_in_line_comment = in_lc;
                        prev_slash = next_prev_slash;
                        prev_c = zero;
                        prev_f = zero;
                        *out_pointer.add(chunk_index) = comment_starts;
                        token_count += comment_starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = 0;
                        }
                        chunk_index += 1;
                        if (prev_in_line_comment | prev_slash) == 0 {
                            continue 'outer;
                        }
                        continue;
                    }

                    let (ws_raw, id_raw) = movemask_pair(
                        vtstq_u8(c0, v01),
                        vtstq_u8(c1, v01),
                        vtstq_u8(c2, v01),
                        vtstq_u8(c3, v01),
                        vtstq_u8(c0, v02),
                        vtstq_u8(c1, v02),
                        vtstq_u8(c2, v02),
                        vtstq_u8(c3, v02),
                        bit_mask,
                    );
                    let p_ws = (prev_cls_b & CLS_WS) as u64;

                    // Full-line `//` comment fast path (`    // comment\n`).
                    if (active & !ws_raw) == 0 {
                        let ws = ws_raw & active;
                        let starts = (ws & !((ws << 1) | p_ws)) | comment_starts;
                        prev_in_line_comment = in_lc;
                        prev_slash = next_prev_slash;
                        prev_c = if (active as i64) >= 0 {
                            zero
                        } else {
                            vdupq_n_u8(NEON_NON_OP | CLS_WS)
                        };
                        prev_f = zero;
                        *out_pointer.add(chunk_index) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = 0;
                        }
                        chunk_index += 1;
                        if (prev_in_line_comment | prev_slash) == 0 {
                            continue 'outer;
                        }
                        continue;
                    }

                    let p_id_raw = ((prev_cls_b & CLS_IDENT) >> 1) as u64;
                    if (active & 1) != 0 {
                        let first = vgetq_lane_u8::<0>(c0);
                        if ((prev_cls_b & NEON_OP) != 0 && (first & (NEON_OP | CLS_IDENT)) != 0)
                            || ((prev_cls_b & CLS_IDENT) != 0
                                && matches!(*chunk_pointer, b'.' | b'+' | b'-'))
                        {
                            exit = NeonLeafExit::ColdBridge;
                            break 'outer;
                        }
                    }

                    let ws = ws_raw & active;
                    let id = id_raw & active;
                    let ws_starts = ws & !((ws << 1) | p_ws);
                    let id_starts = id & !((id << 1) | p_id_raw);

                    let op_raw = (movemask_bulk(
                        vtstq_u8(c0, v04),
                        vtstq_u8(c1, v04),
                        vtstq_u8(c2, v04),
                        vtstq_u8(c3, v04),
                        bit_mask,
                    ) | slash_mask)
                        & active;
                    let op_pair = op_raw & (op_raw << 1);
                    let op_cont = if op_pair != 0 {
                        let Some(cont) = resolve_pairs_greedy_inline(
                            bytes_pointer,
                            source_len,
                            chunk_start,
                            op_pair,
                            active,
                        ) else {
                            exit = NeonLeafExit::ColdBridge;
                            break 'outer;
                        };
                        cont
                    } else {
                        0
                    };

                    let starts =
                        ((ws_starts | id_starts | !(ws | id)) & active & !op_cont) | comment_starts;

                    let (dig_us_raw, exp_raw) = movemask_pair(
                        vtstq_u8(c0, v40),
                        vtstq_u8(c1, v40),
                        vtstq_u8(c2, v40),
                        vtstq_u8(c3, v40),
                        vtstq_u8(c0, v20),
                        vtstq_u8(c1, v20),
                        vtstq_u8(c2, v20),
                        vtstq_u8(c3, v20),
                        bit_mask,
                    );
                    let dig_us = dig_us_raw & active;
                    let exp_m = exp_raw & active;
                    let p_dig = ((prev_cls_b & NEON_DIGIT_US) >> 6) as u64;
                    let p_exp = ((prev_cls_b & NEON_EXP) >> 5) as u64;
                    if ((op_raw & ((dig_us << 1) | (dig_us >> 1) | p_dig | (exp_m << 1) | p_exp))
                        != 0
                        || ((prev_f_b & OP_RANGE) != 0 && (dig_us & 1) != 0))
                        && chunk_has_real_float_boundary_gpr(
                            bytes_pointer,
                            source_len,
                            chunk_start,
                            prev_cls_b,
                            prev_f_b,
                            active,
                        )
                    {
                        exit = NeonLeafExit::ColdBridge;
                        break 'outer;
                    }

                    let mut has_bo = false;
                    if (or_lanes_u64(vorrq_u8(vorrq_u8(c0, c1), vorrq_u8(c2, c3)))
                        & 0x1010_1010_1010_1010)
                        != 0
                    {
                        let z_raw = movemask_bulk(
                            vtstq_u8(c0, v10),
                            vtstq_u8(c1, v10),
                            vtstq_u8(c2, v10),
                            vtstq_u8(c3, v10),
                            bit_mask,
                        );
                        let mut z_starts =
                            starts & active & z_raw & (((id_raw & active) >> 1) | (1u64 << 63));
                        while z_starts != 0 {
                            let bit_pos = z_starts.trailing_zeros() as usize;
                            z_starts &= z_starts - 1;
                            let next_abs = chunk_start + bit_pos + 1;
                            if next_abs < source_len {
                                let second = *bytes_pointer.add(next_abs) | 0x20;
                                if second == b'b' || second == b'o' {
                                    has_bo = true;
                                    break;
                                }
                            }
                        }
                    }
                    if has_bo {
                        let last_class =
                            *ASCII_CLASS_256.get_unchecked(*chunk_pointer.add(63) as usize);
                        let next_previous_byte_class = if (active as i64) >= 0 {
                            0
                        } else if (starts as i64) < 0 {
                            last_class
                        } else {
                            last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                        };
                        exit = NeonLeafExit::CheckRadix {
                            chunk_start,
                            starts,
                            non_trivia: if WITH_NON_TRIVIA {
                                starts & !ws & !comment_starts
                            } else {
                                0
                            },
                            next_previous_byte_class,
                            next_prev_in_string: 0,
                            next_prev_escaped: 0,
                            next_open_string_start: open_string_start,
                            next_prev_in_line_comment: in_lc,
                            next_prev_slash,
                        };
                        break 'outer;
                    }

                    prev_in_line_comment = in_lc;
                    prev_slash = next_prev_slash;
                    if (active as i64) >= 0 {
                        prev_c = zero;
                        prev_f = zero;
                    } else if (starts as i64) < 0 {
                        prev_c = c3;
                        prev_f = vdupq_n_u8(
                            *OP_FIRST_256.get_unchecked(*chunk_pointer.add(63) as usize),
                        );
                    } else {
                        prev_c = vandq_u8(c3, veb);
                        prev_f = zero;
                    }
                    *out_pointer.add(chunk_index) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia = starts & !ws & !comment_starts;
                        *non_trivia_pointer.add(chunk_index) = non_trivia;
                        non_trivia_count += non_trivia.count_ones() as usize;
                    }
                    chunk_index += 1;
                    if (prev_in_line_comment | prev_slash) == 0 {
                        continue 'outer;
                    }
                    continue;
                }

                exit = NeonLeafExit::ColdBridge;
                break 'outer;
            }
        }

        let prev_raw = vgetq_lane_u8::<15>(prev_c);
        if matches!(exit, NeonLeafExit::Done)
            && chunk_index == full_chunks
            && chunk_index > 0
            && chunk_index * 64 < source_len
            && (prev_raw & NEON_ZERO) != 0
        {
            let tail_lower = *bytes_pointer.add(chunk_index * 64) | 0x20;
            if tail_lower == b'b' || tail_lower == b'o' {
                let prev_starts = *out_pointer.add(chunk_index - 1);
                if (prev_starts as i64) < 0 {
                    exit = NeonLeafExit::CheckRadixPrev {
                        prev_chunk_start: (chunk_index - 1) * 64,
                        prev_starts,
                    };
                }
            }
        }

        state.chunk_idx = chunk_index;
        state.token_count = token_count;
        state.non_trivia_count = non_trivia_count;
        state.previous_byte_class = canonical_prev_class(bytes_pointer, chunk_index, prev_raw);
        state.prev_byte = if chunk_index > 0 {
            *bytes_pointer.add(chunk_index * 64 - 1)
        } else {
            0
        };
        state.prev_in_string = prev_in_string;
        state.prev_escaped = prev_escaped;
        state.open_string_start = open_string_start;
        state.prev_in_line_comment = prev_in_line_comment;
        state.prev_slash = prev_slash;
        exit
    }
}

#[inline(never)]
unsafe fn scan_run_neon_driver<const WITH_NON_TRIVIA: bool>(
    source: &str,
    full_chunks: usize,
    out_pointer: *mut u64,
    non_trivia_pointer: *mut u64,
    state: &mut FastScanState,
) -> bool {
    unsafe {
        let bytes = source.as_bytes();
        let bytes_pointer = bytes.as_ptr();
        let source_len = bytes.len();
        loop {
            match scan_run_neon_leaf::<WITH_NON_TRIVIA>(
                bytes_pointer,
                source_len,
                full_chunks,
                out_pointer,
                non_trivia_pointer,
                state,
            ) {
                NeonLeafExit::Done | NeonLeafExit::ColdBridge => return false,
                NeonLeafExit::CheckRadixPrev {
                    prev_chunk_start,
                    prev_starts,
                } => {
                    return crate::bitmask_index::has_split_radix_in_chunk(
                        source,
                        prev_chunk_start,
                        prev_starts,
                    );
                }
                NeonLeafExit::CheckRadix {
                    chunk_start,
                    starts,
                    non_trivia,
                    next_previous_byte_class,
                    next_prev_in_string,
                    next_prev_escaped,
                    next_open_string_start,
                    next_prev_in_line_comment,
                    next_prev_slash,
                } => {
                    if crate::bitmask_index::has_split_radix_in_chunk(source, chunk_start, starts) {
                        return true;
                    }
                    *out_pointer.add(state.chunk_idx) = starts;
                    state.token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        *non_trivia_pointer.add(state.chunk_idx) = non_trivia;
                        state.non_trivia_count += non_trivia.count_ones() as usize;
                    }
                    state.previous_byte_class = next_previous_byte_class;
                    state.prev_byte = *bytes_pointer.add(chunk_start + 63);
                    state.prev_in_string = next_prev_in_string;
                    state.prev_escaped = next_prev_escaped;
                    state.open_string_start = next_open_string_start;
                    state.prev_in_line_comment = next_prev_in_line_comment;
                    state.prev_slash = next_prev_slash;
                    state.chunk_idx += 1;
                }
            }
        }
    }
}

#[inline(never)]
pub(super) unsafe fn scan_fast_run_aarch64(
    source: &str,
    full_chunks: usize,
    out_pointer: *mut u64,
    state: &mut FastScanState,
) -> bool {
    unsafe {
        scan_run_neon_driver::<false>(
            source,
            full_chunks,
            out_pointer,
            std::ptr::null_mut(),
            state,
        )
    }
}

#[inline(never)]
pub(super) unsafe fn scan_fast_run_aarch64_with_non_trivia(
    source: &str,
    full_chunks: usize,
    out_pointer: *mut u64,
    non_trivia_pointer: *mut u64,
    state: &mut FastScanState,
) -> bool {
    unsafe {
        scan_run_neon_driver::<true>(source, full_chunks, out_pointer, non_trivia_pointer, state)
    }
}

#[inline(always)]
pub(super) unsafe fn scan_special_run_aarch64(
    _source: &str,
    _full_chunks: usize,
    _out_ptr: *mut u64,
    _state: &mut FastScanState,
) -> bool {
    false
}

#[inline]
pub(super) unsafe fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    unsafe {
        let byte_count = bytes.len();
        let bytes_pointer = bytes.as_ptr();
        let vn = vdupq_n_u8(needle);
        let mut offset = 0usize;

        while offset + 64 <= byte_count {
            let m0 = vceqq_u8(vld1q_u8(bytes_pointer.add(offset)), vn);
            let m1 = vceqq_u8(vld1q_u8(bytes_pointer.add(offset + 16)), vn);
            let m2 = vceqq_u8(vld1q_u8(bytes_pointer.add(offset + 32)), vn);
            let m3 = vceqq_u8(vld1q_u8(bytes_pointer.add(offset + 48)), vn);
            let any = vorrq_u8(vorrq_u8(m0, m1), vorrq_u8(m2, m3));
            if vmaxvq_u8(any) != 0 {
                let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                let mask = movemask_bulk(m0, m1, m2, m3, bit_mask);
                return Some(offset + mask.trailing_zeros() as usize);
            }
            offset += 64;
        }

        while offset + 16 <= byte_count {
            let matched = vceqq_u8(vld1q_u8(bytes_pointer.add(offset)), vn);
            if vmaxvq_u8(matched) != 0 {
                let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                let mask = movemask16(matched, bit_mask);
                return Some(offset + mask.trailing_zeros() as usize);
            }
            offset += 16;
        }

        while offset < byte_count {
            if *bytes.get_unchecked(offset) == needle {
                return Some(offset);
            }
            offset += 1;
        }
        None
    }
}

#[inline]
pub(super) unsafe fn find_byte2(first_byte: u8, second_byte: u8, bytes: &[u8]) -> Option<usize> {
    unsafe {
        let byte_count = bytes.len();
        let bytes_pointer = bytes.as_ptr();
        let va = vdupq_n_u8(first_byte);
        let vb = vdupq_n_u8(second_byte);
        let mut offset = 0usize;

        while offset + 64 <= byte_count {
            let v0 = vld1q_u8(bytes_pointer.add(offset));
            let v1 = vld1q_u8(bytes_pointer.add(offset + 16));
            let v2 = vld1q_u8(bytes_pointer.add(offset + 32));
            let v3 = vld1q_u8(bytes_pointer.add(offset + 48));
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

        while offset + 16 <= byte_count {
            let lanes = vld1q_u8(bytes_pointer.add(offset));
            let matched = vorrq_u8(vceqq_u8(lanes, va), vceqq_u8(lanes, vb));
            if vmaxvq_u8(matched) != 0 {
                let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                let mask = movemask16(matched, bit_mask);
                return Some(offset + mask.trailing_zeros() as usize);
            }
            offset += 16;
        }

        while offset < byte_count {
            let byte = *bytes.get_unchecked(offset);
            if byte == first_byte || byte == second_byte {
                return Some(offset);
            }
            offset += 1;
        }
        None
    }
}

#[inline]
pub(super) unsafe fn find_byte4(
    first_byte: u8,
    second_byte: u8,
    third_byte: u8,
    fourth_byte: u8,
    bytes: &[u8],
) -> Option<usize> {
    unsafe {
        let byte_count = bytes.len();
        let bytes_pointer = bytes.as_ptr();
        let va = vdupq_n_u8(first_byte);
        let vb = vdupq_n_u8(second_byte);
        let vc = vdupq_n_u8(third_byte);
        let vd = vdupq_n_u8(fourth_byte);
        let mut offset = 0usize;

        while offset + 16 <= byte_count {
            let lanes = vld1q_u8(bytes_pointer.add(offset));
            let matched = vorrq_u8(
                vorrq_u8(vceqq_u8(lanes, va), vceqq_u8(lanes, vb)),
                vorrq_u8(vceqq_u8(lanes, vc), vceqq_u8(lanes, vd)),
            );
            if vmaxvq_u8(matched) != 0 {
                let bit_mask = vld1q_u8(BIT_MASK.as_ptr());
                let mask = movemask16(matched, bit_mask);
                return Some(offset + mask.trailing_zeros() as usize);
            }
            offset += 16;
        }

        while offset < byte_count {
            let byte = *bytes.get_unchecked(offset);
            if byte == first_byte
                || byte == second_byte
                || byte == third_byte
                || byte == fourth_byte
            {
                return Some(offset);
            }
            offset += 1;
        }
        None
    }
}
