// x86_64 SIMD scanner dispatch, shared tables, and byte-search kernels for Stage 00.

mod avx2;
mod avx512;

use avx2::scan_run_avx2;
use avx512::scan_run_avx512;
pub(super) use avx512::{
    compact_and_fill_kinds_avx512_vbmi2, compact_and_fill_non_trivia_avx512_vbmi2,
    compact_masks_raw,
};

use super::{
    AlignedTable64, CLS_COLON, CLS_FLOAT_ADJ, CLS_FLOAT_PUNCT, CLS_IDENT, CLS_MM, CLS_WS,
    COLON_BITS, DIGIT_BITS, FastScanState, HI_TABLE, HI2_TABLE, IDENT_CONT_BITS, LO_TABLE,
    MAYBE_MULTI_BITS, SOL_LO2_TABLE, SolChunkMasks, WS_BITS, ascii_class_byte, find_escaped,
};
use std::arch::x86_64::{
    __m128i, __m256i, __m512i, _mm_clmulepi64_si128, _mm_cmpeq_epi8, _mm_cvtsi128_si64,
    _mm_loadu_si128, _mm_movemask_epi8, _mm_or_si128, _mm_set_epi64x, _mm_set1_epi8,
    _mm256_add_epi8, _mm256_alignr_epi8, _mm256_and_si256, _mm256_broadcastsi128_si256,
    _mm256_cmpeq_epi8, _mm256_cmpgt_epi8, _mm256_loadu_si256, _mm256_movemask_epi8,
    _mm256_or_si256, _mm256_permute2x128_si256, _mm256_set1_epi8, _mm256_setzero_si256,
    _mm256_shuffle_epi8, _mm256_slli_epi16, _mm256_srli_epi16, _mm512_add_epi32, _mm512_and_si512,
    _mm512_cmpeq_epi8_mask, _mm512_cmplt_epu8_mask, _mm512_loadu_si512, _mm512_mask_blend_epi8,
    _mm512_mask_mov_epi8, _mm512_maskz_compress_epi8, _mm512_maskz_compress_epi32,
    _mm512_maskz_permutex2var_epi8, _mm512_movepi8_mask, _mm512_or_si512, _mm512_permutex2var_epi8,
    _mm512_set_epi32, _mm512_set1_epi8, _mm512_set1_epi32, _mm512_setzero_si512,
    _mm512_storeu_si512, _mm512_sub_epi8, _mm512_test_epi8_mask, _pext_u64,
};

const OP_POLICY: u8 = 1 << 0;
const OP_EQUAL: u8 = 1 << 1;
const OP_ARROW: u8 = 1 << 2;
const OP_COLON: u8 = 1 << 3;
const OP_RANGE: u8 = 1 << 4;
const OP_SHIFT: u8 = 1 << 5;
const OP_AND: u8 = 1 << 6;
const OP_OR: u8 = 1 << 7;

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

// Compact 1-byte Zen 4 classification code for clean-chunk single-`vpermt2b` path:
//   0x00       = Special / invalid (`"`, `/`, `#`, `` ` ``, control, non-ASCII)
//   0x01..=0x03 = Float-punct operators (`+`, `-`, `.`) — `cmplt_epu8(code, 4)`
//   0x04..=0x0C = Remaining operators (`*`, `%`, `=`, `!`, `>`, `<`, `:`, `&`, `|`)
//                 (All 0x01..=0x0C have sign bit 0, so `mc = !movepi8_mask(code)` and
//                  `vpshufb` indexes OP_FIRST_16 / OP_SECOND_16 directly.)
//   0x80       = Float-adj (`0..=9`, `_`) — `fa = cmpeq(code, 0x80)`
//   0x81       = Letter (`a..=z`, `A..=Z`) — `id = cmplt_epi8(code, 0x82)` (0x80 | 0x81)
//   0x82       = Whitespace (` `, `\t`, `\r`, `\n`) — `ws = cmpeq(code, 0x82)`
//   0x83       = Simple single-byte punct (`$`, `'`, `(`, `)`, `,`, `;`, `?`, `@`, `[`, `\`, `]`, `^`, `{`, `}`, `~`)
//                 (All 0x80..=0x83 have sign bit 1, so `vpshufb` returns 0 automatically.)
const COMPACT_FA: u8 = 0x80;
const COMPACT_LETTER: u8 = 0x81;
const COMPACT_WS: u8 = 0x82;
const COMPACT_SIMPLE: u8 = 0x83;

const fn compact_class_byte(byte: u8) -> u8 {
    match byte {
        b'+' => 1,
        b'-' => 2,
        b'.' => 3,
        b'*' => 4,
        b'%' => 5,
        b'=' => 6,
        b'!' => 7,
        b'>' => 8,
        b'<' => 9,
        b':' => 10,
        b'&' => 11,
        b'|' => 12,
        b'0'..=b'9' | b'_' => COMPACT_FA,
        b'a'..=b'z' | b'A'..=b'Z' => COMPACT_LETTER,
        b' ' | b'\t' | b'\r' | b'\n' => COMPACT_WS,
        b'$' | b'\'' | b'(' | b')' | b',' | b';' | b'?' | b'@' | b'[' | b'\\' | b']' | b'^'
        | b'{' | b'}' | b'~' => COMPACT_SIMPLE,
        _ => 0,
    }
}

const fn build_compact_class_tables() -> ([u8; 64], [u8; 64]) {
    let mut lower = [0u8; 64];
    let mut upper = [0u8; 64];
    let mut byte_index = 0usize;
    while byte_index < 128 {
        let code = compact_class_byte(byte_index as u8);
        if byte_index < 64 {
            lower[byte_index] = code;
        } else {
            upper[byte_index - 64] = code;
        }
        byte_index += 1;
    }
    (lower, upper)
}

const fn repeat16x4(row: [u8; 16]) -> [u8; 64] {
    let mut output_bytes = [0u8; 64];
    let mut lane = 0usize;
    while lane < 4 {
        let mut column = 0usize;
        while column < 16 {
            output_bytes[lane * 16 + column] = row[column];
            column += 1;
        }
        lane += 1;
    }
    output_bytes
}

static COMPACT_CLASS_LO: AlignedTable64 = AlignedTable64(build_compact_class_tables().0);
static COMPACT_CLASS_HI: AlignedTable64 = AlignedTable64(build_compact_class_tables().1);
static COMPACT_OP_FIRST_64: AlignedTable64 = AlignedTable64(repeat16x4([
    0,
    OP_POLICY | OP_EQUAL,            // 1: '+'
    OP_POLICY | OP_EQUAL | OP_ARROW, // 2: '-'
    OP_RANGE,                        // 3: '.'
    OP_POLICY | OP_EQUAL,            // 4: '*'
    OP_POLICY | OP_EQUAL,            // 5: '%'
    OP_EQUAL,                        // 6: '='
    OP_EQUAL,                        // 7: '!'
    OP_EQUAL,                        // 8: '>'
    OP_EQUAL | OP_SHIFT,             // 9: '<'
    OP_COLON,                        // 10: ':'
    OP_AND,                          // 11: '&'
    OP_OR,                           // 12: '|'
    0,
    0,
    0,
]));
static COMPACT_OP_SECOND_64: AlignedTable64 = AlignedTable64(repeat16x4([
    0,
    0,                 // 1: '+'
    0,                 // 2: '-'
    OP_RANGE,          // 3: '.'
    0,                 // 4: '*'
    OP_POLICY,         // 5: '%'
    OP_EQUAL,          // 6: '='
    OP_POLICY,         // 7: '!'
    OP_ARROW,          // 8: '>'
    OP_SHIFT,          // 9: '<'
    OP_COLON,          // 10: ':'
    OP_AND,            // 11: '&'
    OP_POLICY | OP_OR, // 12: '|'
    0,
    0,
    0,
]));

const fn build_ascii_class_256() -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut byte_index = 0usize;
    while byte_index < 256 {
        table[byte_index] = ascii_class_byte(byte_index as u8);
        byte_index += 1;
    }
    table
}

static ASCII_CLASS_256: [u8; 256] = build_ascii_class_256();

const fn build_op_second_256() -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut byte_index = 0usize;
    while byte_index < 256 {
        table[byte_index] = op_second_byte(byte_index as u8);
        byte_index += 1;
    }
    table
}

static OP_SECOND_256: [u8; 256] = build_op_second_256();

const fn build_op_first_256() -> [u8; 256] {
    let mut table = [0u8; 256];
    let mut byte_index = 0usize;
    while byte_index < 256 {
        table[byte_index] = op_first_byte(byte_index as u8);
        byte_index += 1;
    }
    table
}

static OP_FIRST_256: [u8; 256] = build_op_first_256();

#[cold]
#[inline(never)]
pub(super) fn unsupported_x86_simd(required: &str) -> ! {
    panic!("source-lexer requires x86-64 {required} SIMD (silent scalar fallback is forbidden)");
}

#[inline(always)]
pub(super) fn resolve_simd_tier() -> super::X86SimdTier {
    if std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("avx512vl")
        && std::is_x86_feature_detected!("avx512vbmi")
        && std::is_x86_feature_detected!("pclmulqdq")
        && std::is_x86_feature_detected!("bmi2")
        && std::is_x86_feature_detected!("bmi1")
        && std::is_x86_feature_detected!("popcnt")
    {
        super::X86SimdTier::Avx512Vbmi
    } else if std::is_x86_feature_detected!("avx2")
        && std::is_x86_feature_detected!("pclmulqdq")
        && std::is_x86_feature_detected!("bmi2")
        && std::is_x86_feature_detected!("bmi1")
        && std::is_x86_feature_detected!("popcnt")
    {
        super::X86SimdTier::Avx2
    } else {
        unsupported_x86_simd("AVX2 + PCLMULQDQ + BMI2 + BMI1 + POPCNT")
    }
}

#[inline(always)]
pub(super) unsafe fn scan_run<const WITH_NON_TRIVIA: bool>(
    tier: super::X86SimdTier,
    source: &str,
    full_chunks: usize,
    out_pointer: *mut u64,
    non_trivia_pointer: *mut u64,
    state: &mut FastScanState,
) -> bool {
    match tier {
        super::X86SimdTier::Avx512Vbmi => {
            // SAFETY: `Avx512Vbmi` verified by `resolve_simd_tier()`.
            unsafe {
                scan_run_avx512::<WITH_NON_TRIVIA>(
                    source,
                    full_chunks,
                    out_pointer,
                    non_trivia_pointer,
                    state,
                )
            }
        }
        super::X86SimdTier::Avx2 => {
            // SAFETY: `Avx2` verified by `resolve_simd_tier()`.
            unsafe {
                scan_run_avx2::<WITH_NON_TRIVIA>(
                    source,
                    full_chunks,
                    out_pointer,
                    non_trivia_pointer,
                    state,
                )
            }
        }
    }
}

#[target_feature(enable = "pclmulqdq")]
#[inline]
unsafe fn prefix_xor_pclmul(mask: u64) -> u64 {
    let vector = _mm_set_epi64x(0, mask as i64);
    let all_ones = _mm_set_epi64x(0, -1i64);
    _mm_cvtsi128_si64(_mm_clmulepi64_si128::<0x00>(vector, all_ones)) as u64
}

#[cold]
#[inline(never)]
unsafe fn has_short_radix_prefix_scalar(
    bytes_pointer: *const u8,
    source_len: usize,
    chunk_start: usize,
    mut candidate_zeros: u64,
) -> bool {
    unsafe {
        while candidate_zeros != 0 {
            let offset = candidate_zeros.trailing_zeros() as usize;
            candidate_zeros &= candidate_zeros - 1;
            let abs = chunk_start + offset;
            if abs + 1 >= source_len {
                return true;
            }
            let next = *bytes_pointer.add(abs + 1) | 0x20;
            if next == b'b' || next == b'o' {
                return true;
            }
        }
        false
    }
}

#[cold]
#[inline(never)]
unsafe fn resolve_triple_op_scalar(
    bytes_pointer: *const u8,
    source_len: usize,
    chunk_start: usize,
    pair_mask: u64,
    mut triple_candidates: u64,
    boundary_op_cont: u64,
) -> Option<u64> {
    unsafe {
        let mut triple_mask = 0u64;
        while triple_candidates != 0 {
            let offset = triple_candidates.trailing_zeros() as usize;
            triple_candidates &= triple_candidates - 1;
            let abs = chunk_start + offset;
            if abs + 2 >= source_len {
                continue;
            }
            let first = *bytes_pointer.add(abs);
            let second = *bytes_pointer.add(abs + 1);
            let third = *bytes_pointer.add(abs + 2);
            let is_triple = (first == b'.' && second == b'.' && third == b'=')
                || (first == b'<'
                    && second == b'<'
                    && (third == b'%' || third == b'|' || third == b'!'));
            if is_triple {
                if offset >= 62 {
                    return None;
                }
                triple_mask |= 1u64 << offset;
            }
        }
        let continuations = (pair_mask << 1) | (triple_mask << 2);
        if (pair_mask & continuations) != 0 {
            return None;
        }
        Some(continuations | boundary_op_cont)
    }
}

#[inline(always)]
pub(super) fn classify_chunk64_sol(chunk: &[u8; 64]) -> SolChunkMasks {
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 checked at runtime; `chunk` is 64 bytes.
        unsafe { classify_chunk64_sol_avx2(chunk) }
    } else {
        unsupported_x86_simd("AVX2")
    }
}

#[target_feature(enable = "avx2")]
unsafe fn classify_chunk64_sol_avx2(chunk: &[u8; 64]) -> SolChunkMasks {
    unsafe {
        let chunk_pointer = chunk.as_ptr();
        let lo_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>()));
        let hi_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>()));
        let lo2_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(SOL_LO2_TABLE.as_ptr().cast::<__m128i>()));
        let hi2_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>()));
        let nibble_mask = _mm256_set1_epi8(0x0F);
        let ws_bits = _mm256_set1_epi8(WS_BITS as i8);
        let id_bits = _mm256_set1_epi8(IDENT_CONT_BITS as i8);
        let dig_bits = _mm256_set1_epi8(DIGIT_BITS as i8);
        let mm_bits = _mm256_set1_epi8(MAYBE_MULTI_BITS as i8);
        let col_bits = _mm256_set1_epi8(COLON_BITS as i8);
        let zero = _mm256_setzero_si256();

        let v0 = _mm256_loadu_si256(chunk_pointer.cast::<__m256i>());
        let v1 = _mm256_loadu_si256(chunk_pointer.add(32).cast::<__m256i>());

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

        let k0 = _mm256_cmpeq_epi8(_mm256_or_si256(c0, p0), zero);
        let k1 = _mm256_cmpeq_epi8(_mm256_or_si256(c1, p1), zero);
        let has_complex = _mm256_movemask_epi8(_mm256_or_si256(k0, k1)) != 0;

        let d_any = _mm256_and_si256(_mm256_or_si256(c0, c1), dig_bits);
        let has_digit = _mm256_movemask_epi8(_mm256_cmpeq_epi8(d_any, zero)) as u32 != u32::MAX;

        let m2 = |low_vec, high_vec, bits| -> u64 {
            let m0 =
                !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_and_si256(low_vec, bits), zero))
                    as u32);
            let m1 =
                !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_and_si256(high_vec, bits), zero))
                    as u32);
            (m0 as u64) | ((m1 as u64) << 32)
        };

        SolChunkMasks {
            ws: m2(c0, c1, ws_bits),
            ident_cont: m2(c0, c1, id_bits),
            maybe_multi: m2(p0, p1, mm_bits),
            colon: m2(c0, c1, col_bits),
            has_complex,
            has_digit,
        }
    }
}

#[inline(always)]
pub(super) fn complex_mask64(chunk: &[u8; 64]) -> u64 {
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 checked at runtime; `chunk` is 64 bytes.
        unsafe { complex_mask64_avx2(chunk) }
    } else {
        unsupported_x86_simd("AVX2")
    }
}

#[target_feature(enable = "avx2")]
unsafe fn complex_mask64_avx2(chunk: &[u8; 64]) -> u64 {
    unsafe {
        let chunk_pointer = chunk.as_ptr();
        let lo_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>()));
        let hi_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>()));
        let lo2_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(SOL_LO2_TABLE.as_ptr().cast::<__m128i>()));
        let hi2_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>()));
        let nibble_mask = _mm256_set1_epi8(0x0F);
        let zero = _mm256_setzero_si256();
        let v0 = _mm256_loadu_si256(chunk_pointer.cast::<__m256i>());
        let v1 = _mm256_loadu_si256(chunk_pointer.add(32).cast::<__m256i>());
        let lo0 = _mm256_and_si256(v0, nibble_mask);
        let lo1 = _mm256_and_si256(v1, nibble_mask);
        let hi0 = _mm256_and_si256(_mm256_srli_epi16::<4>(v0), nibble_mask);
        let hi1 = _mm256_and_si256(_mm256_srli_epi16::<4>(v1), nibble_mask);
        let k0 = _mm256_cmpeq_epi8(
            _mm256_or_si256(
                _mm256_and_si256(
                    _mm256_shuffle_epi8(lo_tbl, lo0),
                    _mm256_shuffle_epi8(hi_tbl, hi0),
                ),
                _mm256_and_si256(
                    _mm256_shuffle_epi8(lo2_tbl, lo0),
                    _mm256_shuffle_epi8(hi2_tbl, hi0),
                ),
            ),
            zero,
        );
        let k1 = _mm256_cmpeq_epi8(
            _mm256_or_si256(
                _mm256_and_si256(
                    _mm256_shuffle_epi8(lo_tbl, lo1),
                    _mm256_shuffle_epi8(hi_tbl, hi1),
                ),
                _mm256_and_si256(
                    _mm256_shuffle_epi8(lo2_tbl, lo1),
                    _mm256_shuffle_epi8(hi2_tbl, hi1),
                ),
            ),
            zero,
        );
        (_mm256_movemask_epi8(k0) as u32 as u64) | ((_mm256_movemask_epi8(k1) as u32 as u64) << 32)
    }
}

#[inline(always)]
pub(super) fn short_radix_prefix_mask(bytes: &[u8; 65]) -> u64 {
    if std::is_x86_feature_detected!("avx2") {
        // SAFETY: AVX2 verified at runtime; 65-byte window supports overlapping 32-byte loads.
        unsafe { short_radix_prefix_mask_avx2(bytes) }
    } else {
        unsupported_x86_simd("AVX2")
    }
}

#[target_feature(enable = "avx2")]
unsafe fn short_radix_prefix_mask_avx2(bytes: &[u8; 65]) -> u64 {
    unsafe {
        let bytes_pointer = bytes.as_ptr();
        let zero = _mm256_set1_epi8(b'0' as i8);
        let case = _mm256_set1_epi8(0x20);
        let binary = _mm256_set1_epi8(b'b' as i8);
        let octal = _mm256_set1_epi8(b'o' as i8);
        let pair = |offset| {
            let first = _mm256_loadu_si256(bytes_pointer.add(offset).cast());
            let next = _mm256_or_si256(
                _mm256_loadu_si256(bytes_pointer.add(offset + 1).cast()),
                case,
            );
            let starts = _mm256_and_si256(
                _mm256_cmpeq_epi8(first, zero),
                _mm256_or_si256(
                    _mm256_cmpeq_epi8(next, binary),
                    _mm256_cmpeq_epi8(next, octal),
                ),
            );
            _mm256_movemask_epi8(starts) as u32 as u64
        };
        pair(0) | (pair(32) << 32)
    }
}

#[inline]
pub(super) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    // SAFETY: SSE2 is mandatory on x86_64.
    unsafe {
        let byte_count = bytes.len();
        let bytes_pointer = bytes.as_ptr();
        let vn = _mm_set1_epi8(needle as i8);
        let mut offset = 0usize;
        while offset + 16 <= byte_count {
            let lanes = _mm_loadu_si128(bytes_pointer.add(offset).cast::<__m128i>());
            let mask = _mm_movemask_epi8(_mm_cmpeq_epi8(lanes, vn)) as u32;
            if mask != 0 {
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
pub(super) fn find_byte2(first_byte: u8, second_byte: u8, bytes: &[u8]) -> Option<usize> {
    // SAFETY: SSE2 is mandatory on x86_64.
    unsafe {
        let byte_count = bytes.len();
        let bytes_pointer = bytes.as_ptr();
        let va = _mm_set1_epi8(first_byte as i8);
        let vb = _mm_set1_epi8(second_byte as i8);
        let mut offset = 0usize;
        while offset + 16 <= byte_count {
            let lanes = _mm_loadu_si128(bytes_pointer.add(offset).cast::<__m128i>());
            let matched = _mm_or_si128(_mm_cmpeq_epi8(lanes, va), _mm_cmpeq_epi8(lanes, vb));
            let mask = _mm_movemask_epi8(matched) as u32;
            if mask != 0 {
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
pub(super) fn find_byte4(
    first_byte: u8,
    second_byte: u8,
    third_byte: u8,
    fourth_byte: u8,
    bytes: &[u8],
) -> Option<usize> {
    // SAFETY: SSE2 is mandatory on x86_64.
    unsafe {
        let byte_count = bytes.len();
        let bytes_pointer = bytes.as_ptr();
        let va = _mm_set1_epi8(first_byte as i8);
        let vb = _mm_set1_epi8(second_byte as i8);
        let vc = _mm_set1_epi8(third_byte as i8);
        let vd = _mm_set1_epi8(fourth_byte as i8);
        let mut offset = 0usize;
        while offset + 16 <= byte_count {
            let lanes = _mm_loadu_si128(bytes_pointer.add(offset).cast::<__m128i>());
            let matched = _mm_or_si128(
                _mm_or_si128(_mm_cmpeq_epi8(lanes, va), _mm_cmpeq_epi8(lanes, vb)),
                _mm_or_si128(_mm_cmpeq_epi8(lanes, vc), _mm_cmpeq_epi8(lanes, vd)),
            );
            let mask = _mm_movemask_epi8(matched) as u32;
            if mask != 0 {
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
