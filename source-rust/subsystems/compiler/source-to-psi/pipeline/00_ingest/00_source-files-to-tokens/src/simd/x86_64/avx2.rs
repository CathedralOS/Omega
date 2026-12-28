// AVX2 Stage 00 scan, operator continuation, and float/radix boundary kernels.

use super::*;

// Perfect 16-entry AVX2 `vpshufb` tables for all 11 `maybe_multi` operator bytes
// (`! % & * + - . < = > |`, excluding `:` which is resolved branchlessly via `colon_mask`).
//
// Using `p = SOL_LO2_TABLE[lo] & HI2_TABLE[hi]`, every byte has:
//   - `p >> 4 == 2` (`0x20`) for `! % & * + - .`  -> offset `0`    (slots 1,5,6,10,11,13,14)
//   - `p >> 4 == 4` (`0x40`) for `< = >`          -> offset `6`    (slots 2,3,4 mod 16)
//   - `p >> 4 == 8` (`0x80`) for `|`              -> offset `0`    (slot 12)
//   - `p >> 4 in {0, 1}`     for all other bytes  -> offset `0x80` (sets bit 7 -> `vpshufb` outputs 0!)
//
// Private bit layout for `AVX2_OP_FIRST_TBL` / `AVX2_OP_SECOND_TBL`:
//   bit 0 (0x01): POLICY  (`+ - * %` -> `% ! |`)
//   bit 1 (0x02): EQUAL   (`+ - * % ! = < >` -> `=`)
//   bit 2 (0x04): ARROW   (`-` -> `>`)
//   bit 3 (0x08): FP_BIT  (`+ - .` in FIRST ONLY; 0 in SECOND -> extracts `fp_mask` for free
//                         via `_mm256_slli_epi16::<4>` without affecting `op_first & op_second_s1`!)
//   bit 4 (0x10): AND     (`&` -> `&`)
//   bit 5 (0x20): OR      (`|` -> `|`)
//   bit 6 (0x40): RANGE   (`.` -> `.`)  \__ top 2 bits (`0xC0`) -> `has_triple_cand` via
//   bit 7 (0x80): SHIFT   (`<` -> `<`)  /   `movemask(op_or | (op_or + op_or)) != 0` with ZERO constants!
const AVX2_OP_POLICY: u8 = 1 << 0;
const AVX2_OP_EQUAL: u8 = 1 << 1;
const AVX2_OP_ARROW: u8 = 1 << 2;
const AVX2_FP_BIT: u8 = 1 << 3;
const AVX2_OP_AND: u8 = 1 << 4;
const AVX2_OP_OR: u8 = 1 << 5;
const AVX2_OP_RANGE: u8 = 1 << 6;
const AVX2_OP_SHIFT: u8 = 1 << 7;

const AVX2_OP_OFFSET_TBL: [u8; 16] = [
    0x80, 0x80, 0, 0x80, 6, 0x80, 0x80, 0x80, 0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80,
];

const AVX2_OP_FIRST_TBL: [u8; 16] = [
    0,                                                            // slot 0: unused
    AVX2_OP_EQUAL,                                                // slot 1: '!'
    AVX2_OP_EQUAL | AVX2_OP_SHIFT,                                // slot 2: '<'
    AVX2_OP_EQUAL,                                                // slot 3: '='
    AVX2_OP_EQUAL,                                                // slot 4: '>'
    AVX2_OP_POLICY | AVX2_OP_EQUAL,                               // slot 5: '%'
    AVX2_OP_AND,                                                  // slot 6: '&'
    0,                                                            // slot 7: unused
    0,                                                            // slot 8: unused
    0,                                                            // slot 9: unused
    AVX2_OP_POLICY | AVX2_OP_EQUAL,                               // slot 10: '*'
    AVX2_OP_POLICY | AVX2_OP_EQUAL | AVX2_FP_BIT,                 // slot 11: '+'
    AVX2_OP_OR,                                                   // slot 12: '|'
    AVX2_OP_POLICY | AVX2_OP_EQUAL | AVX2_OP_ARROW | AVX2_FP_BIT, // slot 13: '-'
    AVX2_OP_RANGE | AVX2_FP_BIT,                                  // slot 14: '.'
    0,                                                            // slot 15: unused
];

const AVX2_OP_SECOND_TBL: [u8; 16] = [
    0,                           // slot 0: unused
    AVX2_OP_POLICY,              // slot 1: '!'
    AVX2_OP_SHIFT,               // slot 2: '<'
    AVX2_OP_EQUAL,               // slot 3: '='
    AVX2_OP_ARROW,               // slot 4: '>'
    AVX2_OP_POLICY,              // slot 5: '%'
    AVX2_OP_AND,                 // slot 6: '&'
    0,                           // slot 7: unused
    0,                           // slot 8: unused
    0,                           // slot 9: unused
    0,                           // slot 10: '*'
    0,                           // slot 11: '+'
    AVX2_OP_POLICY | AVX2_OP_OR, // slot 12: '|'
    0,                           // slot 13: '-'
    AVX2_OP_RANGE,               // slot 14: '.'
    0,                           // slot 15: unused
];

#[cold]
#[inline(never)]
unsafe fn operator_continuations_scalar_sparse(
    chunk_pointer: *const u8,
    active_mask: u64,
    candidate_mask: u64,
    bytes: &[u8],
    chunk_start: usize,
) -> Option<u64> {
    unsafe {
        let mut remaining_candidates = candidate_mask & active_mask;
        let mut pair_mask = 0u64;
        let mut triple_mask = 0u64;
        while remaining_candidates != 0 {
            let offset = remaining_candidates.trailing_zeros() as usize;
            remaining_candidates &= remaining_candidates - 1;
            let first_cls = *OP_FIRST_256.get_unchecked(*chunk_pointer.add(offset) as usize);
            if first_cls == 0 {
                continue;
            }
            let second_cls = if offset < 63 {
                if ((active_mask >> (offset + 1)) & 1) == 0 {
                    0
                } else {
                    *OP_SECOND_256.get_unchecked(*chunk_pointer.add(offset + 1) as usize)
                }
            } else if chunk_start + 64 < bytes.len() {
                *OP_SECOND_256.get_unchecked(*bytes.as_ptr().add(chunk_start + 64) as usize)
            } else {
                0
            };
            let matched = first_cls & second_cls;
            if matched != 0 {
                pair_mask |= 1u64 << offset;
                if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                    let third_cls = if offset < 62 {
                        if ((active_mask >> (offset + 2)) & 1) == 0 {
                            0
                        } else {
                            *OP_SECOND_256.get_unchecked(*chunk_pointer.add(offset + 2) as usize)
                        }
                    } else if chunk_start + offset + 2 < bytes.len() {
                        *OP_SECOND_256
                            .get_unchecked(*bytes.as_ptr().add(chunk_start + offset + 2) as usize)
                    } else {
                        0
                    };
                    if ((matched & OP_RANGE) != 0 && (third_cls & OP_EQUAL) != 0)
                        || ((matched & OP_SHIFT) != 0 && (third_cls & OP_POLICY) != 0)
                    {
                        triple_mask |= 1u64 << offset;
                    }
                }
            }
        }
        if (triple_mask >> 62) != 0 {
            return None;
        }
        let continuations = (pair_mask << 1) | (triple_mask << 2);
        if (pair_mask & continuations) != 0 {
            return None;
        }
        Some(continuations)
    }
}

#[cold]
#[inline(never)]
unsafe fn has_short_radix_prefix_avx2(
    bytes_pointer: *const u8,
    source_len: usize,
    chunk_start: usize,
    mut zero_starts: u64,
) -> bool {
    unsafe {
        while zero_starts != 0 {
            let offset = zero_starts.trailing_zeros() as usize;
            zero_starts &= zero_starts - 1;
            let next_index = chunk_start + offset + 1;
            if next_index < source_len {
                let lower = *bytes_pointer.add(next_index) | 0x20;
                if lower == b'b' || lower == b'o' {
                    return true;
                }
            }
        }
        false
    }
}

/// Cold exact float-boundary check for AVX2 (matching `has_real_float_boundary_avx512`):
/// Returns `true` only if this 64-byte chunk genuinely has a float/exponent boundary
/// (`.5`, `1.`, `1.5`, `...`, or `e+`/`e-`) that needs the scalar bridge; returns `false`
/// for false positives like `0..64`, `v0.field`, `foo_.bar`, `i+1`, `n-1`, `-1u64`.
#[derive(Clone, Copy)]
struct FloatBoundaryChunk {
    bytes_ptr: *const u8,
    source_len: usize,
    chunk_start: usize,
    active_mask: u64,
    ident_mask: u64,
    float_adj_mask: u64,
    float_punct_mask: u64,
    previous_byte_class: u8,
}

#[cold]
#[inline(never)]
#[target_feature(enable = "avx2")]
unsafe fn has_real_float_boundary_avx2(
    v0: __m256i,
    v1: __m256i,
    chunk: FloatBoundaryChunk,
) -> bool {
    let FloatBoundaryChunk {
        bytes_ptr,
        source_len,
        chunk_start,
        active_mask,
        ident_mask,
        float_adj_mask,
        float_punct_mask,
        previous_byte_class,
    } = chunk;
    unsafe {
        let eq64 = |target: __m256i| -> u64 {
            let m0 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, target)) as u32 as u64;
            let m1 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, target)) as u32 as u64;
            m0 | (m1 << 32)
        };
        let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
        let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
        let dot_mask = eq64(_mm256_set1_epi8(b'.' as i8)) & active_mask;
        let prev_dot = u64::from(
            prev_float_punct != 0 && chunk_start > 0 && *bytes_ptr.add(chunk_start - 1) == b'.',
        );
        if (dot_mask | prev_dot) != 0 {
            let digit_mask = float_adj_mask & !eq64(_mm256_set1_epi8(b'_' as i8));
            if (prev_dot & (digit_mask & 1)) != 0 {
                return true;
            }
            if dot_mask != 0 {
                let next_byte = if chunk_start + 64 < source_len {
                    *bytes_ptr.add(chunk_start + 64)
                } else {
                    0
                };
                let next_is_digit = u64::from(next_byte.is_ascii_digit()) << 63;
                let next_is_dot = u64::from(next_byte == b'.') << 63;
                let next_is_ident_start =
                    u64::from(next_byte.is_ascii_alphabetic() || next_byte == b'_') << 63;
                let ident_start_mask = ident_mask & !digit_mask;

                let adjacent_dots = dot_mask & ((dot_mask << 1) | prev_dot);
                let triple_dots = adjacent_dots & ((dot_mask << 2) | (prev_dot << 1));
                if triple_dots != 0 {
                    return true;
                }
                let leading_dot_float =
                    (dot_mask & !adjacent_dots) & ((digit_mask >> 1) | next_is_digit);
                let after_dot_non_float =
                    (dot_mask >> 1) | next_is_dot | (ident_start_mask >> 1) | next_is_ident_start;
                let trailing_dot_float =
                    dot_mask & ((float_adj_mask << 1) | prev_float_adj) & !after_dot_non_float;
                if (leading_dot_float | trailing_dot_float) != 0 {
                    return true;
                }
            }
        }
        if float_punct_mask != 0 && (float_adj_mask | prev_float_adj) != 0 {
            let sign_mask = float_punct_mask & !dot_mask;
            if sign_mask != 0 {
                let case_bit = _mm256_set1_epi8(0x20);
                let lower_e = _mm256_set1_epi8(b'e' as i8);
                let exp_mask = ((_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                    _mm256_or_si256(v0, case_bit),
                    lower_e,
                )) as u32) as u64)
                    | (((_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                        _mm256_or_si256(v1, case_bit),
                        lower_e,
                    )) as u32) as u64)
                        << 32);
                let prev_exp =
                    u64::from(chunk_start > 0 && (*bytes_ptr.add(chunk_start - 1) | 0x20) == b'e');
                if (sign_mask & ((exp_mask << 1) | prev_exp)) != 0 {
                    return true;
                }
            }
        }
        false
    }
}

/// Unified branchless AVX2 + `pclmulqdq` + BMI2 Stage-1 64-byte scanner for non-AVX-512 x86-64.
/// Runs clean chunks with zero unpredictable data-dependent branches (branchless `::` and
/// 16-entry `vpshufb` 2-byte operator resolution, zero-constant `fp_mask` piggybacked on bit 3
/// of `AVX2_OP_FIRST_TBL`, zero-constant `has_triple_cand` on bits 6..7, and continuation-gated
/// `0b`/`0o` radix filter) and handles `//` comments and `"..."` strings in a sibling loop
/// inside the same `#[target_feature]` frame so clean <-> special transitions pay zero Windows
/// x64 `xmm6..xmm15` ABI save/restore, zero `vzeroupper`, and zero `FastScanState` round-trips.
#[target_feature(enable = "avx2,pclmulqdq,bmi2,bmi1,popcnt")]
pub(super) unsafe fn scan_run_avx2<const WITH_NON_TRIVIA: bool>(
    source: &str,
    full_chunks: usize,
    out_pointer: *mut u64,
    non_trivia_pointer: *mut u64,
    state: &mut FastScanState,
) -> bool {
    unsafe {
        let bytes = source.as_bytes();
        let bytes_ptr = bytes.as_ptr();
        let source_len = bytes.len();

        let lo_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>()));
        let hi_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>()));
        let lo2_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(SOL_LO2_TABLE.as_ptr().cast::<__m128i>()));
        let hi2_tbl =
            _mm256_broadcastsi128_si256(_mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>()));
        let op_offset_tbl = _mm256_broadcastsi128_si256(_mm_loadu_si128(
            AVX2_OP_OFFSET_TBL.as_ptr().cast::<__m128i>(),
        ));
        let op_first_tbl = _mm256_broadcastsi128_si256(_mm_loadu_si128(
            AVX2_OP_FIRST_TBL.as_ptr().cast::<__m128i>(),
        ));
        let op_second_tbl = _mm256_broadcastsi128_si256(_mm_loadu_si128(
            AVX2_OP_SECOND_TBL.as_ptr().cast::<__m128i>(),
        ));
        let nibble_mask = _mm256_set1_epi8(0x0F);
        let zero = _mm256_setzero_si256();
        let v_two = _mm256_set1_epi8(2);
        let float_adj_bits = _mm256_set1_epi8(0x24);
        let v_zero_char = _mm256_set1_epi8(b'0' as i8);

        let mut chunk_index = state.chunk_idx;
        let mut token_count = state.token_count;
        let mut non_trivia_count = state.non_trivia_count;
        let mut previous_byte_class = state.previous_byte_class;
        let mut prev_in_string = state.prev_in_string;
        let mut prev_escaped = state.prev_escaped;
        let mut open_string_start = state.open_string_start;
        let mut prev_in_line_comment = state.prev_in_line_comment;
        let mut prev_slash = state.prev_slash;

        'outer: while chunk_index < full_chunks {
            if (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                while chunk_index < full_chunks {
                    let chunk_start = chunk_index * 64;
                    let chunk_pointer = bytes_ptr.add(chunk_start);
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
                    if _mm256_movemask_epi8(_mm256_or_si256(k0, k1)) != 0 {
                        break;
                    }

                    // Handle cross-chunk 2-byte operator boundary (`::`, `->`, `==`, `<=`,
                    // `&&`, `||`, etc.) in-register; bail only on 3-byte candidates (`..=`, `<<%`).
                    let mut boundary_op_cont = 0u64;
                    if (previous_byte_class & (CLS_MM | CLS_COLON)) != 0 {
                        let first_byte = *chunk_pointer;
                        let first_cls = *ASCII_CLASS_256.get_unchecked(first_byte as usize);
                        if (first_cls & (CLS_MM | CLS_COLON)) != 0 {
                            let prev_byte = *bytes_ptr.add(chunk_start - 1);
                            let matched = *OP_FIRST_256.get_unchecked(prev_byte as usize)
                                & *OP_SECOND_256.get_unchecked(first_byte as usize);
                            if matched != 0 {
                                if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                                    break 'outer;
                                }
                                boundary_op_cont = 1u64;
                            }
                        }
                    }

                    // Every byte in `c` is strictly 0 or a 1-hot power of 2:
                    //   ws = {0x01, 0x02}, ident = {0x04, 0x08, 0x10, 0x20},
                    //   colon = 0x40, amp = 0x80.
                    let pos_c = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, zero)) as u32 as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, zero)) as u32 as u64) << 32);
                    let id_or_colon = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, v_two)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, v_two)) as u32 as u64)
                            << 32);
                    let colon_mask = (_mm256_movemask_epi8(_mm256_add_epi8(c0, c0)) as u32 as u64)
                        | ((_mm256_movemask_epi8(_mm256_add_epi8(c1, c1)) as u32 as u64) << 32);

                    let ws_mask = pos_c & !id_or_colon;
                    let ident_mask = id_or_colon & !colon_mask;

                    // Branchless 16-entry `vpshufb` operator table lookup for all 11
                    // `maybe_multi` bytes (`! % & * + - . < = > |`), also yielding `fp_mask`
                    // (`+`, `-`, `.`) for free from bit 3 (`AVX2_FP_BIT`) of `op_first`.
                    let p_hi0 = _mm256_and_si256(_mm256_srli_epi16::<4>(p0), nibble_mask);
                    let p_hi1 = _mm256_and_si256(_mm256_srli_epi16::<4>(p1), nibble_mask);
                    let idx0 = _mm256_add_epi8(lo0, _mm256_shuffle_epi8(op_offset_tbl, p_hi0));
                    let idx1 = _mm256_add_epi8(lo1, _mm256_shuffle_epi8(op_offset_tbl, p_hi1));

                    let op_first0 = _mm256_shuffle_epi8(op_first_tbl, idx0);
                    let op_first1 = _mm256_shuffle_epi8(op_first_tbl, idx1);
                    let op_second0 = _mm256_shuffle_epi8(op_second_tbl, idx0);
                    let op_second1 = _mm256_shuffle_epi8(op_second_tbl, idx1);

                    let fp_mask = (_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first0)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first1)) as u32 as u64)
                            << 32);
                    let float_adj_mask = (!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                        _mm256_and_si256(c0, float_adj_bits),
                        zero,
                    )) as u32) as u64)
                        | ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                            _mm256_and_si256(c1, float_adj_bits),
                            zero,
                        )) as u32) as u64)
                            << 32);

                    let prev_ident = ((previous_byte_class & CLS_IDENT) >> 1) as u64;
                    let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                    let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                    let float_cand = (fp_mask & ((float_adj_mask << 1) | prev_float_adj))
                        | (float_adj_mask & ((fp_mask << 1) | prev_float_punct))
                        | (fp_mask
                            & (ident_mask << 1)
                            & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                        | (fp_mask & prev_ident);
                    if float_cand != 0
                        && has_real_float_boundary_avx2(
                            v0,
                            v1,
                            FloatBoundaryChunk {
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active_mask: u64::MAX,
                                ident_mask,
                                float_adj_mask,
                                float_punct_mask: fp_mask,
                                previous_byte_class,
                            },
                        )
                    {
                        break 'outer;
                    }

                    // Branchless `::` + branchless 2-byte operator resolution across the
                    // 64-byte chunk; `AVX2_OP_RANGE` (bit 6) and `AVX2_OP_SHIFT` (bit 7)
                    // collapse `has_triple_cand` into 3 register-only ops.
                    let op_active = !boundary_op_cont;
                    let active_colon = colon_mask & op_active;
                    let colon_pairs = active_colon & (active_colon >> 1);
                    if (colon_pairs & (colon_pairs << 1)) != 0 {
                        break 'outer;
                    }

                    let s0_hi = _mm256_permute2x128_si256::<0x21>(op_second0, op_second1);
                    let s1_hi = _mm256_permute2x128_si256::<0x81>(op_second1, op_second1);
                    let op_second0_s1 = _mm256_alignr_epi8::<1>(s0_hi, op_second0);
                    let op_second1_s1 = _mm256_alignr_epi8::<1>(s1_hi, op_second1);

                    let op_cls0 = _mm256_and_si256(op_first0, op_second0_s1);
                    let op_cls1 = _mm256_and_si256(op_first1, op_second1_s1);

                    let pair_mask = ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(op_cls0, zero))
                        as u32) as u64)
                        | ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(op_cls1, zero)) as u32)
                            as u64)
                            << 32))
                        & op_active;

                    let op_or = _mm256_or_si256(op_cls0, op_cls1);
                    let has_triple_cand =
                        _mm256_movemask_epi8(_mm256_or_si256(op_or, _mm256_add_epi8(op_or, op_or)))
                            != 0;

                    let mm_continuations =
                        if !has_triple_cand && (pair_mask & (pair_mask << 1)) == 0 {
                            pair_mask << 1
                        } else if let Some(continuations) = operator_continuations_scalar_sparse(
                            chunk_pointer,
                            op_active,
                            pair_mask,
                            bytes,
                            chunk_start,
                        ) {
                            continuations
                        } else {
                            break 'outer;
                        };
                    let op_continuations = boundary_op_cont | (colon_pairs << 1) | mm_continuations;

                    let prev_ws = (previous_byte_class & CLS_WS) as u64;
                    let same_run = (ws_mask & ((ws_mask << 1) | prev_ws))
                        | (ident_mask & ((ident_mask << 1) | prev_ident));
                    let starts_mask = !(same_run | op_continuations);

                    // Continuation-gated filter for binary/octal radix prefixes (`0b`/`0B`/`0o`/`0O`):
                    // standalone `0` literals (`0,`, `0)`, `0 `, `0;`) have no following `ident_mask`
                    // byte, so `zero_with_cont != 0` fires on <0.5% of chunks with zero extra vectors.
                    let zero_mask = (_mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, v_zero_char)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, v_zero_char)) as u32
                            as u64)
                            << 32);
                    let zero_with_cont =
                        starts_mask & zero_mask & ((ident_mask >> 1) | (1u64 << 63));
                    if zero_with_cont != 0
                        && has_short_radix_prefix_avx2(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            zero_with_cont,
                        )
                        && crate::bitmask_index::has_split_radix_in_chunk(
                            source,
                            chunk_start,
                            starts_mask,
                        )
                    {
                        return true;
                    }

                    *out_pointer.add(chunk_index) = starts_mask;
                    token_count += starts_mask.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia_mask = starts_mask & !ws_mask;
                        *non_trivia_pointer.add(chunk_index) = non_trivia_mask;
                        non_trivia_count += non_trivia_mask.count_ones() as usize;
                    }
                    let last_class =
                        *ASCII_CLASS_256.get_unchecked(*chunk_pointer.add(63) as usize);
                    // Branchless update: when `starts_mask` bit 63 is 1, keep all bits of
                    // `last_class`; when 0 (continuation byte), keep only `WS | IDENT | FLOAT_ADJ`.
                    let cont_mask =
                        ((starts_mask as i64) >> 63) as u8 | (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ);
                    previous_byte_class = last_class & cont_mask;
                    chunk_index += 1;
                }
                if chunk_index >= full_chunks {
                    break 'outer;
                }
            }

            // Special loop: handles `//` line comments and `"..."` strings with hardware
            // `pclmulqdq` in the exact same AVX2 frame; jumps directly back to the clean
            // inner loop via `continue 'outer` on the next clean chunk.
            while chunk_index < full_chunks {
                let chunk_start = chunk_index * 64;
                let chunk_pointer = bytes_ptr.add(chunk_start);
                let v0 = _mm256_loadu_si256(chunk_pointer.cast::<__m256i>());
                let v1 = _mm256_loadu_si256(chunk_pointer.add(32).cast::<__m256i>());

                let eq64 = |target: __m256i| -> u64 {
                    let m0 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, target)) as u32 as u64;
                    let m1 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, target)) as u32 as u64;
                    m0 | (m1 << 32)
                };

                let nl_mask = eq64(_mm256_set1_epi8(b'\n' as i8));
                if prev_in_line_comment != 0 && nl_mask == 0 {
                    *out_pointer.add(chunk_index) = 0;
                    if WITH_NON_TRIVIA {
                        *non_trivia_pointer.add(chunk_index) = 0;
                    }
                    previous_byte_class = 0;
                    chunk_index += 1;
                    continue;
                }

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
                let complex_mask = (_mm256_movemask_epi8(k0) as u32 as u64)
                    | ((_mm256_movemask_epi8(k1) as u32 as u64) << 32);

                if complex_mask == 0 && (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                    continue 'outer;
                }
                if eq64(_mm256_set1_epi8(b'#' as i8)) != 0 {
                    break 'outer;
                }

                let quote_mask = eq64(_mm256_set1_epi8(b'"' as i8));
                let slash_mask = eq64(_mm256_set1_epi8(b'/' as i8));
                let invalid_mask = complex_mask & !(quote_mask | slash_mask);

                // Sub-path A: Pure `"..."` string chunk via hardware `pclmulqdq`.
                if slash_mask == 0 && (prev_in_line_comment | prev_slash) == 0 {
                    let bs_mask = eq64(_mm256_set1_epi8(b'\\' as i8));
                    let mut next_prev_escaped = prev_escaped;
                    let escaped = if (bs_mask | prev_escaped) != 0 {
                        find_escaped(bs_mask, &mut next_prev_escaped)
                    } else {
                        0
                    };
                    let unescaped_quotes = quote_mask & !escaped;
                    let in_string = prefix_xor_pclmul(unescaped_quotes) ^ prev_in_string;
                    let string_interior = in_string | unescaped_quotes;
                    let string_starts = unescaped_quotes & in_string;

                    if ((bs_mask & in_string) != 0)
                        || prev_escaped != 0
                        || ((bs_mask & !in_string & (quote_mask >> 1)) != 0)
                    {
                        break 'outer;
                    }
                    let nl_cr_mask = nl_mask | eq64(_mm256_set1_epi8(b'\r' as i8));
                    if (in_string & nl_cr_mask) != 0 {
                        break 'outer;
                    }
                    if (invalid_mask & !string_interior) != 0 {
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
                        previous_byte_class = 0;
                        *out_pointer.add(chunk_index) = string_starts;
                        token_count += string_starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = string_starts;
                            non_trivia_count += string_starts.count_ones() as usize;
                        }
                        chunk_index += 1;
                        continue;
                    }

                    let pos_c = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, zero)) as u32 as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, zero)) as u32 as u64) << 32);
                    let id_or_colon = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, v_two)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, v_two)) as u32 as u64)
                            << 32);
                    let colon_mask = (_mm256_movemask_epi8(_mm256_add_epi8(c0, c0)) as u32 as u64)
                        | ((_mm256_movemask_epi8(_mm256_add_epi8(c1, c1)) as u32 as u64) << 32);
                    let ws_raw = pos_c & !id_or_colon;
                    let id_raw = id_or_colon & !colon_mask;
                    let prev_id_raw = ((previous_byte_class & CLS_IDENT) >> 1) as u64;
                    if (string_starts & (((id_raw & active) << 1) | prev_id_raw)) != 0 {
                        break 'outer;
                    }
                    let ws = ws_raw & active;
                    let id = id_raw & active;
                    if (active & 1) != 0 {
                        let first_cls = *ASCII_CLASS_256.get_unchecked(*chunk_pointer as usize);
                        if ((previous_byte_class & CLS_MM) != 0
                            && (first_cls & (CLS_MM | CLS_IDENT)) != 0)
                            || (previous_byte_class & first_cls & CLS_COLON) != 0
                            || ((previous_byte_class & CLS_IDENT) != 0
                                && (first_cls & CLS_FLOAT_PUNCT) != 0)
                        {
                            break 'outer;
                        }
                    }
                    let prev_ws = (previous_byte_class & CLS_WS) as u64;
                    let ws_starts = ws & !((ws << 1) | prev_ws);
                    let id_starts = id & !((id << 1) | prev_id_raw);

                    let active_colon = colon_mask & active;
                    let colon_pairs = active_colon & (active_colon >> 1);
                    if (colon_pairs & (colon_pairs << 1)) != 0 {
                        break 'outer;
                    }
                    let p_hi0 = _mm256_and_si256(_mm256_srli_epi16::<4>(p0), nibble_mask);
                    let p_hi1 = _mm256_and_si256(_mm256_srli_epi16::<4>(p1), nibble_mask);
                    let idx0 = _mm256_add_epi8(lo0, _mm256_shuffle_epi8(op_offset_tbl, p_hi0));
                    let idx1 = _mm256_add_epi8(lo1, _mm256_shuffle_epi8(op_offset_tbl, p_hi1));
                    let op_first0 = _mm256_shuffle_epi8(op_first_tbl, idx0);
                    let op_first1 = _mm256_shuffle_epi8(op_first_tbl, idx1);
                    let op_second0 = _mm256_shuffle_epi8(op_second_tbl, idx0);
                    let op_second1 = _mm256_shuffle_epi8(op_second_tbl, idx1);
                    let s0_hi = _mm256_permute2x128_si256::<0x21>(op_second0, op_second1);
                    let s1_hi = _mm256_permute2x128_si256::<0x81>(op_second1, op_second1);
                    let op_cls0 =
                        _mm256_and_si256(op_first0, _mm256_alignr_epi8::<1>(s0_hi, op_second0));
                    let op_cls1 =
                        _mm256_and_si256(op_first1, _mm256_alignr_epi8::<1>(s1_hi, op_second1));
                    let active_pair = active & (active >> 1);
                    let pair_mask = ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(op_cls0, zero))
                        as u32) as u64)
                        | ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(op_cls1, zero)) as u32)
                            as u64)
                            << 32))
                        & active_pair;
                    let op_or = _mm256_or_si256(op_cls0, op_cls1);
                    let has_triple_cand =
                        _mm256_movemask_epi8(_mm256_or_si256(op_or, _mm256_add_epi8(op_or, op_or)))
                            != 0;
                    let mm_continuations =
                        if !has_triple_cand && (pair_mask & (pair_mask << 1)) == 0 {
                            pair_mask << 1
                        } else if let Some(continuations) = operator_continuations_scalar_sparse(
                            chunk_pointer,
                            active,
                            pair_mask,
                            bytes,
                            chunk_start,
                        ) {
                            continuations
                        } else {
                            break 'outer;
                        };
                    let continuations = (colon_pairs << 1) | mm_continuations;
                    let starts = ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                        | string_starts;

                    let fp_mask = ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first0)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first1)) as u32
                            as u64)
                            << 32))
                        & active;
                    let float_adj_mask = ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                        _mm256_and_si256(c0, float_adj_bits),
                        zero,
                    )) as u32) as u64)
                        | ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                            _mm256_and_si256(c1, float_adj_bits),
                            zero,
                        )) as u32) as u64)
                            << 32))
                        & active;
                    let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                    let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                    let prev_ident_active =
                        (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                    let float_cand = (fp_mask & ((float_adj_mask << 1) | prev_float_adj))
                        | (float_adj_mask & ((fp_mask << 1) | prev_float_punct))
                        | (fp_mask & (id << 1) & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                        | (fp_mask & prev_ident_active);
                    if float_cand != 0
                        && has_real_float_boundary_avx2(
                            v0,
                            v1,
                            FloatBoundaryChunk {
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active_mask: active,
                                ident_mask: id,
                                float_adj_mask,
                                float_punct_mask: fp_mask,
                                previous_byte_class,
                            },
                        )
                    {
                        break 'outer;
                    }

                    if (in_string as i64) < 0 && string_starts != 0 {
                        open_string_start =
                            chunk_start + (63 - string_starts.leading_zeros() as usize);
                    }
                    prev_in_string = ((in_string as i64) >> 63) as u64;
                    prev_escaped = next_prev_escaped;
                    previous_byte_class = if (active as i64) >= 0 {
                        0
                    } else {
                        let last_class =
                            *ASCII_CLASS_256.get_unchecked(*chunk_pointer.add(63) as usize);
                        let cont_mask =
                            ((starts as i64) >> 63) as u8 | (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ);
                        last_class & cont_mask
                    };
                    let zero_mask = (_mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, v_zero_char)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, v_zero_char)) as u32
                            as u64)
                            << 32);
                    let zero_with_cont = starts & active & zero_mask & ((id >> 1) | (1u64 << 63));
                    if zero_with_cont != 0
                        && has_short_radix_prefix_avx2(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            zero_with_cont,
                        )
                        && crate::bitmask_index::has_split_radix_in_chunk(
                            source,
                            chunk_start,
                            starts,
                        )
                    {
                        return true;
                    }

                    *out_pointer.add(chunk_index) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia_mask = starts & !ws;
                        *non_trivia_pointer.add(chunk_index) = non_trivia_mask;
                        non_trivia_count += non_trivia_mask.count_ones() as usize;
                    }
                    chunk_index += 1;
                    continue;
                }

                // Sub-path B: Pure `//` line-comment chunk (no `"` anywhere in chunk or carry).
                if quote_mask == 0 && prev_in_string == 0 {
                    let mut comment_mask = 0u64;
                    let mut comment_starts = 0u64;
                    let mut in_lc = prev_in_line_comment;
                    let mut p_slash = prev_slash;
                    let mut bit_pos = 0usize;
                    let mut unsupported = false;
                    while bit_pos < 64 {
                        if in_lc != 0 {
                            let nl_rem = nl_mask & (u64::MAX << bit_pos);
                            if nl_rem == 0 {
                                comment_mask |= u64::MAX << bit_pos;
                                break;
                            }
                            let nl_pos = nl_rem.trailing_zeros() as usize;
                            comment_mask |= ((1u64 << nl_pos) - 1) & (u64::MAX << bit_pos);
                            in_lc = 0;
                            bit_pos = nl_pos + 1;
                            continue;
                        }
                        if p_slash != 0 {
                            if ((slash_mask >> bit_pos) & 1) != 0 {
                                comment_mask |= 1u64 << bit_pos;
                                in_lc = u64::MAX;
                                p_slash = 0;
                                bit_pos += 1;
                                continue;
                            }
                            unsupported = true;
                            break;
                        }
                        let slash_rem = slash_mask & (u64::MAX << bit_pos);
                        if slash_rem == 0 {
                            break;
                        }
                        let s_pos = slash_rem.trailing_zeros() as usize;
                        if s_pos == 63 {
                            if (invalid_mask & !comment_mask) != 0 {
                                unsupported = true;
                                break;
                            }
                            if chunk_start + 64 < source_len
                                && *bytes_ptr.add(chunk_start + 64) == b'/'
                            {
                                comment_mask |= 1u64 << 63;
                                comment_starts |= 1u64 << 63;
                                p_slash = 1;
                                break;
                            }
                            unsupported = true;
                            break;
                        }
                        if ((slash_mask >> (s_pos + 1)) & 1) != 0 {
                            comment_starts |= 1u64 << s_pos;
                            comment_mask |= 3u64 << s_pos;
                            in_lc = u64::MAX;
                            bit_pos = s_pos + 2;
                        } else {
                            unsupported = true;
                            break;
                        }
                    }
                    if unsupported || (invalid_mask & !comment_mask) != 0 {
                        break 'outer;
                    }

                    let active = !comment_mask;
                    if active == 0 {
                        prev_in_line_comment = in_lc;
                        prev_slash = p_slash;
                        previous_byte_class = 0;
                        *out_pointer.add(chunk_index) = comment_starts;
                        token_count += comment_starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = 0;
                        }
                        chunk_index += 1;
                        continue;
                    }

                    let pos_c = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, zero)) as u32 as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, zero)) as u32 as u64) << 32);
                    let id_or_colon = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, v_two)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, v_two)) as u32 as u64)
                            << 32);
                    let ws = (pos_c & !id_or_colon) & active;

                    // Fast path for whitespace-only active bytes (e.g. `\n    // comment`,
                    // indented doc/comment blocks): zero operator, float, or radix work.
                    if ws == active {
                        let prev_ws = (previous_byte_class & CLS_WS) as u64;
                        let starts = (ws & !((ws << 1) | prev_ws)) | comment_starts;
                        prev_in_line_comment = in_lc;
                        prev_slash = p_slash;
                        previous_byte_class = if (active as i64) >= 0 { 0 } else { CLS_WS };
                        *out_pointer.add(chunk_index) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_pointer.add(chunk_index) = 0;
                        }
                        chunk_index += 1;
                        continue;
                    }

                    let colon_mask = (_mm256_movemask_epi8(_mm256_add_epi8(c0, c0)) as u32 as u64)
                        | ((_mm256_movemask_epi8(_mm256_add_epi8(c1, c1)) as u32 as u64) << 32);
                    let id = (id_or_colon & !colon_mask) & active;
                    if (active & 1) != 0 {
                        let first_cls = *ASCII_CLASS_256.get_unchecked(*chunk_pointer as usize);
                        if ((previous_byte_class & CLS_MM) != 0
                            && (first_cls & (CLS_MM | CLS_IDENT)) != 0)
                            || (previous_byte_class & first_cls & CLS_COLON) != 0
                            || ((previous_byte_class & CLS_IDENT) != 0
                                && (first_cls & CLS_FLOAT_PUNCT) != 0)
                        {
                            break 'outer;
                        }
                    }
                    let prev_ws = (previous_byte_class & CLS_WS) as u64;
                    let prev_id = ((previous_byte_class & CLS_IDENT) >> 1) as u64;
                    let ws_starts = ws & !((ws << 1) | prev_ws);
                    let id_starts = id & !((id << 1) | prev_id);

                    let active_colon = colon_mask & active;
                    let colon_pairs = active_colon & (active_colon >> 1);
                    if (colon_pairs & (colon_pairs << 1)) != 0 {
                        break 'outer;
                    }
                    let p_hi0 = _mm256_and_si256(_mm256_srli_epi16::<4>(p0), nibble_mask);
                    let p_hi1 = _mm256_and_si256(_mm256_srli_epi16::<4>(p1), nibble_mask);
                    let idx0 = _mm256_add_epi8(lo0, _mm256_shuffle_epi8(op_offset_tbl, p_hi0));
                    let idx1 = _mm256_add_epi8(lo1, _mm256_shuffle_epi8(op_offset_tbl, p_hi1));
                    let op_first0 = _mm256_shuffle_epi8(op_first_tbl, idx0);
                    let op_first1 = _mm256_shuffle_epi8(op_first_tbl, idx1);
                    let op_second0 = _mm256_shuffle_epi8(op_second_tbl, idx0);
                    let op_second1 = _mm256_shuffle_epi8(op_second_tbl, idx1);
                    let s0_hi = _mm256_permute2x128_si256::<0x21>(op_second0, op_second1);
                    let s1_hi = _mm256_permute2x128_si256::<0x81>(op_second1, op_second1);
                    let op_cls0 =
                        _mm256_and_si256(op_first0, _mm256_alignr_epi8::<1>(s0_hi, op_second0));
                    let op_cls1 =
                        _mm256_and_si256(op_first1, _mm256_alignr_epi8::<1>(s1_hi, op_second1));
                    let active_pair = active & (active >> 1);
                    let pair_mask = ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(op_cls0, zero))
                        as u32) as u64)
                        | ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(op_cls1, zero)) as u32)
                            as u64)
                            << 32))
                        & active_pair;
                    let op_or = _mm256_or_si256(op_cls0, op_cls1);
                    let has_triple_cand =
                        _mm256_movemask_epi8(_mm256_or_si256(op_or, _mm256_add_epi8(op_or, op_or)))
                            != 0;
                    let mm_continuations =
                        if !has_triple_cand && (pair_mask & (pair_mask << 1)) == 0 {
                            pair_mask << 1
                        } else if let Some(continuations) = operator_continuations_scalar_sparse(
                            chunk_pointer,
                            active,
                            pair_mask,
                            bytes,
                            chunk_start,
                        ) {
                            continuations
                        } else {
                            break 'outer;
                        };
                    let continuations = (colon_pairs << 1) | mm_continuations;
                    let starts = ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                        | comment_starts;

                    let fp_mask = ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first0)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first1)) as u32
                            as u64)
                            << 32))
                        & active;
                    let float_adj_mask = ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                        _mm256_and_si256(c0, float_adj_bits),
                        zero,
                    )) as u32) as u64)
                        | ((!(_mm256_movemask_epi8(_mm256_cmpeq_epi8(
                            _mm256_and_si256(c1, float_adj_bits),
                            zero,
                        )) as u32) as u64)
                            << 32))
                        & active;
                    let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                    let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                    let prev_ident_active =
                        (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                    let float_cand = (fp_mask & ((float_adj_mask << 1) | prev_float_adj))
                        | (float_adj_mask & ((fp_mask << 1) | prev_float_punct))
                        | (fp_mask & (id << 1) & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                        | (fp_mask & prev_ident_active);
                    if float_cand != 0
                        && has_real_float_boundary_avx2(
                            v0,
                            v1,
                            FloatBoundaryChunk {
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active_mask: active,
                                ident_mask: id,
                                float_adj_mask,
                                float_punct_mask: fp_mask,
                                previous_byte_class,
                            },
                        )
                    {
                        break 'outer;
                    }

                    prev_in_line_comment = in_lc;
                    prev_slash = p_slash;
                    previous_byte_class = if (active as i64) >= 0 {
                        0
                    } else {
                        let last_class =
                            *ASCII_CLASS_256.get_unchecked(*chunk_pointer.add(63) as usize);
                        let cont_mask =
                            ((starts as i64) >> 63) as u8 | (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ);
                        last_class & cont_mask
                    };
                    let zero_mask = (_mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, v_zero_char)) as u32
                        as u64)
                        | ((_mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, v_zero_char)) as u32
                            as u64)
                            << 32);
                    let zero_with_cont = starts & active & zero_mask & ((id >> 1) | (1u64 << 63));
                    if zero_with_cont != 0
                        && has_short_radix_prefix_avx2(
                            bytes_ptr,
                            source_len,
                            chunk_start,
                            zero_with_cont,
                        )
                        && crate::bitmask_index::has_split_radix_in_chunk(
                            source,
                            chunk_start,
                            starts,
                        )
                    {
                        return true;
                    }

                    *out_pointer.add(chunk_index) = starts;
                    token_count += starts.count_ones() as usize;
                    if WITH_NON_TRIVIA {
                        let non_trivia_mask = starts & !(ws | comment_starts);
                        *non_trivia_pointer.add(chunk_index) = non_trivia_mask;
                        non_trivia_count += non_trivia_mask.count_ones() as usize;
                    }
                    chunk_index += 1;
                    continue;
                }

                break 'outer;
            }
        }

        state.chunk_idx = chunk_index;
        state.token_count = token_count;
        state.non_trivia_count = non_trivia_count;
        state.previous_byte_class = previous_byte_class;
        state.prev_byte = if chunk_index > 0 {
            *bytes_ptr.add(chunk_index * 64 - 1)
        } else {
            0
        };
        state.prev_in_string = prev_in_string;
        state.prev_escaped = prev_escaped;
        state.open_string_start = open_string_start;
        state.prev_in_line_comment = prev_in_line_comment;
        state.prev_slash = prev_slash;
        false
    }
}
