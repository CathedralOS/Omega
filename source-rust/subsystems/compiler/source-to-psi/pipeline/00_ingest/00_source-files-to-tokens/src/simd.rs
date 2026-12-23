// Architecture-specific SIMD kernels (AArch64 NEON, x86-64 AVX2/SSSE3/SSE2, and scalar
// fallback) for 64-byte chunk classification, bitmask compaction, prefix-XOR string/comment
// scanning, and delimiter search.

/// Lean Stage-1-only 64-byte classification for [`crate::BitmaskTokenIndex`],
/// [`crate::SimdCompactOffsets`], and [`crate::lex_unit_reusing`], using strictly 1-uop
/// `vqtbl1q_u8` (4/cycle on Apple M4) and paired movemasks.
///
/// Bit `i` (`0..64`) corresponds to byte `chunk[i]`:
/// - `ws`: ASCII whitespace (`' '`, `'\t'`, `'\r'`, `'\n'`).
/// - `ident_cont`: ASCII identifier/number continuation (`'a'..='z'`, `'A'..='Z'`, `'0'..='9'`, `'_'`).
/// - `maybe_multi`: multi-byte or float-boundary punctuation excluding `:` (`&!%*+-.<=>|`), so
///   `|:` (190k occurrences) and `u32:` never trigger `mm_pair` or float checks.
/// - `colon`: ASCII `:` only (`::` is resolved branchlessly in 2 integer ops).
/// - `has_complex`: `true` iff any byte in the 64-byte chunk is `"`, `/`, `#`, or invalid.
/// - `has_digit`: `true` iff any byte in the 64-byte chunk is an ASCII decimal digit `'0'..='9'`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SolChunkMasks {
    pub ws: u64,
    pub ident_cont: u64,
    pub maybe_multi: u64,
    pub colon: u64,
    pub has_complex: bool,
    pub has_digit: bool,
}

/// 256-entry SIMD compaction shuffle LUT: for each 8-bit bitmask `m`,
/// `COMPACT_SHUFFLE_LUT.0[m][0..POPCNT_LUT[m]]` contains the ascending bit indices (`0..8`)
/// of all set bits in `m`, zero-padded to 8 bytes.
#[repr(align(64))]
pub(crate) struct CompactShuffleLut(pub [[u8; 8]; 256]);

pub(crate) static COMPACT_SHUFFLE_LUT: CompactShuffleLut = {
    let mut table = [[0u8; 8]; 256];
    let mut mask = 0usize;
    while mask < 256 {
        let mut out = 0usize;
        let mut bit = 0usize;
        while bit < 8 {
            if (mask & (1 << bit)) != 0 {
                table[mask][out] = bit as u8;
                out += 1;
            }
            bit += 1;
        }
        mask += 1;
    }
    CompactShuffleLut(table)
};

/// 256-entry popcount lookup table paired with [`COMPACT_SHUFFLE_LUT`].
#[cfg(any(test, all(target_arch = "aarch64", target_endian = "little")))]
pub(crate) static POPCNT_LUT: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut mask = 0usize;
    while mask < 256 {
        table[mask] = (mask as u8).count_ones() as u8;
        mask += 1;
    }
    table
};

// @Volatile: `LO_TABLE`, `HI_TABLE`, `LO2_TABLE`, `SOL_LO2_TABLE`, and `HI2_TABLE` must stay
// bit-for-bit identical to `scalar_impl::classify_chunk64` and `classify_chunk64_sol`
// (verified across all 256 byte values by `simd_chunk_classifier_matches_scalar_on_all_256_bytes`).
//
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
// Stage-1-only secondary nibble table folding `&` (0x26 -> bit 5) into `maybe_multi` (0xE0)
// while keeping `:` (0x3A) separate in `LO_TABLE` (`COLON_BITS = 0x40`) so `::` is resolved
// branchlessly and `|:` / `u32:` never trigger `maybe_multi` pair or float fixups.
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const SOL_LO2_TABLE: [u8; 16] = [
    0x04, 0x20, 0x00, 0x00, 0x01, 0x20, 0x20, 0x01, 0x01, 0x01, 0x20, 0x3a, 0xc9, 0x78, 0x78, 0x02,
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
const MAYBE_MULTI_BITS: u8 = 0xE0;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
const COLON_BITS: u8 = 0x40;

#[derive(Clone, Copy)]
#[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
pub(crate) struct FastSimdKinds {
    pub identifier: u8,
    pub dec_int_suffix: u8,
    pub arrow: u8,
    pub dot_dot: u8,
    pub less_equal: u8,
    pub comment_line: u8,
}

#[inline(always)]
pub(crate) fn next_boundary_offset_unchecked(
    masks_ptr: *const u64,
    mask_count: usize,
    start: usize,
    source_len: usize,
) -> usize {
    let mut chunk_idx = start >> 6;
    let bit = start & 63;
    // SAFETY: `start < source_len` implies `chunk_idx < mask_count`.
    let after = unsafe { (*masks_ptr.add(chunk_idx) >> bit) >> 1 };
    if after != 0 {
        return (chunk_idx << 6) + bit + 1 + after.trailing_zeros() as usize;
    }
    chunk_idx += 1;
    while chunk_idx < mask_count {
        // SAFETY: Loop guard `chunk_idx < mask_count`.
        let mask = unsafe { *masks_ptr.add(chunk_idx) };
        if mask != 0 {
            return ((chunk_idx << 6) + mask.trailing_zeros() as usize).min(source_len);
        }
        chunk_idx += 1;
    }
    source_len
}

/// Compacts only `non_trivia_masks` into `starts` (plus trailing `source_len` sentinel), writes
/// exact exclusive token ends into `ends`, and writes `fast_count` 1-byte `CompactTokenKind`
/// values into `kinds`, so trivia tokens are never compacted, classified, or emitted.
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compact_and_fill_non_trivia_with_ends(
    bytes: &[u8],
    starts_masks: &[u64],
    non_trivia_masks: &[u64],
    non_trivia_count: usize,
    starts: &mut Vec<u32>,
    ends: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    fast_kind_128: &[u8; 128],
    wide_fast_kind_128: &[u8; 128],
    first_prefix_mask_128: &[u8; 128],
    second_prefix_mask_128: &[u8; 128],
    fast_simd_kinds: FastSimdKinds,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if !bytes.starts_with(b"\xEF\xBB\xBF") {
        let _ = (
            fast_kind_128,
            wide_fast_kind_128,
            first_prefix_mask_128,
            second_prefix_mask_128,
            fast_simd_kinds,
        );
        // SAFETY: NEON is mandatory on AArch64.
        return unsafe {
            crate::simd_neon_pass2::compact_and_fill_non_trivia_with_ends_neon(
                bytes,
                starts_masks,
                non_trivia_masks,
                non_trivia_count,
                starts,
                ends,
                kinds,
                resolve_fast,
                resolve_special,
            )
        };
    }

    #[cfg(target_arch = "x86_64")]
    if !bytes.starts_with(b"\xEF\xBB\xBF")
        && std::is_x86_feature_detected!("avx512vbmi2")
        && std::is_x86_feature_detected!("avx512vbmi")
        && std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("avx512vl")
        && std::is_x86_feature_detected!("bmi2")
        && std::is_x86_feature_detected!("bmi1")
        && std::is_x86_feature_detected!("popcnt")
    {
        // SAFETY: AVX-512 VBMI2 + VBMI + BW + VL + BMI2 + BMI1 + POPCNT verified at runtime.
        return unsafe {
            x86_64_impl::compact_and_fill_non_trivia_avx512_vbmi2(
                bytes,
                starts_masks,
                non_trivia_masks,
                non_trivia_count,
                starts,
                ends,
                kinds,
                fast_kind_128,
                wide_fast_kind_128,
                first_prefix_mask_128,
                second_prefix_mask_128,
                fast_simd_kinds,
                resolve_fast,
                resolve_special,
            )
        };
    }

    let _ = (
        fast_kind_128,
        wide_fast_kind_128,
        first_prefix_mask_128,
        second_prefix_mask_128,
        fast_simd_kinds,
        resolve_fast,
        resolve_special,
    );
    compact_and_fill_non_trivia_with_ends_generic(
        bytes,
        starts_masks,
        non_trivia_masks,
        non_trivia_count,
        starts,
        ends,
        kinds,
    )
}

#[inline(always)]
pub(crate) fn compact_and_fill_non_trivia_with_ends_generic(
    bytes: &[u8],
    starts_masks: &[u64],
    non_trivia_masks: &[u64],
    non_trivia_count: usize,
    starts: &mut Vec<u32>,
    ends: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
) -> usize {
    starts.clear();
    compact_masks_into(non_trivia_masks, non_trivia_count, starts);
    let source_len = bytes.len();
    ends.clear();
    ends.reserve(non_trivia_count);
    let masks_ptr = starts_masks.as_ptr();
    let mask_count = starts_masks.len();
    for &start in starts.iter() {
        ends.push(
            next_boundary_offset_unchecked(masks_ptr, mask_count, start as usize, source_len)
                as u32,
        );
    }
    starts.push(source_len as u32);
    kinds.clear();
    kinds.reserve(non_trivia_count + 8);
    0
}

/// Compacts `starts_masks` into `starts` (plus the trailing `source_len` sentinel) and writes
/// `fast_count` 1-byte `CompactTokenKind` values directly into `kinds` without zero-filling first.
///
/// On x86-64 with AVX-512 VBMI2 + VBMI + BW + VL + BMI2, fuses `vpcompressd` offset compaction
/// directly into the L1-tiled 64-token `vpcompressb` + `vpermi2b` kind classifier so `starts`
/// stays L1d-hot when prefix/special fixups read spans and `starts_masks` is scanned only once.
/// On other SIMD tiers, runs `compact_masks_into` followed by the 4-wide zero-bounds-check word
/// classifier (with BMI2 `shlx` when available on x86-64).
#[inline(always)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compact_and_fill_kinds(
    bytes: &[u8],
    starts_masks: &[u64],
    token_count: usize,
    starts: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    fast_kind_with_special: &[u8; 256],
    fast_kind_128: &[u8; 128],
    wide_fast_kind_128: &[u8; 128],
    first_prefix_mask_128: &[u8; 128],
    second_prefix_mask_128: &[u8; 128],
    fast_simd_kinds: FastSimdKinds,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    #[cfg(target_arch = "x86_64")]
    if !bytes.starts_with(b"\xEF\xBB\xBF")
        && std::is_x86_feature_detected!("avx512vbmi2")
        && std::is_x86_feature_detected!("avx512vbmi")
        && std::is_x86_feature_detected!("avx512bw")
        && std::is_x86_feature_detected!("avx512vl")
        && std::is_x86_feature_detected!("bmi2")
        && std::is_x86_feature_detected!("bmi1")
        && std::is_x86_feature_detected!("popcnt")
    {
        // SAFETY: AVX-512 VBMI2 + VBMI + BW + VL + BMI2 verified at runtime.
        return unsafe {
            x86_64_impl::compact_and_fill_kinds_avx512_vbmi2(
                bytes,
                starts_masks,
                token_count,
                starts,
                kinds,
                fast_kind_128,
                wide_fast_kind_128,
                first_prefix_mask_128,
                second_prefix_mask_128,
                fast_simd_kinds,
                resolve_fast,
                resolve_special,
            )
        };
    }

    compact_masks_into(starts_masks, token_count, starts);
    starts.push(bytes.len() as u32);
    assert!(starts.len() > token_count);

    let _ = (
        fast_kind_128,
        wide_fast_kind_128,
        first_prefix_mask_128,
        second_prefix_mask_128,
        fast_simd_kinds,
    );

    #[cfg(target_arch = "x86_64")]
    {
        let _ = fast_kind_with_special;
        if std::is_x86_feature_detected!("avx2")
            && std::is_x86_feature_detected!("bmi1")
            && std::is_x86_feature_detected!("bmi2")
            && std::is_x86_feature_detected!("popcnt")
        {
            // SAFETY: AVX2, BMI1, BMI2, and POPCNT verified at runtime.
            return unsafe {
                crate::simd_avx2_pass2::fill_kinds_avx2(
                    bytes,
                    starts,
                    token_count,
                    kinds,
                    resolve_fast,
                    resolve_special,
                )
            };
        }
        x86_64_impl::unsupported_x86_simd("AVX2 + BMI1 + BMI2 + POPCNT");
    }

    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        let _ = fast_kind_with_special;
        // SAFETY: NEON is mandatory on little-endian AArch64 and `starts.len() > token_count`.
        unsafe {
            crate::simd_neon_pass2::fill_kinds_neon(
                bytes,
                starts,
                token_count,
                kinds,
                resolve_fast,
                resolve_special,
            )
        }
    }

    #[cfg(not(any(
        target_arch = "x86_64",
        all(target_arch = "aarch64", target_endian = "little")
    )))]
    {
        let _ = (
            bytes,
            starts,
            token_count,
            kinds,
            fast_kind_with_special,
            resolve_fast,
            resolve_special,
        );
        panic!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are disabled"
        );
    }
}

/// Lean Stage-1-only 64-byte classification for `BitmaskTokenIndex` and `SimdCompactOffsets`.
#[inline(always)]
pub(crate) fn classify_chunk64_sol(chunk: &[u8; 64]) -> SolChunkMasks {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64; `chunk` is guaranteed 64 bytes.
        unsafe { aarch64_impl::classify_chunk64_sol(chunk) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::classify_chunk64_sol(chunk)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
    }
}

/// Writes `mask` to `mask_storage[mask_index]` without zero-initializing `mask_storage` beforehand; caller must have
/// reserved at least `mask_index + 1` capacity and will call `set_len(total_chunks)` after all chunks
/// are written.
#[inline(always)]
pub(crate) fn write_reserved_mask_slot(mask_storage: &mut Vec<u64>, mask_index: usize, mask: u64) {
    debug_assert!(mask_index < mask_storage.capacity());
    // SAFETY: Caller reserved `chunk_count` capacity before the loop and writes every `0..chunk_count`
    // before calling `set_initialized_mask_count`.
    unsafe {
        *mask_storage.as_mut_ptr().add(mask_index) = mask;
    }
}

/// Finalizes the length of a `Vec<u64>` populated via [`write_reserved_mask_slot`].
#[inline(always)]
pub(crate) fn set_initialized_mask_count(mask_storage: &mut Vec<u64>, mask_count: usize) {
    debug_assert!(mask_count <= mask_storage.capacity());
    // SAFETY: Caller wrote all `0..mask_count` slots via `write_reserved_mask_slot`.
    unsafe {
        mask_storage.set_len(mask_count);
    }
}

/// Hardware carry-less prefix XOR (`clmul(mask, !0u64)`): bit `i` of the result is the parity
/// (XOR) of bits `0..=i` of `mask`.
///
/// Uses a single `pmull` (`vmull_p64`) instruction on AArch64 with `aes` (all Apple Silicon) and
/// `_mm_clmulepi64_si128` on x86-64 with `pclmulqdq`, with a 6-op branchless shift-XOR fallback.
#[cfg(any(test, all(target_arch = "aarch64", target_endian = "little")))]
#[inline(always)]
pub(crate) fn prefix_xor_u64(mask: u64) -> u64 {
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: `aes` target feature guarantees `pmull` (`vmull_p64`) support.
        unsafe { std::arch::aarch64::vmull_p64(mask, u64::MAX) as u64 }
    }
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    {
        // SAFETY: `pclmulqdq` target feature is enabled at compile time.
        unsafe {
            use std::arch::x86_64::{_mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_set_epi64x};
            let v = _mm_set_epi64x(0, mask as i64);
            let ones = _mm_set_epi64x(0, -1i64);
            _mm_cvtsi128_si64(_mm_clmulepi64_si128::<0x00>(v, ones)) as u64
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "x86_64", target_feature = "pclmulqdq")
    )))]
    {
        let mut x = mask;
        x ^= x << 1;
        x ^= x << 2;
        x ^= x << 4;
        x ^= x << 8;
        x ^= x << 16;
        x ^= x << 32;
        x
    }
}

/// Branchless `simdjson` escaped-character detector for a 64-byte chunk (~8 GPR ops, 0 branches).
///
/// Given `backslash_mask` (bitmask of `'\\'` bytes) and `escape_carry` (`0` or `1`, whether byte 63 of
/// the previous chunk was an unescaped `'\\'`), returns a 64-bit mask where bit `i` is `1` iff
/// byte `i` is escaped by an immediately preceding odd run of backslashes, and updates
/// `escape_carry` for the next chunk.
#[cfg(any(
    test,
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
#[inline(always)]
pub(crate) fn find_escaped(backslash_mask: u64, escape_carry: &mut u64) -> u64 {
    const EVEN_BITS: u64 = 0x5555_5555_5555_5555;
    let incoming_escape = *escape_carry;
    let backslashes_after_carry = backslash_mask & !incoming_escape;
    let follows_escape = (backslashes_after_carry << 1) | incoming_escape;
    let odd_run_starts = backslashes_after_carry & !EVEN_BITS & !follows_escape;
    let (escape_run_sum, outgoing_escape) = odd_run_starts.overflowing_add(backslashes_after_carry);
    let invert_mask = escape_run_sum << 1;
    let escaped = (EVEN_BITS ^ invert_mask) & follows_escape;
    *escape_carry = outgoing_escape as u64;
    escaped
}

// Wave 5 exact 128-byte ASCII class table for single-pass Stage-1 classification
// (`vqtbl4q_u8` on AArch64 NEON, `vpermi2b` on x86-64 AVX-512 VBMI, hoisted nibble LUTs on AVX2).
//
// Bit assignments (signed `i8` > 0 iff normal valid ASCII, < 0 iff `"`, `/`, `#`, == 0 iff invalid/non-ASCII):
//   0x01 (bit 0): ws           (' ', '\t', '\r', '\n')
//   0x02 (bit 1): ident_cont   ('a'..='z', 'A'..='Z', '0'..='9', '_')
//   0x04 (bit 2): colon        (':')
//   0x08 (bit 3): maybe_multi  ('&', '!', '%', '*', '+', '-', '.', '<', '=', '>', '|')
//   0x10 (bit 4): float_adj    ('0'..='9', '_') — combined with ident_cont -> 0x12
//   0x20 (bit 5): simple_punct ('$', '\'', '(', ')', ',', ';', '?', '@', '[', '\\', ']', '^', '{', '}', '~')
//   0x40 (bit 6): float_punct  ('.', '+', '-') — combined with maybe_multi -> 0x48 (0x40 >> 2 == 0x10!)
//   0x80 (bit 7): special      ('"', '/', '#')
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_WS: u8 = 0x01;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_IDENT: u8 = 0x02;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_COLON: u8 = 0x04;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_MM: u8 = 0x08;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_FLOAT_ADJ: u8 = 0x10;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_SIMPLE: u8 = 0x20;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_FLOAT_PUNCT: u8 = 0x40;
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const CLS_SPECIAL: u8 = 0x80;

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) const fn ascii_class_byte(byte: u8) -> u8 {
    match byte {
        b' ' | b'\t' | b'\r' | b'\n' => CLS_WS,
        b'0'..=b'9' | b'_' => CLS_IDENT | CLS_FLOAT_ADJ,
        b'a'..=b'z' | b'A'..=b'Z' => CLS_IDENT,
        b':' => CLS_COLON,
        b'.' | b'+' | b'-' => CLS_MM | CLS_FLOAT_PUNCT,
        b'&' | b'!' | b'%' | b'*' | b'<' | b'=' | b'>' | b'|' => CLS_MM,
        b'$' | b'\'' | b'(' | b')' | b',' | b';' | b'?' | b'@' | b'[' | b'\\' | b']' | b'^'
        | b'{' | b'}' | b'~' => CLS_SIMPLE,
        b'"' | b'/' | b'#' => CLS_SPECIAL,
        _ => 0,
    }
}

#[cfg(target_arch = "x86_64")]
#[repr(align(64))]
struct AlignedTable64([u8; 64]);

/// Cross-chunk carry state for the Wave 5 Stage-1 fast scanner (AArch64 NEON & x86-64 AVX-512/AVX2).
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct FastScanState {
    pub chunk_idx: usize,          // Next 64-byte chunk to scan.
    pub token_count: usize,        // Cumulative token starts emitted across `0..chunk_idx`.
    pub non_trivia_count: usize,   // Cumulative non-trivia token starts emitted when requested.
    pub previous_byte_class: u8, // `CLS_*` bitmask of byte `chunk_idx * 64 - 1`, or 0 after a suppressed/skipped span.
    pub prev_byte: u8,           // Raw byte at `chunk_idx * 64 - 1`, or 0 when no carry is active.
    pub prev_in_string: u64, // `0` or `u64::MAX` (all-ones mask) when an unclosed `"` crosses into `chunk_idx`.
    pub prev_escaped: u64, // `0` or `1` when byte `chunk_idx * 64 - 1` was an unescaped `\\` inside a string.
    pub open_string_start: usize, // Absolute byte offset of the opening `"` when `prev_in_string != 0`.
    pub prev_in_line_comment: u64, // `0` or `u64::MAX` when a `//` comment crosses into `chunk_idx`.
    pub prev_slash: u64, // `0` or `1` when byte `chunk_idx * 64 - 1` was an unresolved `/`.
}

#[cfg(target_arch = "x86_64")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum X86SimdTier {
    Avx512Vbmi,
    Avx2,
}

#[cfg(target_arch = "x86_64")]
#[inline(always)]
pub(crate) fn resolve_x86_simd_tier() -> X86SimdTier {
    x86_64_impl::resolve_simd_tier()
}

#[cfg(target_arch = "x86_64")]
#[inline(never)]
pub(crate) fn scan_run_x86_64(
    tier: X86SimdTier,
    source: &str,
    full_chunks: usize,
    starts_masks: &mut Vec<u64>,
    state: &mut FastScanState,
) -> bool {
    assert!(full_chunks * 64 <= source.len());
    assert!(full_chunks <= starts_masks.capacity());
    let out_ptr = starts_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= source.len()`, `starts_masks` has capacity for at least
    // `full_chunks` `u64`s, and `tier` was verified by `resolve_x86_simd_tier()`.
    unsafe {
        x86_64_impl::scan_run::<false>(
            tier,
            source,
            full_chunks,
            out_ptr,
            std::ptr::null_mut(),
            state,
        )
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(never)]
pub(crate) fn scan_run_x86_64_with_non_trivia(
    tier: X86SimdTier,
    source: &str,
    full_chunks: usize,
    starts_masks: &mut Vec<u64>,
    non_trivia_masks: &mut Vec<u64>,
    state: &mut FastScanState,
) -> bool {
    assert!(full_chunks * 64 <= source.len());
    assert!(full_chunks <= starts_masks.capacity());
    assert!(full_chunks <= non_trivia_masks.capacity());
    let out_ptr = starts_masks.as_mut_ptr();
    let non_trivia_ptr = non_trivia_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= source.len()`, both mask buffers have capacity for at least
    // `full_chunks` `u64`s, and `tier` was verified by `resolve_x86_simd_tier()`.
    unsafe {
        x86_64_impl::scan_run::<true>(tier, source, full_chunks, out_ptr, non_trivia_ptr, state)
    }
}

/// Runs the AArch64 Stage-1 clean-chunk loop starting at
/// `state.chunk_idx` until a clean run ends. Returns true when a radix literal needs rescanning.
#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
pub(crate) fn scan_fast_run_aarch64(
    source: &str,
    full_chunks: usize,
    starts_masks: &mut Vec<u64>,
    state: &mut FastScanState,
) -> bool {
    assert!(full_chunks * 64 <= source.len());
    assert!(full_chunks <= starts_masks.capacity());
    let out_ptr = starts_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= bytes.len()` and `starts_masks` has capacity for at least
    // `full_chunks` `u64`s.
    unsafe { aarch64_impl::scan_fast_run_aarch64(source, full_chunks, out_ptr, state) }
}

/// Runs the AArch64 Stage-1 loop emitting paired `starts_masks` and `non_trivia_masks`
/// (with whitespace and `//` comment starts cleared in NEON registers) starting at `state.chunk_idx`.
#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
pub(crate) fn scan_fast_run_aarch64_with_non_trivia(
    source: &str,
    full_chunks: usize,
    starts_masks: &mut Vec<u64>,
    non_trivia_masks: &mut Vec<u64>,
    state: &mut FastScanState,
) -> bool {
    assert!(full_chunks * 64 <= source.len());
    assert!(full_chunks <= starts_masks.capacity());
    assert!(full_chunks <= non_trivia_masks.capacity());
    let out_ptr = starts_masks.as_mut_ptr();
    let non_trivia_ptr = non_trivia_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= source.len()` and both mask buffers have capacity for at least
    // `full_chunks` `u64`s.
    unsafe {
        aarch64_impl::scan_fast_run_aarch64_with_non_trivia(
            source,
            full_chunks,
            out_ptr,
            non_trivia_ptr,
            state,
        )
    }
}

/// Runs the branchless `pmull` (`vmull_p64`) string & `//` line-comment AArch64 Stage-1 loop
/// starting at `state.chunk_idx`, returning as soon as it reaches a clean chunk or a rare cold
/// chunk (`/*`, `#`, mixed `"` + `/`, escapes inside strings, raw newlines, or invalid bytes).
/// Returns true when a radix literal needs rescanning.
#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
#[inline(never)]
pub(crate) fn scan_special_run_aarch64(
    source: &str,
    full_chunks: usize,
    starts_masks: &mut Vec<u64>,
    state: &mut FastScanState,
) -> bool {
    assert!(full_chunks * 64 <= source.len());
    assert!(full_chunks <= starts_masks.capacity());
    let out_ptr = starts_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= bytes.len()` and `starts_masks` has capacity for at least
    // `full_chunks` `u64`s.
    unsafe { aarch64_impl::scan_special_run_aarch64(source, full_chunks, out_ptr, state) }
}

/// Returns the 0-byte positions of binary and octal prefixes in a 64-byte window.
#[inline(always)]
pub(crate) fn short_radix_prefix_mask(bytes: &[u8; 65]) -> u64 {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64. All loads fit in the window.
        unsafe { aarch64_impl::short_radix_prefix_mask(bytes) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::short_radix_prefix_mask(bytes)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64",
    )))]
    {
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
    }
}

#[inline(always)]
pub(crate) fn is_short_radix_prefix(first: u8, second: u8) -> bool {
    first == b'0' && matches!(second | 0x20, b'b' | b'o')
}

/// Computes the 64-bit bitmask of complex bytes (`"`, `/`, `#`, or invalid bytes) in `chunk`.
/// Only called on chunks where `SolChunkMasks::has_complex` is `true`.
#[inline(always)]
pub(crate) fn complex_mask64(chunk: &[u8; 64]) -> u64 {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64; `chunk` is guaranteed 64 bytes.
        unsafe { aarch64_impl::complex_mask64(chunk) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::complex_mask64(chunk)
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
    }
}

/// Branchlessly compact all set bits across a slice of 64-byte chunk `masks` into `out` as `u32`
/// byte offsets, resolving CPU SIMD tier and hoisting vector constants once for the entire file.
#[inline]
pub(crate) fn compact_masks_into(masks: &[u64], token_count: usize, out: &mut Vec<u32>) {
    if token_count == 0 {
        return;
    }
    // Reserve `token_count + 17` so AVX-512 16-wide unconditional stores (`_mm512_storeu_si512`
    // after register `vpcompressd`) and a subsequent trailing sentinel push never overrun.
    out.reserve(token_count + 17);
    let base_len = out.len();
    // SAFETY: `out` has at least `token_count + 9` spare slots; `compact_masks_raw` writes
    // exactly `token_count` logical offsets (with at most 7 slack writes beyond the last token).
    unsafe {
        let ptr = out.as_mut_ptr().add(base_len);
        let written = compact_masks_raw(masks, 0, ptr);
        debug_assert_eq!(written, token_count);
        out.set_len(base_len + written);
    }
}

#[inline(always)]
unsafe fn compact_masks_raw(masks: &[u64], base_offset: u32, out: *mut u32) -> usize {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64 and caller reserved `token_count + 9` slots.
        unsafe { crate::simd_neon_pass2::compact_masks_raw_neon(masks, base_offset, out) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        // SAFETY: Caller reserved `token_count + 17` slots.
        unsafe { x86_64_impl::compact_masks_raw(masks, base_offset, out) }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    {
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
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
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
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
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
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
        compile_error!(
            "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
        )
    }
}

#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod aarch64_impl {
    use super::{
        CLS_COLON, CLS_FLOAT_ADJ, CLS_IDENT, CLS_MM, CLS_WS, COLON_BITS, DIGIT_BITS, FastScanState,
        HI_TABLE, HI2_TABLE, IDENT_CONT_BITS, LO_TABLE, MAYBE_MULTI_BITS, SOL_LO2_TABLE,
        SolChunkMasks, WS_BITS, ascii_class_byte, find_escaped, prefix_xor_u64,
    };
    use std::arch::aarch64::{
        uint8x16_t, uint8x16x2_t, vandq_u8, vbslq_u8, vceqq_u8, vdupq_n_u8, vextq_u8,
        vgetq_lane_u8, vgetq_lane_u64, vld1q_u8, vmaxvq_u8, vminq_u8, vminvq_u8, vmulq_u8,
        vorrq_u8, vpaddq_u8, vqtbl1q_u8, vqtbx2q_u8, vreinterpretq_u64_u8, vshrq_n_u8, vsriq_n_u8,
        vsubq_u8, vtstq_u8,
    };

    const BIT_MASK: [u8; 16] = [
        0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40,
        0x80,
    ];

    #[inline(always)]
    pub(super) unsafe fn short_radix_prefix_mask(bytes: &[u8; 65]) -> u64 {
        unsafe {
            let ptr = bytes.as_ptr();
            let zero = vdupq_n_u8(b'0');
            let case = vdupq_n_u8(0x20);
            let binary = vdupq_n_u8(b'b');
            let octal = vdupq_n_u8(b'o');
            let pair = |offset| {
                let first = vld1q_u8(ptr.add(offset));
                let next = vorrq_u8(vld1q_u8(ptr.add(offset + 1)), case);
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
    unsafe fn movemask16(p: uint8x16_t, bit_mask: uint8x16_t) -> u16 {
        unsafe {
            let t = vandq_u8(p, bit_mask);
            let sum = vpaddq_u8(t, t);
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
        v: uint8x16_t,
        t00: uint8x16_t,
        t20: uint8x16x2_t,
        t40: uint8x16x2_t,
        t60: uint8x16x2_t,
        v20: uint8x16_t,
    ) -> uint8x16_t {
        unsafe {
            let c = vqtbl1q_u8(t00, v);
            let s1 = vsubq_u8(v, v20);
            let c = vqtbx2q_u8(c, t20, s1);
            let s2 = vsubq_u8(s1, v20);
            let c = vqtbx2q_u8(c, t40, s2);
            let s3 = vsubq_u8(s2, v20);
            vqtbx2q_u8(c, t60, s3)
        }
    }

    #[inline(always)]
    unsafe fn or_lanes_u64(v: uint8x16_t) -> u64 {
        unsafe {
            let u = vreinterpretq_u64_u8(v);
            vgetq_lane_u64::<0>(u) | vgetq_lane_u64::<1>(u)
        }
    }

    #[inline(always)]
    unsafe fn resolve_pairs_greedy_inline(
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        mut rem: u64,
        active: u64,
    ) -> Option<u64> {
        unsafe {
            let mut op_cont = 0u64;
            while rem != 0 {
                let pos = rem.trailing_zeros() as usize;
                let abs_pos = chunk_start + pos;
                let pair = std::ptr::read_unaligned(bytes_ptr.add(abs_pos - 1).cast::<u16>())
                    .to_le_bytes();
                let matched = *OP_FIRST_256.get_unchecked(pair[0] as usize)
                    & *OP_SECOND_256.get_unchecked(pair[1] as usize);
                if matched != 0 {
                    if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                        let next_abs = abs_pos + 1;
                        let third_active = pos >= 63 || ((active >> (pos + 1)) & 1) != 0;
                        let has_third = if third_active && next_abs < source_len {
                            let third_byte = *bytes_ptr.add(next_abs);
                            let third_cls = *OP_SECOND_256.get_unchecked(third_byte as usize);
                            ((matched & OP_RANGE) != 0 && (third_cls & OP_EQUAL) != 0)
                                || ((matched & OP_SHIFT) != 0 && (third_cls & OP_POLICY) != 0)
                        } else {
                            false
                        };
                        if has_third {
                            if pos == 63 {
                                return None;
                            }
                            op_cont |= 3u64 << pos;
                            rem &= !(7u64 << pos);
                            continue;
                        }
                    }
                    op_cont |= 1u64 << pos;
                    rem &= !(3u64 << pos);
                } else {
                    rem &= rem - 1;
                }
            }
            Some(op_cont)
        }
    }

    #[inline(always)]
    unsafe fn swar_has_triple_op_64(
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        has_range: bool,
        has_shift: bool,
    ) -> bool {
        unsafe {
            let ptr = bytes_ptr.add(chunk_start);
            if has_range {
                let mut w_idx = 0usize;
                while w_idx < 8 {
                    let word = std::ptr::read_unaligned(ptr.add(w_idx * 8).cast::<u64>());
                    let x = word ^ 0x3D3D_3D3D_3D3D_3D3Du64;
                    let mut eq =
                        x.wrapping_sub(0x0101_0101_0101_0101u64) & !x & 0x8080_8080_8080_8080u64;
                    while eq != 0 {
                        let lane = (eq.trailing_zeros() >> 3) as usize;
                        eq &= eq - 1;
                        let abs_pos = chunk_start + w_idx * 8 + lane;
                        if abs_pos >= 2
                            && *bytes_ptr.add(abs_pos - 1) == b'.'
                            && *bytes_ptr.add(abs_pos - 2) == b'.'
                        {
                            return true;
                        }
                    }
                    w_idx += 1;
                }
                if *ptr.add(63) == b'.'
                    && *ptr.add(62) == b'.'
                    && chunk_start + 64 < source_len
                    && *bytes_ptr.add(chunk_start + 64) == b'='
                {
                    return true;
                }
            }
            if has_shift {
                let mut pos = 0usize;
                while pos < 64 {
                    if *ptr.add(pos) == b'<' {
                        let abs_pos = chunk_start + pos;
                        if abs_pos > 0 && *bytes_ptr.add(abs_pos - 1) == b'<' {
                            let next_abs = abs_pos + 1;
                            if next_abs < source_len
                                && matches!(*bytes_ptr.add(next_abs), b'%' | b'!' | b'|')
                            {
                                return true;
                            }
                        }
                    }
                    pos += 1;
                }
            }
            false
        }
    }

    #[inline(always)]
    unsafe fn chunk_has_real_float_boundary_gpr(
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        prev_c_b: u8,
        prev_f_b: u8,
        active: u64,
    ) -> bool {
        unsafe {
            let ptr = bytes_ptr.add(chunk_start);
            let mut prev_was_dig_us = (prev_c_b & NEON_DIGIT_US) != 0;
            let mut prev_was_exp = (prev_c_b & NEON_EXP) != 0;
            let mut prev_was_dot = (prev_f_b & OP_RANGE) != 0;
            let mut pos = 0usize;
            while pos < 64 {
                if ((active >> pos) & 1) == 0 {
                    prev_was_dig_us = false;
                    prev_was_exp = false;
                    prev_was_dot = false;
                    pos += 1;
                    continue;
                }
                let curr = *ptr.add(pos);
                let abs_pos = chunk_start + pos;
                if curr == b'.' {
                    if prev_was_dig_us {
                        let next = if abs_pos + 1 < source_len {
                            *bytes_ptr.add(abs_pos + 1)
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
                        let prev2 = *bytes_ptr.add(abs_pos - 2);
                        if prev2.is_ascii_digit() || prev2 == b'_' || prev2 == b'.' {
                            return true;
                        }
                    }
                    prev_was_dig_us = false;
                    prev_was_exp = false;
                    prev_was_dot = false;
                } else {
                    if prev_was_dot && curr.is_ascii_digit() {
                        let prev2_dot = abs_pos >= 2 && *bytes_ptr.add(abs_pos - 2) == b'.';
                        let prev3_dot =
                            prev2_dot && abs_pos >= 3 && *bytes_ptr.add(abs_pos - 3) == b'.';
                        if !prev2_dot || prev3_dot {
                            return true;
                        }
                    }
                    prev_was_dig_us = curr.is_ascii_digit() || curr == b'_';
                    prev_was_exp = (curr | 0x20) == b'e';
                    prev_was_dot = false;
                }
                pos += 1;
            }
            false
        }
    }

    #[inline(always)]
    unsafe fn canonical_prev_class(
        bytes_ptr: *const u8,
        chunk_idx: usize,
        prev_neon_class: u8,
    ) -> u8 {
        unsafe {
            if chunk_idx == 0 || prev_neon_class == 0 {
                return 0;
            }
            let prev_byte = *bytes_ptr.add(chunk_idx * 64 - 1);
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
        bytes_ptr: *const u8,
        source_len: usize,
        full_chunks: usize,
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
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
            let mut chunk_idx = state.chunk_idx;
            let mut token_count = state.token_count;
            let mut non_trivia_count = state.non_trivia_count;

            let mut prev_in_string = state.prev_in_string;
            let mut prev_escaped = state.prev_escaped;
            let mut open_string_start = state.open_string_start;
            let mut prev_in_line_comment = state.prev_in_line_comment;
            let mut prev_slash = state.prev_slash;

            let mut exit = NeonLeafExit::Done;

            'outer: while chunk_idx < full_chunks {
                if (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                    while chunk_idx < full_chunks {
                        let chunk_start = chunk_idx * 64;
                        let ptr = bytes_ptr.add(chunk_start);

                        // Half 0 (bytes 0..32)
                        let v0 = vld1q_u8(ptr);
                        let v1 = vld1q_u8(ptr.add(16));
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
                        let v2 = vld1q_u8(ptr.add(32));
                        let v3 = vld1q_u8(ptr.add(48));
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
                                        bytes_ptr,
                                        source_len,
                                        chunk_start,
                                        (rare_flags & 0x4040_4040_4040_4040) != 0,
                                        (rare_flags & 0x8080_8080_8080_8080) != 0,
                                    );
                                if need_full_resolve {
                                    let mut pair_mask = 0u64;
                                    let first_b = *ptr as usize;
                                    if prev_f_b != 0
                                        && (prev_f_b & *OP_SECOND_256.get_unchecked(first_b)) != 0
                                    {
                                        pair_mask |= 1u64;
                                    }
                                    let mut prev_op_f = *OP_FIRST_256.get_unchecked(first_b);
                                    let mut pos = 1usize;
                                    while pos < 64 {
                                        let byte = *ptr.add(pos) as usize;
                                        if (prev_op_f & *OP_SECOND_256.get_unchecked(byte)) != 0 {
                                            pair_mask |= 1u64 << pos;
                                        }
                                        prev_op_f = *OP_FIRST_256.get_unchecked(byte);
                                        pos += 1;
                                    }
                                    let Some(resolved_cont) = resolve_pairs_greedy_inline(
                                        bytes_ptr,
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
                                && chunk_idx > 0
                            {
                                let first_lower = *ptr | 0x20;
                                if first_lower == b'b' || first_lower == b'o' {
                                    let prev_starts = *out_ptr.add(chunk_idx - 1);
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
                                    bytes_ptr,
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
                                    let pos = rem_starts.trailing_zeros() as usize;
                                    rem_starts &= rem_starts - 1;
                                    if *ptr.add(pos) == b'0' {
                                        let second = *ptr.add(pos + 1) | 0x20;
                                        if second == b'b' || second == b'o' {
                                            has_bo = true;
                                            break;
                                        }
                                    }
                                }
                                if has_bo {
                                    let last_class =
                                        *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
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

                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia = starts & !ws_mask;
                            *non_trivia_ptr.add(chunk_idx) = non_trivia;
                            non_trivia_count += non_trivia.count_ones() as usize;
                        }
                        prev_c = next_prev_c;
                        prev_f = next_prev_f;
                        chunk_idx += 1;
                    }
                    if chunk_idx >= full_chunks {
                        break 'outer;
                    }
                }

                // Sibling special loop inside the exact same register frame.
                let v_nl = vdupq_n_u8(b'\n');
                let v_quote = vdupq_n_u8(b'"');
                let v_slash = vdupq_n_u8(b'/');
                let v_hash = vdupq_n_u8(b'#');

                while chunk_idx < full_chunks {
                    let chunk_start = chunk_idx * 64;
                    let ptr = bytes_ptr.add(chunk_start);
                    let v0 = vld1q_u8(ptr);
                    let v1 = vld1q_u8(ptr.add(16));
                    let v2 = vld1q_u8(ptr.add(32));
                    let v3 = vld1q_u8(ptr.add(48));

                    if prev_in_line_comment != 0 {
                        let nl_any = vorrq_u8(
                            vorrq_u8(vceqq_u8(v0, v_nl), vceqq_u8(v1, v_nl)),
                            vorrq_u8(vceqq_u8(v2, v_nl), vceqq_u8(v3, v_nl)),
                        );
                        if vmaxvq_u8(nl_any) == 0 {
                            *out_ptr.add(chunk_idx) = 0;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            prev_c = zero;
                            prev_f = zero;
                            chunk_idx += 1;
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

                    if (prev_cls_b & NEON_ZERO) != 0 && chunk_idx > 0 {
                        let first_lower = *ptr | 0x20;
                        if first_lower == b'b' || first_lower == b'o' {
                            let prev_starts = *out_ptr.add(chunk_idx - 1);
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
                            *out_ptr.add(chunk_idx) = string_starts;
                            token_count += string_starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = string_starts;
                                non_trivia_count += string_starts.count_ones() as usize;
                            }
                            chunk_idx += 1;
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
                                    && matches!(*ptr, b'.' | b'+' | b'-'))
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
                                bytes_ptr,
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

                        let starts = ((ws_starts | id_starts | !(ws | id)) & active & !op_cont)
                            | string_starts;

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
                        if ((op_raw
                            & ((dig_us << 1) | (dig_us >> 1) | p_dig | (exp_m << 1) | p_exp))
                            != 0
                            || ((prev_f_b & OP_RANGE) != 0 && (dig_us & 1) != 0))
                            && chunk_has_real_float_boundary_gpr(
                                bytes_ptr,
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
                                let pos = z_starts.trailing_zeros() as usize;
                                z_starts &= z_starts - 1;
                                let next_abs = chunk_start + pos + 1;
                                if next_abs < source_len {
                                    let second = *bytes_ptr.add(next_abs) | 0x20;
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
                            let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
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
                            prev_f = vdupq_n_u8(*OP_FIRST_256.get_unchecked(*ptr.add(63) as usize));
                        } else {
                            prev_c = vandq_u8(c3, veb);
                            prev_f = zero;
                        }
                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia = starts & !ws;
                            *non_trivia_ptr.add(chunk_idx) = non_trivia;
                            non_trivia_count += non_trivia.count_ones() as usize;
                        }
                        chunk_idx += 1;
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
                                *bytes_ptr.add(chunk_start),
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
                                if slash_offset < 63
                                    && ((slash_mask >> (slash_offset + 1)) & 1) != 0
                                {
                                    comment_starts |= 1u64 << slash_offset;
                                    let after_nl = nl_mask & (u64::MAX << (slash_offset + 1));
                                    if after_nl == 0 {
                                        in_comment |= u64::MAX << slash_offset;
                                        in_lc = u64::MAX;
                                        break;
                                    } else {
                                        let end = after_nl.trailing_zeros() as usize;
                                        in_comment |=
                                            ((1u64 << end) - 1) & (u64::MAX << slash_offset);
                                        rem_slash &= u64::MAX << end;
                                    }
                                } else if slash_offset == 63 {
                                    if WITH_NON_TRIVIA
                                        && (chunk_start + 64 >= source_len
                                            || *bytes_ptr.add(chunk_start + 64) != b'/')
                                    {
                                        bail = true;
                                        break;
                                    }
                                    comment_starts |= 1u64 << 63;
                                    in_comment |= 1u64 << 63;
                                    next_prev_slash = 1;
                                    break;
                                } else {
                                    let next_b = *bytes_ptr.add(chunk_start + slash_offset + 1);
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
                            *out_ptr.add(chunk_idx) = comment_starts;
                            token_count += comment_starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            chunk_idx += 1;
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
                            *out_ptr.add(chunk_idx) = starts;
                            token_count += starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            chunk_idx += 1;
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
                                    && matches!(*ptr, b'.' | b'+' | b'-'))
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
                                bytes_ptr,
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

                        let starts = ((ws_starts | id_starts | !(ws | id)) & active & !op_cont)
                            | comment_starts;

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
                        if ((op_raw
                            & ((dig_us << 1) | (dig_us >> 1) | p_dig | (exp_m << 1) | p_exp))
                            != 0
                            || ((prev_f_b & OP_RANGE) != 0 && (dig_us & 1) != 0))
                            && chunk_has_real_float_boundary_gpr(
                                bytes_ptr,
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
                                let pos = z_starts.trailing_zeros() as usize;
                                z_starts &= z_starts - 1;
                                let next_abs = chunk_start + pos + 1;
                                if next_abs < source_len {
                                    let second = *bytes_ptr.add(next_abs) | 0x20;
                                    if second == b'b' || second == b'o' {
                                        has_bo = true;
                                        break;
                                    }
                                }
                            }
                        }
                        if has_bo {
                            let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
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
                            prev_f = vdupq_n_u8(*OP_FIRST_256.get_unchecked(*ptr.add(63) as usize));
                        } else {
                            prev_c = vandq_u8(c3, veb);
                            prev_f = zero;
                        }
                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia = starts & !ws & !comment_starts;
                            *non_trivia_ptr.add(chunk_idx) = non_trivia;
                            non_trivia_count += non_trivia.count_ones() as usize;
                        }
                        chunk_idx += 1;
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
                && chunk_idx == full_chunks
                && chunk_idx > 0
                && chunk_idx * 64 < source_len
                && (prev_raw & NEON_ZERO) != 0
            {
                let tail_lower = *bytes_ptr.add(chunk_idx * 64) | 0x20;
                if tail_lower == b'b' || tail_lower == b'o' {
                    let prev_starts = *out_ptr.add(chunk_idx - 1);
                    if (prev_starts as i64) < 0 {
                        exit = NeonLeafExit::CheckRadixPrev {
                            prev_chunk_start: (chunk_idx - 1) * 64,
                            prev_starts,
                        };
                    }
                }
            }

            state.chunk_idx = chunk_idx;
            state.token_count = token_count;
            state.non_trivia_count = non_trivia_count;
            state.previous_byte_class = canonical_prev_class(bytes_ptr, chunk_idx, prev_raw);
            state.prev_byte = if chunk_idx > 0 {
                *bytes_ptr.add(chunk_idx * 64 - 1)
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
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
        state: &mut FastScanState,
    ) -> bool {
        unsafe {
            let bytes = source.as_bytes();
            let bytes_ptr = bytes.as_ptr();
            let source_len = bytes.len();
            loop {
                match scan_run_neon_leaf::<WITH_NON_TRIVIA>(
                    bytes_ptr,
                    source_len,
                    full_chunks,
                    out_ptr,
                    non_trivia_ptr,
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
                        if crate::bitmask_index::has_split_radix_in_chunk(
                            source,
                            chunk_start,
                            starts,
                        ) {
                            return true;
                        }
                        *out_ptr.add(state.chunk_idx) = starts;
                        state.token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            *non_trivia_ptr.add(state.chunk_idx) = non_trivia;
                            state.non_trivia_count += non_trivia.count_ones() as usize;
                        }
                        state.previous_byte_class = next_previous_byte_class;
                        state.prev_byte = *bytes_ptr.add(chunk_start + 63);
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
        out_ptr: *mut u64,
        state: &mut FastScanState,
    ) -> bool {
        unsafe {
            scan_run_neon_driver::<false>(source, full_chunks, out_ptr, std::ptr::null_mut(), state)
        }
    }

    #[inline(never)]
    pub(super) unsafe fn scan_fast_run_aarch64_with_non_trivia(
        source: &str,
        full_chunks: usize,
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
        state: &mut FastScanState,
    ) -> bool {
        unsafe { scan_run_neon_driver::<true>(source, full_chunks, out_ptr, non_trivia_ptr, state) }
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
        _mm256_shuffle_epi8, _mm256_slli_epi16, _mm256_srli_epi16, _mm512_add_epi32,
        _mm512_and_si512, _mm512_cmpeq_epi8_mask, _mm512_cmplt_epu8_mask, _mm512_loadu_si512,
        _mm512_mask_blend_epi8, _mm512_mask_mov_epi8, _mm512_maskz_compress_epi8,
        _mm512_maskz_compress_epi32, _mm512_maskz_permutex2var_epi8, _mm512_movepi8_mask,
        _mm512_or_si512, _mm512_permutex2var_epi8, _mm512_set_epi32, _mm512_set1_epi8,
        _mm512_set1_epi32, _mm512_setzero_si512, _mm512_storeu_si512, _mm512_sub_epi8,
        _mm512_test_epi8_mask, _pext_u64,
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
        let mut idx = 0usize;
        while idx < 128 {
            let code = compact_class_byte(idx as u8);
            if idx < 64 {
                lower[idx] = code;
            } else {
                upper[idx - 64] = code;
            }
            idx += 1;
        }
        (lower, upper)
    }

    const fn repeat16x4(row: [u8; 16]) -> [u8; 64] {
        let mut out = [0u8; 64];
        let mut lane = 0usize;
        while lane < 4 {
            let mut col = 0usize;
            while col < 16 {
                out[lane * 16 + col] = row[col];
                col += 1;
            }
            lane += 1;
        }
        out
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
        let mut idx = 0usize;
        while idx < 256 {
            table[idx] = ascii_class_byte(idx as u8);
            idx += 1;
        }
        table
    }

    static ASCII_CLASS_256: [u8; 256] = build_ascii_class_256();

    const fn build_op_second_256() -> [u8; 256] {
        let mut table = [0u8; 256];
        let mut idx = 0usize;
        while idx < 256 {
            table[idx] = op_second_byte(idx as u8);
            idx += 1;
        }
        table
    }

    static OP_SECOND_256: [u8; 256] = build_op_second_256();

    const fn build_op_first_256() -> [u8; 256] {
        let mut table = [0u8; 256];
        let mut idx = 0usize;
        while idx < 256 {
            table[idx] = op_first_byte(idx as u8);
            idx += 1;
        }
        table
    }

    static OP_FIRST_256: [u8; 256] = build_op_first_256();

    #[cold]
    #[inline(never)]
    pub(super) fn unsupported_x86_simd(required: &str) -> ! {
        panic!(
            "source-lexer requires x86-64 {required} SIMD (silent scalar fallback is forbidden)"
        );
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
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
        state: &mut FastScanState,
    ) -> bool {
        match tier {
            super::X86SimdTier::Avx512Vbmi => {
                // SAFETY: `Avx512Vbmi` verified by `resolve_simd_tier()`.
                unsafe {
                    scan_run_avx512::<WITH_NON_TRIVIA>(
                        source,
                        full_chunks,
                        out_ptr,
                        non_trivia_ptr,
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
                        out_ptr,
                        non_trivia_ptr,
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
        bytes_ptr: *const u8,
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
                let next = *bytes_ptr.add(abs + 1) | 0x20;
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
        bytes_ptr: *const u8,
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
                let first = *bytes_ptr.add(abs);
                let second = *bytes_ptr.add(abs + 1);
                let third = *bytes_ptr.add(abs + 2);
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

    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
    #[inline]
    unsafe fn operator_continuations_compact_avx512(
        code: __m512i,
        active_mask: u64,
        bytes: &[u8],
        chunk_start: usize,
        op_first_64: __m512i,
        op_second_64: __m512i,
        zero: __m512i,
        op_triple_vec: __m512i,
    ) -> Option<u64> {
        unsafe {
            let first = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code);
            let second = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code);
            let second_next_128 = std::arch::x86_64::_mm512_alignr_epi64::<2>(zero, second);
            let second_shift_1 =
                std::arch::x86_64::_mm512_alignr_epi8::<1>(second_next_128, second);
            let classes = _mm512_and_si512(first, second_shift_1);
            let active_pair = active_mask & (active_mask >> 1);
            let pair_mask = _mm512_test_epi8_mask(classes, classes) & active_pair;
            let triple_candidates = _mm512_test_epi8_mask(classes, op_triple_vec) & active_pair;
            if (triple_candidates | (pair_mask & (pair_mask << 1))) == 0 {
                Some(pair_mask << 1)
            } else {
                resolve_triple_op_scalar(
                    bytes.as_ptr(),
                    bytes.len(),
                    chunk_start,
                    pair_mask,
                    triple_candidates,
                    0,
                )
            }
        }
    }

    /// Exact float-boundary check operating on already-loaded `chunk_bytes` and compact masks.
    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
    #[inline]
    unsafe fn has_real_float_boundary_avx512_compact(
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        active_mask: u64,
        chunk_bytes: __m512i,
        ident_mask: u64,
        float_adj_mask: u64,
        float_punct_mask: u64,
        previous_byte_class: u8,
    ) -> bool {
        unsafe {
            let zero = _mm512_setzero_si512();
            let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
            let prev_float_punct = ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
            let dot_mask =
                _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'.' as i8)) & active_mask;
            let prev_dot = u64::from(
                prev_float_punct != 0 && chunk_start > 0 && *bytes_ptr.add(chunk_start - 1) == b'.',
            );
            if (dot_mask | prev_dot) != 0 {
                let digit_mask = float_adj_mask
                    & !_mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'_' as i8));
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
                    let after_dot_non_float = (dot_mask >> 1)
                        | next_is_dot
                        | (ident_start_mask >> 1)
                        | next_is_ident_start;
                    let trailing_dot_float =
                        dot_mask & ((float_adj_mask << 1) | prev_float_adj) & !after_dot_non_float;
                    if (leading_dot_float | trailing_dot_float) != 0 {
                        return true;
                    }
                }
            }
            if float_punct_mask != 0 && (float_adj_mask | prev_float_adj) != 0 {
                let sign_mask = _mm512_cmpeq_epi8_mask(
                    _mm512_and_si512(
                        _mm512_sub_epi8(chunk_bytes, _mm512_set1_epi8(b'+' as i8)),
                        _mm512_set1_epi8(0xFDu8 as i8),
                    ),
                    zero,
                ) & active_mask;
                if sign_mask != 0 {
                    let exp_mask = _mm512_cmpeq_epi8_mask(
                        _mm512_or_si512(chunk_bytes, _mm512_set1_epi8(0x20)),
                        _mm512_set1_epi8(b'e' as i8),
                    ) & active_mask;
                    let prev_exp = u64::from(
                        chunk_start > 0 && (*bytes_ptr.add(chunk_start - 1) | 0x20) == b'e',
                    );
                    if (sign_mask & ((exp_mask << 1) | prev_exp)) != 0 {
                        return true;
                    }
                }
            }
            false
        }
    }

    /// Cold exact float-boundary check (per `literals/numbers.rs`):
    /// Returns `true` only if this 64-byte chunk genuinely has a float/exponent boundary
    /// (`.5`, `1.`, `1.5`, `...`, or `e+`/`e-`) that needs the scalar bridge; returns `false`
    /// for false positives like `0..64`, `v0.field`, `i+1`, `n-1`, `-1u64`.
    #[cold]
    #[inline(never)]
    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
    unsafe fn has_real_float_boundary_avx512_cold(
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        active_mask: u64,
        float_adj_mask: u64,
        float_punct_mask: u64,
        previous_byte_class: u8,
    ) -> bool {
        unsafe {
            let chunk_bytes = _mm512_loadu_si512(bytes_ptr.add(chunk_start).cast());
            let non_ascii_mask = _mm512_movepi8_mask(chunk_bytes);
            let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
            let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
            let code = _mm512_maskz_permutex2var_epi8(!non_ascii_mask, cls_lo, chunk_bytes, cls_hi);
            let ident_mask =
                std::arch::x86_64::_mm512_cmplt_epi8_mask(code, _mm512_set1_epi8(COMPACT_WS as i8))
                    & active_mask;
            has_real_float_boundary_avx512_compact(
                bytes_ptr,
                source_len,
                chunk_start,
                active_mask,
                chunk_bytes,
                ident_mask,
                float_adj_mask,
                float_punct_mask,
                previous_byte_class,
            )
        }
    }

    #[derive(Clone, Copy)]
    enum CleanExit {
        Special,
        Bail,
        CheckFloat,
        CheckTriple,
        CheckRadix,
    }

    /// Software-pipelined, call-free, in-frame Zen 4 AVX-512 VBMI clean-chunk loop:
    /// Overlaps chunk `cidx + 1`'s load + single `vpermt2b` + dual `vpshufb` behind chunk `cidx`'s
    /// mask/store/popcnt work, derives cross-chunk `boundary_op_cont` directly from `os_next`
    /// (`pm >> 63`) with zero `OP_FIRST_256`/`OP_SECOND_256`/`ASCII_CLASS_256` loads inside the
    /// hot loop, and performs zero throwaway work on special/edge transitions.
    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
    #[inline]
    unsafe fn scan_clean_run_avx512<const WITH_NON_TRIVIA: bool>(
        bytes_ptr: *const u8,
        full_chunks: usize,
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
        chunk_idx: &mut usize,
        token_count: &mut usize,
        non_trivia_count: &mut usize,
        previous_byte_class: &mut u8,
    ) -> CleanExit {
        unsafe {
            let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
            let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
            let op_first_64 = _mm512_loadu_si512(COMPACT_OP_FIRST_64.0.as_ptr().cast());
            let op_second_64 = _mm512_loadu_si512(COMPACT_OP_SECOND_64.0.as_ptr().cast());

            let zero = _mm512_setzero_si512();
            let fa_vec = _mm512_set1_epi8(COMPACT_FA as i8);
            let ws_vec = _mm512_set1_epi8(COMPACT_WS as i8);
            let four_vec = _mm512_set1_epi8(4);
            let op_triple_vec = _mm512_set1_epi8((OP_RANGE | OP_SHIFT) as i8);
            let zero_char_vec = _mm512_set1_epi8(b'0' as i8);
            let case_bit_vec = _mm512_set1_epi8(0x20);
            let b_char_vec = _mm512_set1_epi8(b'b' as i8);
            let o_char_vec = _mm512_set1_epi8(b'o' as i8);

            let mut cidx = *chunk_idx;
            let mut tcnt = *token_count;
            let mut ncnt = *non_trivia_count;
            let mut prev_cls = *previous_byte_class;
            if cidx >= full_chunks {
                return CleanExit::Special;
            }

            // Prologue: classify chunk `cidx` and resolve entry `boundary_op_cont` ONCE.
            let mut ptr = bytes_ptr.add(cidx * 64);
            let mut b = _mm512_loadu_si512(ptr.cast());
            let na0 = _mm512_movepi8_mask(b);
            let mut code = _mm512_maskz_permutex2var_epi8(!na0, cls_lo, b, cls_hi);
            if _mm512_cmpeq_epi8_mask(code, zero) != 0 {
                return CleanExit::Special;
            }
            let mut boundary_op_cont = 0u64;
            if (prev_cls & (CLS_MM | CLS_COLON)) != 0 {
                let first_byte = *ptr;
                let first_cls = *ASCII_CLASS_256.get_unchecked(first_byte as usize);
                if (first_cls & (CLS_MM | CLS_COLON)) != 0 {
                    let matched = *OP_FIRST_256
                        .get_unchecked(*bytes_ptr.add(cidx * 64 - 1) as usize)
                        & *OP_SECOND_256.get_unchecked(first_byte as usize);
                    if matched != 0 {
                        if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                            return CleanExit::Bail;
                        }
                        boundary_op_cont = 1u64;
                    }
                }
            }
            let mut of = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code);
            let mut os = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code);
            let mut prev_ws = (prev_cls & CLS_WS) as u64;
            let mut prev_id = ((prev_cls & CLS_IDENT) >> 1) as u64;
            let mut prev_fa = ((prev_cls & CLS_FLOAT_ADJ) >> 4) as u64;
            let mut prev_fp = ((prev_cls & CLS_FLOAT_PUNCT) >> 6) as u64;
            let restore_exit_prev_cls = |ptr: *const u8,
                                         cidx: usize,
                                         entry_cidx: usize,
                                         entry_prev_cls: u8,
                                         boundary_op_cont: u64|
             -> u8 {
                if cidx <= entry_cidx {
                    entry_prev_cls
                } else {
                    let cls = *ASCII_CLASS_256.get_unchecked(*ptr.sub(1) as usize);
                    if boundary_op_cont != 0 {
                        // Cross-chunk operator starts at `ptr[-1]`; keep `CLS_MM | CLS_COLON`
                        // so `resolve_clean_edge_avx512` re-derives `boundary_op_cont == 1`.
                        cls
                    } else {
                        // No cross-chunk operator starts at `ptr[-1]`; clear `CLS_MM | CLS_COLON`
                        // so a completed pair ending at `ptr[-1]` cannot spuriously pair with `ptr[0]`.
                        cls & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                    }
                }
            };
            let entry_cidx = cidx;
            let entry_prev_cls = prev_cls;
            let mut exit = CleanExit::Special;

            // Software-pipelined body: overlap loading + classifying `cidx + 1` with finishing `cidx`.
            // Keep `fa/ws/id/fp/mc` + `float_cand` ahead of `oc/pm/tc` so `code_cur` executes with
            // zero stall while `b_next -> vpermt2b -> vpshufb` stays in flight.
            while cidx + 1 < full_chunks {
                let next_ptr = ptr.add(64);
                let b_next = _mm512_loadu_si512(next_ptr.cast());
                let na_next = _mm512_movepi8_mask(b_next);
                let code_next = _mm512_maskz_permutex2var_epi8(!na_next, cls_lo, b_next, cls_hi);
                let next_special = _mm512_cmpeq_epi8_mask(code_next, zero) != 0;
                let of_next = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code_next);
                let os_next = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code_next);

                let fa = _mm512_cmpeq_epi8_mask(code, fa_vec);
                let ws = _mm512_cmpeq_epi8_mask(code, ws_vec);
                let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
                let fp = _mm512_cmplt_epu8_mask(code, four_vec);
                let mc = !_mm512_movepi8_mask(code);

                let float_cand = (fp & ((fa << 1) | prev_fa))
                    | (fa & ((fp << 1) | prev_fp))
                    | (fp & (id << 1) & ((fa << 2) | (prev_fa << 1)))
                    | (fp & prev_id);
                if float_cand != 0 {
                    let dot_mask = _mm512_cmpeq_epi8_mask(code, _mm512_set1_epi8(3));
                    let sign_mask = fp & !dot_mask;
                    let mut real_float = false;
                    if dot_mask != 0 {
                        if (dot_mask & (1u64 << 63)) != 0
                            || (prev_fp != 0 && ((dot_mask | fa) & 1) != 0)
                        {
                            real_float = true;
                        } else {
                            let digit_mask =
                                fa & !_mm512_cmpeq_epi8_mask(b, _mm512_set1_epi8(b'_' as i8));
                            let ident_start_mask = id & !digit_mask;
                            let adjacent_dots = dot_mask & (dot_mask << 1);
                            let triple_dots = adjacent_dots & (dot_mask << 2);
                            let leading_dot_float = (dot_mask & !adjacent_dots) & (digit_mask >> 1);
                            let after_dot_non_float = (dot_mask >> 1) | (ident_start_mask >> 1);
                            let trailing_dot_float =
                                dot_mask & ((fa << 1) | prev_fa) & !after_dot_non_float;
                            if (triple_dots | leading_dot_float | trailing_dot_float) != 0 {
                                real_float = true;
                            }
                        }
                    }
                    if !real_float && sign_mask != 0 {
                        if prev_id != 0 && (sign_mask & 1) != 0 {
                            real_float = true;
                        } else {
                            let exp_mask = _mm512_cmpeq_epi8_mask(
                                _mm512_or_si512(b, case_bit_vec),
                                _mm512_set1_epi8(b'e' as i8),
                            );
                            if (sign_mask & (exp_mask << 1)) != 0 {
                                real_float = true;
                            }
                        }
                    }
                    if real_float {
                        *chunk_idx = cidx;
                        *token_count = tcnt;
                        *non_trivia_count = ncnt;
                        *previous_byte_class = restore_exit_prev_cls(
                            ptr,
                            cidx,
                            entry_cidx,
                            entry_prev_cls,
                            boundary_op_cont,
                        );
                        return CleanExit::CheckFloat;
                    }
                }

                // Exact cross-chunk operator shift using already-loaded `os_next`!
                // When `next_special`, special bytes have `os_next == 0`, so `oc[63] == 0`.
                let os_hi = std::arch::x86_64::_mm512_alignr_epi64::<2>(os_next, os);
                let os_s1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(os_hi, os);
                let oc = _mm512_and_si512(of, os_s1);
                let op_active = !boundary_op_cont;
                let pm = _mm512_test_epi8_mask(oc, oc) & op_active;
                let tc = _mm512_test_epi8_mask(oc, op_triple_vec) & op_active;
                if (tc | (pm & (pm << 1))) != 0 {
                    let third_is_triple_end =
                        _mm512_test_epi8_mask(os, _mm512_set1_epi8((OP_POLICY | OP_EQUAL) as i8));
                    let maybe_triple = tc & ((third_is_triple_end >> 2) | (3u64 << 62));
                    if (maybe_triple | (pm & (pm << 1))) != 0 {
                        *chunk_idx = cidx;
                        *token_count = tcnt;
                        *non_trivia_count = ncnt;
                        *previous_byte_class = restore_exit_prev_cls(
                            ptr,
                            cidx,
                            entry_cidx,
                            entry_prev_cls,
                            boundary_op_cont,
                        );
                        return CleanExit::CheckTriple;
                    }
                }

                let op_cont = (pm << 1) | boundary_op_cont;
                let same_run = (ws & ((ws << 1) | prev_ws)) | (id & ((id << 1) | prev_id));
                let starts_mask = !(same_run | op_cont);

                // `0b`/`0B`/`0o`/`0O` always has a following `CLS_IDENT` byte, so gating with
                // `(id >> 1) | (1 << 63)` skips ~99% of standalone `0` literals (`0,`, `0)`, `0;`).
                if fa != 0 {
                    let zero_starts = starts_mask
                        & _mm512_cmpeq_epi8_mask(b, zero_char_vec)
                        & ((id >> 1) | (1u64 << 63));
                    if zero_starts != 0 {
                        let lower = _mm512_or_si512(b, case_bit_vec);
                        let bo = _mm512_cmpeq_epi8_mask(lower, b_char_vec)
                            | _mm512_cmpeq_epi8_mask(lower, o_char_vec);
                        if (zero_starts & ((bo >> 1) | (1u64 << 63))) != 0 {
                            *chunk_idx = cidx;
                            *token_count = tcnt;
                            *non_trivia_count = ncnt;
                            *previous_byte_class = restore_exit_prev_cls(
                                ptr,
                                cidx,
                                entry_cidx,
                                entry_prev_cls,
                                boundary_op_cont,
                            );
                            return CleanExit::CheckRadix;
                        }
                    }
                }

                *out_ptr.add(cidx) = starts_mask;
                tcnt += starts_mask.count_ones() as usize;
                if WITH_NON_TRIVIA {
                    let nt = starts_mask & !ws;
                    *non_trivia_ptr.add(cidx) = nt;
                    ncnt += nt.count_ones() as usize;
                }
                cidx += 1;
                if next_special {
                    let cont_cls = ((ws >> 63) as u8)
                        | (((id >> 62) as u8) & CLS_IDENT)
                        | (((fa >> 59) as u8) & CLS_FLOAT_ADJ);
                    prev_cls = if ((starts_mask & mc) as i64) < 0 {
                        *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize)
                    } else {
                        cont_cls
                    };
                    *chunk_idx = cidx;
                    *token_count = tcnt;
                    *non_trivia_count = ncnt;
                    *previous_byte_class = prev_cls;
                    return CleanExit::Special;
                }

                prev_ws = ws >> 63;
                prev_id = id >> 63;
                prev_fa = fa >> 63;
                prev_fp = fp >> 63;
                boundary_op_cont = pm >> 63;
                ptr = next_ptr;
                b = b_next;
                code = code_next;
                of = of_next;
                os = os_next;
            }

            // Final chunk (`cidx == full_chunks - 1`): no `next` chunk to load.
            let fa = _mm512_cmpeq_epi8_mask(code, fa_vec);
            let ws = _mm512_cmpeq_epi8_mask(code, ws_vec);
            let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
            let fp = _mm512_cmplt_epu8_mask(code, four_vec);
            let mc = !_mm512_movepi8_mask(code);
            let float_cand = (fp & ((fa << 1) | prev_fa))
                | (fa & ((fp << 1) | prev_fp))
                | (fp & (id << 1) & ((fa << 2) | (prev_fa << 1)))
                | (fp & prev_id);
            prev_cls =
                restore_exit_prev_cls(ptr, cidx, entry_cidx, entry_prev_cls, boundary_op_cont);
            if float_cand != 0 {
                exit = CleanExit::CheckFloat;
            } else {
                let os_hi = std::arch::x86_64::_mm512_alignr_epi64::<2>(zero, os);
                let os_s1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(os_hi, os);
                let oc = _mm512_and_si512(of, os_s1);
                let op_active = !boundary_op_cont;
                let pm = _mm512_test_epi8_mask(oc, oc) & op_active;
                let tc = _mm512_test_epi8_mask(oc, op_triple_vec) & op_active;
                if (tc | (pm & (pm << 1))) != 0 {
                    exit = CleanExit::CheckTriple;
                } else {
                    let op_cont = (pm << 1) | boundary_op_cont;
                    let same_run = (ws & ((ws << 1) | prev_ws)) | (id & ((id << 1) | prev_id));
                    let starts_mask = !(same_run | op_cont);
                    let mut radix_exit = false;
                    if fa != 0 {
                        let zero_starts = starts_mask & _mm512_cmpeq_epi8_mask(b, zero_char_vec);
                        if zero_starts != 0 {
                            let lower = _mm512_or_si512(b, case_bit_vec);
                            let bo = _mm512_cmpeq_epi8_mask(lower, b_char_vec)
                                | _mm512_cmpeq_epi8_mask(lower, o_char_vec);
                            if (zero_starts & ((bo >> 1) | (1u64 << 63))) != 0 {
                                exit = CleanExit::CheckRadix;
                                radix_exit = true;
                            }
                        }
                    }
                    if !radix_exit {
                        *out_ptr.add(cidx) = starts_mask;
                        tcnt += starts_mask.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let nt = starts_mask & !ws;
                            *non_trivia_ptr.add(cidx) = nt;
                            ncnt += nt.count_ones() as usize;
                        }
                        let cont_cls = ((ws >> 63) as u8)
                            | (((id >> 62) as u8) & CLS_IDENT)
                            | (((fa >> 59) as u8) & CLS_FLOAT_ADJ);
                        prev_cls = if ((starts_mask & mc) as i64) < 0 {
                            *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize)
                        } else {
                            cont_cls
                        };
                        cidx += 1;
                    }
                }
            }

            *chunk_idx = cidx;
            *token_count = tcnt;
            *non_trivia_count = ncnt;
            *previous_byte_class = prev_cls;
            exit
        }
    }

    /// Resolves one clean 64-byte chunk that flagged `CheckFloat`, `CheckTriple`, or `CheckRadix`
    /// outside the call-free hot loop (single classification, no redundant `has_real_float_boundary` load).
    /// Returns `Ok(true)` to continue scanning, `Ok(false)` to bail to the scalar masked bridge,
    /// or `Err(())` on a split radix literal.
    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,bmi1,popcnt")]
    #[inline(never)]
    unsafe fn resolve_clean_edge_avx512<const WITH_NON_TRIVIA: bool>(
        source: &str,
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_idx: usize,
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
        token_count: &mut usize,
        non_trivia_count: &mut usize,
        previous_byte_class: &mut u8,
    ) -> Result<bool, ()> {
        unsafe {
            let chunk_start = chunk_idx * 64;
            let ptr = bytes_ptr.add(chunk_start);
            let b = _mm512_loadu_si512(ptr.cast());
            let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
            let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
            let na = _mm512_movepi8_mask(b);
            let code = _mm512_maskz_permutex2var_epi8(!na, cls_lo, b, cls_hi);
            let zero = _mm512_setzero_si512();
            let ws_vec = _mm512_set1_epi8(COMPACT_WS as i8);
            let fa = _mm512_cmpeq_epi8_mask(code, _mm512_set1_epi8(COMPACT_FA as i8));
            let ws = _mm512_cmpeq_epi8_mask(code, ws_vec);
            let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
            let fp = _mm512_cmplt_epu8_mask(code, _mm512_set1_epi8(4));
            let mc = !_mm512_movepi8_mask(code);
            let z = _mm512_cmpeq_epi8_mask(b, _mm512_set1_epi8(b'0' as i8));

            let prev_cls = *previous_byte_class;
            let mut boundary_op_cont = 0u64;
            if (prev_cls & (CLS_MM | CLS_COLON)) != 0 && (mc & 1) != 0 {
                let first_byte = *ptr;
                let prev_byte = *bytes_ptr.add(chunk_start - 1);
                let matched = *OP_FIRST_256.get_unchecked(prev_byte as usize)
                    & *OP_SECOND_256.get_unchecked(first_byte as usize);
                if matched != 0 {
                    if (matched & (OP_RANGE | OP_SHIFT)) != 0 {
                        return Ok(false);
                    }
                    boundary_op_cont = 1u64;
                }
            }

            let prev_ws = (prev_cls & CLS_WS) as u64;
            let prev_id = ((prev_cls & CLS_IDENT) >> 1) as u64;
            let prev_fa = ((prev_cls & CLS_FLOAT_ADJ) >> 4) as u64;
            let prev_fp = ((prev_cls & CLS_FLOAT_PUNCT) >> 6) as u64;
            let float_cand = (fp & ((fa << 1) | prev_fa))
                | (fa & ((fp << 1) | prev_fp))
                | (fp & (id << 1) & ((fa << 2) | (prev_fa << 1)))
                | (fp & prev_id);
            if float_cand != 0
                && has_real_float_boundary_avx512_compact(
                    bytes_ptr,
                    source_len,
                    chunk_start,
                    u64::MAX,
                    b,
                    id,
                    fa,
                    fp,
                    prev_cls,
                )
            {
                return Ok(false);
            }

            let op_first_64 = _mm512_loadu_si512(COMPACT_OP_FIRST_64.0.as_ptr().cast());
            let op_second_64 = _mm512_loadu_si512(COMPACT_OP_SECOND_64.0.as_ptr().cast());
            let of = std::arch::x86_64::_mm512_shuffle_epi8(op_first_64, code);
            let os = std::arch::x86_64::_mm512_shuffle_epi8(op_second_64, code);
            let os_hi = std::arch::x86_64::_mm512_alignr_epi64::<2>(zero, os);
            let os_s1 = std::arch::x86_64::_mm512_alignr_epi8::<1>(os_hi, os);
            let oc = _mm512_and_si512(of, os_s1);
            let op_active = !boundary_op_cont;
            let pair_mask = _mm512_test_epi8_mask(oc, oc) & op_active;
            let triple_candidates =
                _mm512_test_epi8_mask(oc, _mm512_set1_epi8((OP_RANGE | OP_SHIFT) as i8))
                    & op_active;
            let op_continuations = if (triple_candidates | (pair_mask & (pair_mask << 1))) == 0 {
                (pair_mask << 1) | boundary_op_cont
            } else {
                let Some(cont) = resolve_triple_op_scalar(
                    bytes_ptr,
                    source_len,
                    chunk_start,
                    pair_mask,
                    triple_candidates,
                    boundary_op_cont,
                ) else {
                    return Ok(false);
                };
                cont
            };

            let same_run = (ws & ((ws << 1) | prev_ws)) | (id & ((id << 1) | prev_id));
            let starts_mask = !(same_run | op_continuations);
            let zero_starts = starts_mask & z;
            if zero_starts != 0
                && has_short_radix_prefix_scalar(bytes_ptr, source_len, chunk_start, zero_starts)
                && crate::bitmask_index::has_split_radix_in_chunk(source, chunk_start, starts_mask)
            {
                return Err(());
            }

            *out_ptr.add(chunk_idx) = starts_mask;
            *token_count += starts_mask.count_ones() as usize;
            if WITH_NON_TRIVIA {
                let nt = starts_mask & !ws;
                *non_trivia_ptr.add(chunk_idx) = nt;
                *non_trivia_count += nt.count_ones() as usize;
            }
            let cont_cls = ((ws >> 63) as u8)
                | (((id >> 62) as u8) & CLS_IDENT)
                | (((fa >> 59) as u8) & CLS_FLOAT_ADJ);
            *previous_byte_class = if ((starts_mask & mc) as i64) < 0 {
                *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize)
            } else {
                cont_cls
            };
            Ok(true)
        }
    }

    /// Zen 4 / Ice Lake+ AVX-512 VBMI Stage-1 scanner.
    /// Unified single-`vpermt2b` + dual-`vpshufb` compact classification shared across clean,
    /// edge, `"..."` string (`pclmulqdq`), and `//` line-comment loops in one frame.
    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,pclmulqdq,bmi2,bmi1,popcnt")]
    unsafe fn scan_run_avx512<const WITH_NON_TRIVIA: bool>(
        source: &str,
        full_chunks: usize,
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
        state: &mut FastScanState,
    ) -> bool {
        unsafe {
            let bytes = source.as_bytes();
            let bytes_ptr = bytes.as_ptr();
            let source_len = bytes.len();

            let cls_lo = _mm512_loadu_si512(COMPACT_CLASS_LO.0.as_ptr().cast());
            let cls_hi = _mm512_loadu_si512(COMPACT_CLASS_HI.0.as_ptr().cast());
            let op_first_64 = _mm512_loadu_si512(COMPACT_OP_FIRST_64.0.as_ptr().cast());
            let op_second_64 = _mm512_loadu_si512(COMPACT_OP_SECOND_64.0.as_ptr().cast());

            let zero = _mm512_setzero_si512();
            let fa_vec = _mm512_set1_epi8(COMPACT_FA as i8);
            let ws_vec = _mm512_set1_epi8(COMPACT_WS as i8);
            let four_vec = _mm512_set1_epi8(4);
            let op_triple_vec = _mm512_set1_epi8((OP_RANGE | OP_SHIFT) as i8);
            let zero_char_vec = _mm512_set1_epi8(b'0' as i8);

            let mut chunk_idx = state.chunk_idx;
            let mut token_count = state.token_count;
            let mut non_trivia_count = state.non_trivia_count;
            let mut previous_byte_class = state.previous_byte_class;
            let mut prev_in_string = state.prev_in_string;
            let mut prev_escaped = state.prev_escaped;
            let mut open_string_start = state.open_string_start;
            let mut prev_in_line_comment = state.prev_in_line_comment;
            let mut prev_slash = state.prev_slash;

            'outer: while chunk_idx < full_chunks {
                if (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                    loop {
                        let exit = scan_clean_run_avx512::<WITH_NON_TRIVIA>(
                            bytes_ptr,
                            full_chunks,
                            out_ptr,
                            non_trivia_ptr,
                            &mut chunk_idx,
                            &mut token_count,
                            &mut non_trivia_count,
                            &mut previous_byte_class,
                        );
                        if chunk_idx >= full_chunks {
                            break 'outer;
                        }
                        match exit {
                            CleanExit::Special => break,
                            CleanExit::Bail => break 'outer,
                            CleanExit::CheckFloat
                            | CleanExit::CheckTriple
                            | CleanExit::CheckRadix => {
                                match resolve_clean_edge_avx512::<WITH_NON_TRIVIA>(
                                    source,
                                    bytes_ptr,
                                    source_len,
                                    chunk_idx,
                                    out_ptr,
                                    non_trivia_ptr,
                                    &mut token_count,
                                    &mut non_trivia_count,
                                    &mut previous_byte_class,
                                ) {
                                    Ok(true) => {
                                        chunk_idx += 1;
                                        if chunk_idx >= full_chunks {
                                            break 'outer;
                                        }
                                    }
                                    Ok(false) => break 'outer,
                                    Err(()) => return true,
                                }
                            }
                        }
                    }
                }

                // Special loop: handles `//` line comments and `"..."` strings with hardware
                // `pclmulqdq` in the exact same AVX-512 frame; jumps directly back to the clean
                // inner loop via `continue 'outer` on the next clean chunk.
                while chunk_idx < full_chunks {
                    let chunk_start = chunk_idx * 64;
                    let ptr = bytes_ptr.add(chunk_start);
                    let chunk_bytes = _mm512_loadu_si512(ptr.cast());
                    let nl_mask =
                        _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'\n' as i8));

                    if prev_in_line_comment != 0 && nl_mask == 0 {
                        *out_ptr.add(chunk_idx) = 0;
                        if WITH_NON_TRIVIA {
                            *non_trivia_ptr.add(chunk_idx) = 0;
                        }
                        previous_byte_class = 0;
                        chunk_idx += 1;
                        continue;
                    }

                    let non_ascii_mask = _mm512_movepi8_mask(chunk_bytes);
                    let code = _mm512_maskz_permutex2var_epi8(
                        !non_ascii_mask,
                        cls_lo,
                        chunk_bytes,
                        cls_hi,
                    );

                    if _mm512_cmpeq_epi8_mask(code, zero) == 0
                        && (prev_in_string | prev_in_line_comment | prev_slash) == 0
                    {
                        continue 'outer;
                    }

                    if _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'#' as i8)) != 0 {
                        break 'outer;
                    }

                    let quote_mask =
                        _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'"' as i8));
                    let slash_mask =
                        _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'/' as i8));

                    // Sub-path A: Pure `"..."` string chunk via hardware `pclmulqdq`.
                    if slash_mask == 0 && (prev_in_line_comment | prev_slash) == 0 {
                        let bs_mask =
                            _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'\\' as i8));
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

                        let nl_cr_mask = nl_mask
                            | _mm512_cmpeq_epi8_mask(chunk_bytes, _mm512_set1_epi8(b'\r' as i8));
                        if (in_string & nl_cr_mask) != 0 {
                            break 'outer;
                        }

                        let invalid_mask = _mm512_cmpeq_epi8_mask(code, zero);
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
                            *out_ptr.add(chunk_idx) = string_starts;
                            token_count += string_starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = string_starts;
                                non_trivia_count += string_starts.count_ones() as usize;
                            }
                            chunk_idx += 1;
                            continue;
                        }

                        let ws_raw = _mm512_cmpeq_epi8_mask(code, ws_vec);
                        let id_raw = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec);
                        let prev_id_raw = ((previous_byte_class & CLS_IDENT) >> 1) as u64;
                        if (string_starts & (((id_raw & active) << 1) | prev_id_raw)) != 0 {
                            break 'outer;
                        }
                        let ws = ws_raw & active;
                        let id = id_raw & active;
                        if (active & 1) != 0 {
                            let first_cls = *ASCII_CLASS_256.get_unchecked(*ptr as usize);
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

                        let Some(continuations) = operator_continuations_compact_avx512(
                            code,
                            active,
                            bytes,
                            chunk_start,
                            op_first_64,
                            op_second_64,
                            zero,
                            op_triple_vec,
                        ) else {
                            break 'outer;
                        };
                        let starts =
                            ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                                | string_starts;

                        let float_adj_mask = _mm512_cmpeq_epi8_mask(code, fa_vec) & active;
                        let float_punct_mask = _mm512_cmplt_epu8_mask(code, four_vec) & active;
                        let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                        let prev_float_punct =
                            ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                        let prev_ident_active =
                            (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                        let float_cand = (float_punct_mask
                            & ((float_adj_mask << 1) | prev_float_adj))
                            | (float_adj_mask & ((float_punct_mask << 1) | prev_float_punct))
                            | (float_punct_mask
                                & (id << 1)
                                & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                            | (float_punct_mask & prev_ident_active);
                        if float_cand != 0
                            && has_real_float_boundary_avx512_cold(
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active,
                                float_adj_mask,
                                float_punct_mask,
                                previous_byte_class,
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
                        let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
                        previous_byte_class = if (active as i64) >= 0 {
                            0
                        } else if (starts as i64) < 0 {
                            last_class
                        } else {
                            last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                        };

                        let zero_starts =
                            starts & active & _mm512_cmpeq_epi8_mask(chunk_bytes, zero_char_vec);
                        if zero_starts != 0
                            && has_short_radix_prefix_scalar(
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                zero_starts,
                            )
                            && crate::bitmask_index::has_split_radix_in_chunk(
                                source,
                                chunk_start,
                                starts,
                            )
                        {
                            return true;
                        }

                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia_mask = starts & !ws;
                            *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                            non_trivia_count += non_trivia_mask.count_ones() as usize;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    // Sub-path B: Pure `// ... \n` line-comment / `/` chunk (no `"` and not in a string).
                    if quote_mask == 0 && prev_in_string == 0 {
                        let mut in_lc = prev_in_line_comment;
                        let mut in_comment = 0u64;
                        let mut comment_starts = 0u64;
                        let mut next_prev_slash = 0u64;
                        let mut bail = false;

                        if prev_slash != 0 {
                            if (slash_mask & 1) != 0 {
                                in_lc = u64::MAX;
                            } else if matches!(*ptr, b'*' | b'%' | b'|' | b'!' | b'=') {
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
                                if slash_offset < 63
                                    && ((slash_mask >> (slash_offset + 1)) & 1) != 0
                                {
                                    comment_starts |= 1u64 << slash_offset;
                                    let after_nl = nl_mask & (u64::MAX << (slash_offset + 1));
                                    if after_nl == 0 {
                                        in_comment |= u64::MAX << slash_offset;
                                        in_lc = u64::MAX;
                                        break;
                                    } else {
                                        let end = after_nl.trailing_zeros() as usize;
                                        in_comment |=
                                            ((1u64 << end) - 1) & (u64::MAX << slash_offset);
                                        rem_slash &= u64::MAX << end;
                                    }
                                } else if slash_offset == 63 {
                                    if WITH_NON_TRIVIA
                                        && !(chunk_start + 64 < source_len
                                            && matches!(*ptr.add(64), b'/' | b'*'))
                                    {
                                        bail = true;
                                        break;
                                    }
                                    comment_starts |= 1u64 << 63;
                                    in_comment |= 1u64 << 63;
                                    next_prev_slash = 1;
                                    break;
                                } else {
                                    let next_byte = *ptr.add(slash_offset + 1);
                                    if next_byte == b'*' {
                                        bail = true;
                                        break;
                                    }
                                    rem_slash &= rem_slash - 1;
                                }
                            }
                        }

                        if bail {
                            break 'outer;
                        }

                        let invalid_mask = _mm512_cmpeq_epi8_mask(code, zero);
                        if (invalid_mask & !in_comment) != 0 {
                            break 'outer;
                        }

                        let active = !in_comment;
                        if active == 0 {
                            prev_in_line_comment = in_lc;
                            prev_slash = next_prev_slash;
                            previous_byte_class = 0;
                            *out_ptr.add(chunk_idx) = comment_starts;
                            token_count += comment_starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            chunk_idx += 1;
                            continue;
                        }

                        let ws = _mm512_cmpeq_epi8_mask(code, ws_vec) & active;
                        // Fast path for full-line comments (`    // ...\n`): active bytes are only
                        // leading/trailing whitespace — skip operator, float, and radix checks!
                        if ws == active {
                            let prev_ws = (previous_byte_class & CLS_WS) as u64;
                            let starts = (ws & !((ws << 1) | prev_ws)) | comment_starts;
                            prev_in_line_comment = in_lc;
                            prev_slash = next_prev_slash;
                            previous_byte_class = if (active as i64) < 0 { CLS_WS } else { 0 };
                            *out_ptr.add(chunk_idx) = starts;
                            token_count += starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            chunk_idx += 1;
                            continue;
                        }

                        let id = std::arch::x86_64::_mm512_cmplt_epi8_mask(code, ws_vec) & active;
                        if (active & 1) != 0 {
                            let first_cls = *ASCII_CLASS_256.get_unchecked(*ptr as usize);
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

                        let Some(continuations) = operator_continuations_compact_avx512(
                            code,
                            active,
                            bytes,
                            chunk_start,
                            op_first_64,
                            op_second_64,
                            zero,
                            op_triple_vec,
                        ) else {
                            break 'outer;
                        };
                        let starts =
                            ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                                | comment_starts;

                        let float_adj_mask = _mm512_cmpeq_epi8_mask(code, fa_vec) & active;
                        let float_punct_mask = _mm512_cmplt_epu8_mask(code, four_vec) & active;
                        let prev_float_adj = ((previous_byte_class & CLS_FLOAT_ADJ) >> 4) as u64;
                        let prev_float_punct =
                            ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                        let prev_ident_active =
                            (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                        let float_cand = (float_punct_mask
                            & ((float_adj_mask << 1) | prev_float_adj))
                            | (float_adj_mask & ((float_punct_mask << 1) | prev_float_punct))
                            | (float_punct_mask
                                & (id << 1)
                                & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                            | (float_punct_mask & prev_ident_active);
                        if float_cand != 0
                            && has_real_float_boundary_avx512_cold(
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active,
                                float_adj_mask,
                                float_punct_mask,
                                previous_byte_class,
                            )
                        {
                            break 'outer;
                        }

                        prev_in_line_comment = in_lc;
                        prev_slash = next_prev_slash;
                        let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
                        previous_byte_class = if (active as i64) >= 0 {
                            0
                        } else if (starts as i64) < 0 {
                            last_class
                        } else {
                            last_class & (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ)
                        };

                        let zero_starts =
                            starts & active & _mm512_cmpeq_epi8_mask(chunk_bytes, zero_char_vec);
                        if zero_starts != 0
                            && has_short_radix_prefix_scalar(
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                zero_starts,
                            )
                            && crate::bitmask_index::has_split_radix_in_chunk(
                                source,
                                chunk_start,
                                starts,
                            )
                        {
                            return true;
                        }

                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia_mask = starts & !(ws | comment_starts);
                            *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                            non_trivia_count += non_trivia_mask.count_ones() as usize;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    break 'outer;
                }
            }

            state.chunk_idx = chunk_idx;
            state.token_count = token_count;
            state.non_trivia_count = non_trivia_count;
            state.previous_byte_class = previous_byte_class;
            state.prev_byte = if chunk_idx > 0 {
                *bytes_ptr.add(chunk_idx * 64 - 1)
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
        ptr: *const u8,
        active_mask: u64,
        candidate_mask: u64,
        bytes: &[u8],
        chunk_start: usize,
    ) -> Option<u64> {
        unsafe {
            let mut rem = candidate_mask & active_mask;
            let mut pair_mask = 0u64;
            let mut triple_mask = 0u64;
            while rem != 0 {
                let offset = rem.trailing_zeros() as usize;
                rem &= rem - 1;
                let first_cls = *OP_FIRST_256.get_unchecked(*ptr.add(offset) as usize);
                if first_cls == 0 {
                    continue;
                }
                let second_cls = if offset < 63 {
                    if ((active_mask >> (offset + 1)) & 1) == 0 {
                        0
                    } else {
                        *OP_SECOND_256.get_unchecked(*ptr.add(offset + 1) as usize)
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
                                *OP_SECOND_256.get_unchecked(*ptr.add(offset + 2) as usize)
                            }
                        } else if chunk_start + offset + 2 < bytes.len() {
                            *OP_SECOND_256.get_unchecked(
                                *bytes.as_ptr().add(chunk_start + offset + 2) as usize,
                            )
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
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        mut zero_starts: u64,
    ) -> bool {
        unsafe {
            while zero_starts != 0 {
                let offset = zero_starts.trailing_zeros() as usize;
                zero_starts &= zero_starts - 1;
                let next_idx = chunk_start + offset + 1;
                if next_idx < source_len {
                    let lower = *bytes_ptr.add(next_idx) | 0x20;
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
    #[cold]
    #[inline(never)]
    #[target_feature(enable = "avx2")]
    #[allow(clippy::too_many_arguments)]
    unsafe fn has_real_float_boundary_avx2(
        v0: __m256i,
        v1: __m256i,
        bytes_ptr: *const u8,
        source_len: usize,
        chunk_start: usize,
        active_mask: u64,
        ident_mask: u64,
        float_adj_mask: u64,
        float_punct_mask: u64,
        previous_byte_class: u8,
    ) -> bool {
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
                    let after_dot_non_float = (dot_mask >> 1)
                        | next_is_dot
                        | (ident_start_mask >> 1)
                        | next_is_ident_start;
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
                    let prev_exp = u64::from(
                        chunk_start > 0 && (*bytes_ptr.add(chunk_start - 1) | 0x20) == b'e',
                    );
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
    unsafe fn scan_run_avx2<const WITH_NON_TRIVIA: bool>(
        source: &str,
        full_chunks: usize,
        out_ptr: *mut u64,
        non_trivia_ptr: *mut u64,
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
            let lo2_tbl = _mm256_broadcastsi128_si256(_mm_loadu_si128(
                SOL_LO2_TABLE.as_ptr().cast::<__m128i>(),
            ));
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

            let mut chunk_idx = state.chunk_idx;
            let mut token_count = state.token_count;
            let mut non_trivia_count = state.non_trivia_count;
            let mut previous_byte_class = state.previous_byte_class;
            let mut prev_in_string = state.prev_in_string;
            let mut prev_escaped = state.prev_escaped;
            let mut open_string_start = state.open_string_start;
            let mut prev_in_line_comment = state.prev_in_line_comment;
            let mut prev_slash = state.prev_slash;

            'outer: while chunk_idx < full_chunks {
                if (prev_in_string | prev_in_line_comment | prev_slash) == 0 {
                    while chunk_idx < full_chunks {
                        let chunk_start = chunk_idx * 64;
                        let ptr = bytes_ptr.add(chunk_start);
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

                        let k0 = _mm256_cmpeq_epi8(_mm256_or_si256(c0, p0), zero);
                        let k1 = _mm256_cmpeq_epi8(_mm256_or_si256(c1, p1), zero);
                        if _mm256_movemask_epi8(_mm256_or_si256(k0, k1)) != 0 {
                            break;
                        }

                        // Handle cross-chunk 2-byte operator boundary (`::`, `->`, `==`, `<=`,
                        // `&&`, `||`, etc.) in-register; bail only on 3-byte candidates (`..=`, `<<%`).
                        let mut boundary_op_cont = 0u64;
                        if (previous_byte_class & (CLS_MM | CLS_COLON)) != 0 {
                            let first_byte = *ptr;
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
                        let pos_c = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, zero)) as u32
                            as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, zero)) as u32 as u64)
                                << 32);
                        let id_or_colon = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, v_two)) as u32
                            as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, v_two)) as u32 as u64)
                                << 32);
                        let colon_mask = (_mm256_movemask_epi8(_mm256_add_epi8(c0, c0)) as u32
                            as u64)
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

                        let fp_mask = (_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first0))
                            as u32 as u64)
                            | ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first1)) as u32
                                as u64)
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
                        let prev_float_punct =
                            ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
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
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                u64::MAX,
                                ident_mask,
                                float_adj_mask,
                                fp_mask,
                                previous_byte_class,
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
                        let has_triple_cand = _mm256_movemask_epi8(_mm256_or_si256(
                            op_or,
                            _mm256_add_epi8(op_or, op_or),
                        )) != 0;

                        let mm_continuations = if !has_triple_cand
                            && (pair_mask & (pair_mask << 1)) == 0
                        {
                            pair_mask << 1
                        } else if let Some(continuations) = operator_continuations_scalar_sparse(
                            ptr,
                            op_active,
                            pair_mask,
                            bytes,
                            chunk_start,
                        ) {
                            continuations
                        } else {
                            break 'outer;
                        };
                        let op_continuations =
                            boundary_op_cont | (colon_pairs << 1) | mm_continuations;

                        let prev_ws = (previous_byte_class & CLS_WS) as u64;
                        let same_run = (ws_mask & ((ws_mask << 1) | prev_ws))
                            | (ident_mask & ((ident_mask << 1) | prev_ident));
                        let starts_mask = !(same_run | op_continuations);

                        // Continuation-gated filter for binary/octal radix prefixes (`0b`/`0B`/`0o`/`0O`):
                        // standalone `0` literals (`0,`, `0)`, `0 `, `0;`) have no following `ident_mask`
                        // byte, so `zero_with_cont != 0` fires on <0.5% of chunks with zero extra vectors.
                        let zero_mask = (_mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, v_zero_char))
                            as u32 as u64)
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

                        *out_ptr.add(chunk_idx) = starts_mask;
                        token_count += starts_mask.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia_mask = starts_mask & !ws_mask;
                            *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                            non_trivia_count += non_trivia_mask.count_ones() as usize;
                        }
                        let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
                        // Branchless update: when `starts_mask` bit 63 is 1, keep all bits of
                        // `last_class`; when 0 (continuation byte), keep only `WS | IDENT | FLOAT_ADJ`.
                        let cont_mask = ((starts_mask as i64) >> 63) as u8
                            | (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ);
                        previous_byte_class = last_class & cont_mask;
                        chunk_idx += 1;
                    }
                    if chunk_idx >= full_chunks {
                        break 'outer;
                    }
                }

                // Special loop: handles `//` line comments and `"..."` strings with hardware
                // `pclmulqdq` in the exact same AVX2 frame; jumps directly back to the clean
                // inner loop via `continue 'outer` on the next clean chunk.
                while chunk_idx < full_chunks {
                    let chunk_start = chunk_idx * 64;
                    let ptr = bytes_ptr.add(chunk_start);
                    let v0 = _mm256_loadu_si256(ptr.cast::<__m256i>());
                    let v1 = _mm256_loadu_si256(ptr.add(32).cast::<__m256i>());

                    let eq64 = |target: __m256i| -> u64 {
                        let m0 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, target)) as u32 as u64;
                        let m1 = _mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, target)) as u32 as u64;
                        m0 | (m1 << 32)
                    };

                    let nl_mask = eq64(_mm256_set1_epi8(b'\n' as i8));
                    if prev_in_line_comment != 0 && nl_mask == 0 {
                        *out_ptr.add(chunk_idx) = 0;
                        if WITH_NON_TRIVIA {
                            *non_trivia_ptr.add(chunk_idx) = 0;
                        }
                        previous_byte_class = 0;
                        chunk_idx += 1;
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

                    if complex_mask == 0
                        && (prev_in_string | prev_in_line_comment | prev_slash) == 0
                    {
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
                            *out_ptr.add(chunk_idx) = string_starts;
                            token_count += string_starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = string_starts;
                                non_trivia_count += string_starts.count_ones() as usize;
                            }
                            chunk_idx += 1;
                            continue;
                        }

                        let pos_c = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, zero)) as u32
                            as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, zero)) as u32 as u64)
                                << 32);
                        let id_or_colon = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, v_two)) as u32
                            as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, v_two)) as u32 as u64)
                                << 32);
                        let colon_mask = (_mm256_movemask_epi8(_mm256_add_epi8(c0, c0)) as u32
                            as u64)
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
                            let first_cls = *ASCII_CLASS_256.get_unchecked(*ptr as usize);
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
                        let has_triple_cand = _mm256_movemask_epi8(_mm256_or_si256(
                            op_or,
                            _mm256_add_epi8(op_or, op_or),
                        )) != 0;
                        let mm_continuations = if !has_triple_cand
                            && (pair_mask & (pair_mask << 1)) == 0
                        {
                            pair_mask << 1
                        } else if let Some(continuations) = operator_continuations_scalar_sparse(
                            ptr,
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
                        let starts =
                            ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                                | string_starts;

                        let fp_mask = ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first0))
                            as u32 as u64)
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
                        let prev_float_punct =
                            ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                        let prev_ident_active =
                            (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                        let float_cand = (fp_mask & ((float_adj_mask << 1) | prev_float_adj))
                            | (float_adj_mask & ((fp_mask << 1) | prev_float_punct))
                            | (fp_mask
                                & (id << 1)
                                & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                            | (fp_mask & prev_ident_active);
                        if float_cand != 0
                            && has_real_float_boundary_avx2(
                                v0,
                                v1,
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active,
                                id,
                                float_adj_mask,
                                fp_mask,
                                previous_byte_class,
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
                            let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
                            let cont_mask = ((starts as i64) >> 63) as u8
                                | (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ);
                            last_class & cont_mask
                        };
                        let zero_mask = (_mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, v_zero_char))
                            as u32 as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, v_zero_char)) as u32
                                as u64)
                                << 32);
                        let zero_with_cont =
                            starts & active & zero_mask & ((id >> 1) | (1u64 << 63));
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

                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia_mask = starts & !ws;
                            *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                            non_trivia_count += non_trivia_mask.count_ones() as usize;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    // Sub-path B: Pure `//` line-comment chunk (no `"` anywhere in chunk or carry).
                    if quote_mask == 0 && prev_in_string == 0 {
                        let mut comment_mask = 0u64;
                        let mut comment_starts = 0u64;
                        let mut in_lc = prev_in_line_comment;
                        let mut p_slash = prev_slash;
                        let mut pos = 0usize;
                        let mut unsupported = false;
                        while pos < 64 {
                            if in_lc != 0 {
                                let nl_rem = nl_mask & (u64::MAX << pos);
                                if nl_rem == 0 {
                                    comment_mask |= u64::MAX << pos;
                                    break;
                                }
                                let nl_pos = nl_rem.trailing_zeros() as usize;
                                comment_mask |= ((1u64 << nl_pos) - 1) & (u64::MAX << pos);
                                in_lc = 0;
                                pos = nl_pos + 1;
                                continue;
                            }
                            if p_slash != 0 {
                                if ((slash_mask >> pos) & 1) != 0 {
                                    comment_mask |= 1u64 << pos;
                                    in_lc = u64::MAX;
                                    p_slash = 0;
                                    pos += 1;
                                    continue;
                                }
                                unsupported = true;
                                break;
                            }
                            let slash_rem = slash_mask & (u64::MAX << pos);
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
                                pos = s_pos + 2;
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
                            *out_ptr.add(chunk_idx) = comment_starts;
                            token_count += comment_starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            chunk_idx += 1;
                            continue;
                        }

                        let pos_c = (_mm256_movemask_epi8(_mm256_cmpgt_epi8(c0, zero)) as u32
                            as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpgt_epi8(c1, zero)) as u32 as u64)
                                << 32);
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
                            *out_ptr.add(chunk_idx) = starts;
                            token_count += starts.count_ones() as usize;
                            if WITH_NON_TRIVIA {
                                *non_trivia_ptr.add(chunk_idx) = 0;
                            }
                            chunk_idx += 1;
                            continue;
                        }

                        let colon_mask = (_mm256_movemask_epi8(_mm256_add_epi8(c0, c0)) as u32
                            as u64)
                            | ((_mm256_movemask_epi8(_mm256_add_epi8(c1, c1)) as u32 as u64) << 32);
                        let id = (id_or_colon & !colon_mask) & active;
                        if (active & 1) != 0 {
                            let first_cls = *ASCII_CLASS_256.get_unchecked(*ptr as usize);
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
                        let has_triple_cand = _mm256_movemask_epi8(_mm256_or_si256(
                            op_or,
                            _mm256_add_epi8(op_or, op_or),
                        )) != 0;
                        let mm_continuations = if !has_triple_cand
                            && (pair_mask & (pair_mask << 1)) == 0
                        {
                            pair_mask << 1
                        } else if let Some(continuations) = operator_continuations_scalar_sparse(
                            ptr,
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
                        let starts =
                            ((ws_starts | id_starts | !(ws | id)) & active & !continuations)
                                | comment_starts;

                        let fp_mask = ((_mm256_movemask_epi8(_mm256_slli_epi16::<4>(op_first0))
                            as u32 as u64)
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
                        let prev_float_punct =
                            ((previous_byte_class & CLS_FLOAT_PUNCT) >> 6) as u64;
                        let prev_ident_active =
                            (((previous_byte_class & CLS_IDENT) >> 1) as u64) & active;
                        let float_cand = (fp_mask & ((float_adj_mask << 1) | prev_float_adj))
                            | (float_adj_mask & ((fp_mask << 1) | prev_float_punct))
                            | (fp_mask
                                & (id << 1)
                                & ((float_adj_mask << 2) | (prev_float_adj << 1)))
                            | (fp_mask & prev_ident_active);
                        if float_cand != 0
                            && has_real_float_boundary_avx2(
                                v0,
                                v1,
                                bytes_ptr,
                                source_len,
                                chunk_start,
                                active,
                                id,
                                float_adj_mask,
                                fp_mask,
                                previous_byte_class,
                            )
                        {
                            break 'outer;
                        }

                        prev_in_line_comment = in_lc;
                        prev_slash = p_slash;
                        previous_byte_class = if (active as i64) >= 0 {
                            0
                        } else {
                            let last_class = *ASCII_CLASS_256.get_unchecked(*ptr.add(63) as usize);
                            let cont_mask = ((starts as i64) >> 63) as u8
                                | (CLS_WS | CLS_IDENT | CLS_FLOAT_ADJ);
                            last_class & cont_mask
                        };
                        let zero_mask = (_mm256_movemask_epi8(_mm256_cmpeq_epi8(v0, v_zero_char))
                            as u32 as u64)
                            | ((_mm256_movemask_epi8(_mm256_cmpeq_epi8(v1, v_zero_char)) as u32
                                as u64)
                                << 32);
                        let zero_with_cont =
                            starts & active & zero_mask & ((id >> 1) | (1u64 << 63));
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

                        *out_ptr.add(chunk_idx) = starts;
                        token_count += starts.count_ones() as usize;
                        if WITH_NON_TRIVIA {
                            let non_trivia_mask = starts & !(ws | comment_starts);
                            *non_trivia_ptr.add(chunk_idx) = non_trivia_mask;
                            non_trivia_count += non_trivia_mask.count_ones() as usize;
                        }
                        chunk_idx += 1;
                        continue;
                    }

                    break 'outer;
                }
            }

            state.chunk_idx = chunk_idx;
            state.token_count = token_count;
            state.non_trivia_count = non_trivia_count;
            state.previous_byte_class = previous_byte_class;
            state.prev_byte = if chunk_idx > 0 {
                *bytes_ptr.add(chunk_idx * 64 - 1)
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
            let ptr = chunk.as_ptr();
            let lo_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>()));
            let hi_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>()));
            let lo2_tbl = _mm256_broadcastsi128_si256(_mm_loadu_si128(
                SOL_LO2_TABLE.as_ptr().cast::<__m128i>(),
            ));
            let hi2_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>()));
            let nibble_mask = _mm256_set1_epi8(0x0F);
            let ws_bits = _mm256_set1_epi8(WS_BITS as i8);
            let id_bits = _mm256_set1_epi8(IDENT_CONT_BITS as i8);
            let dig_bits = _mm256_set1_epi8(DIGIT_BITS as i8);
            let mm_bits = _mm256_set1_epi8(MAYBE_MULTI_BITS as i8);
            let col_bits = _mm256_set1_epi8(COLON_BITS as i8);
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

            let k0 = _mm256_cmpeq_epi8(_mm256_or_si256(c0, p0), zero);
            let k1 = _mm256_cmpeq_epi8(_mm256_or_si256(c1, p1), zero);
            let has_complex = _mm256_movemask_epi8(_mm256_or_si256(k0, k1)) != 0;

            let d_any = _mm256_and_si256(_mm256_or_si256(c0, c1), dig_bits);
            let has_digit = _mm256_movemask_epi8(_mm256_cmpeq_epi8(d_any, zero)) as u32 != u32::MAX;

            let m2 = |a, b, bits| -> u64 {
                let m0 = !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_and_si256(a, bits), zero))
                    as u32);
                let m1 = !(_mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_and_si256(b, bits), zero))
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
            let ptr = chunk.as_ptr();
            let lo_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(LO_TABLE.as_ptr().cast::<__m128i>()));
            let hi_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(HI_TABLE.as_ptr().cast::<__m128i>()));
            let lo2_tbl = _mm256_broadcastsi128_si256(_mm_loadu_si128(
                SOL_LO2_TABLE.as_ptr().cast::<__m128i>(),
            ));
            let hi2_tbl =
                _mm256_broadcastsi128_si256(_mm_loadu_si128(HI2_TABLE.as_ptr().cast::<__m128i>()));
            let nibble_mask = _mm256_set1_epi8(0x0F);
            let zero = _mm256_setzero_si256();
            let v0 = _mm256_loadu_si256(ptr.cast::<__m256i>());
            let v1 = _mm256_loadu_si256(ptr.add(32).cast::<__m256i>());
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
            (_mm256_movemask_epi8(k0) as u32 as u64)
                | ((_mm256_movemask_epi8(k1) as u32 as u64) << 32)
        }
    }

    /// Fused AVX-512 VBMI2 + VBMI + BMI2 Stage 2a+2b pass: compacts `starts_masks` into `starts`
    /// via register `vpcompressd` inside the same 64-byte chunk loop that packs `first_bytes` and
    /// `second_bytes` into a ~2.5 KiB L1-resident tile, then flushes full 64-token ZMM vectors
    /// while the tile's `starts` slice is still hot in L1d.
    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,avx512vbmi2,bmi2,bmi1,popcnt")]
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe fn compact_and_fill_non_trivia_avx512_vbmi2(
        bytes: &[u8],
        starts_masks: &[u64],
        non_trivia_masks: &[u64],
        non_trivia_count: usize,
        starts: &mut Vec<u32>,
        ends: &mut Vec<u32>,
        kinds: &mut Vec<u8>,
        fast_kind_128: &[u8; 128],
        wide_fast_kind_128: &[u8; 128],
        first_prefix_mask_128: &[u8; 128],
        second_prefix_mask_128: &[u8; 128],
        fast_simd_kinds: super::FastSimdKinds,
        resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
        mut resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
    ) -> usize {
        starts.clear();
        starts.reserve(non_trivia_count + 17);
        ends.clear();
        ends.reserve(non_trivia_count);
        kinds.clear();
        kinds.reserve(non_trivia_count + 64);
        let source_len = bytes.len();
        if non_trivia_count == 0 {
            starts.push(source_len as u32);
            return 0;
        }
        let mask_count = starts_masks.len();
        let safe_chunks = source_len.saturating_sub(8) / 64;
        if safe_chunks == 0 {
            unsafe {
                let written = compact_masks_raw_avx512(non_trivia_masks, 0, starts.as_mut_ptr());
                debug_assert_eq!(written, non_trivia_count);
                let starts_ptr = starts.as_ptr();
                let ends_ptr = ends.as_mut_ptr();
                let masks_ptr = starts_masks.as_ptr();
                for i in 0..written {
                    *ends_ptr.add(i) = super::next_boundary_offset_unchecked(
                        masks_ptr,
                        mask_count,
                        *starts_ptr.add(i) as usize,
                        source_len,
                    ) as u32;
                }
                ends.set_len(written);
                *starts.as_mut_ptr().add(written) = source_len as u32;
                starts.set_len(written + 1);
            }
            return 0;
        }
        debug_assert!(safe_chunks < mask_count);
        debug_assert_eq!(mask_count, non_trivia_masks.len());

        unsafe {
            let kind_lo = _mm512_loadu_si512(fast_kind_128.as_ptr().cast());
            let kind_hi = _mm512_loadu_si512(fast_kind_128.as_ptr().add(64).cast());
            let wide_kind_lo = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().cast());
            let wide_kind_hi = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().add(64).cast());
            let kw1_lo = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().cast());
            let kw1_hi = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().add(64).cast());
            let kw2_lo = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().cast());
            let kw2_hi = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().add(64).cast());

            let v_zero = _mm512_set1_epi8(b'0' as i8);
            let v_ten = _mm512_set1_epi8(10);
            let v_u = _mm512_set1_epi8(b'u' as i8);
            let v_i = _mm512_set1_epi8(b'i' as i8);
            let v_minus = _mm512_set1_epi8(b'-' as i8);
            let v_gt = _mm512_set1_epi8(b'>' as i8);
            let v_dot = _mm512_set1_epi8(b'.' as i8);
            let v_lt = _mm512_set1_epi8(b'<' as i8);
            let v_eq = _mm512_set1_epi8(b'=' as i8);

            let v_kind_dec_suffix = _mm512_set1_epi8(fast_simd_kinds.dec_int_suffix as i8);
            let v_kind_arrow = _mm512_set1_epi8(fast_simd_kinds.arrow as i8);
            let v_kind_dotdot = _mm512_set1_epi8(fast_simd_kinds.dot_dot as i8);
            let v_kind_lesseq = _mm512_set1_epi8(fast_simd_kinds.less_equal as i8);
            let identifier_kind = fast_simd_kinds.identifier;

            let step_16 = _mm512_set1_epi32(16);
            let step_64 = _mm512_set1_epi32(64);
            let mut offsets =
                _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);

            let bytes_ptr = bytes.as_ptr();
            let starts_masks_ptr = starts_masks.as_ptr();
            let nt_masks_ptr = non_trivia_masks.as_ptr();
            let starts_base = starts.as_mut_ptr();
            let mut starts_out = starts_base;
            let ends_base = ends.as_mut_ptr();
            let mut ends_out = ends_base;
            let kinds_ptr = kinds.as_mut_ptr();

            const TILE_FLUSH_THRESHOLD: usize = 960;
            let mut tile_first = [0u8; 1024 + 64];
            let mut tile_second = [0u8; 1024 + 64];
            let mut tile_wide_bits = [0u64; 18];
            let mut tile_w2_bits = [0u64; 18];
            let tile_first_ptr = tile_first.as_mut_ptr();
            let tile_second_ptr = tile_second.as_mut_ptr();
            let tile_wide_ptr = tile_wide_bits.as_mut_ptr();
            let tile_w2_ptr = tile_w2_bits.as_mut_ptr();

            let mut tile_tok_start = 0usize;
            let mut tile_len = 0usize;

            macro_rules! flush_tile_nt {
                () => {{
                    let mut local = 0usize;
                    let mut word_idx = 0usize;
                    while local < tile_len {
                        let remaining = tile_len - local;
                        let valid_mask = if remaining >= 64 {
                            u64::MAX
                        } else {
                            (1u64 << remaining) - 1
                        };
                        let tok_base = tile_tok_start + local;
                        let first_bytes = _mm512_loadu_si512(tile_first_ptr.add(local).cast());
                        let second_bytes = _mm512_loadu_si512(tile_second_ptr.add(local).cast());
                        let wide_in_tokens = *tile_wide_ptr.add(word_idx) & valid_mask;
                        let width2_in_tokens = *tile_w2_ptr.add(word_idx) & valid_mask;

                        let base_kinds = _mm512_permutex2var_epi8(kind_lo, first_bytes, kind_hi);
                        let wide_kinds =
                            _mm512_permutex2var_epi8(wide_kind_lo, first_bytes, wide_kind_hi);

                        let digit_first =
                            _mm512_cmplt_epu8_mask(_mm512_sub_epi8(first_bytes, v_zero), v_ten);
                        let digit_second =
                            _mm512_cmplt_epu8_mask(_mm512_sub_epi8(second_bytes, v_zero), v_ten);
                        let ui_second = _mm512_cmpeq_epi8_mask(second_bytes, v_u)
                            | _mm512_cmpeq_epi8_mask(second_bytes, v_i);
                        let dec_suffix_fast = digit_first & ui_second & wide_in_tokens;
                        let dec_2d_fast = digit_first & digit_second & width2_in_tokens;

                        let arrow_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_minus)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_gt)
                            & width2_in_tokens;
                        let dotdot_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_dot)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_dot)
                            & width2_in_tokens;
                        let lesseq_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_lt)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_eq)
                            & width2_in_tokens;

                        let mut merged_kinds = _mm512_mask_blend_epi8(
                            wide_in_tokens & !dec_2d_fast,
                            base_kinds,
                            wide_kinds,
                        );
                        merged_kinds =
                            _mm512_mask_mov_epi8(merged_kinds, dec_suffix_fast, v_kind_dec_suffix);
                        merged_kinds = _mm512_mask_mov_epi8(merged_kinds, arrow_fast, v_kind_arrow);
                        merged_kinds =
                            _mm512_mask_mov_epi8(merged_kinds, dotdot_fast, v_kind_dotdot);
                        merged_kinds =
                            _mm512_mask_mov_epi8(merged_kinds, lesseq_fast, v_kind_lesseq);
                        _mm512_storeu_si512(kinds_ptr.add(tok_base).cast(), merged_kinds);

                        let kw1 = _mm512_permutex2var_epi8(kw1_lo, first_bytes, kw1_hi);
                        let kw2 = _mm512_permutex2var_epi8(kw2_lo, second_bytes, kw2_hi);
                        let mut prefix_fixup =
                            (_mm512_test_epi8_mask(kw1, kw2) & wide_in_tokens) & !arrow_fast;
                        while prefix_fixup != 0 {
                            let i0 = prefix_fixup.trailing_zeros() as usize;
                            let rem = prefix_fixup & (prefix_fixup - 1);
                            if rem != 0 {
                                let i1 = rem.trailing_zeros() as usize;
                                prefix_fixup = rem & (rem - 1);
                                let t0 = tok_base + i0;
                                let t1 = tok_base + i1;
                                let s0 = *starts_base.add(t0) as usize;
                                let e0 = *ends_base.add(t0) as usize;
                                let s1 = *starts_base.add(t1) as usize;
                                let e1 = *ends_base.add(t1) as usize;
                                let w0 = std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>())
                                    .to_le();
                                let w1 = std::ptr::read_unaligned(bytes_ptr.add(s1).cast::<u64>())
                                    .to_le();
                                *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                                *kinds_ptr.add(t1) = resolve_fast(w1, s1, e1 - s1, identifier_kind);
                            } else {
                                prefix_fixup = 0;
                                let t0 = tok_base + i0;
                                let s0 = *starts_base.add(t0) as usize;
                                let e0 = *ends_base.add(t0) as usize;
                                let w0 = std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>())
                                    .to_le();
                                *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                            }
                        }

                        let special_handled =
                            dec_suffix_fast | dec_2d_fast | dotdot_fast | lesseq_fast;
                        let mut special_fixup =
                            (_mm512_movepi8_mask(wide_kinds) & wide_in_tokens) & !special_handled;
                        while special_fixup != 0 {
                            let local_idx = special_fixup.trailing_zeros() as usize;
                            special_fixup &= special_fixup - 1;
                            let tok_idx = tok_base + local_idx;
                            let s = *starts_base.add(tok_idx) as usize;
                            let e = *ends_base.add(tok_idx) as usize;
                            let first = *bytes_ptr.add(s);
                            *kinds_ptr.add(tok_idx) = resolve_special(tok_idx, s, e, first);
                        }

                        local += 64;
                        word_idx += 1;
                    }
                    tile_tok_start += tile_len;
                }};
            }

            for chunk_idx in 0..safe_chunks {
                let nt_mask = *nt_masks_ptr.add(chunk_idx);
                if nt_mask == 0 {
                    offsets = _mm512_add_epi32(offsets, step_64);
                    continue;
                }

                let prev_out = starts_out;
                let m0 = nt_mask as u16;
                let c0 = _mm512_maskz_compress_epi32(m0, offsets);
                _mm512_storeu_si512(starts_out.cast(), c0);
                starts_out = starts_out.add(m0.count_ones() as usize);

                let o1 = _mm512_add_epi32(offsets, step_16);
                let m1 = (nt_mask >> 16) as u16;
                let c1 = _mm512_maskz_compress_epi32(m1, o1);
                _mm512_storeu_si512(starts_out.cast(), c1);
                starts_out = starts_out.add(m1.count_ones() as usize);

                let o2 = _mm512_add_epi32(o1, step_16);
                let m2 = (nt_mask >> 32) as u16;
                let c2 = _mm512_maskz_compress_epi32(m2, o2);
                _mm512_storeu_si512(starts_out.cast(), c2);
                starts_out = starts_out.add(m2.count_ones() as usize);

                let o3 = _mm512_add_epi32(o2, step_16);
                let m3 = (nt_mask >> 48) as u16;
                let c3 = _mm512_maskz_compress_epi32(m3, o3);
                _mm512_storeu_si512(starts_out.cast(), c3);
                starts_out = starts_out.add(m3.count_ones() as usize);

                offsets = _mm512_add_epi32(o3, step_16);
                let count = starts_out.offset_from(prev_out) as usize;

                // Populate exact exclusive ends right from `s_mask` in registers (same cache line
                // for >94% of tokens; spills to next chunk only on the last token crossing byte 63).
                let s_mask = *starts_masks_ptr.add(chunk_idx);
                let chunk_base = chunk_idx * 64;
                let mut nt_rem = nt_mask;
                while nt_rem != 0 {
                    let bit = nt_rem.trailing_zeros() as usize;
                    nt_rem &= nt_rem - 1;
                    let after = (s_mask >> bit) >> 1;
                    let end = if after != 0 {
                        chunk_base + bit + 1 + after.trailing_zeros() as usize
                    } else {
                        super::next_boundary_offset_unchecked(
                            starts_masks_ptr,
                            mask_count,
                            chunk_base + bit,
                            source_len,
                        )
                    };
                    *ends_out = end as u32;
                    ends_out = ends_out.add(1);
                }

                if tile_len >= TILE_FLUSH_THRESHOLD {
                    flush_tile_nt!();
                    tile_len = 0;
                    *tile_wide_ptr = 0;
                    *tile_w2_ptr = 0;
                }

                let chunk_ptr = bytes_ptr.add(chunk_base);
                let chunk_bytes = _mm512_loadu_si512(chunk_ptr.cast());
                let chunk_bytes_1 = _mm512_loadu_si512(chunk_ptr.add(1).cast());
                let first_bytes = _mm512_maskz_compress_epi8(nt_mask, chunk_bytes);
                let second_bytes = _mm512_maskz_compress_epi8(nt_mask, chunk_bytes_1);
                _mm512_storeu_si512(tile_first_ptr.add(tile_len).cast(), first_bytes);
                _mm512_storeu_si512(tile_second_ptr.add(tile_len).cast(), second_bytes);

                let next_s_mask = *starts_masks_ptr.add(chunk_idx + 1);
                let sm1 = (s_mask >> 1) | ((next_s_mask & 1) << 63);
                let sm2 = (s_mask >> 2) | ((next_s_mask & 3) << 62);
                let wide_in_chunk = nt_mask & !sm1;
                let width2_in_chunk = wide_in_chunk & sm2;
                let wide_in_tokens = _pext_u64(wide_in_chunk, nt_mask);
                let width2_in_tokens = _pext_u64(width2_in_chunk, nt_mask);

                let word_idx = tile_len >> 6;
                let bit_off = tile_len & 63;
                *tile_wide_ptr.add(word_idx) |= wide_in_tokens << bit_off;
                *tile_wide_ptr.add(word_idx + 1) = (wide_in_tokens >> 1) >> (63 - bit_off);
                *tile_w2_ptr.add(word_idx) |= width2_in_tokens << bit_off;
                *tile_w2_ptr.add(word_idx + 1) = (width2_in_tokens >> 1) >> (63 - bit_off);

                tile_len += count;
            }

            let tail_written = compact_masks_raw_avx512(
                &non_trivia_masks[safe_chunks..],
                (safe_chunks * 64) as u32,
                starts_out,
            );
            for i in 0..tail_written {
                let s = *starts_out.add(i) as usize;
                *ends_out = super::next_boundary_offset_unchecked(
                    starts_masks_ptr,
                    mask_count,
                    s,
                    source_len,
                ) as u32;
                ends_out = ends_out.add(1);
            }
            let total_written = starts_out.offset_from(starts_base) as usize + tail_written;
            debug_assert_eq!(total_written, non_trivia_count);
            *starts_base.add(total_written) = source_len as u32;
            starts.set_len(total_written + 1);
            ends.set_len(total_written);

            if tile_len > 0 {
                flush_tile_nt!();
            }

            kinds.set_len(tile_tok_start);
            tile_tok_start
        }
    }

    #[target_feature(enable = "avx512bw,avx512vl,avx512vbmi,avx512vbmi2,bmi2,bmi1,popcnt")]
    #[allow(clippy::too_many_arguments)]
    pub(super) unsafe fn compact_and_fill_kinds_avx512_vbmi2(
        bytes: &[u8],
        starts_masks: &[u64],
        token_count: usize,
        starts: &mut Vec<u32>,
        kinds: &mut Vec<u8>,
        fast_kind_128: &[u8; 128],
        wide_fast_kind_128: &[u8; 128],
        first_prefix_mask_128: &[u8; 128],
        second_prefix_mask_128: &[u8; 128],
        fast_simd_kinds: super::FastSimdKinds,
        resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
        mut resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
    ) -> usize {
        starts.clear();
        starts.reserve(token_count + 17);
        kinds.clear();
        // Reserve 64 slack bytes so `_mm512_storeu_si512` at `tok_base < token_count` never overruns.
        kinds.reserve(token_count + 64);
        let source_len = bytes.len();
        if token_count == 0 {
            starts.push(source_len as u32);
            return 0;
        }
        let safe_chunks = source_len.saturating_sub(8) / 64;
        if safe_chunks == 0 {
            unsafe {
                let written = compact_masks_raw_avx512(starts_masks, 0, starts.as_mut_ptr());
                debug_assert_eq!(written, token_count);
                *starts.as_mut_ptr().add(written) = source_len as u32;
                starts.set_len(written + 1);
            }
            return 0;
        }
        debug_assert!(safe_chunks < starts_masks.len());

        unsafe {
            let kind_lo = _mm512_loadu_si512(fast_kind_128.as_ptr().cast());
            let kind_hi = _mm512_loadu_si512(fast_kind_128.as_ptr().add(64).cast());
            let wide_kind_lo = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().cast());
            let wide_kind_hi = _mm512_loadu_si512(wide_fast_kind_128.as_ptr().add(64).cast());
            let kw1_lo = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().cast());
            let kw1_hi = _mm512_loadu_si512(first_prefix_mask_128.as_ptr().add(64).cast());
            let kw2_lo = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().cast());
            let kw2_hi = _mm512_loadu_si512(second_prefix_mask_128.as_ptr().add(64).cast());

            let v_zero = _mm512_set1_epi8(b'0' as i8);
            let v_ten = _mm512_set1_epi8(10);
            let v_u = _mm512_set1_epi8(b'u' as i8);
            let v_i = _mm512_set1_epi8(b'i' as i8);
            let v_minus = _mm512_set1_epi8(b'-' as i8);
            let v_gt = _mm512_set1_epi8(b'>' as i8);
            let v_dot = _mm512_set1_epi8(b'.' as i8);
            let v_lt = _mm512_set1_epi8(b'<' as i8);
            let v_eq = _mm512_set1_epi8(b'=' as i8);
            let v_slash = _mm512_set1_epi8(b'/' as i8);

            let v_kind_dec_suffix = _mm512_set1_epi8(fast_simd_kinds.dec_int_suffix as i8);
            let v_kind_arrow = _mm512_set1_epi8(fast_simd_kinds.arrow as i8);
            let v_kind_dotdot = _mm512_set1_epi8(fast_simd_kinds.dot_dot as i8);
            let v_kind_lesseq = _mm512_set1_epi8(fast_simd_kinds.less_equal as i8);
            let v_kind_comment_line = _mm512_set1_epi8(fast_simd_kinds.comment_line as i8);
            let identifier_kind = fast_simd_kinds.identifier;

            let step_16 = _mm512_set1_epi32(16);
            let step_64 = _mm512_set1_epi32(64);
            let mut offsets =
                _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0);

            let bytes_ptr = bytes.as_ptr();
            let masks_ptr = starts_masks.as_ptr();
            let starts_base = starts.as_mut_ptr();
            let mut starts_out = starts_base;
            let kinds_ptr = kinds.as_mut_ptr();

            // L1-resident tile buffers (~2.5 KiB total): packs ~14-token 64-byte chunks into
            // full 64-token ZMM vectors (`4.5x` fewer `vpermi2b` / SIMD classifier iterations)
            // while keeping the tile's `starts` slice hot in L1d.
            const TILE_FLUSH_THRESHOLD: usize = 960;
            let mut tile_first = [0u8; 1024 + 64];
            let mut tile_second = [0u8; 1024 + 64];
            let mut tile_wide_bits = [0u64; 18];
            let mut tile_w2_bits = [0u64; 18];
            let tile_first_ptr = tile_first.as_mut_ptr();
            let tile_second_ptr = tile_second.as_mut_ptr();
            let tile_wide_ptr = tile_wide_bits.as_mut_ptr();
            let tile_w2_ptr = tile_w2_bits.as_mut_ptr();

            let mut tile_tok_start = 0usize;
            let mut tile_len = 0usize;

            macro_rules! flush_tile {
                () => {{
                    let mut local = 0usize;
                    let mut word_idx = 0usize;
                    while local < tile_len {
                        let remaining = tile_len - local;
                        let valid_mask = if remaining >= 64 {
                            u64::MAX
                        } else {
                            (1u64 << remaining) - 1
                        };
                        let tok_base = tile_tok_start + local;
                        let first_bytes = _mm512_loadu_si512(tile_first_ptr.add(local).cast());
                        let second_bytes = _mm512_loadu_si512(tile_second_ptr.add(local).cast());
                        let wide_in_tokens = *tile_wide_ptr.add(word_idx) & valid_mask;
                        let width2_in_tokens = *tile_w2_ptr.add(word_idx) & valid_mask;

                        let base_kinds = _mm512_permutex2var_epi8(kind_lo, first_bytes, kind_hi);
                        let wide_kinds =
                            _mm512_permutex2var_epi8(wide_kind_lo, first_bytes, wide_kind_hi);

                        let digit_first =
                            _mm512_cmplt_epu8_mask(_mm512_sub_epi8(first_bytes, v_zero), v_ten);
                        let digit_second =
                            _mm512_cmplt_epu8_mask(_mm512_sub_epi8(second_bytes, v_zero), v_ten);
                        let ui_second = _mm512_cmpeq_epi8_mask(second_bytes, v_u)
                            | _mm512_cmpeq_epi8_mask(second_bytes, v_i);
                        let dec_suffix_fast = digit_first & ui_second & wide_in_tokens;
                        let dec_2d_fast = digit_first & digit_second & width2_in_tokens;

                        let arrow_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_minus)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_gt)
                            & width2_in_tokens;
                        let dotdot_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_dot)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_dot)
                            & width2_in_tokens;
                        let lesseq_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_lt)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_eq)
                            & width2_in_tokens;
                        let line_comment_fast = _mm512_cmpeq_epi8_mask(first_bytes, v_slash)
                            & _mm512_cmpeq_epi8_mask(second_bytes, v_slash)
                            & wide_in_tokens;

                        let mut merged_kinds = _mm512_mask_blend_epi8(
                            wide_in_tokens & !dec_2d_fast,
                            base_kinds,
                            wide_kinds,
                        );
                        merged_kinds =
                            _mm512_mask_mov_epi8(merged_kinds, dec_suffix_fast, v_kind_dec_suffix);
                        merged_kinds = _mm512_mask_mov_epi8(merged_kinds, arrow_fast, v_kind_arrow);
                        merged_kinds =
                            _mm512_mask_mov_epi8(merged_kinds, dotdot_fast, v_kind_dotdot);
                        merged_kinds =
                            _mm512_mask_mov_epi8(merged_kinds, lesseq_fast, v_kind_lesseq);
                        merged_kinds = _mm512_mask_mov_epi8(
                            merged_kinds,
                            line_comment_fast,
                            v_kind_comment_line,
                        );
                        _mm512_storeu_si512(kinds_ptr.add(tok_base).cast(), merged_kinds);

                        let kw1 = _mm512_permutex2var_epi8(kw1_lo, first_bytes, kw1_hi);
                        let kw2 = _mm512_permutex2var_epi8(kw2_lo, second_bytes, kw2_hi);
                        let mut prefix_fixup =
                            (_mm512_test_epi8_mask(kw1, kw2) & wide_in_tokens) & !arrow_fast;
                        while prefix_fixup != 0 {
                            let i0 = prefix_fixup.trailing_zeros() as usize;
                            let rem = prefix_fixup & (prefix_fixup - 1);
                            if rem != 0 {
                                let i1 = rem.trailing_zeros() as usize;
                                prefix_fixup = rem & (rem - 1);
                                let t0 = tok_base + i0;
                                let t1 = tok_base + i1;
                                let s0 = *starts_base.add(t0) as usize;
                                let e0 = *starts_base.add(t0 + 1) as usize;
                                let s1 = *starts_base.add(t1) as usize;
                                let e1 = *starts_base.add(t1 + 1) as usize;
                                let w0 = std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>())
                                    .to_le();
                                let w1 = std::ptr::read_unaligned(bytes_ptr.add(s1).cast::<u64>())
                                    .to_le();
                                *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                                *kinds_ptr.add(t1) = resolve_fast(w1, s1, e1 - s1, identifier_kind);
                            } else {
                                prefix_fixup = 0;
                                let t0 = tok_base + i0;
                                let s0 = *starts_base.add(t0) as usize;
                                let e0 = *starts_base.add(t0 + 1) as usize;
                                let w0 = std::ptr::read_unaligned(bytes_ptr.add(s0).cast::<u64>())
                                    .to_le();
                                *kinds_ptr.add(t0) = resolve_fast(w0, s0, e0 - s0, identifier_kind);
                            }
                        }

                        let special_handled = dec_suffix_fast
                            | dec_2d_fast
                            | dotdot_fast
                            | lesseq_fast
                            | line_comment_fast;
                        let mut special_fixup =
                            (_mm512_movepi8_mask(wide_kinds) & wide_in_tokens) & !special_handled;
                        while special_fixup != 0 {
                            let local_idx = special_fixup.trailing_zeros() as usize;
                            special_fixup &= special_fixup - 1;
                            let tok_idx = tok_base + local_idx;
                            let s = *starts_base.add(tok_idx) as usize;
                            let e = *starts_base.add(tok_idx + 1) as usize;
                            let first = *bytes_ptr.add(s);
                            *kinds_ptr.add(tok_idx) = resolve_special(tok_idx, s, e, first);
                        }

                        local += 64;
                        word_idx += 1;
                    }
                    tile_tok_start += tile_len;
                }};
            }

            for chunk_idx in 0..safe_chunks {
                let mask = *masks_ptr.add(chunk_idx);
                if mask == 0 {
                    offsets = _mm512_add_epi32(offsets, step_64);
                    continue;
                }

                // Compact `u32` byte offsets for this chunk first so `starts[tile_tok_start + tile_len]`
                // (the sentinel end for the previous tile's last token) is guaranteed valid before flush.
                let prev_out = starts_out;
                let m0 = mask as u16;
                let c0 = _mm512_maskz_compress_epi32(m0, offsets);
                _mm512_storeu_si512(starts_out.cast(), c0);
                starts_out = starts_out.add(m0.count_ones() as usize);

                let o1 = _mm512_add_epi32(offsets, step_16);
                let m1 = (mask >> 16) as u16;
                let c1 = _mm512_maskz_compress_epi32(m1, o1);
                _mm512_storeu_si512(starts_out.cast(), c1);
                starts_out = starts_out.add(m1.count_ones() as usize);

                let o2 = _mm512_add_epi32(o1, step_16);
                let m2 = (mask >> 32) as u16;
                let c2 = _mm512_maskz_compress_epi32(m2, o2);
                _mm512_storeu_si512(starts_out.cast(), c2);
                starts_out = starts_out.add(m2.count_ones() as usize);

                let o3 = _mm512_add_epi32(o2, step_16);
                let m3 = (mask >> 48) as u16;
                let c3 = _mm512_maskz_compress_epi32(m3, o3);
                _mm512_storeu_si512(starts_out.cast(), c3);
                starts_out = starts_out.add(m3.count_ones() as usize);

                offsets = _mm512_add_epi32(o3, step_16);
                let count = starts_out.offset_from(prev_out) as usize;

                if tile_len >= TILE_FLUSH_THRESHOLD {
                    flush_tile!();
                    tile_len = 0;
                    *tile_wide_ptr = 0;
                    *tile_w2_ptr = 0;
                }

                let chunk_ptr = bytes_ptr.add(chunk_idx * 64);
                let chunk_bytes = _mm512_loadu_si512(chunk_ptr.cast());
                let chunk_bytes_1 = _mm512_loadu_si512(chunk_ptr.add(1).cast());
                let first_bytes = _mm512_maskz_compress_epi8(mask, chunk_bytes);
                let second_bytes = _mm512_maskz_compress_epi8(mask, chunk_bytes_1);
                _mm512_storeu_si512(tile_first_ptr.add(tile_len).cast(), first_bytes);
                _mm512_storeu_si512(tile_second_ptr.add(tile_len).cast(), second_bytes);

                let next_mask = *masks_ptr.add(chunk_idx + 1);
                let sm1 = (mask >> 1) | ((next_mask & 1) << 63);
                let sm2 = (mask >> 2) | ((next_mask & 3) << 62);
                let wide_in_chunk = mask & !sm1;
                let width2_in_chunk = wide_in_chunk & sm2;
                let wide_in_tokens = _pext_u64(wide_in_chunk, mask);
                let width2_in_tokens = _pext_u64(width2_in_chunk, mask);

                let word_idx = tile_len >> 6;
                let bit_off = tile_len & 63;
                *tile_wide_ptr.add(word_idx) |= wide_in_tokens << bit_off;
                *tile_wide_ptr.add(word_idx + 1) = (wide_in_tokens >> 1) >> (63 - bit_off);
                *tile_w2_ptr.add(word_idx) |= width2_in_tokens << bit_off;
                *tile_w2_ptr.add(word_idx + 1) = (width2_in_tokens >> 1) >> (63 - bit_off);

                tile_len += count;
            }

            // Finish compacting remaining tail masks and write the sentinel `source_len` before
            // flushing the final tile so `starts[last_token + 1]` is populated.
            let tail_written = compact_masks_raw_avx512(
                &starts_masks[safe_chunks..],
                (safe_chunks * 64) as u32,
                starts_out,
            );
            let total_written = starts_out.offset_from(starts_base) as usize + tail_written;
            debug_assert_eq!(total_written, token_count);
            *starts_base.add(total_written) = source_len as u32;
            starts.set_len(total_written + 1);

            if tile_len > 0 {
                flush_tile!();
            }

            kinds.set_len(tile_tok_start);
            tile_tok_start
        }
    }

    #[inline(always)]
    pub(super) unsafe fn compact_masks_raw(
        masks: &[u64],
        base_offset: u32,
        out: *mut u32,
    ) -> usize {
        if std::is_x86_feature_detected!("avx512f")
            && std::is_x86_feature_detected!("bmi1")
            && std::is_x86_feature_detected!("popcnt")
        {
            // SAFETY: AVX-512F, BMI1, and POPCNT verified at runtime; caller reserved `token_count + 17` slots.
            unsafe { compact_masks_raw_avx512(masks, base_offset, out) }
        } else if std::is_x86_feature_detected!("avx2")
            && std::is_x86_feature_detected!("bmi1")
            && std::is_x86_feature_detected!("popcnt")
        {
            // SAFETY: AVX2, BMI1, and POPCNT verified at runtime; caller reserved `token_count + 17` slots.
            unsafe { crate::simd_avx2_pass2::compact_masks_raw_avx2(masks, base_offset, out) }
        } else {
            unsupported_x86_simd("AVX-512F or AVX2 + BMI1 + POPCNT")
        }
    }

    #[target_feature(enable = "avx512f,bmi1,popcnt")]
    unsafe fn compact_masks_raw_avx512(
        masks: &[u64],
        base_offset: u32,
        mut out: *mut u32,
    ) -> usize {
        unsafe {
            let start = out;
            let lane_indices = _mm512_add_epi32(
                _mm512_set1_epi32(base_offset as i32),
                _mm512_set_epi32(15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0),
            );
            let step_16 = _mm512_set1_epi32(16);
            let step_64 = _mm512_set1_epi32(64);
            let mut offsets = lane_indices;
            for &mask in masks {
                if mask != 0 {
                    let m0 = mask as u16;
                    let c0 = _mm512_maskz_compress_epi32(m0, offsets);
                    _mm512_storeu_si512(out.cast(), c0);
                    out = out.add(m0.count_ones() as usize);

                    let o1 = _mm512_add_epi32(offsets, step_16);
                    let m1 = (mask >> 16) as u16;
                    let c1 = _mm512_maskz_compress_epi32(m1, o1);
                    _mm512_storeu_si512(out.cast(), c1);
                    out = out.add(m1.count_ones() as usize);

                    let o2 = _mm512_add_epi32(o1, step_16);
                    let m2 = (mask >> 32) as u16;
                    let c2 = _mm512_maskz_compress_epi32(m2, o2);
                    _mm512_storeu_si512(out.cast(), c2);
                    out = out.add(m2.count_ones() as usize);

                    let o3 = _mm512_add_epi32(o2, step_16);
                    let m3 = (mask >> 48) as u16;
                    let c3 = _mm512_maskz_compress_epi32(m3, o3);
                    _mm512_storeu_si512(out.cast(), c3);
                    out = out.add(m3.count_ones() as usize);

                    offsets = _mm512_add_epi32(o3, step_16);
                } else {
                    offsets = _mm512_add_epi32(offsets, step_64);
                }
            }
            out.offset_from(start) as usize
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
            let ptr = bytes.as_ptr();
            let zero = _mm256_set1_epi8(b'0' as i8);
            let case = _mm256_set1_epi8(0x20);
            let binary = _mm256_set1_epi8(b'b' as i8);
            let octal = _mm256_set1_epi8(b'o' as i8);
            let pair = |offset| {
                let first = _mm256_loadu_si256(ptr.add(offset).cast());
                let next = _mm256_or_si256(_mm256_loadu_si256(ptr.add(offset + 1).cast()), case);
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

#[cfg(test)]
pub(crate) mod scalar_impl {
    use super::{COMPACT_SHUFFLE_LUT, POPCNT_LUT, SolChunkMasks};

    #[inline]
    pub(crate) fn classify_chunk64_sol(chunk: &[u8; 64]) -> SolChunkMasks {
        let mut ws = 0u64;
        let mut ident_cont = 0u64;
        let mut maybe_multi = 0u64;
        let mut colon = 0u64;
        let mut has_complex = false;
        let mut has_digit = false;
        for (i, &b) in chunk.iter().enumerate() {
            let bit = 1u64 << i;
            match b {
                b' ' | b'\t' | b'\r' | b'\n' => ws |= bit,
                b'0'..=b'9' => {
                    ident_cont |= bit;
                    has_digit = true;
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => ident_cont |= bit,
                b'(' | b')' | b',' | b';' | b'{' | b'}' | b'[' | b']' | b'@' | b'$' | b'^'
                | b'~' | b'?' | b'\\' | b'\'' => {}
                b':' => colon |= bit,
                b'&' | b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.' => {
                    maybe_multi |= bit
                }
                _ => has_complex = true,
            }
        }
        SolChunkMasks {
            ws,
            ident_cont,
            maybe_multi,
            colon,
            has_complex,
            has_digit,
        }
    }

    #[allow(dead_code)]
    #[inline]
    pub(crate) fn complex_mask64(chunk: &[u8; 64]) -> u64 {
        let mut mask = 0u64;
        for (i, &b) in chunk.iter().enumerate() {
            match b {
                b' '
                | b'\t'
                | b'\r'
                | b'\n'
                | b'0'..=b'9'
                | b'a'..=b'z'
                | b'A'..=b'Z'
                | b'_'
                | b'('
                | b')'
                | b','
                | b';'
                | b'{'
                | b'}'
                | b'['
                | b']'
                | b'@'
                | b'$'
                | b'^'
                | b'~'
                | b'?'
                | b'\\'
                | b'\''
                | b':'
                | b'&'
                | b'='
                | b'!'
                | b'>'
                | b'|'
                | b'+'
                | b'-'
                | b'*'
                | b'%'
                | b'<'
                | b'.' => {}
                _ => mask |= 1u64 << i,
            }
        }
        mask
    }

    #[allow(dead_code)]
    #[inline(always)]
    pub(crate) unsafe fn compact_mask64_raw(
        mask: u64,
        chunk_base: u32,
        mut out: *mut u32,
    ) -> usize {
        unsafe {
            let start = out;
            let bytes = mask.to_le_bytes();
            for (group, &b) in bytes.iter().enumerate() {
                let cnt = *POPCNT_LUT.get_unchecked(b as usize) as usize;
                let offsets = COMPACT_SHUFFLE_LUT.0.get_unchecked(b as usize);
                let base = chunk_base.wrapping_add((group as u32) * 8);
                for &off in offsets.iter().take(cnt) {
                    *out = base.wrapping_add(off as u32);
                    out = out.add(1);
                }
            }
            out.offset_from(start) as usize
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
