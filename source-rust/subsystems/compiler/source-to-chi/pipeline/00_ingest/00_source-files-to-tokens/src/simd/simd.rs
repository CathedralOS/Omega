// Architecture-specific SIMD kernels (AArch64 NEON, x86-64 AVX2/SSSE3/SSE2, and scalar
// fallback) for 64-byte chunk classification, bitmask compaction, prefix-XOR string/comment
// scanning, and delimiter search.

/// Lean Stage-1-only 64-byte classification for [`crate::NonTriviaBitmaskIndex`],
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
#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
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

#[derive(Clone, Copy)]
pub(crate) struct NonTriviaInput<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) starts_masks: &'a [u64],
    pub(crate) non_trivia_masks: &'a [u64],
    pub(crate) non_trivia_count: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct BitmaskInput<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) starts_masks: &'a [u64],
    pub(crate) token_count: usize,
}

#[derive(Clone, Copy)]
pub(crate) struct FastKindTables<'a> {
    pub(crate) fast_kind_128: &'a [u8; 128],
    pub(crate) wide_fast_kind_128: &'a [u8; 128],
    pub(crate) first_prefix_mask_128: &'a [u8; 128],
    pub(crate) second_prefix_mask_128: &'a [u8; 128],
    pub(crate) fast_simd_kinds: FastSimdKinds,
}

/// Finds the next token-start byte strictly after `start` in `starts_masks` (`0..mask_count`),
/// or `source_len` when no later boundary exists.
///
/// # Safety
/// - `starts_masks_ptr` must be valid for `mask_count` `u64` reads.
/// - `start / 64 < mask_count`.
#[inline(always)]
pub(crate) unsafe fn next_boundary_offset_unchecked(
    starts_masks_ptr: *const u64,
    mask_count: usize,
    start: usize,
    source_len: usize,
) -> usize {
    let chunk = start >> 6;
    let bit = start & 63;
    // SAFETY: Caller guarantees `chunk < mask_count` and `starts_masks_ptr` is readable for `mask_count`.
    unsafe {
        let following = (*starts_masks_ptr.add(chunk) >> bit) >> 1;
        if following != 0 {
            return start + 1 + following.trailing_zeros() as usize;
        }
        let mut next_chunk = chunk + 1;
        while next_chunk < mask_count {
            let word = *starts_masks_ptr.add(next_chunk);
            if word != 0 {
                return ((next_chunk << 6) + word.trailing_zeros() as usize).min(source_len);
            }
            next_chunk += 1;
        }
    }
    source_len
}

/// Compacts only `non_trivia_masks` into `starts` (plus trailing `source_len` sentinel) and
/// exact exclusive token ends into `ends`, then writes `fast_count` 1-byte `CompactTokenKind`
/// values into `kinds` so trivia tokens are never compacted, classified, or emitted.
#[inline(always)]
pub(crate) fn compact_and_fill_non_trivia(
    input: NonTriviaInput<'_>,
    starts: &mut Vec<u32>,
    ends: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    tables: FastKindTables<'_>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    if !input.bytes.starts_with(b"\xEF\xBB\xBF") {
        let _ = (
            tables.fast_kind_128,
            tables.wide_fast_kind_128,
            tables.first_prefix_mask_128,
            tables.second_prefix_mask_128,
            tables.fast_simd_kinds,
        );
        // SAFETY: NEON is mandatory on AArch64.
        return unsafe {
            crate::simd_neon_pass2::compact_and_fill_non_trivia_with_ends_neon(
                input,
                starts,
                ends,
                kinds,
                resolve_fast,
                resolve_special,
            )
        };
    }

    #[cfg(target_arch = "x86_64")]
    if !input.bytes.starts_with(b"\xEF\xBB\xBF")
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
                input,
                starts,
                ends,
                kinds,
                tables,
                resolve_fast,
                resolve_special,
            )
        };
    }

    let _ = (tables, resolve_fast, resolve_special);
    compact_and_fill_non_trivia_generic(
        input.bytes,
        input.starts_masks,
        input.non_trivia_masks,
        input.non_trivia_count,
        starts,
        ends,
        kinds,
    )
}

#[inline(always)]
pub(crate) fn compact_and_fill_non_trivia_generic(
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
    let masks_pointer = starts_masks.as_ptr();
    let mask_count = starts_masks.len();
    for &start in starts.iter() {
        // SAFETY: Every compacted token start lies within `source_len`, so `start / 64 < mask_count`.
        let end = unsafe {
            next_boundary_offset_unchecked(masks_pointer, mask_count, start as usize, source_len)
        };
        ends.push(end as u32);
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
pub(crate) fn compact_and_fill_kinds(
    input: BitmaskInput<'_>,
    starts: &mut Vec<u32>,
    kinds: &mut Vec<u8>,
    fast_kind_with_special: &[u8; 256],
    tables: FastKindTables<'_>,
    resolve_fast: impl Fn(u64, usize, usize, u8) -> u8,
    resolve_special: impl FnMut(usize, usize, usize, u8) -> u8,
) -> usize {
    #[cfg(target_arch = "x86_64")]
    if !input.bytes.starts_with(b"\xEF\xBB\xBF")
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
                input,
                starts,
                kinds,
                tables,
                resolve_fast,
                resolve_special,
            )
        };
    }

    let BitmaskInput {
        bytes,
        starts_masks,
        token_count,
    } = input;
    compact_masks_into(starts_masks, token_count, starts);
    starts.push(bytes.len() as u32);
    assert!(starts.len() > token_count);

    let _ = (
        tables.fast_kind_128,
        tables.wide_fast_kind_128,
        tables.first_prefix_mask_128,
        tables.second_prefix_mask_128,
        tables.fast_simd_kinds,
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

/// Lean Stage-1-only 64-byte classification for `NonTriviaBitmaskIndex` and `SimdCompactOffsets`.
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

/// Reads a previously written `mask_storage[mask_index]` from reserved storage before
/// [`set_initialized_mask_count`].
#[inline(always)]
#[allow(clippy::ptr_arg)]
pub(crate) fn read_reserved_mask_slot(mask_storage: &Vec<u64>, mask_index: usize) -> u64 {
    debug_assert!(mask_index < mask_storage.capacity());
    // SAFETY: Caller reserved `chunk_count` capacity and wrote slot `mask_index`
    // via `write_reserved_mask_slot` before reading it.
    unsafe { *mask_storage.as_ptr().add(mask_index) }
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
            let mask_vector = _mm_set_epi64x(0, mask as i64);
            let ones = _mm_set_epi64x(0, -1i64);
            _mm_cvtsi128_si64(_mm_clmulepi64_si128::<0x00>(mask_vector, ones)) as u64
        }
    }
    #[cfg(not(any(
        all(target_arch = "aarch64", target_feature = "aes"),
        all(target_arch = "x86_64", target_feature = "pclmulqdq")
    )))]
    {
        let mut prefix_xor = mask;
        prefix_xor ^= prefix_xor << 1;
        prefix_xor ^= prefix_xor << 2;
        prefix_xor ^= prefix_xor << 4;
        prefix_xor ^= prefix_xor << 8;
        prefix_xor ^= prefix_xor << 16;
        prefix_xor ^= prefix_xor << 32;
        prefix_xor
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
    let out_pointer = starts_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= source.len()`, `starts_masks` has capacity for at least
    // `full_chunks` `u64`s, and `tier` was verified by `resolve_x86_simd_tier()`.
    unsafe {
        x86_64_impl::scan_run::<false>(
            tier,
            source,
            full_chunks,
            out_pointer,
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
    let out_pointer = starts_masks.as_mut_ptr();
    let non_trivia_pointer = non_trivia_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= source.len()`, both mask buffers have capacity for at least
    // `full_chunks` `u64`s, and `tier` was verified by `resolve_x86_simd_tier()`.
    unsafe {
        x86_64_impl::scan_run::<true>(
            tier,
            source,
            full_chunks,
            out_pointer,
            non_trivia_pointer,
            state,
        )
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
    let out_pointer = starts_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= bytes.len()` and `starts_masks` has capacity for at least
    // `full_chunks` `u64`s.
    unsafe { aarch64_impl::scan_fast_run_aarch64(source, full_chunks, out_pointer, state) }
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
    let out_pointer = starts_masks.as_mut_ptr();
    let non_trivia_pointer = non_trivia_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= source.len()` and both mask buffers have capacity for at least
    // `full_chunks` `u64`s.
    unsafe {
        aarch64_impl::scan_fast_run_aarch64_with_non_trivia(
            source,
            full_chunks,
            out_pointer,
            non_trivia_pointer,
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
    let out_pointer = starts_masks.as_mut_ptr();
    // SAFETY: `full_chunks * 64 <= bytes.len()` and `starts_masks` has capacity for at least
    // `full_chunks` `u64`s.
    unsafe { aarch64_impl::scan_special_run_aarch64(source, full_chunks, out_pointer, state) }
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
        let write_pointer = out.as_mut_ptr().add(base_len);
        let written = compact_masks_raw(masks, 0, write_pointer);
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

/// Find the first occurrence of `first_byte` or `second_byte` in `bytes`.
#[inline]
pub(crate) fn find_byte2(first_byte: u8, second_byte: u8, bytes: &[u8]) -> Option<usize> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_impl::find_byte2(first_byte, second_byte, bytes) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::find_byte2(first_byte, second_byte, bytes)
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

/// Find the first occurrence of `first_byte`, `second_byte`, `third_byte`, or `fourth_byte` in `bytes`.
#[inline]
pub(crate) fn find_byte4(
    first_byte: u8,
    second_byte: u8,
    third_byte: u8,
    fourth_byte: u8,
    bytes: &[u8],
) -> Option<usize> {
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        // SAFETY: NEON is mandatory on AArch64.
        unsafe { aarch64_impl::find_byte4(first_byte, second_byte, third_byte, fourth_byte, bytes) }
    }
    #[cfg(target_arch = "x86_64")]
    {
        x86_64_impl::find_byte4(first_byte, second_byte, third_byte, fourth_byte, bytes)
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
#[path = "aarch64.rs"]
mod aarch64_impl;

#[cfg(target_arch = "x86_64")]
#[path = "x86_64/mod.rs"]
mod x86_64_impl;

#[cfg(test)]
#[path = "scalar.rs"]
pub(crate) mod scalar_impl;
