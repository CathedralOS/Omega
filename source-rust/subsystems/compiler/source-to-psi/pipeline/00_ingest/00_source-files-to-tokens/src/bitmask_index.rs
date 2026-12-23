// Builds the Stage 00 1-bit/byte `BitmaskTokenIndex` over 64-byte chunks and provides
// the zero-allocation `BitmaskTokenCursor` that classifies token spans on demand.

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use source_text::Span;
use tokens::{CompactTokenKind, TokenKind};

use crate::compact_prefixes::{
    SPECIAL_WIDE_FIRST, WIDE_DISPATCH, classify_ident_or_keyword_compact,
    classify_punct_pair_compact, is_punctuation_pair,
};
use crate::{ByteScanner, LexError, is_identifier_continue, resolve_thread_count, simd};

/// Reusable scratch buffer for [`index_unit_bitmask_reusing`].
#[derive(Default)]
pub struct BitmaskTokenScratch {
    starts_masks: Vec<u64>,
}

/// Reusable scratch buffers for [`index_unit_non_trivia_bitmask_reusing`].
#[derive(Default)]
pub struct NonTriviaBitmaskScratch {
    starts_masks: Vec<u64>,
    non_trivia_masks: Vec<u64>,
}

/// Stage 00 dual-mask token index over a single Omega source unit (`2 bits/byte`:
/// `starts_masks` marks every token boundary for lossless spans; `non_trivia_masks`
/// clears whitespace and comment starts right inside the Stage 1 SIMD registers).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonTriviaBitmaskIndex<'source> {
    source: &'source str,
    starts_masks: Vec<u64>,
    non_trivia_masks: Vec<u64>,
    token_count: usize,
    non_trivia_count: usize,
}

impl<'source> NonTriviaBitmaskIndex<'source> {
    /// Returns the indexed source slice.
    #[inline(always)]
    pub fn source(&self) -> &'source str {
        self.source
    }

    /// Returns the exact total number of tokens (including trivia).
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.token_count
    }

    /// Returns the exact number of non-trivia tokens.
    #[inline(always)]
    pub fn non_trivia_len(&self) -> usize {
        self.non_trivia_count
    }

    /// Returns `true` when the source has zero tokens.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.token_count == 0
    }

    /// Returns the raw 64-byte-chunk token-start boundary bitmasks (`1 bit/byte`).
    #[inline(always)]
    pub fn starts_masks(&self) -> &[u64] {
        &self.starts_masks
    }

    /// Returns the raw 64-byte-chunk non-trivia token-start bitmasks (`1 bit/byte`).
    #[inline(always)]
    pub fn non_trivia_masks(&self) -> &[u64] {
        &self.non_trivia_masks
    }

    /// Returns the combined bitmask footprint in bytes (`2 bits/byte`).
    #[inline(always)]
    pub fn bitmask_bytes(&self) -> usize {
        (self.starts_masks.len() + self.non_trivia_masks.len()) * std::mem::size_of::<u64>()
    }

    /// Returns both backing `Vec<u64>` allocations to `scratch` for reuse across calls.
    #[inline(always)]
    pub fn recycle(mut self, scratch: &mut NonTriviaBitmaskScratch) {
        self.starts_masks.clear();
        self.non_trivia_masks.clear();
        scratch.starts_masks = self.starts_masks;
        scratch.non_trivia_masks = self.non_trivia_masks;
    }
}

/// Stage 00 structural token index over a single Omega source unit.
///
/// Every set bit in [`Self::starts_masks`] marks the exact byte start offset of a token in
/// `source`. Since Omega's token stream partitions `source` contiguously, any token's span is
/// `start_i .. start_{i + 1}` (with the last token ending at `source.len()`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitmaskTokenIndex<'source> {
    source: &'source str,
    starts_masks: Vec<u64>, // 1 bit per byte (`len == ceil(source.len() / 64)`); bit `i` marks token start `chunk * 64 + i`.
    token_count: usize,     // Exact popcount across `starts_masks`.
}

impl<'source> BitmaskTokenIndex<'source> {
    /// Returns the indexed source slice.
    #[inline(always)]
    pub fn source(&self) -> &'source str {
        self.source
    }

    /// Returns the exact number of tokens in the indexed source.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.token_count
    }

    /// Returns `true` when the source has zero tokens.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.token_count == 0
    }

    /// Returns the raw 64-byte-chunk token-start bitmasks (`1 bit/byte`).
    #[inline(always)]
    pub fn starts_masks(&self) -> &[u64] {
        &self.starts_masks
    }

    /// Returns the memory footprint of the bitmask stream in bytes (`starts_masks.len() * 8`).
    #[inline(always)]
    pub fn bitmask_bytes(&self) -> usize {
        self.starts_masks.len() * std::mem::size_of::<u64>()
    }

    /// Returns a zero-allocation streaming cursor yielding `(TokenKind, Span)` on demand.
    #[inline(always)]
    pub fn cursor(&self) -> BitmaskTokenCursor<'_, 'source> {
        BitmaskTokenCursor::new(self.source, &self.starts_masks)
    }

    /// Returns the backing `Vec<u64>` allocation to `scratch` for reuse across calls.
    #[inline(always)]
    pub fn recycle(mut self, scratch: &mut BitmaskTokenScratch) {
        self.starts_masks.clear();
        scratch.starts_masks = self.starts_masks;
    }
}

/// Zero-allocation streaming cursor over `(source, &BitmaskTokenIndex)`.
///
/// Advances straight through `starts_masks` via `trailing_zeros()` + `blsr` and resolves each
/// token's [`TokenKind`] on demand from `&source[start..end]`.
pub struct BitmaskTokenCursor<'mask_storage, 'source> {
    source: &'source str,
    masks: &'mask_storage [u64],
    next_chunk_index: usize,
    current_mask: u64,
    current_chunk_base: usize,
    // source.len() is the exclusive end and can never start a token.
    next_token_byte_offset: usize,
}

impl<'mask_storage, 'source> BitmaskTokenCursor<'mask_storage, 'source> {
    #[inline]
    fn new(source: &'source str, masks: &'mask_storage [u64]) -> Self {
        let mut cursor = Self {
            source,
            masks,
            next_chunk_index: 0,
            current_mask: 0,
            current_chunk_base: 0,
            next_token_byte_offset: source.len(),
        };
        cursor.next_token_byte_offset = cursor.pop_next_token_byte_offset();
        cursor
    }

    /// Skip empty chunks, then remove the lowest start bit. Padding bits in
    /// the final chunk are masked off once when the chunk loads.
    #[inline(always)]
    fn pop_next_token_byte_offset(&mut self) -> usize {
        while self.current_mask == 0 {
            let Some(&mask) = self.masks.get(self.next_chunk_index) else {
                return self.source.len();
            };
            let chunk_base = self.next_chunk_index * 64;
            self.next_chunk_index += 1;
            if chunk_base >= self.source.len() {
                return self.source.len();
            }
            let remaining = self.source.len() - chunk_base;
            self.current_chunk_base = chunk_base;
            self.current_mask = if remaining < 64 {
                mask & ((1u64 << remaining) - 1)
            } else {
                mask
            };
        }
        let bit_offset = self.current_mask.trailing_zeros() as usize;
        self.current_mask &= self.current_mask - 1;
        self.current_chunk_base + bit_offset
    }

    /// Reads the next `(CompactTokenKind, Span)` from the index without allocating.
    #[inline(always)]
    pub fn next_compact_token(&mut self) -> Option<(CompactTokenKind, Span)> {
        let start = self.next_token_byte_offset;
        if start == self.source.len() {
            return None;
        }
        let end = self.pop_next_token_byte_offset();
        self.next_token_byte_offset = end;
        let kind = classify_token_span_compact(self.source, self.source.as_bytes(), start, end);
        Some((kind, Span::new(start, end)))
    }

    /// Reads the next `(TokenKind, Span)` from the index without allocating.
    #[inline(always)]
    pub fn next_token(&mut self) -> Option<(TokenKind, Span)> {
        let (compact, span) = self.next_compact_token()?;
        Some((compact.to_token_kind(), span))
    }

    /// Decode one complete indexed string literal. Invalid spans and other
    /// token kinds leave the caller's buffer untouched.
    #[inline]
    pub fn decode_literal_bytes(&self, span: Span, decoded_bytes: &mut Vec<u8>) -> Option<()> {
        if self.source.as_bytes().get(span.start) != Some(&b'"') {
            return None;
        }

        // The caller can pass a span from anywhere, including a quote in a
        // comment. Seek to its start bit without moving the streaming cursor.
        let chunk_index = span.start / 64;
        let chunk_base = chunk_index * 64;
        let start_bit = 1u64 << (span.start % 64);
        let mut starts = *self.masks.get(chunk_index)?;
        let remaining = self.source.len().saturating_sub(chunk_base);
        if remaining < 64 {
            starts &= (1u64 << remaining) - 1;
        }
        if starts & start_bit == 0 {
            return None;
        }
        let through_start = start_bit | (start_bit - 1);
        let mut probe = Self {
            next_chunk_index: chunk_index + 1,
            current_mask: starts & !through_start,
            current_chunk_base: chunk_base,
            ..*self
        };
        if probe.pop_next_token_byte_offset() != span.end {
            return None;
        }
        ByteScanner::decode_literal_bytes(&self.source[span.start..span.end], decoded_bytes)
    }
}

impl Iterator for BitmaskTokenCursor<'_, '_> {
    type Item = (TokenKind, Span);

    #[inline(always)]
    fn next(&mut self) -> Option<Self::Item> {
        self.next_token()
    }
}

/// Reusable scratch pool for repeated multi-core bitmask indexing of a file corpus.
#[derive(Default)]
pub struct ParallelBitmaskScratch {
    slots: Vec<BitmaskTokenScratch>,
}

impl ParallelBitmaskScratch {
    /// Returns the number of retained per-file scratch buffers.
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` if no scratch buffers are retained.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Recycles a vector of [`BitmaskTokenIndex`]es back into this scratch pool.
    pub fn recycle(&mut self, indices: Vec<BitmaskTokenIndex<'_>>) {
        self.slots
            .resize_with(indices.len(), BitmaskTokenScratch::default);
        for (index, slot) in indices.into_iter().zip(self.slots.iter_mut()) {
            index.recycle(slot);
        }
    }
}

/// Scans `source` into 1-bit/byte 64-byte chunk token-start bitmasks in `starts_masks`
/// and returns the exact total token count.
pub(crate) fn scan_unit_bitmask_into(
    source: &str,
    starts_masks: &mut Vec<u64>,
) -> Result<usize, LexError> {
    starts_masks.clear();
    if source.is_empty() {
        return Ok(0);
    }
    let chunk_count = source.len().div_ceil(64);
    starts_masks.reserve(chunk_count);

    #[cfg(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    ))]
    let fast_scan_result = scan_bitmask_into_buf_fast(source, starts_masks);
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    let fast_scan_result: Result<Option<usize>, LexError> = compile_error!(
        "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
    );

    let scan_result = match fast_scan_result {
        Ok(None) => scan_split_radix_chunks(source, |chunk_index, mask| {
            simd::write_reserved_mask_slot(starts_masks, chunk_index, mask);
        }),
        Ok(Some(count)) => Ok(count),
        Err(error) => Err(error),
    };

    match scan_result {
        Ok(token_count) => {
            simd::set_initialized_mask_count(starts_masks, chunk_count);
            Ok(token_count)
        }
        Err(err) => {
            starts_masks.clear();
            Err(err)
        }
    }
}

/// Scans `source` into paired `starts_masks` and `non_trivia_masks` (`2 bits/byte`) and
/// returns `(total_token_count, non_trivia_token_count)`.
pub(crate) fn scan_unit_bitmask_and_non_trivia_into(
    source: &str,
    starts_masks: &mut Vec<u64>,
    non_trivia_masks: &mut Vec<u64>,
) -> Result<(usize, usize), LexError> {
    starts_masks.clear();
    non_trivia_masks.clear();
    if source.is_empty() {
        return Ok((0, 0));
    }
    let chunk_count = source.len().div_ceil(64);
    starts_masks.reserve(chunk_count);
    non_trivia_masks.reserve(chunk_count);

    #[cfg(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    ))]
    let fast_scan_result =
        scan_bitmask_and_non_trivia_into_buf_fast(source, starts_masks, non_trivia_masks);
    #[cfg(not(any(
        all(target_arch = "aarch64", target_endian = "little"),
        target_arch = "x86_64"
    )))]
    let fast_scan_result: Result<Option<(usize, usize)>, LexError> = compile_error!(
        "source-lexer requires aarch64 (NEON) or x86_64 SIMD; silent scalar fallbacks are forbidden"
    );

    let scan_result = match fast_scan_result {
        Ok(None) => {
            scan_split_radix_chunks_with_non_trivia(source, |chunk_index, mask, non_trivia| {
                simd::write_reserved_mask_slot(starts_masks, chunk_index, mask);
                simd::write_reserved_mask_slot(non_trivia_masks, chunk_index, non_trivia);
            })
        }
        Ok(Some(counts)) => Ok(counts),
        Err(error) => Err(error),
    };

    match scan_result {
        Ok((token_count, non_trivia_count)) => {
            simd::set_initialized_mask_count(starts_masks, chunk_count);
            simd::set_initialized_mask_count(non_trivia_masks, chunk_count);
            Ok((token_count, non_trivia_count))
        }
        Err(err) => {
            starts_masks.clear();
            non_trivia_masks.clear();
            Err(err)
        }
    }
}

/// Builds a 2-bit/byte [`NonTriviaBitmaskIndex`] for `source`, reusing `scratch`.
pub fn index_unit_non_trivia_bitmask_reusing<'source>(
    source: &'source str,
    scratch: &mut NonTriviaBitmaskScratch,
) -> Result<NonTriviaBitmaskIndex<'source>, LexError> {
    let mut starts_masks = std::mem::take(&mut scratch.starts_masks);
    let mut non_trivia_masks = std::mem::take(&mut scratch.non_trivia_masks);
    match scan_unit_bitmask_and_non_trivia_into(source, &mut starts_masks, &mut non_trivia_masks) {
        Ok((token_count, non_trivia_count)) => Ok(NonTriviaBitmaskIndex {
            source,
            starts_masks,
            non_trivia_masks,
            token_count,
            non_trivia_count,
        }),
        Err(err) => {
            scratch.starts_masks = starts_masks;
            scratch.non_trivia_masks = non_trivia_masks;
            Err(err)
        }
    }
}

#[cfg(test)]
#[derive(Clone, Copy, Debug)]
pub(crate) enum NonTriviaTestTier {
    Scalar,
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    Neon,
    #[cfg(target_arch = "x86_64")]
    X86(simd::X86SimdTier),
}

#[cfg(test)]
pub(crate) fn index_unit_non_trivia_bitmask_with_tier_for_test<'source>(
    source: &'source str,
    tier: NonTriviaTestTier,
    scratch: &mut NonTriviaBitmaskScratch,
) -> Result<NonTriviaBitmaskIndex<'source>, LexError> {
    let mut starts_masks = std::mem::take(&mut scratch.starts_masks);
    let mut non_trivia_masks = std::mem::take(&mut scratch.non_trivia_masks);
    starts_masks.clear();
    non_trivia_masks.clear();
    if source.is_empty() {
        return Ok(NonTriviaBitmaskIndex {
            source,
            starts_masks,
            non_trivia_masks,
            token_count: 0,
            non_trivia_count: 0,
        });
    }
    let chunk_count = source.len().div_ceil(64);
    starts_masks.reserve(chunk_count);
    non_trivia_masks.reserve(chunk_count);
    // Poison spare slots so any missing `non_trivia_masks` write fails loudly in tests.
    for slot in 0..chunk_count {
        simd::write_reserved_mask_slot(&mut starts_masks, slot, u64::MAX);
        simd::write_reserved_mask_slot(&mut non_trivia_masks, slot, u64::MAX);
    }
    let fast_scan_result = match tier {
        NonTriviaTestTier::Scalar => Ok(None),
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        NonTriviaTestTier::Neon => scan_bitmask_and_non_trivia_into_buf_with_tier(
            source,
            &mut starts_masks,
            &mut non_trivia_masks,
        ),
        #[cfg(target_arch = "x86_64")]
        NonTriviaTestTier::X86(x86_tier) => scan_bitmask_and_non_trivia_into_buf_with_tier(
            source,
            x86_tier,
            &mut starts_masks,
            &mut non_trivia_masks,
        ),
    };
    let scan_result = match fast_scan_result {
        Ok(None) => {
            scan_split_radix_chunks_with_non_trivia(source, |chunk_index, mask, non_trivia| {
                simd::write_reserved_mask_slot(&mut starts_masks, chunk_index, mask);
                simd::write_reserved_mask_slot(&mut non_trivia_masks, chunk_index, non_trivia);
            })
        }
        Ok(Some(counts)) => Ok(counts),
        Err(error) => Err(error),
    };
    match scan_result {
        Ok((token_count, non_trivia_count)) => {
            simd::set_initialized_mask_count(&mut starts_masks, chunk_count);
            simd::set_initialized_mask_count(&mut non_trivia_masks, chunk_count);
            Ok(NonTriviaBitmaskIndex {
                source,
                starts_masks,
                non_trivia_masks,
                token_count,
                non_trivia_count,
            })
        }
        Err(err) => {
            starts_masks.clear();
            non_trivia_masks.clear();
            scratch.starts_masks = starts_masks;
            scratch.non_trivia_masks = non_trivia_masks;
            Err(err)
        }
    }
}

/// Builds a 1-bit/byte [`BitmaskTokenIndex`] for `source`, reusing `scratch`.
pub fn index_unit_bitmask_reusing<'source>(
    source: &'source str,
    scratch: &mut BitmaskTokenScratch,
) -> Result<BitmaskTokenIndex<'source>, LexError> {
    let mut starts_masks = std::mem::take(&mut scratch.starts_masks);
    match scan_unit_bitmask_into(source, &mut starts_masks) {
        Ok(token_count) => Ok(BitmaskTokenIndex {
            source,
            starts_masks,
            token_count,
        }),
        Err(err) => {
            scratch.starts_masks = starts_masks;
            Err(err)
        }
    }
}

/// A binary or octal scan can stop before an ASCII decimal digit. Test the
/// candidate token starts with the scalar digit and suffix rules.
#[inline]
pub(crate) fn has_split_radix_in_chunk(source: &str, chunk_start: usize, starts: u64) -> bool {
    let rest = &source.as_bytes()[chunk_start..];
    let mut candidates = if let Some(block) = rest.first_chunk::<65>() {
        starts & simd::short_radix_prefix_mask(block)
    } else {
        let mut candidates = 0;
        for (offset, pair) in rest.windows(2).enumerate() {
            if simd::is_short_radix_prefix(pair[0], pair[1]) {
                candidates |= 1u64 << offset;
            }
        }
        candidates & starts
    };
    while candidates != 0 {
        let candidate = chunk_start + candidates.trailing_zeros() as usize;
        let mut scanner = ByteScanner::at(source, candidate + 1);
        scanner.scan_number(b'0');
        if source
            .as_bytes()
            .get(scanner.offset)
            .is_some_and(u8::is_ascii_digit)
        {
            return true;
        }
        candidates &= candidates - 1;
    }
    false
}

/// A radix digit can start a token in the middle of an identifier-class run. Scan
/// such sources in token order so the split also takes effect across chunk boundaries
/// and so later numeric suffixes and errors are resolved by the scalar scanner.
#[cold]
pub(crate) fn scan_split_radix_chunks(
    source: &str,
    mut emit_chunk: impl FnMut(usize, u64),
) -> Result<usize, LexError> {
    let (count, _) = scan_split_radix_chunks_with_non_trivia(source, |chunk_index, mask, _| {
        emit_chunk(chunk_index, mask);
    })?;
    Ok(count)
}

#[cold]
pub(crate) fn scan_split_radix_chunks_with_non_trivia(
    source: &str,
    mut emit_chunk: impl FnMut(usize, u64, u64),
) -> Result<(usize, usize), LexError> {
    let bytes = source.as_bytes();
    let mut scanner = ByteScanner::new(source);
    let mut chunk_idx = 0;
    let mut starts = 0;
    let mut non_trivia = 0;
    let mut count = 0;
    let mut non_trivia_count = 0;
    while scanner.offset < bytes.len() {
        let start = scanner.offset;
        while chunk_idx < start / 64 {
            emit_chunk(chunk_idx, starts, non_trivia);
            chunk_idx += 1;
            starts = 0;
            non_trivia = 0;
        }
        let bit = 1u64 << (start % 64);
        starts |= bit;
        count += 1;
        scanner.offset += 1;
        let is_trivia = if bytes[start] == b'"' {
            scanner.scan_quoted_validate(start)?;
            false
        } else {
            scanner.scan_token(start, bytes[start])?.is_trivia()
        };
        if !is_trivia {
            non_trivia |= bit;
            non_trivia_count += 1;
        }
    }
    while chunk_idx < bytes.len().div_ceil(64) {
        emit_chunk(chunk_idx, starts, non_trivia);
        chunk_idx += 1;
        starts = 0;
        non_trivia = 0;
    }
    Ok((count, non_trivia_count))
}

/// Runs the hoisted-register clean and special scanners over 64-byte chunks (AArch64 NEON
/// and x86-64 AVX-512 VBMI / AVX2+PCLMULQDQ). The masked bridge handles boundary carry,
/// overlapping operators, and rare cold chunks.
#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
fn scan_bitmask_into_buf_fast(
    source: &str,
    starts_masks: &mut Vec<u64>,
) -> Result<Option<usize>, LexError> {
    if source.starts_with('\u{feff}') {
        return Ok(None);
    }
    let bytes = source.as_bytes();
    let len = bytes.len();
    if len == 0 {
        return Ok(Some(0));
    }

    let full_chunks = len / 64;
    let mut state = simd::FastScanState::default();
    let mut pending_end: usize = 0;
    #[cfg(target_arch = "x86_64")]
    let x86_tier = simd::resolve_x86_simd_tier();

    while state.chunk_idx < full_chunks {
        // Skip any chunks completely covered by a multi-chunk `/*...*/` block comment or string.
        while state.chunk_idx < full_chunks && pending_end >= (state.chunk_idx + 1) * 64 {
            simd::write_reserved_mask_slot(starts_masks, state.chunk_idx, 0);
            state.previous_byte_class = 0;
            state.prev_byte = 0;
            state.chunk_idx += 1;
        }
        if state.chunk_idx >= full_chunks {
            break;
        }

        if pending_end <= state.chunk_idx * 64 {
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            {
                if (state.prev_in_string | state.prev_in_line_comment | state.prev_slash) == 0 {
                    let split_radix =
                        simd::scan_fast_run_aarch64(source, full_chunks, starts_masks, &mut state);
                    if split_radix {
                        return Ok(None);
                    }
                    if state.chunk_idx >= full_chunks {
                        break;
                    }
                }
                let before_special = state.chunk_idx;
                let split_radix =
                    simd::scan_special_run_aarch64(source, full_chunks, starts_masks, &mut state);
                if split_radix {
                    return Ok(None);
                }
                if state.chunk_idx >= full_chunks {
                    break;
                }
                if state.chunk_idx > before_special
                    && (state.prev_in_string | state.prev_in_line_comment | state.prev_slash) == 0
                {
                    continue;
                }
            }
            #[cfg(target_arch = "x86_64")]
            {
                let split_radix =
                    simd::scan_run_x86_64(x86_tier, source, full_chunks, starts_masks, &mut state);
                if split_radix {
                    return Ok(None);
                }
                if state.chunk_idx >= full_chunks {
                    break;
                }
            }
        }

        // Cold chunk at `state.chunk_idx`: bridge any carried string / comment / slash state
        // into `pending_end`, then resolve this single chunk via `process_masked_chunk`.
        let chunk_idx = state.chunk_idx;
        let chunk_start = chunk_idx * 64;
        let chunk_end = chunk_start + 64;

        if state.prev_in_string != 0 {
            let start_scan = if state.prev_escaped != 0 {
                chunk_start - 1
            } else {
                chunk_start
            };
            let mut sc = ByteScanner::at(source, start_scan);
            sc.scan_quoted_validate(state.open_string_start)?;
            pending_end = sc.offset;
            state.prev_in_string = 0;
            state.prev_escaped = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        } else if state.prev_in_line_comment != 0 {
            let rest = &bytes[chunk_start..];
            pending_end = chunk_start + crate::find_byte(b'\n', rest).unwrap_or(rest.len());
            state.prev_in_line_comment = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        } else if state.prev_slash != 0 {
            let prev_pos = chunk_start - 1;
            let mut sc = ByteScanner::at(source, chunk_start);
            let _ = sc.scan_token(prev_pos, b'/')?;
            pending_end = sc.offset;
            state.prev_slash = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        }

        if pending_end >= chunk_end {
            simd::write_reserved_mask_slot(starts_masks, chunk_idx, 0);
            state.previous_byte_class = 0;
            state.prev_byte = 0;
            state.chunk_idx += 1;
            continue;
        }

        let chunk: &[u8; 64] = bytes[chunk_start..chunk_end]
            .try_into()
            .expect("aligned 64-byte chunk");
        let m = simd::classify_chunk64_sol(chunk);
        let previous_whitespace_carry = (state.previous_byte_class & simd::CLS_WS) as u64;
        let previous_identifier_continuation_carry =
            ((state.previous_byte_class & simd::CLS_IDENT) >> 1) as u64;
        let previous_colon_carry = ((state.previous_byte_class & simd::CLS_COLON) >> 2) as u64;
        let previous_multibyte_punctuation_carry =
            ((state.previous_byte_class & simd::CLS_MM) >> 3) as u64;

        let boundary_mm =
            (previous_multibyte_punctuation_carry & ((m.maybe_multi | m.ident_cont) & 1)) != 0
                && (is_maybe_multi_non_colon(bytes[chunk_start])
                    || (bytes[chunk_start - 1] == b'.' && bytes[chunk_start].is_ascii_digit()));
        let boundary_float = (previous_identifier_continuation_carry & (m.maybe_multi & 1)) != 0
            && matches!(bytes[chunk_start], b'.' | b'+' | b'-');

        let (
            starts,
            next_whitespace_carry,
            next_identifier_continuation_carry,
            next_multibyte_punctuation_carry,
            next_colon_carry,
        ) = process_masked_chunk(
            source,
            chunk_start,
            chunk,
            m,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_colon_carry,
            boundary_mm,
            boundary_float,
            &mut pending_end,
        )?;
        if m.has_digit && has_split_radix_in_chunk(source, chunk_start, starts) {
            return Ok(None);
        }
        simd::write_reserved_mask_slot(starts_masks, chunk_idx, starts);
        state.token_count += starts.count_ones() as usize;
        if (next_whitespace_carry
            | next_identifier_continuation_carry
            | next_multibyte_punctuation_carry
            | next_colon_carry)
            != 0
        {
            let last_b = bytes[chunk_end - 1];
            state.prev_byte = last_b;
            state.previous_byte_class = simd::ascii_class_byte(last_b);
        } else {
            state.prev_byte = 0;
            state.previous_byte_class = 0;
        }
        state.chunk_idx += 1;
    }

    // Bridge any active string/comment/slash carry at the boundary before the tail chunk (or EOF).
    let tail_start = full_chunks * 64;
    if state.prev_in_string != 0 {
        let start_scan = if state.prev_escaped != 0 {
            tail_start - 1
        } else {
            tail_start
        };
        let mut sc = ByteScanner::at(source, start_scan);
        sc.scan_quoted_validate(state.open_string_start)?;
        pending_end = sc.offset;
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    } else if state.prev_in_line_comment != 0 {
        let rest = &bytes[tail_start..];
        pending_end = tail_start + crate::find_byte(b'\n', rest).unwrap_or(rest.len());
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    } else if state.prev_slash != 0 {
        let prev_pos = tail_start - 1;
        let mut sc = ByteScanner::at(source, tail_start);
        let _ = sc.scan_token(prev_pos, b'/')?;
        pending_end = sc.offset;
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    }

    if tail_start < len {
        let previous_whitespace_carry = (state.previous_byte_class & simd::CLS_WS) as u64;
        let previous_identifier_continuation_carry =
            ((state.previous_byte_class & simd::CLS_IDENT) >> 1) as u64;
        let previous_punctuation_or_colon_carry =
            (((state.previous_byte_class & simd::CLS_MM) >> 3)
                | ((state.previous_byte_class & simd::CLS_COLON) >> 2)) as u64;
        let (starts, _, _, _) = scan_tail_chunk(
            source,
            tail_start,
            len,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_punctuation_or_colon_carry,
            &mut pending_end,
        )?;
        state.token_count += starts.count_ones() as usize;
        simd::write_reserved_mask_slot(starts_masks, full_chunks, starts);
    }

    Ok(Some(state.token_count))
}

/// Builds [`BitmaskTokenIndex`] values on the reusable Rayon pool, preserving
/// input order and reporting the earliest failing file.
///
/// Pass `threads == 0` to use `std::thread::available_parallelism()`.
pub fn index_units_bitmask_parallel<'source>(
    sources: &[&'source str],
    threads: usize,
) -> Result<Vec<BitmaskTokenIndex<'source>>, (usize, LexError)> {
    let mut scratch = ParallelBitmaskScratch::default();
    index_units_bitmask_parallel_reusing(sources, threads, &mut scratch)
}

/// Builds [`BitmaskTokenIndex`] values for a batch of sources in parallel, reusing
/// pre-allocated per-file buffers. Idle workers take the next byte batch from a shared queue.
/// The requested thread count bounds concurrent jobs on the Rayon pool.
///
/// Pass `threads == 0` to use `std::thread::available_parallelism()`.
pub fn index_units_bitmask_parallel_reusing<'source>(
    sources: &[&'source str],
    threads: usize,
    scratch: &mut ParallelBitmaskScratch,
) -> Result<Vec<BitmaskTokenIndex<'source>>, (usize, LexError)> {
    let count = sources.len();
    if count == 0 {
        return Ok(Vec::new());
    }

    let requested = resolve_thread_count(threads, count);
    let worker_count = if requested == 1 {
        1
    } else {
        requested.min(rayon_core::current_num_threads())
    };
    if scratch.slots.len() < count {
        scratch
            .slots
            .resize_with(count, BitmaskTokenScratch::default);
    }

    if worker_count <= 1 {
        let mut out = Vec::with_capacity(count);
        for (source_index, &source) in sources.iter().enumerate() {
            match index_unit_bitmask_reusing(source, &mut scratch.slots[source_index]) {
                Ok(index) => out.push(index),
                Err(err) => {
                    for (index, slot) in out.into_iter().zip(&mut scratch.slots) {
                        index.recycle(slot);
                    }
                    return Err((source_index, err));
                }
            }
        }
        return Ok(out);
    }

    // Claim about eight byte batches per worker so a worker that finishes early can
    // take more files. A large file always forms a batch of at least one file.
    let total_bytes: usize = sources.iter().map(|source| source.len().max(1)).sum();
    let target_batch_byte_count = total_bytes.div_ceil(worker_count.saturating_mul(8));
    let mut results = Vec::with_capacity(count);
    results.resize_with(count, || None);
    let remaining = Mutex::new((0, &mut scratch.slots[..count], results.as_mut_slice()));
    let earliest_error_source_index = AtomicUsize::new(count);

    // Batches are issued in input order. An error can stop later files while
    // every in-flight file before it still gets a chance to report its error.
    rayon_core::scope(|scope| {
        for _ in 0..worker_count {
            scope.spawn(|_| {
                loop {
                    let (first_source_index, slots, results) = {
                        let mut remaining = remaining.lock().expect("bitmask work queue poisoned");
                        let (first_source_index, slots, results) = &mut *remaining;
                        if *first_source_index
                            >= earliest_error_source_index.load(Ordering::Relaxed)
                        {
                            break;
                        }

                        let mut batch_byte_count = 0;
                        let mut end_source_index = *first_source_index;
                        for source in &sources[*first_source_index..] {
                            batch_byte_count += source.len().max(1);
                            end_source_index += 1;
                            if batch_byte_count >= target_batch_byte_count {
                                break;
                            }
                        }
                        let batch_source_count = end_source_index - *first_source_index;
                        let (batch_slots, remaining_slots) =
                            std::mem::take(slots).split_at_mut(batch_source_count);
                        let (batch_results, remaining_results) =
                            std::mem::take(results).split_at_mut(batch_source_count);
                        *slots = remaining_slots;
                        *results = remaining_results;
                        (
                            std::mem::replace(first_source_index, end_source_index),
                            batch_slots,
                            batch_results,
                        )
                    };

                    for (offset, (slot, result)) in slots.iter_mut().zip(results).enumerate() {
                        let source_index = first_source_index + offset;
                        if source_index >= earliest_error_source_index.load(Ordering::Relaxed) {
                            break;
                        }
                        let scanned = index_unit_bitmask_reusing(sources[source_index], slot);
                        if scanned.is_err() {
                            earliest_error_source_index.fetch_min(source_index, Ordering::Relaxed);
                        }
                        *result = Some(scanned);
                    }
                }
            });
        }
    });

    let first_error_source_index = earliest_error_source_index.into_inner();
    if first_error_source_index < count {
        let error = results[first_error_source_index]
            .take()
            .unwrap()
            .unwrap_err();
        for (result, slot) in results.into_iter().zip(&mut scratch.slots) {
            if let Some(Ok(index)) = result {
                index.recycle(slot);
            }
        }
        return Err((first_error_source_index, error));
    }

    Ok(results
        .into_iter()
        .map(|result| {
            result
                .expect("every source indexed")
                .expect("checked for errors")
        })
        .collect())
}

/// Emit one contiguous range per worker without storing a second work list.
/// Empty sources still cost one byte. Reserve one source for each later worker.
pub(crate) fn byte_balanced_ranges<'batch>(
    sources: &'batch [&str],
    worker_count: usize,
) -> impl ExactSizeIterator<Item = std::ops::Range<usize>> + 'batch {
    let workers = worker_count.max(1).min(sources.len());
    let mut remaining_bytes = sources.iter().fold(0usize, |total, source| {
        total.saturating_add(source.len().max(1))
    });
    let mut next_source = 0;
    (0..workers).map(move |worker_index| {
        let remaining_workers = workers - worker_index;
        let first = next_source;
        if remaining_workers == 1 {
            return first..sources.len();
        }

        let target = remaining_bytes / remaining_workers;
        let end_limit = sources.len() - (remaining_workers - 1);
        let mut batch_bytes = 0usize;
        while next_source < end_limit {
            let combined_bytes = batch_bytes.saturating_add(sources[next_source].len().max(1));
            // Include the next source on a tie. Always take at least one.
            if next_source > first
                && combined_bytes.saturating_sub(target) > target.saturating_sub(batch_bytes)
            {
                break;
            }
            batch_bytes = combined_bytes;
            next_source += 1;
            if batch_bytes >= target {
                break;
            }
        }
        remaining_bytes = remaining_bytes.saturating_sub(batch_bytes);
        first..next_source
    })
}

#[cold]
#[inline(never)]
fn fixup_colon_runs(mut col: u64, starts: &mut u64) {
    while col != 0 {
        let p = col.trailing_zeros() as usize;
        if p + 1 < 64 && ((col >> (p + 1)) & 1) != 0 {
            *starts &= !(1u64 << (p + 1));
            col &= !(3u64 << p);
        } else {
            col &= col - 1;
        }
    }
}

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
fn scan_bitmask_and_non_trivia_into_buf_fast(
    source: &str,
    starts_masks: &mut Vec<u64>,
    non_trivia_masks: &mut Vec<u64>,
) -> Result<Option<(usize, usize)>, LexError> {
    #[cfg(target_arch = "x86_64")]
    {
        scan_bitmask_and_non_trivia_into_buf_with_tier(
            source,
            simd::resolve_x86_simd_tier(),
            starts_masks,
            non_trivia_masks,
        )
    }
    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    {
        scan_bitmask_and_non_trivia_into_buf_with_tier(source, starts_masks, non_trivia_masks)
    }
}

#[cfg(any(
    all(target_arch = "aarch64", target_endian = "little"),
    target_arch = "x86_64"
))]
pub(crate) fn scan_bitmask_and_non_trivia_into_buf_with_tier(
    source: &str,
    #[cfg(target_arch = "x86_64")] x86_tier: simd::X86SimdTier,
    starts_masks: &mut Vec<u64>,
    non_trivia_masks: &mut Vec<u64>,
) -> Result<Option<(usize, usize)>, LexError> {
    if source.starts_with('\u{feff}') {
        return Ok(None);
    }
    let bytes = source.as_bytes();
    let len = bytes.len();
    if len == 0 {
        return Ok(Some((0, 0)));
    }

    let full_chunks = len / 64;
    let mut state = simd::FastScanState::default();
    let mut pending_end: usize = 0;

    while state.chunk_idx < full_chunks {
        while state.chunk_idx < full_chunks && pending_end >= (state.chunk_idx + 1) * 64 {
            simd::write_reserved_mask_slot(starts_masks, state.chunk_idx, 0);
            simd::write_reserved_mask_slot(non_trivia_masks, state.chunk_idx, 0);
            state.previous_byte_class = 0;
            state.prev_byte = 0;
            state.chunk_idx += 1;
        }
        if state.chunk_idx >= full_chunks {
            break;
        }

        if pending_end <= state.chunk_idx * 64 {
            #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
            let split_radix = simd::scan_fast_run_aarch64_with_non_trivia(
                source,
                full_chunks,
                starts_masks,
                non_trivia_masks,
                &mut state,
            );
            #[cfg(target_arch = "x86_64")]
            let split_radix = simd::scan_run_x86_64_with_non_trivia(
                x86_tier,
                source,
                full_chunks,
                starts_masks,
                non_trivia_masks,
                &mut state,
            );
            if split_radix {
                return Ok(None);
            }
            if state.chunk_idx >= full_chunks {
                break;
            }
        }

        let chunk_idx = state.chunk_idx;
        let chunk_start = chunk_idx * 64;
        let chunk_end = chunk_start + 64;

        if state.prev_in_string != 0 {
            let start_scan = if state.prev_escaped != 0 {
                chunk_start - 1
            } else {
                chunk_start
            };
            let mut sc = ByteScanner::at(source, start_scan);
            sc.scan_quoted_validate(state.open_string_start)?;
            pending_end = sc.offset;
            state.prev_in_string = 0;
            state.prev_escaped = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        } else if state.prev_in_line_comment != 0 {
            let rest = &bytes[chunk_start..];
            pending_end = chunk_start + crate::find_byte(b'\n', rest).unwrap_or(rest.len());
            state.prev_in_line_comment = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        } else if state.prev_slash != 0 {
            let prev_pos = chunk_start - 1;
            let mut sc = ByteScanner::at(source, chunk_start);
            let _ = sc.scan_token(prev_pos, b'/')?;
            pending_end = sc.offset;
            state.prev_slash = 0;
            state.previous_byte_class = 0;
            state.prev_byte = 0;
        }

        if pending_end >= chunk_end {
            simd::write_reserved_mask_slot(starts_masks, chunk_idx, 0);
            simd::write_reserved_mask_slot(non_trivia_masks, chunk_idx, 0);
            state.previous_byte_class = 0;
            state.prev_byte = 0;
            state.chunk_idx += 1;
            continue;
        }

        let chunk: &[u8; 64] = bytes[chunk_start..chunk_end]
            .try_into()
            .expect("aligned 64-byte chunk");
        let m = simd::classify_chunk64_sol(chunk);
        let previous_whitespace_carry = (state.previous_byte_class & simd::CLS_WS) as u64;
        let previous_identifier_continuation_carry =
            ((state.previous_byte_class & simd::CLS_IDENT) >> 1) as u64;
        let previous_colon_carry = ((state.previous_byte_class & simd::CLS_COLON) >> 2) as u64;
        let previous_multibyte_punctuation_carry =
            ((state.previous_byte_class & simd::CLS_MM) >> 3) as u64;

        let boundary_mm =
            (previous_multibyte_punctuation_carry & ((m.maybe_multi | m.ident_cont) & 1)) != 0
                && (is_maybe_multi_non_colon(bytes[chunk_start])
                    || (bytes[chunk_start - 1] == b'.' && bytes[chunk_start].is_ascii_digit()));
        let boundary_float = (previous_identifier_continuation_carry & (m.maybe_multi & 1)) != 0
            && matches!(bytes[chunk_start], b'.' | b'+' | b'-');

        let (
            starts,
            non_trivia,
            next_whitespace_carry,
            next_identifier_continuation_carry,
            next_multibyte_punctuation_carry,
            next_colon_carry,
        ) = process_masked_chunk_with_non_trivia(
            source,
            chunk_start,
            chunk,
            m,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_colon_carry,
            boundary_mm,
            boundary_float,
            &mut pending_end,
        )?;
        if m.has_digit && has_split_radix_in_chunk(source, chunk_start, starts) {
            return Ok(None);
        }
        simd::write_reserved_mask_slot(starts_masks, chunk_idx, starts);
        simd::write_reserved_mask_slot(non_trivia_masks, chunk_idx, non_trivia);
        state.token_count += starts.count_ones() as usize;
        state.non_trivia_count += non_trivia.count_ones() as usize;
        if (next_whitespace_carry
            | next_identifier_continuation_carry
            | next_multibyte_punctuation_carry
            | next_colon_carry)
            != 0
        {
            let last_b = bytes[chunk_end - 1];
            state.prev_byte = last_b;
            state.previous_byte_class = simd::ascii_class_byte(last_b);
        } else {
            state.prev_byte = 0;
            state.previous_byte_class = 0;
        }
        state.chunk_idx += 1;
    }

    let tail_start = full_chunks * 64;
    if state.prev_in_string != 0 {
        let start_scan = if state.prev_escaped != 0 {
            tail_start - 1
        } else {
            tail_start
        };
        let mut sc = ByteScanner::at(source, start_scan);
        sc.scan_quoted_validate(state.open_string_start)?;
        pending_end = sc.offset;
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    } else if state.prev_in_line_comment != 0 {
        let rest = &bytes[tail_start..];
        pending_end = tail_start + crate::find_byte(b'\n', rest).unwrap_or(rest.len());
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    } else if state.prev_slash != 0 {
        let prev_pos = tail_start - 1;
        let mut sc = ByteScanner::at(source, tail_start);
        let _ = sc.scan_token(prev_pos, b'/')?;
        pending_end = sc.offset;
        state.previous_byte_class = 0;
        state.prev_byte = 0;
    }

    if tail_start < len {
        let previous_whitespace_carry = (state.previous_byte_class & simd::CLS_WS) as u64;
        let previous_identifier_continuation_carry =
            ((state.previous_byte_class & simd::CLS_IDENT) >> 1) as u64;
        let previous_punctuation_or_colon_carry =
            (((state.previous_byte_class & simd::CLS_MM) >> 3)
                | ((state.previous_byte_class & simd::CLS_COLON) >> 2)) as u64;
        let (starts, non_trivia, _, _, _) = scan_tail_chunk_with_non_trivia(
            source,
            tail_start,
            len,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_punctuation_or_colon_carry,
            &mut pending_end,
        )?;
        state.token_count += starts.count_ones() as usize;
        state.non_trivia_count += non_trivia.count_ones() as usize;
        simd::write_reserved_mask_slot(starts_masks, full_chunks, starts);
        simd::write_reserved_mask_slot(non_trivia_masks, full_chunks, non_trivia);
    }

    Ok(Some((state.token_count, state.non_trivia_count)))
}

#[cold]
#[inline(never)]
fn process_masked_chunk(
    source: &str,
    chunk_start: usize,
    chunk: &[u8; 64],
    m: simd::SolChunkMasks,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_colon_carry: u64,
    boundary_mm: bool,
    boundary_float: bool,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64, u64), LexError> {
    let (starts, _, ws, id, mm, col) = process_masked_chunk_with_non_trivia(
        source,
        chunk_start,
        chunk,
        m,
        previous_whitespace_carry,
        previous_identifier_continuation_carry,
        previous_colon_carry,
        boundary_mm,
        boundary_float,
        pending_end,
    )?;
    Ok((starts, ws, id, mm, col))
}

#[cold]
#[inline(never)]
fn process_masked_chunk_with_non_trivia(
    source: &str,
    chunk_start: usize,
    chunk: &[u8; 64],
    m: simd::SolChunkMasks,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_colon_carry: u64,
    boundary_mm: bool,
    boundary_float: bool,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64, u64, u64), LexError> {
    let bytes = source.as_bytes();
    let chunk_end = chunk_start + 64;

    // Step 1: Resolve any token crossing in from `chunk_start - 1`.
    let resume_bit = if *pending_end > chunk_start {
        *pending_end - chunk_start
    } else if boundary_mm {
        let prev_pos = chunk_start - 1;
        let mut sc = ByteScanner::at(source, prev_pos + 1);
        let _ = sc.scan_token(prev_pos, bytes[prev_pos])?;
        if sc.offset >= chunk_end {
            *pending_end = sc.offset;
            return Ok((0, 0, 0, 0, 0, 0));
        }
        sc.offset.saturating_sub(chunk_start)
    } else if boundary_float {
        let mut tok_start = chunk_start - 1;
        while tok_start > 0 && is_identifier_continue(bytes[tok_start - 1]) {
            tok_start -= 1;
        }
        if bytes[tok_start].is_ascii_digit() {
            let mut sc = ByteScanner::at(source, tok_start + 1);
            sc.scan_number(bytes[tok_start]);
            if sc.offset >= chunk_end {
                *pending_end = sc.offset;
                return Ok((0, 0, 0, 0, 0, 0));
            }
            sc.offset.saturating_sub(chunk_start)
        } else {
            0
        }
    } else {
        0
    };

    // Step 2: Mask out `< resume_bit` and any complex spans (`//`, `/*...*/`, `"..."`, `/`, `#`).
    let mut mask_out = if resume_bit == 0 {
        0u64
    } else {
        (1u64 << resume_bit) - 1
    };
    let mut complex_starts = 0u64;
    let mut comment_starts = 0u64;

    if m.has_complex {
        let mut rem = simd::complex_mask64(chunk) & !mask_out;
        while rem != 0 {
            let p = rem.trailing_zeros() as usize;
            let abs = chunk_start + p;
            let b = bytes[abs];
            match b {
                b'/' => {
                    complex_starts |= 1u64 << p;
                    match bytes.get(abs + 1).copied() {
                        Some(b'/') => {
                            comment_starts |= 1u64 << p;
                            let rest = &bytes[abs + 2..];
                            let end = abs + 2 + crate::find_byte(b'\n', rest).unwrap_or(rest.len());
                            let hi = end.min(chunk_end) - chunk_start;
                            mask_out |= bit_range(p, hi);
                            if end >= chunk_end {
                                *pending_end = end;
                                break;
                            }
                            rem &= u64::MAX << hi;
                        }
                        Some(b'*') => {
                            comment_starts |= 1u64 << p;
                            let mut sc = ByteScanner::at(source, abs + 2);
                            sc.scan_block_comment(abs)?;
                            let end = sc.offset;
                            let hi = end.min(chunk_end) - chunk_start;
                            mask_out |= bit_range(p, hi);
                            if end >= chunk_end {
                                *pending_end = end;
                                break;
                            }
                            rem &= u64::MAX << hi;
                        }
                        Some(b'%' | b'|' | b'!' | b'=') => {
                            let end = abs + 2;
                            let hi = end.min(chunk_end) - chunk_start;
                            mask_out |= bit_range(p, hi);
                            if end >= chunk_end {
                                *pending_end = end;
                                break;
                            }
                            rem &= u64::MAX << hi;
                        }
                        _ => {
                            mask_out |= 1u64 << p;
                            rem &= rem - 1;
                        }
                    }
                }
                b'"' => {
                    // Reject `r"` or `r###"` raw strings with the exact `r..quote+1` span.
                    if abs > 0 && matches!(bytes[abs - 1], b'r' | b'#') {
                        let mut q = abs;
                        while q > 0 && bytes[q - 1] == b'#' {
                            q -= 1;
                        }
                        if q > 0
                            && bytes[q - 1] == b'r'
                            && (q == 1 || !is_identifier_continue(bytes[q - 2]))
                        {
                            return Err(LexError::outside_lexical_profile(Span::new(
                                q - 1,
                                abs + 1,
                            )));
                        }
                    }
                    complex_starts |= 1u64 << p;
                    let mut sc = ByteScanner::at(source, abs + 1);
                    sc.scan_quoted_validate(abs)?;
                    let end = sc.offset;
                    let hi = end.min(chunk_end) - chunk_start;
                    mask_out |= bit_range(p, hi);
                    if end >= chunk_end {
                        *pending_end = end;
                        break;
                    }
                    rem &= u64::MAX << hi;
                }
                b'#' => {
                    if abs > 0
                        && bytes[abs - 1] == b'r'
                        && (abs == 1 || !is_identifier_continue(bytes[abs - 2]))
                    {
                        let sc = ByteScanner::at(source, abs);
                        if let Some(raw_end) = sc.raw_quote_end() {
                            return Err(LexError::outside_lexical_profile(Span::new(
                                abs - 1,
                                raw_end,
                            )));
                        }
                    }
                    complex_starts |= 1u64 << p;
                    mask_out |= 1u64 << p;
                    rem &= rem - 1;
                }
                _ => {
                    let character = source[abs..].chars().next().unwrap();
                    return Err(LexError::outside_lexical_profile(Span::new(
                        abs,
                        abs + character.len_utf8(),
                    )));
                }
            }
        }
    }

    // Step 3: Run the exact same SIMD start formula on all active (unmasked) bytes.
    let active = !mask_out;
    let ws = m.ws & active;
    let id = m.ident_cont & active;
    let mm = m.maybe_multi & active;
    let col = m.colon & active;

    let active_whitespace_carry = if (active & 1) != 0 {
        previous_whitespace_carry
    } else {
        0
    };
    let active_identifier_continuation_carry = if (active & 1) != 0 {
        previous_identifier_continuation_carry
    } else {
        0
    };
    let active_colon_carry = if (active & 1) != 0 {
        previous_colon_carry
    } else {
        0
    };
    let ws_starts = ws & !((ws << 1) | active_whitespace_carry);
    let id_starts = id & !((id << 1) | active_identifier_continuation_carry);
    let mut starts = ((ws_starts | id_starts | !(ws | id)) & active) | complex_starts;

    let col_merged_0 = active_colon_carry & (col & 1);
    starts &= !col_merged_0;
    let eff_colon = col & !col_merged_0;
    let cc = eff_colon & (eff_colon >> 1);
    if (cc & (cc >> 1)) == 0 {
        starts &= !(cc << 1);
    } else {
        fixup_colon_runs(eff_colon, &mut starts);
    }

    let mm_pair = mm & (mm >> 1);
    if mm_pair != 0 {
        fixup_mm_pairs(bytes, chunk_start, mm_pair, &mut starts, pending_end);
    }

    if m.has_digit && (mm & ((id >> 1) | (id << 1))) != 0 {
        fixup_floats_in_chunk(source, chunk_start, id, mm, &mut starts, pending_end);
    }

    let non_trivia = starts & !(ws | comment_starts);
    if *pending_end > chunk_end {
        Ok((starts, non_trivia, 0, 0, 0, 0))
    } else {
        Ok((
            starts,
            non_trivia,
            ws >> 63,
            id >> 63,
            (mm & starts) >> 63,
            (col & starts) >> 63,
        ))
    }
}

#[inline(always)]
fn bit_range(lo: usize, hi: usize) -> u64 {
    debug_assert!(lo <= hi && hi <= 64);
    let len = hi - lo;
    if len == 0 {
        0
    } else if len >= 64 {
        u64::MAX
    } else {
        ((1u64 << len) - 1) << lo
    }
}

#[inline(always)]
fn fixup_mm_pairs(
    bytes: &[u8],
    chunk_start: usize,
    mut pm: u64,
    starts: &mut u64,
    pending_end: &mut usize,
) {
    while pm != 0 {
        let punctuation_offset = pm.trailing_zeros() as usize;
        let punctuation_byte_index = chunk_start + punctuation_offset;
        let punctuation_word = u16::from_le_bytes([
            bytes[punctuation_byte_index],
            bytes[punctuation_byte_index + 1],
        ]);
        let is_pair = is_punctuation_pair(punctuation_word);
        if is_pair {
            *starts &= !(1u64 << (punctuation_offset + 1));
            pm &= !(1u64 << (punctuation_offset + 1));
        } else if punctuation_word == u16::from_le_bytes(*b"..") {
            *starts &= !(1u64 << (punctuation_offset + 1));
            pm &= !(1u64 << (punctuation_offset + 1));
            if bytes.get(punctuation_byte_index + 2) == Some(&b'=') {
                if punctuation_offset + 2 < 64 {
                    *starts &= !(1u64 << (punctuation_offset + 2));
                    pm &= !(1u64 << (punctuation_offset + 2));
                } else {
                    *pending_end = punctuation_byte_index + 3;
                }
            }
        } else if punctuation_word == u16::from_le_bytes(*b"<<") {
            *starts &= !(1u64 << (punctuation_offset + 1));
            pm &= !(1u64 << (punctuation_offset + 1));
            if matches!(
                bytes.get(punctuation_byte_index + 2),
                Some(b'%' | b'|' | b'!')
            ) {
                if punctuation_offset + 2 < 64 {
                    *starts &= !(1u64 << (punctuation_offset + 2));
                    pm &= !(1u64 << (punctuation_offset + 2));
                } else {
                    *pending_end = punctuation_byte_index + 3;
                }
            }
        }
        pm &= pm - 1;
    }
}

#[inline(always)]
fn is_maybe_multi_non_colon(b: u8) -> bool {
    matches!(
        b,
        b'&' | b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.'
    )
}

#[cold]
#[inline(never)]
fn fixup_floats_in_chunk(
    source: &str,
    chunk_start: usize,
    ident_cont: u64,
    float_punct: u64,
    starts: &mut u64,
    pending_end: &mut usize,
) {
    let bytes = source.as_bytes();
    let chunk_end = chunk_start + 64;
    let mut candidates = float_punct & ((ident_cont >> 1) | (ident_cont << 1));

    while candidates != 0 {
        let p = candidates.trailing_zeros() as usize;
        candidates &= candidates - 1;
        let abs = chunk_start + p;
        let b = bytes[abs];
        if b != b'.' && b != b'+' && b != b'-' {
            continue;
        }
        if ((*starts >> p) & 1) == 0 {
            continue;
        }
        if b == b'.' {
            let mut tok_start = abs;
            while tok_start > 0 && is_identifier_continue(bytes[tok_start - 1]) {
                tok_start -= 1;
            }
            if tok_start < abs && bytes[tok_start].is_ascii_digit() {
                let mut sc = ByteScanner::at(source, tok_start + 1);
                sc.scan_number(bytes[tok_start]);
                if sc.offset > abs {
                    clear_range_in_chunk(
                        chunk_start,
                        chunk_end,
                        abs,
                        sc.offset,
                        starts,
                        pending_end,
                    );
                    continue;
                }
            }
            if bytes.get(abs + 1).is_some_and(u8::is_ascii_digit) {
                let mut sc = ByteScanner::at(source, abs + 1);
                sc.scan_number(b'.');
                if sc.offset > abs + 1 {
                    clear_range_in_chunk(
                        chunk_start,
                        chunk_end,
                        abs + 1,
                        sc.offset,
                        starts,
                        pending_end,
                    );
                }
            }
        } else if abs > 0 && matches!(bytes[abs - 1], b'e' | b'E') {
            let mut tok_start = abs - 1;
            while tok_start > 0 && is_identifier_continue(bytes[tok_start - 1]) {
                tok_start -= 1;
            }
            if bytes[tok_start].is_ascii_digit() {
                let mut sc = ByteScanner::at(source, tok_start + 1);
                sc.scan_number(bytes[tok_start]);
                if sc.offset > abs {
                    clear_range_in_chunk(
                        chunk_start,
                        chunk_end,
                        abs,
                        sc.offset,
                        starts,
                        pending_end,
                    );
                }
            }
        }
    }
}

#[inline(always)]
fn clear_range_in_chunk(
    chunk_start: usize,
    chunk_end: usize,
    clear_from: usize,
    clear_to: usize,
    starts: &mut u64,
    pending_end: &mut usize,
) {
    let first_bit_offset = clear_from.max(chunk_start) - chunk_start;
    let end_bit_offset = clear_to.min(chunk_end) - chunk_start;
    if first_bit_offset < end_bit_offset {
        *starts &= !bit_range(first_bit_offset, end_bit_offset);
    }
    if clear_to > chunk_end && clear_to > *pending_end {
        *pending_end = clear_to;
    }
}

#[cold]
#[inline(never)]
fn scan_tail_chunk(
    source: &str,
    chunk_start: usize,
    chunk_end: usize,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_multibyte_punctuation_carry: u64,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64), LexError> {
    let (starts, _, ws, id, mm) = scan_tail_chunk_with_non_trivia(
        source,
        chunk_start,
        chunk_end,
        previous_whitespace_carry,
        previous_identifier_continuation_carry,
        previous_multibyte_punctuation_carry,
        pending_end,
    )?;
    Ok((starts, ws, id, mm))
}

#[cold]
#[inline(never)]
fn scan_tail_chunk_with_non_trivia(
    source: &str,
    chunk_start: usize,
    chunk_end: usize,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_multibyte_punctuation_carry: u64,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64, u64), LexError> {
    let bytes = source.as_bytes();

    // Step 1: Determine exact `byte_offset` where the first new token in `[chunk_start..chunk_end)` begins,
    // handling any token that started before `chunk_start` and extends into this chunk.
    let mut byte_offset = if *pending_end > chunk_start {
        if *pending_end >= chunk_end {
            return Ok((0, 0, 0, 0, 0));
        }
        *pending_end
    } else if previous_multibyte_punctuation_carry == 1 {
        let previous_byte_offset = chunk_start - 1;
        let mut scanner = ByteScanner::at(source, previous_byte_offset + 1);
        let _ = scanner.scan_token(previous_byte_offset, bytes[previous_byte_offset])?;
        if scanner.offset >= chunk_end {
            *pending_end = scanner.offset;
            return Ok((0, 0, 0, 0, 0));
        }
        scanner.offset.max(chunk_start)
    } else if previous_whitespace_carry == 1
        && matches!(bytes[chunk_start], b' ' | b'\t' | b'\r' | b'\n')
    {
        let mut continuation_byte_offset = chunk_start + 1;
        while continuation_byte_offset < chunk_end
            && matches!(
                bytes[continuation_byte_offset],
                b' ' | b'\t' | b'\r' | b'\n'
            )
        {
            continuation_byte_offset += 1;
        }
        if continuation_byte_offset >= chunk_end {
            return Ok((0, 0, 1, 0, 0));
        }
        continuation_byte_offset
    } else if previous_identifier_continuation_carry == 1 {
        // Check cross-chunk raw-string refusal (`r` at chunk_start - 1 followed by `"` or `#..."`).
        if matches!(bytes[chunk_start], b'"' | b'#') {
            let mut token_start_offset = chunk_start - 1;
            while token_start_offset > 0 && is_identifier_continue(bytes[token_start_offset - 1]) {
                token_start_offset -= 1;
            }
            if token_start_offset == chunk_start - 1 && bytes[token_start_offset] == b'r' {
                let scanner = ByteScanner::at(source, chunk_start);
                if let Some(raw_string_end_offset) = scanner.raw_quote_end() {
                    return Err(LexError::outside_lexical_profile(Span::new(
                        token_start_offset,
                        raw_string_end_offset,
                    )));
                }
            }
        }
        if is_identifier_continue(bytes[chunk_start])
            || matches!(bytes[chunk_start], b'.' | b'+' | b'-')
        {
            let mut token_start_offset = chunk_start - 1;
            while token_start_offset > 0 && is_identifier_continue(bytes[token_start_offset - 1]) {
                token_start_offset -= 1;
            }
            if bytes[token_start_offset].is_ascii_digit() {
                let mut scanner = ByteScanner::at(source, token_start_offset + 1);
                scanner.scan_number(bytes[token_start_offset]);
                if scanner.offset >= chunk_end {
                    *pending_end = scanner.offset;
                    return Ok((0, 0, 0, 0, 0));
                }
                scanner.offset.max(chunk_start)
            } else if is_identifier_continue(bytes[chunk_start]) {
                let mut continuation_byte_offset = chunk_start + 1;
                while continuation_byte_offset < chunk_end
                    && is_identifier_continue(bytes[continuation_byte_offset])
                {
                    continuation_byte_offset += 1;
                }
                if continuation_byte_offset >= chunk_end {
                    return Ok((0, 0, 0, 1, 0));
                }
                continuation_byte_offset
            } else {
                chunk_start
            }
        } else {
            chunk_start
        }
    } else {
        chunk_start
    };

    // Step 2: Scan tokens starting in `[byte_offset..chunk_end)` with `ByteScanner`.
    let mut starts = 0u64;
    let mut non_trivia = 0u64;
    let mut last_token_start_offset = chunk_end;
    let mut last_kind = TokenKind::Whitespace;
    let mut scanner = ByteScanner::at(source, byte_offset);

    while byte_offset < chunk_end {
        let bit = 1u64 << (byte_offset - chunk_start);
        starts |= bit;
        last_token_start_offset = byte_offset;
        let first = bytes[byte_offset];
        scanner.offset = byte_offset + 1;
        last_kind = if first == b'"' {
            scanner.scan_quoted_validate(byte_offset)?;
            TokenKind::StringLiteral
        } else {
            scanner.scan_token(byte_offset, first)?
        };
        if !last_kind.is_trivia() {
            non_trivia |= bit;
        }
        byte_offset = scanner.offset;
    }

    if byte_offset > chunk_end {
        *pending_end = byte_offset;
        return Ok((starts, non_trivia, 0, 0, 0));
    }

    // `byte_offset == chunk_end`: compute carry flags from the last token that ended exactly at `chunk_end`.
    let mut next_whitespace_carry = 0u64;
    let mut next_identifier_continuation_carry = 0u64;
    let mut next_multibyte_punctuation_carry = 0u64;
    if last_token_start_offset < chunk_end {
        let last_byte = bytes[chunk_end - 1];
        match last_kind {
            TokenKind::Whitespace => next_whitespace_carry = 1,
            TokenKind::Identifier | TokenKind::Keyword(_) | TokenKind::NumericLiteral(_) => {
                if is_identifier_continue(last_byte) {
                    next_identifier_continuation_carry = 1;
                }
            }
            TokenKind::Punctuation(_) => {
                if last_token_start_offset + 1 == chunk_end && is_maybe_multi_byte(last_byte) {
                    next_multibyte_punctuation_carry = 1;
                }
            }
            TokenKind::StringLiteral | TokenKind::Comment(_) => {}
        }
    }
    Ok((
        starts,
        non_trivia,
        next_whitespace_carry,
        next_identifier_continuation_carry,
        next_multibyte_punctuation_carry,
    ))
}

#[inline(always)]
fn is_maybe_multi_byte(b: u8) -> bool {
    matches!(
        b,
        b':' | b'&' | b'=' | b'!' | b'>' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' | b'.'
    )
}

/// Classify a token span produced by the Stage 00 scanner directly into a 1-byte
/// [`CompactTokenKind`] using the single-load `WIDE_DISPATCH` filter.
#[inline(always)]
pub(crate) fn classify_token_span_compact(
    source: &str,
    bytes: &[u8],
    start: usize,
    end: usize,
) -> CompactTokenKind {
    let first = bytes[start];
    let width = end - start;
    let dispatch = WIDE_DISPATCH[first as usize];
    if ((dispatch >> 8) & (1u32 << width.min(19))) == 0 {
        return CompactTokenKind(dispatch as u8);
    }
    classify_wide_candidate_compact(source, bytes, start, end, first, width)
}

#[inline(always)]
fn classify_wide_candidate_compact(
    source: &str,
    bytes: &[u8],
    start: usize,
    end: usize,
    first: u8,
    width: usize,
) -> CompactTokenKind {
    if first >= b'a' {
        return CompactTokenKind(classify_ident_or_keyword_compact(bytes, start, width));
    }
    if SPECIAL_WIDE_FIRST[first as usize] != 0 {
        if first.is_ascii_digit() {
            return CompactTokenKind(crate::classify_number_compact(source, bytes, start, end));
        }
        if first == b'"' {
            return CompactTokenKind(CompactTokenKind::STRING_LITERAL);
        }
        return CompactTokenKind(crate::classify_multi_punct_or_comment_compact(
            source, bytes, start, end, width,
        ));
    }
    let pair = u16::from_le_bytes([first, bytes[start + 1]]);
    CompactTokenKind(classify_punct_pair_compact(pair))
}

/// Classify a token span produced by the Stage 00 scanner on demand.
#[inline(always)]
pub(crate) fn classify_token_span(source: &str, span: Span) -> TokenKind {
    classify_token_span_compact(source, source.as_bytes(), span.start, span.end).to_token_kind()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitmask_cursor_stops_at_source_end() {
        // Bits at or beyond the source end are padding, even after a valid start.
        for padding_bit in [3, 4, 63] {
            let masks = [1 | (1u64 << padding_bit)];
            let mut cursor = BitmaskTokenCursor::new("let", &masks);
            assert_eq!(cursor.next().map(|token| token.1), Some(Span::new(0, 3)));
            assert_eq!(cursor.next(), None);
            assert_eq!(cursor.next(), None);
        }
        assert_eq!(BitmaskTokenCursor::new("", &[1]).next(), None);
        assert_eq!(BitmaskTokenCursor::new("let", &[1 << 63]).next(), None);
    }

    #[test]
    fn bitmask_cursor_keeps_both_sides_of_a_chunk_boundary() {
        let source = format!("{}()", " ".repeat(63));
        let masks = [1 | (1 << 63), 1 | (1 << 1)];
        let mut cursor = BitmaskTokenCursor::new(&source, &masks);
        for expected in [Span::new(0, 63), Span::new(63, 64), Span::new(64, 65)] {
            assert_eq!(cursor.next().map(|token| token.1), Some(expected));
        }
        assert_eq!(cursor.next(), None);
    }

    #[test]
    fn byte_balanced_ranges_handles_empty_single_worker_and_skewed_workloads() {
        assert_eq!(byte_balanced_ranges(&[], 4).len(), 0);
        let skewed = [
            "a".repeat(100),
            "b".repeat(10),
            "c".repeat(10),
            "d".repeat(40),
            "e".repeat(40),
        ];
        let slices = skewed.each_ref().map(String::as_str);
        assert!(byte_balanced_ranges(&slices, 1).eq(std::iter::once(0..5)));
        assert!(byte_balanced_ranges(&slices, 2).eq([0..1, 1..5]));
        assert!(byte_balanced_ranges(&slices, 3).eq([0..1, 1..4, 4..5]));
    }

    #[test]
    fn ranges_include_ties_and_reserve_work_for_later_workers() {
        assert!(byte_balanced_ranges(&["ab", "cdef", "gh"], 2).eq([0..2, 2..3]));
        assert!(byte_balanced_ranges(&["ab", "cdef", "g"], 2).eq([0..1, 1..3]));
        assert!(byte_balanced_ranges(&["", "", "", ""], 2).eq([0..2, 2..4]));
        assert!(byte_balanced_ranges(&["", "long", ""], 8).eq([0..1, 1..2, 2..3]));
    }

    #[test]
    fn empty_source_bitmask_index_and_clear_range_work() {
        let mut scratch = BitmaskTokenScratch::default();
        let index = index_unit_bitmask_reusing("", &mut scratch).expect("empty source lexes");
        assert!(index.is_empty());
        assert!(index.starts_masks().is_empty());
        assert!(index.cursor().next().is_none());

        let mut starts = u64::MAX;
        let mut pending_end = 0usize;
        clear_range_in_chunk(0, 64, 60, 70, &mut starts, &mut pending_end);
        assert_eq!(starts, bit_range(0, 60));
        assert_eq!(pending_end, 70);
    }
}
