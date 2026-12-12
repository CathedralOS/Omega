//! Stage-1-only 1-bit/byte structural bitmask token index (`BitmaskTokenIndex`) and
//! zero-allocation streaming cursor (`BitmaskTokenCursor`).
//!
//! Instead of materializing 32-byte `Token` structs (`205 MiB`) or 5-byte SoA entries (`32 MiB`),
//! Stage 1 classifies strictly aligned 64-byte chunks in SIMD registers and emits **one `u64` per
//! 64 source bytes** (`1 bit/byte`, `~2.3 MiB` for the entire `18.2 MiB` 704-file Omega corpus,
//! 100% L2-resident). Bit `i` of `starts_masks[chunk_idx]` is `1` if and only if byte offset
//! `chunk_idx * 64 + i` is the exact start of a token in `source`.
//!
//! All lexical errors (invalid bytes, unterminated strings/block comments, raw strings, invalid
//! escapes, raw newlines in strings) are validated during Stage 1 with the exact same `LexError`
//! spans and messages as [`crate::lex_unit_scalar_oracle`].

use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use source_text::Span;
use tokens::{
    CommentKind, IntegerLiteralKind, NumericBase, NumericLiteralKind, PunctuationKind, TokenKind,
};

use crate::{
    ByteScanner, FAST_TOKEN_KIND, KEYWORD_HASH_TABLE, LexError, all_ascii_digits,
    classify_ident_or_keyword, fast_multi_slot, is_identifier_continue, resolve_thread_count,
    scan_multi_punct, simd,
};

/// Reusable scratch buffer for [`index_unit_bitmask_reusing`].
#[derive(Default)]
pub struct BitmaskTokenScratch {
    starts_masks: Vec<u64>,
}

/// Stage-1-only 1-bit/byte structural token index over a single Omega source unit.
///
/// Every set bit in [`Self::starts_masks`] marks the exact byte start offset of a token in
/// `source`. Since Omega's token stream partitions `source` contiguously, any token's span is
/// `start_i .. start_{i + 1}` (with the last token ending at `source.len()`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BitmaskTokenIndex<'source> {
    source: &'source str,
    starts_masks: Vec<u64>,
    token_count: usize,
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
    next_token_byte_offset: usize,
    has_next_token: bool,
}

impl<'mask_storage, 'source> BitmaskTokenCursor<'mask_storage, 'source> {
    #[inline]
    fn new(source: &'source str, masks: &'mask_storage [u64]) -> Self {
        let mut cursor = Self {
            source,
            masks,
            next_chunk_index: 0,
            current_mask: 0,
            next_token_byte_offset: 0,
            has_next_token: false,
        };
        if let Some(first) = cursor.pop_next_token_byte_offset() {
            cursor.next_token_byte_offset = first;
            cursor.has_next_token = true;
        }
        cursor
    }

    #[inline(always)]
    fn pop_next_token_byte_offset(&mut self) -> Option<usize> {
        let mut remaining_mask = self.current_mask;
        if remaining_mask != 0 {
            let bit_offset = remaining_mask.trailing_zeros() as usize;
            self.current_mask = remaining_mask & (remaining_mask - 1);
            return Some((self.next_chunk_index - 1) * 64 + bit_offset);
        }
        let chunk_count = self.masks.len();
        let mut chunk_index = self.next_chunk_index;
        while chunk_index < chunk_count {
            remaining_mask = self.masks[chunk_index];
            chunk_index += 1;
            if remaining_mask != 0 {
                let bit_offset = remaining_mask.trailing_zeros() as usize;
                self.next_chunk_index = chunk_index;
                self.current_mask = remaining_mask & (remaining_mask - 1);
                return Some((chunk_index - 1) * 64 + bit_offset);
            }
        }
        self.next_chunk_index = chunk_index;
        None
    }

    /// Reads the next `(TokenKind, Span)` from the index without allocating.
    #[inline(always)]
    pub fn next_token(&mut self) -> Option<(TokenKind, Span)> {
        if !self.has_next_token {
            return None;
        }
        let start = self.next_token_byte_offset;
        let end = match self.pop_next_token_byte_offset() {
            Some(next) => {
                self.next_token_byte_offset = next;
                next
            }
            None => {
                self.has_next_token = false;
                self.source.len()
            }
        };
        let span = Span::new(start, end);
        let kind = classify_token_span(self.source, span);
        Some((kind, span))
    }

    /// Decodes the cooked bytes of a `TokenKind::StringLiteral` span into `out` on demand.
    /// Returns `Some(())` for string literals and `None` for all other tokens.
    #[inline]
    pub fn decode_literal_bytes(&self, span: Span, out: &mut Vec<u8>) -> Option<()> {
        decode_quoted_span(self.source, span, out)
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

/// Builds a Stage-1-only 1-bit/byte [`BitmaskTokenIndex`] for `source`, reusing `scratch`.
pub fn index_unit_bitmask_reusing<'source>(
    source: &'source str,
    scratch: &mut BitmaskTokenScratch,
) -> Result<BitmaskTokenIndex<'source>, LexError> {
    let mut starts_masks = std::mem::take(&mut scratch.starts_masks);
    starts_masks.clear();
    if source.is_empty() {
        return Ok(BitmaskTokenIndex {
            source,
            starts_masks,
            token_count: 0,
        });
    }
    let chunk_count = source.len().div_ceil(64);
    starts_masks.reserve(chunk_count);

    #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
    let fast_scan_result = scan_bitmask_into_buf_aarch64(source, &mut starts_masks);
    #[cfg(not(all(target_arch = "aarch64", target_endian = "little")))]
    let fast_scan_result = scan_bitmask_chunks(source, |chunk_index, mask| {
        simd::write_reserved_mask_slot(&mut starts_masks, chunk_index, mask);
    });

    let scan_result = match fast_scan_result {
        Ok(None) => scan_split_radix_chunks(source, |chunk_index, mask| {
            simd::write_reserved_mask_slot(&mut starts_masks, chunk_index, mask);
        }),
        Ok(Some(count)) => Ok(count),
        Err(error) => Err(error),
    };

    match scan_result {
        Ok(token_count) => {
            simd::set_initialized_mask_count(&mut starts_masks, chunk_count);
            Ok(BitmaskTokenIndex {
                source,
                starts_masks,
                token_count,
            })
        }
        Err(err) => {
            starts_masks.clear();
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
    let bytes = source.as_bytes();
    let mut scanner = ByteScanner::at(source, 0);
    let mut chunk_idx = 0;
    let mut starts = 0;
    let mut count = 0;
    while scanner.offset < bytes.len() {
        let start = scanner.offset;
        while chunk_idx < start / 64 {
            emit_chunk(chunk_idx, starts);
            chunk_idx += 1;
            starts = 0;
        }
        starts |= 1u64 << (start % 64);
        count += 1;
        scanner.offset += 1;
        if bytes[start] == b'"' {
            scanner.scan_quoted_validate(start)?;
        } else {
            scanner.scan_token(start, bytes[start])?;
        }
    }
    while chunk_idx < bytes.len().div_ceil(64) {
        emit_chunk(chunk_idx, starts);
        chunk_idx += 1;
        starts = 0;
    }
    Ok(count)
}

/// Runs the AArch64 clean and special scanners over 64-byte chunks. The masked
/// bridge handles boundary carry, overlapping operators and complex tokens.
#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
fn scan_bitmask_into_buf_aarch64(
    source: &str,
    starts_masks: &mut Vec<u64>,
) -> Result<Option<usize>, LexError> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    if len == 0 {
        return Ok(Some(0));
    }

    let full_chunks = len / 64;
    let mut state = simd::FastScanState::default();
    let mut pending_end: usize = 0;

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
            if (state.prev_in_string | state.prev_in_line_comment | state.prev_slash) == 0 {
                if simd::scan_fast_run_aarch64(source, full_chunks, starts_masks, &mut state) {
                    return Ok(None);
                }
                if state.chunk_idx >= full_chunks {
                    break;
                }
            }
            let before_special = state.chunk_idx;
            if simd::scan_special_run_aarch64(source, full_chunks, starts_masks, &mut state) {
                return Ok(None);
            }
            if state.chunk_idx >= full_chunks {
                break;
            }
            // If the `pmull` string / `//` comment loop made progress and returned on a clean
            // chunk, return to the clean loop.
            if state.chunk_idx > before_special
                && (state.prev_in_string | state.prev_in_line_comment | state.prev_slash) == 0
            {
                continue;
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

/// Builds Stage-1-only [`BitmaskTokenIndex`]es on the reusable Rayon pool, preserving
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

/// Builds Stage-1-only [`BitmaskTokenIndex`]es for a batch of sources in parallel, reusing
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

/// Splits `0..sources.len()` into up to `worker_count` non-empty contiguous ranges with balanced
/// total byte volume, avoiding mutexes and scatter/gather on multi-core runs.
pub(crate) fn byte_balanced_ranges(sources: &[&str], worker_count: usize) -> Vec<(usize, usize)> {
    let source_count = sources.len();
    if source_count == 0 {
        return Vec::new();
    }
    let workers = worker_count.max(1).min(source_count);
    if workers == 1 {
        return vec![(0, source_count)];
    }
    let total_bytes: usize = sources.iter().map(|s| s.len().max(1)).sum();
    let mut ranges = Vec::with_capacity(workers);
    let mut first_source_index = 0usize;
    let mut remaining_bytes = total_bytes;

    for worker_index in 0..workers {
        let remaining_workers = workers - worker_index;
        if remaining_workers == 1 {
            ranges.push((first_source_index, source_count));
            break;
        }
        let target_byte_count = remaining_bytes / remaining_workers;
        let max_end_source_index = source_count - (remaining_workers - 1);
        let mut end_source_index = first_source_index;
        let mut batch_byte_count = 0usize;
        while end_source_index < max_end_source_index {
            let source_byte_count = sources[end_source_index].len().max(1);
            if end_source_index > first_source_index
                && batch_byte_count + source_byte_count > target_byte_count
                && (batch_byte_count + source_byte_count - target_byte_count)
                    > target_byte_count.saturating_sub(batch_byte_count)
            {
                break;
            }
            batch_byte_count += source_byte_count;
            end_source_index += 1;
            if batch_byte_count >= target_byte_count {
                break;
            }
        }
        ranges.push((first_source_index, end_source_index));
        remaining_bytes = remaining_bytes.saturating_sub(batch_byte_count);
        first_source_index = end_source_index;
    }
    ranges
}

/// Core aligned 64-byte Stage-1-only scanner shared by Mode A (`BitmaskTokenIndex`) and
/// Mode B (`SimdCompactOffsets`). Runs pure 4/cycle `vqtbl1q_u8` classification with branchless
/// `::` resolution and zero `|:`/`u32:` false positives. Returns `None` when the caller
/// needs to discard the emitted masks and rescan with scalar radix boundaries.
#[inline(always)]
pub(crate) fn scan_bitmask_chunks<F>(
    source: &str,
    mut emit_chunk: F,
) -> Result<Option<usize>, LexError>
where
    F: FnMut(usize, u64),
{
    let bytes = source.as_bytes();
    let len = bytes.len();
    if len == 0 {
        return Ok(Some(0));
    }

    let full_chunks = len / 64;
    let mut token_count = 0usize;
    let mut previous_whitespace_carry: u64 = 0;
    let mut previous_identifier_continuation_carry: u64 = 0;
    let mut previous_multibyte_punctuation_carry: u64 = 0;
    let mut previous_colon_carry: u64 = 0;
    let mut pending_end: usize = 0;

    let mut chunk_idx = 0usize;
    while chunk_idx < full_chunks {
        let chunk_start = chunk_idx * 64;
        let chunk_end = chunk_start + 64;

        // Entire 64-byte chunk lies inside an active comment or string literal: zero SIMD work.
        if pending_end >= chunk_end {
            emit_chunk(chunk_idx, 0);
            previous_whitespace_carry = 0;
            previous_identifier_continuation_carry = 0;
            previous_multibyte_punctuation_carry = 0;
            previous_colon_carry = 0;
            chunk_idx += 1;
            continue;
        }

        let chunk: &[u8; 64] = bytes[chunk_start..chunk_end]
            .try_into()
            .expect("aligned 64-byte chunk");
        let m = simd::classify_chunk64_sol(chunk);

        let boundary_mm =
            (previous_multibyte_punctuation_carry & ((m.maybe_multi | m.ident_cont) & 1)) != 0
                && (is_maybe_multi_non_colon(bytes[chunk_start])
                    || (bytes[chunk_start - 1] == b'.' && bytes[chunk_start].is_ascii_digit()));
        let boundary_float = (previous_identifier_continuation_carry & (m.maybe_multi & 1)) != 0
            && matches!(bytes[chunk_start], b'.' | b'+' | b'-');

        if pending_end <= chunk_start && !m.has_complex && !boundary_mm && !boundary_float {
            let ws_starts = m.ws & !((m.ws << 1) | previous_whitespace_carry);
            let id_starts =
                m.ident_cont & !((m.ident_cont << 1) | previous_identifier_continuation_carry);
            let mut starts = ws_starts | id_starts | !(m.ws | m.ident_cont);

            // Branchless `::` resolution (including across the 64-byte chunk boundary!).
            // `previous_colon_carry` is 1 iff byte 63 of the previous chunk was a standalone `:`.
            let col_merged_0 = previous_colon_carry & (m.colon & 1);
            starts &= !col_merged_0;
            let eff_colon = m.colon & !col_merged_0;
            let cc = eff_colon & (eff_colon >> 1);
            if (cc & (cc >> 1)) == 0 {
                starts &= !(cc << 1);
            } else {
                fixup_colon_runs(eff_colon, &mut starts);
            }

            let mm_pair = m.maybe_multi & (m.maybe_multi >> 1);
            if mm_pair != 0 {
                fixup_mm_pairs(bytes, chunk_start, mm_pair, &mut starts, &mut pending_end);
            }

            if m.has_digit {
                if (m.maybe_multi & ((m.ident_cont >> 1) | (m.ident_cont << 1))) != 0 {
                    fixup_floats_in_chunk(
                        source,
                        chunk_start,
                        m.ident_cont,
                        m.maybe_multi,
                        &mut starts,
                        &mut pending_end,
                    );
                }
                if has_split_radix_in_chunk(source, chunk_start, starts) {
                    return Ok(None);
                }
            }

            if pending_end > chunk_end {
                previous_whitespace_carry = 0;
                previous_identifier_continuation_carry = 0;
                previous_multibyte_punctuation_carry = 0;
                previous_colon_carry = 0;
            } else {
                previous_whitespace_carry = m.ws >> 63;
                previous_identifier_continuation_carry = m.ident_cont >> 63;
                previous_multibyte_punctuation_carry = (m.maybe_multi & starts) >> 63;
                previous_colon_carry = (m.colon & starts) >> 63;
            }

            token_count += starts.count_ones() as usize;
            emit_chunk(chunk_idx, starts);
            chunk_idx += 1;
            continue;
        }

        // SIMD-masked path for chunks containing comments, strings, `/`, `#`, boundary tokens,
        // or resuming mid-chunk: masks out interior comment/string bytes and reuses `m` directly.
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
        previous_whitespace_carry = next_whitespace_carry;
        previous_identifier_continuation_carry = next_identifier_continuation_carry;
        previous_multibyte_punctuation_carry = next_multibyte_punctuation_carry;
        previous_colon_carry = next_colon_carry;
        if m.has_digit && has_split_radix_in_chunk(source, chunk_start, starts) {
            return Ok(None);
        }
        token_count += starts.count_ones() as usize;
        emit_chunk(chunk_idx, starts);
        chunk_idx += 1;
    }

    // Final partial chunk (`len % 64` bytes, 1..64 bytes).
    let tail_start = full_chunks * 64;
    if tail_start < len {
        let (starts, _, _, _) = scan_tail_chunk(
            source,
            tail_start,
            len,
            previous_whitespace_carry,
            previous_identifier_continuation_carry,
            previous_multibyte_punctuation_carry | previous_colon_carry,
            &mut pending_end,
        )?;
        token_count += starts.count_ones() as usize;
        emit_chunk(full_chunks, starts);
    }

    Ok(Some(token_count))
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

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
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
            return Ok((0, 0, 0, 0, 0));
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
                return Ok((0, 0, 0, 0, 0));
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

    if *pending_end > chunk_end {
        Ok((starts, 0, 0, 0, 0))
    } else {
        Ok((
            starts,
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
        let kw = KEYWORD_HASH_TABLE[fast_multi_slot(punctuation_word, 2)];
        let is_op2 = (kw.len == 2) & ((kw.word as u16) == punctuation_word);
        if is_op2 {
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
#[allow(clippy::too_many_arguments)]
fn scan_tail_chunk(
    source: &str,
    chunk_start: usize,
    chunk_end: usize,
    previous_whitespace_carry: u64,
    previous_identifier_continuation_carry: u64,
    previous_multibyte_punctuation_carry: u64,
    pending_end: &mut usize,
) -> Result<(u64, u64, u64, u64), LexError> {
    let bytes = source.as_bytes();

    // Step 1: Determine exact `byte_offset` where the first new token in `[chunk_start..chunk_end)` begins,
    // handling any token that started before `chunk_start` and extends into this chunk.
    let mut byte_offset = if *pending_end > chunk_start {
        if *pending_end >= chunk_end {
            return Ok((0, 0, 0, 0));
        }
        *pending_end
    } else if previous_multibyte_punctuation_carry == 1 {
        let previous_byte_offset = chunk_start - 1;
        let mut scanner = ByteScanner::at(source, previous_byte_offset + 1);
        let _ = scanner.scan_token(previous_byte_offset, bytes[previous_byte_offset])?;
        if scanner.offset >= chunk_end {
            *pending_end = scanner.offset;
            return Ok((0, 0, 0, 0));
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
            return Ok((0, 1, 0, 0));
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
                    return Ok((0, 0, 0, 0));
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
                    return Ok((0, 0, 1, 0));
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
    let mut last_token_start_offset = chunk_end;
    let mut last_kind = TokenKind::Whitespace;
    let mut scanner = ByteScanner::at(source, byte_offset);

    while byte_offset < chunk_end {
        starts |= 1u64 << (byte_offset - chunk_start);
        last_token_start_offset = byte_offset;
        let first = bytes[byte_offset];
        scanner.offset = byte_offset + 1;
        last_kind = if first == b'"' {
            scanner.scan_quoted_validate(byte_offset)?;
            TokenKind::StringLiteral
        } else {
            scanner.scan_token(byte_offset, first)?
        };
        byte_offset = scanner.offset;
    }

    if byte_offset > chunk_end {
        *pending_end = byte_offset;
        return Ok((starts, 0, 0, 0));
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

/// On-demand O(1) classification of any valid token span produced by Stage 1.
#[inline(always)]
pub(crate) fn classify_token_span(source: &str, span: Span) -> TokenKind {
    let bytes = source.as_bytes();
    let lexeme = &bytes[span.start..span.end];
    let first = lexeme[0];
    let len = lexeme.len();

    if len == 1 {
        return FAST_TOKEN_KIND[first as usize];
    }

    match first {
        b' ' | b'\t' | b'\r' | b'\n' => TokenKind::Whitespace,
        b'a'..=b'z' | b'A'..=b'Z' | b'_' => classify_ident_or_keyword(lexeme),
        b'0'..=b'9' => {
            if all_ascii_digits(lexeme) {
                TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                    base: NumericBase::Decimal,
                    empty_digits: false,
                    has_suffix: false,
                }))
            } else {
                let mut sc = ByteScanner::at(source, span.start + 1);
                sc.scan_number(first)
            }
        }
        b'"' => TokenKind::StringLiteral,
        b'/' => match lexeme[1] {
            b'/' => TokenKind::Comment(CommentKind::Line),
            b'*' => TokenKind::Comment(CommentKind::Block),
            b'%' => TokenKind::Punctuation(PunctuationKind::SlashWrapping),
            b'|' => TokenKind::Punctuation(PunctuationKind::SlashSaturating),
            b'!' => TokenKind::Punctuation(PunctuationKind::SlashTrapping),
            b'=' => TokenKind::Punctuation(PunctuationKind::SlashEqual),
            _ => TokenKind::Punctuation(PunctuationKind::Slash),
        },
        b'.' => match lexeme[1] {
            b'0'..=b'9' => {
                let mut sc = ByteScanner::at(source, span.start + 1);
                sc.scan_number(b'.')
            }
            b'.' if len == 3 => TokenKind::Punctuation(PunctuationKind::DotDotEqual),
            b'.' => TokenKind::Punctuation(PunctuationKind::DotDot),
            _ => TokenKind::Punctuation(PunctuationKind::Dot),
        },
        _ => {
            let (punct, _width) = scan_multi_punct(first, lexeme);
            TokenKind::Punctuation(punct)
        }
    }
}

/// On-demand string literal byte decoding for a valid token span.
#[inline]
pub(crate) fn decode_quoted_span(source: &str, span: Span, out: &mut Vec<u8>) -> Option<()> {
    let bytes = source.as_bytes();
    if bytes.get(span.start) != Some(&b'"') {
        return None;
    }
    out.clear();
    let mut sc = ByteScanner::at(source, span.start + 1);
    sc.scan_quoted(span.start, out)
        .expect("bitmask index already validated string literal");
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn byte_balanced_ranges_handles_empty_single_worker_and_skewed_workloads() {
        assert!(byte_balanced_ranges(&[], 4).is_empty());
        let skewed = [
            "a".repeat(100),
            "b".repeat(10),
            "c".repeat(10),
            "d".repeat(40),
            "e".repeat(40),
        ];
        let slices: Vec<&str> = skewed.iter().map(String::as_str).collect();
        assert_eq!(byte_balanced_ranges(&slices, 1), vec![(0, 5)]);
        assert_eq!(byte_balanced_ranges(&slices, 2), vec![(0, 1), (1, 5)]);

        let three = byte_balanced_ranges(&slices, 3);
        assert_eq!(three.len(), 3);
        assert_eq!(three[0].0, 0);
        assert_eq!(three[2].1, 5);
        for window in three.windows(2) {
            assert!(window[0].0 < window[0].1);
            assert_eq!(window[0].1, window[1].0);
            assert!(window[1].0 < window[1].1);
        }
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
