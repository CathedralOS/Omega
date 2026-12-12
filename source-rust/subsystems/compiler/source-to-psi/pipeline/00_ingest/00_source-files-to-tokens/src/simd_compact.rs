//! Mode B: SIMD-compacted flat token-start offsets (`SimdCompactOffsets`, `4 bytes/token`).
//!
//! Feeds each 64-byte chunk's Stage-1 `starts_mask: u64` straight from registers into
//! [`crate::simd::compact_mask64_into`], which uses a 256-entry `COMPACT_SHUFFLE_LUT` and
//! `POPCNT_LUT` to pack up to **8 token offsets per SIMD step** (`vld1_u8`, widen, `vaddq_u32`,
//! `vst1q_u32` on AArch64 NEON; `pshufb`, `_mm_add_epi32`, `_mm_storeu_si128` on x86-64
//! SSSE3/AVX2) with zero per-token `tzcnt`/`blsr` serial loops and deferred keyword resolution.

use std::sync::atomic::{AtomicUsize, Ordering};

use source_text::Span;
use tokens::TokenKind;

use crate::bitmask_index::{
    byte_balanced_ranges, classify_token_span, decode_quoted_span, scan_bitmask_chunks,
    scan_split_radix_chunks,
};
use crate::{LexError, resolve_thread_count, simd};

/// Reusable scratch buffer for [`lex_unit_simd_compact_offsets_reusing`].
#[derive(Default)]
pub struct SimdCompactOffsetsScratch {
    starts: Vec<u32>,
}

/// Flat SIMD-compacted token-start offset stream (`4 bytes/token`, deferred keyword resolution).
///
/// `starts` has length `N + 1` (terminated by `source.len() as u32`), so token `i` has span
/// `starts[i] .. starts[i + 1]`. Token kinds and decoded string bytes are resolved on demand in
/// O(1) via [`Self::kind`] and [`Self::decode_literal_bytes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimdCompactOffsets<'source> {
    source: &'source str,
    starts: Vec<u32>,
}

impl<'source> SimdCompactOffsets<'source> {
    /// Returns the lexed source slice.
    #[inline(always)]
    pub fn source(&self) -> &'source str {
        self.source
    }

    /// Returns the number of tokens.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }

    /// Returns `true` when there are zero tokens.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the raw `N + 1` token-start byte offsets (terminated by `source.len() as u32`).
    #[inline(always)]
    pub fn starts(&self) -> &[u32] {
        &self.starts
    }

    /// Returns the exact source [`Span`] of token `token_index`.
    #[inline(always)]
    pub fn span(&self, token_index: usize) -> Span {
        Span::new(
            self.starts[token_index] as usize,
            self.starts[token_index + 1] as usize,
        )
    }

    /// Returns the source spelling slice of token `token_index`.
    #[inline(always)]
    pub fn spelling(&self, token_index: usize) -> &'source str {
        let span = self.span(token_index);
        &self.source[span.start..span.end]
    }

    /// Resolves the exact [`TokenKind`] of token `token_index` on demand in O(1).
    #[inline(always)]
    pub fn kind(&self, token_index: usize) -> TokenKind {
        classify_token_span(self.source, self.span(token_index))
    }

    /// Decodes the cooked bytes of a `TokenKind::StringLiteral` at `token_index` into `decoded_bytes`.
    /// Returns `Some(())` for string literals and `None` for all other tokens.
    #[inline]
    pub fn decode_literal_bytes(
        &self,
        token_index: usize,
        decoded_bytes: &mut Vec<u8>,
    ) -> Option<()> {
        decode_quoted_span(self.source, self.span(token_index), decoded_bytes)
    }

    /// Returns the backing `Vec<u32>` allocation to `scratch` for reuse across calls.
    #[inline(always)]
    pub fn recycle(mut self, scratch: &mut SimdCompactOffsetsScratch) {
        self.starts.clear();
        scratch.starts = self.starts;
    }
}

/// Reusable scratch pool for repeated multi-core SIMD-compacted offset lexing of a file corpus.
#[derive(Default)]
pub struct ParallelSimdCompactOffsetsScratch {
    slots: Vec<SimdCompactOffsetsScratch>,
}

impl ParallelSimdCompactOffsetsScratch {
    /// Returns the number of retained per-file scratch buffers.
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` if no scratch buffers are retained.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Recycles a vector of [`SimdCompactOffsets`] back into this scratch pool.
    pub fn recycle(&mut self, streams: Vec<SimdCompactOffsets<'_>>) {
        self.slots
            .resize_with(streams.len(), SimdCompactOffsetsScratch::default);
        for (stream, slot) in streams.into_iter().zip(self.slots.iter_mut()) {
            stream.recycle(slot);
        }
    }
}

/// Lexes `source` into a flat SIMD-compacted [`SimdCompactOffsets`] stream, reusing `scratch`.
pub fn lex_unit_simd_compact_offsets_reusing<'source>(
    source: &'source str,
    scratch: &mut SimdCompactOffsetsScratch,
) -> Result<SimdCompactOffsets<'source>, LexError> {
    if source.len() > u32::MAX as usize {
        return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
    }
    let mut starts = std::mem::take(&mut scratch.starts);
    starts.clear();
    if source.is_empty() {
        starts.push(0);
        return Ok(SimdCompactOffsets { source, starts });
    }
    let capacity = source.len().saturating_mul(2).saturating_div(5).max(16) + 16;
    starts.reserve(capacity);

    let fast_scan_result = scan_bitmask_chunks(source, |chunk_index, mask| {
        simd::compact_mask64_into(mask, (chunk_index * 64) as u32, &mut starts);
    });
    let scan_result = match fast_scan_result {
        Ok(None) => {
            starts.clear();
            scan_split_radix_chunks(source, |chunk_index, mask| {
                simd::compact_mask64_into(mask, (chunk_index * 64) as u32, &mut starts);
            })
        }
        Ok(Some(count)) => Ok(count),
        Err(error) => Err(error),
    };

    match scan_result {
        Ok(token_count) => {
            debug_assert_eq!(starts.len(), token_count);
            starts.push(source.len() as u32);
            Ok(SimdCompactOffsets { source, starts })
        }
        Err(err) => {
            starts.clear();
            scratch.starts = starts;
            Err(err)
        }
    }
}

fn lex_compact_batch<'source>(
    first_source_index: usize,
    worker_sources: &[&'source str],
    worker_slots: &mut [SimdCompactOffsetsScratch],
    earliest_error_source_index: &AtomicUsize,
) -> Result<Vec<SimdCompactOffsets<'source>>, (usize, LexError)> {
    let mut worker_streams = Vec::with_capacity(worker_sources.len());
    for (batch_source_offset, (&source, slot)) in worker_sources
        .iter()
        .zip(worker_slots.iter_mut())
        .enumerate()
    {
        let source_index = first_source_index + batch_source_offset;
        if source_index >= earliest_error_source_index.load(Ordering::Relaxed) {
            break;
        }
        match lex_unit_simd_compact_offsets_reusing(source, slot) {
            Ok(stream) => worker_streams.push(stream),
            Err(lex_error) => {
                earliest_error_source_index.fetch_min(source_index, Ordering::Relaxed);
                for (stream_to_recycle, recycled_scratch_slot) in
                    worker_streams.into_iter().zip(worker_slots.iter_mut())
                {
                    stream_to_recycle.recycle(recycled_scratch_slot);
                }
                return Err((source_index, lex_error));
            }
        }
    }
    Ok(worker_streams)
}

/// Lexes a batch of sources into [`SimdCompactOffsets`] in parallel using `std::thread::scope`
/// (zero external dependencies), preserving exact input order and deterministic lowest-index error
/// reporting.
///
/// Pass `threads == 0` to use `std::thread::available_parallelism()`.
pub fn lex_units_simd_compact_offsets_parallel<'source>(
    sources: &[&'source str],
    threads: usize,
) -> Result<Vec<SimdCompactOffsets<'source>>, (usize, LexError)> {
    let mut scratch = ParallelSimdCompactOffsetsScratch::default();
    lex_units_simd_compact_offsets_parallel_reusing(sources, threads, &mut scratch)
}

/// Lexes a batch of sources into [`SimdCompactOffsets`] in parallel, reusing pre-allocated scratch
/// buffers with zero mutexes and byte-balanced static partitioning.
///
/// Pass `threads == 0` to use `std::thread::available_parallelism()`.
pub fn lex_units_simd_compact_offsets_parallel_reusing<'source>(
    sources: &[&'source str],
    threads: usize,
    scratch: &mut ParallelSimdCompactOffsetsScratch,
) -> Result<Vec<SimdCompactOffsets<'source>>, (usize, LexError)> {
    let source_count = sources.len();
    if source_count == 0 {
        return Ok(Vec::new());
    }

    let worker_count = resolve_thread_count(threads, source_count);
    if scratch.slots.len() < source_count {
        scratch
            .slots
            .resize_with(source_count, SimdCompactOffsetsScratch::default);
    }

    if worker_count <= 1 {
        let mut token_streams = Vec::with_capacity(source_count);
        for (source_index, &source) in sources.iter().enumerate() {
            match lex_unit_simd_compact_offsets_reusing(source, &mut scratch.slots[source_index]) {
                Ok(stream) => token_streams.push(stream),
                Err(lex_error) => {
                    scratch.recycle(token_streams);
                    return Err((source_index, lex_error));
                }
            }
        }
        return Ok(token_streams);
    }

    let ranges = byte_balanced_ranges(sources, worker_count);
    let earliest_error_source_index = AtomicUsize::new(usize::MAX);

    let results_by_worker: Vec<Result<Vec<SimdCompactOffsets<'source>>, (usize, LexError)>> =
        std::thread::scope(|scope| {
            let (&(first_start, first_end), spawned_ranges) = ranges
                .split_first()
                .expect("non-empty sources yield at least one range");
            let (first_slots, mut remaining_slots) =
                scratch.slots[..source_count].split_at_mut(first_end - first_start);
            let mut worker_handles = Vec::with_capacity(spawned_ranges.len());
            for &(first_source_index, end_source_index) in spawned_ranges {
                let batch_source_count = end_source_index - first_source_index;
                let (worker_slots, unassigned_slots) =
                    remaining_slots.split_at_mut(batch_source_count);
                remaining_slots = unassigned_slots;
                let worker_sources = &sources[first_source_index..end_source_index];
                let earliest_error_source_index = &earliest_error_source_index;
                worker_handles.push(scope.spawn(move || {
                    lex_compact_batch(
                        first_source_index,
                        worker_sources,
                        worker_slots,
                        earliest_error_source_index,
                    )
                }));
            }
            let first_result = lex_compact_batch(
                first_start,
                &sources[first_start..first_end],
                first_slots,
                &earliest_error_source_index,
            );
            let mut results = Vec::with_capacity(ranges.len());
            results.push(first_result);
            for worker_handle in worker_handles {
                results.push(
                    worker_handle
                        .join()
                        .expect("simd compact offsets worker panicked"),
                );
            }
            results
        });

    let mut earliest_source_error: Option<(usize, LexError)> = None;
    for worker_result in &results_by_worker {
        if let Err((source_index, err)) = worker_result
            && earliest_source_error
                .as_ref()
                .is_none_or(|(previous_error_source_index, _)| {
                    source_index < previous_error_source_index
                })
        {
            earliest_source_error = Some((*source_index, err.clone()));
        }
    }
    if let Some(err) = earliest_source_error {
        for (worker_result, &(first_source_index, _end_source_index)) in
            results_by_worker.into_iter().zip(&ranges)
        {
            if let Ok(batch) = worker_result {
                for (batch_source_offset, stream) in batch.into_iter().enumerate() {
                    stream.recycle(&mut scratch.slots[first_source_index + batch_source_offset]);
                }
            }
        }
        return Err(err);
    }

    let mut token_streams = Vec::with_capacity(source_count);
    for worker_result in results_by_worker {
        token_streams.extend(worker_result.expect("checked no worker errors"));
    }
    Ok(token_streams)
}
