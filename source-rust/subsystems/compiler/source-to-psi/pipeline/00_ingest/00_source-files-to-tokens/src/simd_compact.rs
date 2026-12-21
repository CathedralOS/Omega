// Stage 00 compact offsets. Each source owns one scratch slot while scanning.
// Publish the ordered streams only after every range succeeds. The parser can
// resolve token kinds and decode literals from the original source on demand.

use std::sync::atomic::{AtomicUsize, Ordering};

use source_text::Span;
use tokens::TokenKind;

use crate::bitmask_index::{
    byte_balanced_ranges, classify_token_span, scan_bitmask_chunks, scan_split_radix_chunks,
};
use crate::{ByteScanner, LexError, resolve_thread_count, simd};

/// Reusable scratch buffer for [`lex_unit_simd_compact_offsets_reusing`].
#[derive(Default)]
pub struct SimdCompactOffsetsScratch {
    starts: Vec<u32>,
}

/// Flat SIMD-compacted token-start offset stream (`4 bytes/token`, deferred keyword resolution).
///
/// The final offset is the source length. Adjacent offsets give the byte
/// span in constant time. [`Self::kind`] and [`Self::decode_literal_bytes`]
/// read the source spelling only when requested.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SimdCompactOffsets<'source> {
    source: &'source str,
    starts: Vec<u32>, // Length `token_count + 1`; terminated by `source.len() as u32` so token `i` spans `starts[i]..starts[i + 1]`.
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

    /// Resolves the exact [`TokenKind`] from the source spelling.
    #[inline(always)]
    pub fn kind(&self, token_index: usize) -> TokenKind {
        classify_token_span(self.source, self.span(token_index))
    }

    /// Decodes the cooked bytes of a `TokenKind::StringLiteral` at `token_index` into `decoded_bytes`.
    /// Missing indices and other token kinds leave the caller's buffer untouched.
    #[inline]
    pub fn decode_literal_bytes(
        &self,
        token_index: usize,
        decoded_bytes: &mut Vec<u8>,
    ) -> Option<()> {
        if token_index >= self.len() {
            return None;
        }
        ByteScanner::decode_literal_bytes(self.spelling(token_index), decoded_bytes)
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
    scratch.scan(source)?;
    Ok(scratch.take_stream(source))
}

impl SimdCompactOffsetsScratch {
    fn scan(&mut self, source: &str) -> Result<(), LexError> {
        let starts = &mut self.starts;
        starts.clear();
        if source.len() > u32::MAX as usize {
            return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
        }
        if source.is_empty() {
            starts.push(0);
            return Ok(());
        }
        starts.reserve(crate::token_capacity(source.len()) + 16);
        let fast_count = scan_bitmask_chunks(source, |chunk_index, mask| {
            simd::compact_mask64_into(mask, (chunk_index * 64) as u32, starts);
        })?;
        let token_count = match fast_count {
            Some(count) => count,
            None => {
                starts.clear();
                scan_split_radix_chunks(source, |chunk_index, mask| {
                    simd::compact_mask64_into(mask, (chunk_index * 64) as u32, starts);
                })?
            }
        };
        debug_assert_eq!(starts.len(), token_count);
        starts.push(source.len() as u32);
        Ok(())
    }

    fn take_stream<'source>(&mut self, source: &'source str) -> SimdCompactOffsets<'source> {
        SimdCompactOffsets {
            source,
            starts: std::mem::take(&mut self.starts),
        }
    }
}

fn lex_compact_batch(
    first_source_index: usize,
    sources: &[&str],
    slots: &mut [SimdCompactOffsetsScratch],
    earliest_error: &AtomicUsize,
) -> Result<(), (usize, LexError)> {
    for (offset, (source, slot)) in sources.iter().zip(slots).enumerate() {
        let source_index = first_source_index + offset;
        if source_index >= earliest_error.load(Ordering::Relaxed) {
            break;
        }
        if let Err(error) = slot.scan(source) {
            earliest_error.fetch_min(source_index, Ordering::Relaxed);
            return Err((source_index, error));
        }
    }
    Ok(())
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

    let slots = &mut scratch.slots[..source_count];
    let earliest_error = AtomicUsize::new(source_count);
    if worker_count == 1 {
        lex_compact_batch(0, sources, slots, &earliest_error)?;
    } else {
        std::thread::scope(|scope| {
            let mut ranges = byte_balanced_ranges(sources, worker_count);
            let first = ranges.next().expect("nonempty batch");
            let (first_slots, mut remaining_slots) = slots.split_at_mut(first.len());
            let mut workers = Vec::with_capacity(ranges.len());
            for range in ranges {
                let (worker_slots, unassigned) = remaining_slots.split_at_mut(range.len());
                remaining_slots = unassigned;
                let earliest_error = &earliest_error;
                workers.push(scope.spawn(move || {
                    lex_compact_batch(range.start, &sources[range], worker_slots, earliest_error)
                }));
            }
            // Ranges are contiguous. Joining in source order selects the
            // earliest error regardless of the order in which workers finish.
            let mut result =
                lex_compact_batch(first.start, &sources[first], first_slots, &earliest_error);
            for worker in workers {
                result = result.and(worker.join().expect("compact lexer worker panicked"));
            }
            result
        })?;
    }

    Ok(sources
        .iter()
        .zip(slots)
        .map(|(source, slot)| slot.take_stream(source))
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_batch_keeps_every_scratch_slot_after_a_refusal() {
        let valid = ["machine begin() {}", "0x2a", "", "/* end */"];
        let invalid = [valid[0], "\0", valid[2], "`"];
        for workers in [1, 2, 4] {
            let mut scratch = ParallelSimdCompactOffsetsScratch::default();
            let streams =
                lex_units_simd_compact_offsets_parallel_reusing(&valid, workers, &mut scratch)
                    .unwrap();
            let allocations: [_; 4] = std::array::from_fn(|index| streams[index].starts().as_ptr());
            scratch.recycle(streams);

            let (source_index, error) =
                lex_units_simd_compact_offsets_parallel_reusing(&invalid, workers, &mut scratch)
                    .unwrap_err();
            assert_eq!(source_index, 1);
            assert_eq!(
                error,
                crate::lex_unit_scalar_oracle(invalid[1], &mut tokens::TokenScratch::default())
                    .unwrap_err()
            );
            assert_eq!(scratch.len(), valid.len());

            let retried =
                lex_units_simd_compact_offsets_parallel_reusing(&valid, workers, &mut scratch)
                    .unwrap();
            for (index, stream) in retried.iter().enumerate() {
                assert_eq!(stream.source(), valid[index]);
                assert_eq!(stream.starts().as_ptr(), allocations[index]);
                let expected = lex_unit_simd_compact_offsets_reusing(
                    valid[index],
                    &mut SimdCompactOffsetsScratch::default(),
                )
                .unwrap();
                assert_eq!(*stream, expected);
            }
        }
    }
}
