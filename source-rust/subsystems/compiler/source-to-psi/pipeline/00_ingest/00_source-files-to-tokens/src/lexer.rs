// Stage 00 lexer (`source-lexer`): turns admitted UTF-8 source text into one of three
// representations—a 5-byte/token SoA `TokenStream` (`lex_unit_reusing`), a 1-bit/byte
// `BitmaskTokenIndex` (`bitmask_index`), or a 4-byte/token `SimdCompactOffsets`
// (`simd_compact`)—plus a stack-buffered `PullTokenCursor` (`pull_cursor`) for streaming
// declaration batches directly into Stage 01 parsing.
//
// Stage 1 emits one token-start mask per 64 source bytes. For full streams,
// simd::compact_and_fill_kinds selects the host kernel. On AVX-512 VBMI2 it
// compacts lane positions once, then uses them for both the u32 start column
// and byte lookups. The final partial chunk uses exact source bounds.

// Scope boundary: source loading has already refused non-UTF-8 bytes, so this crate operates
// strictly on `&str`. We recognize token boundaries, decode quoted byte escapes, and reject
// syntax outside Lexical Profile V1 (raw strings, `\u` escapes, raw newlines in strings,
// non-ASCII outside comments/strings) without deciding numeric value types or parsing grammar.

// Provenance: `lex_unit_scalar_oracle` in this file is the scalar reference implementation.
// Differential equivalence against the scalar oracle, corpus throughput benchmarks, and
// lexical-profile boundary tests live in `tests/` (`simd_equivalence.rs`, `byte_inputs.rs`,
// `lexing.rs`, `source_batches.rs`, `source_coverage.rs`, `token_boundaries.rs`) and
// `benchmarks/` (`lexer_timing.rs`, `stage1_scan.rs`).

#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]
#![deny(clippy::wildcard_enum_match_arm)]

mod bitmask_index;
mod compact_prefixes;
mod literals {
    mod numbers;
    mod quoted_bytes;
}
mod pull_cursor;

#[allow(unsafe_code)]
#[path = "simd/simd.rs"]
mod simd;
#[cfg(target_arch = "x86_64")]
mod simd_avx2_pass2;
mod simd_compact;
#[cfg(all(target_arch = "aarch64", target_endian = "little"))]
mod simd_neon_pass2;

pub use bitmask_index::{
    BitmaskTokenCursor, BitmaskTokenIndex, BitmaskTokenScratch, NonTriviaBitmaskIndex,
    NonTriviaBitmaskScratch, ParallelBitmaskScratch, index_unit_bitmask_reusing,
    index_unit_non_trivia_bitmask_reusing, index_units_bitmask_parallel,
    index_units_bitmask_parallel_reusing,
};
pub use pull_cursor::{LOOKAHEAD_RING_CAPACITY, PullToken, PullTokenCursor};
pub use simd_compact::{
    ParallelSimdCompactOffsetsScratch, SimdCompactOffsets, SimdCompactOffsetsScratch,
    lex_unit_simd_compact_offsets_reusing, lex_units_simd_compact_offsets_parallel,
    lex_units_simd_compact_offsets_parallel_reusing,
};

use std::cell::RefCell;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use compact_prefixes::{
    FAST_TOKEN_KIND_128, FAST_TOKEN_KIND_U8, FAST_TOKEN_KIND_WITH_SPECIAL, FIRST_PREFIX_MASK_128,
    SECOND_PREFIX_MASK_128, SPECIAL_WIDE_FIRST, WIDE_FAST_KIND_128, classify_ident_or_keyword,
    classify_ident_or_keyword_compact, classify_punct_pair_compact, resolve_fast_kind_from_word,
};
use diagnostics::{Diagnostic, LexRefusalKind};
use source_text::{SourcePosition, Span};
use tokens::{
    CommentKind, CompactTokenKind, DecodedLiteralEntry, IntegerLiteralKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind, TokenScratch, TokenStream,
};

thread_local! {
    static STAGE1_START_MASKS: RefCell<Vec<u64>> = const { RefCell::new(Vec::new()) };
}

/// Release thread-local lexer scratch buffers retained on this thread.
pub fn purge_thread_local_scratch() {
    let _ = STAGE1_START_MASKS.try_with(|cell| {
        if let Ok(mut masks) = cell.try_borrow_mut() {
            *masks = Vec::new();
        }
    });
}

const COMPACT_DEC_INT: u8 = CompactTokenKind::from_token_kind(TokenKind::NumericLiteral(
    NumericLiteralKind::Integer(IntegerLiteralKind {
        base: NumericBase::Decimal,
        empty_digits: false,
        has_suffix: false,
    }),
))
.0;

const COMPACT_DEC_INT_SUFFIX: u8 = CompactTokenKind::from_token_kind(TokenKind::NumericLiteral(
    NumericLiteralKind::Integer(IntegerLiteralKind {
        base: NumericBase::Decimal,
        empty_digits: false,
        has_suffix: true,
    }),
))
.0;

// Across source/ files over 512 bytes the 95th percentile is one token per 3.32 bytes.
pub(crate) fn token_capacity(source_bytes: usize) -> usize {
    (source_bytes / 3 + 4).max(16)
}

#[inline(always)]
pub(crate) fn classify_number_compact(source: &str, bytes: &[u8], start: usize, end: usize) -> u8 {
    let first = bytes[start];
    if first != b'.' && !(first == b'0' && matches!(bytes[start + 1] | 0x20, b'b' | b'o' | b'x')) {
        let mut cursor = start + 1;
        while cursor < end {
            let byte = bytes[cursor];
            if !byte.is_ascii_digit() && byte != b'_' {
                break;
            }
            cursor += 1;
        }
        if cursor == end {
            return COMPACT_DEC_INT;
        }
        let next = bytes[cursor];
        if next != b'.' && (next | 0x20) != b'e' {
            return COMPACT_DEC_INT_SUFFIX;
        }
    }
    let mut scanner = ByteScanner::at(source, start + 1);
    CompactTokenKind::from_token_kind(scanner.scan_number(first)).0
}

#[inline(always)]
pub(crate) fn classify_multi_punct_or_comment_compact(
    source: &str,
    bytes: &[u8],
    start: usize,
    end: usize,
    width: usize,
) -> u8 {
    let first = bytes[start];
    if first == b'/' {
        let second = bytes[start + 1];
        if second == b'/' {
            return CompactTokenKind::COMMENT_LINE;
        }
        if second == b'*' {
            return CompactTokenKind::COMMENT_BLOCK;
        }
    }
    if first == b'.' {
        if width == 2 && bytes[start + 1] == b'.' {
            return CompactTokenKind::encode_punctuation(PunctuationKind::DotDot);
        }
        if width == 3 && bytes[start + 1] == b'.' && bytes[start + 2] == b'=' {
            return CompactTokenKind::encode_punctuation(PunctuationKind::DotDotEqual);
        }
        return classify_number_compact(source, bytes, start, end);
    }
    if width == 2 {
        let pair = u16::from_le_bytes([first, bytes[start + 1]]);
        return classify_punct_pair_compact(pair);
    }
    match bytes[start + 2] {
        b'%' => CompactTokenKind::encode_punctuation(PunctuationKind::LessLessWrapping),
        b'|' => CompactTokenKind::encode_punctuation(PunctuationKind::LessLessSaturating),
        b'!' => CompactTokenKind::encode_punctuation(PunctuationKind::LessLessTrapping),
        _ => unreachable!("Stage 1 only emits valid 3-byte punctuation"),
    }
}

#[cold]
#[inline(never)]
fn decode_string_token(
    source: &str,
    bytes: &[u8],
    token_index: usize,
    start: usize,
    end: usize,
    decoded_entries: &mut Vec<DecodedLiteralEntry>,
    decoded_bytes: &mut Option<Arc<Vec<u8>>>,
) -> u8 {
    let out = Arc::make_mut(decoded_bytes.get_or_insert_with(|| Arc::new(Vec::new())));
    let inner = &bytes[start + 1..end - 1];
    if simd::find_byte(b'\\', inner).is_none() {
        out.extend_from_slice(inner);
    } else {
        let mut scanner = ByteScanner::at(source, start + 1);
        let decoded = scanner.scan_quoted(start, out);
        debug_assert!(decoded.is_ok());
    }
    decoded_entries.push(DecodedLiteralEntry {
        token_index: token_index as u32,
        byte_end: out.len() as u32,
    });
    CompactTokenKind::STRING_LITERAL
}

#[inline(always)]
fn classify_special_wide_token(
    source: &str,
    bytes: &[u8],
    token_index: usize,
    start: usize,
    end: usize,
    first: u8,
    decoded_entries: &mut Vec<DecodedLiteralEntry>,
    decoded_bytes: &mut Option<Arc<Vec<u8>>>,
) -> u8 {
    if first.is_ascii_digit() {
        return classify_number_compact(source, bytes, start, end);
    }
    if first == b'"' {
        return decode_string_token(
            source,
            bytes,
            token_index,
            start,
            end,
            decoded_entries,
            decoded_bytes,
        );
    }
    classify_multi_punct_or_comment_compact(source, bytes, start, end, end - start)
}

/// Compact only significant tokens and publish the corresponding structural
/// masks and exact terminal byte offsets in the worker's reusable columns.
pub fn structural_tokens<'source>(
    index: &mut NonTriviaBitmaskIndex<'source>,
    scratch: &mut TokenScratch,
) -> TokenStream<'source> {
    let source = index.source();
    let non_trivia_count = index.non_trivia_len();
    let mut tokens = TokenStream::with_scratch(source, non_trivia_count, scratch);
    let bytes = source.as_bytes();
    let (starts_masks, non_trivia_masks, structure) = index.parts_mut();
    let ends = structure.begin_compacted();
    tokens.build_with(|kinds, starts, decoded_entries, decoded_bytes| {
        let fast_count = simd::compact_and_fill_non_trivia(
            simd::NonTriviaInput {
                bytes,
                starts_masks,
                non_trivia_masks,
                non_trivia_count,
            },
            starts,
            ends,
            kinds,
            simd::FastKindTables {
                fast_kind_128: &FAST_TOKEN_KIND_128,
                wide_fast_kind_128: &WIDE_FAST_KIND_128,
                first_prefix_mask_128: &FIRST_PREFIX_MASK_128,
                second_prefix_mask_128: &SECOND_PREFIX_MASK_128,
                fast_simd_kinds: simd::FastSimdKinds {
                    identifier: CompactTokenKind::IDENTIFIER,
                    dec_int_suffix: COMPACT_DEC_INT_SUFFIX,
                    arrow: CompactTokenKind::encode_punctuation(PunctuationKind::Arrow),
                    dot_dot: CompactTokenKind::encode_punctuation(PunctuationKind::DotDot),
                    less_equal: CompactTokenKind::encode_punctuation(PunctuationKind::LessEqual),
                    comment_line: CompactTokenKind::COMMENT_LINE,
                },
            },
            |word, start, width, base| resolve_fast_kind_from_word(bytes, start, word, width, base),
            |token_index, start, end, first| {
                classify_special_wide_token(
                    source,
                    bytes,
                    token_index,
                    start,
                    end,
                    first,
                    decoded_entries,
                    decoded_bytes,
                )
            },
        );
        for (token_index, &start) in starts[..non_trivia_count]
            .iter()
            .enumerate()
            .skip(fast_count)
        {
            let start = start as usize;
            let end = ends[token_index] as usize;
            let width = end - start;
            let first = bytes[start];
            let code = if width == 1 {
                FAST_TOKEN_KIND_U8[first as usize]
            } else if SPECIAL_WIDE_FIRST[first as usize] != 0 {
                classify_special_wide_token(
                    source,
                    bytes,
                    token_index,
                    start,
                    end,
                    first,
                    decoded_entries,
                    decoded_bytes,
                )
            } else if first >= b'A' && first != b'|' {
                classify_ident_or_keyword_compact(bytes, start, width)
            } else {
                classify_multi_punct_or_comment_compact(source, bytes, start, end, width)
            };
            kinds.push(code);
        }
    });
    structure.index_kinds(tokens.kinds_raw());
    tokens
}

/// Scans one admitted source into a 5-byte/token SoA [`TokenStream`], reusing `scratch`.
pub fn lex_unit_reusing<'source>(
    source: &'source str,
    scratch: &mut TokenScratch,
) -> Result<TokenStream<'source>, LexError> {
    if source.len() > u32::MAX as usize {
        return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
    }
    if source.is_empty() {
        let mut tokens = TokenStream::with_scratch(source, 0, scratch);
        tokens.finish();
        return Ok(tokens);
    }

    STAGE1_START_MASKS.with(|cell| {
        let mut starts_masks = cell.borrow_mut();
        let token_count = bitmask_index::scan_unit_bitmask_into(source, &mut starts_masks)?;
        // Include the SIMD store slack on first allocation to avoid immediately
        // growing both columns again during compaction.
        let mut tokens = TokenStream::with_scratch(source, token_count + 64, scratch);
        tokens.build_with(|kinds, starts, decoded_entries, decoded_bytes| {
            populate_stream_from_bitmask(
                source,
                &starts_masks,
                token_count,
                kinds,
                starts,
                decoded_entries,
                decoded_bytes,
            );
        });
        Ok(tokens)
    })
}

/// Populates `starts`, `kinds`, and decoded quoted-literal columns for `source` from its
/// Stage 1 bitmask using the SIMD Pass 2a compaction and Pass 2b kind-classification pipeline.
#[inline]
pub(crate) fn populate_stream_from_bitmask(
    source: &str,
    starts_masks: &[u64],
    token_count: usize,
    kinds: &mut Vec<u8>,
    starts: &mut Vec<u32>,
    decoded_entries: &mut Vec<DecodedLiteralEntry>,
    decoded_bytes: &mut Option<Arc<Vec<u8>>>,
) {
    let bytes = source.as_bytes();
    let fast_count = simd::compact_and_fill_kinds(
        simd::BitmaskInput {
            bytes,
            starts_masks,
            token_count,
        },
        starts,
        kinds,
        &FAST_TOKEN_KIND_WITH_SPECIAL,
        simd::FastKindTables {
            fast_kind_128: &FAST_TOKEN_KIND_128,
            wide_fast_kind_128: &WIDE_FAST_KIND_128,
            first_prefix_mask_128: &FIRST_PREFIX_MASK_128,
            second_prefix_mask_128: &SECOND_PREFIX_MASK_128,
            fast_simd_kinds: simd::FastSimdKinds {
                identifier: CompactTokenKind::IDENTIFIER,
                dec_int_suffix: COMPACT_DEC_INT_SUFFIX,
                arrow: CompactTokenKind::encode_punctuation(PunctuationKind::Arrow),
                dot_dot: CompactTokenKind::encode_punctuation(PunctuationKind::DotDot),
                less_equal: CompactTokenKind::encode_punctuation(PunctuationKind::LessEqual),
                comment_line: CompactTokenKind::COMMENT_LINE,
            },
        },
        |word, start, width, base| resolve_fast_kind_from_word(bytes, start, word, width, base),
        |token_index, start, end, first| {
            classify_special_wide_token(
                source,
                bytes,
                token_index,
                start,
                end,
                first,
                decoded_entries,
                decoded_bytes,
            )
        },
    );
    for token_index in fast_count..token_count {
        let start = starts[token_index] as usize;
        let end = starts[token_index + 1] as usize;
        let width = end - start;
        let first = bytes[start];
        let code = if width == 1 {
            FAST_TOKEN_KIND_U8[first as usize]
        } else if SPECIAL_WIDE_FIRST[first as usize] != 0 {
            classify_special_wide_token(
                source,
                bytes,
                token_index,
                start,
                end,
                first,
                decoded_entries,
                decoded_bytes,
            )
        } else if first <= b' ' {
            CompactTokenKind::WHITESPACE
        } else if first >= b'A' && first != b'|' {
            classify_ident_or_keyword_compact(bytes, start, width)
        } else {
            classify_multi_punct_or_comment_compact(source, bytes, start, end, width)
        };
        kinds.push(code);
    }
}

/// Scalar reference lexer kept for differential equivalence testing.
#[doc(hidden)]
pub fn lex_unit_scalar_oracle<'source>(
    source: &'source str,
    scratch: &mut TokenScratch,
) -> Result<TokenStream<'source>, LexError> {
    if source.len() > u32::MAX as usize {
        return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
    }
    let capacity = source.len().saturating_div(3).max(16);
    let mut tokens = TokenStream::with_scratch(source, capacity, scratch);
    match ByteScanner::new(source).fill_tokens_scalar_compact(&mut tokens) {
        Ok(()) => {
            tokens.finish();
            Ok(tokens)
        }
        Err(error) => {
            tokens.recycle(scratch);
            Err(error)
        }
    }
}

/// Reusable scratch pool for repeated multi-core lexing of a file corpus.
#[derive(Default)]
pub struct ParallelCompactScratch {
    slots: Vec<TokenScratch>,
}

impl ParallelCompactScratch {
    /// Returns the number of retained per-file scratch buffers.
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// Returns `true` if no scratch buffers are retained.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// Recycles a vector of [`TokenStream`]s back into this scratch pool.
    pub fn recycle(&mut self, streams: Vec<TokenStream<'_>>) {
        self.slots.resize_with(streams.len(), TokenScratch::default);
        for (stream, slot) in streams.into_iter().zip(self.slots.iter_mut()) {
            stream.recycle(slot);
        }
    }
}

/// Lexes a batch of source units into compact 5-byte/token SoA streams in parallel using
/// `std::thread::scope` (zero external dependencies), preserving exact input order and
/// deterministic lowest-index error reporting.
///
/// Pass `threads == 0` to use `std::thread::available_parallelism()`.
pub fn lex_units_compact_parallel<'source>(
    sources: &[&'source str],
    threads: usize,
) -> Result<Vec<TokenStream<'source>>, (usize, LexError)> {
    let mut scratch = ParallelCompactScratch::default();
    lex_units_compact_parallel_reusing(sources, threads, &mut scratch)
}

/// Lexes a batch of source units into compact 5-byte/token SoA streams in parallel, reusing
/// pre-allocated buffers from `scratch` to avoid repeated OS allocations and page faults.
///
/// Pass `threads == 0` to use `std::thread::available_parallelism()`.
pub fn lex_units_compact_parallel_reusing<'source>(
    sources: &[&'source str],
    threads: usize,
    scratch: &mut ParallelCompactScratch,
) -> Result<Vec<TokenStream<'source>>, (usize, LexError)> {
    let count = sources.len();
    if count == 0 {
        return Ok(Vec::new());
    }

    let worker_count = resolve_thread_count(threads, count);
    if scratch.slots.len() < count {
        scratch.slots.resize_with(count, TokenScratch::default);
    }

    let slots = &mut scratch.slots[..count];
    let earliest_error = AtomicUsize::new(count);

    fn lex_compact_stream_batch<'source>(
        first_source_index: usize,
        sources: &[&'source str],
        slots: &mut [TokenScratch],
        earliest_error: &AtomicUsize,
        capacity: usize,
    ) -> Result<Vec<TokenStream<'source>>, (usize, LexError)> {
        let mut streams: Vec<TokenStream<'source>> = Vec::with_capacity(capacity);
        for (offset, (&source, slot)) in sources.iter().zip(slots.iter_mut()).enumerate() {
            let source_index = first_source_index + offset;
            if source_index >= earliest_error.load(Ordering::Relaxed) {
                for (stream, prev_slot) in streams.into_iter().zip(slots.iter_mut()) {
                    stream.recycle(prev_slot);
                }
                return Err((
                    usize::MAX,
                    LexError::outside_lexical_profile(Span::new(0, 0)),
                ));
            }
            match lex_unit_reusing(source, slot) {
                Ok(stream) => streams.push(stream),
                Err(error) => {
                    earliest_error.fetch_min(source_index, Ordering::Relaxed);
                    for (stream, prev_slot) in streams.into_iter().zip(slots.iter_mut()) {
                        stream.recycle(prev_slot);
                    }
                    return Err((source_index, error));
                }
            }
        }
        Ok(streams)
    }

    if worker_count <= 1 {
        return lex_compact_stream_batch(0, sources, slots, &earliest_error, count);
    }

    // Contiguous byte-balanced static partitioning: each file `i` always reuses its own
    // capacity-matched `scratch.slots[i]` with zero mutexes, zero atomic work-stealing
    // contention, and zero scratch-size shuffling across runs.
    let batch_results: Vec<(usize, Result<Vec<TokenStream<'source>>, (usize, LexError)>)> =
        std::thread::scope(|scope| {
            let mut ranges = bitmask_index::byte_balanced_ranges(sources, worker_count);
            let first = ranges.next().expect("nonempty batch");
            let (first_slots, mut remaining_slots) = slots.split_at_mut(first.len());
            let mut workers = Vec::with_capacity(ranges.len());
            for range in ranges {
                let range_start = range.start;
                let (worker_slots, unassigned) = remaining_slots.split_at_mut(range.len());
                remaining_slots = unassigned;
                let earliest_error = &earliest_error;
                workers.push(scope.spawn(move || {
                    (
                        range_start,
                        lex_compact_stream_batch(
                            range_start,
                            &sources[range],
                            worker_slots,
                            earliest_error,
                            worker_slots.len(),
                        ),
                    )
                }));
            }
            let mut results = Vec::with_capacity(workers.len() + 1);
            results.push((
                first.start,
                lex_compact_stream_batch(
                    first.start,
                    &sources[first],
                    first_slots,
                    &earliest_error,
                    count,
                ),
            ));
            for worker in workers {
                results.push(worker.join().expect("compact lexer worker panicked"));
            }
            results
        });

    let mut earliest_source_error: Option<(usize, LexError)> = None;
    for (_, batch) in &batch_results {
        if let Err((err_idx, lex_error)) = batch
            && *err_idx < count
            && earliest_source_error
                .as_ref()
                .is_none_or(|(prev, _)| *err_idx < *prev)
        {
            earliest_source_error = Some((*err_idx, lex_error.clone()));
        }
    }
    if let Some(error) = earliest_source_error {
        for (range_start, streams) in batch_results
            .into_iter()
            .filter_map(|(start, batch_result)| batch_result.ok().map(|streams| (start, streams)))
        {
            let batch_len = streams.len();
            for (stream, slot) in streams
                .into_iter()
                .zip(slots[range_start..range_start + batch_len].iter_mut())
            {
                stream.recycle(slot);
            }
        }
        scratch.slots.truncate(count);
        return Err(error);
    }

    // The caller's partition already occupies the prefix of the final allocation.
    let mut batches = batch_results.into_iter();
    let mut out = batches
        .next()
        .expect("nonempty batch")
        .1
        .expect("first partition succeeded");
    for (_, batch) in batches {
        out.extend(batch.expect("no batch failed"));
    }
    Ok(out)
}

pub(crate) fn resolve_thread_count(requested: usize, work_items: usize) -> usize {
    let base = if requested == 0 {
        std::thread::available_parallelism()
            .map(|parallelism| parallelism.get())
            .unwrap_or(1)
    } else {
        requested
    };
    base.max(1).min(work_items.max(1))
}

/// Source loading has already admitted UTF-8. Syntax delimiters are ASCII, so
/// the scanner can skip comment and literal contents using byte offsets.
pub(crate) struct ByteScanner<'source> {
    pub(crate) source: &'source str,
    pub(crate) offset: usize,
}

impl<'source> ByteScanner<'source> {
    fn new(source: &'source str) -> Self {
        Self {
            source,
            offset: if source.starts_with('\u{feff}') { 3 } else { 0 },
        }
    }

    #[inline(always)]
    pub(crate) fn at(source: &'source str, offset: usize) -> Self {
        Self { source, offset }
    }

    #[inline(always)]
    fn bytes(&self) -> &'source [u8] {
        self.source.as_bytes()
    }

    #[inline(always)]
    fn peek(&self) -> Option<u8> {
        self.peek_ahead(0)
    }

    #[inline(always)]
    fn peek_ahead(&self, distance: usize) -> Option<u8> {
        self.bytes().get(self.offset + distance).copied()
    }

    #[inline(never)]
    fn fill_tokens_scalar_compact(
        mut self,
        tokens: &mut TokenStream<'source>,
    ) -> Result<(), LexError> {
        while let Some(first) = self.peek() {
            let start = self.offset;
            self.offset += 1;
            if first == b'"' {
                tokens.try_push_decoded(start, |out| self.scan_quoted(start, out))?;
            } else {
                let kind = self.scan_token(start, first)?;
                tokens.push_kind(kind, start);
            }
        }
        Ok(())
    }

    pub(crate) fn scan_token(&mut self, start: usize, first: u8) -> Result<TokenKind, LexError> {
        let kind = match first {
            b' ' | b'\t' | b'\r' | b'\n' => {
                while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
                    self.offset += 1;
                }
                TokenKind::Whitespace
            }
            b'/' if self.peek() == Some(b'/') => {
                // Leave the line feed for the next whitespace token.
                self.offset += 1;
                let rest = &self.bytes()[self.offset..];
                self.offset += find_byte(b'\n', rest).unwrap_or(rest.len());
                TokenKind::Comment(CommentKind::Line)
            }
            b'/' if self.peek() == Some(b'*') => {
                self.offset += 1;
                self.scan_block_comment(start)?;
                TokenKind::Comment(CommentKind::Block)
            }
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                if first == b'r'
                    && let Some(end) = self.raw_quote_end()
                {
                    return Err(LexError::outside_lexical_profile(Span::new(start, end)));
                }
                while self.peek().is_some_and(is_identifier_continue) {
                    self.offset += 1;
                }
                classify_ident_or_keyword(&self.bytes()[start..self.offset])
            }
            b'0'..=b'9' => self.scan_number(first),
            b'.' if self.peek().is_some_and(|next| next.is_ascii_digit()) => {
                self.scan_number(first)
            }
            _ => {
                let Some((lexeme, kind)) = PunctuationKind::matching_prefix(&self.bytes()[start..])
                else {
                    let character = self.source[start..].chars().next().unwrap();
                    return Err(LexError::outside_lexical_profile(Span::new(
                        start,
                        start + character.len_utf8(),
                    )));
                };
                self.offset = start + lexeme.len();
                TokenKind::Punctuation(kind)
            }
        };
        Ok(kind)
    }

    #[inline(never)]
    fn scan_block_comment(&mut self, start: usize) -> Result<(), LexError> {
        let mut depth = 1usize;
        while let Some(distance) = find_byte2(b'/', b'*', &self.bytes()[self.offset..]) {
            self.offset += distance;
            let delimiter = self.bytes()[self.offset];
            self.offset += 1;
            match (delimiter, self.peek()) {
                (b'/', Some(b'*')) => {
                    depth += 1;
                    self.offset += 1;
                }
                (b'*', Some(b'/')) => {
                    depth -= 1;
                    self.offset += 1;
                    if depth == 0 {
                        return Ok(());
                    }
                }
                _ => {}
            }
        }
        Err(LexError::new(
            LexRefusalKind::UnterminatedBlockComment,
            "unterminated block comment",
            Span::new(start, self.source.len()),
        ))
    }

    pub(crate) fn raw_quote_end(&self) -> Option<usize> {
        let mut end = self.offset;
        while self.bytes().get(end) == Some(&b'#') {
            end += 1;
        }
        (self.bytes().get(end) == Some(&b'"')).then_some(end + 1)
    }
}

pub(crate) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    simd::find_byte(needle, bytes)
}

pub(crate) fn find_byte2(first_byte: u8, second_byte: u8, bytes: &[u8]) -> Option<usize> {
    simd::find_byte2(first_byte, second_byte, bytes)
}

pub(crate) fn find_byte4(
    first_byte: u8,
    second_byte: u8,
    third_byte: u8,
    fourth_byte: u8,
    bytes: &[u8],
) -> Option<usize> {
    simd::find_byte4(first_byte, second_byte, third_byte, fourth_byte, bytes)
}

#[inline(always)]
fn is_identifier_start(byte: u8) -> bool {
    byte.is_ascii_alphabetic() | (byte == b'_')
}

#[inline(always)]
pub(crate) fn is_identifier_continue(byte: u8) -> bool {
    is_identifier_start(byte) | byte.is_ascii_digit()
}

const OUTSIDE_LEXICAL_PROFILE_MESSAGE: &str = "token is not valid in Omega syntax";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LexError {
    pub kind: LexRefusalKind,
    pub message: std::sync::Arc<str>,
    pub span: Span,
    location: Option<(std::sync::Arc<std::path::Path>, SourcePosition)>,
}

impl LexError {
    #[cold]
    #[inline(never)]
    fn new(kind: LexRefusalKind, message: impl Into<std::sync::Arc<str>>, span: Span) -> Self {
        Self {
            kind,
            message: message.into(),
            span,
            location: None,
        }
    }

    #[cold]
    #[inline(never)]
    pub(crate) fn outside_lexical_profile(span: Span) -> Self {
        Self::new(
            LexRefusalKind::OutsideLexicalProfile,
            OUTSIDE_LEXICAL_PROFILE_MESSAGE,
            span,
        )
    }
}

impl LexError {
    /// Attaches source file path and line/column location for diagnostic formatting.
    pub fn with_location(
        mut self,
        path: impl Into<std::sync::Arc<std::path::Path>>,
        position: SourcePosition,
    ) -> Self {
        self.location = Some((path.into(), position));
        self
    }

    /// Formats the source location captured by the stage with its error message.
    #[cold]
    #[inline(never)]
    pub fn into_diagnostic(self) -> Diagnostic {
        match self.location {
            Some((path, position)) => {
                Diagnostic::error(diagnostics::located_message(&path, position, &self.message))
                    .with_refusal_kind(self.kind)
            }
            None => Diagnostic::error(self.message.as_ref()).with_refusal_kind(self.kind),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tokens::TokenScratch;

    #[test]
    fn simd_chunk_classifier_matches_scalar_on_all_256_bytes() {
        for base in [0u8, 64, 128, 192] {
            let mut chunk = [0u8; 64];
            for (i, slot) in chunk.iter_mut().enumerate() {
                *slot = base.wrapping_add(i as u8);
            }
            assert_eq!(
                simd::classify_chunk64_sol(&chunk),
                simd::scalar_impl::classify_chunk64_sol(&chunk),
                "sol mismatch for byte range {base}..{}",
                base as usize + 64
            );
        }
    }

    #[test]
    fn simd_compact_masks_matches_bit_enumeration_on_all_byte_patterns() {
        let mut out = Vec::new();
        for pattern in 0u64..256 {
            let mask = pattern
                | (pattern << 8)
                | (pattern.wrapping_mul(3) << 16)
                | ((pattern ^ 0xAA) << 32)
                | ((pattern ^ 0x55) << 56);
            let masks = [0u64, mask];
            let token_count = mask.count_ones() as usize;
            out.clear();
            simd::compact_masks_into(&masks, token_count, &mut out);
            let expected: Vec<u32> = (0u32..64)
                .filter(|&bit| ((mask >> bit) & 1) != 0)
                .map(|bit| 64 + bit)
                .collect();
            assert_eq!(
                out, expected,
                "compact_masks_into mismatch for mask={mask:#018x}"
            );
        }
    }

    #[test]
    fn simd_find_byte_helpers_match_scalar_across_all_lengths_and_positions() {
        for buffer_length in [
            0usize, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 160,
        ] {
            let mut search_buffer = vec![b'a'; buffer_length];
            assert_eq!(find_byte(b'\n', &search_buffer), None);
            assert_eq!(find_byte2(b'/', b'*', &search_buffer), None);
            assert_eq!(find_byte4(b'"', b'\\', b'\n', b'\r', &search_buffer), None);
            for match_offset in [
                0,
                1,
                15,
                16,
                17,
                31,
                32,
                63,
                64,
                65,
                buffer_length.saturating_sub(1),
            ] {
                if match_offset >= buffer_length {
                    continue;
                }
                search_buffer[match_offset] = b'\n';
                assert_eq!(find_byte(b'\n', &search_buffer), Some(match_offset));
                assert_eq!(
                    find_byte4(b'"', b'\\', b'\n', b'\r', &search_buffer),
                    Some(match_offset)
                );
                search_buffer[match_offset] = b'*';
                assert_eq!(find_byte2(b'/', b'*', &search_buffer), Some(match_offset));
                search_buffer[match_offset] = b'a';
            }
        }
    }

    #[test]
    fn keyword_lookalikes_remain_identifiers() {
        let samples = [
            "a",
            "IF",
            "_if",
            "letter",
            "machine2",
            "calling_convention_extra",
            "zzzz",
        ];
        for sample in samples {
            assert_eq!(
                classify_ident_or_keyword(sample.as_bytes()),
                TokenKind::Identifier,
                "{sample}"
            );
        }
    }

    #[test]
    fn simd_matches_scalar_oracle_across_chunk_boundaries() {
        let mut scratch_simd = TokenScratch::default();
        let mut scratch_scalar = TokenScratch::default();

        // Test every alignment offset from 0..=128 around tricky tokens.
        let tokens = [
            "machine",
            "calling_convention",
            "0xDEAD_BEEF_u64",
            "123.456e-7_f64",
            "0",
            "42",
            "r#\"raw\"",
            "r\"raw\"",
            "r_ident",
            "\"hello\\n\\xff\\\"world\"",
            "\"unterminated",
            "// line comment café\nnext",
            "/* nested /* block */ comment */",
            "/* unterminated",
            "<<! <<| <<% <<= ..= .. -> :: +! +| +% += >= >>",
            "é",
            "\0",
        ];

        for pad in [
            0usize, 1, 14, 15, 16, 17, 30, 31, 32, 33, 61, 62, 63, 64, 65, 127, 128,
        ] {
            let prefix = " ".repeat(pad);
            for tok in tokens {
                let input = format!("{prefix}{tok} tail_ident 123");
                let simd_res = lex_unit_reusing(&input, &mut scratch_simd);
                let scalar_res = lex_unit_scalar_oracle(&input, &mut scratch_scalar);
                assert_eq!(
                    simd_res, scalar_res,
                    "SIMD vs scalar mismatch at pad={pad}, tok={tok:?}"
                );
                if let Ok(s) = simd_res {
                    s.recycle(&mut scratch_simd);
                }
                if let Ok(s) = scalar_res {
                    s.recycle(&mut scratch_scalar);
                }
            }
        }
    }

    #[test]
    fn wave5_pmull_prefix_xor_and_find_escaped_match_scalar_reference() {
        // Exhaustively check `prefix_xor_u64` (`pmull` / `pclmulqdq` / portable) against scalar parity.
        let patterns: [u64; 10] = [
            0,
            1,
            u64::MAX,
            1u64 << 63,
            0x5555_5555_5555_5555,
            0xAAAA_AAAA_AAAA_AAAA,
            0x0102_0408_1020_4080,
            0x8000_0000_0000_0001,
            0x00FF_0000_FF00_00FF,
            0x1234_5678_9ABC_DEF0,
        ];
        for &mask in &patterns {
            let mut expected = 0u64;
            let mut parity = 0u64;
            for bit in 0..64 {
                parity ^= (mask >> bit) & 1;
                expected |= parity << bit;
            }
            assert_eq!(
                simd::prefix_xor_u64(mask),
                expected,
                "prefix_xor_u64 mismatch for mask={mask:#018x}"
            );
        }

        // Verify `find_escaped` across single, double, triple, and cross-chunk backslash runs.
        let backslash_cases: [(u64, u64); 8] = [
            (0, 0),
            (0, 1),
            (1u64 << 1, 0),
            (3u64 << 1, 0),
            (7u64 << 1, 0),
            (1u64 << 63, 0),
            (3u64 << 62, 0),
            (7u64 << 61, 0),
        ];
        for (backslash_mask, incoming_escape) in backslash_cases {
            let mut escape_carry = incoming_escape;
            let escaped_mask = simd::find_escaped(backslash_mask, &mut escape_carry);
            // Reference byte-by-byte escape state machine.
            let mut expected_escaped_mask = 0u64;
            let mut expected_escape_carry = incoming_escape != 0;
            for byte_index in 0..64 {
                if expected_escape_carry {
                    expected_escaped_mask |= 1u64 << byte_index;
                    expected_escape_carry = false;
                } else if ((backslash_mask >> byte_index) & 1) != 0 {
                    expected_escape_carry = true;
                }
            }
            assert_eq!(
                escaped_mask, expected_escaped_mask,
                "find_escaped mask mismatch for ({backslash_mask:#x}, {incoming_escape})"
            );
            assert_eq!(
                escape_carry,
                u64::from(expected_escape_carry),
                "find_escaped carry mismatch for ({backslash_mask:#x}, {incoming_escape})"
            );
        }
    }

    #[test]
    fn wave5_bitmask_pmull_and_comment_edge_cases_match_scalar_oracle() {
        let mut bm_scratch = BitmaskTokenScratch::default();
        let mut scalar_scratch = TokenScratch::default();
        let cases = [
            "\\\"outside_backslash_before_string\"",
            "\"escaped_quote\\\"and\\\\\" next_tok",
            "\"// not a line comment\" + \"/* not block */\"",
            "// \"not a string\n\"real_string\"",
            "a:::b::::c:::::d",
            "1e+; 1e-; 1_. ; 1_.5; .5; 1.5e+2_f64",
            "a..=b<<%c<<|d<<!e",
            "\"unterminated_at_exact_64",
            "\"raw\nnewline\"",
            "\"raw\rcarriage\"",
            "\"bad\\qescape\"",
            "r\"raw_string\"",
            "r##\"raw_string\"##",
            "// comment with utf8 café and \"quotes\"\nlet x = 1;",
            "/* outer /* inner */ outer */ let y = 2;",
            "let z = 3; // trailing comment no newline",
        ];
        for pad in [0usize, 1, 15, 31, 60, 61, 62, 63, 64, 65] {
            let prefix = " ".repeat(pad);
            for case in cases {
                let input = format!("{prefix}{case}");
                let bm_res = index_unit_bitmask_reusing(&input, &mut bm_scratch);
                let sc_res = lex_unit_scalar_oracle(&input, &mut scalar_scratch);
                match (bm_res, sc_res) {
                    (Ok(bm), Ok(sc)) => {
                        let bm_tokens: Vec<_> = bm.cursor().collect();
                        let sc_tokens: Vec<_> =
                            sc.iter().map(|token| (token.kind, token.span)).collect();
                        assert_eq!(
                            bm_tokens, sc_tokens,
                            "Wave 5 bitmask vs scalar mismatch at pad={pad}, case={case:?}"
                        );
                        bm.recycle(&mut bm_scratch);
                        sc.recycle(&mut scalar_scratch);
                    }
                    (Err(bm_err), Err(sc_err)) => {
                        assert_eq!(
                            bm_err, sc_err,
                            "Wave 5 bitmask vs scalar error mismatch at pad={pad}, case={case:?}"
                        );
                    }
                    (bm_other, sc_other) => {
                        panic!(
                            "Wave 5 Ok/Err mismatch at pad={pad}, case={case:?}: bm={bm_other:?}, sc={sc_other:?}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn non_trivia_bitmask_and_materialized_stream_match_scalar_oracle() {
        let mut nt_scratch = NonTriviaBitmaskScratch::default();
        let mut stream_scratch = TokenScratch::default();
        let mut scalar_scratch = TokenScratch::default();
        let cases = [
            "use process_list/platforms/darwin/bindings.omg as darwin_process_list;\n",
            "a / b; a /= b; a /% b; a /| b; a /! b; // comment\n/* block */ x + 1\n",
            "data P { x: i32; } machine m(a: i32) -> i32 { \"str\\n\" + 42u64 }\n",
            "let msg = \"hello world\"; let other = msg + \"!\"; return other;\n",
            "\"xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx\" + y\n",
            "a >> b; a > > b; a +% b; a + % b; |alias|::Item; | alias |::Item;\n",
            "0.5; 1.0; 1e+2; 1_. ; foo_0.bar; a:::b; a..=b; a<<%b;\n",
            "\u{feff}let bom_msg = \"abc\";\n",
        ];
        let assert_matches =
            |label: &str,
             input: &str,
             index: &NonTriviaBitmaskIndex<'_>,
             nt_stream: &TokenStream<'_>,
             expected: &[(TokenKind, Span, Option<Vec<u8>>)]| {
                let pop_starts: usize = index
                    .starts_masks()
                    .iter()
                    .map(|mask| mask.count_ones() as usize)
                    .sum();
                let pop_nt: usize = index
                    .non_trivia_masks()
                    .iter()
                    .map(|mask| mask.count_ones() as usize)
                    .sum();
                assert_eq!(
                    pop_starts,
                    index.len(),
                    "{label}: starts_masks popcnt mismatch for {input:?}"
                );
                assert_eq!(
                    pop_nt,
                    index.non_trivia_len(),
                    "{label}: non_trivia_masks popcnt mismatch for {input:?}"
                );
                assert_eq!(
                    nt_stream.len(),
                    expected.len(),
                    "{label}: non-trivia len mismatch for {input:?}"
                );
                for (i, (exp_kind, exp_span, exp_lit)) in expected.iter().enumerate() {
                    let start = nt_stream.starts()[i] as usize;
                    let end = index.structure().token_end(nt_stream.starts(), i);
                    assert_eq!(
                        nt_stream.kind(i),
                        *exp_kind,
                        "{label}: kind mismatch tok={i} for {input:?}"
                    );
                    assert_eq!(
                        Span::new(start, end),
                        *exp_span,
                        "{label}: span mismatch tok={i} for {input:?}"
                    );
                    assert_eq!(
                        nt_stream.literal_slice(i).map(<[u8]>::to_vec),
                        *exp_lit,
                        "{label}: literal mismatch tok={i} for {input:?}"
                    );
                }
            };
        use bitmask_index::NonTriviaScan;

        let mut tiers = vec![("scalar", NonTriviaScan::SplitRadix)];
        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        tiers.push(("neon", NonTriviaScan::Neon));
        #[cfg(target_arch = "x86_64")]
        {
            if std::is_x86_feature_detected!("avx2")
                && std::is_x86_feature_detected!("pclmulqdq")
                && std::is_x86_feature_detected!("bmi2")
                && std::is_x86_feature_detected!("bmi1")
                && std::is_x86_feature_detected!("popcnt")
            {
                tiers.push(("avx2", NonTriviaScan::X86(simd::X86SimdTier::Avx2)));
            }
            if std::is_x86_feature_detected!("avx512bw")
                && std::is_x86_feature_detected!("avx512vl")
                && std::is_x86_feature_detected!("avx512vbmi")
                && std::is_x86_feature_detected!("pclmulqdq")
                && std::is_x86_feature_detected!("bmi2")
                && std::is_x86_feature_detected!("bmi1")
                && std::is_x86_feature_detected!("popcnt")
            {
                tiers.push((
                    "avx512vbmi",
                    NonTriviaScan::X86(simd::X86SimdTier::Avx512Vbmi),
                ));
            }
        }
        let malformed = format!("{}/* open", "x ".repeat(70));
        for &(label, scan) in &tiers {
            assert!(
                bitmask_index::index_unit_non_trivia_bitmask_with_scan(
                    &malformed,
                    scan,
                    &mut nt_scratch
                )
                .is_err(),
                "{label} accepted an unterminated comment"
            );
            let empty =
                bitmask_index::index_unit_non_trivia_bitmask_with_scan("", scan, &mut nt_scratch)
                    .expect("empty input after a lexical error");
            assert_eq!(empty.non_trivia_len(), 0);
            empty.recycle(&mut nt_scratch);
        }
        for pad in 0usize..66 {
            let prefix = " ".repeat(pad);
            for case in cases {
                let input = if case.starts_with('\u{feff}') {
                    format!("\u{feff}{prefix}{}", &case['\u{feff}'.len_utf8()..])
                } else {
                    format!("{prefix}{case}")
                };
                let sc_stream =
                    lex_unit_scalar_oracle(&input, &mut scalar_scratch).expect("scalar valid");
                let expected: Vec<_> = sc_stream
                    .iter()
                    .enumerate()
                    .filter(|(_, token)| !token.kind.is_trivia())
                    .map(|(idx, token)| {
                        (
                            token.kind,
                            token.span,
                            sc_stream.literal_slice(idx).map(<[u8]>::to_vec),
                        )
                    })
                    .collect();

                for &(tier_name, tier) in &tiers {
                    let mut index = bitmask_index::index_unit_non_trivia_bitmask_with_scan(
                        &input,
                        tier,
                        &mut nt_scratch,
                    )
                    .expect("valid input");
                    let nt_stream = structural_tokens(&mut index, &mut stream_scratch);
                    assert_matches(tier_name, &input, &index, &nt_stream, &expected);
                    nt_stream.recycle(&mut stream_scratch);

                    // Also exercise the non-AVX-512 generic/AVX2 compaction path explicitly.
                    let mut generic_stream = TokenStream::with_scratch(
                        index.source(),
                        index.non_trivia_len(),
                        &mut stream_scratch,
                    );
                    let source = index.source();
                    let non_trivia_len = index.non_trivia_len();
                    let (starts_masks, non_trivia_masks, structure) = index.parts_mut();
                    let ends = structure.begin_compacted();
                    generic_stream.build_with(|kinds, starts, decoded_entries, decoded_bytes| {
                        let source_bytes = source.as_bytes();
                        let fast_count = simd::compact_and_fill_non_trivia_generic(
                            source_bytes,
                            starts_masks,
                            non_trivia_masks,
                            non_trivia_len,
                            starts,
                            ends,
                            kinds,
                        );
                        for token_index in fast_count..non_trivia_len {
                            let start = starts[token_index] as usize;
                            let end = ends[token_index] as usize;
                            let width = end - start;
                            let first = source_bytes[start];
                            let code = if width == 1 {
                                FAST_TOKEN_KIND_U8[first as usize]
                            } else if SPECIAL_WIDE_FIRST[first as usize] != 0 {
                                classify_special_wide_token(
                                    source,
                                    source_bytes,
                                    token_index,
                                    start,
                                    end,
                                    first,
                                    decoded_entries,
                                    decoded_bytes,
                                )
                            } else if first >= b'A' && first != b'|' {
                                classify_ident_or_keyword_compact(source_bytes, start, width)
                            } else {
                                classify_multi_punct_or_comment_compact(
                                    source,
                                    source_bytes,
                                    start,
                                    end,
                                    width,
                                )
                            };
                            kinds.push(code);
                        }
                    });
                    let generic_label = format!("{tier_name}+generic_compact");
                    assert_matches(&generic_label, &input, &index, &generic_stream, &expected);
                    generic_stream.recycle(&mut stream_scratch);
                    index.recycle(&mut nt_scratch);
                }

                sc_stream.recycle(&mut scalar_scratch);
            }
        }
    }

    #[test]
    fn structural_positions_match_raw_kinds_across_blocks_and_truncated_windows() {
        let mut masks = NonTriviaBitmaskScratch::default();
        let mut scratch = TokenScratch::default();
        let wide = format!("\"{}\"", "[(<,)]".repeat(55));
        let open_first = CompactTokenKind::encode_punctuation(PunctuationKind::LeftBrace);
        for padding in (0..=68).rev() {
            let text = format!(
                "{} ([{{ {wide} /*;]*/ >= <= -> && match || , ; < > }}]) // {{\n{}",
                "name ".repeat(padding),
                "inner(a[b], c) ".repeat(9)
            );
            let mut index = index_unit_non_trivia_bitmask_reusing(&text, &mut masks).unwrap();
            let tokens = structural_tokens(&mut index, &mut scratch);
            let kinds = tokens.kinds_raw();
            let structure = index.structure();
            for start in [0, 1, 63, 64, 65, kinds.len()] {
                for length in [0, 1, 63, 64, 65, kinds.len()] {
                    let end = (start + length).min(kinds.len());
                    let expected = (start..end).filter_map(|position| {
                        let code = kinds[position];
                        let opens = (open_first..=open_first + 2).contains(&code);
                        tokens::TokenStructure::indexes_code(code).then_some((position, opens))
                    });
                    assert!(
                        structure.events(start, end).eq(expected),
                        "padding {padding}, {start}..{end}"
                    );
                }
            }
            let quote = kinds
                .iter()
                .position(|&kind| kind == CompactTokenKind::STRING_LITERAL)
                .unwrap();
            let start = tokens.starts()[quote] as usize;
            assert_eq!(
                structure.token_end(tokens.starts(), quote),
                start + wide.len()
            );
            tokens.recycle(&mut scratch);
            index.recycle(&mut masks);
        }
    }

    #[test]
    fn scratch_reuse_clears_masks_after_an_error_and_an_empty_file() {
        let mut masks = NonTriviaBitmaskScratch::default();
        let mut scratch = TokenScratch::default();
        let source = "(data); ".repeat(100);
        let mut first = index_unit_non_trivia_bitmask_reusing(&source, &mut masks).unwrap();
        let tokens = structural_tokens(&mut first, &mut scratch);
        let starts_allocation = first.starts_masks().as_ptr();
        let ends_allocation = first.structure().ends().as_ptr();
        tokens.recycle(&mut scratch);
        first.recycle(&mut masks);
        assert!(index_unit_non_trivia_bitmask_reusing("\"", &mut masks).is_err());
        for text in ["", " // ]", "a /* } */ b", "[]"] {
            let mut index = index_unit_non_trivia_bitmask_reusing(text, &mut masks).unwrap();
            let tokens = structural_tokens(&mut index, &mut scratch);
            assert_eq!(index.starts_masks().as_ptr(), starts_allocation);
            assert_eq!(index.structure().ends().as_ptr(), ends_allocation);
            assert_eq!(
                index.structure().events(0, tokens.len()).count(),
                if text == "[]" { 2 } else { 0 }
            );
            tokens.recycle(&mut scratch);
            index.recycle(&mut masks);
        }
    }
}
