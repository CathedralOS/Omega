// Stage 00 lexer (`source-lexer`): turns admitted UTF-8 source text into one of three
// representations—a 5-byte/token SoA `TokenStream` (`lex_unit_reusing`), a 1-bit/byte
// `BitmaskTokenIndex` (`bitmask_index`), or a 4-byte/token `SimdCompactOffsets`
// (`simd_compact`)—plus a stack-buffered `PullTokenCursor` (`pull_cursor`) for streaming
// declaration batches directly into Stage 01 parsing.
//
// In `ByteScanner::fill_tokens`, we slide a 72-byte window (64 payload bytes plus 8 bytes
// of lookahead so unaligned `u64` loads never cross the slice end) through `prepare_chunk`.
// `simd::classify_chunk64` builds byte-class bitmasks in vector registers, pre-merges
// unambiguous two-byte punctuation (`::`, `->`, `==`, `+=`, etc.) into `starts`, and drains
// clean chunks 4 tokens per iteration using `FAST_TOKEN_KIND_U8` (256-byte direct table) and
// the 128-entry perfect hash `KEYWORD_HASH_TABLE`. Chunks containing strings, comments,
// floats, radix literals, or cross-boundary tokens route through `scan_chunk_with_complex_compact`,
// and any remaining `< 72`-byte tail finishes in `fill_tokens_scalar_compact`.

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
mod literals {
    mod numbers;
    mod quoted_bytes;
}
mod pull_cursor;

#[allow(unsafe_code)]
mod simd;
mod simd_compact;

pub use bitmask_index::{
    BitmaskTokenCursor, BitmaskTokenIndex, BitmaskTokenScratch, ParallelBitmaskScratch,
    index_unit_bitmask_reusing, index_units_bitmask_parallel, index_units_bitmask_parallel_reusing,
};
pub use pull_cursor::{LOOKAHEAD_RING_CAPACITY, PullToken, PullTokenCursor};
pub use simd_compact::{
    ParallelSimdCompactOffsetsScratch, SimdCompactOffsets, SimdCompactOffsetsScratch,
    lex_unit_simd_compact_offsets_reusing, lex_units_simd_compact_offsets_parallel,
    lex_units_simd_compact_offsets_parallel_reusing,
};

use std::sync::atomic::{AtomicUsize, Ordering};

use diagnostics::{Diagnostic, LexRefusalKind};
use source_text::{SourcePosition, Span};
use tokens::{
    CommentKind, CompactTokenKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind, TokenScratch, TokenStream,
};

// Across source/ files over 512 bytes the 95th percentile is one token
// per 3.32 bytes. Leave four spare slots for the SIMD drain.
fn token_capacity(source_bytes: usize) -> usize {
    (source_bytes / 3 + 4).max(16)
}

/// Scans one admitted source into a 5-byte/token SoA [`TokenStream`], reusing `scratch`.
pub fn lex_unit_reusing<'source>(
    source: &'source str,
    scratch: &mut TokenScratch,
) -> Result<TokenStream<'source>, LexError> {
    if source.len() > u32::MAX as usize {
        return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
    }
    let capacity = token_capacity(source.len());
    let mut tokens = TokenStream::with_scratch(source, capacity, scratch);
    match ByteScanner::new(source).fill_tokens(&mut tokens) {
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

    if worker_count <= 1 {
        let mut out = Vec::with_capacity(count);
        for (source_index, &source) in sources.iter().enumerate() {
            match lex_unit_reusing(source, &mut scratch.slots[source_index]) {
                Ok(stream) => out.push(stream),
                Err(error) => {
                    scratch.recycle(out);
                    return Err((source_index, error));
                }
            }
        }
        return Ok(out);
    }

    let mut work_order: Vec<usize> = (0..count).collect();
    if count > worker_count * 2 {
        work_order.sort_unstable_by(|&left, &right| sources[right].len().cmp(&sources[left].len()));
    }

    // Lock-free thread-local parallel lexing: each worker owns a disjoint slice of
    // retained `TokenScratch` slots and steals file indices via a single `AtomicUsize`,
    // with zero `Mutex` locks in the hot loop.
    let mut worker_scratch_pools: Vec<Vec<TokenScratch>> =
        (0..worker_count).map(|_| Vec::new()).collect();
    for (slot_index, slot) in scratch.slots.drain(..count).enumerate() {
        worker_scratch_pools[slot_index % worker_count].push(slot);
    }
    let next_work_order_index = AtomicUsize::new(0);
    let earliest_error_source_index = AtomicUsize::new(usize::MAX);

    let worker_results: Vec<(
        Vec<(usize, TokenStream<'source>)>,
        Option<(usize, LexError)>,
        Vec<TokenScratch>,
    )> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for mut local_pool in worker_scratch_pools {
            let work_order = &work_order;
            let next_work_order_index = &next_work_order_index;
            let earliest_error_source_index = &earliest_error_source_index;
            handles.push(scope.spawn(move || {
                let mut worker_streams = Vec::with_capacity((count / worker_count) + 8);
                let mut local_error: Option<(usize, LexError)> = None;
                loop {
                    let work_order_index = next_work_order_index.fetch_add(1, Ordering::Relaxed);
                    if work_order_index >= count {
                        break;
                    }
                    let source_index = work_order[work_order_index];
                    if source_index >= earliest_error_source_index.load(Ordering::Relaxed) {
                        continue;
                    }
                    let mut local_scratch = local_pool.pop().unwrap_or_default();
                    match lex_unit_reusing(sources[source_index], &mut local_scratch) {
                        Ok(stream) => {
                            // The stream now owns both buffers. Leave the next warm slot on top.
                            worker_streams.push((source_index, stream));
                        }
                        Err(error) => {
                            local_pool.push(local_scratch);
                            earliest_error_source_index.fetch_min(source_index, Ordering::Relaxed);
                            if local_error
                                .as_ref()
                                .is_none_or(|(prev, _)| source_index < *prev)
                            {
                                local_error = Some((source_index, error));
                            }
                        }
                    }
                }
                (worker_streams, local_error, local_pool)
            }));
        }
        handles
            .into_iter()
            .map(|handle| handle.join().expect("compact lexer worker panicked"))
            .collect()
    });

    let mut earliest_source_error: Option<(usize, LexError)> = None;
    let mut streams_by_source: Vec<Option<TokenStream<'source>>> =
        (0..count).map(|_| None).collect();
    for (streams, local_error, local_pool) in worker_results {
        scratch.slots.extend(local_pool);
        if let Some((err_idx, err)) = local_error
            && earliest_source_error
                .as_ref()
                .is_none_or(|(prev, _)| err_idx < *prev)
        {
            earliest_source_error = Some((err_idx, err));
        }
        for (source_index, stream) in streams {
            streams_by_source[source_index] = Some(stream);
        }
    }

    if let Some(error) = earliest_source_error {
        for stream in streams_by_source.into_iter().flatten() {
            let mut slot = TokenScratch::default();
            stream.recycle(&mut slot);
            scratch.slots.push(slot);
        }
        scratch.slots.truncate(count);
        return Err(error);
    }

    Ok(streams_by_source
        .into_iter()
        .map(|slot| slot.expect("every source index lexed"))
        .collect())
}

pub(crate) fn resolve_thread_count(requested: usize, work_items: usize) -> usize {
    let base = if requested == 0 {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    } else {
        requested
    };
    base.max(1).min(work_items.max(1))
}

/// Direct byte -> `TokenKind` table for the zero-branch Stage 2 fast path.
pub(crate) const FAST_TOKEN_KIND: [TokenKind; 256] = {
    let mut table = [TokenKind::Whitespace; 256];
    table[b' ' as usize] = TokenKind::Whitespace;
    table[b'\t' as usize] = TokenKind::Whitespace;
    table[b'\r' as usize] = TokenKind::Whitespace;
    table[b'\n' as usize] = TokenKind::Whitespace;

    let mut b = b'a';
    while b <= b'z' {
        table[b as usize] = TokenKind::Identifier;
        b += 1;
    }
    let mut b = b'A';
    while b <= b'Z' {
        table[b as usize] = TokenKind::Identifier;
        b += 1;
    }
    table[b'_' as usize] = TokenKind::Identifier;

    let mut b = b'0';
    while b <= b'9' {
        table[b as usize] =
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                base: NumericBase::Decimal,
                empty_digits: false,
                has_suffix: false,
            }));
        b += 1;
    }

    table[b'(' as usize] = TokenKind::Punctuation(PunctuationKind::LeftParen);
    table[b')' as usize] = TokenKind::Punctuation(PunctuationKind::RightParen);
    table[b',' as usize] = TokenKind::Punctuation(PunctuationKind::Comma);
    table[b';' as usize] = TokenKind::Punctuation(PunctuationKind::Semicolon);
    table[b'{' as usize] = TokenKind::Punctuation(PunctuationKind::LeftBrace);
    table[b'}' as usize] = TokenKind::Punctuation(PunctuationKind::RightBrace);
    table[b'[' as usize] = TokenKind::Punctuation(PunctuationKind::LeftBracket);
    table[b']' as usize] = TokenKind::Punctuation(PunctuationKind::RightBracket);
    table[b'@' as usize] = TokenKind::Punctuation(PunctuationKind::At);
    table[b'$' as usize] = TokenKind::Punctuation(PunctuationKind::Dollar);
    table[b'^' as usize] = TokenKind::Punctuation(PunctuationKind::Caret);
    table[b'#' as usize] = TokenKind::Punctuation(PunctuationKind::Hash);
    table[b'~' as usize] = TokenKind::Punctuation(PunctuationKind::Tilde);
    table[b'?' as usize] = TokenKind::Punctuation(PunctuationKind::Question);
    table[b'\\' as usize] = TokenKind::Punctuation(PunctuationKind::Backslash);
    table[b'\'' as usize] = TokenKind::Punctuation(PunctuationKind::Apostrophe);

    table[b':' as usize] = TokenKind::Punctuation(PunctuationKind::Colon);
    table[b'=' as usize] = TokenKind::Punctuation(PunctuationKind::Equal);
    table[b'!' as usize] = TokenKind::Punctuation(PunctuationKind::Exclamation);
    table[b'>' as usize] = TokenKind::Punctuation(PunctuationKind::Greater);
    table[b'&' as usize] = TokenKind::Punctuation(PunctuationKind::Ampersand);
    table[b'|' as usize] = TokenKind::Punctuation(PunctuationKind::Pipe);
    table[b'+' as usize] = TokenKind::Punctuation(PunctuationKind::Plus);
    table[b'-' as usize] = TokenKind::Punctuation(PunctuationKind::Minus);
    table[b'*' as usize] = TokenKind::Punctuation(PunctuationKind::Asterisk);
    table[b'%' as usize] = TokenKind::Punctuation(PunctuationKind::Percent);
    table[b'<' as usize] = TokenKind::Punctuation(PunctuationKind::Less);
    table[b'.' as usize] = TokenKind::Punctuation(PunctuationKind::Dot);
    table[b'/' as usize] = TokenKind::Punctuation(PunctuationKind::Slash);

    table
};

/// Direct byte -> 1-byte compact `TokenKind` table (256 bytes, 4 cache lines).
const FAST_TOKEN_KIND_U8: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut byte_index = 0;
    while byte_index < 256 {
        table[byte_index] = CompactTokenKind::from_token_kind(FAST_TOKEN_KIND[byte_index]).0;
        byte_index += 1;
    }
    table
};

/// Compact 16-byte aligned slot for the 128-entry perfect hash table (2 KiB total).
#[derive(Clone, Copy)]
#[repr(C, align(16))]
pub(crate) struct KeywordSlot {
    pub(crate) word: u64, // First <= 8 bytes of the keyword/operator packed little-endian; `u64::MAX` means empty slot.
    pub(crate) kind: TokenKind,
    pub(crate) len: u8, // Exact byte length for <= 8-byte entries; `0xFF` sentinel for the 3 longer keywords checked by `verify_long_keyword`.
    pub(crate) shift: u8, // `(8 - len) * 8` for <= 8-byte entries so `((word ^ kw.word) << shift) == 0` masks off trailing bytes.
    pub(crate) compact_kind: u8,
    _pad: u8,
}

const EMPTY_KW_SLOT: KeywordSlot = KeywordSlot {
    word: u64::MAX,
    kind: TokenKind::Identifier,
    len: 0,
    shift: 0,
    compact_kind: 0,
    _pad: 0,
};

#[inline(always)]
pub(crate) const fn fast_multi_slot(w16: u16, len: usize) -> usize {
    (((w16 as usize) ^ (len << 8)).wrapping_mul(46189) >> 11) & 127
}

const FAST_MULTI_ENTRIES: &[(&[u8], TokenKind)] = &[
    (b"as", TokenKind::Keyword(KeywordKind::As)),
    (
        b"calling_convention",
        TokenKind::Keyword(KeywordKind::CallingConvention),
    ),
    (b"capability", TokenKind::Keyword(KeywordKind::Capability)),
    (b"contains", TokenKind::Keyword(KeywordKind::Contains)),
    (b"data", TokenKind::Keyword(KeywordKind::Data)),
    (b"else", TokenKind::Keyword(KeywordKind::Else)),
    (b"false", TokenKind::Keyword(KeywordKind::False)),
    (b"foreign", TokenKind::Keyword(KeywordKind::Foreign)),
    (b"host", TokenKind::Keyword(KeywordKind::Host)),
    (b"if", TokenKind::Keyword(KeywordKind::If)),
    (b"let", TokenKind::Keyword(KeywordKind::Let)),
    (b"library", TokenKind::Keyword(KeywordKind::Library)),
    (b"loop", TokenKind::Keyword(KeywordKind::Loop)),
    (b"machine", TokenKind::Keyword(KeywordKind::Machine)),
    (b"match", TokenKind::Keyword(KeywordKind::Match)),
    (b"owns", TokenKind::Keyword(KeywordKind::Owns)),
    (b"platform", TokenKind::Keyword(KeywordKind::Platform)),
    (b"public", TokenKind::Keyword(KeywordKind::Public)),
    (b"return", TokenKind::Keyword(KeywordKind::Return)),
    (b"self", TokenKind::Keyword(KeywordKind::SelfValue)),
    (b"state", TokenKind::Keyword(KeywordKind::State)),
    (b"struct", TokenKind::Keyword(KeywordKind::Struct)),
    (b"target", TokenKind::Keyword(KeywordKind::Target)),
    (b"transition", TokenKind::Keyword(KeywordKind::Transition)),
    (b"true", TokenKind::Keyword(KeywordKind::True)),
    (b"use", TokenKind::Keyword(KeywordKind::Use)),
    (b"when", TokenKind::Keyword(KeywordKind::When)),
    (b"while", TokenKind::Keyword(KeywordKind::While)),
    // All 24 unambiguous two-byte punctuation operators (`<<` and `..` can extend to 3 bytes)
    (b"::", TokenKind::Punctuation(PunctuationKind::ColonColon)),
    (b"==", TokenKind::Punctuation(PunctuationKind::EqualEqual)),
    (
        b"!=",
        TokenKind::Punctuation(PunctuationKind::ExclamationEqual),
    ),
    (b">=", TokenKind::Punctuation(PunctuationKind::GreaterEqual)),
    (b"&&", TokenKind::Punctuation(PunctuationKind::AndAnd)),
    (b"||", TokenKind::Punctuation(PunctuationKind::PipePipe)),
    (b"+%", TokenKind::Punctuation(PunctuationKind::PlusWrapping)),
    (
        b"+|",
        TokenKind::Punctuation(PunctuationKind::PlusSaturating),
    ),
    (b"+!", TokenKind::Punctuation(PunctuationKind::PlusTrapping)),
    (b"+=", TokenKind::Punctuation(PunctuationKind::PlusEqual)),
    (b"->", TokenKind::Punctuation(PunctuationKind::Arrow)),
    (
        b"-%",
        TokenKind::Punctuation(PunctuationKind::MinusWrapping),
    ),
    (
        b"-|",
        TokenKind::Punctuation(PunctuationKind::MinusSaturating),
    ),
    (
        b"-!",
        TokenKind::Punctuation(PunctuationKind::MinusTrapping),
    ),
    (b"-=", TokenKind::Punctuation(PunctuationKind::MinusEqual)),
    (
        b"*%",
        TokenKind::Punctuation(PunctuationKind::AsteriskWrapping),
    ),
    (
        b"*|",
        TokenKind::Punctuation(PunctuationKind::AsteriskSaturating),
    ),
    (
        b"*!",
        TokenKind::Punctuation(PunctuationKind::AsteriskTrapping),
    ),
    (
        b"*=",
        TokenKind::Punctuation(PunctuationKind::AsteriskEqual),
    ),
    (
        b"%%",
        TokenKind::Punctuation(PunctuationKind::PercentWrapping),
    ),
    (
        b"%|",
        TokenKind::Punctuation(PunctuationKind::PercentSaturating),
    ),
    (
        b"%!",
        TokenKind::Punctuation(PunctuationKind::PercentTrapping),
    ),
    (b"%=", TokenKind::Punctuation(PunctuationKind::PercentEqual)),
    (b"<=", TokenKind::Punctuation(PunctuationKind::LessEqual)),
];

pub(crate) const KEYWORD_HASH_TABLE: [KeywordSlot; 128] = {
    let mut table = [EMPTY_KW_SLOT; 128];
    let mut entry_index = 0;
    while entry_index < FAST_MULTI_ENTRIES.len() {
        let (bytes, kind) = FAST_MULTI_ENTRIES[entry_index];
        let leading_byte_pair = u16::from_le_bytes([bytes[0], bytes[1]]);
        let slot = fast_multi_slot(leading_byte_pair, bytes.len());
        assert!(
            table[slot].word == u64::MAX,
            "fast multi perfect hash collision"
        );
        let mut word = 0u64;
        let mut packed_byte_index = 0;
        let packed_byte_count = if bytes.len() < 8 { bytes.len() } else { 8 };
        while packed_byte_index < packed_byte_count {
            word |= (bytes[packed_byte_index] as u64) << (packed_byte_index * 8);
            packed_byte_index += 1;
        }
        let shift = if bytes.len() <= 8 {
            ((8 - bytes.len()) * 8) as u8
        } else {
            0
        };
        table[slot] = KeywordSlot {
            word,
            kind,
            len: if bytes.len() <= 8 {
                bytes.len() as u8
            } else {
                0xFF
            },
            shift,
            compact_kind: CompactTokenKind::from_token_kind(kind).0,
            _pad: 0,
        };
        entry_index += 1;
    }
    table
};

const KEYWORD_BYTES_TABLE: [&[u8]; 128] = {
    let mut table: [&[u8]; 128] = [b""; 128];
    let mut entry_index = 0;
    while entry_index < FAST_MULTI_ENTRIES.len() {
        let (bytes, _) = FAST_MULTI_ENTRIES[entry_index];
        let leading_byte_pair = u16::from_le_bytes([bytes[0], bytes[1]]);
        let slot = fast_multi_slot(leading_byte_pair, bytes.len());
        table[slot] = bytes;
        entry_index += 1;
    }
    table
};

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

    fn fill_tokens(mut self, tokens: &mut TokenStream<'source>) -> Result<(), LexError> {
        let bytes = self.source.as_bytes();
        // One bounds check covers the chunk and its eight bytes of lookahead.
        while let Some(window) = bytes.array_windows::<72>().nth(self.offset) {
            let chunk_start = self.offset;
            let (masks, starts, bad, last_bit) = prepare_chunk(window);
            let chunk_end = chunk_start + 64;

            let safe_bad = bad & ((1u64 << last_bit) - 1);
            if safe_bad == 0 && last_bit > 0 {
                tokens.extend_raw_with(|kinds, starts_buffer| {
                    simd::drain_clean_chunk_compact(
                        window,
                        chunk_start as u32,
                        starts,
                        last_bit,
                        kinds,
                        starts_buffer,
                        resolve_fast_kind_compact,
                    );
                });
                self.offset = chunk_start + last_bit as usize;
                continue;
            }

            self.scan_chunk_with_complex_compact(
                window,
                chunk_start,
                masks,
                starts,
                bad,
                last_bit,
                tokens,
            )?;
            if self.offset < chunk_end {
                self.offset = chunk_end;
            }
        }

        self.fill_tokens_scalar_compact(tokens)
    }

    #[cold]
    #[inline(never)]
    fn scan_chunk_with_complex_compact(
        &mut self,
        window: &[u8; 72],
        chunk_start: usize,
        masks: simd::ChunkMasks,
        mut starts: u64,
        bad: u64,
        last_bit: u32,
        tokens: &mut TokenStream<'source>,
    ) -> Result<(), LexError> {
        let bytes = self.source.as_bytes();
        let chunk_end = chunk_start + 64;
        let mut remaining_bad = bad;
        while starts != 0 {
            let stop_bit = if remaining_bad != 0 {
                remaining_bad.trailing_zeros().min(last_bit)
            } else {
                last_bit
            };

            let mut bit = starts.trailing_zeros() as usize;
            if bit < stop_bit as usize {
                let (next_starts, next_bit) = tokens.extend_raw_with(|kinds, starts_buffer| {
                    simd::drain_run_compact(
                        window,
                        chunk_start as u32,
                        starts,
                        bit,
                        stop_bit as usize,
                        kinds,
                        starts_buffer,
                        resolve_fast_kind_compact,
                    )
                });
                starts = next_starts;
                bit = next_bit;
            }

            let current_bit = bit;
            let start = chunk_start + current_bit;
            let first = simd::load_u8(window, current_bit & 63);

            if current_bit == last_bit as usize && ((remaining_bad >> current_bit) & 1 == 0) {
                if (((masks.maybe_multi | masks.colon | masks.amp | masks.digit) >> current_bit)
                    & 1)
                    != 0
                {
                    self.offset = start;
                    self.scan_complex_in_chunk_compact(
                        start,
                        first,
                        current_bit,
                        masks.ident_cont,
                        tokens,
                    )?;
                } else if ((masks.ws >> current_bit) & 1) != 0 {
                    self.offset = chunk_end;
                    if matches!(window[64], b' ' | b'\t' | b'\r' | b'\n') {
                        self.extend_ws();
                    }
                    tokens.push_raw(CompactTokenKind::WHITESPACE, start);
                } else if ((masks.ident_cont >> current_bit) & 1) != 0 {
                    if first == b'r' && current_bit == 63 && matches!(window[64], b'"' | b'#') {
                        self.offset = chunk_end;
                        if let Some(raw_end) = self.raw_quote_end() {
                            return Err(LexError::outside_lexical_profile(Span::new(
                                start, raw_end,
                            )));
                        }
                    }
                    self.offset = chunk_end;
                    if is_identifier_continue(window[64]) {
                        self.extend_ident();
                    }
                    let keyword_or_ident = classify_ident_or_keyword(&bytes[start..self.offset]);
                    tokens.push_kind(keyword_or_ident, start);
                } else {
                    self.offset = start + 1;
                    tokens.push_raw(FAST_TOKEN_KIND_U8[first as usize], start);
                }
                break;
            }

            if ((masks.maybe_multi | masks.colon | masks.amp) >> (current_bit & 63)) & 1 != 0
                && first != b'.'
            {
                let (punctuation, width) = scan_multi_punct(first, &window[current_bit & 63..]);
                let end = start + width;
                tokens.push_kind(TokenKind::Punctuation(punctuation), start);
                self.offset = end;
                if end >= chunk_end {
                    break;
                }
                let next_bit = end - chunk_start;
                let keep = u64::MAX << next_bit;
                starts &= keep;
                remaining_bad &= keep;
                continue;
            }

            if (masks.digit >> (current_bit & 63)) & 1 != 0 {
                let remaining = (!masks.ident_cont) >> current_bit;
                if remaining != 0 {
                    let run = remaining.trailing_zeros() as usize;
                    let end_bit = current_bit + run;
                    let run_mask = ((1u64 << run) - 1) << current_bit;
                    if (masks.digit & run_mask) == run_mask && window[end_bit & 63] != b'.' {
                        let end = chunk_start + end_bit;
                        tokens.push_raw(FAST_TOKEN_KIND_U8[b'0' as usize], start);
                        self.offset = end;
                        let keep = u64::MAX << end_bit;
                        starts &= keep;
                        remaining_bad &= keep;
                        continue;
                    }
                }
            }

            self.offset = start;
            self.scan_complex_in_chunk_compact(
                start,
                first,
                current_bit,
                masks.ident_cont,
                tokens,
            )?;
            if self.offset >= chunk_end {
                break;
            }
            let next_bit = self.offset - chunk_start;
            let keep = u64::MAX << next_bit;
            starts = (starts & keep) | (1u64 << next_bit);
            remaining_bad &= keep;
        }
        Ok(())
    }

    #[inline(never)]
    fn scan_complex_in_chunk_compact(
        &mut self,
        start: usize,
        first: u8,
        bit: usize,
        ident_cont_mask: u64,
        tokens: &mut TokenStream<'source>,
    ) -> Result<(), LexError> {
        let bytes = self.source.as_bytes();
        let kind = match first {
            b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                self.offset = start + 1;
                if first == b'r'
                    && let Some(end) = self.raw_quote_end()
                {
                    return Err(LexError::outside_lexical_profile(Span::new(start, end)));
                }
                while self.peek().is_some_and(is_identifier_continue) {
                    self.offset += 1;
                }
                classify_ident_or_keyword(&bytes[start..self.offset])
            }
            b'#' => {
                self.offset = start + 1;
                TokenKind::Punctuation(PunctuationKind::Hash)
            }
            b':' | b'=' | b'!' | b'>' | b'&' | b'|' | b'+' | b'-' | b'*' | b'%' | b'<' => {
                let (punctuation, width) = scan_multi_punct(first, &bytes[start..]);
                self.offset = start + width;
                TokenKind::Punctuation(punctuation)
            }
            b'0'..=b'9' => {
                let remaining = (!ident_cont_mask) >> bit;
                if remaining != 0 {
                    let end = start + remaining.trailing_zeros() as usize;
                    if first != b'0'
                        && bytes.get(end) != Some(&b'.')
                        && all_ascii_digits(&bytes[start..end])
                    {
                        self.offset = end;
                        TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                            base: NumericBase::Decimal,
                            empty_digits: false,
                            has_suffix: false,
                        }))
                    } else {
                        self.offset = start + 1;
                        self.scan_number(first)
                    }
                } else {
                    self.offset = start + 1;
                    self.scan_number(first)
                }
            }
            b'.' => {
                self.offset = start + 1;
                match bytes.get(self.offset).copied() {
                    Some(b'0'..=b'9') => self.scan_number(b'.'),
                    Some(b'.') => {
                        if bytes.get(self.offset + 1) == Some(&b'=') {
                            self.offset += 2;
                            TokenKind::Punctuation(PunctuationKind::DotDotEqual)
                        } else {
                            self.offset += 1;
                            TokenKind::Punctuation(PunctuationKind::DotDot)
                        }
                    }
                    _ => TokenKind::Punctuation(PunctuationKind::Dot),
                }
            }
            b'/' => {
                self.offset = start + 1;
                match bytes.get(self.offset).copied() {
                    Some(b'/') => {
                        self.offset += 1;
                        let rest = &bytes[self.offset..];
                        self.offset += find_byte(b'\n', rest).unwrap_or(rest.len());
                        TokenKind::Comment(CommentKind::Line)
                    }
                    Some(b'*') => {
                        self.offset += 1;
                        self.scan_block_comment(start)?;
                        TokenKind::Comment(CommentKind::Block)
                    }
                    Some(b'%') => {
                        self.offset += 1;
                        TokenKind::Punctuation(PunctuationKind::SlashWrapping)
                    }
                    Some(b'|') => {
                        self.offset += 1;
                        TokenKind::Punctuation(PunctuationKind::SlashSaturating)
                    }
                    Some(b'!') => {
                        self.offset += 1;
                        TokenKind::Punctuation(PunctuationKind::SlashTrapping)
                    }
                    Some(b'=') => {
                        self.offset += 1;
                        TokenKind::Punctuation(PunctuationKind::SlashEqual)
                    }
                    _ => TokenKind::Punctuation(PunctuationKind::Slash),
                }
            }
            b'"' => {
                self.offset = start + 1;
                tokens.try_push_decoded(start, |out| self.scan_quoted(start, out))?;
                return Ok(());
            }
            _ => {
                let character = self.source[start..].chars().next().unwrap();
                return Err(LexError::outside_lexical_profile(Span::new(
                    start,
                    start + character.len_utf8(),
                )));
            }
        };
        tokens.push_kind(kind, start);
        Ok(())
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

    #[cold]
    #[inline(never)]
    fn extend_ws(&mut self) {
        let bytes = self.bytes();
        while self.offset + 64 <= bytes.len() {
            let chunk: &[u8; 64] = bytes[self.offset..self.offset + 64]
                .try_into()
                .expect("checked 64-byte window");
            let ws = simd::classify_chunk64(chunk).ws;
            let run = (!ws).trailing_zeros() as usize;
            self.offset += run;
            if run < 64 {
                return;
            }
        }
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.offset += 1;
        }
    }

    #[cold]
    #[inline(never)]
    fn extend_ident(&mut self) {
        let bytes = self.bytes();
        while self.offset + 64 <= bytes.len() {
            let chunk: &[u8; 64] = bytes[self.offset..self.offset + 64]
                .try_into()
                .expect("checked 64-byte window");
            let id = simd::classify_chunk64(chunk).ident_cont;
            let run = (!id).trailing_zeros() as usize;
            self.offset += run;
            if run < 64 {
                return;
            }
        }
        while self.peek().is_some_and(is_identifier_continue) {
            self.offset += 1;
        }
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

#[inline(always)]
fn prepare_chunk(window: &[u8; 72]) -> (simd::ChunkMasks, u64, u64, u32) {
    let chunk: &[u8; 64] = window[..64].try_into().expect("64-byte prefix");
    let m = simd::classify_chunk64(chunk);

    let ws_starts = m.ws & !(m.ws << 1);
    let id_starts = m.ident_cont & !(m.ident_cont << 1);
    let other = !(m.ws | m.ident_cont);
    let mut starts = ws_starts | id_starts | other;

    let always_complex = !(m.ws | m.ident_cont | m.simple_punct | m.maybe_multi | m.colon | m.amp);
    let cc = m.colon & (m.colon >> 1);
    let aa = m.amp & (m.amp >> 1);
    let pair_iso = cc | aa;
    let bad_iso = if ((cc & (cc >> 1)) | (aa & (aa >> 1))) != 0 {
        pair_iso
    } else {
        starts &= !(pair_iso << 1);
        0
    };
    let digit_starts = id_starts & m.digit;
    let bad_digit_inside = m.digit & (((m.ident_cont & !m.digit) | m.maybe_multi) >> 1);
    let mut bad_digits = 0u64;
    if digit_starts != 0 && bad_digit_inside != 0 {
        let mut ds = digit_starts;
        while ds != 0 {
            let d = ds.trailing_zeros() as usize;
            ds &= ds - 1;
            let rem = (!m.ident_cont) >> d;
            if rem == 0 {
                bad_digits |= 1u64 << d;
            } else {
                let run = rem.trailing_zeros() as usize;
                let end_bit = d + run;
                let run_mask = ((1u64 << run) - 1) << d;
                if (m.digit & run_mask) != run_mask || simd::load_u8(window, end_bit) == b'.' {
                    bad_digits |= 1u64 << d;
                }
            }
        }
    }
    let maybe_pair = m.maybe_multi & ((m.maybe_multi | m.digit) >> 1);
    let mut bad =
        always_complex | ((always_complex >> 1) & m.ident_cont) | maybe_pair | bad_digits | bad_iso;

    // Pre-merge unambiguous 2-byte punctuation operators (`::`, `->`, `==`, `!=`,
    // `<=`, `>=`, `&&`, `||`, `+=`, `-=`, etc.) branchlessly into `starts` so they
    // flow through the fast loop without fragmenting the chunk.
    if maybe_pair != 0 {
        let mut pending_pairs = maybe_pair;
        while pending_pairs != 0 {
            let punctuation_offset = pending_pairs.trailing_zeros() as usize;
            let punctuation_word = simd::load_u16_le(window, punctuation_offset);
            let kw = KEYWORD_HASH_TABLE[fast_multi_slot(punctuation_word, 2)];
            let is_op2 = (kw.len == 2) & ((kw.word as u16) == punctuation_word);
            let first_byte = punctuation_word as u8;
            let is_single = !is_op2 & (first_byte != b'.') & (first_byte != b'<');
            let op2_bit = (is_op2 as u64) << punctuation_offset;
            let single_bit = (is_single as u64) << punctuation_offset;
            let skip_next = is_op2
                | (punctuation_word == u16::from_le_bytes(*b"<<"))
                | (punctuation_word == u16::from_le_bytes(*b".."));
            starts &= !(op2_bit << 1);
            bad &= !(op2_bit | (op2_bit << 1) | single_bit);
            pending_pairs &= !((skip_next as u64) << (punctuation_offset + 1));
            pending_pairs &= pending_pairs - 1;
        }
    }

    // Stop the clean drain before the final token start in the 64-byte chunk so a token
    // extending past byte 63 is re-entered as the start of the next 72-byte window instead
    // of being truncated at the chunk boundary.
    let last_bit = 63 - starts.leading_zeros();
    (m, starts, bad, last_bit)
}

#[inline(always)]
fn resolve_fast_kind_compact(window: &[u8; 72], b: usize, word: u64, tok_len: usize) -> u8 {
    let base_kind = FAST_TOKEN_KIND_U8[(word as u8) as usize];
    let slot = fast_multi_slot(word as u16, tok_len);
    let kw = KEYWORD_HASH_TABLE[slot];
    let matched = ((word ^ kw.word) << kw.shift) == 0;
    let is_short_kw = matched & (kw.len as usize == tok_len);
    let mut kind = if is_short_kw {
        kw.compact_kind
    } else {
        base_kind
    };
    if ((kw.len == 0xFF) & matched) && verify_long_keyword(window, b, tok_len) {
        kind = kw.compact_kind;
    }
    kind
}

/// Inline tail verification for the 3 keywords longer than 8 bytes
/// (`capability`, `transition`, `calling_convention`), after the first 8 bytes matched.
#[cold]
#[inline(never)]
fn verify_long_keyword(window: &[u8; 72], b: usize, tok_len: usize) -> bool {
    if tok_len == 10 {
        let tail = simd::load_u16_le(window, (b + 8) & 63);
        if simd::load_u8(window, b) == b'c' {
            tail == u16::from_le_bytes(*b"ty")
        } else {
            tail == u16::from_le_bytes(*b"on")
        }
    } else if tok_len == 18 && b + 18 <= 64 {
        // `calling_convention` (len 18): bytes 8..18 == b"convention"
        let mid = simd::load_u64_le(window, b + 8);
        let tail = simd::load_u16_le(window, b + 16);
        mid == u64::from_le_bytes(*b"conventi") && tail == u16::from_le_bytes(*b"on")
    } else {
        false
    }
}

#[inline(always)]
pub(crate) fn all_ascii_digits(bytes: &[u8]) -> bool {
    bytes.iter().all(|b| b.is_ascii_digit())
}

#[inline(always)]
pub(crate) fn scan_multi_punct(first: u8, slice: &[u8]) -> (PunctuationKind, usize) {
    let next = slice.get(1).copied();
    match first {
        b':' => match next {
            Some(b':') => (PunctuationKind::ColonColon, 2),
            _ => (PunctuationKind::Colon, 1),
        },
        b'=' => match next {
            Some(b'=') => (PunctuationKind::EqualEqual, 2),
            _ => (PunctuationKind::Equal, 1),
        },
        b'!' => match next {
            Some(b'=') => (PunctuationKind::ExclamationEqual, 2),
            _ => (PunctuationKind::Exclamation, 1),
        },
        b'>' => match next {
            Some(b'=') => (PunctuationKind::GreaterEqual, 2),
            _ => (PunctuationKind::Greater, 1),
        },
        b'&' => match next {
            Some(b'&') => (PunctuationKind::AndAnd, 2),
            _ => (PunctuationKind::Ampersand, 1),
        },
        b'|' => match next {
            Some(b'|') => (PunctuationKind::PipePipe, 2),
            _ => (PunctuationKind::Pipe, 1),
        },
        b'+' => match next {
            Some(b'%') => (PunctuationKind::PlusWrapping, 2),
            Some(b'|') => (PunctuationKind::PlusSaturating, 2),
            Some(b'!') => (PunctuationKind::PlusTrapping, 2),
            Some(b'=') => (PunctuationKind::PlusEqual, 2),
            _ => (PunctuationKind::Plus, 1),
        },
        b'-' => match next {
            Some(b'>') => (PunctuationKind::Arrow, 2),
            Some(b'%') => (PunctuationKind::MinusWrapping, 2),
            Some(b'|') => (PunctuationKind::MinusSaturating, 2),
            Some(b'!') => (PunctuationKind::MinusTrapping, 2),
            Some(b'=') => (PunctuationKind::MinusEqual, 2),
            _ => (PunctuationKind::Minus, 1),
        },
        b'*' => match next {
            Some(b'%') => (PunctuationKind::AsteriskWrapping, 2),
            Some(b'|') => (PunctuationKind::AsteriskSaturating, 2),
            Some(b'!') => (PunctuationKind::AsteriskTrapping, 2),
            Some(b'=') => (PunctuationKind::AsteriskEqual, 2),
            _ => (PunctuationKind::Asterisk, 1),
        },
        b'%' => match next {
            Some(b'%') => (PunctuationKind::PercentWrapping, 2),
            Some(b'|') => (PunctuationKind::PercentSaturating, 2),
            Some(b'!') => (PunctuationKind::PercentTrapping, 2),
            Some(b'=') => (PunctuationKind::PercentEqual, 2),
            _ => (PunctuationKind::Percent, 1),
        },
        b'<' => match next {
            Some(b'=') => (PunctuationKind::LessEqual, 2),
            Some(b'<') => match slice.get(2).copied() {
                Some(b'%') => (PunctuationKind::LessLessWrapping, 3),
                Some(b'|') => (PunctuationKind::LessLessSaturating, 3),
                Some(b'!') => (PunctuationKind::LessLessTrapping, 3),
                _ => (PunctuationKind::LessLess, 2),
            },
            _ => (PunctuationKind::Less, 1),
        },
        _ => unreachable!(),
    }
}

/// O(1) perfect-hash keyword classification matching `KeywordKind::from_lexeme`.
#[inline(always)]
pub(crate) fn classify_ident_or_keyword(bytes: &[u8]) -> TokenKind {
    let len = bytes.len();
    if len < 2 {
        return TokenKind::Identifier;
    }
    let w16 = u16::from_le_bytes([bytes[0], bytes[1]]);
    let slot = fast_multi_slot(w16, len);
    if bytes == KEYWORD_BYTES_TABLE[slot] {
        return KEYWORD_HASH_TABLE[slot].kind;
    }
    TokenKind::Identifier
}

pub(crate) fn find_byte(needle: u8, bytes: &[u8]) -> Option<usize> {
    simd::find_byte(needle, bytes)
}

pub(crate) fn find_byte2(a: u8, b: u8, bytes: &[u8]) -> Option<usize> {
    simd::find_byte2(a, b, bytes)
}

pub(crate) fn find_byte4(a: u8, b: u8, c: u8, d: u8, bytes: &[u8]) -> Option<usize> {
    simd::find_byte4(a, b, c, d, bytes)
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
    pub message: String,
    pub span: Span,
    location: Option<(std::path::PathBuf, SourcePosition)>,
}

impl LexError {
    #[cold]
    #[inline(never)]
    fn new(kind: LexRefusalKind, message: impl Into<String>, span: Span) -> Self {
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
    pub fn with_location(mut self, path: std::path::PathBuf, position: SourcePosition) -> Self {
        self.location = Some((path, position));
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
            None => Diagnostic::error(self.message).with_refusal_kind(self.kind),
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
                simd::classify_chunk64(&chunk),
                simd::scalar_impl::classify_chunk64(&chunk),
                "mismatch for byte range {base}..{}",
                base as usize + 64
            );
            assert_eq!(
                simd::classify_chunk64_sol(&chunk),
                simd::scalar_impl::classify_chunk64_sol(&chunk),
                "sol mismatch for byte range {base}..{}",
                base as usize + 64
            );
        }
    }

    #[test]
    fn simd_compact_mask64_matches_bit_enumeration_on_all_byte_patterns() {
        let mut out = Vec::new();
        for pattern in 0u64..256 {
            let mask = pattern
                | (pattern << 8)
                | (pattern.wrapping_mul(3) << 16)
                | ((pattern ^ 0xAA) << 32)
                | ((pattern ^ 0x55) << 56);
            out.clear();
            simd::compact_mask64_into(mask, 1024, &mut out);
            let expected: Vec<u32> = (0u32..64)
                .filter(|&bit| ((mask >> bit) & 1) != 0)
                .map(|bit| 1024 + bit)
                .collect();
            assert_eq!(
                out, expected,
                "compact_mask64_into mismatch for mask={mask:#018x}"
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
    fn fast_keyword_classifier_matches_token_vocabulary() {
        let samples = [
            "as",
            "calling_convention",
            "capability",
            "contains",
            "data",
            "else",
            "false",
            "foreign",
            "host",
            "if",
            "let",
            "library",
            "loop",
            "machine",
            "match",
            "owns",
            "platform",
            "public",
            "return",
            "self",
            "state",
            "struct",
            "target",
            "transition",
            "true",
            "use",
            "when",
            "while",
            "a",
            "IF",
            "_if",
            "letter",
            "machine2",
            "calling_convention_extra",
            "zzzz",
        ];
        for s in samples {
            let expected = KeywordKind::from_lexeme(s)
                .map(TokenKind::Keyword)
                .unwrap_or(TokenKind::Identifier);
            assert_eq!(classify_ident_or_keyword(s.as_bytes()), expected, "{s}");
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
}
