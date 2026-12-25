// Stack-buffered pull-stream token cursor and declaration-batch streamer that feeds Stage 01
// parsing directly from SIMD-indexed UTF-8 bytes without allocating a whole-file token vector.

use crate::bitmask_index::{classify_token_span_compact, scan_unit_bitmask_into};
use crate::{ByteScanner, LexError, populate_stream_from_bitmask};
use source_text::Span;
use tokens::{CompactTokenKind, PunctuationKind, TokenKind, TokenScratch, TokenStream};

/// Inline lookahead ring capacity (power of two for mask indexing).
pub const LOOKAHEAD_RING_CAPACITY: usize = 16;
const LOOKAHEAD_RING_MASK: usize = LOOKAHEAD_RING_CAPACITY - 1;

const KIND_SEMICOLON: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Semicolon);
const KIND_COMMA: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Comma);
const KIND_DOT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Dot);
const KIND_PLUS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Plus);
const KIND_MINUS: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Minus);
const KIND_ASTERISK: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Asterisk);
const KIND_SLASH: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Slash);
const KIND_PERCENT: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Percent);
const KIND_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::Equal);
const KIND_EQUAL_EQUAL: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::EqualEqual);
const KIND_RIGHT_PAREN: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightParen);
const KIND_RIGHT_BRACKET: u8 = CompactTokenKind::encode_punctuation(PunctuationKind::RightBracket);

/// Single token yielded on demand by [`PullTokenCursor`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PullToken {
    pub kind: TokenKind,
    pub compact_kind: CompactTokenKind,
    pub span: Span,
}

impl PullToken {
    const EMPTY: Self = Self {
        kind: TokenKind::Whitespace,
        compact_kind: CompactTokenKind::from_token_kind(TokenKind::Whitespace),
        span: Span::new(0, 0),
    };

    #[inline(always)]
    pub const fn is_trivia(&self) -> bool {
        self.kind.is_trivia()
    }
}

#[derive(Clone, Copy)]
struct BitmaskCursorState {
    next_chunk_index: usize,
    current_mask: u64,
    current_chunk_base: usize,
    next_token_byte_offset: usize,
}

impl BitmaskCursorState {
    #[inline]
    fn start(masks: &[u64], source_len: usize) -> Self {
        let mut state = Self {
            next_chunk_index: 0,
            current_mask: 0,
            current_chunk_base: 0,
            next_token_byte_offset: source_len,
        };
        state.next_token_byte_offset = state.pop_next_token_byte_offset(masks, source_len);
        state
    }

    #[inline]
    fn seek_to_token_start(masks: &[u64], source_len: usize, byte_offset: usize) -> Self {
        if byte_offset >= source_len {
            return Self {
                next_chunk_index: masks.len(),
                current_mask: 0,
                current_chunk_base: masks.len() * 64,
                next_token_byte_offset: source_len,
            };
        }
        let chunk_index = byte_offset / 64;
        let bit_offset = byte_offset % 64;
        let chunk_base = chunk_index * 64;
        let mut mask = masks.get(chunk_index).copied().unwrap_or(0);
        let remaining = source_len - chunk_base;
        if remaining < 64 {
            mask &= (1u64 << remaining) - 1;
        }
        let bit = 1u64 << bit_offset;
        let through_start = bit | (bit - 1);
        Self {
            next_chunk_index: chunk_index + 1,
            current_mask: mask & !through_start,
            current_chunk_base: chunk_base,
            next_token_byte_offset: byte_offset,
        }
    }

    #[inline(always)]
    fn pop_next_token_byte_offset(&mut self, masks: &[u64], source_len: usize) -> usize {
        while self.current_mask == 0 {
            let Some(&mask) = masks.get(self.next_chunk_index) else {
                return source_len;
            };
            let chunk_base = self.next_chunk_index * 64;
            self.next_chunk_index += 1;
            if chunk_base >= source_len {
                return source_len;
            }
            let remaining = source_len - chunk_base;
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

    #[inline(always)]
    fn next_span(&mut self, masks: &[u64], source_len: usize) -> Option<(usize, usize)> {
        let start = self.next_token_byte_offset;
        if start >= source_len {
            return None;
        }
        let end = self.pop_next_token_byte_offset(masks, source_len);
        self.next_token_byte_offset = end;
        Some((start, end))
    }
}

enum PullSource<'source> {
    /// Stage 1 SIMD-indexed valid source (`1 bit/byte` token starts).
    Simd {
        starts_masks: Vec<u64>,
        cursor: BitmaskCursorState,
        batch_masks: Vec<u64>,
    },
    /// Exact-position error path used only when Stage 1 SIMD rejected the source,
    /// preserving lazy delivery of all valid tokens preceding the failing byte.
    ScalarError {
        scanner: ByteScanner<'source>,
        quoted_scratch: Vec<u8>,
    },
}

const DELIM_NONE: u8 = 0;
const DELIM_LBRACE: u8 = 1;
const DELIM_RBRACE: u8 = 2;
const DELIM_LPAREN: u8 = 3;
const DELIM_RPAREN: u8 = 4;
const DELIM_LBRACKET: u8 = 5;
const DELIM_RBRACKET: u8 = 6;
const DELIM_SEMICOLON: u8 = 7;

const STRUCTURAL_DELIM_TAG: [u8; 256] = {
    let mut table = [DELIM_NONE; 256];
    table[b'{' as usize] = DELIM_LBRACE;
    table[b'}' as usize] = DELIM_RBRACE;
    table[b'(' as usize] = DELIM_LPAREN;
    table[b')' as usize] = DELIM_RPAREN;
    table[b'[' as usize] = DELIM_LBRACKET;
    table[b']' as usize] = DELIM_RBRACKET;
    table[b';' as usize] = DELIM_SEMICOLON;
    table
};

#[inline(always)]
fn is_trivia_token_bytes(bytes: &[u8], start: usize, end: usize) -> bool {
    let first = bytes[start];
    first <= b' ' || (first == b'/' && end - start >= 2 && matches!(bytes[start + 1], b'/' | b'*'))
}

#[inline(always)]
const fn is_declaration_continuation_code(code: u8) -> bool {
    matches!(
        code,
        KIND_SEMICOLON
            | KIND_COMMA
            | KIND_DOT
            | KIND_PLUS
            | KIND_MINUS
            | KIND_ASTERISK
            | KIND_SLASH
            | KIND_PERCENT
            | KIND_EQUAL
            | KIND_EQUAL_EQUAL
            | KIND_RIGHT_PAREN
            | KIND_RIGHT_BRACKET
            | CompactTokenKind::STRING_LITERAL
    )
}

#[inline]
fn extract_shifted_masks(
    starts_masks: &[u64],
    batch_start: usize,
    batch_end: usize,
    out: &mut Vec<u64>,
) {
    out.clear();
    let batch_len = batch_end - batch_start;
    if batch_len == 0 {
        return;
    }
    let out_chunks = batch_len.div_ceil(64);
    out.reserve(out_chunks);
    let base_chunk = batch_start / 64;
    let bit_shift = batch_start % 64;
    if bit_shift == 0 {
        out.extend_from_slice(&starts_masks[base_chunk..base_chunk + out_chunks]);
    } else {
        let inv_shift = 64 - bit_shift;
        for offset in 0..out_chunks {
            let chunk_index = base_chunk + offset;
            let low_word = starts_masks[chunk_index] >> bit_shift;
            let high_word = starts_masks.get(chunk_index + 1).copied().unwrap_or(0) << inv_shift;
            out.push(low_word | high_word);
        }
    }
    let tail_bits = batch_len % 64;
    if tail_bits != 0
        && let Some(last) = out.last_mut()
    {
        *last &= (1u64 << tail_bits) - 1;
    }
}

/// Zero-allocation pull-stream token cursor over an admitted UTF-8 source slice.
pub struct PullTokenCursor<'source> {
    source: &'source str,
    inner: PullSource<'source>,
    ring: [PullToken; LOOKAHEAD_RING_CAPACITY],
    ring_head: usize, // Masked by `LOOKAHEAD_RING_MASK`; points to the next unconsumed token when `ring_len > 0`.
    ring_len: usize,  // Always `<= LOOKAHEAD_RING_CAPACITY`.
}

impl<'source> PullTokenCursor<'source> {
    /// Creates a new pull-stream cursor at byte offset 0 of `source`.
    pub fn new(source: &'source str) -> Result<Self, LexError> {
        if source.len() > u32::MAX as usize {
            return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
        }
        let mut starts_masks = Vec::new();
        let inner = match scan_unit_bitmask_into(source, &mut starts_masks) {
            Ok(_) => {
                let cursor = BitmaskCursorState::start(&starts_masks, source.len());
                PullSource::Simd {
                    starts_masks,
                    cursor,
                    batch_masks: Vec::new(),
                }
            }
            Err(_) => PullSource::ScalarError {
                scanner: ByteScanner::new(source),
                quoted_scratch: Vec::new(),
            },
        };
        Ok(Self {
            source,
            inner,
            ring: [PullToken::EMPTY; LOOKAHEAD_RING_CAPACITY],
            ring_head: 0,
            ring_len: 0,
        })
    }

    /// Underlying source slice.
    #[inline(always)]
    pub fn source(&self) -> &'source str {
        self.source
    }

    /// Current byte offset of the next unconsumed token (accounting for buffered lookahead).
    #[inline(always)]
    pub fn byte_offset(&self) -> usize {
        if self.ring_len > 0 {
            self.ring[self.ring_head].span.start
        } else {
            match &self.inner {
                PullSource::Simd { cursor, .. } => cursor.next_token_byte_offset,
                PullSource::ScalarError { scanner, .. } => scanner.offset,
            }
        }
    }

    /// Returns `true` when both the lookahead ring and underlying scanner are exhausted.
    #[inline(always)]
    pub fn is_eof(&self) -> bool {
        self.ring_len == 0 && self.byte_offset() >= self.source.len()
    }

    /// Peeks the token at `distance` (`0..LOOKAHEAD_RING_CAPACITY`) without consuming it.
    pub fn peek(&mut self, distance: usize) -> Result<Option<PullToken>, LexError> {
        debug_assert!(distance < LOOKAHEAD_RING_CAPACITY);
        while self.ring_len <= distance {
            let Some(token) = self.scan_one_token()? else {
                return Ok(None);
            };
            let tail = (self.ring_head + self.ring_len) & LOOKAHEAD_RING_MASK;
            self.ring[tail] = token;
            self.ring_len += 1;
        }
        Ok(Some(
            self.ring[(self.ring_head + distance) & LOOKAHEAD_RING_MASK],
        ))
    }

    /// Consumes and returns the next token (including trivia), or `Ok(None)` at EOF.
    #[inline]
    pub fn next_token(&mut self) -> Result<Option<PullToken>, LexError> {
        if self.ring_len > 0 {
            let token = self.ring[self.ring_head];
            self.ring_head = (self.ring_head + 1) & LOOKAHEAD_RING_MASK;
            self.ring_len -= 1;
            return Ok(Some(token));
        }
        self.scan_one_token()
    }

    /// Consumes and returns the next non-trivia token, skipping whitespace and comments.
    pub fn next_non_trivia(&mut self) -> Result<Option<PullToken>, LexError> {
        while let Some(token) = self.next_token()? {
            if !token.is_trivia() {
                return Ok(Some(token));
            }
        }
        Ok(None)
    }

    /// Peeks the next non-trivia token without consuming it (skipping leading trivia).
    pub fn peek_non_trivia(&mut self) -> Result<Option<PullToken>, LexError> {
        loop {
            let Some(token) = self.peek(0)? else {
                return Ok(None);
            };
            if token.is_trivia() {
                let _ = self.next_token()?;
                continue;
            }
            return Ok(Some(token));
        }
    }

    /// About 10 KiB of compact tokens amortizes parser setup across declarations.
    pub const TARGET_BATCH_TOKENS: usize = 2048;

    /// Streams the next top-level declaration batch directly from source bytes into a small
    /// reused `TokenScratch`, stopping at a top-level declaration boundary once at least
    /// `min_tokens` have been accumulated (pass `1` for strict single-declaration chunks).
    pub fn next_declaration_batch_stream(
        &mut self,
        scratch: &mut TokenScratch,
        min_tokens: usize,
    ) -> Result<Option<TokenStream<'source>>, LexError> {
        let rewind_to = if self.ring_len > 0 {
            let start = self.ring[self.ring_head].span.start;
            self.ring_head = 0;
            self.ring_len = 0;
            Some(start)
        } else {
            None
        };

        let source = self.source;
        let bytes = source.as_bytes();
        let source_len = bytes.len();

        match &mut self.inner {
            PullSource::Simd {
                starts_masks,
                cursor,
                batch_masks,
            } => {
                if let Some(offset) = rewind_to {
                    *cursor =
                        BitmaskCursorState::seek_to_token_start(starts_masks, source_len, offset);
                }

                // Skip leading trivia directly via the SIMD token-start bitmask.
                while cursor.next_token_byte_offset < source_len {
                    let start = cursor.next_token_byte_offset;
                    let mut probe = *cursor;
                    let end = probe.pop_next_token_byte_offset(starts_masks, source_len);
                    if is_trivia_token_bytes(bytes, start, end) {
                        probe.next_token_byte_offset = end;
                        *cursor = probe;
                    } else {
                        break;
                    }
                }

                let batch_start = cursor.next_token_byte_offset;
                if batch_start >= source_len {
                    return Ok(None);
                }

                // Scan only the 7 strictly-1-byte structural delimiter bytes over the bitmask
                // in registers to find the exact top-level declaration boundary without classifying tokens.
                let mut brace_depth = 0usize;
                let mut paren_depth = 0usize;
                let mut bracket_depth = 0usize;
                let mut batch_token_count = 0usize;
                let mut chunk_index = cursor.next_chunk_index;
                let mut chunk_base = cursor.current_chunk_base;
                let mut mask = cursor.current_mask;
                let mut start = batch_start;
                let batch_end = 'scan_batch: loop {
                    batch_token_count += 1;
                    let tag = STRUCTURAL_DELIM_TAG[bytes[start] as usize];
                    // Pop the next token start offset right from registers.
                    let next_start = loop {
                        if mask != 0 {
                            let bit = mask.trailing_zeros() as usize;
                            mask &= mask - 1;
                            break chunk_base + bit;
                        }
                        let Some(&next_mask) = starts_masks.get(chunk_index) else {
                            break source_len;
                        };
                        let next_base = chunk_index * 64;
                        chunk_index += 1;
                        if next_base >= source_len {
                            break source_len;
                        }
                        let remaining = source_len - next_base;
                        chunk_base = next_base;
                        mask = if remaining < 64 {
                            next_mask & ((1u64 << remaining) - 1)
                        } else {
                            next_mask
                        };
                    };

                    if tag != DELIM_NONE {
                        match tag {
                            DELIM_LBRACE => brace_depth += 1,
                            DELIM_RBRACE => {
                                if brace_depth > 0 {
                                    brace_depth -= 1;
                                    if brace_depth == 0
                                        && paren_depth == 0
                                        && bracket_depth == 0
                                        && batch_token_count >= min_tokens
                                    {
                                        let probe = BitmaskCursorState {
                                            next_chunk_index: chunk_index,
                                            current_mask: mask,
                                            current_chunk_base: chunk_base,
                                            next_token_byte_offset: next_start,
                                        };
                                        if next_non_trivia_starts_top_level_declaration_simd(
                                            source,
                                            bytes,
                                            starts_masks,
                                            probe,
                                        ) {
                                            break 'scan_batch next_start;
                                        }
                                    }
                                }
                            }
                            DELIM_LPAREN => paren_depth += 1,
                            DELIM_RPAREN => paren_depth = paren_depth.saturating_sub(1),
                            DELIM_LBRACKET => bracket_depth += 1,
                            DELIM_RBRACKET => bracket_depth = bracket_depth.saturating_sub(1),
                            DELIM_SEMICOLON
                                if brace_depth == 0
                                    && paren_depth == 0
                                    && bracket_depth == 0
                                    && batch_token_count >= min_tokens =>
                            {
                                break 'scan_batch next_start;
                            }
                            _ => {}
                        }
                    }

                    if next_start >= source_len {
                        break 'scan_batch source_len;
                    }
                    start = next_start;
                };

                cursor.next_chunk_index = chunk_index;
                cursor.current_mask = mask;
                cursor.current_chunk_base = chunk_base;
                cursor.next_token_byte_offset = batch_end;

                let batch_slice = &source[batch_start..batch_end];
                extract_shifted_masks(starts_masks, batch_start, batch_end, batch_masks);

                let extra_sentinel = usize::from(batch_end < source_len);
                let mut tokens =
                    TokenStream::with_scratch(source, batch_token_count + extra_sentinel, scratch);
                tokens.build_with(|kinds, starts, decoded_entries, decoded_bytes| {
                    populate_stream_from_bitmask(
                        batch_slice,
                        batch_masks,
                        batch_token_count,
                        kinds,
                        starts,
                        decoded_entries,
                        decoded_bytes,
                    );
                    if batch_start != 0 {
                        let delta = batch_start as u32;
                        for offset in &mut starts[..batch_token_count] {
                            *offset += delta;
                        }
                    }
                    if batch_end < source_len {
                        starts[batch_token_count] = batch_end as u32;
                        kinds.push(CompactTokenKind::WHITESPACE);
                        starts.push(source_len as u32);
                    } else {
                        starts[batch_token_count] = source_len as u32;
                    }
                });

                Ok(Some(tokens))
            }
            PullSource::ScalarError { scanner, .. } => {
                if let Some(offset) = rewind_to {
                    scanner.offset = offset;
                }
                next_declaration_batch_stream_scalar_error(source, scanner, scratch, min_tokens)
            }
        }
    }

    /// Streams the next top-level declaration (single declaration chunk) directly from source
    /// bytes into a small reused `TokenScratch`, returning `Ok(None)` at EOF.
    pub fn next_declaration_stream(
        &mut self,
        scratch: &mut TokenScratch,
    ) -> Result<Option<TokenStream<'source>>, LexError> {
        self.next_declaration_batch_stream(scratch, 1)
    }

    #[inline(always)]
    fn scan_one_token(&mut self) -> Result<Option<PullToken>, LexError> {
        let source = self.source;
        let bytes = source.as_bytes();
        match &mut self.inner {
            PullSource::Simd {
                starts_masks,
                cursor,
                ..
            } => {
                let Some((start, end)) = cursor.next_span(starts_masks, bytes.len()) else {
                    return Ok(None);
                };
                let compact_kind = classify_token_span_compact(source, bytes, start, end);
                Ok(Some(PullToken {
                    kind: compact_kind.to_token_kind(),
                    compact_kind,
                    span: Span::new(start, end),
                }))
            }
            PullSource::ScalarError {
                scanner,
                quoted_scratch,
            } => scan_one_token_scalar_error(bytes, scanner, quoted_scratch),
        }
    }
}

#[inline]
fn next_non_trivia_starts_top_level_declaration_simd(
    source: &str,
    bytes: &[u8],
    starts_masks: &[u64],
    mut probe: BitmaskCursorState,
) -> bool {
    let source_len = bytes.len();
    while let Some((start, end)) = probe.next_span(starts_masks, source_len) {
        if is_trivia_token_bytes(bytes, start, end) {
            continue;
        }
        let compact = classify_token_span_compact(source, bytes, start, end);
        return !is_declaration_continuation_code(compact.0);
    }
    true
}

#[cold]
#[inline(never)]
fn scan_one_token_scalar_error(
    bytes: &[u8],
    scanner: &mut ByteScanner<'_>,
    quoted_scratch: &mut Vec<u8>,
) -> Result<Option<PullToken>, LexError> {
    if scanner.offset >= bytes.len() {
        return Ok(None);
    }
    let start = scanner.offset;
    let first = bytes[start];
    scanner.offset += 1;
    let kind = if first == b'"' {
        quoted_scratch.clear();
        scanner.scan_quoted(start, quoted_scratch)?;
        TokenKind::StringLiteral
    } else {
        scanner.scan_token(start, first)?
    };
    let end = scanner.offset;
    Ok(Some(PullToken {
        kind,
        compact_kind: CompactTokenKind::from_token_kind(kind),
        span: Span::new(start, end),
    }))
}

#[cold]
#[inline(never)]
fn next_declaration_batch_stream_scalar_error<'source>(
    source: &'source str,
    scanner: &mut ByteScanner<'source>,
    scratch: &mut TokenScratch,
    min_tokens: usize,
) -> Result<Option<TokenStream<'source>>, LexError> {
    let bytes = source.as_bytes();
    while scanner.offset < bytes.len() {
        let start = scanner.offset;
        let first = bytes[start];
        match first {
            b' ' | b'\t' | b'\r' | b'\n' => {
                scanner.offset += 1;
                while matches!(
                    scanner.bytes().get(scanner.offset).copied(),
                    Some(b' ' | b'\t' | b'\r' | b'\n')
                ) {
                    scanner.offset += 1;
                }
            }
            b'/' if bytes.get(start + 1) == Some(&b'/') => {
                scanner.offset = start + 1;
                let _ = scanner.scan_token(start, first)?;
            }
            b'/' if bytes.get(start + 1) == Some(&b'*') => {
                scanner.offset = start + 1;
                let _ = scanner.scan_token(start, first)?;
            }
            _ => break,
        }
    }

    if scanner.offset >= bytes.len() {
        return Ok(None);
    }

    let remaining = bytes.len() - scanner.offset;
    let initial_capacity = crate::token_capacity(remaining).min(min_tokens.saturating_add(256));
    let mut tokens = TokenStream::with_scratch(source, initial_capacity, scratch);
    let mut brace_depth = 0usize;
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut saw_non_trivia = false;

    while scanner.offset < bytes.len() {
        let start = scanner.offset;
        let first = bytes[start];
        scanner.offset += 1;

        let kind = if first == b'"' {
            if let Err(error) =
                tokens.try_push_decoded(start, |out| scanner.scan_quoted(start, out))
            {
                tokens.recycle(scratch);
                return Err(error);
            }
            TokenKind::StringLiteral
        } else {
            let kind = match scanner.scan_token(start, first) {
                Ok(kind) => kind,
                Err(error) => {
                    tokens.recycle(scratch);
                    return Err(error);
                }
            };
            tokens.push_kind(kind, start);
            kind
        };

        if kind.is_trivia() {
            continue;
        }
        saw_non_trivia = true;

        match kind {
            TokenKind::Punctuation(PunctuationKind::LeftBrace) => brace_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightBrace) => {
                if brace_depth > 0 {
                    brace_depth -= 1;
                    if brace_depth == 0
                        && paren_depth == 0
                        && bracket_depth == 0
                        && tokens.len() >= min_tokens
                        && next_non_trivia_starts_top_level_declaration_scalar(
                            source,
                            scanner.offset,
                        )
                    {
                        break;
                    }
                }
            }
            TokenKind::Punctuation(PunctuationKind::LeftParen) => paren_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightParen) => {
                paren_depth = paren_depth.saturating_sub(1);
            }
            TokenKind::Punctuation(PunctuationKind::LeftBracket) => bracket_depth += 1,
            TokenKind::Punctuation(PunctuationKind::RightBracket) => {
                bracket_depth = bracket_depth.saturating_sub(1);
            }
            TokenKind::Punctuation(PunctuationKind::Semicolon)
                if brace_depth == 0
                    && paren_depth == 0
                    && bracket_depth == 0
                    && tokens.len() >= min_tokens =>
            {
                break;
            }
            TokenKind::Identifier
            | TokenKind::NumericLiteral(_)
            | TokenKind::StringLiteral
            | TokenKind::Keyword(_)
            | TokenKind::Punctuation(_)
            | TokenKind::Whitespace
            | TokenKind::Comment(_) => {}
        }
    }

    if !saw_non_trivia {
        tokens.recycle(scratch);
        return Ok(None);
    }

    let chunk_end = scanner.offset;
    if chunk_end < bytes.len() {
        tokens.push_kind(TokenKind::Whitespace, chunk_end);
    }
    tokens.finish();
    Ok(Some(tokens))
}

#[cold]
#[inline(never)]
fn next_non_trivia_starts_top_level_declaration_scalar(source: &str, offset: usize) -> bool {
    let mut probe = ByteScanner::at(source, offset);
    let bytes = source.as_bytes();
    while probe.offset < bytes.len() {
        let start = probe.offset;
        let first = bytes[start];
        probe.offset += 1;
        let Ok(kind) = probe.scan_token(start, first) else {
            return false;
        };
        if kind.is_trivia() {
            continue;
        }
        return !is_declaration_continuation_code(CompactTokenKind::from_token_kind(kind).0);
    }
    true
}

impl<'source> Iterator for PullTokenCursor<'source> {
    type Item = Result<PullToken, LexError>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        match self.next_token() {
            Ok(Some(token)) => Some(Ok(token)),
            Ok(None) => None,
            Err(error) => Some(Err(error)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ParallelCompactScratch, lex_unit_reusing, lex_units_compact_parallel_reusing};

    #[test]
    fn pull_cursor_matches_whole_file_lexer_and_supports_lookahead() {
        let source = r#"
            // header comment
            data Point { x: i32; y: i32; }
            const LABEL: str = "hello\nworld";
            machine add(a: i32, b: i32) -> i32 {
                /* nested /* block */ comment */
                a + b
            }
        "#;

        let mut scratch = TokenScratch::default();
        let whole = lex_unit_reusing(source, &mut scratch).expect("whole-file lex");

        let mut cursor = PullTokenCursor::new(source).expect("pull cursor");
        let first_peek = cursor.peek(0).unwrap().unwrap();
        let second_peek = cursor.peek(1).unwrap().unwrap();
        let first_next = cursor.next_token().unwrap().unwrap();
        assert_eq!(first_peek, first_next);
        let second_next = cursor.next_token().unwrap().unwrap();
        assert_eq!(second_peek, second_next);

        let mut pulled = vec![first_next, second_next];
        while let Some(token) = cursor.next_token().unwrap() {
            pulled.push(token);
        }
        assert!(cursor.is_eof());
        assert_eq!(pulled.len(), whole.len());
        for (index, token) in pulled.iter().enumerate() {
            assert_eq!(token.kind, whole.kind(index), "kind mismatch at {index}");
            assert_eq!(token.span, whole.span(index), "span mismatch at {index}");
        }
    }

    #[test]
    fn pull_cursor_streams_declaration_chunks_with_bounded_scratch() {
        let mut source = String::new();
        for index in 0..40 {
            source.push_str(&format!(
                "data Record{index} {{ a: i32; b: i32; }}\n\
                 machine compute_{index}(r: Record{index}) -> i32 {{ r.a + r.b }}\n"
            ));
        }

        let mut cursor = PullTokenCursor::new(&source).expect("pull cursor");
        let mut scratch = TokenScratch::default();
        let mut chunk_count = 0usize;
        let mut max_chunk_tokens = 0usize;
        while let Some(chunk) = cursor.next_declaration_stream(&mut scratch).unwrap() {
            chunk_count += 1;
            max_chunk_tokens = max_chunk_tokens.max(chunk.len());
            chunk.recycle(&mut scratch);
        }
        assert_eq!(chunk_count, 80);
        assert!(
            max_chunk_tokens < 64,
            "declaration chunk should stay small, got {max_chunk_tokens}"
        );
    }

    #[test]
    fn pull_cursor_preserves_bom_lookahead_rewind_continuations_and_lazy_errors() {
        // UTF-8 BOM + expression continuation after `}` + escaped strings + lookahead rewind.
        let source = "\u{feff}// lead\nconst P: Point = Point { x: 1 };\nconst S: str = \"a\\nb\";\nmachine f() -> u64 { 0x10_u64 + 1 }\n";
        let mut cursor = PullTokenCursor::new(source).expect("pull cursor");
        assert_eq!(cursor.byte_offset(), 3);
        let peeked = cursor.peek(1).unwrap().unwrap();
        assert_eq!(peeked.kind, TokenKind::Whitespace);

        let mut scratch = TokenScratch::default();
        let mut chunks = Vec::new();
        while let Some(chunk) = cursor.next_declaration_stream(&mut scratch).unwrap() {
            let non_trivia: Vec<_> = chunk
                .iter()
                .enumerate()
                .filter(|(_, token)| !token.kind.is_trivia())
                .map(|(index, token)| (token.kind, token.span, chunk.literal_bytes(index)))
                .collect();
            chunks.push(non_trivia);
            chunk.recycle(&mut scratch);
        }
        assert_eq!(chunks.len(), 3, "const struct literal must stay one chunk");
        assert_eq!(chunks[1][5].2.as_deref(), Some(b"a\nb".as_slice()));

        // Invalid input still delivers preceding valid tokens lazily before reporting the error.
        let bad = "let x = 1; `invalid`";
        let mut bad_cursor = PullTokenCursor::new(bad).expect("lazy error cursor");
        assert_eq!(
            bad_cursor.next_non_trivia().unwrap().unwrap().kind,
            TokenKind::Keyword(tokens::KeywordKind::Let)
        );
        let mut saw_error = None;
        for step in bad_cursor {
            if let Err(err) = step {
                saw_error = Some(err);
                break;
            }
        }
        let expected_error =
            crate::lex_unit_scalar_oracle(bad, &mut TokenScratch::default()).unwrap_err();
        assert_eq!(saw_error, Some(expected_error));
    }

    #[test]
    fn lock_free_parallel_lexer_matches_sequential_and_reports_earliest_error() {
        let good_a = "data A { x: i32; }";
        let good_b = "machine b(v: i32) -> i32 { v + 1 }";
        let good_c = "const C: u64 = 42;";
        let sources = [good_a, good_b, good_c, good_a, good_b, good_c];

        let mut scratch = ParallelCompactScratch::default();
        let parallel =
            lex_units_compact_parallel_reusing(&sources, 4, &mut scratch).expect("parallel lex");
        assert_eq!(parallel.len(), sources.len());
        for (index, stream) in parallel.iter().enumerate() {
            let mut single_scratch = TokenScratch::default();
            let seq = lex_unit_reusing(sources[index], &mut single_scratch).unwrap();
            assert_eq!(stream.len(), seq.len());
        }
        scratch.recycle(parallel);

        // Deterministic earliest error reporting across threads.
        let bad = "data Bad { x: `invalid`; }";
        let with_errors = [good_a, bad, good_b, bad];
        let err = lex_units_compact_parallel_reusing(&with_errors, 4, &mut scratch)
            .expect_err("expected lex error");
        assert_eq!(err.0, 1, "must report lowest failing source index");
        assert_eq!(scratch.len(), with_errors.len());
        let recovered = lex_units_compact_parallel_reusing(&sources, 4, &mut scratch).unwrap();
        for (stream, source) in recovered.iter().zip(sources) {
            assert_eq!(stream.source_text(), source);
        }
    }
}
