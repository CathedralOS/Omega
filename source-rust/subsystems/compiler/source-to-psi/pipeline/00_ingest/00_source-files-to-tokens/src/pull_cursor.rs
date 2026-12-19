// Stack-buffered pull-stream token cursor and declaration-batch streamer that feeds Stage 01
// parsing directly from UTF-8 bytes without allocating a whole-file token vector.

use crate::{ByteScanner, LexError};
use source_text::Span;
use tokens::{CompactTokenKind, PunctuationKind, TokenKind, TokenScratch, TokenStream};

/// Inline lookahead ring capacity (power of two for mask indexing).
pub const LOOKAHEAD_RING_CAPACITY: usize = 16;
const LOOKAHEAD_RING_MASK: usize = LOOKAHEAD_RING_CAPACITY - 1;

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

/// Zero-allocation pull-stream token cursor over an admitted UTF-8 source slice.
pub struct PullTokenCursor<'source> {
    source: &'source str,
    scanner: ByteScanner<'source>, // Positioned immediately after the last token buffered in `ring`.
    ring: [PullToken; LOOKAHEAD_RING_CAPACITY],
    ring_head: usize, // Masked by `LOOKAHEAD_RING_MASK`; points to the next unconsumed token when `ring_len > 0`.
    ring_len: usize,  // Always `<= LOOKAHEAD_RING_CAPACITY`.
    /// Scratch buffer reused solely for validating quoted string literals during pull scanning.
    quoted_scratch: Vec<u8>,
}

impl<'source> PullTokenCursor<'source> {
    /// Creates a new pull-stream cursor at byte offset 0 of `source`.
    pub fn new(source: &'source str) -> Result<Self, LexError> {
        if source.len() > u32::MAX as usize {
            return Err(LexError::outside_lexical_profile(Span::new(0, 0)));
        }
        Ok(Self {
            source,
            scanner: ByteScanner::new(source),
            ring: [PullToken::EMPTY; LOOKAHEAD_RING_CAPACITY],
            ring_head: 0,
            ring_len: 0,
            quoted_scratch: Vec::new(),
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
            self.scanner.offset
        }
    }

    /// Returns `true` when both the lookahead ring and underlying byte scanner are exhausted.
    #[inline(always)]
    pub fn is_eof(&self) -> bool {
        self.ring_len == 0 && self.scanner.offset >= self.source.len()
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
        // Flush any buffered lookahead back to the scanner offset so we scan straight into `tokens`.
        if self.ring_len > 0 {
            self.scanner.offset = self.ring[self.ring_head].span.start;
            self.ring_head = 0;
            self.ring_len = 0;
        }

        // Skip leading trivia before checking EOF.
        let bytes = self.source.as_bytes();
        while self.scanner.offset < bytes.len() {
            let start = self.scanner.offset;
            let first = bytes[start];
            match first {
                b' ' | b'\t' | b'\r' | b'\n' => {
                    self.scanner.offset += 1;
                    while matches!(
                        self.scanner.bytes().get(self.scanner.offset).copied(),
                        Some(b' ' | b'\t' | b'\r' | b'\n')
                    ) {
                        self.scanner.offset += 1;
                    }
                }
                b'/' if bytes.get(start + 1) == Some(&b'/') => {
                    self.scanner.offset = start + 1;
                    let _ = self.scanner.scan_token(start, first)?;
                }
                b'/' if bytes.get(start + 1) == Some(&b'*') => {
                    self.scanner.offset = start + 1;
                    let _ = self.scanner.scan_token(start, first)?;
                }
                _ => break,
            }
        }

        if self.scanner.offset >= bytes.len() {
            return Ok(None);
        }

        // A batch can run past its target to finish the current declaration.
        // Budget one more small declaration without reserving a whole large file.
        let remaining = bytes.len() - self.scanner.offset;
        let initial_capacity = crate::token_capacity(remaining).min(min_tokens.saturating_add(256));
        let mut tokens = TokenStream::with_scratch(self.source, initial_capacity, scratch);
        let mut brace_depth = 0usize;
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut saw_non_trivia = false;

        while self.scanner.offset < bytes.len() {
            let start = self.scanner.offset;
            let first = bytes[start];
            self.scanner.offset += 1;

            let kind = if first == b'"' {
                if let Err(error) =
                    tokens.try_push_decoded(start, |out| self.scanner.scan_quoted(start, out))
                {
                    tokens.recycle(scratch);
                    return Err(error);
                }
                TokenKind::StringLiteral
            } else {
                let kind = match self.scanner.scan_token(start, first) {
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
                            && self.next_non_trivia_starts_top_level_declaration()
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

        // Terminate the last real token's span at `self.scanner.offset` without mutating
        // `TokenStream::finish()` by appending a trailing trivia sentinel when not at EOF.
        let chunk_end = self.scanner.offset;
        if chunk_end < bytes.len() {
            tokens.push_kind(TokenKind::Whitespace, chunk_end);
        }
        tokens.finish();
        Ok(Some(tokens))
    }

    /// Streams the next top-level declaration (single declaration chunk) directly from source
    /// bytes into a small reused `TokenScratch`, returning `Ok(None)` at EOF.
    pub fn next_declaration_stream(
        &mut self,
        scratch: &mut TokenScratch,
    ) -> Result<Option<TokenStream<'source>>, LexError> {
        self.next_declaration_batch_stream(scratch, 1)
    }

    fn next_non_trivia_starts_top_level_declaration(&self) -> bool {
        let mut probe = ByteScanner::at(self.source, self.scanner.offset);
        let bytes = self.source.as_bytes();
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
            // A top-level `}` ends the declaration unless followed by `;` or an expression
            // continuation token (e.g. `const P: Point = Point { x: 1 };`).
            return !matches!(
                kind,
                TokenKind::Punctuation(
                    PunctuationKind::Semicolon
                        | PunctuationKind::Comma
                        | PunctuationKind::Dot
                        | PunctuationKind::Plus
                        | PunctuationKind::Minus
                        | PunctuationKind::Asterisk
                        | PunctuationKind::Slash
                        | PunctuationKind::Percent
                        | PunctuationKind::Equal
                        | PunctuationKind::EqualEqual
                        | PunctuationKind::RightParen
                        | PunctuationKind::RightBracket
                )
            );
        }
        // EOF cleanly terminates a top-level declaration.
        true
    }

    fn scan_one_token(&mut self) -> Result<Option<PullToken>, LexError> {
        let bytes = self.source.as_bytes();
        if self.scanner.offset >= bytes.len() {
            return Ok(None);
        }
        let start = self.scanner.offset;
        let first = bytes[start];
        self.scanner.offset += 1;
        let kind = if first == b'"' {
            self.quoted_scratch.clear();
            self.scanner.scan_quoted(start, &mut self.quoted_scratch)?;
            TokenKind::StringLiteral
        } else {
            self.scanner.scan_token(start, first)?
        };
        let end = self.scanner.offset;
        Ok(Some(PullToken {
            kind,
            compact_kind: CompactTokenKind::from_token_kind(kind),
            span: Span::new(start, end),
        }))
    }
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
