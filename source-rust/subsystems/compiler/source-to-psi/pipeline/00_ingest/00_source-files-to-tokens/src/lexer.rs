//! Lex loaded sources into ordered token streams, preserving source spans and errors.
//! `lex_file` and `lex_unit_reusing` scan one source into reusable buffers; token
//! dispatch leads into `literals` for numeric and quoted-byte rules.

#![deny(unsafe_code)]

mod literals {
    mod numbers;
    mod quoted_bytes;
}

#[allow(unsafe_code)]
mod simd;

use diagnostics::{Diagnostic, LexRefusalKind};
use source_files::LoadedSource;
use source_text::{SourcePosition, Span};
use tokens::{
    CommentKind, IntegerLiteralKind, KeywordKind, LexedSource, NumericBase, NumericLiteralKind,
    PunctuationKind, TokenKind, TokenStream,
};

/// Move this file's identity and path into its tokens. A streaming caller
/// recycles the buffers after the parser has consumed the file.
pub fn lex_file(
    loaded_source: &mut LoadedSource,
    scratch: &mut tokens::TokenScratch,
) -> Result<LexedSource, LexError> {
    let tokens = lex_unit_reusing(&loaded_source.source, scratch).map_err(|mut error| {
        let position = SourcePosition::of(&loaded_source.source, error.span.start);
        error.location = Some((loaded_source.path.clone(), position));
        error
    })?;

    Ok(LexedSource {
        source_id: loaded_source.source_id,
        path: std::mem::take(&mut loaded_source.path),
        origin: loaded_source.origin,
        tokens: tokens.retain_source(loaded_source.source.clone()),
        scope: loaded_source.scope,
    })
}

/// Scans one admitted source using the current page's token buffers.
pub fn lex_unit_reusing<'source>(
    source: &'source str,
    scratch: &mut tokens::TokenScratch,
) -> Result<TokenStream<'source>, LexError> {
    let capacity = source.len().saturating_div(3).max(16);
    let mut tokens = TokenStream::with_scratch(source, capacity, scratch);
    match ByteScanner::new(source).fill_tokens(&mut tokens) {
        Ok(()) => Ok(tokens),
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
    scratch: &mut tokens::TokenScratch,
) -> Result<TokenStream<'source>, LexError> {
    let capacity = source.len().saturating_div(3).max(16);
    let mut tokens = TokenStream::with_scratch(source, capacity, scratch);
    match ByteScanner::new(source).fill_tokens_scalar(&mut tokens) {
        Ok(()) => Ok(tokens),
        Err(error) => {
            tokens.recycle(scratch);
            Err(error)
        }
    }
}

/// Direct byte -> `TokenKind` table for the zero-branch Stage 2 fast path.
const FAST_TOKEN_KIND: [TokenKind; 256] = {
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

/// Collision-free 64-entry perfect hash table for all 28 Omega keywords.
/// Hash function: `((bytes[0] as usize).wrapping_mul(25) ^ bytes.len()) & 63`.
///
/// Every keyword of length <= 8 is verified with a single masked `u64` compare.
/// The 3 longer keywords (`capability`, `transition`, `calling_convention`) are
/// verified inline with integer loads (zero `memcmp` calls).
/// Compact 16-byte (power-of-two) slot for the 64-entry perfect hash table (1 KiB total).
#[derive(Clone, Copy)]
#[repr(align(16))]
struct KeywordSlot {
    word: u64,
    kind: TokenKind,
    len: u8,
    shift: u8,
}

const EMPTY_KW_SLOT: KeywordSlot = KeywordSlot {
    word: 0,
    kind: TokenKind::Identifier,
    len: 0,
    shift: 0,
};

const KEYWORD_ENTRIES: &[(&[u8], KeywordKind)] = &[
    (b"as", KeywordKind::As),
    (b"calling_convention", KeywordKind::CallingConvention),
    (b"capability", KeywordKind::Capability),
    (b"contains", KeywordKind::Contains),
    (b"data", KeywordKind::Data),
    (b"else", KeywordKind::Else),
    (b"false", KeywordKind::False),
    (b"foreign", KeywordKind::Foreign),
    (b"host", KeywordKind::Host),
    (b"if", KeywordKind::If),
    (b"let", KeywordKind::Let),
    (b"library", KeywordKind::Library),
    (b"loop", KeywordKind::Loop),
    (b"machine", KeywordKind::Machine),
    (b"match", KeywordKind::Match),
    (b"owns", KeywordKind::Owns),
    (b"platform", KeywordKind::Platform),
    (b"public", KeywordKind::Public),
    (b"return", KeywordKind::Return),
    (b"self", KeywordKind::SelfValue),
    (b"state", KeywordKind::State),
    (b"struct", KeywordKind::Struct),
    (b"target", KeywordKind::Target),
    (b"transition", KeywordKind::Transition),
    (b"true", KeywordKind::True),
    (b"use", KeywordKind::Use),
    (b"when", KeywordKind::When),
    (b"while", KeywordKind::While),
];

/// Compact 128-byte (2 cache lines) prefilter storing `(first as u16) | ((len as u16) << 8)`.
const KW_FIRST_LEN: [u16; 64] = {
    let mut table = [0u16; 64];
    let mut i = 0;
    while i < KEYWORD_ENTRIES.len() {
        let (bytes, _) = KEYWORD_ENTRIES[i];
        let slot = ((bytes[0] as usize).wrapping_mul(25) ^ bytes.len()) & 63;
        assert!(table[slot] == 0, "keyword perfect hash collision");
        table[slot] = (bytes[0] as u16) | ((bytes.len() as u16) << 8);
        i += 1;
    }
    table
};

const KEYWORD_HASH_TABLE: [KeywordSlot; 64] = {
    let mut table = [EMPTY_KW_SLOT; 64];
    let mut i = 0;
    while i < KEYWORD_ENTRIES.len() {
        let (bytes, kw) = KEYWORD_ENTRIES[i];
        let slot = ((bytes[0] as usize).wrapping_mul(25) ^ bytes.len()) & 63;
        let mut word = 0u64;
        let mut j = 0;
        let n = if bytes.len() < 8 { bytes.len() } else { 8 };
        while j < n {
            word |= (bytes[j] as u64) << (j * 8);
            j += 1;
        }
        let shift = if bytes.len() <= 8 {
            ((8 - bytes.len()) * 8) as u8
        } else {
            0
        };
        table[slot] = KeywordSlot {
            word,
            kind: TokenKind::Keyword(kw),
            len: if bytes.len() <= 8 {
                bytes.len() as u8
            } else {
                0
            },
            shift,
        };
        i += 1;
    }
    table
};

const KEYWORD_BYTES_TABLE: [&[u8]; 64] = {
    let mut table: [&[u8]; 64] = [b""; 64];
    let mut i = 0;
    while i < KEYWORD_ENTRIES.len() {
        let (bytes, _) = KEYWORD_ENTRIES[i];
        let slot = ((bytes[0] as usize).wrapping_mul(25) ^ bytes.len()) & 63;
        table[slot] = bytes;
        i += 1;
    }
    table
};

/// Source loading has already admitted UTF-8. Syntax delimiters are ASCII, so
/// the scanner can skip comment and literal contents using byte offsets.
struct ByteScanner<'source> {
    source: &'source str,
    offset: usize,
}

impl<'source> ByteScanner<'source> {
    fn new(source: &'source str) -> Self {
        Self { source, offset: 0 }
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
        let len = bytes.len();

        // Two-stage simdjson-style lexer:
        // Stage 1: classify 64 bytes in SIMD registers into `ws`, `ident_cont`, `digit`,
        //          `simple_punct`, and `maybe_multi` bitmasks.
        // Stage 2: compute `starts` and `bad` (complex token starts), then drain every
        //          contiguous run of safe tokens via `extend_source_exact` (single reserve,
        //          register-resident pointer bump, zero per-token capacity checks or flags).
        while self.offset + 72 <= len {
            let chunk_start = self.offset;
            let window: &[u8; 72] = bytes[chunk_start..chunk_start + 72]
                .try_into()
                .expect("checked 72-byte window");
            let chunk: &[u8; 64] = window[..64].try_into().expect("64-byte prefix");
            let m = simd::classify_chunk64(chunk);
            let chunk_end = chunk_start + 64;

            let ws_starts = m.ws & !(m.ws << 1);
            let id_starts = m.ident_cont & !(m.ident_cont << 1);
            let other = !(m.ws | m.ident_cont);
            let mut starts = ws_starts | id_starts | other;

            let always_complex = !(m.ws | m.ident_cont | m.simple_punct | m.maybe_multi);
            let bad = always_complex
                | ((always_complex >> 1) & m.ident_cont)
                | (m.maybe_multi & ((other | m.digit) >> 1))
                | (id_starts & m.digit);

            // Fast path: drain runs of guaranteed-safe tokens strictly before the chunk's
            // final token (`last_bit`) and strictly before any `bad` token.
            let mut rem_bad = bad;
            while starts != 0 {
                // Find the last set bit in `starts` (the chunk-tail token, which may cross 64B).
                let last_bit = 63 - starts.leading_zeros();
                let stop_bit = if rem_bad != 0 {
                    rem_bad.trailing_zeros().min(last_bit)
                } else {
                    last_bit
                };

                let safe_mask = starts & ((1u64 << stop_bit) - 1);
                let fast_count = safe_mask.count_ones() as usize;
                if fast_count > 0 {
                    starts = emit_fast_run(window, chunk_start, starts, fast_count, tokens);
                }

                let cur_bit = starts.trailing_zeros() as usize;
                let start = chunk_start + cur_bit;
                let first = chunk[cur_bit & 63];

                if cur_bit == last_bit as usize && ((rem_bad >> cur_bit) & 1 == 0) {
                    // Chunk-tail non-bad token (ws, ident, simple_punct, or maybe_multi at tail).
                    if ((m.maybe_multi >> cur_bit) & 1) != 0 {
                        self.offset = start;
                        self.scan_complex_in_chunk(start, first, cur_bit, m.ident_cont, tokens)?;
                    } else if ((m.ws >> cur_bit) & 1) != 0 {
                        self.offset = chunk_end;
                        if matches!(window[64], b' ' | b'\t' | b'\r' | b'\n') {
                            self.extend_ws();
                        }
                        tokens
                            .push_source_fast(TokenKind::Whitespace, Span::new(start, self.offset));
                    } else if ((m.ident_cont >> cur_bit) & 1) != 0 {
                        if first == b'r' && cur_bit == 63 && matches!(window[64], b'"' | b'#') {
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
                        let kw_kind = classify_ident_or_keyword(&bytes[start..self.offset]);
                        tokens.push_source_fast(kw_kind, Span::new(start, self.offset));
                    } else {
                        self.offset = start + 1;
                        tokens.push_source_fast(
                            FAST_TOKEN_KIND[first as usize],
                            Span::new(start, self.offset),
                        );
                    }
                    break;
                }

                // Inline fast handling for the two most frequent complex tokens:
                // 1) Multi-byte punctuation (`::`, `->`, `==`, `!=`, `<=`, `>=`, `&&`, `||`, etc.)
                if (m.maybe_multi >> (cur_bit & 63)) & 1 != 0 && first != b'.' {
                    let (punct, width) = scan_multi_punct(first, &window[cur_bit & 63..]);
                    let end = start + width;
                    tokens.push_source_fast(TokenKind::Punctuation(punct), Span::new(start, end));
                    self.offset = end;
                    if end >= chunk_end {
                        break;
                    }
                    let next_bit = end - chunk_start;
                    let keep = u64::MAX << next_bit;
                    starts &= keep;
                    rem_bad &= keep;
                    continue;
                }

                // 2) Plain decimal integers (`0`, `1`, `42`, `256`) verified purely via bitmasks.
                if (m.digit >> (cur_bit & 63)) & 1 != 0 {
                    let rem = (!m.ident_cont) >> cur_bit;
                    if rem != 0 {
                        let run = rem.trailing_zeros() as usize;
                        let end_bit = cur_bit + run;
                        let run_mask = ((1u64 << run) - 1) << cur_bit;
                        if (m.digit & run_mask) == run_mask && window[end_bit & 63] != b'.' {
                            let end = chunk_start + end_bit;
                            tokens.push_source_fast(
                                TokenKind::NumericLiteral(NumericLiteralKind::Integer(
                                    IntegerLiteralKind {
                                        base: NumericBase::Decimal,
                                        empty_digits: false,
                                        has_suffix: false,
                                    },
                                )),
                                Span::new(start, end),
                            );
                            self.offset = end;
                            let keep = u64::MAX << end_bit;
                            starts &= keep;
                            rem_bad &= keep;
                            continue;
                        }
                    }
                }

                // Complex token at `start` (numbers, `.`, `/`, `"`, `#`, `r"`, invalid).
                self.offset = start;
                self.scan_complex_in_chunk(start, first, cur_bit, m.ident_cont, tokens)?;
                if self.offset >= chunk_end {
                    break;
                }
                let next_bit = self.offset - chunk_start;
                let keep = u64::MAX << next_bit;
                starts = (starts & keep) | (1u64 << next_bit);
                rem_bad &= keep;
            }
            if self.offset < chunk_end {
                self.offset = chunk_end;
            }
        }

        // Handle remaining < 72 trailing bytes with the exact same semantics.
        self.fill_tokens_scalar(tokens)
    }

    #[inline(never)]
    fn scan_complex_in_chunk(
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
                // Identifier immediately followed by `"` or `#` (e.g. `r"`, `r#`, `foo"`).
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
                let (punct, width) = scan_multi_punct(first, &bytes[start..]);
                self.offset = start + width;
                TokenKind::Punctuation(punct)
            }
            b'0'..=b'9' => {
                let rem = (!ident_cont_mask) >> bit;
                if rem != 0 {
                    let end = start + rem.trailing_zeros() as usize;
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
                tokens.try_push_decoded(|out| self.scan_quoted(start, out))?;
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
        tokens.push_source(kind, Span::new(start, self.offset));
        Ok(())
    }

    #[inline(never)]
    fn fill_tokens_scalar(mut self, tokens: &mut TokenStream<'source>) -> Result<(), LexError> {
        while let Some(first) = self.peek() {
            let start = self.offset;
            self.offset += 1;
            if first == b'"' {
                tokens.try_push_decoded(|out| self.scan_quoted(start, out))?;
            } else {
                let kind = self.scan_token(start, first)?;
                tokens.push_source(kind, Span::new(start, self.offset));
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

    fn scan_token(&mut self, start: usize, first: u8) -> Result<TokenKind, LexError> {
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

    fn raw_quote_end(&self) -> Option<usize> {
        let mut end = self.offset;
        while self.bytes().get(end) == Some(&b'#') {
            end += 1;
        }
        (self.bytes().get(end) == Some(&b'"')).then_some(end + 1)
    }
}

#[inline(always)]
fn emit_fast_run(
    window: &[u8; 72],
    chunk_start: usize,
    mut s: u64,
    fast_count: usize,
    tokens: &mut TokenStream<'_>,
) -> u64 {
    let mut bit = s.trailing_zeros() as usize;
    for _ in 0..fast_count {
        let b = bit & 63;
        let rest = s & (s - 1);
        let next_b = rest.trailing_zeros() as usize;
        let first = window[b];
        let tok_len = next_b - b;
        let kind = resolve_fast_kind(window, b, first, tok_len);
        tokens.push_source_fast(kind, Span::new(chunk_start + b, chunk_start + next_b));
        s = rest;
        bit = next_b;
    }
    s
}

#[inline(always)]
fn resolve_fast_kind(window: &[u8; 72], b: usize, first: u8, tok_len: usize) -> TokenKind {
    let base_kind = FAST_TOKEN_KIND[first as usize];
    let slot = ((first as usize).wrapping_mul(25) ^ tok_len) & 63;
    let kw = &KEYWORD_HASH_TABLE[slot];
    let word = u64::from_le_bytes(window[b..b + 8].try_into().unwrap());
    let is_short_kw = (kw.len as usize == tok_len) & (((word ^ kw.word) << kw.shift) == 0);
    let mut kind = if is_short_kw { kw.kind } else { base_kind };
    if tok_len >= 10
        && KW_FIRST_LEN[slot] == ((first as u16) | ((tok_len as u16) << 8))
        && word == kw.word
        && verify_long_keyword(window, b, tok_len)
    {
        kind = kw.kind;
    }
    kind
}

/// Inline tail verification for the 3 keywords longer than 8 bytes
/// (`capability`, `transition`, `calling_convention`), after the first 8 bytes matched.
#[inline(always)]
fn verify_long_keyword(window: &[u8; 72], b: usize, tok_len: usize) -> bool {
    if tok_len == 10 {
        let tail = u16::from_le_bytes([window[b + 8], window[b + 9]]);
        if window[b] == b'c' {
            tail == u16::from_le_bytes(*b"ty")
        } else {
            tail == u16::from_le_bytes(*b"on")
        }
    } else {
        // `calling_convention` (len 18): bytes 8..18 == b"convention"
        let mid = u64::from_le_bytes(window[b + 8..b + 16].try_into().unwrap());
        let tail = u16::from_le_bytes([window[b + 16], window[b + 17]]);
        mid == u64::from_le_bytes(*b"conventi") && tail == u16::from_le_bytes(*b"on")
    }
}

#[inline(always)]
fn all_ascii_digits(bytes: &[u8]) -> bool {
    bytes.iter().all(|b| b.is_ascii_digit())
}

#[inline(always)]
fn scan_multi_punct(first: u8, slice: &[u8]) -> (PunctuationKind, usize) {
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
fn classify_ident_or_keyword(bytes: &[u8]) -> TokenKind {
    let len = bytes.len();
    let first = bytes[0];
    let slot = ((first as usize).wrapping_mul(25) ^ len) & 63;
    let key = (first as u16) | ((len as u16) << 8);
    if KW_FIRST_LEN[slot] == key && bytes == KEYWORD_BYTES_TABLE[slot] {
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
fn is_identifier_continue(byte: u8) -> bool {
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
    fn new(kind: LexRefusalKind, message: impl Into<String>, span: Span) -> Self {
        Self {
            kind,
            message: message.into(),
            span,
            location: None,
        }
    }

    pub(crate) fn outside_lexical_profile(span: Span) -> Self {
        Self::new(
            LexRefusalKind::OutsideLexicalProfile,
            OUTSIDE_LEXICAL_PROFILE_MESSAGE,
            span,
        )
    }
}

impl LexError {
    /// Formats the source location captured by the stage with its error message.
    pub fn into_diagnostic(self) -> Diagnostic {
        match self.location {
            Some((path, position)) => Diagnostic::error(format!(
                "{}:{}:{}: {}",
                diagnostics::display_diagnostic_path(&path),
                position.line,
                position.column,
                self.message
            ))
            .with_refusal_kind(self.kind),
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
        }
    }

    #[test]
    fn simd_find_byte_helpers_match_scalar_across_all_lengths_and_positions() {
        for len in [
            0usize, 1, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 160,
        ] {
            let mut buf = vec![b'a'; len];
            assert_eq!(find_byte(b'\n', &buf), None);
            assert_eq!(find_byte2(b'/', b'*', &buf), None);
            assert_eq!(find_byte4(b'"', b'\\', b'\n', b'\r', &buf), None);
            for pos in [0, 1, 15, 16, 17, 31, 32, 63, 64, 65, len.saturating_sub(1)] {
                if pos >= len {
                    continue;
                }
                buf[pos] = b'\n';
                assert_eq!(find_byte(b'\n', &buf), Some(pos));
                assert_eq!(find_byte4(b'"', b'\\', b'\n', b'\r', &buf), Some(pos));
                buf[pos] = b'*';
                assert_eq!(find_byte2(b'/', b'*', &buf), Some(pos));
                buf[pos] = b'a';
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
}
