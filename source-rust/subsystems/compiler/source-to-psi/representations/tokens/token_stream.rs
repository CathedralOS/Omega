//! Compact Structure-of-Arrays (SoA) token storage (`5 bytes/token`: `1B kind + 4B start`).
//!
//! Omega's token stream partitions every source file into contiguous, non-overlapping spans
//! (`token[i].span.end == token[i + 1].span.start`, with `token[last].span.end == source.len()`).
//! Storing `kinds: Vec<u8>` (length `N`) and `starts: Vec<u32>` (length `N + 1`, terminated by
//! `source.len() as u32`) represents every token's exact `TokenKind` and `Span` in 5 bytes/token
//! while sharing decoded quoted-literal bytes via `Arc<Vec<u8>>`.

#![forbid(unsafe_code)]

pub use compact::CompactTokenKind;
pub use source_text::Span;
pub use token::Token;
pub use token_kind::{
    CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind,
};

use std::sync::Arc;

/// Decoded byte range for a quoted string literal token in [`TokenStream`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedLiteralEntry {
    pub token_index: u32,
    pub byte_start: u32,
    pub byte_end: u32,
}

/// Compact Structure-of-Arrays token stream (`1B kind + 4B start` per token).
///
/// Finished streams maintain `starts.len() == kinds.len() + 1`, where
/// `starts[kinds.len()] == source_text().len() as u32`.
#[derive(Debug, Clone)]
pub struct TokenStream<'source> {
    source: SourceBacking<'source>,
    kinds: Vec<u8>,
    starts: Vec<u32>,
    decoded_entries: Vec<DecodedLiteralEntry>,
    decoded_bytes: Option<Arc<Vec<u8>>>,
}

/// Reusable backing storage for [`TokenStream`] to avoid repeated allocations across files.
#[derive(Default)]
pub struct TokenScratch {
    kinds: Vec<u8>,
    starts: Vec<u32>,
    decoded_entries: Vec<DecodedLiteralEntry>,
    decoded_bytes: Option<Arc<Vec<u8>>>,
}

#[derive(Debug, Clone)]
enum SourceBacking<'source> {
    Borrowed(&'source str),
    Retained(Arc<str>),
}

impl SourceBacking<'_> {
    #[inline(always)]
    fn text(&self) -> &str {
        match self {
            Self::Borrowed(text) => text,
            Self::Retained(text) => text,
        }
    }
}

impl Default for TokenStream<'_> {
    fn default() -> Self {
        Self {
            source: SourceBacking::Borrowed(""),
            kinds: Vec::new(),
            starts: vec![0],
            decoded_entries: Vec::new(),
            decoded_bytes: None,
        }
    }
}

impl<'source> TokenStream<'source> {
    /// Creates an unfinished builder stream with pre-allocated token capacity.
    ///
    /// Call [`Self::finish`] after pushing all contiguous tokens.
    pub fn with_capacity(source: &'source str, token_capacity: usize) -> Self {
        Self {
            source: SourceBacking::Borrowed(source),
            kinds: Vec::with_capacity(token_capacity),
            starts: Vec::with_capacity(token_capacity + 1),
            decoded_entries: Vec::new(),
            decoded_bytes: None,
        }
    }

    /// Creates an unfinished builder stream backed by reusable `scratch` buffers.
    ///
    /// Call [`Self::finish`] after pushing all contiguous tokens.
    pub fn with_scratch(
        source: &'source str,
        token_capacity: usize,
        scratch: &mut TokenScratch,
    ) -> Self {
        let mut kinds = std::mem::take(&mut scratch.kinds);
        let mut starts = std::mem::take(&mut scratch.starts);
        let mut decoded_entries = std::mem::take(&mut scratch.decoded_entries);
        let decoded_bytes = scratch.decoded_bytes.take();
        kinds.clear();
        starts.clear();
        decoded_entries.clear();
        kinds.reserve(token_capacity);
        starts.reserve(token_capacity + 1);
        Self {
            source: SourceBacking::Borrowed(source),
            kinds,
            starts,
            decoded_entries,
            decoded_bytes,
        }
    }

    /// Returns backing buffers to `scratch` for reuse on the next file.
    ///
    /// If any [`source_text::SourceBytes`] escaped into a downstream structure, the shared
    /// decoded-byte buffer is released instead of overwritten.
    pub fn recycle(self, scratch: &mut TokenScratch) {
        let Self {
            source: _,
            mut kinds,
            mut starts,
            mut decoded_entries,
            mut decoded_bytes,
        } = self;
        kinds.clear();
        starts.clear();
        decoded_entries.clear();
        if let Some(bytes) = decoded_bytes.as_mut().and_then(Arc::get_mut) {
            bytes.clear();
        } else {
            decoded_bytes = None;
        }
        *scratch = TokenScratch {
            kinds,
            starts,
            decoded_entries,
            decoded_bytes,
        };
    }

    /// Appends a pre-encoded compact token kind and its byte start offset.
    #[inline(always)]
    pub fn push_raw(&mut self, kind_code: u8, start: usize) {
        self.kinds.push(kind_code);
        self.starts.push(start as u32);
    }

    /// Appends a non-string token kind and its byte start offset.
    #[inline(always)]
    pub fn push_kind(&mut self, kind: TokenKind, start: usize) {
        assert!(
            kind != TokenKind::StringLiteral,
            "quoted literals require decoded bytes"
        );
        self.push_raw(CompactTokenKind::from_token_kind(kind).0, start);
    }

    /// Extends the raw `kinds` and `starts` buffers directly inside a closure.
    #[inline(always)]
    pub fn extend_raw_with<R>(
        &mut self,
        extend: impl FnOnce(&mut Vec<u8>, &mut Vec<u32>) -> R,
    ) -> R {
        let result = extend(&mut self.kinds, &mut self.starts);
        debug_assert_eq!(self.kinds.len(), self.starts.len());
        result
    }

    /// Appends a quoted string literal and its decoded bytes.
    pub fn push_decoded(&mut self, start: usize, decode: impl FnOnce(&mut Vec<u8>)) {
        let Ok(()) = self.try_push_decoded::<std::convert::Infallible>(start, |bytes| {
            decode(bytes);
            Ok(Span::new(start, start))
        });
    }

    /// Appends decoded string-literal bytes in one pass, rolling back on error.
    pub fn try_push_decoded<E>(
        &mut self,
        start: usize,
        decode: impl FnOnce(&mut Vec<u8>) -> Result<Span, E>,
    ) -> Result<(), E> {
        let bytes = Arc::make_mut(
            self.decoded_bytes
                .get_or_insert_with(|| Arc::new(Vec::new())),
        );
        let byte_start = bytes.len();
        match decode(bytes) {
            Ok(_span) => {
                let token_index = self.kinds.len() as u32;
                let byte_end = bytes.len();
                self.decoded_entries.push(DecodedLiteralEntry {
                    token_index,
                    byte_start: byte_start as u32,
                    byte_end: byte_end as u32,
                });
                self.kinds.push(CompactTokenKind::STRING_LITERAL);
                self.starts.push(start as u32);
                Ok(())
            }
            Err(error) => {
                bytes.truncate(byte_start);
                Err(error)
            }
        }
    }

    /// Appends the sentinel end offset (`source_text().len() as u32`), completing the stream.
    #[inline(always)]
    pub fn finish(&mut self) {
        self.starts.push(self.source.text().len() as u32);
        debug_assert_eq!(self.starts.len(), self.kinds.len() + 1);
    }

    /// Retains the exact `Arc<str>` source text so the stream can outlive the borrowed slice.
    pub fn retain_source(self, source: Arc<str>) -> TokenStream<'static> {
        assert!(
            std::ptr::eq(self.source.text(), source.as_ref()),
            "retained source must be the exact text used to lex this stream"
        );
        TokenStream {
            source: SourceBacking::Retained(source),
            kinds: self.kinds,
            starts: self.starts,
            decoded_entries: self.decoded_entries,
            decoded_bytes: self.decoded_bytes,
        }
    }

    /// Number of tokens in this stream.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    /// Returns `true` if the stream contains no tokens.
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    /// The source text this stream was lexed from.
    #[inline(always)]
    pub fn source_text(&self) -> &str {
        self.source.text()
    }

    /// Shares the exact source used to build this stream with a longer-lived consumer.
    pub fn shared_source(&self) -> Arc<str> {
        self.source_owner()
            .cloned()
            .unwrap_or_else(|| Arc::from(self.source_text()))
    }

    /// Returns the retained `Arc<str>` source owner, if this stream already owns its source.
    pub fn source_owner(&self) -> Option<&Arc<str>> {
        match &self.source {
            SourceBacking::Borrowed(_) => None,
            SourceBacking::Retained(source) => Some(source),
        }
    }

    /// Raw compact 1-byte token kinds (`len() == self.len()`).
    #[inline(always)]
    pub fn kinds_raw(&self) -> &[u8] {
        &self.kinds
    }

    /// Pointer to the backing `kinds` buffer (for storage-reuse tests).
    #[inline(always)]
    pub fn kinds_ptr(&self) -> *const u8 {
        self.kinds.as_ptr()
    }

    /// Byte start offsets (`len() == self.len() + 1`, terminated by `source_text().len() as u32`).
    #[inline(always)]
    pub fn starts(&self) -> &[u32] {
        &self.starts
    }

    /// Returns the compact 1-byte kind tag of token `index`.
    #[inline(always)]
    pub fn compact_kind(&self, index: usize) -> CompactTokenKind {
        CompactTokenKind(self.kinds[index])
    }

    /// Returns the decoded [`TokenKind`] of token `index`.
    #[inline(always)]
    pub fn kind(&self, index: usize) -> TokenKind {
        self.compact_kind(index).to_token_kind()
    }

    /// Returns the byte [`Span`] of token `index`.
    #[inline(always)]
    pub fn span(&self, index: usize) -> Span {
        Span::new(self.starts[index] as usize, self.starts[index + 1] as usize)
    }

    /// Materializes a [`Token`] value view for token `index`.
    #[inline(always)]
    pub fn token(&self, index: usize) -> Token {
        Token {
            kind: self.kind(index),
            span: self.span(index),
        }
    }

    /// Materializes a [`Token`] value view if `index` is within bounds.
    #[inline(always)]
    pub fn get(&self, index: usize) -> Option<Token> {
        if index < self.kinds.len() {
            Some(self.token(index))
        } else {
            None
        }
    }

    /// Returns `true` if token `index` is whitespace or a comment.
    #[inline(always)]
    pub fn is_trivia(&self, index: usize) -> bool {
        self.compact_kind(index).is_trivia()
    }

    /// The exact source bytes covered by token `index`, including quotes and escapes.
    #[inline(always)]
    pub fn spelling(&self, index: usize) -> &str {
        let byte_start = self.starts[index] as usize;
        let byte_end = self.starts[index + 1] as usize;
        &self.source.text()[byte_start..byte_end]
    }

    #[inline]
    fn decoded_entry(&self, index: usize) -> Option<DecodedLiteralEntry> {
        if self.kinds.get(index) != Some(&CompactTokenKind::STRING_LITERAL)
            || self.decoded_entries.is_empty()
        {
            return None;
        }
        let entry_position = self
            .decoded_entries
            .binary_search_by_key(&(index as u32), |entry| entry.token_index)
            .ok()?;
        Some(self.decoded_entries[entry_position])
    }

    /// The decoded contents of a quoted string literal token, sharing the underlying `Arc<Vec<u8>>`.
    pub fn literal_bytes(&self, index: usize) -> Option<source_text::SourceBytes> {
        let entry = self.decoded_entry(index)?;
        let shared = self
            .decoded_bytes
            .as_ref()
            .expect("decoded payload has backing bytes");
        Some(source_text::SourceBytes::from_shared(
            Arc::clone(shared),
            entry.byte_start as usize..entry.byte_end as usize,
        ))
    }

    /// Borrows the decoded contents of a quoted string literal token without cloning its `Arc`.
    #[inline]
    pub fn literal_slice(&self, index: usize) -> Option<&[u8]> {
        let entry = self.decoded_entry(index)?;
        let bytes = self
            .decoded_bytes
            .as_ref()
            .expect("decoded payload has backing bytes");
        Some(&bytes[entry.byte_start as usize..entry.byte_end as usize])
    }

    /// Iterates [`Token`] value views in source order.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Token> + '_ {
        self.iter_range(0..self.kinds.len())
    }

    /// Iterates [`Token`] value views for a subrange of token indices.
    #[inline]
    pub fn iter_range(
        &self,
        range: std::ops::Range<usize>,
    ) -> impl ExactSizeIterator<Item = Token> + '_ {
        let start = range.start;
        let end = range.end.max(start);
        let starts_slice = if start == end {
            &self.starts[0..0]
        } else {
            &self.starts[start..end + 1]
        };
        self.kinds[start..end]
            .iter()
            .zip(starts_slice.windows(2))
            .map(|(&kind_code, window)| Token {
                kind: CompactTokenKind(kind_code).to_token_kind(),
                span: Span::new(window[0] as usize, window[1] as usize),
            })
    }
}

impl PartialEq for TokenStream<'_> {
    fn eq(&self, other: &Self) -> bool {
        let left_source = self.source_text();
        let right_source = other.source_text();
        if !(std::ptr::eq(left_source, right_source) || left_source == right_source) {
            return false;
        }
        if self.kinds != other.kinds || self.starts != other.starts {
            return false;
        }
        if self.decoded_entries.len() != other.decoded_entries.len() {
            return false;
        }
        self.decoded_entries
            .iter()
            .zip(other.decoded_entries.iter())
            .all(|(left_entry, right_entry)| {
                if left_entry.token_index != right_entry.token_index {
                    return false;
                }
                let left_bytes = self.decoded_bytes.as_deref().map(|bytes| {
                    &bytes[left_entry.byte_start as usize..left_entry.byte_end as usize]
                });
                let right_bytes = other.decoded_bytes.as_deref().map(|bytes| {
                    &bytes[right_entry.byte_start as usize..right_entry.byte_end as usize]
                });
                left_bytes == right_bytes
            })
    }
}

impl Eq for TokenStream<'_> {}

mod lexemes;

pub use lexemes::{compact, kinds as token_kind, token};
