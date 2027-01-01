#![deny(clippy::wildcard_enum_match_arm)]
// Compact Structure-of-Arrays (SoA) token stream (`5 bytes/token`: 1B `CompactTokenKind`
// in `kinds` plus 4B byte offset in `starts`). Omega's lexer partitions every source file
// into contiguous, non-overlapping spans (`token[i].span.end == token[i + 1].span.start`),
// so `finish()` appends a single sentinel `source.len() as u32` to `starts` (`starts.len()
// == kinds.len() + 1`) and every span is recovered as `starts[i]..starts[i + 1]` without
// storing end offsets. Quoted string literals pack their decoded bytes into one shared
// `Arc<Vec<u8>>` indexed by sorted `(token_index, byte_end)` entries, so `literal_bytes`
// hands out zero-copy `SourceBytes` slices and `recycle` reuses backing buffers across
// files via `TokenScratch` unless a downstream consumer still holds a reference to
// `decoded_bytes`.

// Scope boundary: this crate stores exact lexical partitions and decoded quoted-literal
// bytes only — no trivia filtering, line/column index, or mutable token editing. Callers
// that need non-contiguous spans or in-place token edits should materialize `Vec<Token>`.

// Provenance: the 1-byte kind codec and keyword/punctuation tables live in `lexemes/`;
// buffer-recycling, escape-isolation, and boundary-rollback tests live in `tests/storage.rs`.
#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

pub use compact::CompactTokenKind;
pub use source_text::Span;
pub use structural::{StructuralEvents, TokenStructure};
pub use token::Token;
pub use token_kind::{
    CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind,
};

use std::sync::Arc;

/// End of one quoted literal in the packed decoded bytes. The previous end
/// (or zero for the first entry) is its start. Empty literals repeat the end.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedLiteralEntry {
    pub token_index: u32, // Strictly ascending token index in `TokenStream::kinds` for binary search.
    pub byte_end: u32, // Exclusive end offset in `decoded_bytes`; previous entry's `byte_end` (or 0) is start.
}

/// Compact Structure-of-Arrays token stream (`1B kind + 4B start` per token).
///
/// Finished streams maintain `starts.len() == kinds.len() + 1`, where
/// `starts[kinds.len()] == source_text().len() as u32`.
/// Fill the stream, call [`Self::finish`] to publish all spans, then read
/// tokens or [`recycle`](Self::recycle) the buffers. Appending after finish
/// is a builder error. Decoded literal bytes are available as soon as committed.
#[derive(Debug, Clone)]
pub struct TokenStream<'source> {
    source: SourceBacking<'source>,
    kinds: Vec<u8>,   // 1-byte `CompactTokenKind` tag per token.
    starts: Vec<u32>, // Byte start per token, plus trailing `source.len() as u32` after `finish()`.
    decoded_entries: Vec<DecodedLiteralEntry>, // Sorted by `token_index`; one entry per `StringLiteral` token.
    decoded_bytes: Option<Arc<Vec<u8>>>, // Packed decoded bytes shared with escaped `SourceBytes` views.
}

/// Reusable backing storage for [`TokenStream`] to avoid repeated allocations across files.
#[derive(Default)]
pub struct TokenScratch {
    kinds: Vec<u8>,
    starts: Vec<u32>,
    decoded_entries: Vec<DecodedLiteralEntry>,
    decoded_bytes: Option<Arc<Vec<u8>>>,
}

pub use platform_custody::source_slab::SlabStr;

#[derive(Debug, Clone)]
enum SourceBacking<'source> {
    Borrowed(&'source str),
    Retained(SlabStr),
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
        // Only reuse `decoded_bytes` when we hold the sole `Arc` reference; if any
        // `SourceBytes` escaped into a syntax tree, drop our handle so we never overwrite it.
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

    // The extra start is the end sentinel. It also records completion, so
    // recycling the columns resets the stream without a second state flag.
    #[inline]
    fn is_finished(&self) -> bool {
        self.starts.len() == self.kinds.len() + 1
    }

    #[inline]
    fn require_building(&self) {
        assert!(
            !self.is_finished(),
            "cannot append to a finished token stream"
        );
    }

    /// Append a non-string compact code. Quoted tokens must commit a payload.
    #[inline(always)]
    pub fn push_raw(&mut self, kind_code: u8, start: usize) {
        self.require_building();
        assert!(
            kind_code < CompactTokenKind::COUNT,
            "invalid compact token code"
        );
        assert!(
            kind_code != CompactTokenKind::STRING_LITERAL,
            "quoted literals require decoded bytes"
        );
        self.kinds.push(kind_code);
        self.starts.push(start as u32);
    }

    /// Appends a non-string token kind and its byte start offset.
    #[inline(always)]
    pub fn push_kind(&mut self, kind: TokenKind, start: usize) {
        self.push_raw(CompactTokenKind::from_token_kind(kind).0, start);
    }

    /// The SIMD lexer appends paired starts and valid non-string codes directly.
    #[inline(always)]
    pub fn extend_raw_with<R>(
        &mut self,
        extend: impl FnOnce(&mut Vec<u8>, &mut Vec<u32>) -> R,
    ) -> R {
        self.require_building();
        let result = extend(&mut self.kinds, &mut self.starts);
        assert_eq!(
            self.kinds.len(),
            self.starts.len(),
            "unpaired token columns"
        );
        result
    }

    /// Populates all columns (kinds, starts, and decoded string literals) in one pass.
    /// The callback must leave either `starts.len() == kinds.len()` (unfinished) or
    /// `starts.len() == kinds.len() + 1` with trailing sentinel `source_text().len() as u32`.
    #[inline(always)]
    pub fn build_with<R>(
        &mut self,
        build: impl FnOnce(
            &mut Vec<u8>,
            &mut Vec<u32>,
            &mut Vec<DecodedLiteralEntry>,
            &mut Option<Arc<Vec<u8>>>,
        ) -> R,
    ) -> R {
        self.require_building();
        let result = build(
            &mut self.kinds,
            &mut self.starts,
            &mut self.decoded_entries,
            &mut self.decoded_bytes,
        );
        let expected_len = self.kinds.len();
        assert!(
            self.starts.len() == expected_len
                || (self.starts.len() == expected_len + 1
                    && self.starts[expected_len] == self.source.text().len() as u32),
            "unpaired token columns"
        );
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
    /// The decoder must only append to the existing byte buffer.
    pub fn try_push_decoded<E>(
        &mut self,
        start: usize,
        decode: impl FnOnce(&mut Vec<u8>) -> Result<Span, E>,
    ) -> Result<(), E> {
        self.require_building();
        let bytes = Arc::make_mut(
            self.decoded_bytes
                .get_or_insert_with(|| Arc::new(Vec::new())),
        );
        let byte_start = bytes.len();
        match decode(bytes) {
            Ok(_span) => {
                let token_index = self.kinds.len() as u32;
                self.decoded_entries.push(DecodedLiteralEntry {
                    token_index,
                    byte_end: bytes.len() as u32,
                });
                self.kinds.push(CompactTokenKind::STRING_LITERAL);
                self.starts.push(start as u32);
                Ok(())
            }
            Err(error) => {
                // Roll back partial decoded bytes so a failed literal leaves the packed buffer clean.
                bytes.truncate(byte_start);
                Err(error)
            }
        }
    }

    /// Publish all token spans by writing the source end exactly once.
    #[inline(always)]
    pub fn finish(&mut self) {
        if !self.is_finished() {
            self.starts.push(self.source.text().len() as u32);
        }
    }

    /// Retains the exact `SlabStr` source text so the stream can outlive the borrowed slice.
    pub fn retain_source(self, source: SlabStr) -> TokenStream<'static> {
        assert!(
            std::ptr::eq(self.source.text(), source.as_str()),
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
    pub fn shared_source(&self) -> SlabStr {
        self.source_owner()
            .cloned()
            .unwrap_or_else(|| SlabStr::from(self.source_text()))
    }

    /// Returns the retained `SlabStr` source owner, if this stream already owns its source.
    pub fn source_owner(&self) -> Option<&SlabStr> {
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

    #[inline]
    fn has_span(&self, index: usize) -> bool {
        self.is_finished() && index < self.kinds.len()
    }

    /// Returns an empty span before finish or past the last token.
    #[inline(always)]
    pub fn span(&self, index: usize) -> Span {
        if !self.has_span(index) {
            return Span::default();
        }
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

    /// Return no token before finish, outside the stream, or for a reserved code.
    #[inline(always)]
    pub fn get(&self, index: usize) -> Option<Token> {
        if !self.has_span(index) {
            return None;
        }
        Some(Token {
            kind: self.compact_kind(index).try_to_token_kind()?,
            span: self.span(index),
        })
    }

    /// Returns `true` if token `index` is whitespace or a comment.
    #[inline(always)]
    pub fn is_trivia(&self, index: usize) -> bool {
        self.compact_kind(index).is_trivia()
    }

    /// The exact source bytes covered by token `index`, including quotes and escapes.
    #[inline(always)]
    pub fn spelling(&self, index: usize) -> &str {
        let span = self.span(index);
        &self.source.text()[span.start..span.end]
    }

    #[inline]
    fn decoded_range(&self, index: usize) -> Option<std::ops::Range<usize>> {
        if self.kinds.get(index) != Some(&CompactTokenKind::STRING_LITERAL)
            || self.decoded_entries.is_empty()
        {
            return None;
        }
        let entry_position = self
            .decoded_entries
            .binary_search_by_key(&(index as u32), |entry| entry.token_index)
            .ok()?;
        let start = self.decoded_entries[..entry_position]
            .last()
            .map_or(0, |entry| entry.byte_end);
        Some(start as usize..self.decoded_entries[entry_position].byte_end as usize)
    }

    /// The decoded contents of a quoted string literal token, sharing the underlying `Arc<Vec<u8>>`.
    pub fn literal_bytes(&self, index: usize) -> Option<source_text::SourceBytes> {
        let range = self.decoded_range(index)?;
        let shared = self
            .decoded_bytes
            .as_ref()
            .expect("decoded payload has backing bytes");
        Some(source_text::SourceBytes::from_shared(
            Arc::clone(shared),
            range,
        ))
    }

    /// Borrows the decoded contents of a quoted string literal token without cloning its `Arc`.
    #[inline]
    pub fn literal_slice(&self, index: usize) -> Option<&[u8]> {
        let range = self.decoded_range(index)?;
        let bytes = self
            .decoded_bytes
            .as_ref()
            .expect("decoded payload has backing bytes");
        Some(&bytes[range])
    }

    /// Iterates published tokens in source order. Empty until finish.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = Token> + '_ {
        self.iter_range(0..self.kinds.len())
    }

    /// Iterates a subrange of published tokens. Empty until finish.
    #[inline]
    pub fn iter_range(
        &self,
        range: std::ops::Range<usize>,
    ) -> impl ExactSizeIterator<Item = Token> + '_ {
        let (kinds, starts) = if self.is_finished() {
            let start = range.start;
            let end = range.end.max(start);
            (&self.kinds[start..end], &self.starts[start..=end])
        } else {
            (&[][..], &[][..])
        };
        kinds
            .iter()
            .zip(starts.windows(2))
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
        // Fast-path identical backing pointers before comparing full source text.
        if !(std::ptr::eq(left_source, right_source) || left_source == right_source) {
            return false;
        }
        self.kinds == other.kinds
            && self.starts == other.starts
            && self.decoded_entries == other.decoded_entries
            // A recycled stream may retain an empty allocation.
            && (self.decoded_entries.is_empty() || self.decoded_bytes == other.decoded_bytes)
    }
}

impl Eq for TokenStream<'_> {}

mod lexemes;
#[allow(unsafe_code)]
mod structural;

pub use lexemes::{compact, kinds as token_kind, token};
