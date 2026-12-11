//! Compact Structure-of-Arrays (SoA) token stream (`5 bytes/token`: `1B kind + 4B start`).
//!
//! Omega's token stream partitions every source file into contiguous, non-overlapping spans
//! (`token[i].span.end == token[i + 1].span.start`, with `token[last].span.end == source.len()`).
//! Storing `kinds: Vec<u8>` (length `N`) and `starts: Vec<u32>` (length `N + 1`, terminated by
//! `source.len() as u32`) represents every token's exact `TokenKind` and `Span` in 5 bytes/token
//! instead of 32 bytes per `Token`, cutting Stage 2 write traffic by 6.4x.

use source_text::Span;
use tokens::{
    CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind,
};

/// Lossless 1-byte representation of [`TokenKind`] (`119` distinct values in `0..119`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct CompactTokenKind(pub u8);

const KIND_IDENTIFIER: u8 = 0;
const KIND_STRING_LITERAL: u8 = 1;
const KIND_WHITESPACE: u8 = 2;
const KIND_COMMENT_LINE: u8 = 3;
const KIND_COMMENT_BLOCK: u8 = 4;

// Keywords: 5..33 (28 variants)
const KEYWORD_BASE: u8 = 5;
// Punctuation: 33..96 (63 variants)
const PUNCT_BASE: u8 = 33;
// Integer literals: 96..112 (4 bases * 2 empty_digits * 2 has_suffix = 16 variants)
const INT_BASE: u8 = 96;
// Float literals: 112..120 (2 has_exponent * 2 empty_exponent * 2 has_suffix = 8 variants)
const FLOAT_BASE: u8 = 112;

pub(crate) const COMPACT_STRING_LITERAL: u8 = KIND_STRING_LITERAL;
pub(crate) const COMPACT_WHITESPACE: u8 = KIND_WHITESPACE;

impl CompactTokenKind {
    /// Losslessly encodes any [`TokenKind`] into a single byte.
    #[inline(always)]
    pub const fn from_token_kind(kind: TokenKind) -> Self {
        let code = match kind {
            TokenKind::Identifier => KIND_IDENTIFIER,
            TokenKind::StringLiteral => KIND_STRING_LITERAL,
            TokenKind::Whitespace => KIND_WHITESPACE,
            TokenKind::Comment(CommentKind::Line) => KIND_COMMENT_LINE,
            TokenKind::Comment(CommentKind::Block) => KIND_COMMENT_BLOCK,
            TokenKind::Keyword(kw) => KEYWORD_BASE + encode_keyword(kw),
            TokenKind::Punctuation(p) => PUNCT_BASE + encode_punctuation(p),
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(int)) => {
                let base = match int.base {
                    NumericBase::Binary => 0,
                    NumericBase::Octal => 1,
                    NumericBase::Decimal => 2,
                    NumericBase::Hexadecimal => 3,
                };
                let flags = ((int.empty_digits as u8) << 1) | (int.has_suffix as u8);
                INT_BASE + (base << 2) + flags
            }
            TokenKind::NumericLiteral(NumericLiteralKind::Float(flt)) => {
                let flags = ((flt.has_exponent as u8) << 2)
                    | ((flt.empty_exponent as u8) << 1)
                    | (flt.has_suffix as u8);
                FLOAT_BASE + flags
            }
        };
        Self(code)
    }

    /// Decodes back to the exact [`TokenKind`] in O(1) via a 256-entry lookup table.
    #[inline(always)]
    pub const fn to_token_kind(self) -> TokenKind {
        DECODE_TOKEN_KIND[self.0 as usize]
    }

    /// Returns `true` for whitespace and line/block comment tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_trivia(self) -> bool {
        self.0 >= KIND_WHITESPACE && self.0 <= KIND_COMMENT_BLOCK
    }

    /// Returns `true` for keyword tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_keyword(self) -> bool {
        self.0 >= KEYWORD_BASE && self.0 < PUNCT_BASE
    }

    /// Returns `true` for punctuation tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_punctuation(self) -> bool {
        self.0 >= PUNCT_BASE && self.0 < INT_BASE
    }

    /// Returns `true` for integer or floating-point literal tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_numeric(self) -> bool {
        self.0 >= INT_BASE && self.0 < FLOAT_BASE + 8
    }
}

const fn encode_keyword(kw: KeywordKind) -> u8 {
    match kw {
        KeywordKind::As => 0,
        KeywordKind::CallingConvention => 1,
        KeywordKind::Capability => 2,
        KeywordKind::Contains => 3,
        KeywordKind::Data => 4,
        KeywordKind::Else => 5,
        KeywordKind::False => 6,
        KeywordKind::Foreign => 7,
        KeywordKind::Host => 8,
        KeywordKind::If => 9,
        KeywordKind::Let => 10,
        KeywordKind::Library => 11,
        KeywordKind::Loop => 12,
        KeywordKind::Machine => 13,
        KeywordKind::Match => 14,
        KeywordKind::Owns => 15,
        KeywordKind::Platform => 16,
        KeywordKind::Public => 17,
        KeywordKind::Return => 18,
        KeywordKind::SelfValue => 19,
        KeywordKind::State => 20,
        KeywordKind::Struct => 21,
        KeywordKind::Target => 22,
        KeywordKind::Transition => 23,
        KeywordKind::True => 24,
        KeywordKind::Use => 25,
        KeywordKind::When => 26,
        KeywordKind::While => 27,
    }
}

const fn encode_punctuation(p: PunctuationKind) -> u8 {
    match p {
        PunctuationKind::PlusWrapping => 0,
        PunctuationKind::PlusSaturating => 1,
        PunctuationKind::PlusTrapping => 2,
        PunctuationKind::PlusEqual => 3,
        PunctuationKind::Plus => 4,
        PunctuationKind::MinusWrapping => 5,
        PunctuationKind::MinusSaturating => 6,
        PunctuationKind::MinusTrapping => 7,
        PunctuationKind::Arrow => 8,
        PunctuationKind::MinusEqual => 9,
        PunctuationKind::Minus => 10,
        PunctuationKind::AsteriskWrapping => 11,
        PunctuationKind::AsteriskSaturating => 12,
        PunctuationKind::AsteriskTrapping => 13,
        PunctuationKind::AsteriskEqual => 14,
        PunctuationKind::Asterisk => 15,
        PunctuationKind::SlashWrapping => 16,
        PunctuationKind::SlashSaturating => 17,
        PunctuationKind::SlashTrapping => 18,
        PunctuationKind::SlashEqual => 19,
        PunctuationKind::Slash => 20,
        PunctuationKind::PercentWrapping => 21,
        PunctuationKind::PercentSaturating => 22,
        PunctuationKind::PercentTrapping => 23,
        PunctuationKind::PercentEqual => 24,
        PunctuationKind::Percent => 25,
        PunctuationKind::LessLessWrapping => 26,
        PunctuationKind::LessLessSaturating => 27,
        PunctuationKind::LessLessTrapping => 28,
        PunctuationKind::LessLess => 29,
        PunctuationKind::LessEqual => 30,
        PunctuationKind::Less => 31,
        PunctuationKind::ColonColon => 32,
        PunctuationKind::Colon => 33,
        PunctuationKind::DotDotEqual => 34,
        PunctuationKind::DotDot => 35,
        PunctuationKind::Dot => 36,
        PunctuationKind::EqualEqual => 37,
        PunctuationKind::Equal => 38,
        PunctuationKind::ExclamationEqual => 39,
        PunctuationKind::Exclamation => 40,
        PunctuationKind::GreaterEqual => 41,
        PunctuationKind::Greater => 42,
        PunctuationKind::Backslash => 43,
        PunctuationKind::Dollar => 44,
        PunctuationKind::At => 45,
        PunctuationKind::AndAnd => 46,
        PunctuationKind::Ampersand => 47,
        PunctuationKind::PipePipe => 48,
        PunctuationKind::Pipe => 49,
        PunctuationKind::Apostrophe => 50,
        PunctuationKind::Caret => 51,
        PunctuationKind::Comma => 52,
        PunctuationKind::Hash => 53,
        PunctuationKind::LeftBrace => 54,
        PunctuationKind::LeftBracket => 55,
        PunctuationKind::LeftParen => 56,
        PunctuationKind::RightBrace => 57,
        PunctuationKind::RightBracket => 58,
        PunctuationKind::RightParen => 59,
        PunctuationKind::Semicolon => 60,
        PunctuationKind::Question => 61,
        PunctuationKind::Tilde => 62,
    }
}

const DECODE_TOKEN_KIND: [TokenKind; 256] = {
    let mut token_kinds_by_tag = [TokenKind::Whitespace; 256];
    token_kinds_by_tag[KIND_IDENTIFIER as usize] = TokenKind::Identifier;
    token_kinds_by_tag[KIND_STRING_LITERAL as usize] = TokenKind::StringLiteral;
    token_kinds_by_tag[KIND_WHITESPACE as usize] = TokenKind::Whitespace;
    token_kinds_by_tag[KIND_COMMENT_LINE as usize] = TokenKind::Comment(CommentKind::Line);
    token_kinds_by_tag[KIND_COMMENT_BLOCK as usize] = TokenKind::Comment(CommentKind::Block);

    const KEYWORDS: [KeywordKind; 28] = [
        KeywordKind::As,
        KeywordKind::CallingConvention,
        KeywordKind::Capability,
        KeywordKind::Contains,
        KeywordKind::Data,
        KeywordKind::Else,
        KeywordKind::False,
        KeywordKind::Foreign,
        KeywordKind::Host,
        KeywordKind::If,
        KeywordKind::Let,
        KeywordKind::Library,
        KeywordKind::Loop,
        KeywordKind::Machine,
        KeywordKind::Match,
        KeywordKind::Owns,
        KeywordKind::Platform,
        KeywordKind::Public,
        KeywordKind::Return,
        KeywordKind::SelfValue,
        KeywordKind::State,
        KeywordKind::Struct,
        KeywordKind::Target,
        KeywordKind::Transition,
        KeywordKind::True,
        KeywordKind::Use,
        KeywordKind::When,
        KeywordKind::While,
    ];
    let mut keyword_index = 0;
    while keyword_index < KEYWORDS.len() {
        token_kinds_by_tag[KEYWORD_BASE as usize + keyword_index] =
            TokenKind::Keyword(KEYWORDS[keyword_index]);
        keyword_index += 1;
    }

    const PUNCTS: [PunctuationKind; 63] = [
        PunctuationKind::PlusWrapping,
        PunctuationKind::PlusSaturating,
        PunctuationKind::PlusTrapping,
        PunctuationKind::PlusEqual,
        PunctuationKind::Plus,
        PunctuationKind::MinusWrapping,
        PunctuationKind::MinusSaturating,
        PunctuationKind::MinusTrapping,
        PunctuationKind::Arrow,
        PunctuationKind::MinusEqual,
        PunctuationKind::Minus,
        PunctuationKind::AsteriskWrapping,
        PunctuationKind::AsteriskSaturating,
        PunctuationKind::AsteriskTrapping,
        PunctuationKind::AsteriskEqual,
        PunctuationKind::Asterisk,
        PunctuationKind::SlashWrapping,
        PunctuationKind::SlashSaturating,
        PunctuationKind::SlashTrapping,
        PunctuationKind::SlashEqual,
        PunctuationKind::Slash,
        PunctuationKind::PercentWrapping,
        PunctuationKind::PercentSaturating,
        PunctuationKind::PercentTrapping,
        PunctuationKind::PercentEqual,
        PunctuationKind::Percent,
        PunctuationKind::LessLessWrapping,
        PunctuationKind::LessLessSaturating,
        PunctuationKind::LessLessTrapping,
        PunctuationKind::LessLess,
        PunctuationKind::LessEqual,
        PunctuationKind::Less,
        PunctuationKind::ColonColon,
        PunctuationKind::Colon,
        PunctuationKind::DotDotEqual,
        PunctuationKind::DotDot,
        PunctuationKind::Dot,
        PunctuationKind::EqualEqual,
        PunctuationKind::Equal,
        PunctuationKind::ExclamationEqual,
        PunctuationKind::Exclamation,
        PunctuationKind::GreaterEqual,
        PunctuationKind::Greater,
        PunctuationKind::Backslash,
        PunctuationKind::Dollar,
        PunctuationKind::At,
        PunctuationKind::AndAnd,
        PunctuationKind::Ampersand,
        PunctuationKind::PipePipe,
        PunctuationKind::Pipe,
        PunctuationKind::Apostrophe,
        PunctuationKind::Caret,
        PunctuationKind::Comma,
        PunctuationKind::Hash,
        PunctuationKind::LeftBrace,
        PunctuationKind::LeftBracket,
        PunctuationKind::LeftParen,
        PunctuationKind::RightBrace,
        PunctuationKind::RightBracket,
        PunctuationKind::RightParen,
        PunctuationKind::Semicolon,
        PunctuationKind::Question,
        PunctuationKind::Tilde,
    ];
    let mut punctuation_index = 0;
    while punctuation_index < PUNCTS.len() {
        token_kinds_by_tag[PUNCT_BASE as usize + punctuation_index] =
            TokenKind::Punctuation(PUNCTS[punctuation_index]);
        punctuation_index += 1;
    }

    const BASES: [NumericBase; 4] = [
        NumericBase::Binary,
        NumericBase::Octal,
        NumericBase::Decimal,
        NumericBase::Hexadecimal,
    ];
    let mut numeric_base_index = 0;
    while numeric_base_index < 4 {
        let mut integer_flags = 0u8;
        while integer_flags < 4 {
            token_kinds_by_tag
                [INT_BASE as usize + (numeric_base_index << 2) + integer_flags as usize] =
                TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                    base: BASES[numeric_base_index],
                    empty_digits: (integer_flags & 2) != 0,
                    has_suffix: (integer_flags & 1) != 0,
                }));
            integer_flags += 1;
        }
        numeric_base_index += 1;
    }

    let mut float_flags = 0u8;
    while float_flags < 8 {
        token_kinds_by_tag[FLOAT_BASE as usize + float_flags as usize] =
            TokenKind::NumericLiteral(NumericLiteralKind::Float(FloatLiteralKind {
                has_exponent: (float_flags & 4) != 0,
                empty_exponent: (float_flags & 2) != 0,
                has_suffix: (float_flags & 1) != 0,
            }));
        float_flags += 1;
    }

    token_kinds_by_tag
};

/// Decoded byte range for a quoted string literal token in [`CompactTokenStream`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedLiteralEntry {
    pub token_index: u32,
    pub byte_start: u32,
    pub byte_end: u32,
}

/// Reusable backing storage for [`CompactTokenStream`] to avoid repeated allocations.
#[derive(Default)]
pub struct CompactTokenScratch {
    kinds: Vec<u8>,
    starts: Vec<u32>,
    decoded_entries: Vec<DecodedLiteralEntry>,
    decoded_bytes: Vec<u8>,
}

/// Compact Structure-of-Arrays token stream (`5 bytes/token`: `1B kind + 4B start`).
///
/// `starts` has length `kinds.len() + 1`, with `starts[kinds.len()] == source.len() as u32`,
/// so token `i` covers `starts[i]..starts[i + 1]` with no 64 KiB token length cap.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompactTokenStream<'source> {
    source: &'source str,
    pub(crate) kinds: Vec<u8>,
    pub(crate) starts: Vec<u32>,
    decoded_entries: Vec<DecodedLiteralEntry>,
    decoded_bytes: Vec<u8>,
}

impl<'source> CompactTokenStream<'source> {
    /// Allocates a new compact token stream from reusable scratch buffers.
    pub fn with_scratch(
        source: &'source str,
        token_capacity: usize,
        scratch: &mut CompactTokenScratch,
    ) -> Self {
        let mut kinds = std::mem::take(&mut scratch.kinds);
        let mut starts = std::mem::take(&mut scratch.starts);
        let mut decoded_entries = std::mem::take(&mut scratch.decoded_entries);
        let mut decoded_bytes = std::mem::take(&mut scratch.decoded_bytes);
        kinds.clear();
        starts.clear();
        decoded_entries.clear();
        decoded_bytes.clear();
        kinds.reserve(token_capacity);
        starts.reserve(token_capacity + 1);
        Self {
            source,
            kinds,
            starts,
            decoded_entries,
            decoded_bytes,
        }
    }

    /// Returns backing buffers to `scratch` for reuse on the next file.
    pub fn recycle(self, scratch: &mut CompactTokenScratch) {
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
        decoded_bytes.clear();
        *scratch = CompactTokenScratch {
            kinds,
            starts,
            decoded_entries,
            decoded_bytes,
        };
    }

    #[inline(always)]
    pub(crate) fn push_raw(&mut self, kind_u8: u8, start: usize) {
        self.kinds.push(kind_u8);
        self.starts.push(start as u32);
    }

    #[inline(always)]
    pub(crate) fn push_kind(&mut self, kind: TokenKind, start: usize) {
        self.push_raw(CompactTokenKind::from_token_kind(kind).0, start);
    }

    pub(crate) fn try_push_decoded<E>(
        &mut self,
        start: usize,
        decode: impl FnOnce(&mut Vec<u8>) -> Result<Span, E>,
    ) -> Result<(), E> {
        let byte_start = self.decoded_bytes.len();
        match decode(&mut self.decoded_bytes) {
            Ok(_span) => {
                let token_index = self.kinds.len() as u32;
                let byte_end = self.decoded_bytes.len();
                self.decoded_entries.push(DecodedLiteralEntry {
                    token_index,
                    byte_start: byte_start as u32,
                    byte_end: byte_end as u32,
                });
                self.kinds.push(COMPACT_STRING_LITERAL);
                self.starts.push(start as u32);
                Ok(())
            }
            Err(error) => {
                self.decoded_bytes.truncate(byte_start);
                Err(error)
            }
        }
    }

    #[inline(always)]
    pub(crate) fn finish(&mut self) {
        self.starts.push(self.source.len() as u32);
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
    pub fn source_text(&self) -> &'source str {
        self.source
    }

    /// Raw compact 1-byte token kinds (`len() == self.len()`).
    #[inline(always)]
    pub fn kinds_raw(&self) -> &[u8] {
        &self.kinds
    }

    /// Byte start offsets (`len() == self.len() + 1`, with sentinel `source.len() as u32`).
    #[inline(always)]
    pub fn starts(&self) -> &[u32] {
        &self.starts
    }

    /// Returns the decoded [`TokenKind`] of token `token_index`.
    #[inline(always)]
    pub fn kind(&self, token_index: usize) -> TokenKind {
        CompactTokenKind(self.kinds[token_index]).to_token_kind()
    }

    /// Returns the byte [`Span`] of token `token_index`.
    #[inline(always)]
    pub fn span(&self, token_index: usize) -> Span {
        Span::new(
            self.starts[token_index] as usize,
            self.starts[token_index + 1] as usize,
        )
    }

    /// Returns the exact source spelling of token `token_index`.
    #[inline(always)]
    pub fn spelling(&self, token_index: usize) -> &'source str {
        let byte_start = self.starts[token_index] as usize;
        let byte_end = self.starts[token_index + 1] as usize;
        &self.source[byte_start..byte_end]
    }

    /// Returns the decoded bytes of a quoted string literal token, or `None` for other tokens.
    #[inline]
    pub fn literal_bytes(&self, token_index: usize) -> Option<&[u8]> {
        if self.kinds.get(token_index) != Some(&COMPACT_STRING_LITERAL)
            || self.decoded_entries.is_empty()
        {
            return None;
        }
        let decoded_entry_index = self
            .decoded_entries
            .binary_search_by_key(&(token_index as u32), |entry| entry.token_index)
            .ok()?;
        let entry = self.decoded_entries[decoded_entry_index];
        Some(&self.decoded_bytes[entry.byte_start as usize..entry.byte_end as usize])
    }

    /// Iterates `(TokenKind, Span)` for every token in source order.
    #[inline]
    pub fn iter(&self) -> impl ExactSizeIterator<Item = (TokenKind, Span)> + '_ {
        self.kinds
            .iter()
            .zip(self.starts.windows(2))
            .map(|(&kind, window)| {
                (
                    CompactTokenKind(kind).to_token_kind(),
                    Span::new(window[0] as usize, window[1] as usize),
                )
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_token_kind_round_trips_all_variants() {
        let mut all = vec![
            TokenKind::Identifier,
            TokenKind::StringLiteral,
            TokenKind::Whitespace,
            TokenKind::Comment(CommentKind::Line),
            TokenKind::Comment(CommentKind::Block),
        ];
        for kw in [
            KeywordKind::As,
            KeywordKind::CallingConvention,
            KeywordKind::Capability,
            KeywordKind::Contains,
            KeywordKind::Data,
            KeywordKind::Else,
            KeywordKind::False,
            KeywordKind::Foreign,
            KeywordKind::Host,
            KeywordKind::If,
            KeywordKind::Let,
            KeywordKind::Library,
            KeywordKind::Loop,
            KeywordKind::Machine,
            KeywordKind::Match,
            KeywordKind::Owns,
            KeywordKind::Platform,
            KeywordKind::Public,
            KeywordKind::Return,
            KeywordKind::SelfValue,
            KeywordKind::State,
            KeywordKind::Struct,
            KeywordKind::Target,
            KeywordKind::Transition,
            KeywordKind::True,
            KeywordKind::Use,
            KeywordKind::When,
            KeywordKind::While,
        ] {
            all.push(TokenKind::Keyword(kw));
        }
        for p in [
            PunctuationKind::PlusWrapping,
            PunctuationKind::PlusSaturating,
            PunctuationKind::PlusTrapping,
            PunctuationKind::PlusEqual,
            PunctuationKind::Plus,
            PunctuationKind::MinusWrapping,
            PunctuationKind::MinusSaturating,
            PunctuationKind::MinusTrapping,
            PunctuationKind::Arrow,
            PunctuationKind::MinusEqual,
            PunctuationKind::Minus,
            PunctuationKind::AsteriskWrapping,
            PunctuationKind::AsteriskSaturating,
            PunctuationKind::AsteriskTrapping,
            PunctuationKind::AsteriskEqual,
            PunctuationKind::Asterisk,
            PunctuationKind::SlashWrapping,
            PunctuationKind::SlashSaturating,
            PunctuationKind::SlashTrapping,
            PunctuationKind::SlashEqual,
            PunctuationKind::Slash,
            PunctuationKind::PercentWrapping,
            PunctuationKind::PercentSaturating,
            PunctuationKind::PercentTrapping,
            PunctuationKind::PercentEqual,
            PunctuationKind::Percent,
            PunctuationKind::LessLessWrapping,
            PunctuationKind::LessLessSaturating,
            PunctuationKind::LessLessTrapping,
            PunctuationKind::LessLess,
            PunctuationKind::LessEqual,
            PunctuationKind::Less,
            PunctuationKind::ColonColon,
            PunctuationKind::Colon,
            PunctuationKind::DotDotEqual,
            PunctuationKind::DotDot,
            PunctuationKind::Dot,
            PunctuationKind::EqualEqual,
            PunctuationKind::Equal,
            PunctuationKind::ExclamationEqual,
            PunctuationKind::Exclamation,
            PunctuationKind::GreaterEqual,
            PunctuationKind::Greater,
            PunctuationKind::Backslash,
            PunctuationKind::Dollar,
            PunctuationKind::At,
            PunctuationKind::AndAnd,
            PunctuationKind::Ampersand,
            PunctuationKind::PipePipe,
            PunctuationKind::Pipe,
            PunctuationKind::Apostrophe,
            PunctuationKind::Caret,
            PunctuationKind::Comma,
            PunctuationKind::Hash,
            PunctuationKind::LeftBrace,
            PunctuationKind::LeftBracket,
            PunctuationKind::LeftParen,
            PunctuationKind::RightBrace,
            PunctuationKind::RightBracket,
            PunctuationKind::RightParen,
            PunctuationKind::Semicolon,
            PunctuationKind::Question,
            PunctuationKind::Tilde,
        ] {
            all.push(TokenKind::Punctuation(p));
        }
        for base in [
            NumericBase::Binary,
            NumericBase::Octal,
            NumericBase::Decimal,
            NumericBase::Hexadecimal,
        ] {
            for empty_digits in [false, true] {
                for has_suffix in [false, true] {
                    all.push(TokenKind::NumericLiteral(NumericLiteralKind::Integer(
                        IntegerLiteralKind {
                            base,
                            empty_digits,
                            has_suffix,
                        },
                    )));
                }
            }
        }
        for has_exponent in [false, true] {
            for empty_exponent in [false, true] {
                for has_suffix in [false, true] {
                    all.push(TokenKind::NumericLiteral(NumericLiteralKind::Float(
                        FloatLiteralKind {
                            has_exponent,
                            empty_exponent,
                            has_suffix,
                        },
                    )));
                }
            }
        }

        let mut seen = [false; 256];
        for kind in all {
            let encoded = CompactTokenKind::from_token_kind(kind);
            assert!(
                !seen[encoded.0 as usize],
                "duplicate compact code {} for {kind:?}",
                encoded.0
            );
            seen[encoded.0 as usize] = true;
            assert_eq!(encoded.to_token_kind(), kind);
            assert_eq!(
                encoded.is_trivia(),
                matches!(kind, TokenKind::Whitespace | TokenKind::Comment(_))
            );
            assert_eq!(encoded.is_keyword(), matches!(kind, TokenKind::Keyword(_)));
            assert_eq!(
                encoded.is_punctuation(),
                matches!(kind, TokenKind::Punctuation(_))
            );
            assert_eq!(
                encoded.is_numeric(),
                matches!(kind, TokenKind::NumericLiteral(_))
            );
        }
    }

    #[test]
    fn compact_stream_iter_and_literal_bytes_handle_empty_and_oob() {
        let mut scratch = CompactTokenScratch::default();
        let source = "let s = \"hi\";";
        let mut stream = CompactTokenStream::with_scratch(source, 8, &mut scratch);
        stream.push_kind(TokenKind::Keyword(KeywordKind::Let), 0);
        stream.push_kind(TokenKind::Whitespace, 3);
        stream
            .try_push_decoded(8, |decoded_bytes| {
                decoded_bytes.extend_from_slice(b"hi");
                Ok::<Span, ()>(Span::new(8, 12))
            })
            .unwrap();
        stream.push_kind(TokenKind::Punctuation(PunctuationKind::Semicolon), 12);
        stream.finish();

        let collected: Vec<_> = stream.iter().collect();
        assert_eq!(collected.len(), 4);
        assert_eq!(
            collected[0],
            (TokenKind::Keyword(KeywordKind::Let), Span::new(0, 3))
        );
        assert_eq!(collected[2], (TokenKind::StringLiteral, Span::new(8, 12)));
        assert_eq!(
            collected[3],
            (
                TokenKind::Punctuation(PunctuationKind::Semicolon),
                Span::new(12, 13)
            )
        );
        assert_eq!(stream.literal_bytes(2), Some(&b"hi"[..]));
        assert_eq!(stream.literal_bytes(0), None);
        assert_eq!(stream.literal_bytes(99), None);
    }
}
