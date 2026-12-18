// Lossless 1-byte compact token kind codec (`0..120`) and compile-time 256-entry decode
// table shared by the lexer and parser.

use crate::{
    CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind,
};

/// Lossless 1-byte representation of [`TokenKind`] (`120` distinct values in `0..120`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct CompactTokenKind(pub u8);

impl CompactTokenKind {
    pub const IDENTIFIER: u8 = 0;
    pub const STRING_LITERAL: u8 = 1;
    pub const WHITESPACE: u8 = 2;
    pub const COMMENT_LINE: u8 = 3;
    pub const COMMENT_BLOCK: u8 = 4;

    /// Keywords occupy `5..33` (`28` variants).
    pub const KEYWORD_BASE: u8 = 5;
    /// Punctuation occupies `33..96` (`63` variants).
    pub const PUNCT_BASE: u8 = 33;
    /// Integer literals occupy `96..112` (`4` bases * `2` empty_digits * `2` has_suffix = `16`).
    pub const INT_BASE: u8 = 96;
    /// Float literals occupy `112..120` (`2` has_exponent * `2` empty_exponent * `2` has_suffix = `8`).
    pub const FLOAT_BASE: u8 = 112;
    const FLOAT_COUNT: u8 = 8;
    const COUNT: u8 = Self::FLOAT_BASE + Self::FLOAT_COUNT;

    pub const KEYWORD_SELF_VALUE: u8 = Self::encode_keyword(KeywordKind::SelfValue);

    /// Losslessly encodes any [`TokenKind`] into a single byte.
    #[inline(always)]
    pub const fn from_token_kind(kind: TokenKind) -> Self {
        let code = match kind {
            TokenKind::Identifier => Self::IDENTIFIER,
            TokenKind::StringLiteral => Self::STRING_LITERAL,
            TokenKind::Whitespace => Self::WHITESPACE,
            TokenKind::Comment(CommentKind::Line) => Self::COMMENT_LINE,
            TokenKind::Comment(CommentKind::Block) => Self::COMMENT_BLOCK,
            TokenKind::Keyword(keyword) => Self::encode_keyword(keyword),
            TokenKind::Punctuation(punctuation) => Self::encode_punctuation(punctuation),
            TokenKind::NumericLiteral(NumericLiteralKind::Integer(integer_kind)) => {
                let base_code = match integer_kind.base {
                    NumericBase::Binary => 0,
                    NumericBase::Octal => 1,
                    NumericBase::Decimal => 2,
                    NumericBase::Hexadecimal => 3,
                };
                let flags =
                    ((integer_kind.empty_digits as u8) << 1) | (integer_kind.has_suffix as u8);
                Self::INT_BASE + (base_code << 2) + flags
            }
            TokenKind::NumericLiteral(NumericLiteralKind::Float(float_kind)) => {
                let flags = ((float_kind.has_exponent as u8) << 2)
                    | ((float_kind.empty_exponent as u8) << 1)
                    | (float_kind.has_suffix as u8);
                Self::FLOAT_BASE + flags
            }
        };
        Self(code)
    }

    /// Decodes back to the exact [`TokenKind`] in O(1) via a 256-entry lookup table.
    #[inline(always)]
    pub const fn to_token_kind(self) -> TokenKind {
        DECODE_TOKEN_KIND[self.0 as usize]
    }

    /// Encodes a keyword into its compact 1-byte code.
    #[inline(always)]
    pub const fn encode_keyword(keyword: KeywordKind) -> u8 {
        Self::KEYWORD_BASE + encode_keyword_offset(keyword)
    }

    /// Encodes punctuation into its compact 1-byte code.
    #[inline(always)]
    pub const fn encode_punctuation(punctuation: PunctuationKind) -> u8 {
        Self::PUNCT_BASE + encode_punctuation_offset(punctuation)
    }

    /// Decodes punctuation directly without going through [`TokenKind`].
    #[inline(always)]
    pub const fn decode_punctuation(self) -> Option<PunctuationKind> {
        if self.0 >= Self::PUNCT_BASE && self.0 < Self::INT_BASE {
            Some(PUNCTS[(self.0 - Self::PUNCT_BASE) as usize])
        } else {
            None
        }
    }

    /// Decodes integer literal metadata directly without going through [`TokenKind`].
    #[inline(always)]
    pub const fn decode_integer_literal_kind(self) -> Option<IntegerLiteralKind> {
        if self.is_integer() {
            let literal_flags = self.0 - Self::INT_BASE;
            Some(IntegerLiteralKind {
                base: BASES[(literal_flags >> 2) as usize],
                empty_digits: (literal_flags & 2) != 0,
                has_suffix: (literal_flags & 1) != 0,
            })
        } else {
            None
        }
    }

    /// Decodes float literal metadata directly without going through [`TokenKind`].
    #[inline(always)]
    pub const fn decode_float_literal_kind(self) -> Option<FloatLiteralKind> {
        if self.is_float() {
            let literal_flags = self.0 - Self::FLOAT_BASE;
            Some(FloatLiteralKind {
                has_exponent: (literal_flags & 4) != 0,
                empty_exponent: (literal_flags & 2) != 0,
                has_suffix: (literal_flags & 1) != 0,
            })
        } else {
            None
        }
    }

    /// Returns `true` for whitespace and line/block comment tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_trivia(self) -> bool {
        self.0 >= Self::WHITESPACE && self.0 <= Self::COMMENT_BLOCK
    }

    /// Returns `true` for keyword tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_keyword(self) -> bool {
        self.0 >= Self::KEYWORD_BASE && self.0 < Self::PUNCT_BASE
    }

    /// Returns `true` for punctuation tokens in O(1) without decoding.
    #[inline(always)]
    #[cfg(test)]
    pub const fn is_punctuation(self) -> bool {
        self.0 >= Self::PUNCT_BASE && self.0 < Self::INT_BASE
    }

    /// Returns `true` for integer or floating-point literal tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_numeric(self) -> bool {
        self.0 >= Self::INT_BASE && self.0 < Self::COUNT
    }

    /// Returns `true` for integer literal tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_integer(self) -> bool {
        self.0 >= Self::INT_BASE && self.0 < Self::FLOAT_BASE
    }

    /// Returns `true` for floating-point literal tokens in O(1) without decoding.
    #[inline(always)]
    pub const fn is_float(self) -> bool {
        self.0 >= Self::FLOAT_BASE && self.0 < Self::COUNT
    }

    /// Returns `true` for identifiers and keywords in O(1) without decoding.
    #[inline(always)]
    pub const fn is_identifier_or_keyword(self) -> bool {
        self.0 == Self::IDENTIFIER || self.is_keyword()
    }

    /// Returns `true` for identifiers and non-`self` keywords accepted as parser names.
    // `self` is excluded because it always names the receiver value rather than a contextual identifier.
    #[inline(always)]
    pub const fn is_identifier_for_parser(self) -> bool {
        self.0 == Self::IDENTIFIER || (self.is_keyword() && self.0 != Self::KEYWORD_SELF_VALUE)
    }
}

// @Volatile: keep offsets in sync with `KeywordKind` in `keywords.rs` and `KEYWORDS` below.
const fn encode_keyword_offset(keyword: KeywordKind) -> u8 {
    match keyword {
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

// @Volatile: keep offsets in sync with `PunctuationKind` in `punctuation.rs` and `PUNCTS` below.
const fn encode_punctuation_offset(punctuation: PunctuationKind) -> u8 {
    match punctuation {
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

const BASES: [NumericBase; 4] = [
    NumericBase::Binary,
    NumericBase::Octal,
    NumericBase::Decimal,
    NumericBase::Hexadecimal,
];

// Full 256-entry table padded with `TokenKind::Whitespace` for unused codes `120..=255`
// so `to_token_kind` indexes directly by `u8` with no runtime bounds check.
const DECODE_TOKEN_KIND: [TokenKind; 256] = {
    let mut token_kinds_by_tag = [TokenKind::Whitespace; 256];
    token_kinds_by_tag[CompactTokenKind::IDENTIFIER as usize] = TokenKind::Identifier;
    token_kinds_by_tag[CompactTokenKind::STRING_LITERAL as usize] = TokenKind::StringLiteral;
    token_kinds_by_tag[CompactTokenKind::WHITESPACE as usize] = TokenKind::Whitespace;
    token_kinds_by_tag[CompactTokenKind::COMMENT_LINE as usize] =
        TokenKind::Comment(CommentKind::Line);
    token_kinds_by_tag[CompactTokenKind::COMMENT_BLOCK as usize] =
        TokenKind::Comment(CommentKind::Block);

    let mut keyword_index = 0;
    while keyword_index < KEYWORDS.len() {
        token_kinds_by_tag[CompactTokenKind::KEYWORD_BASE as usize + keyword_index] =
            TokenKind::Keyword(KEYWORDS[keyword_index]);
        keyword_index += 1;
    }

    let mut punctuation_index = 0;
    while punctuation_index < PUNCTS.len() {
        token_kinds_by_tag[CompactTokenKind::PUNCT_BASE as usize + punctuation_index] =
            TokenKind::Punctuation(PUNCTS[punctuation_index]);
        punctuation_index += 1;
    }

    // Build the full lookup from the same metadata used by the parser's
    // direct decoders. This loop runs at compile time.
    let mut code = CompactTokenKind::INT_BASE;
    while code < CompactTokenKind::COUNT {
        let compact = CompactTokenKind(code);
        let literal = if let Some(integer) = compact.decode_integer_literal_kind() {
            NumericLiteralKind::Integer(integer)
        } else {
            NumericLiteralKind::Float(compact.decode_float_literal_kind().unwrap())
        };
        token_kinds_by_tag[code as usize] = TokenKind::NumericLiteral(literal);
        code += 1;
    }

    token_kinds_by_tag
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_token_kind_round_trips_and_matches_predicates_for_all_variants() {
        let mut next_code = 0u8;
        let mut check_kind = |kind| {
            let encoded = CompactTokenKind::from_token_kind(kind);
            assert_eq!(encoded.0, next_code, "unexpected compact code for {kind:?}");
            next_code += 1;
            assert_eq!(encoded.to_token_kind(), kind);
            assert_eq!(encoded.is_trivia(), kind.is_trivia());
            assert_eq!(encoded.is_keyword(), kind.keyword().is_some());
            assert_eq!(encoded.is_punctuation(), kind.punctuation().is_some());
            assert_eq!(
                encoded.is_numeric(),
                matches!(kind, TokenKind::NumericLiteral(_))
            );
            assert_eq!(encoded.is_integer(), kind.integer_literal_kind().is_some());
            assert_eq!(encoded.is_float(), kind.float_literal_kind().is_some());
            assert_eq!(
                encoded.is_identifier_or_keyword(),
                matches!(kind, TokenKind::Identifier | TokenKind::Keyword(_))
            );
            assert_eq!(
                encoded.is_identifier_for_parser(),
                matches!(
                    kind,
                    TokenKind::Identifier | TokenKind::Keyword(_)
                        if !matches!(kind, TokenKind::Keyword(KeywordKind::SelfValue))
                )
            );
            assert_eq!(encoded.decode_punctuation(), kind.punctuation());
            assert_eq!(
                encoded.decode_integer_literal_kind(),
                kind.integer_literal_kind()
            );
            assert_eq!(
                encoded.decode_float_literal_kind(),
                kind.float_literal_kind()
            );
            if let TokenKind::Keyword(keyword) = kind {
                assert_eq!(CompactTokenKind::encode_keyword(keyword), encoded.0);
            }
            if let TokenKind::Punctuation(punctuation) = kind {
                assert_eq!(CompactTokenKind::encode_punctuation(punctuation), encoded.0);
            }
        };

        check_kind(TokenKind::Identifier);
        check_kind(TokenKind::StringLiteral);
        check_kind(TokenKind::Whitespace);
        check_kind(TokenKind::Comment(CommentKind::Line));
        check_kind(TokenKind::Comment(CommentKind::Block));
        for keyword in KEYWORDS {
            check_kind(TokenKind::Keyword(keyword));
        }
        for punctuation in PUNCTS {
            check_kind(TokenKind::Punctuation(punctuation));
        }
        for base in BASES {
            for empty_digits in [false, true] {
                for has_suffix in [false, true] {
                    check_kind(TokenKind::NumericLiteral(NumericLiteralKind::Integer(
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
                    check_kind(TokenKind::NumericLiteral(NumericLiteralKind::Float(
                        FloatLiteralKind {
                            has_exponent,
                            empty_exponent,
                            has_suffix,
                        },
                    )));
                }
            }
        }
        assert_eq!(next_code, CompactTokenKind::COUNT);
        assert_eq!(next_code, 120);
        for code in next_code..=u8::MAX {
            let unused = CompactTokenKind(code);
            assert!(!unused.is_numeric());
            assert!(!unused.is_integer());
            assert!(!unused.is_float());
            assert_eq!(unused.decode_integer_literal_kind(), None);
            assert_eq!(unused.decode_float_literal_kind(), None);
        }
    }
}
