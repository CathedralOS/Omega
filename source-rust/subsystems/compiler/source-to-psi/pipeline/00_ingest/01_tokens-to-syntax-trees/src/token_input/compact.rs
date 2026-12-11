//! Lossless 1-byte compact token kind codec matching `source-lexer`'s `CompactTokenKind`.
//!
//! `source-parser` cannot depend on `source-lexer` (enforced by pipeline boundary rules),
//! so this module mirrors the exact 1-byte encoding (`0..120`) and verifies 1:1 agreement
//! against `source_lexer::CompactTokenKind` in unit tests.

use tokens::{
    CommentKind, FloatLiteralKind, IntegerLiteralKind, KeywordKind, NumericBase,
    NumericLiteralKind, PunctuationKind, TokenKind,
};

pub(crate) const KIND_IDENTIFIER: u8 = 0;
pub(crate) const KIND_STRING_LITERAL: u8 = 1;
pub(crate) const KIND_WHITESPACE: u8 = 2;
pub(crate) const KIND_COMMENT_LINE: u8 = 3;
pub(crate) const KIND_COMMENT_BLOCK: u8 = 4;

// Keywords: 5..33 (28 variants)
pub(crate) const KEYWORD_BASE: u8 = 5;
// Punctuation: 33..96 (63 variants)
pub(crate) const PUNCT_BASE: u8 = 33;
// Integer literals: 96..112 (4 bases * 2 empty_digits * 2 has_suffix = 16 variants)
pub(crate) const INT_BASE: u8 = 96;
// Float literals: 112..120 (2 has_exponent * 2 empty_exponent * 2 has_suffix = 8 variants)
pub(crate) const FLOAT_BASE: u8 = 112;

pub(crate) const KEYWORD_SELF_VALUE_CODE: u8 =
    KEYWORD_BASE + encode_keyword(KeywordKind::SelfValue);

#[inline(always)]
pub(crate) const fn is_trivia_code(code: u8) -> bool {
    code >= KIND_WHITESPACE && code <= KIND_COMMENT_BLOCK
}

#[inline(always)]
pub(crate) const fn is_identifier_or_keyword_code(code: u8) -> bool {
    code == KIND_IDENTIFIER || (code >= KEYWORD_BASE && code < PUNCT_BASE)
}

#[inline(always)]
pub(crate) const fn is_identifier_for_parser_code(code: u8) -> bool {
    code == KIND_IDENTIFIER
        || (code >= KEYWORD_BASE && code < PUNCT_BASE && code != KEYWORD_SELF_VALUE_CODE)
}

#[inline(always)]
pub(crate) const fn is_integer_code(code: u8) -> bool {
    code >= INT_BASE && code < FLOAT_BASE
}

#[inline(always)]
pub(crate) const fn is_float_code(code: u8) -> bool {
    code >= FLOAT_BASE && code < FLOAT_BASE + 8
}

#[inline(always)]
pub(crate) const fn encode_keyword_code(keyword: KeywordKind) -> u8 {
    KEYWORD_BASE + encode_keyword(keyword)
}

#[inline(always)]
pub(crate) const fn encode_punctuation_code(punctuation: PunctuationKind) -> u8 {
    PUNCT_BASE + encode_punctuation(punctuation)
}

#[inline(always)]
pub(crate) const fn decode_token_kind(code: u8) -> TokenKind {
    DECODE_TOKEN_KIND[code as usize]
}

#[inline(always)]
pub(crate) const fn decode_punctuation(code: u8) -> Option<PunctuationKind> {
    if code >= PUNCT_BASE && code < INT_BASE {
        Some(PUNCTS[(code - PUNCT_BASE) as usize])
    } else {
        None
    }
}

#[inline(always)]
pub(crate) const fn decode_integer_literal_kind(code: u8) -> Option<IntegerLiteralKind> {
    if code >= INT_BASE && code < FLOAT_BASE {
        let literal_flags = code - INT_BASE;
        Some(IntegerLiteralKind {
            base: BASES[(literal_flags >> 2) as usize],
            empty_digits: (literal_flags & 2) != 0,
            has_suffix: (literal_flags & 1) != 0,
        })
    } else {
        None
    }
}

#[inline(always)]
pub(crate) const fn decode_float_literal_kind(code: u8) -> Option<FloatLiteralKind> {
    if code >= FLOAT_BASE && code < FLOAT_BASE + 8 {
        let literal_flags = code - FLOAT_BASE;
        Some(FloatLiteralKind {
            has_exponent: (literal_flags & 4) != 0,
            empty_exponent: (literal_flags & 2) != 0,
            has_suffix: (literal_flags & 1) != 0,
        })
    } else {
        None
    }
}

const fn encode_keyword(keyword: KeywordKind) -> u8 {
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

const fn encode_punctuation(punctuation: PunctuationKind) -> u8 {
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

const DECODE_TOKEN_KIND: [TokenKind; 256] = {
    let mut token_kinds_by_tag = [TokenKind::Whitespace; 256];
    token_kinds_by_tag[KIND_IDENTIFIER as usize] = TokenKind::Identifier;
    token_kinds_by_tag[KIND_STRING_LITERAL as usize] = TokenKind::StringLiteral;
    token_kinds_by_tag[KIND_WHITESPACE as usize] = TokenKind::Whitespace;
    token_kinds_by_tag[KIND_COMMENT_LINE as usize] = TokenKind::Comment(CommentKind::Line);
    token_kinds_by_tag[KIND_COMMENT_BLOCK as usize] = TokenKind::Comment(CommentKind::Block);

    let mut keyword_index = 0;
    while keyword_index < KEYWORDS.len() {
        token_kinds_by_tag[KEYWORD_BASE as usize + keyword_index] =
            TokenKind::Keyword(KEYWORDS[keyword_index]);
        keyword_index += 1;
    }

    let mut punctuation_index = 0;
    while punctuation_index < PUNCTS.len() {
        token_kinds_by_tag[PUNCT_BASE as usize + punctuation_index] =
            TokenKind::Punctuation(PUNCTS[punctuation_index]);
        punctuation_index += 1;
    }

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
