/*
We classify lexical tokens into identifiers, numeric literals, string literals,
keywords (`KeywordKind`), punctuation (`PunctuationKind`), whitespace, and
comments (`CommentKind`), ordering multi-character punctuation lexemes before
their prefixes for deterministic longest-match lexing.
*/

pub use super::keywords::KeywordKind;
pub use super::punctuation::PunctuationKind;
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TokenKind {
    Identifier,
    NumericLiteral(NumericLiteralKind),
    StringLiteral,
    Keyword(KeywordKind),
    Punctuation(PunctuationKind),
    Whitespace,
    Comment(CommentKind),
}

impl TokenKind {
    #[inline]
    pub const fn is_trivia(self) -> bool {
        matches!(self, Self::Whitespace | Self::Comment(_))
    }

    #[inline]
    pub const fn is_string_literal(self) -> bool {
        matches!(self, Self::StringLiteral)
    }

    #[inline]
    pub const fn keyword(self) -> Option<KeywordKind> {
        match self {
            Self::Keyword(keyword) => Some(keyword),
            _ => None,
        }
    }

    #[inline]
    pub const fn punctuation(self) -> Option<PunctuationKind> {
        match self {
            Self::Punctuation(punctuation) => Some(punctuation),
            _ => None,
        }
    }

    #[inline]
    pub const fn integer_literal_kind(self) -> Option<IntegerLiteralKind> {
        match self {
            Self::NumericLiteral(NumericLiteralKind::Integer(integer_kind)) => Some(integer_kind),
            _ => None,
        }
    }

    #[inline]
    pub const fn float_literal_kind(self) -> Option<FloatLiteralKind> {
        match self {
            Self::NumericLiteral(NumericLiteralKind::Float(float_kind)) => Some(float_kind),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommentKind {
    Line,
    Block,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NumericLiteralKind {
    Integer(IntegerLiteralKind),
    Float(FloatLiteralKind),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct IntegerLiteralKind {
    pub base: NumericBase,
    pub empty_digits: bool,
    pub has_suffix: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FloatLiteralKind {
    pub has_exponent: bool,
    pub empty_exponent: bool,
    pub has_suffix: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum NumericBase {
    Binary,
    Octal,
    #[default]
    Decimal,
    Hexadecimal,
}
