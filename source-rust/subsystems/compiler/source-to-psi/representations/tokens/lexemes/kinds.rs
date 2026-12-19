// Decoded `TokenKind` taxonomy and numeric/comment sub-kinds used by parser views and
// diagnostics; multi-character punctuation ordering lives in `punctuation.rs`.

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
            Self::Identifier
            | Self::NumericLiteral(_)
            | Self::StringLiteral
            | Self::Punctuation(_)
            | Self::Whitespace
            | Self::Comment(_) => None,
        }
    }

    #[inline]
    pub const fn punctuation(self) -> Option<PunctuationKind> {
        match self {
            Self::Punctuation(punctuation) => Some(punctuation),
            Self::Identifier
            | Self::NumericLiteral(_)
            | Self::StringLiteral
            | Self::Keyword(_)
            | Self::Whitespace
            | Self::Comment(_) => None,
        }
    }

    #[inline]
    pub const fn integer_literal_kind(self) -> Option<IntegerLiteralKind> {
        match self {
            Self::NumericLiteral(NumericLiteralKind::Integer(integer_kind)) => Some(integer_kind),
            Self::Identifier
            | Self::NumericLiteral(NumericLiteralKind::Float(_))
            | Self::StringLiteral
            | Self::Keyword(_)
            | Self::Punctuation(_)
            | Self::Whitespace
            | Self::Comment(_) => None,
        }
    }

    #[inline]
    pub const fn float_literal_kind(self) -> Option<FloatLiteralKind> {
        match self {
            Self::NumericLiteral(NumericLiteralKind::Float(float_kind)) => Some(float_kind),
            Self::Identifier
            | Self::NumericLiteral(NumericLiteralKind::Integer(_))
            | Self::StringLiteral
            | Self::Keyword(_)
            | Self::Punctuation(_)
            | Self::Whitespace
            | Self::Comment(_) => None,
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
    pub empty_digits: bool, // True for malformed prefix-only literals like `0x` kept as one token for diagnostics.
    pub has_suffix: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct FloatLiteralKind {
    pub has_exponent: bool,
    pub empty_exponent: bool, // True for malformed trailing-exponent literals like `1.0e` kept as one token for diagnostics.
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
