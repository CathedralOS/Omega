// Materialized `Token` value view (`TokenKind` + byte `Span`) returned by `TokenStream`
// accessors and iterators.

use crate::{FloatLiteralKind, IntegerLiteralKind, KeywordKind, PunctuationKind, Span, TokenKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span, // Half-open byte range into the owning `TokenStream`'s source text.
}

impl Token {
    #[inline]
    pub const fn is_string_literal(&self) -> bool {
        self.kind.is_string_literal()
    }

    #[inline]
    pub const fn keyword(&self) -> Option<KeywordKind> {
        self.kind.keyword()
    }

    #[inline]
    pub const fn punctuation(&self) -> Option<PunctuationKind> {
        self.kind.punctuation()
    }

    #[inline]
    pub const fn integer_literal_kind(&self) -> Option<IntegerLiteralKind> {
        self.kind.integer_literal_kind()
    }

    #[inline]
    pub const fn float_literal_kind(&self) -> Option<FloatLiteralKind> {
        self.kind.float_literal_kind()
    }

    #[inline]
    pub const fn is_trivia(&self) -> bool {
        self.kind.is_trivia()
    }
}
