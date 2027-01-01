// Lossless 1-byte compact token kind codec (`0..120`) and compile-time decode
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
    pub const PUNCT_BASE: u8 = Self::KEYWORD_BASE + KeywordKind::IN_CODE_ORDER.len() as u8;
    /// Integer literals occupy `96..112` (`4` bases * `2` empty_digits * `2` has_suffix = `16`).
    pub const INT_BASE: u8 = Self::PUNCT_BASE + PunctuationKind::IN_CODE_ORDER.len() as u8;
    /// Float literals occupy `112..120` (`2` has_exponent * `2` empty_exponent * `2` has_suffix = `8`).
    pub const FLOAT_BASE: u8 = Self::INT_BASE + BASES.len() as u8 * 4;
    const FLOAT_COUNT: u8 = 8;
    pub(crate) const COUNT: u8 = Self::FLOAT_BASE + Self::FLOAT_COUNT;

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

    /// Decode an untrusted byte without assigning a meaning to reserved codes.
    #[inline]
    pub fn try_to_token_kind(self) -> Option<TokenKind> {
        DECODE_TOKEN_KIND.get(self.0 as usize).copied()
    }

    /// Decode a known token code. Panics on a reserved code.
    #[inline(always)]
    pub const fn to_token_kind(self) -> TokenKind {
        DECODE_TOKEN_KIND[self.0 as usize]
    }

    /// Encodes a keyword into its compact 1-byte code.
    #[inline(always)]
    pub const fn encode_keyword(keyword: KeywordKind) -> u8 {
        Self::KEYWORD_BASE + keyword as u8
    }

    /// Encodes punctuation into its compact 1-byte code.
    #[inline(always)]
    pub const fn encode_punctuation(punctuation: PunctuationKind) -> u8 {
        Self::PUNCT_BASE + punctuation as u8
    }

    /// Decodes punctuation directly without going through [`TokenKind`].
    #[inline(always)]
    pub const fn decode_punctuation(self) -> Option<PunctuationKind> {
        if self.0 >= Self::PUNCT_BASE && self.0 < Self::INT_BASE {
            Some(PunctuationKind::IN_CODE_ORDER[(self.0 - Self::PUNCT_BASE) as usize])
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

const BASES: [NumericBase; 4] = [
    NumericBase::Binary,
    NumericBase::Octal,
    NumericBase::Decimal,
    NumericBase::Hexadecimal,
];

// Only live codes have an entry. Padding the table with whitespace made
// unused codes look like trivia to consumers of the decoded token.
const DECODE_TOKEN_KIND: [TokenKind; CompactTokenKind::COUNT as usize] = {
    let mut token_kinds_by_tag = [TokenKind::Whitespace; CompactTokenKind::COUNT as usize];
    token_kinds_by_tag[CompactTokenKind::IDENTIFIER as usize] = TokenKind::Identifier;
    token_kinds_by_tag[CompactTokenKind::STRING_LITERAL as usize] = TokenKind::StringLiteral;
    token_kinds_by_tag[CompactTokenKind::WHITESPACE as usize] = TokenKind::Whitespace;
    token_kinds_by_tag[CompactTokenKind::COMMENT_LINE as usize] =
        TokenKind::Comment(CommentKind::Line);
    token_kinds_by_tag[CompactTokenKind::COMMENT_BLOCK as usize] =
        TokenKind::Comment(CommentKind::Block);

    let mut keyword_index = 0;
    while keyword_index < KeywordKind::IN_CODE_ORDER.len() {
        token_kinds_by_tag[CompactTokenKind::KEYWORD_BASE as usize + keyword_index] =
            TokenKind::Keyword(KeywordKind::IN_CODE_ORDER[keyword_index]);
        keyword_index += 1;
    }

    let mut punctuation_index = 0;
    while punctuation_index < PunctuationKind::IN_CODE_ORDER.len() {
        token_kinds_by_tag[CompactTokenKind::PUNCT_BASE as usize + punctuation_index] =
            TokenKind::Punctuation(PunctuationKind::IN_CODE_ORDER[punctuation_index]);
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
            assert_eq!(encoded.try_to_token_kind(), Some(kind));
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
        for &keyword in KeywordKind::IN_CODE_ORDER {
            check_kind(TokenKind::Keyword(keyword));
        }
        for &punctuation in PunctuationKind::IN_CODE_ORDER {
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
            assert_eq!(unused.try_to_token_kind(), None);
            assert!(!unused.is_trivia());
            assert!(!unused.is_keyword());
            assert!(!unused.is_punctuation());
            assert!(!unused.is_numeric());
            assert!(!unused.is_integer());
            assert!(!unused.is_float());
            assert_eq!(unused.decode_integer_literal_kind(), None);
            assert_eq!(unused.decode_float_literal_kind(), None);
        }
    }
}
