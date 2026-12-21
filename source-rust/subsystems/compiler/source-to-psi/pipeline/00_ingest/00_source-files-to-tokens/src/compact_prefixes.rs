//! Stage 00 byte and prefix lookups for the compact scanner and bitmask cursor.
//! The token vocabulary supplies the spellings. Only the scanner decides which
//! punctuation can be consumed without consulting a third byte or a comment.

use tokens::{
    CompactTokenKind, IntegerLiteralKind, KeywordKind, NumericBase, NumericLiteralKind,
    PunctuationKind, TokenKind,
};

pub(super) const FAST_TOKEN_KIND: [TokenKind; 256] = {
    let mut table = [TokenKind::Whitespace; 256];
    let mut index = 0;
    while index < table.len() {
        let byte = index as u8;
        if byte.is_ascii_alphabetic() || byte == b'_' {
            table[index] = TokenKind::Identifier;
        } else if byte.is_ascii_digit() {
            table[index] =
                TokenKind::NumericLiteral(NumericLiteralKind::Integer(IntegerLiteralKind {
                    base: NumericBase::Decimal,
                    empty_digits: false,
                    has_suffix: false,
                }));
        }
        index += 1;
    }

    let mut punctuation = PunctuationKind::IN_CODE_ORDER;
    while let [kind, rest @ ..] = punctuation {
        if let [byte] = kind.lexeme().as_bytes() {
            table[*byte as usize] = TokenKind::Punctuation(*kind);
        }
        punctuation = rest;
    }
    table
};

/// Direct byte -> 1-byte compact `TokenKind` table (256 bytes, 4 cache lines).
pub(super) const FAST_TOKEN_KIND_U8: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut byte_index = 0;
    while byte_index < 256 {
        table[byte_index] = CompactTokenKind::from_token_kind(FAST_TOKEN_KIND[byte_index]).0;
        byte_index += 1;
    }
    table
};

// The first eight bytes and the exact width reject most misses in one load.
// A zero width means the slot is vacant.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct PrefixSlot {
    word: u64,
    kind: TokenKind,
    width: u8,
    shift: u8,
    compact_kind: u8,
}

const EMPTY: PrefixSlot = PrefixSlot {
    word: 0,
    kind: TokenKind::Identifier,
    width: 0,
    shift: 0,
    compact_kind: 0,
};

#[inline(always)]
const fn prefix_slot(pair: u16, width: usize) -> usize {
    (((pair as usize) ^ (width << 8)).wrapping_mul(46189) >> 11) & 127
}

const fn insert(table: &mut [PrefixSlot; 128], spelling: &[u8], kind: TokenKind) {
    let width = spelling.len();
    assert!(width >= 2 && width <= u8::MAX as usize);
    let pair = u16::from_le_bytes([spelling[0], spelling[1]]);
    let slot = prefix_slot(pair, width);
    assert!(table[slot].width == 0, "Stage 00 prefix collision");

    let mut word = 0;
    let mut packed = 0;
    while packed < width && packed < 8 {
        word |= (spelling[packed] as u64) << (packed * 8);
        packed += 1;
    }
    table[slot] = PrefixSlot {
        word,
        kind,
        width: width as u8,
        shift: ((8 - packed) * 8) as u8,
        compact_kind: CompactTokenKind::from_token_kind(kind).0,
    };
}

const PREFIXES: [PrefixSlot; 128] = {
    let mut table = [EMPTY; 128];
    let mut keywords = KeywordKind::IN_CODE_ORDER;
    while let [keyword, rest @ ..] = keywords {
        insert(
            &mut table,
            keyword.lexeme().as_bytes(),
            TokenKind::Keyword(*keyword),
        );
        keywords = rest;
    }

    // Slash goes through the comment scanner. Both .. and << can extend
    // to three bytes, so let the longest-match scanner handle those pairs.
    let mut punctuation = PunctuationKind::IN_CODE_ORDER;
    while let [kind, rest @ ..] = punctuation {
        let spelling = kind.lexeme().as_bytes();
        if spelling.len() == 2
            && spelling[0] != b'/'
            && !matches!(kind, PunctuationKind::DotDot | PunctuationKind::LessLess)
        {
            insert(&mut table, spelling, TokenKind::Punctuation(*kind));
        }
        punctuation = rest;
    }
    table
};

#[inline(always)]
pub(super) fn is_punctuation_pair(pair: u16) -> bool {
    let candidate = PREFIXES[prefix_slot(pair, 2)];
    (candidate.width == 2)
        & (candidate.word as u16 == pair)
        & matches!(candidate.kind, TokenKind::Punctuation(_))
}

#[inline(always)]
pub(super) fn classify_ident_or_keyword(bytes: &[u8]) -> TokenKind {
    if let [first, second, ..] = bytes {
        let pair = u16::from_le_bytes([*first, *second]);
        let candidate = PREFIXES[prefix_slot(pair, bytes.len())];
        if let TokenKind::Keyword(keyword) = candidate.kind
            && bytes == keyword.lexeme().as_bytes()
        {
            return candidate.kind;
        }
    }
    TokenKind::Identifier
}

#[inline(always)]
pub(super) fn resolve_fast_kind_compact(
    window: &[u8; 72],
    start: usize,
    word: u64,
    width: usize,
) -> u8 {
    let base = FAST_TOKEN_KIND_U8[word as u8 as usize];
    let candidate = PREFIXES[prefix_slot(word as u16, width)];
    // Shift away lookahead bytes beyond the spelling.
    let matched = ((word ^ candidate.word) << candidate.shift) == 0;
    if matched & (candidate.width as usize == width)
        && (width <= 8 || keyword_tail_matches(window, start, width, candidate.kind))
    {
        candidate.compact_kind
    } else {
        base
    }
}

#[cold]
fn keyword_tail_matches(window: &[u8; 72], start: usize, width: usize, kind: TokenKind) -> bool {
    let TokenKind::Keyword(keyword) = kind else {
        return false;
    };
    window.get(start + 8..start + width) == Some(&keyword.lexeme().as_bytes()[8..])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keyword_lookup_checks_the_entire_spelling_and_ignores_lookahead() {
        assert_eq!(size_of::<PrefixSlot>(), 16);
        for &keyword in KeywordKind::IN_CODE_ORDER {
            let spelling = keyword.lexeme().as_bytes();
            let width = spelling.len();
            let mut window = [b' '; 72];
            let start = 64 - width;
            window[start..64].copy_from_slice(spelling);
            for expected in [TokenKind::Keyword(keyword), TokenKind::Identifier] {
                let word = crate::simd::load_u64_le(&window, start);
                assert_eq!(
                    classify_ident_or_keyword(&window[start..64]),
                    expected,
                    "{keyword:?}"
                );
                assert_eq!(
                    resolve_fast_kind_compact(&window, start, word, width),
                    CompactTokenKind::from_token_kind(expected).0,
                    "{keyword:?}"
                );
                window[63] = b'_';
            }
        }
    }

    #[test]
    fn only_unambiguous_punctuation_pairs_are_merged() {
        for &kind in PunctuationKind::IN_CODE_ORDER {
            let bytes = kind.lexeme().as_bytes();
            if let [first, second] = bytes {
                let extends = PunctuationKind::IN_CODE_ORDER.iter().any(|other| {
                    let spelling = other.lexeme().as_bytes();
                    spelling.len() > 2 && spelling.starts_with(bytes)
                });
                assert_eq!(
                    is_punctuation_pair(u16::from_le_bytes([*first, *second])),
                    *first != b'/' && !extends,
                    "{kind:?}"
                );
            }
        }
    }
}
