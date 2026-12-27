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

const MAX_KEYWORD_LEN: usize = {
    let mut max_len = 0usize;
    let mut keywords = KeywordKind::IN_CODE_ORDER;
    while let [keyword, rest @ ..] = keywords {
        let len = keyword.lexeme().len();
        if len > max_len {
            max_len = len;
        }
        keywords = rest;
    }
    max_len
};

/// Marks the only first bytes that need special classification when `width >= 2`:
/// `"` (string), `'0'..='9'` (multi-byte number), `'/'` (comments & slash ops),
/// `'.'` (`..`, `..=`, `.5`), and `'<'` (`<<`, `<<%`, `<<|`, `<<!`, `<=`).
pub(super) const SPECIAL_WIDE_FIRST: [u8; 256] = {
    let mut table = [0u8; 256];
    table[b'"' as usize] = 1;
    table[b'/' as usize] = 1;
    table[b'.' as usize] = 1;
    table[b'<' as usize] = 1;
    let mut digit = b'0';
    while digit <= b'9' {
        table[digit as usize] = 1;
        digit += 1;
    }
    table
};

/// Single-load 1 KiB dispatch table for on-demand token classification:
/// - Bits `0..=7`: base `CompactTokenKind` (`FAST_TOKEN_KIND_U8[byte]`).
/// - Bits `8..=27`: bit `8 + w` (`w` in `2..=19`) is set iff a token of clamped width `w`
///   starting with `byte` may differ from the base kind (exact keyword length, 2-byte
///   non-special punctuation, or `SPECIAL_WIDE_FIRST`). Bit `8 + 1` is always clear so all
///   1-byte tokens, wide whitespace, and non-matching identifiers return in one branch.
pub(super) const WIDE_DISPATCH: [u32; 256] = {
    let mut table = [0u32; 256];
    let mut index = 0;
    while index < 256 {
        let mut entry = FAST_TOKEN_KIND_U8[index] as u32;
        if SPECIAL_WIDE_FIRST[index] != 0 {
            // Set width bits 2..=19 (`0x000F_FFFC << 8`).
            entry |= 0x000F_FFFC_u32 << 8;
        }
        table[index] = entry;
        index += 1;
    }
    let mut keywords = KeywordKind::IN_CODE_ORDER;
    while let [keyword, rest @ ..] = keywords {
        let spelling = keyword.lexeme().as_bytes();
        assert!(spelling.len() >= 2 && spelling.len() <= 18);
        table[spelling[0] as usize] |= 1u32 << (8 + spelling.len());
        keywords = rest;
    }
    let mut punctuation = PunctuationKind::IN_CODE_ORDER;
    while let [kind, rest @ ..] = punctuation {
        let spelling = kind.lexeme().as_bytes();
        if spelling.len() == 2 && SPECIAL_WIDE_FIRST[spelling[0] as usize] == 0 {
            table[spelling[0] as usize] |= 1u32 << (8 + 2);
        }
        punctuation = rest;
    }
    table
};

/// Single-load lookup table combining the 7-bit base `CompactTokenKind` (bits 0..=6)
/// with the `SPECIAL_WIDE_FIRST` flag in bit 7 (`0x80`).
pub(super) const FAST_TOKEN_KIND_WITH_SPECIAL: [u8; 256] = {
    let mut table = [0u8; 256];
    let mut index = 0;
    while index < 256 {
        let base = FAST_TOKEN_KIND_U8[index];
        assert!(base < 0x80, "CompactTokenKind must fit in 7 bits");
        table[index] = base | (SPECIAL_WIDE_FIRST[index] << 7);
        index += 1;
    }
    table
};

/// Direct 128-byte ASCII base `CompactTokenKind` table for AVX-512 `vpermi2b`.
pub(super) const FAST_TOKEN_KIND_128: [u8; 128] = {
    let mut table = [0u8; 128];
    let mut index = 0;
    while index < 128 {
        table[index] = FAST_TOKEN_KIND_U8[index];
        index += 1;
    }
    table
};

/// Direct 128-byte ASCII wide-token (`width >= 2`) `CompactTokenKind` table for AVX-512
/// `vpermi2b`:
/// - Unambiguous single-form 2-byte operators (`::`, `==`, `!=`, `>=`, `&&`, `||`) resolve
///   directly to their final `CompactTokenKind` in SIMD with zero scalar fixup.
/// - Special wide starters (`"`, `'0'..='9'`, `'/'`, `'.'`, `'<'`) set bit `7` (`0x80`) so
///   `_mm512_movepi8_mask` extracts `special_fixup` directly from the same vector.
/// - All other ASCII bytes map to their base `FAST_TOKEN_KIND_128` value (bit `7` clear).
pub(super) const WIDE_FAST_KIND_128: [u8; 128] = {
    let mut table = FAST_TOKEN_KIND_128;
    table[b':' as usize] = CompactTokenKind::encode_punctuation(PunctuationKind::ColonColon);
    table[b'=' as usize] = CompactTokenKind::encode_punctuation(PunctuationKind::EqualEqual);
    table[b'!' as usize] = CompactTokenKind::encode_punctuation(PunctuationKind::ExclamationEqual);
    table[b'>' as usize] = CompactTokenKind::encode_punctuation(PunctuationKind::GreaterEqual);
    table[b'&' as usize] = CompactTokenKind::encode_punctuation(PunctuationKind::AndAnd);
    table[b'|' as usize] = CompactTokenKind::encode_punctuation(PunctuationKind::PipePipe);
    let mut index = 0;
    while index < 128 {
        if SPECIAL_WIDE_FIRST[index] != 0 {
            table[index] |= 0x80;
        }
        index += 1;
    }
    table
};

/// 8-bit group mask per ASCII first byte for 2-byte `(first, second)` SIMD keyword and
/// multi-operator prefiltering (`(FIRST_PREFIX_MASK_128[b0] & SECOND_PREFIX_MASK_128[b1]) != 0`).
///
/// Every token that passes this filter when `width >= 2` is either:
/// - a lowercase identifier candidate (fallback kind is always `CompactTokenKind::IDENTIFIER`), or
/// - a multi-form 2-byte operator starting with `+`, `-`, `*`, or `%` (always matches `PREFIXES`).
///
/// Thus the scalar fixup never needs to read `kinds[t]` (eliminating 64B->1B STLF stalls).
pub(super) const FIRST_PREFIX_MASK_128: [u8; 128] = {
    let mut table = [0u8; 128];
    let mut keywords = KeywordKind::IN_CODE_ORDER;
    while let [keyword, rest @ ..] = keywords {
        let spelling = keyword.lexeme().as_bytes();
        let bit = second_byte_group_bit(spelling[1]);
        assert!(bit != 0, "every keyword second byte must belong to a group");
        table[spelling[0] as usize] |= bit;
        keywords = rest;
    }
    // Multi-form 2-byte operators (`+`, `-`, `*`, `%`) have disjoint non-letter second bytes.
    table[b'+' as usize] = 0xFF;
    table[b'-' as usize] = 0xFF;
    table[b'*' as usize] = 0xFF;
    table[b'%' as usize] = 0xFF;
    table
};

// A length group is a necessary condition for a prefix match. Both lookups
// use the low six bits of the lane, so collisions only add candidates.
#[cfg(target_arch = "x86_64")]
pub(super) const LENGTH_GROUPS: [u8; 64] = {
    let mut groups = [0; 64];
    let mut width = 2;
    while width <= MAX_KEYWORD_LEN {
        groups[width] = 1 << (width % 8);
        width += 1;
    }
    groups
};

#[cfg(target_arch = "x86_64")]
pub(super) const PREFIX_LENGTHS: [u8; 64] = {
    let mut lengths = [0; 64];
    let mut prefixes = PREFIXES.as_slice();
    while let [slot, rest @ ..] = prefixes {
        if slot.width != 0 {
            lengths[slot.word as usize & 63] |= LENGTH_GROUPS[slot.width as usize];
        }
        prefixes = rest;
    }
    lengths
};

/// Paired 8-bit group mask per ASCII second byte for `vptestmb` against `FIRST_PREFIX_MASK_128`.
pub(super) const SECOND_PREFIX_MASK_128: [u8; 128] = {
    let mut table = [0u8; 128];
    let mut index = 0;
    while index < 128 {
        table[index] = second_byte_group_bit(index as u8);
        index += 1;
    }
    // Valid second bytes for `+`, `-`, `*`, `%` multi-byte operators (`+%`, `+|`, `+!`, `+=`, `->`).
    table[b'%' as usize] = 0xFF;
    table[b'|' as usize] = 0xFF;
    table[b'!' as usize] = 0xFF;
    table[b'=' as usize] = 0xFF;
    table[b'>' as usize] = 0xFF;
    table
};

const fn second_byte_group_bit(byte: u8) -> u8 {
    match byte {
        b'a' => 1 << 0,
        b'e' => 1 << 1,
        b'f' | b'h' | b'w' => 1 << 2,
        b'l' => 1 << 3,
        b'o' => 1 << 4,
        b'r' | b'i' => 1 << 5,
        b's' => 1 << 6,
        b't' | b'u' => 1 << 7,
        _ => 0,
    }
}

/// Branchless O(1) compact kind lookup for any non-special token (handles whitespace, 1-byte
/// punctuation, identifiers, keywords, and all unambiguous 2-byte operators via `cmov`).
#[inline(always)]
pub(super) fn resolve_fast_kind_from_word(
    bytes: &[u8],
    start: usize,
    word: u64,
    width: usize,
    base: u8,
) -> u8 {
    let candidate = PREFIXES[prefix_slot(word as u16, width)];
    let matched =
        (((word ^ candidate.word) << candidate.shift) == 0) & (candidate.width as usize == width);
    let fast_kind = if matched {
        candidate.compact_kind
    } else {
        base
    };
    if matched & (width > 8) {
        verify_long_keyword(
            bytes,
            start,
            width,
            candidate.kind,
            candidate.compact_kind,
            base,
        )
    } else {
        fast_kind
    }
}

#[cold]
#[inline(never)]
fn verify_long_keyword(
    bytes: &[u8],
    start: usize,
    width: usize,
    kind: TokenKind,
    keyword_compact_kind: u8,
    fallback_kind: u8,
) -> u8 {
    let TokenKind::Keyword(keyword) = kind else {
        return fallback_kind;
    };
    if bytes.get(start + 8..start + width) == Some(&keyword.lexeme().as_bytes()[8..]) {
        keyword_compact_kind
    } else {
        fallback_kind
    }
}

#[inline(always)]
pub(super) fn classify_ident_or_keyword_compact(bytes: &[u8], start: usize, width: usize) -> u8 {
    let first = bytes[start];
    if first < b'a' || width > MAX_KEYWORD_LEN {
        return CompactTokenKind::IDENTIFIER;
    }
    let pair = u16::from_le_bytes([first, bytes[start + 1]]);
    let candidate = PREFIXES[prefix_slot(pair, width)];
    if candidate.width as usize != width {
        return CompactTokenKind::IDENTIFIER;
    }
    if let Some(chunk) = bytes.get(start..start + 8) {
        let word = u64::from_le_bytes([
            chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
        ]);
        if ((word ^ candidate.word) << candidate.shift) == 0 {
            if width <= 8 {
                return candidate.compact_kind;
            }
            if let TokenKind::Keyword(keyword) = candidate.kind
                && bytes[start + 8..start + width] == keyword.lexeme().as_bytes()[8..]
            {
                return candidate.compact_kind;
            }
        }
        return CompactTokenKind::IDENTIFIER;
    }
    if let TokenKind::Keyword(keyword) = candidate.kind
        && &bytes[start..start + width] == keyword.lexeme().as_bytes()
    {
        candidate.compact_kind
    } else {
        CompactTokenKind::IDENTIFIER
    }
}

/// Fast O(1) compact kind lookup for any 2-byte punctuation operator (including `..`, `<<`, `/%`, `/|`, `/!`, `/=`).
#[inline(always)]
pub(super) fn classify_punct_pair_compact(pair: u16) -> u8 {
    let candidate = PREFIXES[prefix_slot(pair, 2)];
    if candidate.width == 2 && candidate.word as u16 == pair {
        return candidate.compact_kind;
    }
    match &pair.to_le_bytes() {
        b".." => CompactTokenKind::encode_punctuation(PunctuationKind::DotDot),
        b"<<" => CompactTokenKind::encode_punctuation(PunctuationKind::LessLess),
        b"/%" => CompactTokenKind::encode_punctuation(PunctuationKind::SlashWrapping),
        b"/|" => CompactTokenKind::encode_punctuation(PunctuationKind::SlashSaturating),
        b"/!" => CompactTokenKind::encode_punctuation(PunctuationKind::SlashTrapping),
        b"/=" => CompactTokenKind::encode_punctuation(PunctuationKind::SlashEqual),
        _ => unreachable!("Stage 1 only emits valid 2-byte punctuation pairs"),
    }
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
                assert_eq!(
                    classify_ident_or_keyword(&window[start..64]),
                    expected,
                    "{keyword:?}"
                );
                assert_eq!(
                    classify_ident_or_keyword_compact(&window, start, width),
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
