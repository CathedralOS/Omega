// We pack the four byte-sequence predicates (`ValidUtf8`, `NoNul`, `AsciiOnly`,
// `NonEmpty`) into the low four bits of a `u8`. `AsciiOnly` implies `ValidUtf8`,
// so `closed_bits` folds bit 2 down into bit 0 on demand before checking
// implication or concatenation, keeping `insert` a single bitwise OR.
// `subslice` retains only properties preserved by arbitrary byte windows
// (`NoNul` and `AsciiOnly`), dropping `ValidUtf8` (a slice can split a
// multibyte sequence) and `NonEmpty` (a slice can be empty). `concatenation`
// preserves `ValidUtf8`, `NoNul`, and `AsciiOnly` only when both operands
// guarantee them, and preserves `NonEmpty` when either operand does.

// Exhaustive soundness tests for concatenation and subslice live in `tests.rs`.

pub use language_core::byte_predicates::ByteSequencePredicate;

#[derive(
    Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record,
)]
pub struct ByteSequencePredicateSet(u8);

impl ByteSequencePredicateSet {
    pub const EMPTY: Self = Self(0);

    // @Volatile: bit positions must stay in sync with
    // `ByteSequencePredicate::mask_bit()` in `language_core::byte_predicates`
    // and the `>> 2` implication shift in `closed_bits`.
    const VALID_UTF8_BIT: u8 = 1 << 0;
    const NO_NUL_BIT: u8 = 1 << 1;
    const ASCII_ONLY_BIT: u8 = 1 << 2;
    const NON_EMPTY_BIT: u8 = 1 << 3;

    pub fn from_bits(bits: u8) -> Option<Self> {
        (bits & !0x0f == 0).then_some(Self(bits))
    }

    pub const fn bits(self) -> u8 {
        self.0
    }
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    const fn closed_bits(self) -> u8 {
        // `AsciiOnly` implies `ValidUtf8`.
        self.0 | ((self.0 & Self::ASCII_ONLY_BIT) >> 2)
    }

    pub fn insert(&mut self, predicate: ByteSequencePredicate) {
        self.0 |= predicate.mask_bit();
    }

    pub fn predicates(self) -> impl Iterator<Item = ByteSequencePredicate> {
        ByteSequencePredicate::in_mask(self.0)
    }

    pub fn holds_for(self, bytes: &[u8]) -> bool {
        if self.0 & Self::NON_EMPTY_BIT != 0 && bytes.is_empty() {
            return false;
        }
        if self.0 & Self::ASCII_ONLY_BIT != 0 {
            if !bytes.is_ascii() {
                return false;
            }
        } else if self.0 & Self::VALID_UTF8_BIT != 0 && std::str::from_utf8(bytes).is_err() {
            return false;
        }
        !(self.0 & Self::NO_NUL_BIT != 0 && bytes.contains(&0))
    }

    pub fn holding(bytes: &[u8]) -> Self {
        let mut bits = 0u8;
        if !bytes.is_empty() {
            bits |= Self::NON_EMPTY_BIT;
        }
        if bytes.is_ascii() {
            bits |= Self::ASCII_ONLY_BIT | Self::VALID_UTF8_BIT;
        } else if std::str::from_utf8(bytes).is_ok() {
            bits |= Self::VALID_UTF8_BIT;
        }
        if !bytes.contains(&0) {
            bits |= Self::NO_NUL_BIT;
        }
        Self(bits)
    }

    /// Required predicates that do not follow from the established set.
    pub const fn missing(self, required: Self) -> Self {
        Self(required.0 & !self.closed_bits())
    }

    pub const fn implies(self, required: Self) -> bool {
        self.missing(required).is_empty()
    }

    pub const fn subslice(self) -> Self {
        Self(self.0 & (Self::NO_NUL_BIT | Self::ASCII_ONLY_BIT))
    }

    pub const fn concatenation(self, right: Self) -> Self {
        let left = self.closed_bits();
        let right = right.closed_bits();
        let both =
            (left & right) & (Self::VALID_UTF8_BIT | Self::NO_NUL_BIT | Self::ASCII_ONLY_BIT);
        let either = (left | right) & Self::NON_EMPTY_BIT;
        Self(both | either)
    }
}

#[cfg(test)]
mod tests;
