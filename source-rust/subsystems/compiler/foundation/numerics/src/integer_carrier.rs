/*
A fixed-width integer type is a sign and a positive width, nothing else.
`u32`, `i8` and every other built-in name are spellings of that pair
(`wiki/spec/language/numeric_values.md#width-indexed-integers`), so every
stage states an integer type as one `FixedInteger` and no stage keeps a list
of the widths it happens to know. A stage that can only serve some widths
asks for the width and refuses the others by name.

The width is numerical meaning, not storage: it may exceed any machine word
and any host integer. Range questions are therefore answered from bit lengths
(`admits`), and the host-integer endpoints (`bounds_i128`) exist only for
widths whose endpoints a host integer can hold.
*/

use bignum::BigInt;
use std::fmt;
use std::num::NonZeroU64;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum IntegerSign {
    Signed,
    Unsigned,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct FixedInteger {
    sign: IntegerSign,
    width: NonZeroU64,
}

impl FixedInteger {
    /* The byte carrier of text, byte views and byte arrays. */
    pub const U8: Self = Self::unsigned(8);
    /* The carrier of counts, lengths, indexes and widths. */
    pub const U64: Self = Self::unsigned(64);

    /* A zero width is not an integer type, so it has no carrier. */
    pub const fn new(sign: IntegerSign, width: u64) -> Option<Self> {
        match NonZeroU64::new(width) {
            Some(width) => Some(Self { sign, width }),
            None => None,
        }
    }

    /* For widths written in compiler source; a zero width fails the build. */
    pub const fn unsigned(width: u64) -> Self {
        match Self::new(IntegerSign::Unsigned, width) {
            Some(carrier) => carrier,
            None => panic!("an integer width is positive"),
        }
    }

    /* For widths written in compiler source; a zero width fails the build. */
    pub const fn signed(width: u64) -> Self {
        match Self::new(IntegerSign::Signed, width) {
            Some(carrier) => carrier,
            None => panic!("an integer width is positive"),
        }
    }

    pub const fn sign(self) -> IntegerSign {
        self.sign
    }

    pub const fn width(self) -> u64 {
        self.width.get()
    }

    pub const fn is_signed(self) -> bool {
        matches!(self.sign, IntegerSign::Signed)
    }

    /*
        Reads the decimal shorthand: `u` or `i`, then a positive width in
        canonical decimal (`u32`, `i8`). A leading zero, a sign, a zero width
        or a width beyond `u64` is not a spelling of any carrier, and bare
        `u`/`i` name the unbounded integers instead.
    */
    pub fn from_decimal_spelling(name: &str) -> Option<Self> {
        let (sign, digits) = match name.as_bytes().first()? {
            b'u' => (IntegerSign::Unsigned, &name[1..]),
            b'i' => (IntegerSign::Signed, &name[1..]),
            _ => return None,
        };
        Self::from_decimal_digits(sign, digits)
    }

    /// Parses a canonical positive decimal width with an already selected sign.
    pub fn from_decimal_digits(sign: IntegerSign, digits: &str) -> Option<Self> {
        let bytes = digits.as_bytes();
        if bytes.is_empty() || bytes.len() > 20 || bytes[0] == b'0' {
            return None;
        }
        let mut width = 0u64;
        if bytes.len() <= 19 {
            for &byte in bytes {
                if !byte.is_ascii_digit() {
                    return None;
                }
                width = width * 10 + u64::from(byte - b'0');
            }
        } else {
            for &byte in bytes {
                if !byte.is_ascii_digit() {
                    return None;
                }
                width = width.checked_mul(10)?.checked_add(u64::from(byte - b'0'))?;
            }
        }
        Self::new(sign, width)
    }

    /*
        Whether the carrier contains the mathematical integer, decided from
        bit lengths so an enormous width never builds its endpoints.
    */
    pub fn admits(self, value: &BigInt) -> bool {
        let width = self.width();
        let bits = match u64::try_from(value.bit_length()) {
            Ok(bits) => bits,
            Err(_) => return false,
        };
        match (self.sign, value.is_negative()) {
            (IntegerSign::Unsigned, true) => false,
            (IntegerSign::Unsigned, false) => bits <= width,
            (IntegerSign::Signed, false) => bits < width,
            /* `-2^(width-1)` is the one negative value with `width` magnitude bits. */
            (IntegerSign::Signed, true) => {
                bits < width
                    || (bits == width && is_magnitude_power_of_two(value.magnitude_words()))
            }
        }
    }

    /*
        The least and greatest values as host integers, or `None` when an
        endpoint does not fit one. A caller that gets `None` must refuse the
        width or answer through `admits`; it must not narrow the type.
    */
    pub fn bounds_i128(self) -> Option<(i128, i128)> {
        let width = u32::try_from(self.width()).ok()?;
        match self.sign {
            IntegerSign::Unsigned if width <= 127 => Some((0, i128::MAX >> (127 - width))),
            IntegerSign::Signed if width <= 128 => {
                let least = i128::MIN >> (128 - width);
                Some((least, -(least + 1)))
            }
            _ => None,
        }
    }

    /*
        Whole bytes of the native scalar that holds this width, for the
        widths the realization serves today: exactly 8, 16, 32 and 64 bits.
        Every other width has no scalar size yet and its user refuses it.
    */
    pub fn native_scalar_bytes(self) -> Option<usize> {
        match self.width() {
            8 => Some(1),
            16 => Some(2),
            32 => Some(4),
            64 => Some(8),
            _ => None,
        }
    }
}

impl fmt::Display for FixedInteger {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let sign = match self.sign {
            IntegerSign::Signed => 'i',
            IntegerSign::Unsigned => 'u',
        };
        write!(formatter, "{sign}{}", self.width)
    }
}

fn is_magnitude_power_of_two(words: &[u64]) -> bool {
    let Some((&last, lower)) = words.split_last() else {
        return false;
    };
    last.is_power_of_two() && lower.iter().all(|&word| word == 0)
}

#[cfg(test)]
mod tests;
