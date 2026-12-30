//! Lossless register-width immediates for selected integer instructions.
use semantic_vocabulary::IntegerValue;

/// Byte alignment lets the exact forms share a 24-byte row with their
/// obligation, fact index and discriminant. Signedness is part of identity.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct SelectedInt64Immediate {
    bits: [u8; 8],
    signed: bool,
}
impl std::fmt::Debug for SelectedInt64Immediate {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.into_integer_value().fmt(formatter)
    }
}

impl SelectedInt64Immediate {
    pub const SIGNED_ZERO: Self = Self::signed(0);
    pub const UNSIGNED_ZERO: Self = Self::unsigned(0);
    pub const SIGNED_ONE: Self = Self::signed(1);
    pub const UNSIGNED_ONE: Self = Self::unsigned(1);
    pub fn from_integer_value(value: IntegerValue) -> Option<Self> {
        Some(match value {
            IntegerValue::Signed(number) => Self::signed(i64::try_from(number).ok()?),
            IntegerValue::Unsigned(number) => Self::unsigned(u64::try_from(number).ok()?),
        })
    }

    pub const fn signed(number: i64) -> Self {
        Self {
            bits: number.to_le_bytes(),
            signed: true,
        }
    }

    pub const fn unsigned(number: u64) -> Self {
        Self {
            bits: number.to_le_bytes(),
            signed: false,
        }
    }

    pub const fn to_bits(self) -> u64 {
        u64::from_le_bytes(self.bits)
    }

    pub const fn into_integer_value(self) -> IntegerValue {
        if self.signed {
            IntegerValue::Signed(i64::from_le_bytes(self.bits) as i128)
        } else {
            IntegerValue::Unsigned(self.to_bits() as u128)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_width_and_signedness() {
        assert_eq!(size_of::<SelectedInt64Immediate>(), 9);
        for value in [
            IntegerValue::Signed(i64::MIN.into()),
            IntegerValue::Signed(-1),
            IntegerValue::Signed(0),
            IntegerValue::Unsigned(0),
            IntegerValue::Signed(i64::MAX.into()),
            IntegerValue::Unsigned(u64::MAX.into()),
        ] {
            let immediate = SelectedInt64Immediate::from_integer_value(value).unwrap();
            assert_eq!(immediate.into_integer_value(), value);
        }
        for value in [
            IntegerValue::Signed(i128::from(i64::MIN) - 1),
            IntegerValue::Signed(i128::from(i64::MAX) + 1),
            IntegerValue::Unsigned(u128::from(u64::MAX) + 1),
        ] {
            assert_eq!(SelectedInt64Immediate::from_integer_value(value), None);
        }
    }
}
