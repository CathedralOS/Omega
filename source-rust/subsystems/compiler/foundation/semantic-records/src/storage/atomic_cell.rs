// Classifies scalar types permitted inside atomic cells and distinguishes
// full-operation widths from compare-exchange-only `u128`.

use crate::{BoundedIntegerType, IntegerType, ScalarType};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum AtomicCellType {
    Boolean,
    Integer(IntegerType),
    BoundedInteger(BoundedIntegerType),
}

impl AtomicCellType {
    pub fn from_scalar(scalar: ScalarType) -> Option<Self> {
        match scalar {
            ScalarType::BooleanBits(crate::BooleanWidth::BYTE) => Some(Self::Boolean),
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => None,
            ScalarType::Integer(integer) => Self::Integer(integer)
                .is_supported()
                .then_some(Self::Integer(integer)),
            ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
        }
    }

    pub const fn scalar_type(self) -> ScalarType {
        match self {
            Self::Boolean => ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            Self::Integer(integer) => ScalarType::Integer(integer),
            Self::BoundedInteger(bounds) => ScalarType::Integer(bounds.integer_type()),
        }
    }

    pub const fn bounds(self) -> Option<BoundedIntegerType> {
        match self {
            Self::BoundedInteger(bounds) => Some(bounds),
            Self::Boolean | Self::Integer(_) => None,
        }
    }

    // Unsigned 128-bit cells only support compare-exchange; bounded 128-bit
    // integers are excluded because they would need range-checked arithmetic.
    pub fn is_compare_exchange_only(self) -> bool {
        matches!(self, Self::Integer(integer)
            if integer.bits() == Some(128) && integer.sign() == crate::IntegerSign::Unsigned)
    }

    // Address-sized integers are excluded so atomic cell support stays
    // target-independent across fixed 8/16/32/64-bit widths (plus `u128` CAS).
    pub fn is_supported(self) -> bool {
        match self.scalar_type() {
            ScalarType::BooleanBits(crate::BooleanWidth::BYTE) => true,
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => false,
            ScalarType::Integer(integer) => {
                self.is_compare_exchange_only()
                    || !integer.is_address() && matches!(integer.bits(), Some(8 | 16 | 32 | 64))
            }
            ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => false,
        }
    }
}
