// Scalar type projection (`PrimitiveType`) derived from builtin atoms for tree representations and the lowered reader.

use numerics::integer_carrier::{FixedInteger, IntegerSign};

// Scalar meaning comes from the compiler-installed builtin identity, not
// diagnostic text carried by a type reference. Atomic wrappers are not their
// ordinary scalar storage carriers, and `Selector` describes a dynamic-trait
// value rather than a source-free builtin type.
#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum PrimitiveType {
    Bool,
    F32,
    F64,
    Integer(FixedInteger),
    Addr,                          // Pointer-width address, distinct from integer counts.
    Selector,                      // Dynamic-trait dispatch tag; has no builtin atom counterpart.
    UnboundedInteger(IntegerSign), // Mathematical `i`/`u` integer; has no native scalar byte size.
}

impl PrimitiveType {
    pub const U8: Self = Self::Integer(FixedInteger::U8);
    pub const U64: Self = Self::Integer(FixedInteger::U64);

    pub fn from_builtin_atom(atom: crate::BuiltinTypeAtom) -> Option<Self> {
        match atom {
            crate::BuiltinTypeAtom::Bool => Some(Self::Bool),
            crate::BuiltinTypeAtom::Integer(carrier) => Some(Self::Integer(carrier)),
            crate::BuiltinTypeAtom::UnboundedInteger(sign) => Some(Self::UnboundedInteger(sign)),
            crate::BuiltinTypeAtom::Address => Some(Self::Addr),
            crate::BuiltinTypeAtom::F32 => Some(Self::F32),
            crate::BuiltinTypeAtom::F64 => Some(Self::F64),
            crate::BuiltinTypeAtom::Slice
            | crate::BuiltinTypeAtom::SyscallResult
            | crate::BuiltinTypeAtom::Terminal
            | crate::BuiltinTypeAtom::UInt
            | crate::BuiltinTypeAtom::Int
            | crate::BuiltinTypeAtom::AtomicBool
            | crate::BuiltinTypeAtom::AtomicI8
            | crate::BuiltinTypeAtom::AtomicI16
            | crate::BuiltinTypeAtom::AtomicI32
            | crate::BuiltinTypeAtom::AtomicI64
            | crate::BuiltinTypeAtom::AtomicU8
            | crate::BuiltinTypeAtom::AtomicU16
            | crate::BuiltinTypeAtom::AtomicU32
            | crate::BuiltinTypeAtom::AtomicU64
            | crate::BuiltinTypeAtom::AtomicU128
            | crate::BuiltinTypeAtom::Atomic => None,
        }
    }

    /* The carrier of a fixed-width integer; the address is not one. */
    #[inline]
    pub fn fixed_integer(self) -> Option<FixedInteger> {
        match self {
            Self::Integer(carrier) => Some(carrier),
            Self::Bool
            | Self::F32
            | Self::F64
            | Self::Addr
            | Self::Selector
            | Self::UnboundedInteger(_) => None,
        }
    }

    #[inline]
    pub fn is_integer(&self) -> bool {
        matches!(self, Self::Integer(_) | Self::UnboundedInteger(_))
    }

    #[inline]
    pub fn is_unsigned_integer(self) -> bool {
        matches!(self, Self::Integer(carrier) if !carrier.is_signed())
            || self == Self::UnboundedInteger(IntegerSign::Unsigned)
    }

    pub fn name(self) -> String {
        self.to_string()
    }

    /*
        Host-integer endpoints, or `None` for a carrier whose endpoints
        exceed them; such a caller refuses the width.
    */
    pub fn integer_bounds(self) -> Option<(i128, i128)> {
        match self {
            Self::Integer(carrier) => carrier.bounds_i128(),
            Self::Addr => FixedInteger::U64.bounds_i128(),
            Self::Bool | Self::F32 | Self::F64 | Self::Selector | Self::UnboundedInteger(_) => None,
        }
    }

    pub fn accepts_integer_literal(self) -> bool {
        self.accepts_range_constraint() && !self.accepts_finite_constraint()
    }

    pub fn accepts_float_literal(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    pub fn is_fixed_integer(self) -> bool {
        self.fixed_integer().is_some()
    }

    pub fn is_signed_integer(self) -> bool {
        matches!(self, Self::Integer(carrier) if carrier.is_signed())
            || self == Self::UnboundedInteger(IntegerSign::Signed)
    }

    /*
        Bytes of the native scalar. An integer whose width has no native
        scalar yet answers `None`, and its user refuses that width.
    */
    pub fn scalar_byte_size(self) -> Option<usize> {
        match self {
            Self::Bool => Some(1),
            Self::UnboundedInteger(_) => None,
            Self::Integer(carrier) => carrier.native_scalar_bytes(),
            Self::F32 => Some(4),
            Self::F64 | Self::Addr | Self::Selector => Some(8),
        }
    }

    pub fn accepts_range_constraint(self) -> bool {
        matches!(
            self,
            Self::F32 | Self::F64 | Self::Integer(_) | Self::UnboundedInteger(_) | Self::Addr
        )
    }

    pub fn accepts_finite_constraint(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    pub fn from_landed_integer(landing: numeric_literals::LandedIntegerType) -> Self {
        match landing {
            numeric_literals::LandedIntegerType::Fixed(carrier) => Self::Integer(carrier),
            numeric_literals::LandedIntegerType::Unbounded(sign) => Self::UnboundedInteger(sign),
            numeric_literals::LandedIntegerType::Addr => Self::Addr,
        }
    }

    pub fn landed_landing(self) -> Option<numeric_literals::LandedIntegerType> {
        use numeric_literals::LandedIntegerType;
        match self {
            Self::Integer(carrier) => Some(LandedIntegerType::Fixed(carrier)),
            Self::UnboundedInteger(sign) => Some(LandedIntegerType::Unbounded(sign)),
            Self::Addr => Some(LandedIntegerType::Addr),
            Self::Selector | Self::Bool | Self::F32 | Self::F64 => None,
        }
    }

    pub fn computational_integer(self) -> Option<numeric_literals::LandedIntegerType> {
        match self {
            Self::Integer(carrier) => Some(numeric_literals::LandedIntegerType::Fixed(carrier)),
            Self::UnboundedInteger(sign) => {
                Some(numeric_literals::LandedIntegerType::Unbounded(sign))
            }
            Self::Addr | Self::Bool | Self::F32 | Self::F64 | Self::Selector => None,
        }
    }
}

impl std::fmt::Display for PrimitiveType {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Bool => formatter.write_str("bool"),
            Self::F32 => formatter.write_str("f32"),
            Self::F64 => formatter.write_str("f64"),
            Self::Integer(carrier) => carrier.fmt(formatter),
            Self::Addr => formatter.write_str("address"),
            Self::UnboundedInteger(sign) => {
                numeric_literals::LandedIntegerType::Unbounded(*sign).fmt(formatter)
            }
            Self::Selector => formatter.write_str("selector"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_signed_integer_carriers_are_signed_integers() {
        assert!(PrimitiveType::Integer(FixedInteger::signed(8)).is_signed_integer());
        for ty in [
            PrimitiveType::U8,
            PrimitiveType::Bool,
            PrimitiveType::F32,
            PrimitiveType::F64,
            PrimitiveType::Addr,
            PrimitiveType::Selector,
        ] {
            assert!(!ty.is_signed_integer(), "{ty}");
        }
    }
}
