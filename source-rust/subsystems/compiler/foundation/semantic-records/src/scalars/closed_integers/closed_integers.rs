// Concrete, width-closed views (`ClosedIntegerType`, `ClosedScalarType`) of
// `IntegerType` and `ScalarType` for published descriptors and host-backed
// evaluation.
//
// `TryFrom<IntegerType>` rejects unresolved `WidthParameter`s, `Unbounded`
// carriers, signed addresses, and out-of-range widths (`1..=128` for addresses,
// `1..=MAXIMUM_FIXED_INTEGER_WIDTH` for fixed integers). `FixedInteger` owns
// the numerical sign and positive bit width while `carrier` preserves the
// distinction between `IntegerCarrier::Fixed` and `IntegerCarrier::Address`.
// `Hash` delegates to `as_checking()` so a `ClosedIntegerType` hashes
// identically to the `IntegerType` it came from.

// Scope boundary: closing only validates and projects an already-judged type;
// it never selects a width, substitutes a width parameter, or alters module
// semantics. The 128-bit host backing limit for compact `IntegerValue`s does
// not cap the wider fixed-width family carried here.

// Provenance: hash-parity, rigid-parameter, and
// width-boundary tests live in `tests.rs`.

use crate::{
    CallableContractId, IeeeFloatFormat, IntegerCarrier, IntegerSign, IntegerType, IntegerValue,
    IntegerWidth, MAXIMUM_FIXED_INTEGER_WIDTH, PropositionError, ScalarType, WidthParameter,
};
use numerics::integer_carrier::FixedInteger;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntegerWidthClosureError {
    Parameter(WidthParameter),
    InvalidWidth(u16),
    SignedAddress,
    Unbounded(IntegerSign),
}

impl std::fmt::Display for IntegerWidthClosureError {
    fn fmt(&self, output_formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Parameter(parameter) => write!(
                output_formatter,
                "unresolved integer width parameter {} in machine {}",
                parameter.value.get(),
                parameter.owner.get()
            ),
            Self::InvalidWidth(bits) => write!(
                output_formatter,
                "integer width {bits} is outside the current host integer representation"
            ),
            Self::Unbounded(sign) => write!(
                output_formatter,
                "{sign:?} unbounded integer requires an admitted runtime realization"
            ),
            Self::SignedAddress => {
                output_formatter.write_str("an address carrier must be unsigned")
            }
        }
    }
}

impl std::error::Error for IntegerWidthClosureError {}

/// Closed descriptor for the current host-backed integer engine. Its 128-bit
/// backing limit does not limit the language's positive-u64 width family.
/// `FixedInteger` remains the sole owner of numerical sign and positive width;
/// the separate address kind retains its exact address-model width.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct ClosedIntegerType {
    carrier: IntegerCarrier, // Never `IntegerCarrier::Unbounded`.
    fixed: FixedInteger, // Unsigned and `<= 128` bits when `Address`; `1..=MAXIMUM_FIXED_INTEGER_WIDTH` when `Fixed`.
}

impl TryFrom<IntegerType> for ClosedIntegerType {
    type Error = IntegerWidthClosureError;

    fn try_from(integer: IntegerType) -> Result<Self, Self::Error> {
        let bits = match integer.width() {
            Some(IntegerWidth::Bits(bits)) => bits,
            None => return Err(IntegerWidthClosureError::Unbounded(integer.sign())),
            Some(IntegerWidth::Parameter(parameter)) => {
                return Err(IntegerWidthClosureError::Parameter(parameter));
            }
        };
        let limit = if integer.is_address() {
            128
        } else {
            MAXIMUM_FIXED_INTEGER_WIDTH
        };
        if !(1..=limit).contains(&bits) {
            return Err(IntegerWidthClosureError::InvalidWidth(bits));
        }
        if integer.is_address() && integer.sign() != IntegerSign::Unsigned {
            return Err(IntegerWidthClosureError::SignedAddress);
        }
        Ok(Self {
            carrier: integer.carrier(),
            fixed: FixedInteger::new(integer.sign(), u64::from(bits))
                .expect("validated positive width"),
        })
    }
}

impl ClosedIntegerType {
    pub fn new(sign: IntegerSign, bits: u16) -> Result<Self, PropositionError> {
        Ok(Self::try_from(IntegerType::new(sign, bits)?).expect("validated closed integer type"))
    }

    pub fn address(bits: u16) -> Result<Self, PropositionError> {
        Ok(Self::try_from(IntegerType::address(bits)?).expect("validated closed address type"))
    }

    pub fn from_fixed(fixed: FixedInteger) -> Option<Self> {
        IntegerType::from_fixed(fixed)?.try_into().ok()
    }

    pub const fn supported_address_representation() -> Self {
        Self {
            carrier: IntegerCarrier::Address,
            fixed: FixedInteger::unsigned(64),
        }
    }

    pub const fn carrier(self) -> IntegerCarrier {
        self.carrier
    }

    pub const fn sign(self) -> IntegerSign {
        self.fixed.sign()
    }

    pub const fn is_address(self) -> bool {
        matches!(self.carrier, IntegerCarrier::Address)
    }

    pub fn bits(self) -> u16 {
        u16::try_from(self.fixed.width()).expect("closed host width")
    }

    pub fn as_checking(self) -> IntegerType {
        match self.carrier {
            IntegerCarrier::Fixed => {
                IntegerType::from_fixed(self.fixed).expect("closed host-backed fixed integer")
            }
            IntegerCarrier::Unbounded => {
                unreachable!("a closed host-backed integer has a finite width")
            }
            IntegerCarrier::Address => {
                IntegerType::address(self.bits()).expect("closed address width")
            }
        }
    }

    pub fn minimum_value(self) -> Option<IntegerValue> {
        self.as_checking().minimum_value()
    }

    pub fn maximum_value(self) -> Option<IntegerValue> {
        self.as_checking().maximum_value()
    }

    pub fn minimum_big(self) -> bignum::BigInt {
        self.as_checking()
            .minimum_big()
            .expect("closed width has an exact minimum")
    }

    pub fn maximum_big(self) -> bignum::BigInt {
        self.as_checking()
            .maximum_big()
            .expect("closed width has an exact maximum")
    }
}

impl From<ClosedIntegerType> for IntegerType {
    fn from(integer: ClosedIntegerType) -> Self {
        integer.as_checking()
    }
}

impl std::hash::Hash for ClosedIntegerType {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.as_checking(), state);
    }
}

/// A view of a scalar after width closure, with no independent type identity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ClosedScalarType {
    UnsizedBoolean,
    BooleanBits(crate::BooleanWidth),
    Integer(ClosedIntegerType),
    IeeeFloat(IeeeFloatFormat),
    Callable(CallableContractId),
}

impl TryFrom<ScalarType> for ClosedScalarType {
    type Error = IntegerWidthClosureError;

    fn try_from(scalar: ScalarType) -> Result<Self, Self::Error> {
        Ok(match scalar {
            ScalarType::UnsizedBoolean => Self::UnsizedBoolean,
            ScalarType::BooleanBits(width) => Self::BooleanBits(width),
            ScalarType::Integer(integer) => Self::Integer(integer.try_into()?),
            ScalarType::IeeeFloat(format) => Self::IeeeFloat(format),
            ScalarType::Callable(contract) => Self::Callable(contract),
        })
    }
}

impl ClosedScalarType {
    pub const fn is_boolean(self) -> bool {
        matches!(self, Self::UnsizedBoolean | Self::BooleanBits(_))
    }

    pub const fn is_unsized_boolean(self) -> bool {
        matches!(self, Self::UnsizedBoolean)
    }

    pub const fn boolean_width(self) -> Option<crate::BooleanWidth> {
        match self {
            Self::BooleanBits(width) => Some(width),
            Self::UnsizedBoolean | Self::Integer(_) | Self::IeeeFloat(_) | Self::Callable(_) => {
                None
            }
        }
    }

    pub const fn as_integer(self) -> Option<ClosedIntegerType> {
        match self {
            Self::Integer(integer) => Some(integer),
            Self::UnsizedBoolean
            | Self::BooleanBits(_)
            | Self::IeeeFloat(_)
            | Self::Callable(_) => None,
        }
    }

    pub fn as_checking(self) -> ScalarType {
        match self {
            Self::UnsizedBoolean => ScalarType::UnsizedBoolean,
            Self::BooleanBits(width) => ScalarType::BooleanBits(width),
            Self::Integer(integer) => ScalarType::Integer(integer.as_checking()),
            Self::IeeeFloat(format) => ScalarType::IeeeFloat(format),
            Self::Callable(contract) => ScalarType::Callable(contract),
        }
    }
}

impl From<ClosedScalarType> for ScalarType {
    fn from(scalar: ClosedScalarType) -> Self {
        scalar.as_checking()
    }
}

#[cfg(test)]
mod tests;
