//! Numeric operations retained by Psi, their checked signatures and canonical wire identities.

// Mechanism (Notes Last Updated: 2026-12-17)
//
// We define the closed vocabulary of numeric intrinsics (`NumericIntrinsic`)
// retained in Psi boundary declarations: primitive float binary ops, float
// builtins (`FloatBuiltin::ALL`), authored integer comparisons, float negation,
// and float/integer conversions. Each intrinsic carries a checked signature
// (`NumericSignature`) and a fixed-width canonical byte encoding
// (`NumericType::ENCODED_SIZE == 10`, `NumericIntrinsic::ENCODED_SIZE == 24`)
// so Psi wire codecs and provider plans can identify operations without
// constructing arbitrary-width integer bounds or depending on host layouts.
//
// `core_integer_operators` complements this with policy-qualified Core integer
// binary operator signatures (`CoreIntegerOperatorSignature`).

// Scope Boundary
//
// We own intrinsic identities, signature matching, and fixed-size canonical
// wire encoding/decoding. Executable IEEE-754 evaluation lives in
// `numerics::float_semantics`, and native instruction lowering or provider
// selection lives in `psi-to-code`.

use crate::arithmetic::ArithmeticDomain;
use crate::integer_carrier::{FixedInteger, IntegerSign};
use language_core::BuiltinFunction;

mod core_integer_operators;
pub use core_integer_operators::{
    CoreIntegerOperand, CoreIntegerOperatorSignature, CoreIntegerResult, ScalarBinaryOperation,
};

macro_rules! tagged_vocabulary {
    ($documentation:literal, $tag_documentation:literal, $name:ident, $tag_fn:ident { $($variant:ident => $spelling:literal = $tag:literal),+ $(,)? }) => {
        #[doc = $documentation]
        #[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name {
            $($variant,)+
        }

        impl $name {
            pub const ALL: [Self; [$(Self::$variant),+].len()] = [$(Self::$variant),+];

            pub const fn name(self) -> &'static str {
                match self {
                    $(Self::$variant => $spelling,)+
                }
            }
        }

        #[doc = $tag_documentation]
        pub const fn $tag_fn(value: $name) -> u8 {
            match value {
                $($name::$variant => $tag,)+
            }
        }
    };
}

/// Numeric signatures retain the integer's complete meaning independently of realization limits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NumericType {
    Integer(FixedInteger),
    F32,
    F64,
}

impl NumericType {
    pub const ENCODED_SIZE: usize = 10;

    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    /// Fixed-size metadata preserves all widths without constructing their values or bounds.
    // @Volatile: 10-byte wire layout `[tag, sign, width_le_u64]` must stay in sync
    // with `NumericType::from_canonical_encoding` and Psi wire codecs.
    pub fn canonical_encoding(self) -> [u8; Self::ENCODED_SIZE] {
        let mut bytes = [0; Self::ENCODED_SIZE];
        match self {
            Self::Integer(carrier) => {
                bytes[1] = u8::from(carrier.is_signed());
                bytes[2..].copy_from_slice(&carrier.width().to_le_bytes());
            }
            Self::F32 => bytes[0] = 1,
            Self::F64 => bytes[0] = 2,
        }
        bytes
    }

    pub fn from_canonical_encoding(bytes: [u8; Self::ENCODED_SIZE]) -> Option<Self> {
        match bytes[0] {
            0 => {
                let sign = match bytes[1] {
                    0 => IntegerSign::Unsigned,
                    1 => IntegerSign::Signed,
                    _ => return None,
                };
                Some(Self::Integer(FixedInteger::new(
                    sign,
                    u64::from_le_bytes(bytes[2..].try_into().ok()?),
                )?))
            }
            1 => (bytes[1..] == [0; Self::ENCODED_SIZE - 1]).then_some(Self::F32),
            2 => (bytes[1..] == [0; Self::ENCODED_SIZE - 1]).then_some(Self::F64),
            _ => None,
        }
    }
}

tagged_vocabulary!(
    "Closed primitive-float binary operation vocabulary: declaration order is the canonical encoded order.",
    "Canonical tag of a primitive float binary operation.",
    PrimitiveFloatBinaryOperation,
    primitive_float_operation_tag
    {
        Add => "add" = 0,
        Subtract => "subtract" = 1,
        Multiply => "multiply" = 2,
        Divide => "divide" = 3,
        Equal => "equal" = 4,
        NotEqual => "not_equal" = 5,
        Less => "less" = 6,
        LessOrEqual => "less_or_equal" = 7,
        Greater => "greater" = 8,
        GreaterOrEqual => "greater_or_equal" = 9,
    }
);

tagged_vocabulary!(
    "The authored integer comparison spellings, before any emission mapping. `>`/`>=`/`!=` keep their authored identity here even though Terminal emission normalizes them onto the swapped/negated three-operation roster; the recorded emitted shape is what the proposal replays, while this value is what the selected provider plan commits to.",
    "Wire tag for a primitive integer-comparison operation — the six-row encoding every authority table and its checker spells identically.",
    PrimitiveIntegerComparisonOperation,
    primitive_integer_comparison_operation_tag
    {
        Equal => "equal" = 0,
        NotEqual => "not_equal" = 1,
        Less => "less" = 2,
        LessOrEqual => "less_or_equal" = 3,
        Greater => "greater" = 4,
        GreaterOrEqual => "greater_or_equal" = 5,
    }
);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum NumericIntrinsic {
    Builtin {
        function: BuiltinFunction,
        format: FloatFormat,
    },
    FloatBinary {
        operation: PrimitiveFloatBinaryOperation,
        format: FloatFormat,
    },
    IntegerComparison {
        operation: PrimitiveIntegerComparisonOperation,
        integer_type: NumericType,
    },
    Negation(FloatFormat),
    Conversion {
        source: NumericType,
        target: NumericType,
        domain: ArithmeticDomain,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NumericResult {
    Primitive(NumericType),
    Boolean,
    FloatClass,
}

#[derive(Clone, Copy)]
enum FloatResult {
    Float,
    Boolean,
    Class,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FloatFormat {
    F32,
    F64,
}

impl FloatFormat {
    pub fn name(self) -> &'static str {
        match self {
            Self::F32 => "f32",
            Self::F64 => "f64",
        }
    }

    pub fn widen_representation(self, bits: u64) -> Option<f64> {
        match self {
            Self::F32 => Some(bignum::float_bits::binary32_from_bits(
                u32::try_from(bits).ok()?,
            )),
            Self::F64 => Some(f64::from_bits(bits)),
        }
    }

    pub fn capture_wide_representation(self, value: f64) -> Option<u64> {
        match self {
            Self::F32 => {
                let bits = bignum::float_bits::binary32_to_bits(value);
                (bignum::float_bits::binary32_from_bits(bits).to_bits() == value.to_bits())
                    .then_some(u64::from(bits))
            }
            Self::F64 => Some(value.to_bits()),
        }
    }
}

/// Each row binds one operation to its accepted binary32 and binary64 execution identities.
/// Each row retains its published wire tag.
#[derive(Clone, Copy)]
pub struct FloatBuiltin {
    pub name: &'static str, // Core `Float` member name.
    tag: u8,                // Stable wire tag; must equal this row's index in `FloatBuiltin::ALL`.
    arity: usize,           // Number of same-format float operands (1, 2, or 3).
    result: FloatResult,
    binary32: BuiltinFunction, // Execution builtin identity when instantiated at `f32`.
    binary64: BuiltinFunction, // Execution builtin identity when instantiated at `f64`.
}

impl FloatBuiltin {
    pub fn intrinsic(self, format: FloatFormat) -> NumericIntrinsic {
        NumericIntrinsic::Builtin {
            format,
            function: match format {
                FloatFormat::F32 => self.binary32,
                FloatFormat::F64 => self.binary64,
            },
        }
    }
}

macro_rules! float_builtins {
    ($( $tag:literal => $name:ident($arity:literal, $result:ident, $binary32:ident, $binary64:ident) ),+ $(,)?) => {
        impl FloatBuiltin {
            pub const ALL: &[Self] = &[$(Self {
                name: stringify!($name),
                tag: $tag,
                arity: $arity,
                result: FloatResult::$result,
                binary32: BuiltinFunction::$binary32,
                binary64: BuiltinFunction::$binary64,
            },)+];

            pub fn from_name(name: &str) -> Option<Self> {
                let tag: usize = match name {
                    $(stringify!($name) => $tag,)+
                    _ => return None,
                };
                Some(Self::ALL[tag])
            }

            pub const fn from_builtin_function(
                format: FloatFormat,
                function: BuiltinFunction,
            ) -> Option<Self> {
                let tag: usize = match (format, function) {
                    $((FloatFormat::F32, BuiltinFunction::$binary32) => $tag,)+
                    $((FloatFormat::F64, BuiltinFunction::$binary64) => $tag,)+
                    _ => return None,
                };
                Some(Self::ALL[tag])
            }
        }
    };
}

float_builtins! {
    0 => minimum(2, Float, FloatMinimum, FloatMinimum),
    1 => maximum(2, Float, FloatMaximum, FloatMaximum),
    2 => square_root(1, Float, FloatSquareRoot, FloatSquareRoot),
    3 => multiply_then_add(3, Float, FloatMultiplyThenAddF32, FloatMultiplyThenAddF64),
    4 => fused_multiply_add(3, Float, FloatFusedMultiplyAddF32, FloatFusedMultiplyAddF64),
    5 => is_nan(1, Boolean, FloatIsNan, FloatIsNan),
    6 => is_finite(1, Boolean, FloatIsFinite, FloatIsFinite),
    7 => is_infinite(1, Boolean, FloatIsInfinite, FloatIsInfinite),
    8 => is_normal(1, Boolean, FloatIsNormal, FloatIsNormal),
    9 => is_subnormal(1, Boolean, FloatIsSubnormal, FloatIsSubnormal),
    10 => classify(1, Class, FloatClassifyF32, FloatClassifyF64),
    11 => add_toward_zero(2, Float, FloatAddTowardZeroF32, FloatAddTowardZeroF64),
    12 => add_toward_positive(2, Float, FloatAddTowardPositiveF32, FloatAddTowardPositiveF64),
    13 => add_toward_negative(2, Float, FloatAddTowardNegativeF32, FloatAddTowardNegativeF64),
    14 => subtract_toward_zero(2, Float, FloatSubtractTowardZeroF32, FloatSubtractTowardZeroF64),
    15 => subtract_toward_positive(2, Float, FloatSubtractTowardPositiveF32, FloatSubtractTowardPositiveF64),
    16 => subtract_toward_negative(2, Float, FloatSubtractTowardNegativeF32, FloatSubtractTowardNegativeF64),
    17 => multiply_toward_zero(2, Float, FloatMultiplyTowardZeroF32, FloatMultiplyTowardZeroF64),
    18 => multiply_toward_positive(2, Float, FloatMultiplyTowardPositiveF32, FloatMultiplyTowardPositiveF64),
    19 => multiply_toward_negative(2, Float, FloatMultiplyTowardNegativeF32, FloatMultiplyTowardNegativeF64),
    20 => divide_toward_zero(2, Float, FloatDivideTowardZeroF32, FloatDivideTowardZeroF64),
    21 => divide_toward_positive(2, Float, FloatDivideTowardPositiveF32, FloatDivideTowardPositiveF64),
    22 => divide_toward_negative(2, Float, FloatDivideTowardNegativeF32, FloatDivideTowardNegativeF64),
    23 => square_root_toward_zero(1, Float, FloatSqrtTowardZeroF32, FloatSqrtTowardZeroF64),
    24 => square_root_toward_positive(1, Float, FloatSqrtTowardPositiveF32, FloatSqrtTowardPositiveF64),
    25 => square_root_toward_negative(1, Float, FloatSqrtTowardNegativeF32, FloatSqrtTowardNegativeF64),
    26 => fused_multiply_add_toward_zero(3, Float, FloatFusedMultiplyAddTowardZeroF32, FloatFusedMultiplyAddTowardZeroF64),
    27 => fused_multiply_add_toward_positive(3, Float, FloatFusedMultiplyAddTowardPositiveF32, FloatFusedMultiplyAddTowardPositiveF64),
    28 => fused_multiply_add_toward_negative(3, Float, FloatFusedMultiplyAddTowardNegativeF32, FloatFusedMultiplyAddTowardNegativeF64),
}

pub struct NumericSignature {
    pub operand: NumericType, // Common operand type required for all `operand_count` parameters.
    pub operand_count: usize, // Exact arity expected by `accepts`.
    pub result: NumericResult, // Expected return kind (`Primitive`, `Boolean`, or `FloatClass`).
    pub execution: NumericIntrinsic, // Intrinsic identity bound to this checked signature.
}

impl NumericSignature {
    pub fn accepts(
        &self,
        parameters: impl ExactSizeIterator<Item = Option<NumericType>>,
        result: Option<NumericResult>,
    ) -> bool {
        parameters.len() == self.operand_count
            && parameters
                .into_iter()
                .all(|parameter| parameter == Some(self.operand))
            && result == Some(self.result)
    }
}

impl NumericIntrinsic {
    const fn float_builtin(self) -> Option<FloatBuiltin> {
        let Self::Builtin { format, function } = self else {
            return None;
        };
        FloatBuiltin::from_builtin_function(format, function)
    }

    /// The Core member used for a same-format float operation.
    pub fn float_operation_name(self) -> Option<&'static str> {
        match self {
            Self::FloatBinary { operation, .. } => Some(operation.name()),
            Self::Negation(_) => Some("negate"),
            Self::Builtin { .. } => Some(self.float_builtin()?.name),
            Self::IntegerComparison { .. } | Self::Conversion { .. } => None,
        }
    }

    pub fn signature(self) -> Option<NumericSignature> {
        let float_type = |format| match format {
            FloatFormat::F32 => NumericType::F32,
            FloatFormat::F64 => NumericType::F64,
        };
        let (operand, operand_count, result) = match self {
            Self::Builtin { format, .. } => {
                let row = self.float_builtin()?;
                let operand = float_type(format);
                (
                    operand,
                    row.arity,
                    match row.result {
                        FloatResult::Float => NumericResult::Primitive(operand),
                        FloatResult::Boolean => NumericResult::Boolean,
                        FloatResult::Class => NumericResult::FloatClass,
                    },
                )
            }
            Self::FloatBinary { operation, format } => {
                let operand = float_type(format);
                let result = if matches!(
                    operation,
                    PrimitiveFloatBinaryOperation::Add
                        | PrimitiveFloatBinaryOperation::Subtract
                        | PrimitiveFloatBinaryOperation::Multiply
                        | PrimitiveFloatBinaryOperation::Divide
                ) {
                    NumericResult::Primitive(operand)
                } else {
                    NumericResult::Boolean
                };
                (operand, 2, result)
            }
            Self::IntegerComparison { integer_type, .. } => {
                if integer_type.is_float() {
                    return None;
                }
                (integer_type, 2, NumericResult::Boolean)
            }
            Self::Negation(format) => {
                let operand = float_type(format);
                (operand, 1, NumericResult::Primitive(operand))
            }
            Self::Conversion {
                source,
                target,
                domain,
            } => {
                // :ConversionEligibility
                // Conversions here strictly bridge distinct float/integer or float/float
                // types (never integer-to-integer or identity), never wrap, and allow
                // non-Exact policies only when converting into an integer carrier.
                if source == target
                    || (!source.is_float() && !target.is_float())
                    || (target.is_float() && domain != ArithmeticDomain::Exact)
                    || domain == ArithmeticDomain::Wrapping
                {
                    return None;
                }
                (source, 1, NumericResult::Primitive(target))
            }
        };
        Some(NumericSignature {
            operand,
            operand_count,
            result,
            execution: self,
        })
    }

    pub const ENCODED_SIZE: usize = 4 + 2 * NumericType::ENCODED_SIZE;
    const SECOND_TYPE_OFFSET: usize = 4 + NumericType::ENCODED_SIZE;

    // @Volatile: 24-byte wire layout `[kind, first, second, 0, type0(10B), type1(10B)]`
    // must stay in sync with `from_canonical_encoding` and Psi wire codecs; unused
    // trailing bytes must remain zero so decoding is canonical.
    pub fn canonical_encoding(self) -> Option<[u8; Self::ENCODED_SIZE]> {
        let format_tag = |format| match format {
            FloatFormat::F32 => 0,
            FloatFormat::F64 => 1,
        };
        let mut bytes = [0; Self::ENCODED_SIZE];
        let header = match self {
            Self::Builtin { format, function } => {
                let row = FloatBuiltin::from_builtin_function(format, function)?;
                [0, row.tag, format_tag(format), 0]
            }
            Self::FloatBinary { operation, format } => [
                1,
                primitive_float_operation_tag(operation),
                format_tag(format),
                0,
            ],
            Self::IntegerComparison {
                operation,
                integer_type,
            } => {
                if integer_type.is_float() {
                    return None;
                }
                bytes[4..Self::SECOND_TYPE_OFFSET]
                    .copy_from_slice(&integer_type.canonical_encoding());
                [
                    2,
                    primitive_integer_comparison_operation_tag(operation),
                    0,
                    0,
                ]
            }
            Self::Negation(format) => [3, format_tag(format), 0, 0],
            Self::Conversion {
                source,
                target,
                domain,
            } => {
                // :ConversionEligibility
                if source == target
                    || (!source.is_float() && !target.is_float())
                    || (target.is_float() && domain != ArithmeticDomain::Exact)
                    || domain == ArithmeticDomain::Wrapping
                {
                    return None;
                }
                bytes[4..Self::SECOND_TYPE_OFFSET].copy_from_slice(&source.canonical_encoding());
                bytes[Self::SECOND_TYPE_OFFSET..].copy_from_slice(&target.canonical_encoding());
                [
                    4,
                    match domain {
                        ArithmeticDomain::Exact => 0,
                        ArithmeticDomain::Wrapping => 1,
                        ArithmeticDomain::Saturating => 2,
                        ArithmeticDomain::Trapping => 3,
                    },
                    0,
                    0,
                ]
            }
        };
        bytes[..4].copy_from_slice(&header);
        Some(bytes)
    }

    pub fn from_canonical_encoding(bytes: [u8; Self::ENCODED_SIZE]) -> Option<Self> {
        let [kind, first, second, reserved]: [u8; 4] = bytes[..4].try_into().ok()?;
        if reserved != 0 {
            return None;
        }
        let format = |tag| match tag {
            0 => Some(FloatFormat::F32),
            1 => Some(FloatFormat::F64),
            _ => None,
        };
        let numeric = |offset| {
            NumericType::from_canonical_encoding(
                bytes[offset..offset + NumericType::ENCODED_SIZE]
                    .try_into()
                    .ok()?,
            )
        };
        match kind {
            0 => {
                if bytes[4..] != [0; Self::ENCODED_SIZE - 4] {
                    return None;
                }
                Some(
                    FloatBuiltin::ALL
                        .get(usize::from(first))?
                        .intrinsic(format(second)?),
                )
            }
            1 => {
                if bytes[4..] != [0; Self::ENCODED_SIZE - 4] {
                    return None;
                }
                Some(Self::FloatBinary {
                    operation: *PrimitiveFloatBinaryOperation::ALL.get(usize::from(first))?,
                    format: format(second)?,
                })
            }
            2 => {
                if second != 0
                    || bytes[Self::SECOND_TYPE_OFFSET..] != [0; NumericType::ENCODED_SIZE]
                {
                    return None;
                }
                let integer_type = numeric(4)?;
                if integer_type.is_float() {
                    return None;
                }
                Some(Self::IntegerComparison {
                    operation: *PrimitiveIntegerComparisonOperation::ALL.get(usize::from(first))?,
                    integer_type,
                })
            }
            3 => {
                if second != 0 || bytes[4..] != [0; Self::ENCODED_SIZE - 4] {
                    return None;
                }
                Some(Self::Negation(format(first)?))
            }
            4 => {
                if second != 0 {
                    return None;
                }
                let domain = match first {
                    0 => ArithmeticDomain::Exact,
                    1 => ArithmeticDomain::Wrapping,
                    2 => ArithmeticDomain::Saturating,
                    3 => ArithmeticDomain::Trapping,
                    _ => return None,
                };
                let source = numeric(4)?;
                let target = numeric(Self::SECOND_TYPE_OFFSET)?;
                // :ConversionEligibility
                if source == target
                    || (!source.is_float() && !target.is_float())
                    || (target.is_float() && domain != ArithmeticDomain::Exact)
                    || domain == ArithmeticDomain::Wrapping
                {
                    return None;
                }
                Some(Self::Conversion {
                    source,
                    target,
                    domain,
                })
            }
            _ => None,
        }
    }

    pub fn builtin_format(self) -> Option<FloatFormat> {
        match self {
            Self::Builtin { format, .. } => Some(format),
            Self::FloatBinary { .. }
            | Self::IntegerComparison { .. }
            | Self::Negation(_)
            | Self::Conversion { .. } => None,
        }
    }
}

#[cfg(test)]
mod tests;
