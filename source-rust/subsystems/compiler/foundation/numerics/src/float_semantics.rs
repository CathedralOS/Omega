// Support module for `numerics`: implements host-independent IEEE-754 floating-point
// meanings (`FloatMeaning`, `FloatSemantics`, `FloatFormat`) and the closed catalog
// of representation-free `FloatSemantics::<name>` operations and kernel discharge.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use crate::integer_carrier::FixedInteger;
use bignum::{BigInt, BigRational, ExactFloat, IeeeRounding};

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FloatSpecialValues {
    pub signed_zero: bool,
    pub subnormals: bool,
    pub infinity: bool,
    pub nan: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct FloatFormat {
    pub radix: u32,
    pub precision: u32,
    pub minimum_normal_exponent: i32,
    pub maximum_normal_exponent: i32,
    pub minimum_subnormal_exponent: i32,
    pub specials: FloatSpecialValues,
    pub rounds_to_nearest_ties_to_even: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RoundingDirection {
    NearestTiesToEven,
    TowardZero,
    TowardPositive,
    TowardNegative,
}

impl RoundingDirection {
    fn ieee(self) -> IeeeRounding {
        match self {
            Self::NearestTiesToEven => IeeeRounding::NearestTiesToEven,
            Self::TowardZero => IeeeRounding::TowardZero,
            Self::TowardPositive => IeeeRounding::TowardPositive,
            Self::TowardNegative => IeeeRounding::TowardNegative,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatClass {
    NaN,
    Infinity { negative: bool },
    Normal { negative: bool },
    Subnormal { negative: bool },
    Zero { negative: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatToIntegerError {
    NonFinite,
    OutOfRange,
    MaterializationLimit {
        required_bits: u64,
        maximum_bits: u64,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatPolicyTrap {
    NaNResult,
    InfinityResult,
}

impl FloatPolicyTrap {
    pub fn label(&self) -> &'static str {
        match self {
            Self::NaNResult => "NaN",
            Self::InfinityResult => "infinity",
        }
    }
}

impl FloatFormat {
    pub const BINARY32: Self = Self {
        radix: 2,
        precision: 24,
        minimum_normal_exponent: -126,
        maximum_normal_exponent: 127,
        minimum_subnormal_exponent: -149,
        specials: FloatSpecialValues {
            signed_zero: true,
            subnormals: true,
            infinity: true,
            nan: true,
        },
        rounds_to_nearest_ties_to_even: true,
    };

    pub const BINARY64: Self = Self {
        radix: 2,
        precision: 53,
        minimum_normal_exponent: -1022,
        maximum_normal_exponent: 1023,
        minimum_subnormal_exponent: -1074,
        specials: FloatSpecialValues {
            signed_zero: true,
            subnormals: true,
            infinity: true,
            nan: true,
        },
        rounds_to_nearest_ties_to_even: true,
    };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FloatMeaning {
    FiniteNonZero(BigRational),
    Zero { negative: bool },
    Infinity { negative: bool },
    NaN,
}

macro_rules! rounded_binary {
    ($operation:expr; $($name:ident => $direction:ident),+ $(,)?) => {$(
        pub fn $name(
            format: FloatFormat,
            left: &FloatMeaning,
            right: &FloatMeaning,
        ) -> FloatMeaning {
            Self::round_binary_directed(format, left, right, $operation, RoundingDirection::$direction)
        }
    )+};
}

macro_rules! rounded_fused {
    ($($name:ident => $direction:ident),+ $(,)?) => {$(
        pub fn $name(
            format: FloatFormat,
            left: &FloatMeaning,
            right: &FloatMeaning,
            addend: &FloatMeaning,
        ) -> FloatMeaning {
            Self::fused_multiply_add_directed(
                format,
                left,
                right,
                addend,
                RoundingDirection::$direction,
            )
        }
    )+};
}

impl FloatMeaning {
    pub fn from_f32(value: f32) -> Self {
        Self::from_exact(ExactFloat::from_f32(value))
    }

    pub fn from_f64(value: f64) -> Self {
        Self::from_exact(ExactFloat::from_f64(value))
    }

    pub fn to_f32(&self) -> f32 {
        self.to_exact().to_f32()
    }

    pub fn to_f64(&self) -> f64 {
        self.to_exact().to_f64()
    }

    pub fn is_finite(&self) -> bool {
        matches!(self, Self::FiniteNonZero(_) | Self::Zero { .. })
    }

    pub fn is_nan(&self) -> bool {
        matches!(self, Self::NaN)
    }

    pub fn is_infinite(&self) -> bool {
        matches!(self, Self::Infinity { .. })
    }

    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Zero { .. })
    }

    pub fn is_negative(&self) -> bool {
        match self {
            Self::FiniteNonZero(value) => value.is_negative(),
            Self::Zero { negative } | Self::Infinity { negative } => *negative,
            Self::NaN => false,
        }
    }

    fn from_exact(value: ExactFloat) -> Self {
        match value {
            ExactFloat::Finite(value) if value.is_zero() => Self::Zero {
                negative: value.is_negative(),
            },
            ExactFloat::Finite(value) => Self::FiniteNonZero(value),
            ExactFloat::Infinity { negative } => Self::Infinity { negative },
            ExactFloat::NaN => Self::NaN,
        }
    }

    fn to_exact(&self) -> ExactFloat {
        match self {
            Self::FiniteNonZero(value) => ExactFloat::Finite(value.clone()),
            Self::Zero { negative } => ExactFloat::from_f64(if *negative { -0.0 } else { 0.0 }),
            Self::Infinity { negative } => ExactFloat::Infinity {
                negative: *negative,
            },
            Self::NaN => ExactFloat::NaN,
        }
    }
}

pub struct FloatSemantics;

impl FloatSemantics {
    pub fn from_decimal(format: FloatFormat, text: &str) -> Option<FloatMeaning> {
        let (overflow_sci_exp, underflow_sci_exp) = if format == FloatFormat::BINARY32 {
            (40, -48)
        } else if format == FloatFormat::BINARY64 {
            (310, -326)
        } else {
            return Some(Self::round_exact(
                format,
                ExactFloat::from_decimal_str(text)?,
            ));
        };
        Some(Self::round_exact(
            format,
            ExactFloat::from_decimal_str_for_ieee_rounding(
                text,
                overflow_sci_exp,
                underflow_sci_exp,
            )?,
        ))
    }

    pub fn round_exact(format: FloatFormat, value: ExactFloat) -> FloatMeaning {
        Self::round_exact_directed(format, value, RoundingDirection::NearestTiesToEven)
    }

    pub fn round_exact_directed(
        format: FloatFormat,
        value: ExactFloat,
        direction: RoundingDirection,
    ) -> FloatMeaning {
        if format == FloatFormat::BINARY32 {
            FloatMeaning::from_f32(value.to_f32_with_rounding(direction.ieee()))
        } else if format == FloatFormat::BINARY64 {
            FloatMeaning::from_f64(value.to_f64_with_rounding(direction.ieee()))
        } else {
            panic!("unsupported floating-point format record: {format:?}")
        }
    }

    pub fn convert(format: FloatFormat, value: &FloatMeaning) -> FloatMeaning {
        Self::round_exact(format, value.to_exact())
    }

    pub fn add(format: FloatFormat, left: &FloatMeaning, right: &FloatMeaning) -> FloatMeaning {
        Self::round_exact(format, left.to_exact().add(&right.to_exact()))
    }
    rounded_binary! { ExactFloat::add_with_rounding;
        add_toward_zero => TowardZero,
        add_toward_positive => TowardPositive,
        add_toward_negative => TowardNegative,
    }
    rounded_binary! { ExactFloat::sub_with_rounding;
        subtract_toward_zero => TowardZero,
        subtract_toward_positive => TowardPositive,
        subtract_toward_negative => TowardNegative,
    }
    rounded_binary! { |left, right, _| left.mul(right);
        multiply_toward_zero => TowardZero,
        multiply_toward_positive => TowardPositive,
        multiply_toward_negative => TowardNegative,
    }
    rounded_binary! { |left, right, _| left.div(right);
        divide_toward_zero => TowardZero,
        divide_toward_positive => TowardPositive,
        divide_toward_negative => TowardNegative,
    }

    pub fn from_integer(format: FloatFormat, value: &BigInt) -> FloatMeaning {
        Self::round_exact(
            format,
            ExactFloat::Finite(BigRational::from_integer(value.clone())),
        )
    }

    pub fn from_integer_toward_zero(format: FloatFormat, value: &BigInt) -> FloatMeaning {
        Self::from_integer_directed(format, value, RoundingDirection::TowardZero)
    }

    pub fn to_integer_exact(
        value: &FloatMeaning,
        target: FixedInteger,
    ) -> Result<BigInt, FloatToIntegerError> {
        Self::checked_integer_result(value, target)
    }

    pub fn to_integer_trapping(
        value: &FloatMeaning,
        target: FixedInteger,
    ) -> Result<BigInt, FloatToIntegerError> {
        Self::checked_integer_result(value, target)
    }

    /// Builds a saturation endpoint only within the caller's endpoint bit budget.
    pub fn to_integer_saturating(
        value: &FloatMeaning,
        target: FixedInteger,
        maximum_bits: u64,
    ) -> Result<BigInt, FloatToIntegerError> {
        let truncated = match value {
            FloatMeaning::NaN | FloatMeaning::Zero { .. } => return Ok(BigInt::zero()),
            FloatMeaning::Infinity { negative } => {
                return Self::integer_endpoint(target, *negative, maximum_bits);
            }
            FloatMeaning::FiniteNonZero(value) => value.truncate_to_integer(),
        };
        if target.admits(&truncated) {
            Ok(truncated)
        } else {
            Self::integer_endpoint(target, truncated.is_negative(), maximum_bits)
        }
    }

    pub fn subtract(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
    ) -> FloatMeaning {
        Self::round_exact(format, left.to_exact().sub(&right.to_exact()))
    }

    pub fn multiply(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
    ) -> FloatMeaning {
        Self::round_exact(format, left.to_exact().mul(&right.to_exact()))
    }

    pub fn divide(format: FloatFormat, left: &FloatMeaning, right: &FloatMeaning) -> FloatMeaning {
        Self::round_exact(format, left.to_exact().div(&right.to_exact()))
    }

    pub fn negate(format: FloatFormat, value: &FloatMeaning) -> FloatMeaning {
        match value {
            FloatMeaning::NaN => FloatMeaning::NaN,
            FloatMeaning::Infinity { negative } => FloatMeaning::Infinity {
                negative: !negative,
            },
            FloatMeaning::Zero { negative } => FloatMeaning::Zero {
                negative: !negative,
            },
            FloatMeaning::FiniteNonZero(_) => Self::round_exact(format, value.to_exact().negate()),
        }
    }

    pub fn square_root(format: FloatFormat, value: &FloatMeaning) -> FloatMeaning {
        Self::square_root_directed(format, value, RoundingDirection::NearestTiesToEven)
    }

    pub fn square_root_toward_zero(format: FloatFormat, value: &FloatMeaning) -> FloatMeaning {
        Self::square_root_directed(format, value, RoundingDirection::TowardZero)
    }

    pub fn square_root_toward_positive(format: FloatFormat, value: &FloatMeaning) -> FloatMeaning {
        Self::square_root_directed(format, value, RoundingDirection::TowardPositive)
    }

    pub fn square_root_toward_negative(format: FloatFormat, value: &FloatMeaning) -> FloatMeaning {
        Self::square_root_directed(format, value, RoundingDirection::TowardNegative)
    }

    pub fn multiply_then_add(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
        addend: &FloatMeaning,
    ) -> FloatMeaning {
        let product = Self::multiply(format, left, right);
        Self::add(format, &product, addend)
    }

    pub fn fused_multiply_add(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
        addend: &FloatMeaning,
    ) -> FloatMeaning {
        let exact_product = left.to_exact().mul(&right.to_exact());
        Self::round_exact(format, exact_product.add(&addend.to_exact()))
    }
    rounded_fused! {
        fused_multiply_add_toward_zero => TowardZero,
        fused_multiply_add_toward_positive => TowardPositive,
        fused_multiply_add_toward_negative => TowardNegative,
    }

    pub fn classify(format: FloatFormat, value: &FloatMeaning) -> FloatClass {
        match value {
            FloatMeaning::NaN => FloatClass::NaN,
            FloatMeaning::Infinity { negative } => FloatClass::Infinity {
                negative: *negative,
            },
            FloatMeaning::Zero { negative } => FloatClass::Zero {
                negative: *negative,
            },
            FloatMeaning::FiniteNonZero(_) => {
                let (subnormal, negative) = if format == FloatFormat::BINARY32 {
                    let value = value.to_f32();
                    (value.is_subnormal(), value.is_sign_negative())
                } else if format == FloatFormat::BINARY64 {
                    let value = value.to_f64();
                    (value.is_subnormal(), value.is_sign_negative())
                } else {
                    panic!("unsupported floating-point format record: {format:?}")
                };
                if subnormal {
                    FloatClass::Subnormal { negative }
                } else {
                    FloatClass::Normal { negative }
                }
            }
        }
    }

    pub fn is_finite(value: &FloatMeaning) -> bool {
        value.is_finite()
    }

    pub fn is_nan(value: &FloatMeaning) -> bool {
        value.is_nan()
    }

    pub fn is_infinite(value: &FloatMeaning) -> bool {
        value.is_infinite()
    }

    pub fn is_normal(format: FloatFormat, value: &FloatMeaning) -> bool {
        matches!(Self::classify(format, value), FloatClass::Normal { .. })
    }

    pub fn is_subnormal(format: FloatFormat, value: &FloatMeaning) -> bool {
        matches!(Self::classify(format, value), FloatClass::Subnormal { .. })
    }

    pub fn apply_trapping_policy(result: FloatMeaning) -> Result<FloatMeaning, FloatPolicyTrap> {
        match result {
            FloatMeaning::NaN => Err(FloatPolicyTrap::NaNResult),
            FloatMeaning::Infinity { .. } => Err(FloatPolicyTrap::InfinityResult),
            finite @ (FloatMeaning::FiniteNonZero(_) | FloatMeaning::Zero { .. }) => Ok(finite),
        }
    }

    pub fn apply_saturating_policy(
        format: FloatFormat,
        operands: &[&FloatMeaning],
        result: FloatMeaning,
    ) -> FloatMeaning {
        if result.is_infinite() && operands.iter().all(|operand| operand.is_finite()) {
            Self::maximum_finite(format, result.is_negative())
        } else {
            result
        }
    }

    pub fn apply_saturating_divide_policy(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
        result: FloatMeaning,
    ) -> FloatMeaning {
        if right.is_zero() {
            result
        } else {
            Self::apply_saturating_policy(format, &[left, right], result)
        }
    }

    fn partial_cmp_meaning(left: &FloatMeaning, right: &FloatMeaning) -> Option<Ordering> {
        match (left, right) {
            (FloatMeaning::NaN, _) | (_, FloatMeaning::NaN) => None,
            (FloatMeaning::Zero { .. }, FloatMeaning::Zero { .. }) => Some(Ordering::Equal),
            (
                FloatMeaning::Infinity { negative: left },
                FloatMeaning::Infinity { negative: right },
            ) => Some(right.cmp(left)),
            (FloatMeaning::Infinity { negative }, _) => Some(if *negative {
                Ordering::Less
            } else {
                Ordering::Greater
            }),
            (_, FloatMeaning::Infinity { negative }) => Some(if *negative {
                Ordering::Greater
            } else {
                Ordering::Less
            }),
            (FloatMeaning::FiniteNonZero(left), FloatMeaning::FiniteNonZero(right)) => {
                Some(left.cmp_value(right))
            }
            (FloatMeaning::FiniteNonZero(left), FloatMeaning::Zero { .. }) => {
                Some(if left.is_negative() {
                    Ordering::Less
                } else {
                    Ordering::Greater
                })
            }
            (FloatMeaning::Zero { .. }, FloatMeaning::FiniteNonZero(right)) => {
                Some(if right.is_negative() {
                    Ordering::Greater
                } else {
                    Ordering::Less
                })
            }
        }
    }

    pub fn equal(left: &FloatMeaning, right: &FloatMeaning) -> bool {
        Self::partial_cmp_meaning(left, right) == Some(Ordering::Equal)
    }

    pub fn not_equal(left: &FloatMeaning, right: &FloatMeaning) -> bool {
        !Self::equal(left, right)
    }

    pub fn less(left: &FloatMeaning, right: &FloatMeaning) -> bool {
        Self::partial_cmp_meaning(left, right) == Some(Ordering::Less)
    }

    pub fn less_or_equal(left: &FloatMeaning, right: &FloatMeaning) -> bool {
        matches!(
            Self::partial_cmp_meaning(left, right),
            Some(Ordering::Less | Ordering::Equal)
        )
    }

    pub fn greater(left: &FloatMeaning, right: &FloatMeaning) -> bool {
        Self::partial_cmp_meaning(left, right) == Some(Ordering::Greater)
    }

    pub fn greater_or_equal(left: &FloatMeaning, right: &FloatMeaning) -> bool {
        matches!(
            Self::partial_cmp_meaning(left, right),
            Some(Ordering::Greater | Ordering::Equal)
        )
    }

    pub fn maximum_finite(format: FloatFormat, negative: bool) -> FloatMeaning {
        if format == FloatFormat::BINARY32 {
            let sign = if negative { 0x8000_0000 } else { 0 };
            FloatMeaning::from_f32(f32::from_bits(sign | 0x7f7f_ffff))
        } else if format == FloatFormat::BINARY64 {
            let sign = if negative { 0x8000_0000_0000_0000 } else { 0 };
            FloatMeaning::from_f64(f64::from_bits(sign | 0x7fef_ffff_ffff_ffff))
        } else {
            panic!("unsupported floating-point format record: {format:?}")
        }
    }

    pub fn minimum(left: &FloatMeaning, right: &FloatMeaning) -> FloatMeaning {
        if Self::less(left, right) {
            left.clone()
        } else {
            right.clone()
        }
    }

    pub fn maximum(left: &FloatMeaning, right: &FloatMeaning) -> FloatMeaning {
        if Self::greater(left, right) {
            left.clone()
        } else {
            right.clone()
        }
    }

    fn round_binary_directed(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
        operation: fn(&ExactFloat, &ExactFloat, IeeeRounding) -> ExactFloat,
        direction: RoundingDirection,
    ) -> FloatMeaning {
        let exact = operation(&left.to_exact(), &right.to_exact(), direction.ieee());
        Self::round_exact_directed(format, exact, direction)
    }

    fn from_integer_directed(
        format: FloatFormat,
        value: &BigInt,
        direction: RoundingDirection,
    ) -> FloatMeaning {
        Self::round_exact_directed(
            format,
            ExactFloat::Finite(BigRational::from_integer(value.clone())),
            direction,
        )
    }

    // Only saturation needs a carrier endpoint; range checking itself never builds one.
    fn integer_endpoint(
        target: FixedInteger,
        minimum: bool,
        maximum_bits: u64,
    ) -> Result<BigInt, FloatToIntegerError> {
        if minimum && !target.is_signed() {
            return Ok(BigInt::zero());
        }
        let exponent = target.width() - u64::from(target.is_signed());
        let required_bits = if minimum { target.width() } else { exponent };
        if required_bits > maximum_bits || usize::try_from(exponent).is_err() {
            return Err(FloatToIntegerError::MaterializationLimit {
                required_bits,
                maximum_bits,
            });
        }
        if required_bits == 0 {
            return Ok(BigInt::zero());
        }
        let power = BigInt::from_u64(1).shl_bits(exponent as usize);
        Ok(if minimum {
            power.negate()
        } else {
            power.sub(&BigInt::from_u64(1))
        })
    }

    fn checked_integer_result(
        value: &FloatMeaning,
        target: FixedInteger,
    ) -> Result<BigInt, FloatToIntegerError> {
        let truncated = match value {
            FloatMeaning::FiniteNonZero(value) => value.truncate_to_integer(),
            FloatMeaning::Zero { .. } => BigInt::zero(),
            FloatMeaning::Infinity { .. } | FloatMeaning::NaN => {
                return Err(FloatToIntegerError::NonFinite);
            }
        };
        if !target.admits(&truncated) {
            Err(FloatToIntegerError::OutOfRange)
        } else {
            Ok(truncated)
        }
    }

    fn square_root_directed(
        format: FloatFormat,
        value: &FloatMeaning,
        direction: RoundingDirection,
    ) -> FloatMeaning {
        let input = match value {
            FloatMeaning::NaN | FloatMeaning::Infinity { negative: true } => {
                return FloatMeaning::NaN;
            }
            FloatMeaning::Infinity { negative: false } => {
                return FloatMeaning::Infinity { negative: false };
            }
            FloatMeaning::Zero { negative } => {
                return FloatMeaning::Zero {
                    negative: *negative,
                };
            }
            FloatMeaning::FiniteNonZero(value) if value.is_negative() => {
                return FloatMeaning::NaN;
            }
            FloatMeaning::FiniteNonZero(value) => value,
        };

        if format == FloatFormat::BINARY32 {
            let bits = correctly_rounded_square_root_bits(
                input,
                u64::from(f32::MAX.to_bits()),
                |bits| match ExactFloat::from_f32(f32::from_bits(bits as u32)) {
                    ExactFloat::Finite(value) => value,
                    ExactFloat::Infinity { .. } | ExactFloat::NaN => {
                        unreachable!("positive finite binary32 bits decode to a rational")
                    }
                },
                direction,
            );
            FloatMeaning::from_f32(f32::from_bits(bits as u32))
        } else if format == FloatFormat::BINARY64 {
            let bits = correctly_rounded_square_root_bits(
                input,
                f64::MAX.to_bits(),
                |bits| match ExactFloat::from_f64(f64::from_bits(bits)) {
                    ExactFloat::Finite(value) => value,
                    ExactFloat::Infinity { .. } | ExactFloat::NaN => {
                        unreachable!("positive finite binary64 bits decode to a rational")
                    }
                },
                direction,
            );
            FloatMeaning::from_f64(f64::from_bits(bits))
        } else {
            panic!("unsupported floating-point format record: {format:?}")
        }
    }

    fn fused_multiply_add_directed(
        format: FloatFormat,
        left: &FloatMeaning,
        right: &FloatMeaning,
        addend: &FloatMeaning,
        direction: RoundingDirection,
    ) -> FloatMeaning {
        let exact_product = left.to_exact().mul(&right.to_exact());
        Self::round_exact_directed(
            format,
            exact_product.add_with_rounding(&addend.to_exact(), direction.ieee()),
            direction,
        )
    }
}

// Binary-searches over IEEE positive-finite bit patterns (which are order-preserving
// as unsigned integers) to find the exact floor `lower`, then decides nearest-even
// midpoint ties by comparing `4 * input` against `(floor + ceiling)^2` in exact
// rationals so we never rely on host `f32::sqrt`/`f64::sqrt`.
fn correctly_rounded_square_root_bits(
    input: &BigRational,
    maximum_finite_bits: u64,
    decode: impl Fn(u64) -> BigRational,
    direction: RoundingDirection,
) -> u64 {
    let mut lower = 0u64;
    let mut upper = maximum_finite_bits;
    while lower < upper {
        let middle = lower + (upper - lower).div_ceil(2);
        let candidate = decode(middle);
        if candidate.mul(&candidate).cmp_value(input) != Ordering::Greater {
            lower = middle;
        } else {
            upper = middle - 1;
        }
    }

    let floor = decode(lower);
    if floor.mul(&floor).cmp_value(input) == Ordering::Equal {
        return lower;
    }
    let ceiling_bits = lower + 1;
    if matches!(
        direction,
        RoundingDirection::TowardZero | RoundingDirection::TowardNegative
    ) {
        return lower;
    }
    if direction == RoundingDirection::TowardPositive {
        return ceiling_bits;
    }

    let ceiling = decode(ceiling_bits);
    let four_input = input.mul(&BigRational::from_integer(BigInt::from_u64(4)));
    let sum = floor.add(&ceiling);
    match four_input.cmp_value(&sum.mul(&sum)) {
        Ordering::Less => lower,
        Ordering::Greater => ceiling_bits,
        Ordering::Equal if lower & 1 == 0 => lower,
        Ordering::Equal => ceiling_bits,
    }
}

pub const FLOAT_SEMANTICS_CATALOG_VERSION: u16 = 2;
pub const FLOAT_SEMANTICS_NAMESPACE: &str = "FloatSemantics";
const FLOAT_SEMANTICS_CONTRACT_DOMAIN: &[u8] = b"psi-float-semantics-contract\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatSemanticValueKind {
    Format,
    Meaning,
    Class,
    Bool,
    Integer(FixedInteger),
}

impl FloatSemanticValueKind {
    pub fn from_spelling(spelling: &str) -> Option<Self> {
        Some(match spelling {
            "FloatFormat" => Self::Format,
            "FloatMeaning" => Self::Meaning,
            "FloatClass" => Self::Class,
            "bool" => Self::Bool,
            other => Self::Integer(FixedInteger::from_decimal_spelling(other)?),
        })
    }
}

impl fmt::Display for FloatSemanticValueKind {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Format => formatter.write_str("FloatFormat"),
            Self::Meaning => formatter.write_str("FloatMeaning"),
            Self::Class => formatter.write_str("FloatClass"),
            Self::Bool => formatter.write_str("bool"),
            Self::Integer(carrier) => carrier.fmt(formatter),
        }
    }
}

/// Conversion identity retains the carrier, not an index into a finite width roster.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub enum FloatSemanticOperationIdentity {
    Fixed(u8),
    FromInteger(FixedInteger),
    ToIntegerExact(FixedInteger),
    ToIntegerSaturating(FixedInteger),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FloatSemanticName {
    Fixed(&'static str),
    FromInteger,
    ToIntegerExact(FixedInteger),
    ToIntegerSaturating(FixedInteger),
}

impl fmt::Display for FloatSemanticName {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Fixed(name) => formatter.write_str(name),
            Self::FromInteger => formatter.write_str("from_integer"),
            Self::ToIntegerExact(carrier) => write!(formatter, "to_{carrier}"),
            Self::ToIntegerSaturating(carrier) => write!(formatter, "to_{carrier}_saturating"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct FloatSemanticContractIdentity {
    pub operation: FloatSemanticOperationIdentity, // Closed catalog index or width-parameterized integer conversion identity.
    pub catalog_version: u16,                      // Must match `FLOAT_SEMANTICS_CATALOG_VERSION`.
    pub commitment: [u8; 32], // Domain-separated digest over version, canonical name, parameter kinds, and result kind.
}

#[derive(Debug, Clone, Copy)]
pub struct FloatSemanticOperation {
    pub name: FloatSemanticName,
    parameters: [FloatSemanticValueKind; 4], // Only `parameters[..parameter_count]` are live; trailing slots hold dummy `Meaning`.
    parameter_count: u8,                     // Number of active parameter kinds (1..=4).
    pub result: FloatSemanticValueKind,
    kernel: FloatSemanticKernel,
}

impl PartialEq for FloatSemanticOperation {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
            && self.parameters() == other.parameters()
            && self.result == other.result
    }
}

impl Eq for FloatSemanticOperation {}

impl PartialOrd for FloatSemanticOperation {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FloatSemanticOperation {
    fn cmp(&self, other: &Self) -> Ordering {
        self.name
            .cmp(&other.name)
            .then_with(|| self.parameters().cmp(other.parameters()))
            .then_with(|| self.result.cmp(&other.result))
    }
}

impl Hash for FloatSemanticOperation {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.name.hash(state);
        self.parameters().hash(state);
        self.result.hash(state);
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum FloatSemanticOperand {
    Format(FloatFormat),
    Meaning(FloatMeaning),
    Integer(BigInt),
}

#[derive(Debug, Clone, PartialEq)]
pub enum FloatSemanticResult {
    Meaning(FloatMeaning),
    Class(FloatClass),
    Bool(bool),
    Integer(BigInt),
}

#[derive(Debug, Clone, PartialEq)]
pub struct FloatSemanticDischarge {
    pub contract: FloatSemanticContractIdentity,
    pub result: FloatSemanticResult,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatSemanticEvaluationError {
    OperandSignatureMismatch,
    UnsupportedApplication,
    IntegerConversion(FloatToIntegerError),
    ResultSignatureMismatch,
}

#[derive(Debug, Clone, Copy)]
pub enum FloatSemanticKernel {
    BinaryMeaning(fn(FloatFormat, &FloatMeaning, &FloatMeaning) -> FloatMeaning),
    UnaryMeaning(fn(FloatFormat, &FloatMeaning) -> FloatMeaning),
    TernaryMeaning(fn(FloatFormat, &FloatMeaning, &FloatMeaning, &FloatMeaning) -> FloatMeaning),
    FromInteger(fn(FloatFormat, &BigInt) -> FloatMeaning),
    ToIntegerExact,
    ToIntegerSaturating,
    PairMeaning(fn(&FloatMeaning, &FloatMeaning) -> FloatMeaning),
    PairBool(FloatSemanticComparison),
    UnaryClass(fn(FloatFormat, &FloatMeaning) -> FloatClass),
    SinglePredicate(FloatSemanticPredicate),
    UnaryBool(fn(FloatFormat, &FloatMeaning) -> bool),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatSemanticComparison {
    Equal,
    NotEqual,
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
}

impl FloatSemanticComparison {
    fn evaluate(self, left: &FloatMeaning, right: &FloatMeaning) -> bool {
        match self {
            Self::Equal => FloatSemantics::equal(left, right),
            Self::NotEqual => FloatSemantics::not_equal(left, right),
            Self::Less => FloatSemantics::less(left, right),
            Self::LessOrEqual => FloatSemantics::less_or_equal(left, right),
            Self::Greater => FloatSemantics::greater(left, right),
            Self::GreaterOrEqual => FloatSemantics::greater_or_equal(left, right),
        }
    }

    pub const fn unordered_truth(self) -> bool {
        matches!(self, Self::NotEqual)
    }

    pub const fn same_meaning_truth(self, nan: Option<bool>) -> Option<bool> {
        match self {
            Self::Less | Self::Greater => Some(false),
            Self::Equal | Self::NotEqual | Self::LessOrEqual | Self::GreaterOrEqual => match nan {
                Some(true) => Some(self.unordered_truth()),
                Some(false) => Some(!matches!(self, Self::NotEqual)),
                None => None,
            },
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FloatSemanticPredicate {
    Finite,
    NaN,
    Infinite,
}

impl FloatSemanticPredicate {
    fn evaluate(self, value: &FloatMeaning) -> bool {
        match self {
            Self::Finite => FloatSemantics::is_finite(value),
            Self::NaN => FloatSemantics::is_nan(value),
            Self::Infinite => FloatSemantics::is_infinite(value),
        }
    }

    fn ordered_interval(self, minimum: &FloatMeaning, maximum: &FloatMeaning) -> Option<bool> {
        if !FloatSemantics::less_or_equal(minimum, maximum) {
            return None;
        }
        match self {
            Self::NaN => Some(false),
            Self::Finite | Self::Infinite => {
                if minimum.is_finite() && maximum.is_finite() {
                    Some(self == Self::Finite)
                } else if minimum == maximum {
                    Some(self.evaluate(minimum))
                } else {
                    None
                }
            }
        }
    }
}

impl FloatSemanticOperand {
    fn matches_kind(&self, kind: FloatSemanticValueKind) -> bool {
        match (self, kind) {
            (Self::Format(format), FloatSemanticValueKind::Format) => {
                *format == FloatFormat::BINARY32 || *format == FloatFormat::BINARY64
            }
            (Self::Meaning(_), FloatSemanticValueKind::Meaning) => true,
            (Self::Integer(value), FloatSemanticValueKind::Integer(carrier)) => {
                carrier.admits(value)
            }
            _ => false,
        }
    }

    fn as_format(&self) -> Option<FloatFormat> {
        match self {
            Self::Format(format) => Some(*format),
            Self::Meaning(_) | Self::Integer(_) => None,
        }
    }

    fn as_meaning(&self) -> Option<&FloatMeaning> {
        match self {
            Self::Meaning(meaning) => Some(meaning),
            Self::Format(_) | Self::Integer(_) => None,
        }
    }

    fn as_integer(&self) -> Option<&BigInt> {
        match self {
            Self::Integer(value) => Some(value),
            Self::Format(_) | Self::Meaning(_) => None,
        }
    }
}

impl FloatSemanticResult {
    fn matches_kind(&self, kind: FloatSemanticValueKind) -> bool {
        match (self, kind) {
            (Self::Meaning(_), FloatSemanticValueKind::Meaning) => true,
            (Self::Class(_), FloatSemanticValueKind::Class) => true,
            (Self::Bool(_), FloatSemanticValueKind::Bool) => true,
            (Self::Integer(value), FloatSemanticValueKind::Integer(carrier)) => {
                carrier.admits(value)
            }
            _ => false,
        }
    }
}

impl FloatSemanticKernel {
    fn evaluate(
        self,
        result_kind: FloatSemanticValueKind,
        arguments: &[FloatSemanticOperand],
        maximum_endpoint_bits: u64,
    ) -> Result<FloatSemanticResult, FloatSemanticEvaluationError> {
        if matches!(self, Self::ToIntegerExact | Self::ToIntegerSaturating) {
            let [FloatSemanticOperand::Meaning(value)] = arguments else {
                return Err(FloatSemanticEvaluationError::OperandSignatureMismatch);
            };
            let FloatSemanticValueKind::Integer(carrier) = result_kind else {
                return Err(FloatSemanticEvaluationError::ResultSignatureMismatch);
            };
            let converted = if matches!(self, Self::ToIntegerExact) {
                FloatSemantics::to_integer_exact(value, carrier)
            } else {
                FloatSemantics::to_integer_saturating(value, carrier, maximum_endpoint_bits)
            };
            return converted
                .map(FloatSemanticResult::Integer)
                .map_err(FloatSemanticEvaluationError::IntegerConversion);
        }
        let result = (|| match self {
            Self::BinaryMeaning(kernel) => {
                let [format, left, right] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Meaning(kernel(
                    format.as_format()?,
                    left.as_meaning()?,
                    right.as_meaning()?,
                )))
            }
            Self::UnaryMeaning(kernel) => {
                let [format, value] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Meaning(kernel(
                    format.as_format()?,
                    value.as_meaning()?,
                )))
            }
            Self::TernaryMeaning(kernel) => {
                let [format, left, right, addend] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Meaning(kernel(
                    format.as_format()?,
                    left.as_meaning()?,
                    right.as_meaning()?,
                    addend.as_meaning()?,
                )))
            }
            Self::FromInteger(kernel) => {
                let [format, value] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Meaning(kernel(
                    format.as_format()?,
                    value.as_integer()?,
                )))
            }
            Self::ToIntegerExact | Self::ToIntegerSaturating => None,
            Self::PairMeaning(kernel) => {
                let [left, right] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Meaning(kernel(
                    left.as_meaning()?,
                    right.as_meaning()?,
                )))
            }
            Self::PairBool(kernel) => {
                let [left, right] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Bool(
                    kernel.evaluate(left.as_meaning()?, right.as_meaning()?),
                ))
            }
            Self::UnaryClass(kernel) => {
                let [format, value] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Class(kernel(
                    format.as_format()?,
                    value.as_meaning()?,
                )))
            }
            Self::SinglePredicate(predicate) => {
                let [value] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Bool(
                    predicate.evaluate(value.as_meaning()?),
                ))
            }
            Self::UnaryBool(kernel) => {
                let [format, value] = arguments else {
                    return None;
                };
                Some(FloatSemanticResult::Bool(kernel(
                    format.as_format()?,
                    value.as_meaning()?,
                )))
            }
        })();
        result.ok_or(FloatSemanticEvaluationError::UnsupportedApplication)
    }
}

use FloatSemanticKernel::{
    BinaryMeaning, FromInteger, PairBool, PairMeaning, SinglePredicate, TernaryMeaning,
    ToIntegerExact, ToIntegerSaturating, UnaryBool, UnaryClass, UnaryMeaning,
};
use FloatSemanticValueKind::{Bool, Class, Format, Meaning};

const fn integer(carrier: FixedInteger) -> FloatSemanticValueKind {
    FloatSemanticValueKind::Integer(carrier)
}

const fn row(
    name: &'static str,
    parameters: &'static [FloatSemanticValueKind],
    result: FloatSemanticValueKind,
    kernel: FloatSemanticKernel,
) -> FloatSemanticOperation {
    let mut retained = [Meaning; 4];
    let mut index = 0;
    while index < parameters.len() {
        retained[index] = parameters[index];
        index += 1;
    }
    FloatSemanticOperation {
        name: FloatSemanticName::Fixed(name),
        parameters: retained,
        parameter_count: parameters.len() as u8,
        result,
        kernel,
    }
}

const BINARY: &[FloatSemanticValueKind] = &[Format, Meaning, Meaning];
const UNARY: &[FloatSemanticValueKind] = &[Format, Meaning];
const TERNARY: &[FloatSemanticValueKind] = &[Format, Meaning, Meaning, Meaning];
const PAIR: &[FloatSemanticValueKind] = &[Meaning, Meaning];
const SINGLE: &[FloatSemanticValueKind] = &[Meaning];

macro_rules! binary {
    ($name:ident) => {
        row(
            stringify!($name),
            BINARY,
            Meaning,
            BinaryMeaning(FloatSemantics::$name),
        )
    };
}
macro_rules! unary {
    ($name:ident) => {
        row(
            stringify!($name),
            UNARY,
            Meaning,
            UnaryMeaning(FloatSemantics::$name),
        )
    };
}
macro_rules! ternary {
    ($name:ident) => {
        row(
            stringify!($name),
            TERNARY,
            Meaning,
            TernaryMeaning(FloatSemantics::$name),
        )
    };
}
macro_rules! pair {
    ($name:ident) => {
        row(
            stringify!($name),
            PAIR,
            Meaning,
            PairMeaning(FloatSemantics::$name),
        )
    };
}
macro_rules! unary_bool {
    ($name:ident) => {
        row(
            stringify!($name),
            UNARY,
            Bool,
            UnaryBool(FloatSemantics::$name),
        )
    };
}
macro_rules! compare {
    ($name:literal, $relation:ident) => {
        row(
            $name,
            PAIR,
            Bool,
            PairBool(FloatSemanticComparison::$relation),
        )
    };
}
macro_rules! predicate {
    ($name:literal, $kind:ident) => {
        row(
            $name,
            SINGLE,
            Bool,
            SinglePredicate(FloatSemanticPredicate::$kind),
        )
    };
}

pub const FLOAT_SEMANTIC_OPERATIONS: &[FloatSemanticOperation] = &[
    binary!(add),
    binary!(subtract),
    binary!(multiply),
    binary!(divide),
    unary!(negate),
    unary!(square_root),
    unary!(convert),
    ternary!(multiply_then_add),
    ternary!(fused_multiply_add),
    pair!(minimum),
    pair!(maximum),
    compare!("equal", Equal),
    compare!("not_equal", NotEqual),
    compare!("less", Less),
    compare!("less_or_equal", LessOrEqual),
    compare!("greater", Greater),
    compare!("greater_or_equal", GreaterOrEqual),
    row(
        "classify",
        UNARY,
        Class,
        UnaryClass(FloatSemantics::classify),
    ),
    predicate!("is_finite", Finite),
    predicate!("is_nan", NaN),
    predicate!("is_infinite", Infinite),
    unary_bool!(is_normal),
    unary_bool!(is_subnormal),
    binary!(add_toward_zero),
    binary!(add_toward_positive),
    binary!(add_toward_negative),
    binary!(subtract_toward_zero),
    binary!(subtract_toward_positive),
    binary!(subtract_toward_negative),
    binary!(multiply_toward_zero),
    binary!(multiply_toward_positive),
    binary!(multiply_toward_negative),
    binary!(divide_toward_zero),
    binary!(divide_toward_positive),
    binary!(divide_toward_negative),
    unary!(square_root_toward_zero),
    unary!(square_root_toward_positive),
    unary!(square_root_toward_negative),
    ternary!(fused_multiply_add_toward_zero),
    ternary!(fused_multiply_add_toward_positive),
    ternary!(fused_multiply_add_toward_negative),
];

// @Volatile: indices returned here must stay in 1:1 correspondence with
// `FLOAT_SEMANTIC_OPERATIONS` above.
const fn fixed_operation_index_by_name(name: &str) -> Option<usize> {
    match name.as_bytes() {
        b"add" => Some(0),
        b"subtract" => Some(1),
        b"multiply" => Some(2),
        b"divide" => Some(3),
        b"negate" => Some(4),
        b"square_root" => Some(5),
        b"convert" => Some(6),
        b"multiply_then_add" => Some(7),
        b"fused_multiply_add" => Some(8),
        b"minimum" => Some(9),
        b"maximum" => Some(10),
        b"equal" => Some(11),
        b"not_equal" => Some(12),
        b"less" => Some(13),
        b"less_or_equal" => Some(14),
        b"greater" => Some(15),
        b"greater_or_equal" => Some(16),
        b"classify" => Some(17),
        b"is_finite" => Some(18),
        b"is_nan" => Some(19),
        b"is_infinite" => Some(20),
        b"is_normal" => Some(21),
        b"is_subnormal" => Some(22),
        b"add_toward_zero" => Some(23),
        b"add_toward_positive" => Some(24),
        b"add_toward_negative" => Some(25),
        b"subtract_toward_zero" => Some(26),
        b"subtract_toward_positive" => Some(27),
        b"subtract_toward_negative" => Some(28),
        b"multiply_toward_zero" => Some(29),
        b"multiply_toward_positive" => Some(30),
        b"multiply_toward_negative" => Some(31),
        b"divide_toward_zero" => Some(32),
        b"divide_toward_positive" => Some(33),
        b"divide_toward_negative" => Some(34),
        b"square_root_toward_zero" => Some(35),
        b"square_root_toward_positive" => Some(36),
        b"square_root_toward_negative" => Some(37),
        b"fused_multiply_add_toward_zero" => Some(38),
        b"fused_multiply_add_toward_positive" => Some(39),
        b"fused_multiply_add_toward_negative" => Some(40),
        _ => None,
    }
}

impl FloatSemanticOperation {
    pub fn parameters(&self) -> &[FloatSemanticValueKind] {
        &self.parameters[..usize::from(self.parameter_count)]
    }

    fn from_operation_identity(identity: FloatSemanticOperationIdentity) -> Option<Self> {
        let (name, parameters, parameter_count, result, kernel) = match identity {
            FloatSemanticOperationIdentity::Fixed(row) => {
                return FLOAT_SEMANTIC_OPERATIONS.get(usize::from(row)).copied();
            }
            FloatSemanticOperationIdentity::FromInteger(carrier) => (
                FloatSemanticName::FromInteger,
                [Format, integer(carrier), Meaning, Meaning],
                2,
                Meaning,
                FromInteger(FloatSemantics::from_integer),
            ),
            FloatSemanticOperationIdentity::ToIntegerExact(carrier) => (
                FloatSemanticName::ToIntegerExact(carrier),
                [Meaning; 4],
                1,
                integer(carrier),
                ToIntegerExact,
            ),
            FloatSemanticOperationIdentity::ToIntegerSaturating(carrier) => (
                FloatSemanticName::ToIntegerSaturating(carrier),
                [Meaning; 4],
                1,
                integer(carrier),
                ToIntegerSaturating,
            ),
        };
        Some(Self {
            name,
            parameters,
            parameter_count,
            result,
            kernel,
        })
    }

    pub fn identity(&self) -> FloatSemanticOperationIdentity {
        match self.name {
            FloatSemanticName::Fixed(name) => {
                let index = fixed_operation_index_by_name(name)
                    .filter(|&row| FLOAT_SEMANTIC_OPERATIONS[row] == *self)
                    .and_then(|index| u8::try_from(index).ok())
                    .expect("closed float operation");
                FloatSemanticOperationIdentity::Fixed(index)
            }
            FloatSemanticName::FromInteger => {
                let FloatSemanticValueKind::Integer(carrier) = self.parameters()[1] else {
                    unreachable!("from_integer retains its input carrier")
                };
                FloatSemanticOperationIdentity::FromInteger(carrier)
            }
            FloatSemanticName::ToIntegerExact(carrier) => {
                FloatSemanticOperationIdentity::ToIntegerExact(carrier)
            }
            FloatSemanticName::ToIntegerSaturating(carrier) => {
                FloatSemanticOperationIdentity::ToIntegerSaturating(carrier)
            }
        }
    }

    pub fn namespace_matches(namespace: &str) -> bool {
        namespace == FLOAT_SEMANTICS_NAMESPACE
    }

    pub fn from_source_identity(
        namespace: &str,
        name: &str,
        parameters: &[FloatSemanticValueKind],
        result: FloatSemanticValueKind,
    ) -> Option<FloatSemanticOperation> {
        if !Self::namespace_matches(namespace) {
            return None;
        }
        if let Some(index) = fixed_operation_index_by_name(name) {
            let row = FLOAT_SEMANTIC_OPERATIONS[index];
            if row.parameters() == parameters && row.result == result {
                return Some(row);
            }
            return None;
        }
        let identity = match (name, parameters, result) {
            ("from_integer", [Format, FloatSemanticValueKind::Integer(carrier)], Meaning) => {
                FloatSemanticOperationIdentity::FromInteger(*carrier)
            }
            (_, [Meaning], FloatSemanticValueKind::Integer(carrier)) => {
                if FloatSemanticName::ToIntegerExact(carrier).to_string() == name {
                    FloatSemanticOperationIdentity::ToIntegerExact(carrier)
                } else if FloatSemanticName::ToIntegerSaturating(carrier).to_string() == name {
                    FloatSemanticOperationIdentity::ToIntegerSaturating(carrier)
                } else {
                    return None;
                }
            }
            _ => return None,
        };
        Self::from_operation_identity(identity)
    }

    pub fn for_float_operands(
        name: &str,
        arity: usize,
        result: FloatSemanticValueKind,
    ) -> Option<Self> {
        let row = FLOAT_SEMANTIC_OPERATIONS[fixed_operation_index_by_name(name)?];
        let parameters = row.parameters();
        let operands = parameters.strip_prefix(&[Format]).unwrap_or(parameters);
        (row.result == result
            && operands.len() == arity
            && operands.iter().all(|&kind| kind == Meaning))
        .then_some(row)
    }

    pub const fn kernel(&self) -> FloatSemanticKernel {
        self.kernel
    }

    pub fn kernel_discharge(
        &self,
        arguments: &[FloatSemanticOperand],
        maximum_endpoint_bits: u64,
    ) -> Result<FloatSemanticDischarge, FloatSemanticEvaluationError> {
        if arguments.len() != self.parameters().len()
            || !arguments
                .iter()
                .zip(self.parameters().iter())
                .all(|(operand, kind)| operand.matches_kind(*kind))
        {
            return Err(FloatSemanticEvaluationError::OperandSignatureMismatch);
        }
        let result = self
            .kernel
            .evaluate(self.result, arguments, maximum_endpoint_bits)?;
        if !result.matches_kind(self.result) {
            return Err(FloatSemanticEvaluationError::ResultSignatureMismatch);
        }
        Ok(FloatSemanticDischarge {
            contract: self.contract_identity(),
            result,
        })
    }

    pub fn integer_operand_image(
        &self,
        format: FloatFormat,
        carrier: FixedInteger,
        minimum: &BigInt,
        maximum: &BigInt,
    ) -> Option<(FloatMeaning, FloatMeaning)> {
        if !matches!(self.kernel, FloatSemanticKernel::FromInteger(_))
            || self.result != FloatSemanticValueKind::Meaning
            || self.parameters()
                != [
                    FloatSemanticValueKind::Format,
                    FloatSemanticValueKind::Integer(carrier),
                ]
            || minimum > maximum
        {
            return None;
        }
        let endpoint = |value: &BigInt| {
            let discharge = self
                .kernel_discharge(
                    &[
                        FloatSemanticOperand::Format(format),
                        FloatSemanticOperand::Integer(value.clone()),
                    ],
                    0,
                )
                .ok()?;
            let FloatSemanticResult::Meaning(meaning) = discharge.result else {
                return None;
            };
            Some(meaning)
        };
        Some((endpoint(minimum)?, endpoint(maximum)?))
    }

    pub fn ordered_interval_predicate(
        &self,
        minimum: &FloatMeaning,
        maximum: &FloatMeaning,
    ) -> Option<bool> {
        if self.parameters() != [FloatSemanticValueKind::Meaning]
            || self.result != FloatSemanticValueKind::Bool
        {
            return None;
        }
        let FloatSemanticKernel::SinglePredicate(predicate) = self.kernel else {
            return None;
        };
        predicate.ordered_interval(minimum, maximum)
    }

    pub fn for_contract_identity(
        identity: &FloatSemanticContractIdentity,
    ) -> Option<FloatSemanticOperation> {
        if identity.catalog_version != FLOAT_SEMANTICS_CATALOG_VERSION {
            return None;
        }
        let row = Self::from_operation_identity(identity.operation)?;
        if row.contract_identity() == *identity {
            Some(row)
        } else {
            None
        }
    }

    pub fn contract_identity(&self) -> FloatSemanticContractIdentity {
        fn hash_decimal_u64(
            hasher: &mut crate::digest_encoder::DomainDigestEncoder,
            mut remaining_value: u64,
        ) {
            let mut decimal_digits = [0u8; 20];
            let mut first_digit_index = decimal_digits.len();
            loop {
                first_digit_index -= 1;
                decimal_digits[first_digit_index] = b'0' + (remaining_value % 10) as u8;
                remaining_value /= 10;
                if remaining_value == 0 {
                    break;
                }
            }
            hasher.raw(&decimal_digits[first_digit_index..]);
        }

        fn hash_fixed_integer(
            hasher: &mut crate::digest_encoder::DomainDigestEncoder,
            carrier: FixedInteger,
        ) {
            hasher.byte(if carrier.is_signed() { b'i' } else { b'u' });
            hash_decimal_u64(hasher, carrier.width());
        }

        fn hash_value_kind(
            hasher: &mut crate::digest_encoder::DomainDigestEncoder,
            kind: FloatSemanticValueKind,
        ) {
            match kind {
                FloatSemanticValueKind::Format => hasher.raw(b"FloatFormat"),
                FloatSemanticValueKind::Meaning => hasher.raw(b"FloatMeaning"),
                FloatSemanticValueKind::Class => hasher.raw(b"FloatClass"),
                FloatSemanticValueKind::Bool => hasher.raw(b"bool"),
                FloatSemanticValueKind::Integer(carrier) => hash_fixed_integer(hasher, carrier),
            }
        }

        let mut hasher =
            crate::digest_encoder::DomainDigestEncoder::new(FLOAT_SEMANTICS_CONTRACT_DOMAIN);
        hasher.raw(&FLOAT_SEMANTICS_CATALOG_VERSION.to_le_bytes());
        hasher.raw(b"toolchain::");
        hasher.raw(FLOAT_SEMANTICS_NAMESPACE.as_bytes());
        hasher.raw(b"::");
        match self.name {
            FloatSemanticName::Fixed(name) => hasher.raw(name.as_bytes()),
            FloatSemanticName::FromInteger => hasher.raw(b"from_integer"),
            FloatSemanticName::ToIntegerExact(carrier) => {
                hasher.raw(b"to_");
                hash_fixed_integer(&mut hasher, carrier);
            }
            FloatSemanticName::ToIntegerSaturating(carrier) => {
                hasher.raw(b"to_");
                hash_fixed_integer(&mut hasher, carrier);
                hasher.raw(b"_saturating");
            }
        }
        hasher.byte(0);
        for &parameter in self.parameters() {
            hash_value_kind(&mut hasher, parameter);
            hasher.byte(0);
        }
        hasher.raw(b"->");
        hash_value_kind(&mut hasher, self.result);
        FloatSemanticContractIdentity {
            operation: self.identity(),
            catalog_version: FLOAT_SEMANTICS_CATALOG_VERSION,
            commitment: hasher.finish(),
        }
    }
}

#[cfg(test)]
mod tests;
