// 1-byte packed IEEE-754 float domain fact bitmasks (`finite`, `non_nan`, `non_zero`, `non_negative`) and proposition extractors for O(1) float-domain queries in Stage 06.
//
// Every bit is a sound under-approximation of statically proved IEEE-754 properties of an SSA scalar value:
// - `FLOAT_FACT_FINITE`: not NaN and not ±Inf (implies `FLOAT_FACT_NON_NAN`).
// - `FLOAT_FACT_NON_NAN`: ordered (`x == x` holds; excludes all NaNs).
// - `FLOAT_FACT_NON_ZERO`: not equal to ±0.0 (does not by itself imply `non_nan`, because `NaN != 0.0` is true).
// - `FLOAT_FACT_NON_NEGATIVE`: IEEE-ordered `0.0 <= x` (not NaN and not `< 0.0`, implies `FLOAT_FACT_NON_NAN`).

use semantic_vocabulary::{
    IeeeFloatComparisonKind, IeeeFloatValue, Proposition, ScalarTerm, ScalarType, ValueId,
};

/// Value is finite (not NaN and not ±Infinity).
pub const FLOAT_FACT_FINITE: u8 = 1 << 0;
/// Value is not NaN (ordered in IEEE-754).
pub const FLOAT_FACT_NON_NAN: u8 = 1 << 1;
/// Value is not equal to +0.0 or -0.0.
pub const FLOAT_FACT_NON_ZERO: u8 = 1 << 2;
/// Value satisfies IEEE-754 `0.0 <= x` (not NaN and not strictly negative).
pub const FLOAT_FACT_NON_NEGATIVE: u8 = 1 << 3;

const ALL_PUBLIC_BITS: u8 =
    FLOAT_FACT_FINITE | FLOAT_FACT_NON_NAN | FLOAT_FACT_NON_ZERO | FLOAT_FACT_NON_NEGATIVE;

/// Internal accumulator bits (upper nibble) used to promote simultaneous finite
/// lower and upper bounds (`lo <= x && x <= hi`) to `FLOAT_FACT_FINITE`.
const INTERNAL_FINITE_LOWER: u8 = 1 << 4;
const INTERNAL_FINITE_UPPER: u8 = 1 << 5;

/// 1-byte packed bitmask of statically established IEEE-754 float domain facts.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FloatFactMask(u8); // Lower 4 bits only (`ALL_PUBLIC_BITS`); `FINITE` and `NON_NEGATIVE` always imply `NON_NAN`.

const _: () = assert!(std::mem::size_of::<FloatFactMask>() == 1);

impl FloatFactMask {
    pub const EMPTY: Self = Self(0);
    pub const FINITE: Self = Self(FLOAT_FACT_FINITE | FLOAT_FACT_NON_NAN);
    pub const NON_NAN: Self = Self(FLOAT_FACT_NON_NAN);
    pub const NON_ZERO: Self = Self(FLOAT_FACT_NON_ZERO);
    pub const NON_NEGATIVE: Self = Self(FLOAT_FACT_NON_NEGATIVE | FLOAT_FACT_NON_NAN);

    #[inline]
    pub const fn from_bits(bits: u8) -> Self {
        let mut masked = bits & ALL_PUBLIC_BITS;
        if (masked & (FLOAT_FACT_FINITE | FLOAT_FACT_NON_NEGATIVE)) != 0 {
            masked |= FLOAT_FACT_NON_NAN;
        }
        Self(masked)
    }

    #[inline]
    pub const fn bits(self) -> u8 {
        self.0
    }

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    #[inline]
    pub const fn is_finite(self) -> bool {
        (self.0 & FLOAT_FACT_FINITE) != 0
    }

    #[inline]
    pub const fn is_non_nan(self) -> bool {
        (self.0 & FLOAT_FACT_NON_NAN) != 0
    }

    #[inline]
    pub const fn is_non_zero(self) -> bool {
        (self.0 & FLOAT_FACT_NON_ZERO) != 0
    }

    #[inline]
    pub const fn is_non_negative(self) -> bool {
        (self.0 & FLOAT_FACT_NON_NEGATIVE) != 0
    }

    /// O(1) check whether every required domain fact in `required` holds.
    #[inline]
    pub const fn contains(self, required: Self) -> bool {
        (self.0 & required.0) == required.0
    }

    /// Combines facts known to hold simultaneously for the same value.
    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Joins facts across control-flow predecessors (keeps only facts proved on all paths).
    #[inline]
    pub const fn intersect(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Exact bit-level IEEE-754 classification of a closed float literal.
    pub const fn from_ieee_literal(value: IeeeFloatValue) -> Self {
        let class = classify_ieee_literal(value);
        if class.is_nan {
            return Self::EMPTY;
        }
        let mut bits = FLOAT_FACT_NON_NAN;
        if !class.is_infinite {
            bits |= FLOAT_FACT_FINITE;
        }
        if !class.is_zero {
            bits |= FLOAT_FACT_NON_ZERO;
        }
        if !class.is_negative || class.is_zero {
            bits |= FLOAT_FACT_NON_NEGATIVE;
        }
        Self(bits)
    }
}

/// 1-byte per-value accumulator used while scanning a fact roster once to build
/// finalized [`FloatFactMask`] values, upgrading simultaneous finite lower and
/// upper bounds (`lo <= x` and `x <= hi`) to `FLOAT_FACT_FINITE`.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct FloatFactAccumulator(u8); // Lower nibble holds public bits; upper nibble tracks `INTERNAL_FINITE_LOWER`/`UPPER` for two-sided promotion.

const _: () = assert!(std::mem::size_of::<FloatFactAccumulator>() == 1);

impl FloatFactAccumulator {
    #[inline]
    pub const fn new() -> Self {
        Self(0)
    }

    #[inline]
    pub fn record_raw(&mut self, raw_bits: u8) {
        self.0 |= raw_bits;
    }

    #[inline]
    pub const fn finalize(self) -> FloatFactMask {
        let mut bits = self.0 & ALL_PUBLIC_BITS;
        if (self.0 & (INTERNAL_FINITE_LOWER | INTERNAL_FINITE_UPPER))
            == (INTERNAL_FINITE_LOWER | INTERNAL_FINITE_UPPER)
        {
            bits |= FLOAT_FACT_FINITE | FLOAT_FACT_NON_NAN;
        }
        FloatFactMask::from_bits(bits)
    }
}

/// Extracts sound float-domain fact bits for SSA `ValueId`s directly implied by
/// `proposition` and delivers each `(ValueId, raw_accumulator_bits)` pair to `sink`.
pub fn collect_proposition_float_facts(
    proposition: &Proposition,
    sink: &mut impl FnMut(ValueId, u8),
) {
    match proposition {
        Proposition::Conjunction(parts) => {
            for part in parts {
                collect_proposition_float_facts(part, sink);
            }
        }
        Proposition::IeeeFloatIntegerExact { source, .. } => {
            if let Some(id) = float_value_id(source) {
                sink(id, FLOAT_FACT_FINITE | FLOAT_FACT_NON_NAN);
            }
        }
        Proposition::ScalarIeeeFloatComparison {
            kind, left, right, ..
        } => match kind {
            IeeeFloatComparisonKind::Equal => {
                if let Some(id) = float_value_id(left) {
                    let mut bits = FLOAT_FACT_NON_NAN;
                    if let ScalarTerm::IeeeFloatLiteral(literal) = right {
                        bits |= FloatFactMask::from_ieee_literal(*literal).bits();
                    }
                    sink(id, bits);
                }
                if let Some(id) = float_value_id(right) {
                    let mut bits = FLOAT_FACT_NON_NAN;
                    if let ScalarTerm::IeeeFloatLiteral(literal) = left {
                        bits |= FloatFactMask::from_ieee_literal(*literal).bits();
                    }
                    sink(id, bits);
                }
            }
            IeeeFloatComparisonKind::LessThan => {
                if let Some(id) = float_value_id(left) {
                    let mut bits = FLOAT_FACT_NON_NAN;
                    if let ScalarTerm::IeeeFloatLiteral(literal) = right {
                        let class = classify_ieee_literal(*literal);
                        if !class.is_nan {
                            if !class.is_infinite {
                                bits |= INTERNAL_FINITE_UPPER;
                            }
                            if class.is_negative || class.is_zero {
                                bits |= FLOAT_FACT_NON_ZERO;
                            }
                        }
                    }
                    sink(id, bits);
                }
                if let Some(id) = float_value_id(right) {
                    let mut bits = FLOAT_FACT_NON_NAN;
                    if let ScalarTerm::IeeeFloatLiteral(literal) = left {
                        let class = classify_ieee_literal(*literal);
                        if !class.is_nan {
                            if !class.is_infinite {
                                bits |= INTERNAL_FINITE_LOWER;
                            }
                            if !class.is_negative || class.is_zero {
                                bits |= FLOAT_FACT_NON_ZERO | FLOAT_FACT_NON_NEGATIVE;
                            }
                        }
                    }
                    sink(id, bits);
                }
            }
            IeeeFloatComparisonKind::LessOrEqual => {
                if let Some(id) = float_value_id(left) {
                    let mut bits = FLOAT_FACT_NON_NAN;
                    if let ScalarTerm::IeeeFloatLiteral(literal) = right {
                        let class = classify_ieee_literal(*literal);
                        if !class.is_nan {
                            if !class.is_infinite {
                                bits |= INTERNAL_FINITE_UPPER;
                            }
                            if class.is_negative && !class.is_zero {
                                bits |= FLOAT_FACT_NON_ZERO;
                            }
                        }
                    }
                    sink(id, bits);
                }
                if let Some(id) = float_value_id(right) {
                    let mut bits = FLOAT_FACT_NON_NAN;
                    if let ScalarTerm::IeeeFloatLiteral(literal) = left {
                        let class = classify_ieee_literal(*literal);
                        if !class.is_nan {
                            if !class.is_infinite {
                                bits |= INTERNAL_FINITE_LOWER;
                            }
                            if !class.is_negative || class.is_zero {
                                bits |= FLOAT_FACT_NON_NEGATIVE;
                                if !class.is_zero {
                                    bits |= FLOAT_FACT_NON_ZERO;
                                }
                            }
                        }
                    }
                    sink(id, bits);
                }
            }
            IeeeFloatComparisonKind::NotEqual => {
                // Note: in IEEE-754, `NaN != 0.0` is true, so `x != 0.0` establishes
                // `FLOAT_FACT_NON_ZERO` only and MUST NOT set `FLOAT_FACT_NON_NAN`.
                if let (Some(id), ScalarTerm::IeeeFloatLiteral(literal)) =
                    (float_value_id(left), right)
                    && classify_ieee_literal(*literal).is_zero
                {
                    sink(id, FLOAT_FACT_NON_ZERO);
                }
                if let (ScalarTerm::IeeeFloatLiteral(literal), Some(id)) =
                    (left, float_value_id(right))
                    && classify_ieee_literal(*literal).is_zero
                {
                    sink(id, FLOAT_FACT_NON_ZERO);
                }
            }
            IeeeFloatComparisonKind::NotLessThan | IeeeFloatComparisonKind::NotLessOrEqual => {}
        },
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

#[inline]
fn float_value_id(term: &ScalarTerm) -> Option<ValueId> {
    match term {
        ScalarTerm::Value {
            id,
            scalar_type: ScalarType::IeeeFloat(_),
        } => Some(*id),
        _ => None,
    }
}

struct IeeeLiteralClass {
    is_nan: bool,
    is_infinite: bool,
    is_zero: bool,
    is_negative: bool,
}

#[inline]
const fn classify_ieee_literal(value: IeeeFloatValue) -> IeeeLiteralClass {
    match value {
        IeeeFloatValue::Binary32(bits) => {
            let is_negative = (bits >> 31) != 0;
            let exponent = (bits >> 23) & 0xFF;
            let mantissa = bits & 0x007F_FFFF;
            IeeeLiteralClass {
                is_nan: exponent == 0xFF && mantissa != 0,
                is_infinite: exponent == 0xFF && mantissa == 0,
                is_zero: exponent == 0 && mantissa == 0,
                is_negative,
            }
        }
        IeeeFloatValue::Binary64(bits) => {
            let is_negative = (bits >> 63) != 0;
            let exponent = (bits >> 52) & 0x7FF;
            let mantissa = bits & 0x000F_FFFF_FFFF_FFFF;
            IeeeLiteralClass {
                is_nan: exponent == 0x7FF && mantissa != 0,
                is_infinite: exponent == 0x7FF && mantissa == 0,
                is_zero: exponent == 0 && mantissa == 0,
                is_negative,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::IeeeFloatFormat;

    fn f64_var(raw: u64) -> ScalarTerm {
        ScalarTerm::value(
            ValueId::new(raw).expect("non-zero value id"),
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        )
    }

    fn f64_lit(value: f64) -> ScalarTerm {
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(value.to_bits()))
    }

    #[test]
    fn literal_classification_positive_and_negative_twins() {
        let pos_one = FloatFactMask::from_ieee_literal(IeeeFloatValue::Binary64(1.0_f64.to_bits()));
        assert!(pos_one.is_finite());
        assert!(pos_one.is_non_nan());
        assert!(pos_one.is_non_zero());
        assert!(pos_one.is_non_negative());

        let neg_one =
            FloatFactMask::from_ieee_literal(IeeeFloatValue::Binary64((-1.0_f64).to_bits()));
        assert!(neg_one.is_finite());
        assert!(neg_one.is_non_nan());
        assert!(neg_one.is_non_zero());
        assert!(!neg_one.is_non_negative());

        let pos_zero =
            FloatFactMask::from_ieee_literal(IeeeFloatValue::Binary64(0.0_f64.to_bits()));
        assert!(pos_zero.is_finite());
        assert!(pos_zero.is_non_nan());
        assert!(!pos_zero.is_non_zero());
        assert!(pos_zero.is_non_negative());

        let pos_inf =
            FloatFactMask::from_ieee_literal(IeeeFloatValue::Binary64(f64::INFINITY.to_bits()));
        assert!(!pos_inf.is_finite());
        assert!(pos_inf.is_non_nan());
        assert!(pos_inf.is_non_zero());
        assert!(pos_inf.is_non_negative());

        let nan = FloatFactMask::from_ieee_literal(IeeeFloatValue::Binary64(f64::NAN.to_bits()));
        assert!(nan.is_empty());
        assert!(!nan.is_non_nan());
    }

    #[test]
    fn proposition_extraction_promotes_two_sided_finite_bounds_and_fails_closed_on_one_sided() {
        let id = ValueId::new(1).expect("v1");
        let float_variable = f64_var(1);

        // One-sided lower bound `0.0 < x`: proves non_nan, non_zero, non_negative, NOT finite (+Inf fits).
        let gt_zero = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessThan,
            format: IeeeFloatFormat::Binary64,
            left: f64_lit(0.0),
            right: float_variable.clone(),
        };
        let mut acc = FloatFactAccumulator::new();
        collect_proposition_float_facts(&gt_zero, &mut |found, bits| {
            assert_eq!(found, id);
            acc.record_raw(bits);
        });
        let one_sided = acc.finalize();
        assert!(one_sided.is_non_nan());
        assert!(one_sided.is_non_zero());
        assert!(one_sided.is_non_negative());
        assert!(!one_sided.is_finite());

        // Adding a finite upper bound `x <= 10.0` promotes the mask to `finite`.
        let le_ten = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessOrEqual,
            format: IeeeFloatFormat::Binary64,
            left: float_variable.clone(),
            right: f64_lit(10.0),
        };
        collect_proposition_float_facts(&le_ten, &mut |found, bits| {
            assert_eq!(found, id);
            acc.record_raw(bits);
        });
        let bounded = acc.finalize();
        assert!(bounded.is_finite());
        assert!(bounded.contains(FloatFactMask::FINITE.union(FloatFactMask::NON_ZERO)));

        // Negative twin: `x != 0.0` proves `non_zero` only, NEVER `non_nan` (NaN != 0.0 is true).
        let ne_zero = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::NotEqual,
            format: IeeeFloatFormat::Binary64,
            left: float_variable,
            right: f64_lit(0.0),
        };
        let mut ne_acc = FloatFactAccumulator::new();
        collect_proposition_float_facts(&ne_zero, &mut |_, bits| ne_acc.record_raw(bits));
        let ne_mask = ne_acc.finalize();
        assert!(ne_mask.is_non_zero());
        assert!(!ne_mask.is_non_nan());
        assert!(!ne_mask.is_finite());
    }
}
