//! Follow values through copies and integer extensions. Comparing the two
//! inputs chooses an unsigned magnitude, even for signed operands. Testing
//! the sign of a narrowed difference instead needs SUB followed by ABS.
//! For example, MAX - MIN wraps to -1 at the original signed width.

// Symbolic expression lattice for recognizing ordered and wrapped absolute
// differences across integer extensions, subtractions, negations, and selects.

use super::*;
use selected_instructions::SelectI64Condition as Condition;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Difference {
    Ordered { signed: bool },
    Wrapped,
}

/// Normalization applied *after* subtraction. The low bits always survive,
/// but a sign extension affects both a sign test and a wider sum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Extension {
    pub bits: u8,
    pub signed: bool,
}

impl Extension {
    const FULL: Self = Self {
        bits: 64,
        signed: true,
    };

    pub(super) fn from_instruction(kind: Kind) -> Option<Self> {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog for integer extend ops.
        #[allow(clippy::wildcard_enum_match_arm)]
        let (bits, signed) = match kind {
            Kind::ZeroExtendU8 => (8, false),
            Kind::ZeroExtendU16 => (16, false),
            Kind::ZeroExtendU32 => (32, false),
            Kind::SignExtendI8 => (8, true),
            Kind::SignExtendI16 => (16, true),
            Kind::SignExtendI32 => (32, true),
            Kind::ExtendIntegerWord(extension) => (extension.bits(), extension.is_signed()),
            Kind::BitwiseAndI64Mask { width } => (width, false),
            _ => return None,
        };
        Some(Self { bits, signed })
    }

    fn then(self, outer: Self) -> Option<Self> {
        if outer.bits <= self.bits {
            Some(outer)
        } else if !self.signed || outer.signed {
            Some(self)
        } else {
            None
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Value {
    Invariant(VirtualRegisterId), // Loop-invariant register (potential reduction seed).
    Index,                        // Induction variable `i`.
    Next,                         // `i + 1`.
    Zero,
    One,
    Input(usize, Extension), // Loaded element `side` (0 or 1) with its effective extension.
    Delta(usize, Extension, Extension), // `input[side] - input[1 - side]` with `(input_ext, result_ext)`.
    Negated(usize, Extension, Extension), // `0 - Delta` at a narrowed signed width; must be re-extended before `select` accepts it.
    Magnitude(Difference, Extension), // Proved `|a - b|` with its difference form and result extension.
    Sum(VirtualRegisterId, Difference, Extension, Option<Extension>), // `seed + magnitude`, with optional 32-bit normalizing extension.
}

impl Value {
    pub(super) fn extend(self, outer: Extension, lane_bits: u8) -> Option<Self> {
        if outer.bits < lane_bits {
            return None;
        }
        Some(match self {
            Self::Input(side, extension) => Self::Input(side, extension.then(outer)?),
            Self::Delta(side, input, extension) => Self::Delta(side, input, extension.then(outer)?),
            Self::Negated(side, input, extension) if outer.bits <= extension.bits => {
                Self::Delta(side, input, outer)
            }
            Self::Magnitude(form, extension) => Self::Magnitude(form, extension.then(outer)?),
            Self::Sum(seed, form, term, None) if outer.bits == 32 => {
                Self::Sum(seed, form, term, Some(outer))
            }
            Self::Zero | Self::One => self,
            Self::Invariant(_) | Self::Index | Self::Next | Self::Negated(..) | Self::Sum(..) => {
                return None;
            }
        })
    }

    pub(super) fn subtract(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Input(left, first), Self::Input(right, second))
                if left != right && first == second =>
            {
                Some(Self::Delta(left, first, Extension::FULL))
            }
            // Negation reverses the subtraction modulo the lane width. Keep
            // its input width until a later extension proves a wider result.
            (Self::Zero, Self::Delta(side, input, Extension::FULL)) => {
                Some(Self::Delta(1 - side, input, Extension::FULL))
            }
            (Self::Zero, Self::Delta(side, input, width)) if width.signed => {
                Some(Self::Negated(1 - side, input, width))
            }
            _ => None,
        }
    }

    pub(super) fn add(self, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Index, Self::One) | (Self::One, Self::Index) => Some(Self::Next),
            (Self::Invariant(seed), Self::Magnitude(form, term))
            | (Self::Magnitude(form, term), Self::Invariant(seed)) => {
                Some(Self::Sum(seed, form, term, None))
            }
            _ => None,
        }
    }
}

pub(super) fn select(
    condition: Condition,
    comparison: (Value, Value),
    when_true: Value,
    when_false: Value,
    lane: Extension,
) -> Option<Value> {
    let (positive, negative) = match condition {
        Condition::U64GreaterOrEqual
        | Condition::U64GreaterThan
        | Condition::I64GreaterOrEqual
        | Condition::I64GreaterThan => (when_true, when_false),
        Condition::U64LessThan
        | Condition::U64LessOrEqual
        | Condition::I64LessThan
        | Condition::I64LessOrEqual => (when_false, when_true),
        Condition::Equal | Condition::NotEqual => return None,
    };
    let signed_compare = matches!(
        condition,
        Condition::I64GreaterOrEqual
            | Condition::I64GreaterThan
            | Condition::I64LessThan
            | Condition::I64LessOrEqual
    );
    let (Value::Delta(first, input, width), Value::Delta(second, other_input, other)) =
        (positive, negative)
    else {
        return None;
    };
    if first == second || width != other || input != other_input || input.bits != lane.bits {
        return None;
    }
    let form = match comparison {
        (Value::Input(left, left_width), Value::Input(right, right_width))
            if left == first
                && right == second
                && left_width == input
                && right_width == input
                && (signed_compare || !input.signed) =>
        {
            Difference::Ordered {
                signed: input.signed,
            }
        }
        (Value::Delta(side, source, tested), Value::Zero)
        | (Value::Zero, Value::Delta(side, source, tested))
            if signed_compare && source == input && tested == width && tested.signed =>
        {
            let subtract_from = if comparison.0 == Value::Zero {
                second
            } else {
                first
            };
            if side != subtract_from {
                return None;
            }
            if tested.bits == lane.bits {
                Difference::Wrapped
            } else {
                Difference::Ordered {
                    signed: input.signed,
                }
            }
        }
        _ => return None,
    };
    Some(Value::Magnitude(form, width))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SIGNED: Extension = Extension {
        bits: 16,
        signed: true,
    };
    const UNSIGNED: Extension = Extension {
        bits: 16,
        signed: false,
    };

    #[test]
    fn ordered_subtractions_must_use_the_compared_operands_and_order() {
        let left = Value::Input(0, SIGNED);
        let right = Value::Input(1, SIGNED);
        let forward = left.subtract(right).unwrap();
        let reverse = right.subtract(left).unwrap();
        for condition in [Condition::I64GreaterOrEqual, Condition::I64GreaterThan] {
            let expected = Some(Value::Magnitude(
                Difference::Ordered { signed: true },
                Extension::FULL,
            ));
            assert_eq!(
                select(condition, (left, right), forward, reverse, SIGNED),
                expected
            );
            assert_eq!(
                select(condition.invert(), (left, right), reverse, forward, SIGNED),
                expected
            );
            assert_eq!(
                select(
                    condition.swap_operands(),
                    (right, left),
                    forward,
                    reverse,
                    SIGNED
                ),
                expected
            );
            assert_eq!(
                select(condition, (left, right), reverse, forward, SIGNED),
                None
            );
            assert_eq!(
                select(condition, (left, right), forward, forward, SIGNED),
                None
            );
            assert_eq!(
                select(condition, (left, left), forward, reverse, SIGNED),
                None
            );
        }
        for condition in [
            Condition::Equal,
            Condition::NotEqual,
            Condition::U64GreaterThan,
        ] {
            assert_eq!(
                select(condition, (left, right), forward, reverse, SIGNED),
                None
            );
        }
    }

    #[test]
    fn sign_test_uses_the_effective_input_extension_and_the_actual_subtraction_width() {
        let left = Value::Input(0, SIGNED);
        let right = Value::Input(1, SIGNED);
        let signed = left.subtract(right).unwrap();
        let unsigned = left
            .extend(UNSIGNED, 16)
            .unwrap()
            .subtract(right.extend(UNSIGNED, 16).unwrap())
            .unwrap();
        let magnitude = |delta, negated| {
            select(
                Condition::I64LessThan,
                (delta, Value::Zero),
                negated,
                delta,
                SIGNED,
            )
        };
        for (delta, signed) in [(signed, true), (unsigned, false)] {
            let negative = Value::Zero.subtract(delta).unwrap();
            assert_eq!(
                magnitude(delta, negative),
                Some(Value::Magnitude(
                    Difference::Ordered { signed },
                    Extension::FULL
                ))
            );
        }
        assert_eq!(
            magnitude(signed, Value::Zero.subtract(unsigned).unwrap()),
            None
        );
        let narrow = signed.extend(SIGNED, 16).unwrap();
        let negate = Value::Zero.subtract(narrow).unwrap();
        // An untruncated negation of -32768 is +32768. A signed pair
        // accumulation of its low halfword would subtract 32768 instead.
        assert_eq!(magnitude(narrow, negate), None);
        assert_eq!(
            magnitude(narrow, negate.extend(SIGNED, 16).unwrap()),
            Some(Value::Magnitude(Difference::Wrapped, SIGNED))
        );
        assert_eq!(
            signed.extend(
                Extension {
                    bits: 8,
                    signed: true
                },
                16
            ),
            None
        );
    }
}
