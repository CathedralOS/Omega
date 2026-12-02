/*
Every reader that needs the value of an integer calculation before a
machine runs reads it here: a static argument written as a calculation
(`closed_literal`), an array extent (`ExpressionTable::constant_integer_value`)
and a const expression in a specialized machine (`Index<Count + 1>`
after `Count = 3`). Each reads the exact value the calculation denotes,
or no value; none of them may wrap, truncate or narrow it.

numeric_values.md, "Literal landing and destinations": a suffixed literal
"retains its chosen carrier", "computational arithmetic lands an
anonymous peer in its carrier", and "Anonymous integer-literal division
is rational division, not truncation". So `255u8 + 1` has no `u8` value,
`7u64 / 2u64` is the integer quotient `3u64`, and `7 / 2` is the fraction
7/2. The values are `bignum` integers, so a calculation over `u128` or
wider literals is exact at every width.

The fold answers in three ways. A value. `Undecided` where the answer
belongs to an evaluator that sees more than literals: a name the caller
does not bind, another operator, an operator suffix (`+%`), two carriers
(typing reports that), a fractional anonymous quotient (the fractional
diagnostic needs its origin), anonymous `%` (remainder needs integer
operand meaning) or a wrapping or saturating carrier whose result left
its range. `Refused` where the calculation is closed and has no value:
a division by zero, or an exact result, a literal or an anonymous peer
outside its carrier. A Wrapping, Saturating or Trapping carrier never
repairs an out-of-range literal or peer.
*/
use super::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, ExpressionTable, TableNamePath,
};
use bignum::BigInt;
use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
use numerics::arithmetic::ArithmeticDomain;

/// What exact evaluation found for one integer calculation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExactInteger {
    /// The exact value, in the carrier its typed operands state; `None`
    /// for a wholly anonymous calculation.
    Value {
        value: BigInt,
        landing: Option<IntegerLanding>,
    },
    /// Not this fold's to decide; the expression stays as written.
    Undecided,
    /// The calculation is closed and has no value.
    Refused(Refusal),
}

/// Why a closed calculation has no value.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    DivisionByZero,
    OutsideCarrier {
        value: BigInt,
        carrier: LandedIntegerType,
    },
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::DivisionByZero => formatter.write_str("it divides by zero"),
            Self::OutsideCarrier { value, carrier } => {
                write!(formatter, "the value {value} is outside `{carrier}`")
            }
        }
    }
}

/// The operators a reader folds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operators {
    /// `+`, `-` and `*`.
    Ring,
    /// `+`, `-`, `*`, `/` and `%`.
    WithQuotients,
}

impl Operators {
    fn fold(self, operator: BinaryOperator) -> bool {
        match operator {
            BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply => true,
            BinaryOperator::Divide | BinaryOperator::Modulo => self == Self::WithQuotients,
            _ => false,
        }
    }
}

/// The exact value of `expression`: integer literals, names the caller
/// binds to a literal through `name`, and `operators` under the bare
/// (Exact) operator.
pub fn exact_value(
    expressions: &ExpressionTable,
    expression: ExpressionHandle,
    operators: Operators,
    name: &impl Fn(&TableNamePath) -> Option<IntegerLiteral>,
) -> ExactInteger {
    if !expressions.expression_is_valid(expression) {
        return ExactInteger::Undecided;
    }
    match expressions.expression(expression) {
        ExpressionNode::Integer(literal) => literal_value(literal),
        ExpressionNode::Name(path) => name(path)
            .as_ref()
            .map_or(ExactInteger::Undecided, literal_value),
        ExpressionNode::Binary(binary)
            if binary.policy == ArithmeticDomain::Exact && operators.fold(binary.operator) =>
        {
            let left = exact_value(expressions, binary.left, operators, name);
            let right = exact_value(expressions, binary.right, operators, name);
            match (left, right) {
                (
                    ExactInteger::Value {
                        value: left,
                        landing: left_landing,
                    },
                    ExactInteger::Value {
                        value: right,
                        landing: right_landing,
                    },
                ) => apply(
                    binary.operator,
                    (left, left_landing),
                    (right, right_landing),
                ),
                // A closed operand with no value leaves the whole
                // calculation without one, whatever its peer is.
                (ExactInteger::Refused(refusal), _) | (_, ExactInteger::Refused(refusal)) => {
                    ExactInteger::Refused(refusal)
                }
                _ => ExactInteger::Undecided,
            }
        }
        _ => ExactInteger::Undecided,
    }
}

fn literal_value(literal: &IntegerLiteral) -> ExactInteger {
    let Some(value) = literal.value_bignum() else {
        return ExactInteger::Undecided;
    };
    let landing = literal.landing();
    if let Some(carrier) = landing
        && !admits(carrier, &value)
    {
        return refused_outside(value, carrier);
    }
    ExactInteger::Value { value, landing }
}

pub(crate) fn apply(
    operator: BinaryOperator,
    (left, left_landing): (BigInt, Option<IntegerLanding>),
    (right, right_landing): (BigInt, Option<IntegerLanding>),
) -> ExactInteger {
    let landing = match (left_landing, right_landing) {
        (Some(left), Some(right)) if left != right => return ExactInteger::Undecided,
        (left, right) => left.or(right),
    };
    // An anonymous peer lands in the typed operand's carrier.
    if let Some(carrier) = landing
        && let Some(outside) = [&left, &right]
            .into_iter()
            .find(|operand| !admits(carrier, operand))
    {
        return refused_outside(outside.clone(), carrier);
    }
    let value = match operator {
        BinaryOperator::Add => left.add(&right),
        BinaryOperator::Subtract => left.sub(&right),
        BinaryOperator::Multiply => left.mul(&right),
        BinaryOperator::Modulo if landing.is_none() => return ExactInteger::Undecided,
        BinaryOperator::Divide | BinaryOperator::Modulo => {
            let Some((quotient, remainder)) = left.div_rem(&right) else {
                return ExactInteger::Refused(Refusal::DivisionByZero);
            };
            match landing {
                // Rational division: an inexact quotient is a fraction.
                None if !remainder.is_zero() => return ExactInteger::Undecided,
                None => quotient,
                // A typed operand selects the carrier's quotient,
                // truncated toward zero. Its remainder exists only where
                // that quotient is a value of the carrier (`i8` -128 % -1).
                Some(carrier) if operator == BinaryOperator::Modulo => {
                    if !admits(carrier, &quotient) {
                        return result_outside(quotient, carrier);
                    }
                    remainder
                }
                Some(_) => quotient,
            }
        }
        _ => return ExactInteger::Undecided,
    };
    match landing {
        Some(carrier) if !admits(carrier, &value) => result_outside(value, carrier),
        _ => ExactInteger::Value { value, landing },
    }
}

fn admits(carrier: IntegerLanding, value: &BigInt) -> bool {
    carrier.landed_type.admits(value)
}

/// A literal or an anonymous peer outside its carrier: no carrier
/// policy repairs an out-of-range initial value.
fn refused_outside(value: BigInt, carrier: IntegerLanding) -> ExactInteger {
    ExactInteger::Refused(Refusal::OutsideCarrier {
        value,
        carrier: carrier.landed_type,
    })
}

/// An operation result outside its carrier. Exact and Trapping carriers
/// have no value there; a wrapping or saturating carrier has one this
/// exact fold does not compute.
fn result_outside(value: BigInt, carrier: IntegerLanding) -> ExactInteger {
    match carrier.domain {
        ArithmeticDomain::Exact | ArithmeticDomain::Trapping => refused_outside(value, carrier),
        ArithmeticDomain::Wrapping | ArithmeticDomain::Saturating => ExactInteger::Undecided,
    }
}

/*
A static argument may be written as a calculation, `configure<(8u64 +
9u64)>(..)`. generics.md, "Closed applications and canonical identity":
"Equivalent literals and named canonical values have the same application
identity. Anonymous numeric expressions land under the expected carrier's
exact rules, not their decimal spelling." So a calculation whose operands
are all literals is the literal of its value, and every reader of a
static argument reads that one literal.

Only what needs no machine and no declaration is folded: integer literals
under the bare `+`, `-` and `*` (`Operators::Ring`). Typed operands must
agree on one carrier, an anonymous operand must fit it, and every typed
result must fit it at its own node; a wholly anonymous calculation stays
exact and keeps no carrier.

Anything else (a name, a call, another operator, two carriers, a value
out of its carrier's range) is not this fold's to decide and yields
nothing, so the argument stays as written for the pass that would
evaluate or reject it.
*/
pub fn closed_literal(
    expressions: &ExpressionTable,
    expression: ExpressionHandle,
) -> Option<IntegerLiteral> {
    match expressions.expression(expression) {
        ExpressionNode::Integer(literal) => return Some(literal.clone()),
        ExpressionNode::Binary(_) => {}
        _ => return None,
    }
    let ExactInteger::Value { value, landing } =
        exact_value(expressions, expression, Operators::Ring, &|_| None)
    else {
        return None;
    };
    let literal = IntegerLiteral::from_integer(value);
    Some(match landing {
        Some(landing) => literal.with_landing(landing),
        None => literal,
    })
}

#[cfg(test)]
mod tests {
    use super::super::expression::TableBinaryExpression;
    use super::*;
    use numeric_literals::IntegerRadix;

    fn landed(value: i64, name: &str) -> IntegerLiteral {
        IntegerLiteral::from_value(value).with_landing(IntegerLanding {
            landed_type: LandedIntegerType::from_name(name).expect("an integer type"),
            domain: ArithmeticDomain::Exact,
        })
    }

    fn calculation(
        left: IntegerLiteral,
        operator: BinaryOperator,
        right: IntegerLiteral,
    ) -> Option<(String, Option<String>)> {
        let mut expressions = ExpressionTable::default();
        let left = expressions.insert(ExpressionNode::Integer(left));
        let right = expressions.insert(ExpressionNode::Integer(right));
        let root = expressions.insert(ExpressionNode::Binary(TableBinaryExpression {
            left,
            operator,
            right,
            policy: ArithmeticDomain::Exact,
            policy_operands: None,
            negation: false,
        }));
        closed_literal(&expressions, root).map(|literal| {
            (
                literal.canonical_spelling().to_string(),
                literal.landing().map(|landing| landing.landed_type.name()),
            )
        })
    }

    /// A calculation over literals is the literal of its value, in the
    /// carrier its typed operands state; an anonymous operand lands in
    /// that carrier and a wholly anonymous calculation keeps none.
    #[test]
    fn a_calculation_over_literals_is_the_literal_of_its_value() {
        let anonymous = IntegerLiteral::from_value;
        assert_eq!(
            calculation(landed(8, "u64"), BinaryOperator::Add, landed(9, "u64")),
            Some(("17".to_owned(), Some("u64".to_owned())))
        );
        assert_eq!(
            calculation(landed(8, "u64"), BinaryOperator::Multiply, anonymous(2)),
            Some(("16".to_owned(), Some("u64".to_owned())))
        );
        assert_eq!(
            calculation(anonymous(20), BinaryOperator::Subtract, anonymous(3)),
            Some(("17".to_owned(), None))
        );
    }

    /// The twins: nothing is folded where the operands state two
    /// carriers, where a typed result or an anonymous peer is outside
    /// the carrier, or under an operator this fold has no value for.
    #[test]
    fn a_calculation_with_no_single_value_in_its_carrier_is_left_as_written() {
        let anonymous = IntegerLiteral::from_value;
        for (left, operator, right) in [
            (landed(8, "u64"), BinaryOperator::Add, landed(9, "u32")),
            (landed(255, "u8"), BinaryOperator::Add, landed(1, "u8")),
            (landed(3, "u8"), BinaryOperator::Subtract, landed(4, "u8")),
            (landed(1, "u8"), BinaryOperator::Add, anonymous(-1)),
            (anonymous(7), BinaryOperator::Divide, anonymous(2)),
        ] {
            assert_eq!(calculation(left, operator, right), None);
        }
    }

    #[test]
    fn a_closed_literal_keeps_its_declared_integer_type() {
        let mut expressions = ExpressionTable::default();
        let value = landed(3, "u64");
        let literal = expressions.insert(ExpressionNode::Integer(value.clone()));
        assert_eq!(closed_literal(&expressions, literal), Some(value));
    }

    fn carrier(name: &str, domain: ArithmeticDomain) -> IntegerLanding {
        IntegerLanding {
            landed_type: LandedIntegerType::from_name(name).expect("an integer type"),
            domain,
        }
    }

    fn digits(text: &str) -> IntegerLiteral {
        IntegerLiteral::from_parts(false, IntegerRadix::Decimal, text).expect("decimal digits")
    }

    fn big(text: &str) -> BigInt {
        BigInt::from_decimal_str(text).expect("decimal digits")
    }

    fn leaf(expressions: &mut ExpressionTable, literal: IntegerLiteral) -> ExpressionHandle {
        expressions.insert(ExpressionNode::Integer(literal))
    }

    fn under(
        expressions: &mut ExpressionTable,
        left: ExpressionHandle,
        operator: BinaryOperator,
        policy: ArithmeticDomain,
        right: ExpressionHandle,
    ) -> ExpressionHandle {
        expressions.insert(ExpressionNode::Binary(TableBinaryExpression {
            left,
            operator,
            right,
            policy,
            policy_operands: None,
            negation: false,
        }))
    }

    fn exact(
        expressions: &mut ExpressionTable,
        left: ExpressionHandle,
        operator: BinaryOperator,
        right: ExpressionHandle,
    ) -> ExpressionHandle {
        under(expressions, left, operator, ArithmeticDomain::Exact, right)
    }

    /// `left operator right` over two literals, with every operator.
    fn folded(
        left: IntegerLiteral,
        operator: BinaryOperator,
        right: IntegerLiteral,
    ) -> ExactInteger {
        let mut expressions = ExpressionTable::default();
        let left = leaf(&mut expressions, left);
        let right = leaf(&mut expressions, right);
        let root = exact(&mut expressions, left, operator, right);
        exact_value(&expressions, root, Operators::WithQuotients, &|_| None)
    }

    fn value(value: &str, landing: Option<IntegerLanding>) -> ExactInteger {
        ExactInteger::Value {
            value: big(value),
            landing,
        }
    }

    fn outside(value: &str, carrier: &str) -> ExactInteger {
        ExactInteger::Refused(Refusal::OutsideCarrier {
            value: big(value),
            carrier: LandedIntegerType::from_name(carrier).expect("an integer type"),
        })
    }

    /// Exact values at every width: a `u128` result past every host
    /// `i128`, an anonymous intermediate past `i64`, typed quotients and
    /// remainders truncated toward zero, and an anonymous quotient that
    /// divides exactly.
    #[test]
    fn exact_evaluation_keeps_every_value_at_every_width() {
        let exact_u128 = carrier("u128", ArithmeticDomain::Exact);
        let u128_max = "340282366920938463463374607431768211455";
        assert_eq!(
            folded(
                digits(u128_max).with_landing(exact_u128),
                BinaryOperator::Subtract,
                landed(1, "u128"),
            ),
            value("340282366920938463463374607431768211454", Some(exact_u128))
        );
        assert_eq!(
            folded(landed(7, "u64"), BinaryOperator::Divide, landed(2, "u64")),
            value("3", Some(carrier("u64", ArithmeticDomain::Exact)))
        );
        assert_eq!(
            folded(landed(-7, "i8"), BinaryOperator::Divide, landed(2, "i8")),
            value("-3", Some(carrier("i8", ArithmeticDomain::Exact)))
        );
        assert_eq!(
            folded(landed(-7, "i8"), BinaryOperator::Modulo, landed(2, "i8")),
            value("-1", Some(carrier("i8", ArithmeticDomain::Exact)))
        );
        let anonymous = IntegerLiteral::from_value;
        assert_eq!(
            folded(anonymous(6), BinaryOperator::Divide, anonymous(2)),
            value("3", None)
        );
        // (i64::MAX * 4) / 4: the product leaves `i64`, the result is back in it.
        let mut expressions = ExpressionTable::default();
        let maximum = leaf(&mut expressions, anonymous(i64::MAX));
        let four = leaf(&mut expressions, anonymous(4));
        let product = exact(&mut expressions, maximum, BinaryOperator::Multiply, four);
        let four = leaf(&mut expressions, anonymous(4));
        let root = exact(&mut expressions, product, BinaryOperator::Divide, four);
        assert_eq!(
            exact_value(&expressions, root, Operators::WithQuotients, &|_| None),
            value(&i64::MAX.to_string(), None)
        );
        assert_eq!(expressions.constant_integer_value(root), Some(i64::MAX));
        // A name the caller binds reads its literal, in its carrier.
        let mut expressions = ExpressionTable::default();
        let count = expressions.insert(ExpressionNode::Name(TableNamePath::default()));
        let one = leaf(&mut expressions, anonymous(1));
        let root = exact(&mut expressions, count, BinaryOperator::Add, one);
        let bound = |_: &TableNamePath| Some(landed(3, "u8"));
        assert_eq!(
            exact_value(&expressions, root, Operators::Ring, &bound),
            value("4", Some(carrier("u8", ArithmeticDomain::Exact)))
        );
        assert_eq!(
            exact_value(&expressions, root, Operators::Ring, &|_| None),
            ExactInteger::Undecided
        );
    }

    /// The twins: a closed calculation with no value is refused, never
    /// wrapped or truncated, and a calculation whose value belongs to
    /// another evaluator is left undecided.
    #[test]
    fn exact_evaluation_refuses_overflow_and_division_by_zero() {
        let anonymous = IntegerLiteral::from_value;
        assert_eq!(
            folded(landed(255, "u8"), BinaryOperator::Add, landed(1, "u8")),
            outside("256", "u8")
        );
        assert_eq!(
            folded(landed(-128, "i8"), BinaryOperator::Divide, landed(-1, "i8")),
            outside("128", "i8")
        );
        assert_eq!(
            folded(landed(-128, "i8"), BinaryOperator::Modulo, landed(-1, "i8")),
            outside("128", "i8")
        );
        assert_eq!(
            folded(landed(1, "u8"), BinaryOperator::Add, anonymous(-1)),
            outside("-1", "u8")
        );
        let u128_max = "340282366920938463463374607431768211455";
        assert_eq!(
            folded(
                digits(u128_max).with_landing(carrier("u128", ArithmeticDomain::Exact)),
                BinaryOperator::Add,
                landed(1, "u128"),
            ),
            outside("340282366920938463463374607431768211456", "u128")
        );
        for (left, right) in [
            (landed(1, "u64"), landed(0, "u64")),
            (anonymous(7), anonymous(0)),
        ] {
            assert_eq!(
                folded(left, BinaryOperator::Divide, right),
                ExactInteger::Refused(Refusal::DivisionByZero)
            );
        }
        // Rational `7 / 2`, anonymous `%`, two carriers.
        for (left, operator, right) in [
            (anonymous(7), BinaryOperator::Divide, anonymous(2)),
            (anonymous(7), BinaryOperator::Modulo, anonymous(2)),
            (landed(8, "u64"), BinaryOperator::Add, landed(9, "u32")),
        ] {
            assert_eq!(folded(left, operator, right), ExactInteger::Undecided);
        }
        // A wrapping carrier has a value past its range that this exact
        // fold does not compute; inside the range it is the exact one.
        let wrapping = carrier("u8", ArithmeticDomain::Wrapping);
        let wrapped = |value: i64| IntegerLiteral::from_value(value).with_landing(wrapping);
        assert_eq!(
            folded(wrapped(200), BinaryOperator::Add, wrapped(100)),
            ExactInteger::Undecided
        );
        assert_eq!(
            folded(wrapped(2), BinaryOperator::Add, wrapped(3)),
            value("5", Some(wrapping))
        );
        // An operator suffix (`200u8 +% 100u8`) is not the bare operator.
        let mut expressions = ExpressionTable::default();
        let left = leaf(&mut expressions, landed(200, "u8"));
        let right = leaf(&mut expressions, landed(100, "u8"));
        let root = under(
            &mut expressions,
            left,
            BinaryOperator::Add,
            ArithmeticDomain::Wrapping,
            right,
        );
        assert_eq!(
            exact_value(&expressions, root, Operators::WithQuotients, &|_| None),
            ExactInteger::Undecided
        );
        assert_eq!(expressions.constant_integer_value(root), None);
        // A closed operand with no value refuses beside an open peer.
        let mut expressions = ExpressionTable::default();
        let open = expressions.insert(ExpressionNode::Name(TableNamePath::default()));
        let one = leaf(&mut expressions, landed(1, "u8"));
        let zero = leaf(&mut expressions, landed(0, "u8"));
        let quotient = exact(&mut expressions, one, BinaryOperator::Divide, zero);
        let root = exact(&mut expressions, open, BinaryOperator::Add, quotient);
        assert_eq!(
            exact_value(&expressions, root, Operators::WithQuotients, &|_| None),
            ExactInteger::Refused(Refusal::DivisionByZero)
        );
    }

    /// An array extent reads the exact value or none: `7 / 2` and
    /// `200u8 + 100u8` no longer read as 3 and 300.
    #[test]
    fn a_constant_extent_is_the_exact_value_or_none() {
        let anonymous = IntegerLiteral::from_value;
        let extent = |left: IntegerLiteral, operator, right: IntegerLiteral| {
            let mut expressions = ExpressionTable::default();
            let left = leaf(&mut expressions, left);
            let right = leaf(&mut expressions, right);
            let root = exact(&mut expressions, left, operator, right);
            expressions.constant_integer_value(root)
        };
        assert_eq!(
            extent(anonymous(6), BinaryOperator::Divide, anonymous(2)),
            Some(3)
        );
        assert_eq!(
            extent(anonymous(7), BinaryOperator::Divide, anonymous(2)),
            None
        );
        assert_eq!(
            extent(landed(100, "u8"), BinaryOperator::Add, landed(100, "u8")),
            Some(200)
        );
        assert_eq!(
            extent(landed(200, "u8"), BinaryOperator::Add, landed(100, "u8")),
            None
        );
        assert_eq!(
            extent(landed(9, "u64"), BinaryOperator::Modulo, landed(4, "u64")),
            Some(1)
        );
        assert_eq!(
            extent(landed(9, "u64"), BinaryOperator::Modulo, landed(0, "u64")),
            None
        );
    }
}
