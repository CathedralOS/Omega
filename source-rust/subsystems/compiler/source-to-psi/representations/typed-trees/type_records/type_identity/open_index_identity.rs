/*
Fixed canonical index identity for open index expressions
(`wiki/spec/proofs/contracts.md#stable-canonical-index-identity`).

This module owns the small, law-independent canonicalization profile for
core binary and unary index expressions:
- closed subexpression evaluation (Exact integer arithmetic with strict
  carrier bounds, Wrapping fixed-width modular arithmetic, Saturating
  fixed-width clamped arithmetic, and closed Boolean connectives);
- fixed per-core-operation associative flattening, canonical commutative
  ordering, and directional neutral-element removal where the carrier and
  arithmetic policy genuinely justify each rule.

User-defined operations (`ExpressionNode::Call`), floats, trapping
arithmetic, unknown/generic carriers, distributive expansion, and
user-proved trait laws are never rewritten here.
*/

use crate::declaration_selection::{
    AuthoredDeclarationSelectionIntrinsic, AuthoredDeclarationSelectionKind,
    AuthoredDeclarationSelectionTarget,
};
use crate::source_state::TypedTrees;
use crate::source_state::const_integer::{self, ExactInteger};
use crate::source_state::data::TypeParameterKind;
use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, TableBinaryExpression, UnaryOperator,
};
use crate::source_state::type_system::type_identity::constraint_identity::{atom, compound};
use crate::source_state::type_system::type_identity::identity_context::TypeIdentityContext;
use crate::source_state::type_system::type_identity::substitution;
use crate::source_state::types::{
    PrimitiveType, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
use application_identity::type_identity::vocabulary::{IndexForm, Label};
use bignum::BigInt;
use numeric_literals::{IntegerLanding, IntegerLiteral, LandedIntegerType};
use numerics::arithmetic::ArithmeticDomain;
use numerics::integer_carrier::{FixedInteger, IntegerSign};
use numerics::intrinsics::CoreIntegerResult;
use symbols::{SymbolHandle, SymbolKind};

/// Maximum fixed integer width for closed Wrapping/Saturating constant folding
/// so enormous widths never allocate huge moduli during canonicalization.
const MAX_FOLDABLE_POLICY_WIDTH: u64 = 4096;

pub(crate) fn index_binary_operator_name(operator: BinaryOperator) -> IndexForm {
    match operator {
        BinaryOperator::Add => IndexForm::Add,
        BinaryOperator::And => IndexForm::And,
        BinaryOperator::BitwiseAnd => IndexForm::BitwiseAnd,
        BinaryOperator::BitwiseOr => IndexForm::BitwiseOr,
        BinaryOperator::BitwiseXor => IndexForm::BitwiseXor,
        BinaryOperator::Divide => IndexForm::Divide,
        BinaryOperator::Equal => IndexForm::Equal,
        BinaryOperator::Greater => IndexForm::Greater,
        BinaryOperator::GreaterOrEqual => IndexForm::GreaterOrEqual,
        BinaryOperator::Less => IndexForm::Less,
        BinaryOperator::LessOrEqual => IndexForm::LessOrEqual,
        BinaryOperator::Modulo => IndexForm::Modulo,
        BinaryOperator::Multiply => IndexForm::Multiply,
        BinaryOperator::NotEqual => IndexForm::NotEqual,
        BinaryOperator::Or => IndexForm::Or,
        BinaryOperator::ShiftLeft => IndexForm::ShiftLeft,
        BinaryOperator::ShiftRight => IndexForm::ShiftRight,
        BinaryOperator::Subtract => IndexForm::Subtract,
        BinaryOperator::CaseMembership => IndexForm::CaseMembership,
    }
}

/// Core carrier and policy classification of a canonicalized index node.
/// Unknown, floating-point, address, and user-defined carriers map to `Other`
/// and never receive core algebraic simplification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CoreOperandCarrier {
    ExactInteger(Option<LandedIntegerType>),
    PolicyInteger(FixedInteger, ArithmeticDomain),
    Boolean,
    Other,
}

/// Closed scalar value carried alongside its canonical encoding so enclosing
/// core operations can fold closed subexpressions and drop neutral elements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ClosedIndexValue {
    Integer {
        value: BigInt,
        landing: Option<IntegerLanding>,
    },
    Boolean(bool),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CoreNeutral {
    None,
    Zero,
    One,
    True,
    False,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CoreBinaryProfile {
    associative: bool,
    commutative: bool,
    left_neutral: CoreNeutral,
    right_neutral: CoreNeutral,
}

impl CoreBinaryProfile {
    const NONE: Self = Self {
        associative: false,
        commutative: false,
        left_neutral: CoreNeutral::None,
        right_neutral: CoreNeutral::None,
    };
}

/// Exact key for associative flattening: two nested core binary operations
/// flatten together only when they share the same operator, written policy,
/// explicit policy operand carriers, and effective operand carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CoreChainKey {
    operator: BinaryOperator,
    written_policy: ArithmeticDomain,
    policy_operands: Option<[FixedInteger; 2]>,
    effective_carrier: CoreOperandCarrier,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CoreChain {
    key: CoreChainKey,
    terms: Vec<CanonicalIndex>,
}

/// Result of canonicalizing one index expression under the fixed profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct CanonicalIndex {
    pub(crate) identity: String,
    pub(crate) closed: Option<ClosedIndexValue>,
    pub(crate) carrier: CoreOperandCarrier,
    pub(crate) rejected: bool,
    pub(crate) chain: Option<CoreChain>,
}

impl CanonicalIndex {
    pub(crate) fn opaque(identity: String, carrier: CoreOperandCarrier) -> Self {
        Self {
            identity,
            closed: None,
            carrier,
            rejected: false,
            chain: None,
        }
    }

    pub(crate) fn rejected(context: &TypeIdentityContext<'_>) -> Self {
        Self {
            identity: substitution::rejected(context),
            closed: None,
            carrier: CoreOperandCarrier::Other,
            rejected: true,
            chain: None,
        }
    }

    pub(crate) fn from_integer_literal(
        literal: &IntegerLiteral,
        context: &TypeIdentityContext<'_>,
    ) -> Self {
        let Some(value) = literal.value_bignum() else {
            return Self::rejected(context);
        };
        let landing = literal.landing();
        let carrier = match landing {
            None => CoreOperandCarrier::ExactInteger(None),
            Some(IntegerLanding {
                landed_type,
                domain: ArithmeticDomain::Exact,
            }) => CoreOperandCarrier::ExactInteger(Some(landed_type)),
            Some(IntegerLanding {
                landed_type: LandedIntegerType::Fixed(fixed),
                domain,
            }) => CoreOperandCarrier::PolicyInteger(fixed, domain),
            Some(_) => CoreOperandCarrier::Other,
        };
        Self::from_closed_integer(value, landing, carrier)
    }

    pub(crate) fn from_closed_integer(
        value: BigInt,
        landing: Option<IntegerLanding>,
        carrier: CoreOperandCarrier,
    ) -> Self {
        let identity = atom(IndexForm::Integer, &value.to_string());
        Self {
            identity,
            closed: Some(ClosedIndexValue::Integer { value, landing }),
            carrier,
            rejected: false,
            chain: None,
        }
    }

    pub(crate) fn from_closed_boolean(value: bool) -> Self {
        Self {
            identity: atom(IndexForm::Boolean, if value { "true" } else { "false" }),
            closed: Some(ClosedIndexValue::Boolean(value)),
            carrier: CoreOperandCarrier::Boolean,
            rejected: false,
            chain: None,
        }
    }

    pub(crate) fn closed_integer_value(&self) -> Option<&BigInt> {
        match &self.closed {
            Some(ClosedIndexValue::Integer { value, .. }) => Some(value),
            _ => None,
        }
    }
}

/// Fixed per-core-operation simplification inventory.
///
/// Every entry reflects genuine mathematical properties of the operation's
/// carrier and arithmetic policy:
/// - `Exact` integers: `+`, `*`, `&`, `|`, `^` are AC; `-` has right neutral `0`;
///   `+`, `|`, `^` have neutral `0`; `*` has neutral `1`. No annihilation.
/// - `Wrapping` fixed integers: `+`, `*` are AC with neutrals `0`, `1`;
///   `-` has right neutral `0`.
/// - `Saturating` fixed integers: unsigned `+`, `*` are AC with neutrals `0`, `1`;
///   signed `+`, `*` are commutative only (NOT associative!) with neutrals `0`, `1`;
///   `-` has right neutral `0`.
/// - `Trapping`, floats, shifts, divisions, comparisons, and unknown carriers:
///   no core algebraic rewriting.
/// - `Boolean`: `&&` (AC, neutral `true`), `||` (AC, neutral `false`).
fn core_binary_profile(operator: BinaryOperator, carrier: CoreOperandCarrier) -> CoreBinaryProfile {
    match carrier {
        CoreOperandCarrier::ExactInteger(_) => match operator {
            BinaryOperator::Add | BinaryOperator::BitwiseOr | BinaryOperator::BitwiseXor => {
                CoreBinaryProfile {
                    associative: true,
                    commutative: true,
                    left_neutral: CoreNeutral::Zero,
                    right_neutral: CoreNeutral::Zero,
                }
            }
            BinaryOperator::Multiply => CoreBinaryProfile {
                associative: true,
                commutative: true,
                left_neutral: CoreNeutral::One,
                right_neutral: CoreNeutral::One,
            },
            BinaryOperator::Subtract => CoreBinaryProfile {
                associative: false,
                commutative: false,
                left_neutral: CoreNeutral::None,
                right_neutral: CoreNeutral::Zero,
            },
            BinaryOperator::BitwiseAnd => CoreBinaryProfile {
                associative: true,
                commutative: true,
                left_neutral: CoreNeutral::None,
                right_neutral: CoreNeutral::None,
            },
            _ => CoreBinaryProfile::NONE,
        },
        CoreOperandCarrier::PolicyInteger(_, ArithmeticDomain::Wrapping) => match operator {
            BinaryOperator::Add => CoreBinaryProfile {
                associative: true,
                commutative: true,
                left_neutral: CoreNeutral::Zero,
                right_neutral: CoreNeutral::Zero,
            },
            BinaryOperator::Multiply => CoreBinaryProfile {
                associative: true,
                commutative: true,
                left_neutral: CoreNeutral::One,
                right_neutral: CoreNeutral::One,
            },
            BinaryOperator::Subtract => CoreBinaryProfile {
                associative: false,
                commutative: false,
                left_neutral: CoreNeutral::None,
                right_neutral: CoreNeutral::Zero,
            },
            _ => CoreBinaryProfile::NONE,
        },
        CoreOperandCarrier::PolicyInteger(fixed, ArithmeticDomain::Saturating) => {
            let associative = !fixed.is_signed();
            match operator {
                BinaryOperator::Add => CoreBinaryProfile {
                    associative,
                    commutative: true,
                    left_neutral: CoreNeutral::Zero,
                    right_neutral: CoreNeutral::Zero,
                },
                BinaryOperator::Multiply => CoreBinaryProfile {
                    associative,
                    commutative: true,
                    left_neutral: CoreNeutral::One,
                    right_neutral: CoreNeutral::One,
                },
                BinaryOperator::Subtract => CoreBinaryProfile {
                    associative: false,
                    commutative: false,
                    left_neutral: CoreNeutral::None,
                    right_neutral: CoreNeutral::Zero,
                },
                _ => CoreBinaryProfile::NONE,
            }
        }
        CoreOperandCarrier::PolicyInteger(_, ArithmeticDomain::Exact)
        | CoreOperandCarrier::PolicyInteger(_, ArithmeticDomain::Trapping) => {
            CoreBinaryProfile::NONE
        }
        CoreOperandCarrier::Boolean => match operator {
            BinaryOperator::And => CoreBinaryProfile {
                associative: true,
                commutative: true,
                left_neutral: CoreNeutral::True,
                right_neutral: CoreNeutral::True,
            },
            BinaryOperator::Or => CoreBinaryProfile {
                associative: true,
                commutative: true,
                left_neutral: CoreNeutral::False,
                right_neutral: CoreNeutral::False,
            },
            _ => CoreBinaryProfile::NONE,
        },
        CoreOperandCarrier::Other => CoreBinaryProfile::NONE,
    }
}

pub(crate) fn carrier_for_type_reference(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
) -> CoreOperandCarrier {
    if !program
        .type_reference_table
        .contains_type_reference(reference)
    {
        return CoreOperandCarrier::Other;
    }
    let (base, policy) = match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let Some(constraints) = program.type_reference_table.constraint_span(*constraints)
            else {
                return CoreOperandCarrier::Other;
            };
            let mut policy = ArithmeticDomain::Exact;
            for constraint in constraints {
                if let TypeConstraintNode::ArithmeticDomain(current) = constraint
                    && *current != ArithmeticDomain::Exact
                {
                    if policy != ArithmeticDomain::Exact && policy != *current {
                        return CoreOperandCarrier::Other;
                    }
                    policy = *current;
                }
            }
            (*base_type, policy)
        }
        _ => (reference, ArithmeticDomain::Exact),
    };
    match program.primitive_type_reference(base) {
        Some(PrimitiveType::Bool) if policy == ArithmeticDomain::Exact => {
            CoreOperandCarrier::Boolean
        }
        Some(primitive) => match (primitive.computational_integer(), policy) {
            (Some(integer), ArithmeticDomain::Exact) => {
                CoreOperandCarrier::ExactInteger(Some(integer))
            }
            (Some(LandedIntegerType::Fixed(fixed)), policy) => {
                CoreOperandCarrier::PolicyInteger(fixed, policy)
            }
            _ => CoreOperandCarrier::Other,
        },
        None => CoreOperandCarrier::Other,
    }
}

pub(crate) fn landing_for_carrier(carrier: CoreOperandCarrier) -> Option<IntegerLanding> {
    match carrier {
        CoreOperandCarrier::ExactInteger(Some(landed_type)) => Some(IntegerLanding {
            landed_type,
            domain: ArithmeticDomain::Exact,
        }),
        CoreOperandCarrier::PolicyInteger(fixed, domain) => Some(IntegerLanding {
            landed_type: LandedIntegerType::Fixed(fixed),
            domain,
        }),
        CoreOperandCarrier::ExactInteger(None)
        | CoreOperandCarrier::Boolean
        | CoreOperandCarrier::Other => None,
    }
}

pub(crate) fn carrier_for_symbol(program: &TypedTrees, symbol: SymbolHandle) -> CoreOperandCarrier {
    if !symbol.is_valid() {
        return CoreOperandCarrier::Other;
    }
    if let Some(declaration) = program.const_declaration_by_symbol(symbol) {
        return carrier_for_type_reference(program, declaration.declared_type);
    }
    if let Some(parameter) = program.data_type_parameter_by_symbol(symbol) {
        return match parameter.kind {
            TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference } => {
                carrier_for_type_reference(program, type_reference)
            }
            _ => CoreOperandCarrier::Other,
        };
    }
    if program.symbols.get(symbol).kind == SymbolKind::Parameter {
        let parent = program.symbols.get(symbol).parent;
        let state_parameters = program
            .machine_by_entry_state_symbol(parent)
            .map(|(_, state)| state.parameters)
            .or_else(|| {
                program.machine_holding_state(parent).and_then(|machine| {
                    program
                        .machine_states(machine)
                        .iter()
                        .find(|state| state.symbol == parent)
                        .map(|state| state.parameters)
                })
            })
            .or_else(|| {
                program
                    .machine_by_symbol(parent)
                    .and_then(|machine| program.machine_states(machine).first())
                    .map(|state| state.parameters)
            });
        if let Some(parameters) = state_parameters
            && let Some(parameters) = program.tables.state_parameters.span(parameters)
            && let Some(parameter) = parameters
                .iter()
                .find(|parameter| parameter.symbol == symbol)
        {
            return carrier_for_type_reference(program, parameter.type_reference);
        }
    }
    CoreOperandCarrier::Other
}

fn authored_core_integer_carrier(
    program: &TypedTrees,
    expression: ExpressionHandle,
) -> Option<CoreOperandCarrier> {
    let span = program.expression_table.source_span(expression);
    let mut found = None;
    for occurrence in program
        .expression_table
        .authored_selection_occurrences(expression)
    {
        let Some(row) = program.authored_declaration_selections().get(occurrence) else {
            continue;
        };
        if row.kind() != AuthoredDeclarationSelectionKind::Operator || row.source_span() != span {
            continue;
        }
        if let AuthoredDeclarationSelectionTarget::Intrinsic(
            AuthoredDeclarationSelectionIntrinsic::CoreIntegerOperator(signature),
        ) = row.target()
        {
            let carrier = match signature.result()? {
                CoreIntegerResult::Boolean => CoreOperandCarrier::Boolean,
                CoreIntegerResult::Integer(result) => {
                    if result.policy == ArithmeticDomain::Exact {
                        CoreOperandCarrier::ExactInteger(Some(LandedIntegerType::Fixed(
                            result.carrier,
                        )))
                    } else {
                        CoreOperandCarrier::PolicyInteger(result.carrier, result.policy)
                    }
                }
            };
            if found.is_some_and(|previous| previous != carrier) {
                return None;
            }
            found = Some(carrier);
        }
    }
    found
}

fn combine_exact_operand_carriers(
    left: CoreOperandCarrier,
    right: CoreOperandCarrier,
) -> CoreOperandCarrier {
    use CoreOperandCarrier as C;
    match (left, right) {
        (C::ExactInteger(Some(lc)), C::ExactInteger(Some(rc))) if lc == rc => {
            C::ExactInteger(Some(lc))
        }
        (C::ExactInteger(Some(carrier)), C::ExactInteger(None))
        | (C::ExactInteger(None), C::ExactInteger(Some(carrier))) => C::ExactInteger(Some(carrier)),
        (C::ExactInteger(None), C::ExactInteger(None)) => C::ExactInteger(None),
        (C::PolicyInteger(lc, lp), C::PolicyInteger(rc, rp)) if lc == rc && lp == rp => {
            C::PolicyInteger(lc, lp)
        }
        (C::PolicyInteger(fixed, policy), C::ExactInteger(None))
        | (C::ExactInteger(None), C::PolicyInteger(fixed, policy)) => {
            C::PolicyInteger(fixed, policy)
        }
        (
            C::PolicyInteger(fixed, policy),
            C::ExactInteger(Some(LandedIntegerType::Fixed(other))),
        )
        | (
            C::ExactInteger(Some(LandedIntegerType::Fixed(other))),
            C::PolicyInteger(fixed, policy),
        ) if fixed == other => C::PolicyInteger(fixed, policy),
        (C::Boolean, C::Boolean) => C::Boolean,
        _ => C::Other,
    }
}

fn wrap_to_fixed_integer(value: &BigInt, fixed: FixedInteger) -> Option<BigInt> {
    let width = usize::try_from(fixed.width()).ok()?;
    if fixed.width() > MAX_FOLDABLE_POLICY_WIDTH {
        return None;
    }
    let modulus = BigInt::from_u64(1).shl_bits(width);
    let (_, remainder) = value.div_rem(&modulus)?;
    let non_negative = if remainder.is_negative() {
        remainder.add(&modulus)
    } else {
        remainder
    };
    match fixed.sign() {
        IntegerSign::Unsigned => Some(non_negative),
        IntegerSign::Signed => {
            let half = BigInt::from_u64(1).shl_bits(width - 1);
            if non_negative >= half {
                Some(non_negative.sub(&modulus))
            } else {
                Some(non_negative)
            }
        }
    }
}

fn clamp_to_fixed_integer(value: &BigInt, fixed: FixedInteger) -> Option<BigInt> {
    let width = usize::try_from(fixed.width()).ok()?;
    if fixed.width() > MAX_FOLDABLE_POLICY_WIDTH {
        return None;
    }
    let one = BigInt::from_u64(1);
    let (min, max) = match fixed.sign() {
        IntegerSign::Unsigned => (BigInt::zero(), one.shl_bits(width).sub(&one)),
        IntegerSign::Signed => {
            let half = one.shl_bits(width - 1);
            (BigInt::zero().sub(&half), half.sub(&one))
        }
    };
    if value < &min {
        Some(min)
    } else if value > &max {
        Some(max)
    } else {
        Some(value.clone())
    }
}

fn fold_closed_binary(
    operator: BinaryOperator,
    effective_carrier: CoreOperandCarrier,
    left: &ClosedIndexValue,
    right: &ClosedIndexValue,
) -> Option<ClosedIndexValue> {
    match (effective_carrier, left, right) {
        (
            CoreOperandCarrier::ExactInteger(_),
            ClosedIndexValue::Integer {
                value: lv,
                landing: ll,
            },
            ClosedIndexValue::Integer {
                value: rv,
                landing: rl,
            },
        ) => {
            let ExactInteger::Value { value, landing } =
                const_integer::apply(operator, (lv.clone(), *ll), (rv.clone(), *rl))
            else {
                return None;
            };
            Some(ClosedIndexValue::Integer { value, landing })
        }
        (
            CoreOperandCarrier::PolicyInteger(
                fixed,
                policy @ (ArithmeticDomain::Wrapping | ArithmeticDomain::Saturating),
            ),
            ClosedIndexValue::Integer {
                value: lv,
                landing: ll,
            },
            ClosedIndexValue::Integer {
                value: rv,
                landing: rl,
            },
        ) => {
            let landing_matches = |landing: Option<IntegerLanding>| match landing {
                None => true,
                Some(landing) => {
                    landing.landed_type == LandedIntegerType::Fixed(fixed)
                        && (landing.domain == ArithmeticDomain::Exact || landing.domain == policy)
                }
            };
            if !landing_matches(*ll)
                || !landing_matches(*rl)
                || !fixed.admits(lv)
                || !fixed.admits(rv)
            {
                return None;
            }
            let exact = match operator {
                BinaryOperator::Add => lv.add(rv),
                BinaryOperator::Subtract => lv.sub(rv),
                BinaryOperator::Multiply => lv.mul(rv),
                _ => return None,
            };
            let result = match policy {
                ArithmeticDomain::Wrapping => wrap_to_fixed_integer(&exact, fixed)?,
                ArithmeticDomain::Saturating => clamp_to_fixed_integer(&exact, fixed)?,
                _ => return None,
            };
            Some(ClosedIndexValue::Integer {
                value: result,
                landing: Some(IntegerLanding {
                    landed_type: LandedIntegerType::Fixed(fixed),
                    domain: policy,
                }),
            })
        }
        (
            CoreOperandCarrier::Boolean,
            ClosedIndexValue::Boolean(lv),
            ClosedIndexValue::Boolean(rv),
        ) => match operator {
            BinaryOperator::And => Some(ClosedIndexValue::Boolean(*lv && *rv)),
            BinaryOperator::Or => Some(ClosedIndexValue::Boolean(*lv || *rv)),
            _ => None,
        },
        _ => None,
    }
}

fn is_neutral(
    term: &CanonicalIndex,
    neutral: CoreNeutral,
    effective_carrier: CoreOperandCarrier,
) -> bool {
    if term.rejected {
        return false;
    }
    match (neutral, &term.closed) {
        (CoreNeutral::None, _) => false,
        (
            CoreNeutral::Zero,
            Some(ClosedIndexValue::Integer {
                value,
                landing: Some(landing),
            }),
        ) if value.is_zero() => integer_landing_matches_carrier(*landing, effective_carrier),
        (
            CoreNeutral::Zero,
            Some(ClosedIndexValue::Integer {
                value,
                landing: None,
            }),
        ) => value.is_zero() && carrier_admits_integer(effective_carrier, value),
        (
            CoreNeutral::One,
            Some(ClosedIndexValue::Integer {
                value,
                landing: Some(landing),
            }),
        ) if value.is_one() => {
            integer_landing_matches_carrier(*landing, effective_carrier)
                && carrier_admits_integer(effective_carrier, value)
        }
        (
            CoreNeutral::One,
            Some(ClosedIndexValue::Integer {
                value,
                landing: None,
            }),
        ) => value.is_one() && carrier_admits_integer(effective_carrier, value),
        (CoreNeutral::True, Some(ClosedIndexValue::Boolean(true))) => {
            effective_carrier == CoreOperandCarrier::Boolean
        }
        (CoreNeutral::False, Some(ClosedIndexValue::Boolean(false))) => {
            effective_carrier == CoreOperandCarrier::Boolean
        }
        _ => false,
    }
}

fn integer_landing_matches_carrier(landing: IntegerLanding, carrier: CoreOperandCarrier) -> bool {
    match carrier {
        CoreOperandCarrier::ExactInteger(None) => landing.domain == ArithmeticDomain::Exact,
        CoreOperandCarrier::ExactInteger(Some(expected)) => {
            landing.landed_type == expected && landing.domain == ArithmeticDomain::Exact
        }
        CoreOperandCarrier::PolicyInteger(fixed, policy) => {
            landing.landed_type == LandedIntegerType::Fixed(fixed)
                && (landing.domain == ArithmeticDomain::Exact || landing.domain == policy)
        }
        CoreOperandCarrier::Boolean | CoreOperandCarrier::Other => false,
    }
}

fn carrier_admits_integer(carrier: CoreOperandCarrier, value: &BigInt) -> bool {
    match carrier {
        CoreOperandCarrier::ExactInteger(None) => true,
        CoreOperandCarrier::ExactInteger(Some(landed)) => landed.admits(value),
        CoreOperandCarrier::PolicyInteger(fixed, _) => fixed.admits(value),
        CoreOperandCarrier::Boolean | CoreOperandCarrier::Other => false,
    }
}

fn encode_binary_pair(key: CoreChainKey, left: String, right: String) -> String {
    let operator = index_binary_operator_name(key.operator);
    if key.written_policy == ArithmeticDomain::Exact {
        return compound(operator, [left, right]);
    }
    let carriers = key
        .policy_operands
        .expect("non-exact binary chain keys validate policy operands before encoding");
    let policy = atom(Label::Domain, key.written_policy.name());
    compound(
        operator,
        std::iter::once(policy)
            .chain(carriers.map(|carrier| atom(Label::Type, &carrier.to_string())))
            .chain([left, right]),
    )
}

fn encode_binary_chain(key: CoreChainKey, terms: &[CanonicalIndex]) -> String {
    let mut reversed = terms.iter().rev();
    let mut encoded = reversed
        .next()
        .expect("canonical binary chain has at least two terms")
        .identity
        .clone();
    for term in reversed {
        encoded = encode_binary_pair(key, term.identity.clone(), encoded);
    }
    encoded
}

pub(crate) fn normalize_unary(operator: UnaryOperator, operand: CanonicalIndex) -> CanonicalIndex {
    match operator {
        UnaryOperator::Dereference => CanonicalIndex::opaque(
            compound(IndexForm::Dereference, [operand.identity]),
            CoreOperandCarrier::Other,
        ),
        UnaryOperator::BitwiseNot => CanonicalIndex::opaque(
            compound(IndexForm::BitwiseNot, [operand.identity]),
            operand.carrier,
        ),
        UnaryOperator::LogicalNot => {
            if !operand.rejected
                && let Some(ClosedIndexValue::Boolean(value)) = operand.closed
            {
                return CanonicalIndex::from_closed_boolean(!value);
            }
            CanonicalIndex::opaque(
                compound(IndexForm::LogicalNot, [operand.identity]),
                CoreOperandCarrier::Boolean,
            )
        }
    }
}

pub(crate) fn normalize_binary(
    program: &TypedTrees,
    expression: ExpressionHandle,
    binary: TableBinaryExpression,
    left: CanonicalIndex,
    right: CanonicalIndex,
    context: &TypeIdentityContext<'_>,
) -> CanonicalIndex {
    let is_shift = matches!(
        binary.operator,
        BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
    );
    if binary.policy != ArithmeticDomain::Exact {
        let Some(carriers) = binary.policy_operands else {
            return CanonicalIndex::rejected(context);
        };
        let supports_policy = is_shift
            || matches!(
                binary.operator,
                BinaryOperator::Add
                    | BinaryOperator::Subtract
                    | BinaryOperator::Multiply
                    | BinaryOperator::Divide
                    | BinaryOperator::Modulo
            );
        if !supports_policy || (!is_shift && carriers[0] != carriers[1]) {
            return CanonicalIndex::rejected(context);
        }
    }

    let effective_carrier = if binary.policy != ArithmeticDomain::Exact {
        let carriers = binary
            .policy_operands
            .expect("policy operands validated above");
        if !is_shift && carriers[0] == carriers[1] {
            CoreOperandCarrier::PolicyInteger(carriers[0], binary.policy)
        } else {
            CoreOperandCarrier::Other
        }
    } else if let Some(authored) = authored_core_integer_carrier(program, expression) {
        authored
    } else {
        combine_exact_operand_carriers(left.carrier, right.carrier)
    };

    let any_rejected = left.rejected || right.rejected;
    if !any_rejected
        && let (Some(left_closed), Some(right_closed)) = (&left.closed, &right.closed)
        && let Some(folded) = fold_closed_binary(
            binary.operator,
            effective_carrier,
            left_closed,
            right_closed,
        )
    {
        return match folded {
            ClosedIndexValue::Integer { value, landing } => {
                CanonicalIndex::from_closed_integer(value, landing, effective_carrier)
            }
            ClosedIndexValue::Boolean(value) => CanonicalIndex::from_closed_boolean(value),
        };
    }

    let key = CoreChainKey {
        operator: binary.operator,
        written_policy: binary.policy,
        policy_operands: binary.policy_operands,
        effective_carrier,
    };

    let profile = if any_rejected {
        CoreBinaryProfile::NONE
    } else {
        core_binary_profile(binary.operator, effective_carrier)
    };

    if profile == CoreBinaryProfile::NONE {
        let identity = encode_binary_pair(key, left.identity, right.identity);
        return CanonicalIndex {
            identity,
            closed: None,
            carrier: result_carrier(binary.operator, effective_carrier),
            rejected: any_rejected,
            chain: None,
        };
    }

    if !profile.associative {
        if is_neutral(&right, profile.right_neutral, effective_carrier) {
            return left;
        }
        if is_neutral(&left, profile.left_neutral, effective_carrier) {
            return right;
        }
        let (first, second) = if profile.commutative && right.identity < left.identity {
            (right.identity, left.identity)
        } else {
            (left.identity, right.identity)
        };
        let identity = encode_binary_pair(key, first, second);
        return CanonicalIndex {
            identity,
            closed: None,
            carrier: result_carrier(binary.operator, effective_carrier),
            rejected: false,
            chain: None,
        };
    }

    let mut left = left;
    let mut terms = if left.chain.as_ref().is_some_and(|chain| chain.key == key) {
        left.chain.take().expect("checked matching chain").terms
    } else {
        let mut terms = Vec::with_capacity(2);
        terms.push(left);
        terms
    };
    push_chain_operand(&mut terms, right, key);
    if profile.left_neutral != CoreNeutral::None && profile.left_neutral == profile.right_neutral {
        let neutral = profile.left_neutral;
        if let Some(first_neutral_pos) = terms
            .iter()
            .position(|term| is_neutral(term, neutral, effective_carrier))
        {
            if first_neutral_pos == 0
                && terms[1..]
                    .iter()
                    .all(|term| is_neutral(term, neutral, effective_carrier))
            {
                return terms.swap_remove(0);
            }
            let mut write = first_neutral_pos;
            for read in (first_neutral_pos + 1)..terms.len() {
                if !is_neutral(&terms[read], neutral, effective_carrier) {
                    terms.swap(write, read);
                    write += 1;
                }
            }
            terms.truncate(write);
        }
    }

    if terms.len() == 1 {
        return terms.pop().expect("checked single term");
    }

    if profile.commutative && !terms.is_sorted_by(|a, b| a.identity <= b.identity) {
        terms.sort_by(|a, b| a.identity.cmp(&b.identity));
    }

    let identity = encode_binary_chain(key, &terms);
    CanonicalIndex {
        identity,
        closed: None,
        carrier: result_carrier(binary.operator, effective_carrier),
        rejected: false,
        chain: Some(CoreChain { key, terms }),
    }
}

fn push_chain_operand(
    terms: &mut Vec<CanonicalIndex>,
    mut operand: CanonicalIndex,
    key: CoreChainKey,
) {
    if operand.chain.as_ref().is_some_and(|chain| chain.key == key) {
        terms.extend(operand.chain.take().expect("checked matching chain").terms);
    } else {
        terms.push(operand);
    }
}

fn result_carrier(
    operator: BinaryOperator,
    operand_carrier: CoreOperandCarrier,
) -> CoreOperandCarrier {
    match operator {
        BinaryOperator::Equal
        | BinaryOperator::NotEqual
        | BinaryOperator::Less
        | BinaryOperator::LessOrEqual
        | BinaryOperator::Greater
        | BinaryOperator::GreaterOrEqual
        | BinaryOperator::CaseMembership
        | BinaryOperator::And
        | BinaryOperator::Or => CoreOperandCarrier::Boolean,
        _ => operand_carrier,
    }
}
