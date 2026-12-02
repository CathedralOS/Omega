//! Binary operator selection, operand hints, and address arithmetic result typing.

use semantic_vocabulary::{MachineId, ScalarType};
use symbols::{BuiltinTypeAtom, PrimitiveType};
use terminal_check_tables::Checked;

use crate::body::{Expression, ExpressionKind, Policy, Qualification, Strict, ValueType};
use crate::read::refuse_at;
use crate::source_state::expression::BinaryOperator;
use crate::{SourceOrigin, Unserved, reject};

/// Address arithmetic keeps the offset's u64 carrier independent of its result.
/// The shared source signatures distinguish offsets from address distances;
/// an expected address result cannot turn an anonymous count into an address.
pub(super) fn arithmetic_operand_hint(
    id: MachineId,
    operator: BinaryOperator,
    peer: Option<ScalarType>,
    expected: Option<ScalarType>,
    right_operand: bool,
) -> Checked<Option<ScalarType>> {
    let Some(ScalarType::Integer(address)) = peer else {
        return Ok(expected.or(peer));
    };
    if !matches!(operator, BinaryOperator::Add | BinaryOperator::Subtract) || !address.is_address()
    {
        return Ok(expected.or(peer));
    }
    let selected = crate::source_state::operator::integer_peer_operand_carrier(
        operator,
        PrimitiveType::Addr,
        right_operand,
    );
    match selected {
        PrimitiveType::Addr => Ok(peer),
        PrimitiveType::Integer(carrier) => {
            crate::read::types::atom_type(BuiltinTypeAtom::Integer(carrier), id).map(Some)
        }
        PrimitiveType::Bool
        | PrimitiveType::F32
        | PrimitiveType::F64
        | PrimitiveType::Selector
        | PrimitiveType::UnboundedInteger(_) => Err(refuse_at(
            id,
            Unserved::Typing("address arithmetic operand carrier"),
        )),
    }
}

/// Reuse the source address/count signatures and the ordinary exact-fit
/// judgment. Equal physical widths do not identify these operand carriers.
fn address_arithmetic_result(
    id: MachineId,
    operator: BinaryOperator,
    left: ScalarType,
    right: ScalarType,
) -> Checked<(Strict, ScalarType)> {
    let unserved = || refuse_at(id, Unserved::Expression("arithmetic on an address"));
    let primitive = |scalar| {
        PrimitiveType::from_builtin_atom(crate::read::types::scalar_atom(scalar, id)?)
            .ok_or_else(unserved)
    };
    let selected = crate::source_state::operator::builtin_integer_result_carrier(
        operator,
        [primitive(left)?, primitive(right)?],
    )
    .ok_or_else(unserved)?;
    let result = match selected {
        PrimitiveType::Addr => {
            if matches!(left, ScalarType::Integer(integer) if integer.is_address()) {
                left
            } else {
                right
            }
        }
        PrimitiveType::Integer(carrier) => {
            crate::read::types::atom_type(BuiltinTypeAtom::Integer(carrier), id)?
        }
        PrimitiveType::Bool
        | PrimitiveType::F32
        | PrimitiveType::F64
        | PrimitiveType::Selector
        | PrimitiveType::UnboundedInteger(_) => {
            return Err(unserved());
        }
    };
    let operation = match operator {
        BinaryOperator::Add => Strict::Add,
        BinaryOperator::Subtract => Strict::Subtract,
        _ => return Err(unserved()),
    };
    let admitted = match (result, left, right) {
        (ScalarType::Integer(result), ScalarType::Integer(left), ScalarType::Integer(right)) => {
            match operator {
                BinaryOperator::Add => result.admits_exact_add_operands(left, right),
                BinaryOperator::Subtract => result.admits_exact_subtract_operands(left, right),
                _ => false,
            }
        }
        _ => false,
    };
    if !admitted {
        return Err(refuse_at(id, Unserved::Typing("operand types")));
    }
    Ok((operation, result))
}

/// Builtin operator selection: which operation a binary operator names, and
/// its operand and result types. Builtin meaning is all the subset has: an
/// operator bound to a declared machine reaches the typed trees as a call.
/// `anonymous` says which operands are wholly anonymous in the source: a
/// literal that landed in its partner's carrier.
pub(in crate::read) fn binary_expression(
    id: MachineId,
    operator: BinaryOperator,
    left: Expression,
    right: Expression,
    anonymous: (bool, bool),
    suffix: Option<Policy>,
    source: SourceOrigin,
) -> Checked<Expression> {
    let address = |operand: &Expression| matches!(operand.result.and_then(ValueType::scalar), Some(ScalarType::Integer(integer)) if integer.is_address());
    let comparison = matches!(
        operator,
        BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
    );
    let (operation, policy, result) = if (address(&left) || address(&right)) && !comparison {
        let plain = |operand: &Expression| {
            operand
                .result
                .is_some_and(|value| value.qualification().is_none())
        };
        if suffix.is_some() || !plain(&left) || !plain(&right) {
            return Err(refuse_at(
                id,
                Unserved::Expression("arithmetic on an address"),
            ));
        }
        let (Some(left_type), Some(right_type)) = (
            left.result.and_then(ValueType::scalar),
            right.result.and_then(ValueType::scalar),
        ) else {
            return Err(refuse_at(id, Unserved::Typing("operand types")));
        };
        let (operation, result) = address_arithmetic_result(id, operator, left_type, right_type)?;
        (Some(operation), None, ValueType::plain(result))
    } else {
        binary_selection(
            id,
            operator,
            left.result,
            right.result,
            anonymous,
            suffix,
            (source, right.source),
        )?
    };
    let kind = match operation {
        Some(operation) => ExpressionKind::Strict {
            operation,
            policy,
            left: Box::new(left),
            right: Box::new(right),
        },
        None => ExpressionKind::ShortCircuit {
            conjunction: operator == BinaryOperator::And,
            left: Box::new(left),
            right: Box::new(right),
        },
    };
    Ok(Expression {
        call_context: None,
        kind,
        result: Some(result),
        source,
    })
}

/// A contract and an executable expression select the same operator from
/// the same operand types. The selected policy belongs to the operation;
/// this query neither builds an operation nor proves its formation condition.
pub(in crate::read) fn binary_selection(
    id: MachineId,
    operator: BinaryOperator,
    left: Option<ValueType>,
    right: Option<ValueType>,
    anonymous: (bool, bool),
    suffix: Option<Policy>,
    (source, right_source): (SourceOrigin, SourceOrigin),
) -> Checked<(Option<Strict>, Option<Policy>, ValueType)> {
    enum Operands {
        /// Same integer type; the result has it.
        Arithmetic,
        /// Same integer carrier, retaining its selected qualification.
        Bitwise,
        /// Integer value and integer count, each its own type; the result
        /// has the value's type.
        Shift,
        /// Integer values, or two Booleans; the result is Boolean.
        Equality,
        /// Integer values; the result is Boolean.
        Ordering,
    }
    let unserved = |what| refuse_at(id, Unserved::Expression(what));
    if suffix.is_some() {
        let operation = crate::policy::suffixed(operator).map_err(unserved)?;
        if anonymous == (true, true) {
            return Err(reject(id, source, crate::policy::WHOLLY_ANONYMOUS));
        }
        for operand in [left, right] {
            match operand {
                Some(ValueType::Scalar(ScalarType::Integer(integer), Qualification::NONE))
                    if integer.is_unbounded() =>
                {
                    return Err(reject(
                        id,
                        source,
                        "policy operators do not apply to unbounded integers `i` and `u`",
                    ));
                }
                Some(ValueType::Scalar(ScalarType::Integer(_), Qualification::NONE)) => {}
                Some(ValueType::Scalar(..) | ValueType::Record(..)) => {
                    return Err(reject(id, source, crate::policy::QUALIFIED_OPERAND));
                }
                Some(ValueType::Rigid(_)) | None => {
                    return Err(unserved(crate::policy::QUALIFIED_OPERAND));
                }
            }
        }
        // A suffix chooses a carrier-specific operation, so mismatched
        // carriers are invalid source. Only a shift count keeps its own type.
        if !crate::policy::shifts(operation)
            && left.and_then(ValueType::scalar) != right.and_then(ValueType::scalar)
        {
            return Err(reject(
                id,
                right_source,
                "policy operator operand types differ",
            ));
        }
    }
    let typing = |what| refuse_at(id, Unserved::Typing(what));
    let (Some(left_type), Some(right_type)) = (left, right) else {
        return Err(typing("Unit operand"));
    };
    // Core signatures accept plain scalars and single arithmetic policies.
    // Declared domains need their own operator declaration and arrive as calls.
    let carried = |value_type| match value_type {
        // domains.md, "Operands": builtin operators take unqualified
        // operands only. An arithmetic policy is the one qualification that
        // gives the bare operator a meaning; an operand that carries a
        // declared domain has no builtin operator.
        ValueType::Scalar(carrier, qualification) if qualification.domains.is_empty() => {
            Some((carrier, qualification.policy))
        }
        ValueType::Scalar(..) | ValueType::Record(_, _, _) | ValueType::Rigid(_) => None,
    };
    let (Some((left_type, left_policy)), Some((right_type, right_policy))) =
        (carried(left_type), carried(right_type))
    else {
        return Err(refuse_at(
            id,
            Unserved::Expression(
                "operator on an operand that is not a plain or policy-qualified scalar",
            ),
        ));
    };
    let (operation, operands) = match operator {
        BinaryOperator::And | BinaryOperator::Or => {
            if left_type != ScalarType::Boolean || right_type != ScalarType::Boolean {
                return Err(typing("short-circuit operand is not bool"));
            }
            return Ok((None, None, ValueType::plain(ScalarType::Boolean)));
        }
        BinaryOperator::CaseMembership => {
            return Err(refuse_at(id, Unserved::Expression("case membership")));
        }
        BinaryOperator::Add => (Strict::Add, Operands::Arithmetic),
        BinaryOperator::Subtract => (Strict::Subtract, Operands::Arithmetic),
        BinaryOperator::Multiply => (Strict::Multiply, Operands::Arithmetic),
        BinaryOperator::Divide => (Strict::Divide, Operands::Arithmetic),
        BinaryOperator::Modulo => (Strict::Remainder, Operands::Arithmetic),
        BinaryOperator::BitwiseAnd => (Strict::BitwiseAnd, Operands::Bitwise),
        BinaryOperator::BitwiseOr => (Strict::BitwiseOr, Operands::Bitwise),
        BinaryOperator::BitwiseXor => (Strict::BitwiseXor, Operands::Bitwise),
        BinaryOperator::ShiftLeft => (Strict::ShiftLeft, Operands::Shift),
        BinaryOperator::ShiftRight => (Strict::ShiftRight, Operands::Shift),
        BinaryOperator::Equal => (Strict::Equal, Operands::Equality),
        BinaryOperator::NotEqual => (Strict::NotEqual, Operands::Equality),
        BinaryOperator::Less => (Strict::Less, Operands::Ordering),
        BinaryOperator::LessOrEqual => (Strict::LessOrEqual, Operands::Ordering),
        BinaryOperator::Greater => (Strict::Greater, Operands::Ordering),
        BinaryOperator::GreaterOrEqual => (Strict::GreaterOrEqual, Operands::Ordering),
    };
    // A count has its own carrier and qualification. Only the shifted value
    // selects a shift policy. The other families require any two operand
    // policies to agree, regardless of where a plain operand came from.
    let operand_policy = operator
        .core_integer_policy(Policy::domain(left_policy), Policy::domain(right_policy))
        .map(Policy::of_domain)
        .ok_or_else(|| typing("operands under two arithmetic policies"))?;
    // A qualified operand and a plain operand must share a carrier. A
    // shift is exempt because its count has an independent type.
    if !operator.is_shift()
        && left_policy.is_some() != right_policy.is_some()
        && left_type != right_type
    {
        return Err(reject(
            id,
            right_source,
            "no arithmetic-policy operator takes a policy-qualified operand and a plain \
             operand of another carrier; cast one operand so both have the same carrier",
        ));
    }
    let integer = |scalar_type| matches!(scalar_type, ScalarType::Integer(_));
    let boolean = ValueType::plain(ScalarType::Boolean);
    // Only an operand's qualification carries through to the computed value.
    // A suffix selects the operation at this node and leaves the type bare.
    let computed = |carrier| {
        let qualifications = operand_policy.map_or(Qualification::NONE, Qualification::of_policy);
        ValueType::Scalar(carrier, qualifications)
    };
    let policy = suffix.or(operand_policy);
    let unbounded = |scalar_type: ScalarType| {
        scalar_type
            .as_integer()
            .is_some_and(semantic_vocabulary::IntegerType::is_unbounded)
    };
    if matches!(operands, Operands::Bitwise | Operands::Shift)
        && (unbounded(left_type) || unbounded(right_type))
    {
        return Err(reject(
            id,
            source,
            "bitwise and shift operators do not apply to unbounded integers `i` and `u`",
        ));
    }
    let result = match operands {
        Operands::Arithmetic | Operands::Bitwise
            if integer(left_type) && left_type == right_type =>
        {
            computed(left_type)
        }
        Operands::Arithmetic
            if integer(left_type) && integer(right_type) && left_type != right_type =>
        {
            return Err(reject(
                id,
                right_source,
                format!(
                    "integer arithmetic operand types differ: `{}` and `{}`; convert one operand explicitly so both share one carrier",
                    crate::read::rejections::scalar_named(left_type),
                    crate::read::rejections::scalar_named(right_type),
                ),
            ));
        }
        Operands::Shift if integer(left_type) && integer(right_type) => computed(left_type),
        // A comparison compares the stored values, whatever policy either
        // carries ("they compare the stored values and return `bool`").
        // Terminal Psi comparisons retain both integer carriers and relate
        // their exact values. They need no common carrier or inserted cast;
        // native lowering implements that same mixed-sign relation.
        Operands::Equality | Operands::Ordering
            if integer(left_type)
                && integer(right_type)
                && (left_type == right_type
                    || (left_policy.is_none()
                        && right_policy.is_none()
                        && suffix.is_none()
                        && left_type
                            .as_integer()
                            .is_some_and(|integer| !integer.is_address())
                        && right_type
                            .as_integer()
                            .is_some_and(|integer| !integer.is_address()))) =>
        {
            boolean
        }
        Operands::Equality
            if left_type == ScalarType::Boolean && right_type == ScalarType::Boolean =>
        {
            boolean
        }
        Operands::Equality
            if left_type == ScalarType::Boolean || right_type == ScalarType::Boolean =>
        {
            return Err(reject(
                id,
                right_source,
                format!(
                    "built-in equality cannot compare {} with {}",
                    crate::read::rejections::scalar_named(left_type),
                    crate::read::rejections::scalar_named(right_type),
                ),
            ));
        }
        Operands::Arithmetic
            if left_type.as_ieee_float().is_some()
                && right_type.as_ieee_float().is_some()
                && left_type != right_type =>
        {
            let name = |scalar| match scalar {
                ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32) => "f32",
                ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64) => "f64",
                _ => unreachable!("the mismatch has two known float formats"),
            };
            return Err(reject(
                id,
                right_source,
                format!(
                    "float arithmetic operand types differ: {} and {}; this operation has no implicit format conversion",
                    name(left_type),
                    name(right_type),
                ),
            ));
        }
        Operands::Arithmetic
        | Operands::Bitwise
        | Operands::Shift
        | Operands::Equality
        | Operands::Ordering => return Err(typing("operand types")),
    };
    Ok((
        Some(operation),
        match operands {
            Operands::Arithmetic | Operands::Shift => policy,
            // Bitwise operations preserve a qualification but are total.
            Operands::Bitwise | Operands::Equality | Operands::Ordering => None,
        },
        result,
    ))
}
