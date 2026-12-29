use super::sort_by_key_if_needed;
use operation_evidence::value_ranges::{MachineValueRanges, ValueOrder, ValueRange};
use semantic_vocabulary::{
    IntegerMathLiteral, IntegerMathTerm, IntegerValue, Proposition, ScalarTerm, ValueId,
};
use terminal_psi::{TerminalMachine, TerminalMachineResult};

pub(super) struct ExpectedMachineFacts {
    pub(super) ranges: MachineValueRanges,
    pub(super) orders: Vec<((ValueId, ValueId), ValueOrder)>,
}

/// Independently derive entry parameter bounds, return bounds, and parameter orderings
/// directly from a `TerminalMachine`'s checked contract without calling any compiler producer.
pub(super) fn independent_extract_machine_facts(machine: &TerminalMachine) -> ExpectedMachineFacts {
    let mut parameter_bounds: Vec<(ValueId, Option<ValueRange>)> = Vec::new();
    for parameter in &machine.parameters {
        if let Some(carrier_range) = ValueRange::from_scalar_type(parameter.scalar_type) {
            parameter_bounds.push((parameter.id, Some(carrier_range)));
        }
    }
    sort_by_key_if_needed(&mut parameter_bounds, |(value_id, _)| *value_id);

    let mut parameter_orders: Vec<((ValueId, ValueId), ValueOrder)> = Vec::new();
    if !parameter_bounds.is_empty() {
        for proposition in machine
            .contract
            .requires
            .iter()
            .chain(&machine.contract.source_checked_requires)
        {
            ingest_proposition(proposition, &mut parameter_bounds, &mut parameter_orders);
        }
    }

    sort_by_key_if_needed(&mut parameter_orders, |(pair, _)| *pair);
    parameter_orders.dedup_by(|later, earlier| {
        if later.0 != earlier.0 {
            return false;
        }
        earlier.1 = earlier.1.intersect(later.1);
        true
    });

    let parameters: Vec<(ValueId, ValueRange)> = parameter_bounds
        .into_iter()
        .filter_map(|(value_id, range)| range.map(|resolved| (value_id, resolved)))
        .collect();

    let return_range = match &machine.result {
        TerminalMachineResult::Scalar(result_value) => {
            if let Some(carrier_range) = ValueRange::from_scalar_type(result_value.scalar_type) {
                let mut result_bounds = [(result_value.id, Some(carrier_range))];
                let mut ignored_orders = Vec::new();
                for ensures_clause in &machine.contract.ensures {
                    ingest_proposition(
                        &ensures_clause.proposition,
                        &mut result_bounds,
                        &mut ignored_orders,
                    );
                }
                result_bounds[0].1
            } else {
                None
            }
        }
        TerminalMachineResult::Unit | TerminalMachineResult::Structural(_) => None,
    };

    ExpectedMachineFacts {
        ranges: MachineValueRanges {
            parameters,
            return_range,
        },
        orders: parameter_orders,
    }
}

#[derive(Clone, Copy)]
enum ContractOperand {
    Value(ValueId),
    Constant(i128),
}

fn scalar_operand(term: &ScalarTerm) -> Option<ContractOperand> {
    match term {
        ScalarTerm::Value { id, .. } => Some(ContractOperand::Value(*id)),
        ScalarTerm::Integer { value, .. } => integer_to_i128(*value).map(ContractOperand::Constant),
        ScalarTerm::Boolean(flag) => Some(ContractOperand::Constant(i128::from(*flag))),
        ScalarTerm::IntegerWiden { operand, .. } => scalar_operand(operand),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => None,
    }
}

fn math_operand(term: &IntegerMathTerm) -> Option<ContractOperand> {
    match term {
        IntegerMathTerm::MathValue { value, .. } => Some(ContractOperand::Value(*value)),
        IntegerMathTerm::IntegerLiteral(literal) => {
            math_literal_to_i128(*literal).map(ContractOperand::Constant)
        }
        IntegerMathTerm::Embed(inner) => scalar_operand(inner),
        IntegerMathTerm::Add(_, _)
        | IntegerMathTerm::Subtract(_, _)
        | IntegerMathTerm::Multiply(_, _)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(_, _)
        | IntegerMathTerm::Remainder(_, _) => None,
    }
}

fn integer_to_i128(value: IntegerValue) -> Option<i128> {
    match value {
        IntegerValue::Signed(signed) => Some(signed),
        IntegerValue::Unsigned(unsigned) => i128::try_from(unsigned).ok(),
    }
}

fn math_literal_to_i128(literal: IntegerMathLiteral) -> Option<i128> {
    if literal.negative() {
        if literal.magnitude() == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else {
            i128::try_from(literal.magnitude())
                .ok()
                .map(|magnitude| -magnitude)
        }
    } else {
        i128::try_from(literal.magnitude()).ok()
    }
}

fn ingest_proposition(
    proposition: &Proposition,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<((ValueId, ValueId), ValueOrder)>,
) {
    match proposition {
        Proposition::Conjunction(parts) => {
            for part in parts {
                ingest_proposition(part, bounds, orders);
            }
        }
        Proposition::Equal(left, right) => {
            match (left, right) {
                (ScalarTerm::Boolean(expected_flag), other)
                | (other, ScalarTerm::Boolean(expected_flag)) => {
                    ingest_boolean_scalar(other, *expected_flag, bounds, orders);
                }
                (
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(..)
                    | ScalarTerm::Value { .. }
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. },
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(..)
                    | ScalarTerm::Value { .. }
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. },
                ) => {}
            }
            ingest_comparison(
                scalar_operand(left),
                scalar_operand(right),
                ValueOrder::EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::LessThan(left, right) => {
            ingest_comparison(
                scalar_operand(left),
                scalar_operand(right),
                ValueOrder::LESS,
                bounds,
                orders,
            );
        }
        Proposition::LessOrEqual(left, right) => {
            ingest_comparison(
                scalar_operand(left),
                scalar_operand(right),
                ValueOrder::LESS_OR_EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::IntegerMathEqual(left, right) => {
            ingest_comparison(
                math_operand(left),
                math_operand(right),
                ValueOrder::EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::IntegerMathLessThan(left, right) => {
            ingest_comparison(
                math_operand(left),
                math_operand(right),
                ValueOrder::LESS,
                bounds,
                orders,
            );
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            ingest_comparison(
                math_operand(left),
                math_operand(right),
                ValueOrder::LESS_OR_EQUAL,
                bounds,
                orders,
            );
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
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

fn ingest_boolean_scalar(
    term: &ScalarTerm,
    expected_flag: bool,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<((ValueId, ValueId), ValueOrder)>,
) {
    let (left, right, base_order) = match term {
        ScalarTerm::BooleanNot { operand } => {
            ingest_boolean_scalar(operand, !expected_flag, bounds, orders);
            return;
        }
        ScalarTerm::IntegerLessThan { left, right, .. } => (left, right, ValueOrder::LESS),
        ScalarTerm::IntegerLessOrEqual { left, right, .. } => {
            (left, right, ValueOrder::LESS_OR_EQUAL)
        }
        ScalarTerm::IntegerEqual { left, right, .. } => (left, right, ValueOrder::EQUAL),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::Integer { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => return,
    };
    let effective_order = if expected_flag {
        base_order
    } else {
        base_order.negated()
    };
    ingest_comparison(
        scalar_operand(left),
        scalar_operand(right),
        effective_order,
        bounds,
        orders,
    );
}

fn ingest_comparison(
    left: Option<ContractOperand>,
    right: Option<ContractOperand>,
    order: ValueOrder,
    bounds: &mut [(ValueId, Option<ValueRange>)],
    orders: &mut Vec<((ValueId, ValueId), ValueOrder)>,
) {
    let (target_value, constant_value, resolved_order) = match (left, right) {
        (Some(ContractOperand::Value(left_id)), Some(ContractOperand::Value(right_id))) => {
            if left_id != right_id
                && bounds
                    .binary_search_by_key(&left_id, |(candidate_id, _)| *candidate_id)
                    .is_ok()
                && bounds
                    .binary_search_by_key(&right_id, |(candidate_id, _)| *candidate_id)
                    .is_ok()
            {
                let canonical = if left_id <= right_id {
                    ((left_id, right_id), order)
                } else {
                    ((right_id, left_id), order.reversed())
                };
                orders.push(canonical);
            }
            return;
        }
        (Some(ContractOperand::Value(value_id)), Some(ContractOperand::Constant(constant))) => {
            (value_id, constant, order)
        }
        (Some(ContractOperand::Constant(constant)), Some(ContractOperand::Value(value_id))) => {
            (value_id, constant, order.reversed())
        }
        _ => return,
    };

    let narrowed_bound = if resolved_order == ValueOrder::LESS {
        constant_value
            .checked_sub(1)
            .and_then(|upper| ValueRange::new(i128::MIN, upper))
    } else if resolved_order == ValueOrder::LESS_OR_EQUAL {
        ValueRange::new(i128::MIN, constant_value)
    } else if resolved_order == ValueOrder::LESS.reversed() {
        constant_value
            .checked_add(1)
            .and_then(|lower| ValueRange::new(lower, i128::MAX))
    } else if resolved_order == ValueOrder::LESS_OR_EQUAL.reversed() {
        ValueRange::new(constant_value, i128::MAX)
    } else if resolved_order == ValueOrder::EQUAL {
        ValueRange::new(constant_value, constant_value)
    } else {
        None
    };

    if let Some(bound) = narrowed_bound
        && let Ok(position) =
            bounds.binary_search_by_key(&target_value, |(candidate_id, _)| *candidate_id)
    {
        bounds[position].1 = bounds[position]
            .1
            .and_then(|current| current.intersect(bound));
    }
}
