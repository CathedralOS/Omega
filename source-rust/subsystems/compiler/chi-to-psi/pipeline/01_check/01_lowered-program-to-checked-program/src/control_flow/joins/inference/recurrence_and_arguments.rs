// Recurrence input invariants and join argument literal-bound lookup.

use super::*;

/// Proposes loop-head invariants preserved across tail calls (verified on entry and backedges).
pub(super) fn recurrence_input_invariant(
    machine: &TerminalMachine,
    head: &terminal_psi::Block,
    order_trial: &mut Option<(BlockId, Proposition)>,
) -> Option<Proposition> {
    machine.ranked_scc.as_ref()?;
    let terminal_psi::Terminator::Jump {
        target, arguments, ..
    } = &machine.block(&machine.entry)?.terminator
    else {
        return None;
    };
    if *target != head.id || arguments.len() != head.parameters.len() {
        return None;
    }
    let mut candidates = Vec::new();
    // A loop-invariant scalar parameter (entry passes `m`, backedges pass `p` or `m`)
    // preserves `p == m` for loop-exit `ensures` and const-generic extents.
    for (param_index, (param, &entry_arg)) in head.parameters.iter().zip(arguments).enumerate() {
        let forwarded_everywhere = machine.blocks.iter().all(|block| match &block.terminator {
            terminal_psi::Terminator::Jump {
                target: target_block,
                arguments: args,
                ..
            } if *target_block == head.id && block.id != machine.entry => {
                args.get(param_index) == Some(&param.id)
                    || args.get(param_index) == Some(&entry_arg)
            }
            terminal_psi::Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => [when_true, when_false].into_iter().all(|succ| {
                succ.target != head.id
                    || block.id == machine.entry
                    || succ.arguments.get(param_index) == Some(&param.id)
                    || succ.arguments.get(param_index) == Some(&entry_arg)
            }),
            terminal_psi::Terminator::EliminateEmpty { .. }
            | terminal_psi::Terminator::InvokeNoNormal { .. }
            | terminal_psi::Terminator::ExternalCompletion { .. }
            | terminal_psi::Terminator::Jump { .. }
            | terminal_psi::Terminator::StructuralCase { .. }
            | terminal_psi::Terminator::Return { .. }
            | terminal_psi::Terminator::ReturnUnit { .. }
            | terminal_psi::Terminator::ReturnStructural { .. }
            | terminal_psi::Terminator::Crash { .. }
            | terminal_psi::Terminator::PrivilegeExit { .. } => true,
        });
        if forwarded_everywhere && param.id != entry_arg {
            candidates.push(Proposition::Equal(
                ScalarTerm::value(param.id, param.scalar_type),
                ScalarTerm::value(entry_arg, param.scalar_type),
            ));
        }
    }
    let mut bounds = Vec::new();
    for clause in &machine.ensures {
        // Strip reflexive `a == a` call-argument premises before proposing bounds.
        let mut candidate = &clause.proposition;
        while let Proposition::Implication {
            premise,
            conclusion,
        } = candidate
        {
            let terms = match premise.as_ref() {
                Proposition::Conjunction(terms) => terms.as_slice(),
                term @ Proposition::Truth
                | term @ Proposition::Falsehood
                | term @ Proposition::Atom(_)
                | term @ Proposition::CpuSupports(_)
                | term @ Proposition::Equal(..)
                | term @ Proposition::LessThan(..)
                | term @ Proposition::LessOrEqual(..)
                | term @ Proposition::IntegerMathEqual(..)
                | term @ Proposition::IntegerMathLessThan(..)
                | term @ Proposition::IntegerMathLessOrEqual(..)
                | term @ Proposition::IeeeFloatComparison { .. }
                | term @ Proposition::ScalarIeeeFloatComparison { .. }
                | term @ Proposition::StructuralCaseMembership { .. }
                | term @ Proposition::Disjunction(_)
                | term @ Proposition::Implication { .. }
                | term @ Proposition::ContentConservation(_)
                | term @ Proposition::FloatIntegerConversion(_)
                | term @ Proposition::IeeeFloatIntegerExact { .. }
                | term @ Proposition::IntegerIeeeFloatExact { .. }
                | term @ Proposition::DeclarationIdentity(_)
                | term @ Proposition::IsMere(_)
                | term @ Proposition::Squash(_)
                | term @ Proposition::Boxed(_)
                | term @ Proposition::Universal { .. }
                | term @ Proposition::PortWritten { .. }
                | term @ Proposition::ModelSpecificWritten { .. } => std::slice::from_ref(term),
            };
            if !terms
                .iter()
                .all(|term| matches!(term, Proposition::Equal(left, right) if left == right))
            {
                break;
            }
            candidate = conclusion;
        }
        collect_ordered_input_bounds(candidate, &machine.result, arguments, head, &mut bounds);
        let Proposition::Equal(left, right) = candidate else {
            continue;
        };
        for side in [left, right] {
            if side.scalar_type().as_integer().is_none() {
                continue;
            }
            let mut pending = vec![side];
            let mut closed = true;
            while let Some(term) = pending.pop() {
                match term {
                    ScalarTerm::Value { .. } | semantic_vocabulary::scalar_integer_literal!() => {}
                    ScalarTerm::WrappingIntegerAdd { left, right, .. }
                    | ScalarTerm::WrappingIntegerSubtract { left, right, .. }
                    | ScalarTerm::WrappingIntegerMultiply { left, right, .. }
                    | ScalarTerm::ExactIntegerAdd { left, right, .. }
                    | ScalarTerm::ExactIntegerSubtract { left, right, .. }
                    | ScalarTerm::ExactIntegerMultiply { left, right, .. } => {
                        pending.push(left);
                        pending.push(right);
                    }
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::Boolean(_)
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
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::IeeeFloatBits { .. } => {
                        closed = false;
                        break;
                    }
                }
            }
            if !closed {
                continue;
            }
            let mut current = side.clone();
            let mut bound = true;
            current.remap_value_ids(|value_id| {
                if let Some(arg_index) = arguments.iter().position(|argument| *argument == value_id)
                {
                    head.parameters[arg_index].id
                } else {
                    bound = false;
                    value_id
                }
            });
            if bound && current != *side {
                candidates.push(Proposition::Equal(current, side.clone()));
            }
        }
    }
    if !bounds.is_empty() {
        *order_trial = Some((head.id, connective(bounds, true)));
    }
    (!candidates.is_empty()).then(|| connective(candidates, true))
}

/// Whether `term` is (or computes an integer from) the machine's scalar result
/// or an integer projection of its structural result (record/sum field, nested
/// field, runtime-indexed read, or view extent).
fn mentions_result_integer_term(
    term: &ScalarTerm,
    result: &terminal_psi::TerminalMachineResult,
) -> bool {
    match result {
        terminal_psi::TerminalMachineResult::Unit => false,
        terminal_psi::TerminalMachineResult::Scalar(scalar) => {
            if !matches!(scalar.scalar_type, ScalarType::Integer(_)) {
                return false;
            }
            match term {
                ScalarTerm::Value { id, scalar_type } => {
                    *id == scalar.id && *scalar_type == scalar.scalar_type
                }
                ScalarTerm::IntegerWiden { operand, .. }
                | ScalarTerm::IntegerExactCast { operand, .. } => {
                    mentions_result_integer_term(operand, result)
                }
                ScalarTerm::ExactIntegerAdd { left, right, .. }
                | ScalarTerm::ExactIntegerSubtract { left, right, .. }
                | ScalarTerm::ExactIntegerMultiply { left, right, .. }
                | ScalarTerm::ExactIntegerDivide { left, right, .. }
                | ScalarTerm::ExactIntegerRemainder { left, right, .. }
                | ScalarTerm::ExactIntegerShiftLeft {
                    value: left,
                    count: right,
                    ..
                }
                | ScalarTerm::ExactIntegerShiftRight {
                    value: left,
                    count: right,
                    ..
                } => {
                    mentions_result_integer_term(left, result)
                        || mentions_result_integer_term(right, result)
                }
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::Application { .. }
                | ScalarTerm::StructuralRead { .. }
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::IntegerField { .. }
                | ScalarTerm::IeeeFloatField { .. }
                | ScalarTerm::ViewExtent { .. }
                | ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
                | ScalarTerm::IntegerBitwiseAnd { .. }
                | ScalarTerm::IntegerBitwiseNot { .. }
                | ScalarTerm::IntegerBitwiseOr { .. }
                | ScalarTerm::IntegerBitwiseXor { .. }
                | ScalarTerm::WrappingIntegerShiftLeft { .. }
                | ScalarTerm::WrappingIntegerShiftRight { .. }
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
                | ScalarTerm::IeeeFloatBits { .. } => false,
            }
        }
        terminal_psi::TerminalMachineResult::Structural(structural) => match term {
            ScalarTerm::IntegerField { root, .. } | ScalarTerm::ViewExtent { root, .. } => {
                *root == structural.place
            }
            ScalarTerm::StructuralRead {
                root, scalar_type, ..
            } => *root == structural.place && matches!(scalar_type, ScalarType::Integer(_)),
            ScalarTerm::IntegerWiden { operand, .. }
            | ScalarTerm::IntegerExactCast { operand, .. } => {
                mentions_result_integer_term(operand, result)
            }
            ScalarTerm::ExactIntegerAdd { left, right, .. }
            | ScalarTerm::ExactIntegerSubtract { left, right, .. }
            | ScalarTerm::ExactIntegerMultiply { left, right, .. }
            | ScalarTerm::ExactIntegerDivide { left, right, .. }
            | ScalarTerm::ExactIntegerRemainder { left, right, .. }
            | ScalarTerm::ExactIntegerShiftLeft {
                value: left,
                count: right,
                ..
            }
            | ScalarTerm::ExactIntegerShiftRight {
                value: left,
                count: right,
                ..
            } => {
                mentions_result_integer_term(left, result)
                    || mentions_result_integer_term(right, result)
            }
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::Boolean(_)
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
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
            | ScalarTerm::IeeeFloatBits { .. } => false,
        },
    }
}

fn math_term_mentions_result(
    term: &semantic_vocabulary::IntegerMathTerm,
    result: &terminal_psi::TerminalMachineResult,
) -> bool {
    use semantic_vocabulary::IntegerMathTerm;
    match term {
        IntegerMathTerm::Embed(scalar) => mentions_result_integer_term(scalar, result),
        IntegerMathTerm::Add(left, right)
        | IntegerMathTerm::Subtract(left, right)
        | IntegerMathTerm::Multiply(left, right)
        | IntegerMathTerm::Quotient(left, right)
        | IntegerMathTerm::Remainder(left, right) => {
            math_term_mentions_result(left, result) || math_term_mentions_result(right, result)
        }
        IntegerMathTerm::ShiftLeft { value, count } => {
            math_term_mentions_result(value, result) || math_term_mentions_result(count, result)
        }
        IntegerMathTerm::IntegerLiteral(_) | IntegerMathTerm::MathValue { .. } => false,
    }
}

fn math_term_scalar_input(term: &semantic_vocabulary::IntegerMathTerm) -> Option<ScalarTerm> {
    use semantic_vocabulary::IntegerMathTerm;
    match term {
        IntegerMathTerm::Embed(scalar) => Some(scalar.as_ref().clone()),
        IntegerMathTerm::MathValue { source_type, value } => {
            Some(ScalarTerm::value(*value, ScalarType::Integer(*source_type)))
        }
        IntegerMathTerm::IntegerLiteral(_)
        | IntegerMathTerm::Add(..)
        | IntegerMathTerm::Subtract(..)
        | IntegerMathTerm::Multiply(..)
        | IntegerMathTerm::ShiftLeft { .. }
        | IntegerMathTerm::Quotient(..)
        | IntegerMathTerm::Remainder(..) => None,
    }
}

fn push_ordered_input_bounds_for_value(
    input: &ScalarTerm,
    forward: bool,
    arguments: &[ValueId],
    head: &terminal_psi::Block,
    bounds: &mut Vec<Proposition>,
) {
    let ScalarTerm::Value { id, scalar_type } = input else {
        return;
    };
    if !matches!(scalar_type, ScalarType::Integer(_)) {
        return;
    }
    for (position, argument) in arguments.iter().enumerate() {
        if argument != id {
            continue;
        }
        let Some(current) = head.parameters.get(position) else {
            continue;
        };
        if current.id == *id || current.scalar_type != *scalar_type {
            continue;
        }
        let parameter = ScalarTerm::value(current.id, current.scalar_type);
        bounds.push(if forward {
            Proposition::LessOrEqual(input.clone(), parameter)
        } else {
            Proposition::LessOrEqual(parameter, input.clone())
        });
    }
}

/// If the result (or a projected integer field/extent of a structural result) is
/// bounded by an input in a positive-polarity `ensures` clause, propose the same
/// non-strict bound on that input's loop parameter. The entry edge starts at
/// equality, and the ordinary arrival check must independently prove the bound on
/// every incoming edge.
fn collect_ordered_input_bounds(
    proposition: &Proposition,
    result: &terminal_psi::TerminalMachineResult,
    arguments: &[ValueId],
    head: &terminal_psi::Block,
    bounds: &mut Vec<Proposition>,
) {
    match proposition {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            for part in parts {
                collect_ordered_input_bounds(part, result, arguments, head, bounds);
            }
        }
        Proposition::Implication { conclusion, .. } => {
            collect_ordered_input_bounds(conclusion, result, arguments, head, bounds);
        }
        Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right) => {
            if mentions_result_integer_term(right, result) {
                push_ordered_input_bounds_for_value(left, true, arguments, head, bounds);
            } else if mentions_result_integer_term(left, result) {
                push_ordered_input_bounds_for_value(right, false, arguments, head, bounds);
            }
        }
        Proposition::IntegerMathLessOrEqual(left, right)
        | Proposition::IntegerMathLessThan(left, right) => {
            if math_term_mentions_result(right, result) {
                if let Some(input) = math_term_scalar_input(left) {
                    push_ordered_input_bounds_for_value(&input, true, arguments, head, bounds);
                }
            } else if math_term_mentions_result(left, result)
                && let Some(input) = math_term_scalar_input(right)
            {
                push_ordered_input_bounds_for_value(&input, false, arguments, head, bounds);
            }
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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

pub(super) type LiteralBoundPair = (
    Option<semantic_vocabulary::IntegerValue>,
    Option<semantic_vocabulary::IntegerValue>,
);

impl ArgumentBoundsLookup {
    pub(super) fn with_capacity(capacity: usize) -> Self {
        Self {
            map: arena::FlatFnvMap::with_capacity(capacity),
        }
    }

    pub(super) fn get(&self, value_id: ValueId) -> Option<LiteralBoundPair> {
        self.map.get(value_id.get()).copied()
    }

    pub(super) fn insert(&mut self, value_id: ValueId, bounds: LiteralBoundPair) {
        self.map.insert(value_id.get(), bounds);
    }
}

fn scalar_term_mentions_integer(term: &ScalarTerm) -> bool {
    if matches!(term.scalar_type(), ScalarType::Integer(_)) {
        return true;
    }
    match term {
        ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. } => true,
        ScalarTerm::BooleanNot { operand } => scalar_term_mentions_integer(operand),
        ScalarTerm::BooleanEqual { left, right } => {
            scalar_term_mentions_integer(left) || scalar_term_mentions_integer(right)
        }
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
        | ScalarTerm::IeeeFloatBits { .. } => false,
    }
}

fn may_bound_integer(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Equal(left, right) => {
            scalar_term_mentions_integer(left) || scalar_term_mentions_integer(right)
        }
        Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::Falsehood => true,
        Proposition::Truth
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

// Only conjunctions contribute unconditional comparisons. An alias, a guard
// choice or a computed expression naming this value may still tighten an
// endpoint. A singleton, including a carrier endpoint, is already exact.
#[derive(Clone, Copy)]
struct DirectInterval {
    integer: semantic_vocabulary::IntegerType,
    lower: semantic_vocabulary::IntegerValue,
    upper: semantic_vocabulary::IntegerValue,
    open: bool,
}

impl DirectInterval {
    fn new(integer: semantic_vocabulary::IntegerType) -> Option<Self> {
        Some(Self {
            integer,
            lower: integer.minimum_value()?,
            upper: integer.maximum_value()?,
            open: false,
        })
    }

    fn record(
        &mut self,
        value: semantic_vocabulary::IntegerValue,
        lower: bool,
        strict: bool,
    ) -> Option<()> {
        use semantic_vocabulary::IntegerValue::{Signed, Unsigned};
        use std::cmp::Ordering;
        let endpoint = match (strict, lower, value) {
            (false, _, literal) => literal,
            (true, true, Signed(number)) => Signed(number.checked_add(1)?),
            (true, false, Signed(number)) => Signed(number.checked_sub(1)?),
            (true, true, Unsigned(number)) => Unsigned(number.checked_add(1)?),
            (true, false, Unsigned(number)) => Unsigned(number.checked_sub(1)?),
        };
        if !self.integer.admits(endpoint) {
            return None;
        }
        if lower {
            if self.integer.compare(endpoint, self.lower)? == Ordering::Greater {
                self.lower = endpoint;
            }
        } else if self.integer.compare(endpoint, self.upper)? == Ordering::Less {
            self.upper = endpoint;
        }
        Some(())
    }

    fn closed(self) -> Option<LiteralBoundPair> {
        if (self.open && self.lower != self.upper)
            || self.integer.compare(self.lower, self.upper)? == std::cmp::Ordering::Greater
        {
            return None;
        }
        Some((
            (self.lower != self.integer.minimum_value()?).then_some(self.lower),
            (self.upper != self.integer.maximum_value()?).then_some(self.upper),
        ))
    }
}

// Index the narrowed facts once for all arguments. Each subsequent interval
// query is a single lookup. Never descend through an implication or choice.
fn direct_intervals(
    arguments: &[ValueId],
    tables: &MachineTables,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> arena::FlatFnvMap<u64, DirectInterval> {
    let mut intervals = arena::FlatFnvMap::with_capacity(arguments.len());
    for &argument in arguments {
        if let Some(ScalarType::Integer(integer)) =
            tables.values.get(argument).map(|row| row.scalar_type)
            && let Some(interval) = DirectInterval::new(integer)
        {
            intervals.insert(argument.get(), interval);
        }
    }
    // A bare alias cannot tighten an endpoint by itself. Check one predecessor
    // hop, leaving longer chains, arithmetic and excess aliases to the prover.
    let mut aliases = Vec::new();
    let mut pending = Vec::new();
    for &fact in assumptions.iter().chain(axioms) {
        pending.push(fact);
        while let Some(part) = pending.pop() {
            if let Proposition::Conjunction(parts) = part {
                pending.extend(parts);
                continue;
            }
            if !may_bound_integer(part) {
                continue;
            }
            if let Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right) = part
            {
                let lower = matches!(left, ScalarTerm::Integer { .. });
                let (subject, literal) = if lower { (right, left) } else { (left, right) };
                if let (
                    ScalarTerm::Value { id, scalar_type },
                    ScalarTerm::Integer {
                        scalar_type: integer,
                        value,
                    },
                ) = (subject, literal)
                    && let Some(interval) = intervals.get_mut(id.get())
                    && interval.integer == *integer
                    && *scalar_type == ScalarType::Integer(*integer)
                {
                    let strict = matches!(part, Proposition::LessThan(..));
                    if interval.record(*value, lower, strict).is_none()
                        || (matches!(part, Proposition::Equal(..))
                            && interval.record(*value, !lower, false).is_none())
                    {
                        interval.open = true;
                    }
                    continue;
                }
            }
            if let Proposition::Equal(
                ScalarTerm::Value {
                    id: left,
                    scalar_type: ScalarType::Integer(integer),
                },
                ScalarTerm::Value {
                    id: right,
                    scalar_type,
                },
            ) = part
                && *scalar_type == ScalarType::Integer(*integer)
                && aliases.len() < 8
            {
                for (argument, alias) in [(*left, *right), (*right, *left)] {
                    if intervals.get(argument.get()).is_some() {
                        aliases.push((argument, alias, part));
                    }
                }
                continue;
            }
            part.visit_value_ids(|value| {
                if let Some(interval) = intervals.get_mut(value.get()) {
                    interval.open = true;
                }
            });
        }
    }
    if !aliases.is_empty() {
        for &fact in assumptions.iter().chain(axioms) {
            pending.push(fact);
            while let Some(part) = pending.pop() {
                if let Proposition::Conjunction(parts) = part {
                    pending.extend(parts);
                    continue;
                }
                if may_bound_integer(part) {
                    part.visit_value_ids(|value| {
                        for &(argument, alias, equality) in &aliases {
                            if value == alias && !std::ptr::eq(part, equality) {
                                intervals
                                    .get_mut(argument.get())
                                    .expect("tracked argument")
                                    .open = true;
                            }
                        }
                    });
                }
            }
        }
    }
    intervals
}

fn needs_separate_bounds(
    tables: &MachineTables,
    fact: terminal_check_tables::PropId,
    depth: u8,
) -> bool {
    use terminal_check_tables::FactView;
    if depth == 0 {
        return true;
    }
    let Some(view) = tables.propositions.view(fact) else {
        return true;
    };
    match view {
        FactView::Disjunction(_) | FactView::Implication(..) | FactView::Falsehood => true,
        FactView::Conjunction(parts) => parts
            .iter()
            .any(|&part| needs_separate_bounds(tables, part, depth - 1)),
        FactView::Truth
        | FactView::CpuSupports(_)
        | FactView::Atom(_)
        | FactView::Equal(..)
        | FactView::LessThan(..)
        | FactView::LessOrEqual(..)
        | FactView::MathEqual(..)
        | FactView::MathLessThan(..)
        | FactView::MathLessOrEqual(..)
        | FactView::Case { .. }
        | FactView::Other => false,
    }
}

/// Computes literal integer bounds for each incoming argument and states them on its
/// join parameter. Unfolding expressions like `(x & 32) as u8 as u64` into block
/// assumptions loses their operation axioms, so we derive inclusive bounds at the edge
/// with the same prover (`control_flow.md`) and re-verify them on every arrival.
pub(super) fn argument_bounds(
    lowered: &TerminalMachine,
    id: MachineId,
    tables: &MachineTables,
    graph: &Graph,
    knowledge: &mut crate::KnowledgeIndex,
    context: &PropositionContext,
    join: &terminal_psi::Block,
    edge: EdgeId,
    at_edge: ProgramPoint,
    arguments: &[ValueId],
    used: Option<&crate::places::InlineBitset>,
    dominating_rows: &[(terminal_check_tables::KnowledgeId, bool)],
    activity: &mut crate::ProofSearchActivity,
) -> Vec<Proposition> {
    let mut bounds = Vec::new();
    let mut unique_inline = [ValueId::new(1).expect("valid placeholder ValueId"); 16];
    let mut unique_inline_len = 0usize;
    let mut unique_overflow = Vec::new();
    let mut int_param_count = 0usize;
    let mut seen = ArgumentBoundsLookup::with_capacity(join.parameters.len());
    for (parameter, &argument) in join.parameters.iter().zip(arguments) {
        let ScalarType::Integer(expected_int) = parameter.scalar_type else {
            continue;
        };
        if used.is_some_and(|values| !values.contains(parameter.id.get() as usize)) {
            continue;
        }
        int_param_count += 1;
        if seen.get(argument).is_some() {
            continue;
        }
        // O(1) fast path: an integer constant argument has exact bounds `[v, v]`
        // without narrowing dominating hypotheses or constructing a `Prover`.
        if let Some(row) = tables.values.get(argument)
            && row.scalar_type == ScalarType::Integer(expected_int)
            && let terminal_check_tables::values::ValueOrigin::Operation(op_id) = row.origin
            && let Ok((op_block, op_pos)) = graph.locate(ProgramPoint::AfterOperation(op_id))
            && let Some(op_slot) = op_pos.checked_sub(1)
            && let Some(block_row) = lowered
                .blocks
                .get(super::super::scope::block_position(op_block))
            && let Some(operation) = block_row.operations.get(op_slot)
            && operation.id == op_id
            && let terminal_psi::OperationKind::IntegerConstant { value } = operation.kind
            && expected_int.admits(value)
        {
            seen.insert(argument, (Some(value), Some(value)));
            continue;
        }
        let already = if unique_overflow.is_empty() {
            unique_inline[..unique_inline_len].contains(&argument)
        } else {
            unique_inline.contains(&argument) || unique_overflow.contains(&argument)
        };
        if !already {
            if unique_overflow.is_empty() && unique_inline_len < unique_inline.len() {
                unique_inline[unique_inline_len] = argument;
                unique_inline_len += 1;
            } else {
                unique_overflow.push(argument);
            }
        }
    }
    if int_param_count == 0 {
        return bounds;
    }
    // When an edge carries 2+ distinct non-constant integer arguments, prepare one shared
    // `Prover` over their union component only when that union is compact and
    // disjunction-free; otherwise query each argument's own connected component
    // so simple counters are never polluted by unrelated branch disjunctions.
    if unique_inline_len >= 2 {
        let mut combined_buf = Vec::new();
        let combined: &[ValueId] = if unique_overflow.is_empty() {
            &unique_inline[..unique_inline_len]
        } else {
            combined_buf.reserve(unique_inline_len + unique_overflow.len());
            combined_buf.extend_from_slice(&unique_inline[..unique_inline_len]);
            combined_buf.extend_from_slice(&unique_overflow);
            &combined_buf
        };
        // The description pass has already enumerated the dominating rows.
        let has_disjunction_or_implication = dominating_rows.iter().any(|&(row, _)| {
            let Some(entry) = tables.knowledge.get(row) else {
                return true;
            };
            needs_separate_bounds(tables, entry.proposition, 8)
        });
        if !has_disjunction_or_implication
            && let Ok(known) = knowledge.narrowed_for_values(
                graph,
                tables,
                id,
                Construct::Edge(edge),
                at_edge,
                combined,
            )
        {
            let intervals = direct_intervals(combined, tables, &known.assumptions, &known.axioms);
            let mut unresolved = Vec::new();
            for &argument in combined {
                if let Some(bounds) = intervals
                    .get(argument.get())
                    .and_then(|interval| interval.closed())
                {
                    seen.insert(argument, bounds);
                } else {
                    unresolved.push(argument);
                }
            }
            if unresolved.len() >= 2 && known.assumptions.len() <= 256 {
                let mut prover = crate::prove::Prover::from_slice(
                    context,
                    crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                    crate::prove::PropositionSlice::Borrowed(&known.axioms),
                    &tables.values,
                    activity,
                );
                for argument in unresolved {
                    seen.insert(argument, prover.literal_bounds(argument));
                }
                prover.recycle_scratch();
            }
        }
        // Narrow independently on conditional edges. Compare the ordered row
        // IDs in both domains, so premise ordinals remain identical. Only the
        // IDs survive the next mutable query on the knowledge index.
        let mut groups = Vec::new();
        for &argument in combined {
            if seen.get(argument).is_some() {
                continue;
            }
            let Ok(known) = knowledge.narrowed_for_values(
                graph,
                tables,
                id,
                Construct::Edge(edge),
                at_edge,
                &[argument],
            ) else {
                seen.insert(argument, (None, None));
                continue;
            };
            if let Some(bounds) =
                direct_intervals(&[argument], tables, &known.assumptions, &known.axioms)
                    .get(argument.get())
                    .and_then(|interval| interval.closed())
            {
                seen.insert(argument, bounds);
                continue;
            }
            let key = (known.assumption_rows, known.axiom_rows);
            if let Some(position) = groups.iter().position(|(existing, _)| existing == &key) {
                let members: &mut Vec<ValueId> = &mut groups[position].1;
                members.push(argument);
            } else {
                groups.push((key, vec![argument]));
            }
        }
        for (_, members) in groups {
            let Ok(known) = knowledge.narrowed_for_values(
                graph,
                tables,
                id,
                Construct::Edge(edge),
                at_edge,
                &members[..1],
            ) else {
                continue;
            };
            let mut prover = crate::prove::Prover::from_slice(
                context,
                crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                crate::prove::PropositionSlice::Borrowed(&known.axioms),
                &tables.values,
                activity,
            );
            for argument in members {
                seen.insert(argument, prover.literal_bounds(argument));
            }
            prover.recycle_scratch();
        }
    }
    for (parameter, argument) in join.parameters.iter().zip(arguments) {
        let ScalarType::Integer(integer) = parameter.scalar_type else {
            continue;
        };
        if used.is_some_and(|values| !values.contains(parameter.id.get() as usize)) {
            continue;
        }
        let subject = ScalarTerm::value(parameter.id, parameter.scalar_type);
        let literal = |value| ScalarTerm::Integer {
            scalar_type: integer,
            value,
        };
        let (lower, upper) = if let Some(reused) = seen.get(*argument) {
            reused
        } else {
            let Ok(known) = knowledge.narrowed_for_values(
                graph,
                tables,
                id,
                Construct::Edge(edge),
                at_edge,
                &[*argument],
            ) else {
                seen.insert(*argument, (None, None));
                continue;
            };
            let intervals =
                direct_intervals(&[*argument], tables, &known.assumptions, &known.axioms);
            let computed = if let Some(bounds) = intervals
                .get(argument.get())
                .and_then(|interval| interval.closed())
            {
                bounds
            } else {
                let mut prover = crate::prove::Prover::from_slice(
                    context,
                    crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                    crate::prove::PropositionSlice::Borrowed(&known.axioms),
                    &tables.values,
                    activity,
                );
                let computed = prover.literal_bounds(*argument);
                prover.recycle_scratch();
                computed
            };
            seen.insert(*argument, computed);
            computed
        };
        if let Some(lower) = lower {
            bounds.push(Proposition::LessOrEqual(literal(lower), subject.clone()));
        }
        if let Some(upper) = upper {
            bounds.push(Proposition::LessOrEqual(subject, literal(upper)));
        }
    }
    bounds
}

#[cfg(test)]
mod interval_tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue::Unsigned};

    #[test]
    fn choices_only_open_intervals_connected_to_the_argument() {
        use terminal_check_tables::values::{ValueOrigin, ValueRow};
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let scalar_type = ScalarType::Integer(integer);
        let mut tables = MachineTables::default();
        for position in 0..3 {
            tables.values.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::MachineParameter { position },
                rigid: None,
            });
        }
        let argument = ValueId::new(1).unwrap();
        let term = |raw| ScalarTerm::value(ValueId::new(raw).unwrap(), scalar_type);
        let alias = Proposition::Equal(term(2), term(1));
        let choice = |raw| {
            Proposition::Disjunction(vec![
                Proposition::LessThan(
                    term(raw),
                    ScalarTerm::Integer {
                        scalar_type: integer,
                        value: Unsigned(9),
                    },
                ),
                Proposition::Falsehood,
            ])
        };
        for raw in 1..=3 {
            let choice = choice(raw);
            let intervals = direct_intervals(&[argument], &tables, &[&choice], &[&alias]);
            assert_eq!(intervals.get(argument.get()).unwrap().open, raw != 3);
        }
    }

    #[test]
    fn related_choice_requires_search_until_both_endpoints_agree() {
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let mut interval = DirectInterval::new(integer).unwrap();
        interval.record(Unsigned(10), false, true).unwrap();
        assert_eq!(interval.closed(), Some((None, Some(Unsigned(9)))));
        interval.open = true;
        assert_eq!(interval.closed(), None);
        interval.record(Unsigned(8), true, true).unwrap();
        assert_eq!(
            interval.closed(),
            Some((Some(Unsigned(9)), Some(Unsigned(9))))
        );
        interval.record(Unsigned(10), true, false).unwrap();
        assert_eq!(interval.closed(), None);
    }
}
