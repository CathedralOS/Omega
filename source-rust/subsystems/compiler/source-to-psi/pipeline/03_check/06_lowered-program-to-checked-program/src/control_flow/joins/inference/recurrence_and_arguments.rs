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
    let integer_result = machine
        .result
        .scalar()
        .filter(|result| matches!(result.scalar_type, ScalarType::Integer(_)))
        .map(|result| ScalarTerm::value(result.id, result.scalar_type));
    let mut parts = Vec::new();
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
                .all(|term| matches!(term, Proposition::Equal(a, b) if a == b))
            {
                break;
            }
            candidate = conclusion;
        }
        if let Some(output) = &integer_result {
            parts.clear();
            crate::proofs::conjuncts::append(candidate, &mut parts);
            for &part in &parts {
                if let Some(bound) = ordered_input_bound(part, output, arguments, head) {
                    bounds.push(bound);
                }
            }
        }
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

/// If the result is bounded by an input, try the same bound on its
/// loop parameter. This covers jumps to an endpoint or a helper's return
/// value that arithmetic alone cannot classify. The comparison is non-strict
/// at entry, and the ordinary arrival check must prove it on every edge.
fn ordered_input_bound(
    clause: &Proposition,
    output: &ScalarTerm,
    arguments: &[ValueId],
    head: &terminal_psi::Block,
) -> Option<Proposition> {
    let (Proposition::LessOrEqual(left, right) | Proposition::LessThan(left, right)) = clause
    else {
        return None;
    };
    let (input, forward) = if right == output {
        (left, true)
    } else if left == output {
        (right, false)
    } else {
        return None;
    };
    let ScalarTerm::Value { id, scalar_type } = input else {
        return None;
    };
    let position = arguments.iter().position(|argument| argument == id)?;
    let current = head.parameters.get(position)?;
    if current.id == *id || current.scalar_type != *scalar_type {
        return None;
    }
    let parameter = ScalarTerm::value(current.id, current.scalar_type);
    Some(if forward {
        Proposition::LessOrEqual(input.clone(), parameter)
    } else {
        Proposition::LessOrEqual(parameter, input.clone())
    })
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

fn known_may_bound_integer(assumptions: &[&Proposition], axioms: &[&Proposition]) -> bool {
    assumptions.iter().any(|prop| may_bound_integer(prop))
        || axioms.iter().any(|prop| may_bound_integer(prop))
}

/// Returns direct literal bounds `(lower, upper)` for `target` without building
/// a full `Prover` when every integer-relevant proposition in `assumptions` and
/// `axioms` is a simple direct literal comparison against `target` (or an
/// unrelated non-integer fact), with no disjunctions, implications, integer math,
/// aliases, or arithmetic expressions that could yield tighter derived bounds.
fn direct_simple_literal_bounds(
    target: ValueId,
    integer: semantic_vocabulary::IntegerType,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> Option<LiteralBoundPair> {
    direct_simple_literal_bounds_inner(target, integer, assumptions, axioms, false)
}

fn proposition_mentions_any_value(proposition: &Proposition, targets: &[ValueId]) -> bool {
    proposition.any_value_id(|value| targets.binary_search(&value).is_ok())
}

/// Collect `target` and its direct arithmetic/equality predecessors present in
/// `assumptions` and `axioms` (bounded fixpoint) so we can detect whether any
/// disjunction/implication in the narrowed component actually references them.
fn relevant_predecessor_values(
    target: ValueId,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> Vec<ValueId> {
    let mut relevant = vec![target];
    // Walk up to 4 hops of direct equalities/arithmetic definitions so derived
    // counters (`next == prev + 1`) stay linked to disjunctions over `prev`.
    let mut additions = Vec::new();
    for _hop in 0..4 {
        additions.clear();
        for &prop in assumptions.iter().chain(axioms.iter()) {
            let Proposition::Equal(left, right) = prop else {
                continue;
            };
            let defined_on_left =
                matches!(left, ScalarTerm::Value { id, .. } if relevant.binary_search(id).is_ok());
            let defined_on_right =
                matches!(right, ScalarTerm::Value { id, .. } if relevant.binary_search(id).is_ok());
            if defined_on_left {
                let _ = right.visit_value_ids(|id| {
                    if relevant.binary_search(&id).is_err() {
                        additions.push(id);
                    }
                    true
                });
            }
            if defined_on_right {
                let _ = left.visit_value_ids(|id| {
                    if relevant.binary_search(&id).is_err() {
                        additions.push(id);
                    }
                    true
                });
            }
        }
        if additions.is_empty() {
            break;
        }
        relevant.extend_from_slice(&additions);
        relevant.sort_unstable();
        relevant.dedup();
    }
    relevant
}

fn component_disjunction_mentions_relevant(
    target: ValueId,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> bool {
    let relevant = relevant_predecessor_values(target, assumptions, axioms);
    assumptions.iter().chain(axioms.iter()).any(|prop| {
        (matches!(
            prop,
            Proposition::Falsehood | Proposition::Disjunction(_) | Proposition::Implication { .. }
        ) || proposition_contains_disjunction(prop))
            && (matches!(prop, Proposition::Falsehood)
                || proposition_mentions_any_value(prop, &relevant))
    })
}

fn direct_simple_literal_bounds_ignoring_unrelated(
    target: ValueId,
    integer: semantic_vocabulary::IntegerType,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
) -> Option<LiteralBoundPair> {
    direct_simple_literal_bounds_inner(target, integer, assumptions, axioms, true)
}

fn direct_simple_literal_bounds_inner(
    target: ValueId,
    integer: semantic_vocabulary::IntegerType,
    assumptions: &[&Proposition],
    axioms: &[&Proposition],
    ignore_unrelated: bool,
) -> Option<LiteralBoundPair> {
    let min_val = integer.minimum_value()?;
    let max_val = integer.maximum_value()?;
    let mut lower: Option<semantic_vocabulary::IntegerValue> = None;
    let mut upper: Option<semantic_vocabulary::IntegerValue> = None;
    let mut tighten_lower = |candidate: semantic_vocabulary::IntegerValue| -> bool {
        if !integer.admits(candidate) {
            return false;
        }
        lower = match lower {
            None => Some(candidate),
            Some(existing) => match integer.compare(candidate, existing) {
                Some(std::cmp::Ordering::Greater) => Some(candidate),
                Some(_) => Some(existing),
                None => return false,
            },
        };
        true
    };
    let mut tighten_upper = |candidate: semantic_vocabulary::IntegerValue| -> bool {
        if !integer.admits(candidate) {
            return false;
        }
        upper = match upper {
            None => Some(candidate),
            Some(existing) => match integer.compare(candidate, existing) {
                Some(std::cmp::Ordering::Less) => Some(candidate),
                Some(_) => Some(existing),
                None => return false,
            },
        };
        true
    };
    let mut stack: Vec<&Proposition> = Vec::with_capacity(assumptions.len() + axioms.len());
    stack.extend(assumptions.iter().copied());
    stack.extend(axioms.iter().copied());
    while let Some(prop) = stack.pop() {
        match prop {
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
            | Proposition::ModelSpecificWritten { .. } => {}
            Proposition::Conjunction(parts) => {
                stack.extend(parts.iter());
            }
            Proposition::Equal(left, right)
                if !scalar_term_mentions_integer(left) && !scalar_term_mentions_integer(right) => {}
            other if ignore_unrelated && !other.any_value_id(|value| value == target) => {}
            Proposition::Equal(
                ScalarTerm::Value { id: lhs, .. },
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value: lit_val,
                },
            )
            | Proposition::Equal(
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value: lit_val,
                },
                ScalarTerm::Value { id: lhs, .. },
            ) if *lhs == target && *lit_ty == integer => {
                if !tighten_lower(*lit_val) || !tighten_upper(*lit_val) {
                    return None;
                }
            }
            Proposition::LessOrEqual(
                ScalarTerm::Value { id: lhs, .. },
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value: lit_val,
                },
            ) if *lhs == target && *lit_ty == integer => {
                if !tighten_upper(*lit_val) {
                    return None;
                }
            }
            Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value: lit_val,
                },
                ScalarTerm::Value { id: rhs, .. },
            ) if *rhs == target && *lit_ty == integer => {
                if !tighten_lower(*lit_val) {
                    return None;
                }
            }
            Proposition::LessThan(
                ScalarTerm::Value { id: lhs, .. },
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value: lit_val,
                },
            ) if *lhs == target && *lit_ty == integer => {
                let stepped = match *lit_val {
                    semantic_vocabulary::IntegerValue::Signed(v) => {
                        semantic_vocabulary::IntegerValue::Signed(v.checked_sub(1)?)
                    }
                    semantic_vocabulary::IntegerValue::Unsigned(v) => {
                        semantic_vocabulary::IntegerValue::Unsigned(v.checked_sub(1)?)
                    }
                };
                if !tighten_upper(stepped) {
                    return None;
                }
            }
            Proposition::LessThan(
                ScalarTerm::Integer {
                    scalar_type: lit_ty,
                    value: lit_val,
                },
                ScalarTerm::Value { id: rhs, .. },
            ) if *rhs == target && *lit_ty == integer => {
                let stepped = match *lit_val {
                    semantic_vocabulary::IntegerValue::Signed(v) => {
                        semantic_vocabulary::IntegerValue::Signed(v.checked_add(1)?)
                    }
                    semantic_vocabulary::IntegerValue::Unsigned(v) => {
                        semantic_vocabulary::IntegerValue::Unsigned(v.checked_add(1)?)
                    }
                };
                if !tighten_lower(stepped) {
                    return None;
                }
            }
            Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::Falsehood => return None,
        }
    }
    if let (Some(lo), Some(hi)) = (lower, upper)
        && integer.compare(lo, hi) == Some(std::cmp::Ordering::Greater)
    {
        return None;
    }
    let filtered_low =
        lower.filter(|&lo| integer.compare(lo, min_val) != Some(std::cmp::Ordering::Equal));
    let filtered_high =
        upper.filter(|&hi| integer.compare(hi, max_val) != Some(std::cmp::Ordering::Equal));
    Some((filtered_low, filtered_high))
}

fn proposition_contains_disjunction(proposition: &Proposition) -> bool {
    fn walk(prop: &Proposition, depth: u8) -> bool {
        if depth == 0 {
            return true;
        }
        match prop {
            Proposition::Disjunction(_) => true,
            Proposition::Conjunction(parts) => parts.iter().any(|part| walk(part, depth - 1)),
            Proposition::Implication {
                premise,
                conclusion,
            } => walk(premise, depth - 1) || walk(conclusion, depth - 1),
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
            | Proposition::ModelSpecificWritten { .. } => false,
        }
    }
    walk(proposition, 8)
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
        if let Ok(known) = knowledge.narrowed_for_values(
            graph,
            tables,
            id,
            Construct::Edge(edge),
            at_edge,
            combined,
        ) {
            if !known_may_bound_integer(&known.assumptions, &known.axioms) {
                for &argument in combined {
                    seen.insert(argument, (None, None));
                }
            } else {
                let mut unresolved: Vec<ValueId> = Vec::new();
                let mut exact_resolved: Vec<bool> = vec![false; combined.len()];
                for prop in known.assumptions.iter().chain(known.axioms.iter()) {
                    let exact_pair = match prop {
                        Proposition::Equal(
                            ScalarTerm::Value {
                                id: lhs,
                                scalar_type: ScalarType::Integer(val_ty),
                            },
                            ScalarTerm::Integer {
                                scalar_type: lit_ty,
                                value: lit_val,
                            },
                        )
                        | Proposition::Equal(
                            ScalarTerm::Integer {
                                scalar_type: lit_ty,
                                value: lit_val,
                            },
                            ScalarTerm::Value {
                                id: lhs,
                                scalar_type: ScalarType::Integer(val_ty),
                            },
                        ) if val_ty == lit_ty && val_ty.admits(*lit_val) => {
                            Some((*lhs, *val_ty, *lit_val))
                        }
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
                        | Proposition::ScalarIeeeFloatComparison { .. }
                        | Proposition::StructuralCaseMembership { .. }
                        | Proposition::Conjunction(_)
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
                        | Proposition::ModelSpecificWritten { .. } => None,
                    };
                    if let Some((arg_id, int_ty, exact)) = exact_pair
                        && let Some(pos) = combined.iter().position(|&cand| cand == arg_id)
                        && !exact_resolved[pos]
                    {
                        exact_resolved[pos] = true;
                        let low = int_ty.minimum_value().and_then(|min| {
                            (int_ty.compare(exact, min) != Some(std::cmp::Ordering::Equal))
                                .then_some(exact)
                        });
                        let high = int_ty.maximum_value().and_then(|max| {
                            (int_ty.compare(exact, max) != Some(std::cmp::Ordering::Equal))
                                .then_some(exact)
                        });
                        seen.insert(arg_id, (low, high));
                    }
                }
                let has_disjunction_or_implication = known
                    .assumptions
                    .iter()
                    .chain(known.axioms.iter())
                    .any(|prop| {
                        matches!(
                            prop,
                            Proposition::Falsehood
                                | Proposition::Disjunction(_)
                                | Proposition::Implication { .. }
                        ) || proposition_contains_disjunction(prop)
                    });
                if !has_disjunction_or_implication {
                    for (pos, &argument) in combined.iter().enumerate() {
                        if exact_resolved[pos] {
                            continue;
                        }
                        let Some(ScalarType::Integer(int_ty)) =
                            tables.values.get(argument).map(|row| row.scalar_type)
                        else {
                            unresolved.push(argument);
                            continue;
                        };
                        if let Some(simple) = direct_simple_literal_bounds_ignoring_unrelated(
                            argument,
                            int_ty,
                            &known.assumptions,
                            &known.axioms,
                        ) {
                            seen.insert(argument, simple);
                        } else {
                            unresolved.push(argument);
                        }
                    }
                } else {
                    for (pos, &argument) in combined.iter().enumerate() {
                        if exact_resolved[pos] {
                            continue;
                        }
                        if let Some(ScalarType::Integer(int_ty)) =
                            tables.values.get(argument).map(|row| row.scalar_type)
                            && let Some(simple) = direct_simple_literal_bounds_ignoring_unrelated(
                                argument,
                                int_ty,
                                &known.assumptions,
                                &known.axioms,
                            )
                            && !component_disjunction_mentions_relevant(
                                argument,
                                &known.assumptions,
                                &known.axioms,
                            )
                        {
                            seen.insert(argument, simple);
                        } else {
                            unresolved.push(argument);
                        }
                    }
                }
                if unresolved.len() >= 2
                    && known.assumptions.len() <= 256
                    && !has_disjunction_or_implication
                {
                    let mut prover = crate::prove::Prover::from_slice(
                        context,
                        crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                        crate::prove::PropositionSlice::Borrowed(&known.axioms),
                        &tables.values,
                        activity,
                    );
                    for &argument in &unresolved {
                        let computed = prover.literal_bounds(argument);
                        seen.insert(argument, computed);
                    }
                    prover.recycle_scratch();
                }
            }
        }
    }
    for (parameter, argument) in join.parameters.iter().zip(arguments) {
        let ScalarType::Integer(integer) = parameter.scalar_type else {
            continue;
        };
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
            if !known_may_bound_integer(&known.assumptions, &known.axioms) {
                seen.insert(*argument, (None, None));
                continue;
            }
            let direct_exact = known
                .assumptions
                .iter()
                .chain(known.axioms.iter())
                .find_map(|prop| match prop {
                    Proposition::Equal(
                        ScalarTerm::Value { id: lhs, .. },
                        ScalarTerm::Integer {
                            scalar_type: lit_ty,
                            value: lit_val,
                        },
                    )
                    | Proposition::Equal(
                        ScalarTerm::Integer {
                            scalar_type: lit_ty,
                            value: lit_val,
                        },
                        ScalarTerm::Value { id: lhs, .. },
                    ) if *lhs == *argument && *lit_ty == integer && integer.admits(*lit_val) => {
                        Some(*lit_val)
                    }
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
                    | Proposition::ScalarIeeeFloatComparison { .. }
                    | Proposition::StructuralCaseMembership { .. }
                    | Proposition::Conjunction(_)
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
                    | Proposition::ModelSpecificWritten { .. } => None,
                });
            let computed = if let Some(exact) = direct_exact {
                let low = integer.minimum_value().and_then(|min| {
                    (integer.compare(exact, min) != Some(std::cmp::Ordering::Equal))
                        .then_some(exact)
                });
                let high = integer.maximum_value().and_then(|max| {
                    (integer.compare(exact, max) != Some(std::cmp::Ordering::Equal))
                        .then_some(exact)
                });
                (low, high)
            } else if let Some(simple) =
                direct_simple_literal_bounds(*argument, integer, &known.assumptions, &known.axioms)
            {
                simple
            } else if let Some(simple) = direct_simple_literal_bounds_ignoring_unrelated(
                *argument,
                integer,
                &known.assumptions,
                &known.axioms,
            ) && !component_disjunction_mentions_relevant(
                *argument,
                &known.assumptions,
                &known.axioms,
            ) {
                simple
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
