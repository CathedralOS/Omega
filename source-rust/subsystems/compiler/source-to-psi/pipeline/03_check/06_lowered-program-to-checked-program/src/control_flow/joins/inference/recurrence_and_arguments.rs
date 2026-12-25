// Recurrence input invariants and join argument literal-bound lookup.

use super::*;

/// Proposes loop-head invariants preserved across tail calls (verified on entry and backedges).
pub(super) fn recurrence_input_invariant(
    machine: &TerminalMachine,
    head: &terminal_psi::Block,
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
    for clause in &machine.ensures {
        // Strip reflexive `a == a` call-argument premises before extracting candidate equalities.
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
    (!candidates.is_empty()).then(|| connective(candidates, true))
}

pub(super) type LiteralBoundPair = (
    Option<semantic_vocabulary::IntegerValue>,
    Option<semantic_vocabulary::IntegerValue>,
);

impl ArgumentBoundsLookup {
    const INLINE_LIMIT: usize = 16;
    const EMPTY_SLOT: u32 = u32::MAX;

    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != Self::EMPTY_SLOT)
            .expect("ArgumentBoundsLookup entry index fits in u32 slot")
    }

    fn hash_value_id(value_id: ValueId) -> usize {
        let mixed = value_id.get().wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9) as usize
    }

    pub(super) fn with_capacity(capacity: usize) -> Self {
        Self {
            entries: Vec::with_capacity(capacity),
            slots: Vec::new(),
        }
    }

    fn rebuild(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![Self::EMPTY_SLOT; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &(value_id, _)) in self.entries.iter().enumerate() {
            let mut bucket = Self::hash_value_id(value_id) & slot_mask;
            while next_slots[bucket] != Self::EMPTY_SLOT {
                bucket = (bucket + 1) & slot_mask;
            }
            next_slots[bucket] = Self::encode_slot(entry_index);
        }
        self.slots = next_slots;
    }

    pub(super) fn get(&self, value_id: ValueId) -> Option<LiteralBoundPair> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .find(|&&(known, _)| known == value_id)
                .map(|&(_, bounds)| bounds);
        }
        let slot_mask = self.slots.len() - 1;
        let mut bucket = Self::hash_value_id(value_id) & slot_mask;
        while self.slots[bucket] != Self::EMPTY_SLOT {
            let entry_index = self.slots[bucket] as usize;
            let (known, bounds) = self.entries[entry_index];
            if known == value_id {
                return Some(bounds);
            }
            bucket = (bucket + 1) & slot_mask;
        }
        None
    }

    pub(super) fn insert(&mut self, value_id: ValueId, bounds: LiteralBoundPair) {
        let entry_index = self.entries.len();
        self.entries.push((value_id, bounds));
        if self.slots.is_empty() {
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild(64);
            }
            return;
        }
        if self.entries.len() * 10 >= self.slots.len() * 7 {
            self.rebuild(self.slots.len() * 2);
            return;
        }
        let slot_mask = self.slots.len() - 1;
        let mut bucket = Self::hash_value_id(value_id) & slot_mask;
        while self.slots[bucket] != Self::EMPTY_SLOT {
            bucket = (bucket + 1) & slot_mask;
        }
        self.slots[bucket] = Self::encode_slot(entry_index);
    }
}

/// Computes literal integer bounds for each incoming argument and states them on its
/// join parameter. Unfolding expressions like `(x & 32) as u8 as u64` into block
/// assumptions loses their operation axioms, so we derive inclusive bounds at the edge
/// with the same prover (`control_flow.md`) and re-verify them on every arrival.
pub(super) fn argument_bounds(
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
    for (parameter, &argument) in join.parameters.iter().zip(arguments) {
        if !matches!(parameter.scalar_type, ScalarType::Integer(_)) {
            continue;
        }
        int_param_count += 1;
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
    let mut seen = ArgumentBoundsLookup::with_capacity(int_param_count);
    // When an edge carries 2+ distinct integer arguments, prepare one shared
    // `Prover` over their union component instead of rebuilding `Known::prepare`
    // separately for every argument.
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
            let mut prover = crate::prove::Prover::from_slice(
                context,
                crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                &known.axioms,
                &tables.values,
                activity,
            );
            for &argument in combined {
                let computed = prover.literal_bounds(argument);
                seen.insert(argument, computed);
            }
            prover.recycle_scratch();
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
            let mut prover = crate::prove::Prover::from_slice(
                context,
                crate::prove::PropositionSlice::Borrowed(&known.assumptions),
                &known.axioms,
                &tables.values,
                activity,
            );
            let computed = prover.literal_bounds(*argument);
            prover.recycle_scratch();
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
