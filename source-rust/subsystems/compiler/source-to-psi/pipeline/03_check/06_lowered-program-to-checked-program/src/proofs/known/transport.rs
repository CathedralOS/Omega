use std::collections::VecDeque;
use std::sync::Arc;

use proof_admission::check_value_equality_denotation;
use semantic_vocabulary::{
    Proposition, PropositionContext, ScalarReadProjection, ScalarTerm, ScalarType, ValueId,
};

use super::flattening::{
    flatten_owned, flatten_shared, hash_scalar_term, integer_equality, is_branch_fact,
    needs_closed_normalization, prove_closed_premise,
};
use super::{
    BranchPreparation, Fact, FactProp, FactUserIndex, Known, KnownScratch, Origin, ProofCell,
    ProofValues, TransportInputs, ValueRows, normalization,
};

pub(crate) struct IncrementalBranchState<'a, 'f> {
    pub(crate) facts: &'a mut Vec<Fact<'f>>,
    pub(crate) equations: &'a mut Vec<usize>,
    pub(crate) definitions: &'a mut ValueRows<Option<usize>>,
    pub(crate) defined_undo: &'a mut Vec<ValueId>,
    pub(crate) arrival_equations: &'a mut Vec<usize>,
    pub(crate) arrival_definitions: &'a mut ValueRows<Option<usize>>,
    pub(crate) arrival_defined_undo: &'a mut Vec<ValueId>,
}

impl AsRef<Proposition> for FactProp<'_> {
    fn as_ref(&self) -> &Proposition {
        FactProp::as_ref(self)
    }
}
impl<'source> Fact<'source> {
    // Hold the borrowed or shared predicate while endpoint queries mutate the
    // prover's scratch tables. Cloning an entire disjunction here is expensive.
    pub(crate) fn retained_predicate(&self) -> impl AsRef<Proposition> + use<'source> {
        self.proposition.clone()
    }
}
impl FactUserIndex {
    pub(crate) fn disjunctions_for(&self, value: ValueId, facts: &[Fact<'_>]) -> Vec<usize> {
        let mut indices = Vec::new();
        if let Some(&head) = self.heads.get(value) {
            let mut cursor = head;
            while cursor != u32::MAX {
                let (index, next) = self.nodes[cursor as usize];
                if matches!(
                    facts[index as usize].proposition(),
                    Proposition::Disjunction(_)
                ) {
                    indices.push(index as usize);
                }
                cursor = next;
            }
        }
        for (index, fact) in facts.iter().enumerate().skip(self.base_len) {
            if matches!(fact.proposition(), Proposition::Disjunction(_))
                && fact.proposition().any_value_id(|id| id == value)
            {
                indices.push(index);
            }
        }
        indices
    }
}
impl<'source> Known<'source> {
    /// Cite the first definition of each value or application the predicate
    /// actually uses, following definitions transitively. Including every earlier derived
    /// equality would duplicate unrelated proof trees at every new step.
    pub(crate) fn transport_inputs(
        facts: &[Fact],
        equations: &[usize],
        proposition: &Proposition,
        defined: &ValueRows<Option<usize>>,
        scratch: &mut TransportInputs,
    ) {
        Self::transport_inputs_with_undefined(
            facts,
            equations,
            proposition,
            defined,
            scratch,
            None,
        );
    }

    pub(super) fn transport_inputs_with_undefined(
        facts: &[Fact],
        equations: &[usize],
        proposition: &Proposition,
        defined: &ValueRows<Option<usize>>,
        scratch: &mut TransportInputs,
        mut undefined: Option<&mut Vec<ValueId>>,
    ) {
        let TransportInputs {
            used,
            selected: inputs,
            matched,
            pending,
            special_equations,
            indexed_equations,
        } = scratch;
        // Index non-`Value` equation subjects (`Application` and
        // `StructuralRead`) once by 64-bit term hash, verifying exact LHS
        // equality on lookup. Arrival equations extend the ordinary list;
        // checking `index < eq_len` keeps the shorter prefix isolated.
        let first_special = special_equations.len();
        for index in *indexed_equations..equations.len() {
            if let Proposition::Equal(
                lhs @ (ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }),
                _,
            ) = facts[equations[index]].proposition()
            {
                special_equations.push((hash_scalar_term(lhs), index));
            }
        }
        *indexed_equations = (*indexed_equations).max(equations.len());
        if special_equations.len() != first_special {
            special_equations.sort_unstable();
            special_equations.dedup();
        }
        // Reset only the preceding traversal's selected definitions. New
        // equations append, so the invocation-owned marks only grow.
        for index in inputs.drain(..) {
            used[index] = false;
        }
        used.resize(equations.len(), false);
        pending.clear();
        let has_special = !special_equations.is_empty();
        let eq_len = equations.len();
        if let Some(undefined) = undefined.as_deref_mut() {
            undefined.clear();
        }
        let lookup_special = |term: &ScalarTerm,
                              used: &mut [bool],
                              inputs: &mut Vec<usize>,
                              pending: &mut Vec<usize>| {
            let term_hash = hash_scalar_term(term);
            let start = special_equations.partition_point(|&(hash, _)| hash < term_hash);
            for &(entry_hash, index) in &special_equations[start..] {
                if entry_hash != term_hash {
                    break;
                }
                if index < eq_len
                    && let Proposition::Equal(lhs, _) = facts[equations[index]].proposition()
                    && lhs == term
                {
                    if !std::mem::replace(&mut used[index], true) {
                        inputs.push(index);
                        pending.push(index);
                    }
                    break;
                }
            }
        };
        proposition.visit_scalar_terms(|term| match *term {
            ScalarTerm::Value { id, .. } => match defined.get(id) {
                Some(Some(index)) => {
                    if !std::mem::replace(&mut used[*index], true) {
                        inputs.push(*index);
                        pending.push(*index);
                    }
                }
                Some(None) | None => {
                    if let Some(undefined) = undefined.as_deref_mut() {
                        undefined.push(id);
                    }
                }
            },
            ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. } if has_special => {
                lookup_special(term, used, inputs, pending);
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
            | ScalarTerm::IeeeFloatBits { .. } => {}
        });
        while let Some(eq_index) = pending.pop() {
            if let Proposition::Equal(_, definition) = facts[equations[eq_index]].proposition() {
                definition.visit_terms(|term| match *term {
                    ScalarTerm::Value { id, .. } => match defined.get(id) {
                        Some(Some(index)) => {
                            if !std::mem::replace(&mut used[*index], true) {
                                inputs.push(*index);
                                pending.push(*index);
                            }
                        }
                        Some(None) | None => {
                            if let Some(undefined) = undefined.as_deref_mut() {
                                undefined.push(id);
                            }
                        }
                    },
                    ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }
                        if has_special =>
                    {
                        lookup_special(term, used, inputs, pending);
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
                    | ScalarTerm::IeeeFloatBits { .. } => {}
                });
            }
        }
        if inputs.len() > 1 && !inputs.is_sorted() {
            inputs.sort_unstable();
        }
        *matched = !inputs.is_empty();
        // The transport rule requires an equality even for a closed premise.
        // Its first original equality suffices; it supplies no new fact.
        if inputs.is_empty() && !equations.is_empty() {
            used[0] = true;
            inputs.push(0);
        }
    }

    /// Select definitions referenced by the runtime index operands inside a
    /// `StructuralRead` path, without visiting the outer read or its LHS.
    pub(crate) fn transport_inputs_for_read_path(
        facts: &[Fact],
        equations: &[usize],
        path: &[ScalarReadProjection],
        defined: &ValueRows<Option<usize>>,
        scratch: &mut TransportInputs,
    ) {
        let TransportInputs {
            used,
            selected: inputs,
            matched,
            pending,
            special_equations,
            indexed_equations,
        } = scratch;
        let first_special = special_equations.len();
        for index in *indexed_equations..equations.len() {
            if let Proposition::Equal(
                lhs @ (ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }),
                _,
            ) = facts[equations[index]].proposition()
            {
                special_equations.push((hash_scalar_term(lhs), index));
            }
        }
        *indexed_equations = (*indexed_equations).max(equations.len());
        if special_equations.len() != first_special {
            special_equations.sort_unstable();
            special_equations.dedup();
        }
        for index in inputs.drain(..) {
            used[index] = false;
        }
        used.resize(equations.len(), false);
        pending.clear();
        let has_special = !special_equations.is_empty();
        let equation_count = equations.len();
        let lookup_special = |term: &ScalarTerm,
                              used: &mut [bool],
                              inputs: &mut Vec<usize>,
                              pending: &mut Vec<usize>| {
            let term_hash = hash_scalar_term(term);
            let start = special_equations.partition_point(|&(hash, _)| hash < term_hash);
            for &(entry_hash, index) in &special_equations[start..] {
                if entry_hash != term_hash {
                    break;
                }
                if index < equation_count
                    && let Proposition::Equal(lhs, _) = facts[equations[index]].proposition()
                    && lhs == term
                {
                    if !std::mem::replace(&mut used[index], true) {
                        inputs.push(index);
                        pending.push(index);
                    }
                    break;
                }
            }
        };
        let visit_scalar = |term: &ScalarTerm,
                            used: &mut [bool],
                            inputs: &mut Vec<usize>,
                            pending: &mut Vec<usize>| match *term {
            ScalarTerm::Value { id, .. } => {
                if let Some(Some(index)) = defined.get(id)
                    && !std::mem::replace(&mut used[*index], true)
                {
                    inputs.push(*index);
                    pending.push(*index);
                }
            }
            ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. } if has_special => {
                lookup_special(term, used, inputs, pending);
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
            | ScalarTerm::IeeeFloatBits { .. } => {}
        };
        for segment in path {
            if let ScalarReadProjection::Index(index_term) = segment {
                index_term.visit_terms(|term| visit_scalar(term, used, inputs, pending));
            }
        }
        while let Some(equation_index) = pending.pop() {
            if let Proposition::Equal(_, definition) =
                facts[equations[equation_index]].proposition()
            {
                definition.visit_terms(|term| visit_scalar(term, used, inputs, pending));
            }
        }
        if inputs.len() > 1 && !inputs.is_sorted() {
            inputs.sort_unstable();
        }
        *matched = !inputs.is_empty();
    }

    /// Look up an already-registered equation whose LHS equals `target`
    /// (`Application` or `StructuralRead`), returning its index into `equations`.
    pub(crate) fn lookup_special_equation(
        facts: &[Fact],
        equations: &[usize],
        target: &ScalarTerm,
        scratch: &mut TransportInputs,
    ) -> Option<usize> {
        let first_special = scratch.special_equations.len();
        for index in scratch.indexed_equations..equations.len() {
            if let Proposition::Equal(
                lhs @ (ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }),
                _,
            ) = facts[equations[index]].proposition()
            {
                scratch
                    .special_equations
                    .push((hash_scalar_term(lhs), index));
            }
        }
        scratch.indexed_equations = scratch.indexed_equations.max(equations.len());
        if scratch.special_equations.len() != first_special {
            scratch.special_equations.sort_unstable();
            scratch.special_equations.dedup();
        }
        if scratch.special_equations.is_empty() {
            return None;
        }
        let equation_count = equations.len();
        let term_hash = hash_scalar_term(target);
        let start = scratch
            .special_equations
            .partition_point(|&(hash, _)| hash < term_hash);
        for &(entry_hash, index) in &scratch.special_equations[start..] {
            if entry_hash != term_hash {
                break;
            }
            if index < equation_count
                && let Proposition::Equal(lhs, _) = facts[equations[index]].proposition()
                && lhs == target
            {
                return Some(index);
            }
        }
        None
    }

    pub(crate) fn has_structural_read_equations(
        facts: &[Fact],
        equations: &[usize],
        scratch: &mut TransportInputs,
    ) -> bool {
        let first_special = scratch.special_equations.len();
        for index in scratch.indexed_equations..equations.len() {
            if let Proposition::Equal(
                lhs @ (ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }),
                _,
            ) = facts[equations[index]].proposition()
            {
                scratch
                    .special_equations
                    .push((hash_scalar_term(lhs), index));
            }
        }
        scratch.indexed_equations = scratch.indexed_equations.max(equations.len());
        if scratch.special_equations.len() != first_special {
            scratch.special_equations.sort_unstable();
            scratch.special_equations.dedup();
        }
        let equation_count = equations.len();
        scratch.special_equations.iter().any(|&(_, index)| {
            index < equation_count
                && matches!(
                    facts[equations[index]].proposition(),
                    Proposition::Equal(ScalarTerm::StructuralRead { .. }, _)
                )
        })
    }

    pub(crate) fn premise_matches_special_equation(
        facts: &[Fact],
        equations: &[usize],
        proposition: &Proposition,
        scratch: &mut TransportInputs,
    ) -> bool {
        let first_special = scratch.special_equations.len();
        for index in scratch.indexed_equations..equations.len() {
            if let Proposition::Equal(
                lhs @ (ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }),
                _,
            ) = facts[equations[index]].proposition()
            {
                scratch
                    .special_equations
                    .push((hash_scalar_term(lhs), index));
            }
        }
        scratch.indexed_equations = scratch.indexed_equations.max(equations.len());
        if scratch.special_equations.len() != first_special {
            scratch.special_equations.sort_unstable();
            scratch.special_equations.dedup();
        }
        if scratch.special_equations.is_empty() {
            return false;
        }
        let equation_count = equations.len();
        let mut found = false;
        proposition.visit_scalar_terms(|term| {
            if found {
                return;
            }
            if matches!(
                term,
                ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }
            ) {
                let term_hash = hash_scalar_term(term);
                let start = scratch
                    .special_equations
                    .partition_point(|&(hash, _)| hash < term_hash);
                for &(entry_hash, index) in &scratch.special_equations[start..] {
                    if entry_hash != term_hash {
                        break;
                    }
                    if index < equation_count
                        && let Proposition::Equal(lhs, _) = facts[equations[index]].proposition()
                        && lhs == term
                    {
                        found = true;
                        break;
                    }
                }
            }
        });
        found
    }

    fn has_matching_structural_read(
        facts: &[Fact],
        equations: &[usize],
        proposition: &Proposition,
        scratch: &TransportInputs,
    ) -> bool {
        if scratch.special_equations.is_empty() {
            return false;
        }
        let equation_count = equations.len();
        let mut found = false;
        proposition.visit_scalar_terms(|term| {
            if found {
                return;
            }
            if matches!(term, ScalarTerm::StructuralRead { .. }) {
                let term_hash = hash_scalar_term(term);
                let start = scratch
                    .special_equations
                    .partition_point(|&(hash, _)| hash < term_hash);
                for &(entry_hash, index) in &scratch.special_equations[start..] {
                    if entry_hash != term_hash {
                        break;
                    }
                    if index < equation_count
                        && let Proposition::Equal(lhs, _) = facts[equations[index]].proposition()
                        && lhs == term
                    {
                        found = true;
                        break;
                    }
                }
            }
        });
        found
    }

    fn count_structural_reads(proposition: &Proposition) -> usize {
        let mut count = 0usize;
        proposition.visit_scalar_terms(|term| {
            if matches!(term, ScalarTerm::StructuralRead { .. }) {
                count += 1;
            }
        });
        count
    }

    fn needs_predicate_denotation(proposition: &Proposition) -> bool {
        matches!(
            proposition,
            Proposition::Equal(
                ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. },
                ScalarTerm::Boolean(_)
            ) | Proposition::Equal(
                ScalarTerm::Boolean(_),
                ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
            )
        )
    }

    pub(super) fn normalize(
        &mut self,
        context: &PropositionContext,
        defined: &mut ValueRows<Option<usize>>,
        scratch: &mut KnownScratch,
        values: ProofValues<'_>,
        mut branch: Option<&mut BranchPreparation<'_>>,
        inactive_implications: &[bool],
    ) -> TransportInputs {
        if self.equations.is_empty()
            && !self.facts.iter().any(|fact| {
                fact.axiom.is_none() && Self::needs_predicate_denotation(fact.proposition())
            })
        {
            return std::mem::take(&mut self.transport);
        }
        let conjuncts = &mut scratch.conjuncts;
        let queued = &mut scratch.queued;
        queued.clear();
        queued.resize(self.facts.len(), false);
        let pending = &mut scratch.pending_queue;
        pending.clear();
        let mut structural_read_eq_facts: Vec<usize> = Vec::new();
        let mut has_app_equations = false;
        for &eq_fact in &self.equations {
            if let Proposition::Equal(lhs, _) = self.facts[eq_fact].proposition() {
                if matches!(lhs, ScalarTerm::StructuralRead { .. }) {
                    structural_read_eq_facts.push(eq_fact);
                } else if matches!(lhs, ScalarTerm::Application { .. }) {
                    has_app_equations = true;
                }
            }
        }
        let has_structural_read_equations = !structural_read_eq_facts.is_empty();
        if structural_read_eq_facts.len() > 1 {
            structural_read_eq_facts.sort_unstable();
        }
        // Work items remain original premises. Derived facts retain evidence
        // but do not start a second traversal of the same predicate. Skip any
        // equation that is already the registered definition of its own left
        // side: under an acyclic definition table `v == rhs` can only denote
        // `Truth` or `t == t`.
        for (index, fact) in self.facts.iter().enumerate() {
            if fact.axiom.is_some() || inactive_implications.get(index).copied().unwrap_or(false) {
                continue;
            }
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = fact.proposition()
                && let Some(Some(eq_idx)) = defined.get(*id)
                && self.facts[self.equations[*eq_idx]].proposition() == fact.proposition()
            {
                continue;
            }
            if has_structural_read_equations
                && matches!(
                    fact.proposition(),
                    Proposition::Equal(ScalarTerm::StructuralRead { .. }, _)
                )
                && structural_read_eq_facts.binary_search(&index).is_ok()
            {
                continue;
            }
            queued[index] = true;
            pending.push_back(index);
        }
        if pending.is_empty() {
            return std::mem::take(&mut self.transport);
        }
        const EMPTY_USER_NODE: u32 = u32::MAX;
        let mut user_heads = defined.like(EMPTY_USER_NODE);
        let user_nodes = &mut scratch.user_nodes;
        user_nodes.clear();
        let user_drain_scratch = &mut scratch.user_drain;
        user_drain_scratch.clear();
        let push_user = |user_heads: &mut ValueRows<u32>,
                         user_nodes: &mut Vec<(u32, u32)>,
                         value_id: ValueId,
                         fact_index: usize| {
            if let Some(head) = user_heads.get_mut(value_id) {
                let fact_u32 = fact_index as u32;
                if *head == EMPTY_USER_NODE || user_nodes[*head as usize].0 != fact_u32 {
                    let next = *head;
                    *head = user_nodes.len() as u32;
                    user_nodes.push((fact_u32, next));
                }
            }
        };
        if let Some(scope) = branch.as_deref_mut() {
            scope.record_initial_definitions(
                &self.facts,
                defined,
                &self.equations,
                has_app_equations,
            );
        }
        let mut has_fast_eq_map = branch.as_ref().is_some_and(|scope| {
            scope.build_fast_equation_map_into(
                &self.facts,
                &self.equations,
                defined,
                has_app_equations,
                &mut scratch.fast_eq_map,
            )
        });
        let fast_eq_map = &scratch.fast_eq_map;
        let fast_child_equations = &mut scratch.fast_child_equations;
        let mut transport = std::mem::take(&mut self.transport);
        transport.used.resize(self.equations.len(), false);
        if has_structural_read_equations {
            let _ =
                Self::has_structural_read_equations(&self.facts, &self.equations, &mut transport);
        }
        let undefined_ids = &mut scratch.undefined_ids;
        undefined_ids.clear();
        while let Some(index) = pending.pop_front() {
            queued[index] = false;
            if has_fast_eq_map
                && let Some(scope) = branch.as_deref_mut()
                && let Some(fast) = scope.try_fast_inherit(
                    index,
                    &self.facts,
                    &self.equations,
                    defined,
                    fast_eq_map,
                    fast_child_equations,
                )
            {
                for &id in fast.undefined {
                    push_user(&mut user_heads, user_nodes, id, index);
                }
                match fast.outcome {
                    normalization::Inherited::Unchanged => {
                        scope.record(
                            index,
                            index,
                            &self.equations,
                            fast_child_equations,
                            fast.undefined,
                        );
                        continue;
                    }
                    normalization::Inherited::Derived {
                        proposition,
                        shared_parent,
                    } => {
                        let origin = Origin::Transport {
                            premise: index,
                            equalities: fast_child_equations
                                .iter()
                                .map(|&eq_idx| self.equations[eq_idx])
                                .collect(),
                        };
                        let first = self.facts.len();
                        let result =
                            flatten_shared(proposition, origin, None, &mut self.facts, conjuncts);
                        if let Some((parent_facts, parent_result)) = shared_parent {
                            let count = result + 1 - first;
                            if parent_result + 1 >= count {
                                let parent_first = parent_result + 1 - count;
                                for offset in 0..count {
                                    let parent_fact = &parent_facts[parent_first + offset];
                                    let child_fact = &mut self.facts[first + offset];
                                    if std::ptr::eq(
                                        child_fact.proposition(),
                                        parent_fact.proposition(),
                                    ) || child_fact.proposition() == parent_fact.proposition()
                                    {
                                        child_fact.share_proof_cell_with(parent_fact);
                                    }
                                }
                            }
                        }
                        scope.record(
                            index,
                            result,
                            &self.equations,
                            fast_child_equations,
                            fast.undefined,
                        );
                        self.integer_equalities(first, defined);
                        let mut cursor = first;
                        while cursor < self.facts.len() {
                            let derived = cursor;
                            cursor += 1;
                            if let Proposition::Implication {
                                premise,
                                conclusion,
                            } = self.facts[derived].proposition()
                                && let Some(proof) = prove_closed_premise(context, premise)
                            {
                                let premise_prop = premise.as_ref().clone();
                                let conclusion = conclusion.as_ref().clone();
                                let premise_index = self.facts.len();
                                self.facts.push(Fact {
                                    proposition: FactProp::Shared(Arc::new(premise_prop)),
                                    origin: Origin::Closed(Arc::new(proof)),
                                    proof_cell: ProofCell::new(),
                                    axiom: None,
                                });
                                let emitted = self.facts.len();
                                flatten_owned(
                                    conclusion,
                                    Origin::ImplicationElimination {
                                        implication: derived,
                                        premise: premise_index,
                                    },
                                    None,
                                    &mut self.facts,
                                    conjuncts,
                                );
                                self.integer_equalities(emitted, defined);
                                continue;
                            }
                            if let Proposition::Equal(
                                ScalarTerm::Application {
                                    application,
                                    scalar_type,
                                },
                                rhs,
                            ) = self.facts[derived].proposition()
                                && matches!(
                                    rhs,
                                    semantic_vocabulary::scalar_integer_literal!()
                                        | ScalarTerm::Boolean(_)
                                        | ScalarTerm::IeeeFloatLiteral(_)
                                )
                                && !self.equations.iter().any(|&eq_idx| {
                                    matches!(
                                        self.facts[eq_idx].proposition(),
                                        Proposition::Equal(
                                            ScalarTerm::Application {
                                                application: existing,
                                                scalar_type: existing_type,
                                            },
                                            _,
                                        ) if existing == application && existing_type == scalar_type
                                    )
                                })
                            {
                                self.equations.push(derived);
                                has_fast_eq_map = false;
                                scope.mark_application_equations();
                                continue;
                            }
                            if let Some(value) = self
                                .add_literal(derived, defined)
                                .or_else(|| self.add_integer_alias(derived, defined, values))
                                && let Some(head) = user_heads.get_mut(value)
                            {
                                user_drain_scratch.clear();
                                let mut node = std::mem::replace(head, EMPTY_USER_NODE);
                                while node != EMPTY_USER_NODE {
                                    let (fact_u32, next) = user_nodes[node as usize];
                                    user_drain_scratch.push(fact_u32 as usize);
                                    node = next;
                                }
                                for user in user_drain_scratch.drain(..).rev() {
                                    if !std::mem::replace(&mut queued[user], true) {
                                        pending.push_back(user);
                                    }
                                }
                            }
                            if has_structural_read_equations
                                && self.facts[derived].axiom.is_none()
                                && !matches!(
                                    self.facts[derived].proposition(),
                                    Proposition::Conjunction(_)
                                )
                                && Self::has_matching_structural_read(
                                    &self.facts,
                                    &self.equations,
                                    self.facts[derived].proposition(),
                                    &transport,
                                )
                                && (!Self::has_matching_structural_read(
                                    &self.facts,
                                    &self.equations,
                                    self.facts[index].proposition(),
                                    &transport,
                                ) || Self::count_structural_reads(
                                    self.facts[derived].proposition(),
                                ) < Self::count_structural_reads(
                                    self.facts[index].proposition(),
                                ))
                            {
                                if queued.len() <= derived {
                                    queued.resize(self.facts.len(), false);
                                }
                                if !std::mem::replace(&mut queued[derived], true) {
                                    pending.push_back(derived);
                                }
                            }
                        }
                        continue;
                    }
                }
            }
            let fact = &self.facts[index];
            // Flattening appends every child before its conjunction.
            if matches!(fact.proposition(), Proposition::Conjunction(_)) {
                continue;
            }
            Self::transport_inputs_with_undefined(
                &self.facts,
                &self.equations,
                fact.proposition(),
                defined,
                &mut transport,
                Some(undefined_ids),
            );
            if undefined_ids.len() > 1 {
                if !undefined_ids.is_sorted() {
                    undefined_ids.sort_unstable();
                }
                undefined_ids.dedup();
            }
            let inherited = branch.as_ref().and_then(|scope| {
                scope.inherited(index, &self.facts, &self.equations, &transport.selected)
            });
            if inherited.is_none()
                && !transport.matched
                && !needs_closed_normalization(fact.proposition())
            {
                for &id in &*undefined_ids {
                    push_user(&mut user_heads, user_nodes, id, index);
                }
                if let Some(scope) = branch.as_deref_mut() {
                    scope.record(
                        index,
                        index,
                        &self.equations,
                        &transport.selected,
                        undefined_ids,
                    );
                }
                continue;
            }
            enum TransportedProp {
                Owned(Proposition),
                Shared(Arc<Proposition>),
            }
            impl TransportedProp {
                fn as_ref(&self) -> &Proposition {
                    match self {
                        Self::Owned(proposition) => proposition,
                        Self::Shared(proposition) => proposition,
                    }
                }
            }
            let is_inherited_derived =
                matches!(inherited, Some(normalization::Inherited::Derived { .. }));
            let (transported, shared_parent) = match inherited {
                Some(normalization::Inherited::Unchanged) => {
                    for &id in &*undefined_ids {
                        push_user(&mut user_heads, user_nodes, id, index);
                    }
                    if let Some(scope) = branch.as_deref_mut() {
                        scope.record(
                            index,
                            index,
                            &self.equations,
                            &transport.selected,
                            undefined_ids,
                        );
                    }
                    continue;
                }
                Some(normalization::Inherited::Derived {
                    proposition,
                    shared_parent,
                }) => (TransportedProp::Shared(proposition), shared_parent),
                None => {
                    #[cfg(test)]
                    {
                        self.normalization_checks += 1;
                    }
                    let Ok(result) = (if transport.selected.is_empty() {
                        if !Self::needs_predicate_denotation(fact.proposition()) {
                            continue;
                        }
                        proof_admission::check_predicate_denotations(
                            context,
                            fact.proposition(),
                            &[],
                            &[],
                        )
                        .map(|checked| checked.goal().clone())
                    } else {
                        check_value_equality_denotation(
                            context,
                            fact.proposition(),
                            transport
                                .selected
                                .iter()
                                .map(|&index| self.facts[self.equations[index]].proposition()),
                        )
                    }) else {
                        continue;
                    };
                    (TransportedProp::Owned(result), None)
                }
            };
            // Only values still undefined in `transported` can simplify it later;
            // keep `undefined_ids` comprehensive for fast child inheritance.
            transported.as_ref().visit_value_ids(|id| {
                if !matches!(defined.get(id), Some(Some(_))) {
                    push_user(&mut user_heads, user_nodes, id, index);
                    if !undefined_ids.contains(&id) {
                        undefined_ids.push(id);
                    }
                }
            });
            if !is_inherited_derived && transported.as_ref() == fact.proposition() {
                if let Some(scope) = branch.as_deref_mut() {
                    scope.record(
                        index,
                        index,
                        &self.equations,
                        &transport.selected,
                        undefined_ids,
                    );
                }
                continue;
            }
            // Keep the order between the actual scalar operands as well as
            // its expanded form. Endpoint chains (e.g. a widening followed by
            // saturating arithmetic) use the defining values as witnesses.
            if transport.selected.len() > 1
                && matches!(
                    transported.as_ref(),
                    Proposition::LessOrEqual(..) | Proposition::LessThan(..)
                )
                && let Proposition::Equal(ScalarTerm::Value { id, .. }, ScalarTerm::Boolean(_))
                | Proposition::Equal(ScalarTerm::Boolean(_), ScalarTerm::Value { id, .. }) =
                    fact.proposition()
                && let Some(Some(slot)) = defined.get(*id)
                && let equation = self.equations[*slot]
                && let Ok(order @ (Proposition::LessOrEqual(..) | Proposition::LessThan(..))) =
                    check_value_equality_denotation(
                        context,
                        fact.proposition(),
                        std::iter::once(self.facts[equation].proposition()),
                    )
                && &order != transported.as_ref()
            {
                flatten_owned(
                    order,
                    Origin::Transport {
                        premise: index,
                        equalities: vec![equation],
                    },
                    None,
                    &mut self.facts,
                    conjuncts,
                );
            }
            // Capture only the equations available before this derivation.
            // Adding its consequence below cannot make it its own premise.
            let origin = Origin::Transport {
                premise: index,
                equalities: transport
                    .selected
                    .iter()
                    .map(|&index| self.equations[index])
                    .collect(),
            };
            let first = self.facts.len();
            let result = match transported {
                TransportedProp::Owned(owned) => {
                    flatten_owned(owned, origin, None, &mut self.facts, conjuncts)
                }
                TransportedProp::Shared(shared) => {
                    flatten_shared(shared, origin, None, &mut self.facts, conjuncts)
                }
            };
            if let Some((parent_facts, parent_result)) = shared_parent {
                let count = result + 1 - first;
                if parent_result + 1 >= count {
                    let parent_first = parent_result + 1 - count;
                    for offset in 0..count {
                        let parent_fact = &parent_facts[parent_first + offset];
                        let child_fact = &mut self.facts[first + offset];
                        if std::ptr::eq(child_fact.proposition(), parent_fact.proposition())
                            || child_fact.proposition() == parent_fact.proposition()
                        {
                            child_fact.share_proof_cell_with(parent_fact);
                        }
                    }
                }
            }
            if let Some(scope) = branch.as_deref_mut() {
                scope.record(
                    index,
                    result,
                    &self.equations,
                    &transport.selected,
                    undefined_ids,
                );
            }
            self.integer_equalities(first, defined);
            let mut cursor = first;
            while cursor < self.facts.len() {
                let derived = cursor;
                cursor += 1;
                if let Proposition::Implication {
                    premise,
                    conclusion,
                } = self.facts[derived].proposition()
                    && let Some(proof) = prove_closed_premise(context, premise)
                {
                    let premise_prop = premise.as_ref().clone();
                    let conclusion = conclusion.as_ref().clone();
                    let premise_index = self.facts.len();
                    self.facts.push(Fact {
                        proposition: FactProp::Shared(Arc::new(premise_prop)),
                        origin: Origin::Closed(Arc::new(proof)),
                        proof_cell: ProofCell::new(),
                        axiom: None,
                    });
                    let emitted = self.facts.len();
                    flatten_owned(
                        conclusion,
                        Origin::ImplicationElimination {
                            implication: derived,
                            premise: premise_index,
                        },
                        None,
                        &mut self.facts,
                        conjuncts,
                    );
                    self.integer_equalities(emitted, defined);
                    continue;
                }
                if let Proposition::Equal(
                    ScalarTerm::Application {
                        application,
                        scalar_type,
                    },
                    rhs,
                ) = self.facts[derived].proposition()
                    && matches!(
                        rhs,
                        semantic_vocabulary::scalar_integer_literal!()
                            | ScalarTerm::Boolean(_)
                            | ScalarTerm::IeeeFloatLiteral(_)
                    )
                    && !self.equations.iter().any(|&eq_idx| {
                        matches!(
                            self.facts[eq_idx].proposition(),
                            Proposition::Equal(
                                ScalarTerm::Application {
                                    application: existing_app,
                                    scalar_type: existing_ty,
                                },
                                _
                            ) if existing_app == application && existing_ty == scalar_type
                        )
                    })
                {
                    self.equations.push(derived);
                    has_fast_eq_map = false;
                    if let Some(scope) = branch.as_deref_mut() {
                        scope.mark_application_equations();
                    }
                }
                if let Some(value) = self
                    .add_literal(derived, defined)
                    .or_else(|| self.add_integer_alias(derived, defined, values))
                    && let Some(head) = user_heads.get_mut(value)
                {
                    let mut node_index = std::mem::replace(head, EMPTY_USER_NODE);
                    user_drain_scratch.clear();
                    while node_index != EMPTY_USER_NODE {
                        let (fact_u32, next) = user_nodes[node_index as usize];
                        user_drain_scratch.push(fact_u32 as usize);
                        node_index = next;
                    }
                    for &user in user_drain_scratch.iter().rev() {
                        if !std::mem::replace(&mut queued[user], true) {
                            pending.push_back(user);
                        }
                    }
                }
                if has_structural_read_equations
                    && self.facts[derived].axiom.is_none()
                    && !matches!(
                        self.facts[derived].proposition(),
                        Proposition::Conjunction(_)
                    )
                    && Self::has_matching_structural_read(
                        &self.facts,
                        &self.equations,
                        self.facts[derived].proposition(),
                        &transport,
                    )
                    && (!Self::has_matching_structural_read(
                        &self.facts,
                        &self.equations,
                        self.facts[index].proposition(),
                        &transport,
                    ) || Self::count_structural_reads(self.facts[derived].proposition())
                        < Self::count_structural_reads(self.facts[index].proposition()))
                {
                    if queued.len() <= derived {
                        queued.resize(self.facts.len(), false);
                    }
                    if !std::mem::replace(&mut queued[derived], true) {
                        pending.push_back(derived);
                    }
                }
            }
        }
        transport
    }

    /// Flat linked-list index mapping each `ValueId` to the non-axiom facts in
    /// `facts[..base_len]` that mention it. Built lazily once per `Prover` on
    /// the first incremental `Value == Literal` case split.
    pub(crate) fn build_fact_users(
        facts: &[Fact<'_>],
        definitions: &ValueRows<Option<usize>>,
    ) -> FactUserIndex {
        const EMPTY_NODE: u32 = u32::MAX;
        let mut heads = definitions.like(EMPTY_NODE);
        let mut nodes: Vec<(u32, u32)> = Vec::with_capacity(facts.len() * 2);
        // Iterate in reverse so the prepended singly-linked lists visit facts in
        // ascending `fact_index` order (children before enclosing `Conjunction`).
        for (fact_index, fact) in facts.iter().enumerate().rev() {
            if fact.axiom.is_some() {
                continue;
            }
            let fact_u32 = fact_index as u32;
            fact.proposition().visit_value_ids(|id| {
                if let Some(head) = heads.get_mut(id)
                    && (*head == EMPTY_NODE || nodes[*head as usize].0 != fact_u32)
                {
                    let next = *head;
                    *head = nodes.len() as u32;
                    nodes.push((fact_u32, next));
                }
            });
        }
        FactUserIndex {
            base_len: facts.len(),
            heads,
            nodes,
        }
    }

    /// Incrementally normalize a fast case-split branch in place: discharges
    /// matching parent implications on the branch tail, registers new acyclic
    /// value definitions (literals, value aliases, Boolean compounds), and
    /// propagates closed normalization and value equality transport through a
    /// local worklist. Returns `false` (so the caller rewinds in O(1) and falls
    /// back to `Prover::prepare`) only if an implication conclusion or derived
    /// fact introduces a new implication, declaration identity, application
    /// equation, or arrival definition.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn normalize_incremental_branch(
        context: &PropositionContext,
        state: IncrementalBranchState<'_, '_>,
        values: ProofValues<'_>,
        transport: &mut TransportInputs,
        fact_users: &mut Option<FactUserIndex>,
        tail_start: usize,
        implication_indices: &[usize],
        matches_implication: impl Fn(&[Fact<'_>], &Proposition) -> bool,
    ) -> bool {
        let IncrementalBranchState {
            facts,
            equations,
            definitions,
            defined_undo,
            arrival_equations,
            arrival_definitions,
            arrival_defined_undo,
        } = state;
        let register_definition = |id: ValueId,
                                   fact_idx: usize,
                                   rhs: &ScalarTerm,
                                   facts: &[Fact<'_>],
                                   equations: &mut Vec<usize>,
                                   definitions: &mut ValueRows<Option<usize>>,
                                   defined_undo: &mut Vec<ValueId>,
                                   arrival_equations: &mut Vec<usize>,
                                   arrival_definitions: &mut ValueRows<Option<usize>>,
                                   arrival_defined_undo: &mut Vec<ValueId>|
         -> bool {
            if !arrival_equations.is_empty()
                && (arrival_definitions.get(id) != Some(&None)
                    || super::flattening::would_create_cycle(
                        facts,
                        arrival_equations,
                        arrival_definitions,
                        id,
                        rhs,
                    ))
            {
                return false;
            }
            let eq_idx = equations.len();
            equations.push(fact_idx);
            if let Some(slot) = definitions.get_mut(id) {
                *slot = Some(eq_idx);
            }
            defined_undo.push(id);
            if !arrival_equations.is_empty() {
                if arrival_definitions.get(id) != Some(&None) {
                    return false;
                }
                let arr_eq_idx = arrival_equations.len();
                arrival_equations.push(fact_idx);
                if let Some(slot) = arrival_definitions.get_mut(id) {
                    *slot = Some(arr_eq_idx);
                }
                arrival_defined_undo.push(id);
            }
            true
        };
        let mut conjuncts: Vec<usize> = Vec::new();
        // Phase 1: discharge existing implications whose premise appeared in
        // the branch tail (matching `Known::finish` before definition selection).
        if !implication_indices.is_empty() {
            let mut fired_imps: Vec<usize> = Vec::new();
            let mut scan_idx = tail_start;
            while scan_idx < facts.len() {
                if facts[scan_idx].axiom.is_none() {
                    let mut matched_imps: Vec<usize> = Vec::new();
                    for &imp_idx in implication_indices {
                        if fired_imps.contains(&imp_idx) {
                            continue;
                        }
                        if let Proposition::Implication { premise, .. } =
                            facts[imp_idx].proposition()
                            && premise.as_ref() == facts[scan_idx].proposition()
                        {
                            matched_imps.push(imp_idx);
                        }
                    }
                    for imp_idx in matched_imps {
                        fired_imps.push(imp_idx);
                        let conclusion = match &facts[imp_idx].proposition {
                            FactProp::Borrowed(Proposition::Implication { conclusion, .. }) => {
                                conclusion.as_ref().clone()
                            }
                            FactProp::Shared(shared) => {
                                let Proposition::Implication { conclusion, .. } = shared.as_ref()
                                else {
                                    return false;
                                };
                                conclusion.as_ref().clone()
                            }
                            FactProp::Borrowed(_) => return false,
                        };
                        let before = facts.len();
                        flatten_owned(
                            conclusion,
                            Origin::ImplicationElimination {
                                implication: imp_idx,
                                premise: scan_idx,
                            },
                            None,
                            facts,
                            &mut conjuncts,
                        );
                        for fact in &facts[before..] {
                            match fact.proposition() {
                                Proposition::Implication { .. }
                                | Proposition::DeclarationIdentity(_) => return false,
                                Proposition::Equal(left, right)
                                    if matches!(left, ScalarTerm::Application { .. })
                                        || matches!(right, ScalarTerm::Application { .. }) =>
                                {
                                    return false;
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
                                | Proposition::ContentConservation(_)
                                | Proposition::FloatIntegerConversion(_)
                                | Proposition::IeeeFloatIntegerExact { .. }
                                | Proposition::IntegerIeeeFloatExact { .. }
                                | Proposition::IsMere(_)
                                | Proposition::Squash(_)
                                | Proposition::Boxed(_)
                                | Proposition::Universal { .. }
                                | Proposition::PortWritten { .. }
                                | Proposition::ModelSpecificWritten { .. } => {}
                            }
                        }
                    }
                }
                scan_idx += 1;
            }
        }
        // Phase 2: register new acyclic definitions from the branch tail and
        // any conclusions just discharged in Phase 1 (matching `Known::finish`,
        // where non-axiom Boolean branch literals are registered via
        // `add_literal` only after compound Boolean definitions).
        let mut deferred_storage: Vec<usize> = Vec::new();
        let mut deferred_bool_literals: Vec<usize> = Vec::new();
        let phase2_end = facts.len();
        for fact_idx in tail_start..phase2_end {
            if facts[fact_idx].axiom.is_some() {
                continue;
            }
            let Proposition::Equal(
                ScalarTerm::Value {
                    id,
                    scalar_type: subject_type,
                },
                rhs,
            ) = facts[fact_idx].proposition()
            else {
                continue;
            };
            let id = *id;
            let subject_type = *subject_type;
            let Some(&existing) = definitions.get(id) else {
                return false;
            };
            match rhs {
                ScalarTerm::Boolean(_) => {
                    if subject_type
                        == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    {
                        deferred_bool_literals.push(fact_idx);
                    }
                }
                semantic_vocabulary::scalar_integer_literal!()
                | ScalarTerm::IeeeFloatLiteral(_) => {
                    if existing.is_none()
                        && !register_definition(
                            id,
                            fact_idx,
                            rhs,
                            facts,
                            equations,
                            definitions,
                            defined_undo,
                            arrival_equations,
                            arrival_definitions,
                            arrival_defined_undo,
                        )
                    {
                        return false;
                    }
                }
                ScalarTerm::Value { id: right_id, .. } => {
                    let right_id = *right_id;
                    if definitions.get(right_id).is_none() {
                        return false;
                    }
                    if id == right_id {
                        continue;
                    }
                    if values.is_storage_content(id) && !values.is_storage_content(right_id) {
                        deferred_storage.push(fact_idx);
                    } else if existing.is_none()
                        && !super::flattening::would_create_cycle(
                            facts,
                            equations,
                            definitions,
                            id,
                            rhs,
                        )
                        && !register_definition(
                            id,
                            fact_idx,
                            rhs,
                            facts,
                            equations,
                            definitions,
                            defined_undo,
                            arrival_equations,
                            arrival_definitions,
                            arrival_defined_undo,
                        )
                    {
                        return false;
                    }
                }
                ScalarTerm::Application { .. } => return false,
                ScalarTerm::DeclarationApplication { .. }
                | ScalarTerm::StructuralRead { .. }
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
                | ScalarTerm::WrappingIntegerAdd { .. }
                | ScalarTerm::SaturatingIntegerAdd { .. }
                | ScalarTerm::WrappingIntegerSubtract { .. }
                | ScalarTerm::SaturatingIntegerSubtract { .. }
                | ScalarTerm::WrappingIntegerMultiply { .. }
                | ScalarTerm::SaturatingIntegerMultiply { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::IeeeFloatBits { .. } => {
                    if existing.is_none() {
                        if subject_type
                            == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                        {
                            if !super::flattening::would_create_cycle(
                                facts,
                                equations,
                                definitions,
                                id,
                                rhs,
                            ) && !register_definition(
                                id,
                                fact_idx,
                                rhs,
                                facts,
                                equations,
                                definitions,
                                defined_undo,
                                arrival_equations,
                                arrival_definitions,
                                arrival_defined_undo,
                            ) {
                                return false;
                            }
                        } else if matches!(subject_type, ScalarType::Integer(_)) {
                            if arrival_equations.is_empty() {
                                arrival_equations.clone_from(equations);
                                arrival_definitions.clone_from(definitions);
                            }
                            let Some(&existing_arrival) = arrival_definitions.get(id) else {
                                return false;
                            };
                            if existing_arrival.is_none()
                                && !super::flattening::would_create_cycle(
                                    facts,
                                    arrival_equations,
                                    arrival_definitions,
                                    id,
                                    rhs,
                                )
                            {
                                let arr_eq_idx = arrival_equations.len();
                                arrival_equations.push(fact_idx);
                                if let Some(slot) = arrival_definitions.get_mut(id) {
                                    *slot = Some(arr_eq_idx);
                                }
                                arrival_defined_undo.push(id);
                            }
                        }
                    }
                }
            }
        }
        for fact_idx in deferred_bool_literals {
            let Proposition::Equal(ScalarTerm::Value { id, .. }, rhs) =
                facts[fact_idx].proposition()
            else {
                continue;
            };
            let id = *id;
            if definitions.get(id) == Some(&None)
                && !register_definition(
                    id,
                    fact_idx,
                    rhs,
                    facts,
                    equations,
                    definitions,
                    defined_undo,
                    arrival_equations,
                    arrival_definitions,
                    arrival_defined_undo,
                )
            {
                return false;
            }
        }
        for fact_idx in deferred_storage {
            let Proposition::Equal(
                left @ ScalarTerm::Value { id: left_id, .. },
                right @ ScalarTerm::Value { id: right_id, .. },
            ) = facts[fact_idx].proposition()
            else {
                continue;
            };
            let left = left.clone();
            let right = right.clone();
            let left_id = *left_id;
            let right_id = *right_id;
            if definitions.get(right_id) == Some(&None)
                && !super::flattening::would_create_cycle(
                    facts,
                    equations,
                    definitions,
                    right_id,
                    &left,
                )
            {
                let sym_idx = facts.len();
                facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(Proposition::Equal(
                        right,
                        left.clone(),
                    ))),
                    origin: Origin::EqualitySymmetry { premise: fact_idx },
                    axiom: None,
                });
                if !register_definition(
                    right_id,
                    sym_idx,
                    &left,
                    facts,
                    equations,
                    definitions,
                    defined_undo,
                    arrival_equations,
                    arrival_definitions,
                    arrival_defined_undo,
                ) {
                    return false;
                }
            } else if definitions.get(left_id) == Some(&None)
                && !super::flattening::would_create_cycle(
                    facts,
                    equations,
                    definitions,
                    left_id,
                    &right,
                )
                && !register_definition(
                    left_id,
                    fact_idx,
                    &right,
                    facts,
                    equations,
                    definitions,
                    defined_undo,
                    arrival_equations,
                    arrival_definitions,
                    arrival_defined_undo,
                )
            {
                return false;
            }
        }
        // Emit integer_equality views for newly added tail facts that are not
        // registered definitions (matching `Known::integer_equalities`).
        let pre_int_eq_end = facts.len();
        for fact_idx in tail_start..pre_int_eq_end {
            let prop = facts[fact_idx].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = prop
                && let Some(Some(eq_idx)) = definitions.get(*id)
                && facts[equations[*eq_idx]].proposition() == prop
            {
                continue;
            }
            if let Some(int_eq) = integer_equality(prop) {
                facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(int_eq)),
                    origin: Origin::IntegerEquality { premise: fact_idx },
                    axiom: None,
                });
            }
        }
        if equations.is_empty()
            && !facts[tail_start..]
                .iter()
                .any(|fact| needs_closed_normalization(fact.proposition()))
        {
            return true;
        }
        // Phase 3: incremental worklist normalization over users of new
        // definitions and tail facts that mention defined values or need closed
        // normalization.
        let mut worklist: VecDeque<usize> = VecDeque::with_capacity(16);
        // Membership changes twice per queued fact. A bit per input keeps
        // those changes constant-time even for a widely used branch value.
        let mut in_worklist = vec![0u64; facts.len().div_ceil(64)];
        let enqueue_fact =
            |index: usize, worklist: &mut VecDeque<usize>, in_worklist: &mut Vec<u64>| {
                let word_index = index / 64;
                if word_index >= in_worklist.len() {
                    in_worklist.resize(word_index + 1, 0);
                }
                let word = &mut in_worklist[word_index];
                let bit = 1u64 << (index % 64);
                if *word & bit == 0 {
                    *word |= bit;
                    worklist.push_back(index);
                }
            };
        let enqueue_users = |root_id: ValueId,
                             facts: &[Fact<'_>],
                             equations: &[usize],
                             definitions: &ValueRows<Option<usize>>,
                             fact_users: &mut Option<FactUserIndex>,
                             worklist: &mut VecDeque<usize>,
                             in_worklist: &mut Vec<u64>| {
            let users = fact_users
                .get_or_insert_with(|| Self::build_fact_users(&facts[..tail_start], definitions));
            let mut visited = vec![false; equations.len()];
            let mut pending = vec![root_id];
            if let Some(Some(index)) = definitions.get(root_id) {
                visited[*index] = true;
            }
            // Index new definitions once so transitive tail users are reached
            // even when their rows precede the equation that wakes them.
            let mut tail_users = Vec::new();
            for (offset, fact) in facts[users.base_len..].iter().enumerate() {
                if fact.axiom.is_some() {
                    continue;
                }
                fact.proposition().visit_value_ids(|value| {
                    tail_users.push((value, users.base_len + offset));
                });
            }
            tail_users.sort_unstable();
            while let Some(id) = pending.pop() {
                let mut visit_fact = |fact_index: usize| {
                    if let Proposition::Equal(ScalarTerm::Value { id: lhs_id, .. }, _) =
                        facts[fact_index].proposition()
                        && let Some(Some(eq_idx)) = definitions.get(*lhs_id)
                        && equations[*eq_idx] == fact_index
                    {
                        if !std::mem::replace(&mut visited[*eq_idx], true) {
                            pending.push(*lhs_id);
                        }
                        return;
                    }
                    enqueue_fact(fact_index, worklist, in_worklist);
                };
                if let Some(&head) = users.heads.get(id) {
                    let mut cursor = head;
                    while cursor != u32::MAX {
                        let (fact_index, next) = users.nodes[cursor as usize];
                        visit_fact(fact_index as usize);
                        cursor = next;
                    }
                }
                for &(value, index) in
                    &tail_users[tail_users.partition_point(|entry| entry.0 < id)..]
                {
                    if value != id {
                        break;
                    }
                    visit_fact(index);
                }
            }
        };
        for &id in defined_undo.iter() {
            enqueue_users(
                id,
                facts,
                equations,
                definitions,
                fact_users,
                &mut worklist,
                &mut in_worklist,
            );
        }
        let has_special_equations = equations.iter().any(|&eq_fact| {
            matches!(
                facts[eq_fact].proposition(),
                Proposition::Equal(
                    ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. },
                    _
                )
            )
        });
        let prop_matches_equations =
            |prop: &Proposition, definitions: &ValueRows<Option<usize>>| {
                if needs_closed_normalization(prop)
                    || prop.any_value_id(|vid| definitions.get(vid).copied().flatten().is_some())
                {
                    return true;
                }
                if !has_special_equations {
                    return false;
                }
                let mut has_special = false;
                prop.visit_scalar_terms(|term| {
                    if matches!(
                        term,
                        ScalarTerm::Application { .. } | ScalarTerm::StructuralRead { .. }
                    ) {
                        has_special = true;
                    }
                });
                has_special
            };
        for (fact_idx, fact) in facts.iter().enumerate().skip(tail_start) {
            if fact.axiom.is_some() {
                continue;
            }
            let prop = fact.proposition();
            if prop_matches_equations(prop, definitions) {
                enqueue_fact(fact_idx, &mut worklist, &mut in_worklist);
            }
        }
        let max_tail_facts = tail_start.saturating_add(512);
        while let Some(idx) = worklist.pop_front() {
            in_worklist[idx / 64] &= !(1u64 << (idx % 64));
            if facts[idx].axiom.is_some() {
                continue;
            }
            let prop = facts[idx].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = prop
                && let Some(Some(eq_idx)) = definitions.get(*id)
                && facts[equations[*eq_idx]].proposition() == prop
            {
                continue;
            }
            if matches!(prop, Proposition::Conjunction(_)) {
                continue;
            }
            Self::transport_inputs(facts, equations, prop, definitions, transport);
            if !transport.matched && !needs_closed_normalization(prop) {
                continue;
            }
            let Ok(derived) = (if transport.selected.is_empty() {
                if !Self::needs_predicate_denotation(prop) {
                    continue;
                }
                proof_admission::check_predicate_denotations(context, prop, &[], &[])
                    .map(|checked| checked.goal().clone())
            } else {
                check_value_equality_denotation(
                    context,
                    prop,
                    transport
                        .selected
                        .iter()
                        .map(|&eq_idx| facts[equations[eq_idx]].proposition()),
                )
            }) else {
                continue;
            };
            if derived == *prop {
                continue;
            }
            let origin = Origin::Transport {
                premise: idx,
                equalities: transport
                    .selected
                    .iter()
                    .map(|&eq_idx| equations[eq_idx])
                    .collect(),
            };
            let first = facts.len();
            flatten_owned(derived, origin, None, facts, &mut conjuncts);
            let after_flatten = facts.len();
            if after_flatten > max_tail_facts {
                return false;
            }
            for derived_index in first..after_flatten {
                let derived_prop = facts[derived_index].proposition();
                if matches_implication(facts, derived_prop)
                    || matches!(
                        derived_prop,
                        Proposition::Implication { .. }
                            | Proposition::Equal(
                                ScalarTerm::Application { .. },
                                semantic_vocabulary::scalar_integer_literal!()
                                    | ScalarTerm::Boolean(_)
                                    | ScalarTerm::IeeeFloatLiteral(_)
                            )
                    )
                {
                    return false;
                }
                if let Proposition::Equal(
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(_),
                    },
                    rhs,
                ) = derived_prop
                    && !matches!(
                        rhs,
                        ScalarTerm::Value { .. }
                            | semantic_vocabulary::scalar_integer_literal!()
                            | ScalarTerm::Boolean(_)
                    )
                    && definitions.get(*id) == Some(&None)
                {
                    return false;
                }
                if let Proposition::Equal(
                    ScalarTerm::StructuralRead {
                        scalar_type: ScalarType::Integer(_),
                        ..
                    },
                    ScalarTerm::Value {
                        id,
                        scalar_type: ScalarType::Integer(_),
                    },
                ) = derived_prop
                    && definitions.get(*id) == Some(&None)
                {
                    return false;
                }
                let derived_prop = facts[derived_index].proposition();
                let int_eq_index = if let Some(int_eq) = integer_equality(derived_prop) {
                    let push_idx = facts.len();
                    facts.push(Fact {
                        proof_cell: ProofCell::new(),
                        proposition: FactProp::Shared(Arc::new(int_eq)),
                        origin: Origin::IntegerEquality {
                            premise: derived_index,
                        },
                        axiom: None,
                    });
                    Some(push_idx)
                } else {
                    None
                };
                // Propagate newly derived Boolean branch facts (`v == true/false`)
                // and integer aliases (`u == w`) in place instead of aborting.
                let new_defined = if is_branch_fact(facts[derived_index].proposition()) {
                    if let Proposition::Equal(ScalarTerm::Value { id, .. }, rhs) =
                        facts[derived_index].proposition()
                    {
                        let id = *id;
                        let rhs = rhs.clone();
                        if definitions.get(id) == Some(&None) {
                            if !register_definition(
                                id,
                                derived_index,
                                &rhs,
                                facts,
                                equations,
                                definitions,
                                defined_undo,
                                arrival_equations,
                                arrival_definitions,
                                arrival_defined_undo,
                            ) {
                                return false;
                            }
                            Some(id)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else if let Proposition::Equal(
                    left @ ScalarTerm::Value {
                        id: left_id,
                        scalar_type: ScalarType::Integer(_),
                    },
                    right @ ScalarTerm::Value {
                        id: right_id,
                        scalar_type: ScalarType::Integer(_),
                    },
                ) = facts[derived_index].proposition()
                {
                    let (left_id, right_id) = (*left_id, *right_id);
                    if left_id != right_id
                        && definitions.get(left_id) == Some(&None)
                        && definitions.get(right_id) == Some(&None)
                    {
                        let order = |id| (!values.is_storage_content(id), id);
                        let (id, eq_fact, rhs_term) = if order(right_id) < order(left_id) {
                            (left_id, derived_index, right.clone())
                        } else {
                            let rhs_term = left.clone();
                            let reversed_equality = Proposition::Equal(right.clone(), left.clone());
                            let reversed_equality_index = facts.len();
                            facts.push(Fact {
                                proof_cell: ProofCell::new(),
                                proposition: FactProp::Shared(Arc::new(reversed_equality)),
                                origin: Origin::EqualitySymmetry {
                                    premise: derived_index,
                                },
                                axiom: None,
                            });
                            (right_id, reversed_equality_index, rhs_term)
                        };
                        if !register_definition(
                            id,
                            eq_fact,
                            &rhs_term,
                            facts,
                            equations,
                            definitions,
                            defined_undo,
                            arrival_equations,
                            arrival_definitions,
                            arrival_defined_undo,
                        ) {
                            return false;
                        }
                        Some(id)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(new_id) = new_defined {
                    enqueue_users(
                        new_id,
                        facts,
                        equations,
                        definitions,
                        fact_users,
                        &mut worklist,
                        &mut in_worklist,
                    );
                } else {
                    let derived_prop = facts[derived_index].proposition();
                    if prop_matches_equations(derived_prop, definitions) {
                        enqueue_fact(derived_index, &mut worklist, &mut in_worklist);
                    }
                }
                if let Some(push_idx) = int_eq_index {
                    let int_prop = facts[push_idx].proposition();
                    if prop_matches_equations(int_prop, definitions) {
                        enqueue_fact(push_idx, &mut worklist, &mut in_worklist);
                    }
                }
            }
        }
        true
    }
}
