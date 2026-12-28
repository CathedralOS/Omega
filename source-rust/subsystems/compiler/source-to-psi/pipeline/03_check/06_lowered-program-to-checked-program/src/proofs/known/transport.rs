use std::collections::VecDeque;
use std::sync::Arc;

use proof_admission::check_value_equality_denotation;
use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId};

use super::flattening::{
    flatten_owned, flatten_shared, integer_equality, is_branch_fact, needs_closed_normalization,
    prove_closed_premise,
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
            applications,
            indexed_equations,
        } = scratch;
        // Applications are immutable values with module-owned identities.
        // Index their checked equations once, including the carrier so a
        // different typed occurrence cannot borrow the same substitution.
        // Arrival equations extend the ordinary list. Reusing this lookup
        // for its shorter prefix must not expose an appended equation.
        let first_application = applications.len();
        for index in *indexed_equations..equations.len() {
            if let Proposition::Equal(
                ScalarTerm::Application {
                    application,
                    scalar_type,
                },
                _,
            ) = facts[equations[index]].proposition()
            {
                applications.push((*application, *scalar_type, index));
            }
        }
        *indexed_equations = (*indexed_equations).max(equations.len());
        if applications.len() != first_application {
            applications.sort_unstable();
            applications.dedup_by(|later, earlier| (later.0, later.1) == (earlier.0, earlier.1));
        }
        // Reset only the preceding traversal's selected definitions. New
        // equations append, so the invocation-owned marks only grow.
        for index in inputs.drain(..) {
            used[index] = false;
        }
        used.resize(equations.len(), false);
        pending.clear();
        let has_applications = !applications.is_empty();
        let eq_len = equations.len();
        if let Some(undefined) = undefined.as_deref_mut() {
            undefined.clear();
        }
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
            ScalarTerm::Application {
                application,
                scalar_type,
            } if has_applications => {
                if let Ok(position) = applications
                    .binary_search_by_key(&(application, scalar_type), |row| (row.0, row.1))
                {
                    let index = applications[position].2;
                    if index < eq_len && !std::mem::replace(&mut used[index], true) {
                        inputs.push(index);
                        pending.push(index);
                    }
                }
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
                    ScalarTerm::Application {
                        application,
                        scalar_type,
                    } if has_applications => {
                        if let Ok(position) = applications
                            .binary_search_by_key(&(application, scalar_type), |row| (row.0, row.1))
                        {
                            let index = applications[position].2;
                            if index < eq_len && !std::mem::replace(&mut used[index], true) {
                                inputs.push(index);
                                pending.push(index);
                            }
                        }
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

    pub(super) fn normalize(
        &mut self,
        context: &PropositionContext,
        defined: &mut ValueRows<Option<usize>>,
        scratch: &mut KnownScratch,
        values: ProofValues<'_>,
        mut branch: Option<&mut BranchPreparation<'_>>,
        inactive_implications: &[bool],
    ) -> TransportInputs {
        if self.equations.is_empty() {
            return TransportInputs::default();
        }
        let conjuncts = &mut scratch.conjuncts;
        let queued = &mut scratch.queued;
        queued.clear();
        queued.resize(self.facts.len(), false);
        let pending = &mut scratch.pending_queue;
        pending.clear();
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
            queued[index] = true;
            pending.push_back(index);
        }
        if pending.is_empty() {
            return TransportInputs::default();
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
        let has_app_equations = self.equations.iter().any(|&eq_fact| {
            matches!(
                self.facts[eq_fact].proposition(),
                Proposition::Equal(ScalarTerm::Application { .. }, _)
            )
        });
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
        let mut transport = TransportInputs::new(self.equations.len());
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
                        }
                        continue;
                    }
                }
            }
            let fact = &self.facts[index];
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
                    let Ok(result) = check_value_equality_denotation(
                        context,
                        fact.proposition(),
                        transport
                            .selected
                            .iter()
                            .map(|&index| self.facts[self.equations[index]].proposition()),
                    ) else {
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
        for (fact_index, fact) in facts.iter().enumerate() {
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

    /// Incrementally normalize only the facts mentioning `defined_undo` after
    /// appending `Value == Literal` branch definitions in place, propagating
    /// derived Boolean branch facts and integer aliases through a local
    /// worklist. Returns `false` (so the caller rewinds in O(1) and falls back
    /// to `Prover::prepare`) only if normalization triggers an application
    /// equation or implication discharge.
    pub(crate) fn normalize_incremental_branch(
        context: &PropositionContext,
        state: IncrementalBranchState<'_, '_>,
        values: ProofValues<'_>,
        transport: &mut TransportInputs,
        fact_users: &FactUserIndex,
        implication_indices: &[usize],
    ) -> bool {
        let IncrementalBranchState {
            facts,
            equations,
            definitions,
            defined_undo,
        } = state;
        let scan_tail_end = facts.len();
        let mut worklist: VecDeque<usize> = VecDeque::with_capacity(16);
        let mut in_worklist: Vec<usize> = Vec::with_capacity(16);
        let enqueue_users = |id: ValueId,
                             facts: &[Fact<'_>],
                             fact_users: &FactUserIndex,
                             worklist: &mut VecDeque<usize>,
                             in_worklist: &mut Vec<usize>| {
            if let Some(&head) = fact_users.heads.get(id) {
                let mut cursor = head;
                while cursor != u32::MAX {
                    let (fact_u32, next) = fact_users.nodes[cursor as usize];
                    let fact_index = fact_u32 as usize;
                    if !in_worklist.contains(&fact_index) {
                        in_worklist.push(fact_index);
                        worklist.push_back(fact_index);
                    }
                    cursor = next;
                }
            }
            for (fact_index, fact) in facts
                .iter()
                .enumerate()
                .take(scan_tail_end)
                .skip(fact_users.base_len)
            {
                if fact.axiom.is_some() {
                    continue;
                }
                if fact.proposition().any_value_id(|vid| vid == id)
                    && !in_worklist.contains(&fact_index)
                {
                    in_worklist.push(fact_index);
                    worklist.push_back(fact_index);
                }
            }
        };
        for &id in defined_undo.iter() {
            enqueue_users(id, facts, fact_users, &mut worklist, &mut in_worklist);
        }
        let mut conjuncts: Vec<usize> = Vec::new();
        while let Some(idx) = worklist.pop_front() {
            if let Some(pos) = in_worklist.iter().position(|&queued| queued == idx) {
                in_worklist.swap_remove(pos);
            }
            if idx >= scan_tail_end || facts[idx].axiom.is_some() {
                continue;
            }
            let prop = facts[idx].proposition();
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = prop
                && let Some(Some(eq_idx)) = definitions.get(*id)
                && facts[equations[*eq_idx]].proposition() == prop
            {
                continue;
            }
            Self::transport_inputs(facts, equations, prop, definitions, transport);
            if !transport.matched {
                continue;
            }
            let Ok(derived) = check_value_equality_denotation(
                context,
                prop,
                transport
                    .selected
                    .iter()
                    .map(|&eq_idx| facts[equations[eq_idx]].proposition()),
            ) else {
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
            for derived_index in first..after_flatten {
                let derived_prop = facts[derived_index].proposition();
                let matches_implication = implication_indices.iter().any(|&imp_idx| {
                    matches!(
                        facts[imp_idx].proposition(),
                        Proposition::Implication { premise, .. }
                            if premise.as_ref() == derived_prop
                    )
                });
                if matches_implication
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
                if let Some(int_eq) = integer_equality(derived_prop) {
                    facts.push(Fact {
                        proof_cell: ProofCell::new(),
                        proposition: FactProp::Shared(Arc::new(int_eq)),
                        origin: Origin::IntegerEquality {
                            premise: derived_index,
                        },
                        axiom: None,
                    });
                }
                // Propagate newly derived Boolean branch facts (`v == true/false`)
                // and integer aliases (`u == w`) in place instead of aborting.
                let new_defined = if is_branch_fact(facts[derived_index].proposition()) {
                    if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) =
                        facts[derived_index].proposition()
                    {
                        let id = *id;
                        if let Some(slot) = definitions.get_mut(id)
                            && slot.is_none()
                        {
                            let eq_idx = equations.len();
                            equations.push(derived_index);
                            *slot = Some(eq_idx);
                            defined_undo.push(id);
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
                        let (id, eq_fact) = if order(right_id) < order(left_id) {
                            (left_id, derived_index)
                        } else {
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
                            (right_id, reversed_equality_index)
                        };
                        if let Some(slot) = definitions.get_mut(id) {
                            let eq_idx = equations.len();
                            equations.push(eq_fact);
                            *slot = Some(eq_idx);
                            defined_undo.push(id);
                            Some(id)
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                if let Some(new_id) = new_defined {
                    enqueue_users(new_id, facts, fact_users, &mut worklist, &mut in_worklist);
                }
            }
        }
        true
    }
}
