use std::sync::Arc;

use semantic_vocabulary::{Proposition, PropositionContext, ScalarTerm, ScalarType, ValueId};

use super::flattening::{
    application_would_create_cycle, flatten, flatten_shared, holds_by_reflexivity,
    integer_equality, is_branch_fact, needs_closed_normalization, prove_closed_premise,
    would_create_cycle,
};
use super::{
    BranchPreparation, DefinitionSubject, Fact, FactHashIndex, FactProp, Known, KnownScratch,
    Origin, ProofCell, ProofValues, ValueFamily, ValueRows,
};

impl<'source> Known<'source> {
    #[cfg(test)]
    pub(crate) fn new<'v>(
        context: &PropositionContext,
        assumptions: impl IntoIterator<Item = &'source Proposition>,
        axioms: impl IntoIterator<Item = &'source Proposition>,
        values: impl Into<ProofValues<'v>>,
    ) -> Self {
        Self::prepare(context, assumptions.into_iter(), axioms, values, None)
    }

    /// Flattens `premises` onto the tail of `facts` with `Origin::Assumption`
    /// indices starting at `base_assumption_index`.
    pub(crate) fn append_branch_premises(
        premises: &[&Proposition],
        base_assumption_index: usize,
        facts: &mut Vec<Fact<'source>>,
        scratch: &mut KnownScratch,
        emit_integer_equalities: bool,
    ) {
        let start = facts.len();
        scratch.conjuncts.clear();
        for (offset, &premise) in premises.iter().enumerate() {
            flatten(
                premise,
                |part| FactProp::Shared(Arc::new(part.clone())),
                Origin::Assumption(base_assumption_index + offset),
                None,
                facts,
                &mut scratch.conjuncts,
            );
        }
        if emit_integer_equalities {
            let end = facts.len();
            for index in start..end {
                if let Some(proposition) = integer_equality(facts[index].proposition()) {
                    facts.push(Fact {
                        proof_cell: ProofCell::new(),
                        proposition: FactProp::Shared(Arc::new(proposition)),
                        origin: Origin::IntegerEquality { premise: index },
                        axiom: None,
                    });
                }
            }
        }
        scratch.reset();
    }

    pub(crate) fn premise_needs_closed_normalization(proposition: &Proposition) -> bool {
        needs_closed_normalization(proposition)
    }

    #[cfg(test)]
    pub(crate) fn prepare<'v>(
        context: &PropositionContext,
        assumptions: impl Iterator<Item = &'source Proposition>,
        axioms: impl IntoIterator<Item = &'source Proposition>,
        values: impl Into<ProofValues<'v>>,
        branch: Option<&mut BranchPreparation<'_>>,
    ) -> Self {
        let mut scratch = KnownScratch::default();
        Self::prepare_with_scratch(context, assumptions, axioms, values, branch, &mut scratch)
    }

    pub(crate) fn prepare_with_scratch<'v>(
        context: &PropositionContext,
        assumptions: impl Iterator<Item = &'source Proposition>,
        axioms: impl IntoIterator<Item = &'source Proposition>,
        values: impl Into<ProofValues<'v>>,
        branch: Option<&mut BranchPreparation<'_>>,
        scratch: &mut KnownScratch,
    ) -> Self {
        let values = values.into();
        let axioms = axioms.into_iter();
        // Flattening records each premise before expanding its conjuncts.
        let premises = assumptions
            .size_hint()
            .0
            .saturating_add(axioms.size_hint().0);
        let initial_capacity = branch
            .as_ref()
            .map_or(0, |scope| scope.parent_fact_count().saturating_add(8));
        let mut facts: Vec<Fact<'source>> = std::mem::take(&mut scratch.spare_facts);
        facts.reserve(initial_capacity.max(premises));
        scratch.conjuncts.clear();
        for (index, assumption) in assumptions.enumerate() {
            flatten(
                assumption,
                FactProp::Borrowed,
                Origin::Assumption(index),
                None,
                &mut facts,
                &mut scratch.conjuncts,
            );
        }
        let assumption_count = facts.len();
        for (index, axiom) in axioms.enumerate() {
            flatten(
                axiom,
                FactProp::Borrowed,
                Origin::SemanticAxiom(index),
                Some(index),
                &mut facts,
                &mut scratch.conjuncts,
            );
        }
        let built = Self::finish(context, facts, assumption_count, scratch, values, branch);
        scratch.reset();
        built
    }

    pub(super) fn finish(
        context: &PropositionContext,
        mut facts: Vec<Fact<'source>>,
        assumption_count: usize,
        scratch: &mut KnownScratch,
        values: ProofValues<'_>,
        mut branch: Option<&mut BranchPreparation<'_>>,
    ) -> Self {
        let conjuncts = &mut scratch.conjuncts;
        // Discharge implications whose premises are already directly known
        // (such as case-guarded postconditions after a sum dispatch) so their
        // conclusions flatten into equations, bounds, and order premises.
        let pending_implications = &mut scratch.pending_implications;
        pending_implications.clear();
        for (index, fact) in facts.iter().enumerate() {
            if matches!(fact.proposition(), Proposition::Implication { .. }) {
                pending_implications.push(index);
            }
        }
        let discharged_implications = &mut scratch.discharged_implications;
        discharged_implications.clear();
        if !pending_implications.is_empty() {
            use std::hash::BuildHasher;
            #[inline]
            fn proposition_tag_bit(proposition: &Proposition) -> u32 {
                let shift = match proposition {
                    Proposition::Truth => 0,
                    Proposition::Falsehood => 1,
                    Proposition::Atom(_) => 2,
                    Proposition::CpuSupports(_) => 3,
                    Proposition::Equal(..) => 4,
                    Proposition::LessThan(..) => 5,
                    Proposition::LessOrEqual(..) => 6,
                    Proposition::IntegerMathEqual(..) => 7,
                    Proposition::IntegerMathLessThan(..) => 8,
                    Proposition::IntegerMathLessOrEqual(..) => 9,
                    Proposition::IeeeFloatComparison { .. } => 10,
                    Proposition::ScalarIeeeFloatComparison { .. } => 11,
                    Proposition::StructuralCaseMembership { .. } => 12,
                    Proposition::Conjunction(_) => 13,
                    Proposition::Disjunction(_) => 14,
                    Proposition::Implication { .. } => 15,
                    Proposition::ContentConservation(_) => 16,
                    Proposition::FloatIntegerConversion(_) => 17,
                    Proposition::IeeeFloatIntegerExact { .. } => 18,
                    Proposition::IntegerIeeeFloatExact { .. } => 19,
                    Proposition::DeclarationIdentity(_) => 20,
                    Proposition::IsMere(_) => 21,
                    Proposition::Squash(_) => 22,
                    Proposition::Boxed(_) => 23,
                    Proposition::Universal { .. } => 24,
                    Proposition::PortWritten { .. } => 25,
                    Proposition::ModelSpecificWritten { .. } => 26,
                };
                1u32 << shift
            }
            let hash_builder = arena::BuildIndexHasher;
            let mut needed_premise_tags = 0u32;
            for &index in pending_implications.iter() {
                if let Proposition::Implication { premise, .. } = facts[index].proposition() {
                    needed_premise_tags |= proposition_tag_bit(premise.as_ref());
                }
            }
            let mut fact_hashes = FactHashIndex::reset_for(
                &mut scratch.fact_hash_slots,
                &mut scratch.fact_hash_dirty,
                facts.len(),
            );
            for (index, fact) in facts.iter().enumerate() {
                if (needed_premise_tags & proposition_tag_bit(fact.proposition())) == 0 {
                    continue;
                }
                fact_hashes.insert_if_absent(hash_builder.hash_one(fact.proposition()), index);
            }
            let next_pending = &mut scratch.next_pending;
            let new_implications = &mut scratch.new_implications;
            loop {
                let mut added = false;
                new_implications.clear();
                next_pending.clear();
                for &implication in pending_implications.iter() {
                    let Proposition::Implication { premise, .. } = facts[implication].proposition()
                    else {
                        continue;
                    };
                    let premise_hash = hash_builder.hash_one(premise.as_ref());
                    let premise_index = match fact_hashes.get(premise_hash) {
                        Some(index) if facts[index].proposition() == premise.as_ref() => {
                            Some(index)
                        }
                        Some(_) => facts
                            .iter()
                            .position(|candidate| candidate.proposition() == premise.as_ref()),
                        None => None,
                    };
                    let premise_index = match premise_index {
                        Some(index) => index,
                        // A clause that calls a helper machine arrives as
                        // `argument == argument => result`, so that formation
                        // visits each argument. That premise holds by
                        // reflexivity; without it the result never becomes an
                        // equation, and a fact about a field is lost as soon
                        // as a second such clause relates it to a new value.
                        None if holds_by_reflexivity(premise) => {
                            let index = facts.len();
                            fact_hashes.insert_if_absent(premise_hash, index);
                            let proposition = FactProp::Shared(Arc::new(premise.as_ref().clone()));
                            facts.push(Fact {
                                proposition,
                                origin: Origin::Reflexivity,
                                proof_cell: ProofCell::new(),
                                axiom: None,
                            });
                            index
                        }
                        None => {
                            if let Some(proof) = prove_closed_premise(context, premise) {
                                let index = facts.len();
                                fact_hashes.insert_if_absent(premise_hash, index);
                                let proposition =
                                    FactProp::Shared(Arc::new(premise.as_ref().clone()));
                                facts.push(Fact {
                                    proposition,
                                    origin: Origin::Closed(Arc::new(proof)),
                                    proof_cell: ProofCell::new(),
                                    axiom: None,
                                });
                                index
                            } else {
                                next_pending.push(implication);
                                continue;
                            }
                        }
                    };
                    let conclusion = match &facts[implication].proposition {
                        FactProp::Borrowed(Proposition::Implication { conclusion, .. }) => {
                            FactProp::Borrowed(conclusion.as_ref())
                        }
                        FactProp::Shared(shared) => {
                            let Proposition::Implication { conclusion, .. } = shared.as_ref()
                            else {
                                unreachable!("pending implication remained an implication")
                            };
                            FactProp::Shared(Arc::new(conclusion.as_ref().clone()))
                        }
                        FactProp::Borrowed(_) => {
                            unreachable!("pending implication remained an implication")
                        }
                    };
                    if discharged_implications.len() <= implication {
                        discharged_implications.resize(implication + 1, false);
                    }
                    discharged_implications[implication] = true;
                    let before = facts.len();
                    match conclusion {
                        FactProp::Borrowed(borrowed) => {
                            flatten(
                                borrowed,
                                FactProp::Borrowed,
                                Origin::ImplicationElimination {
                                    implication,
                                    premise: premise_index,
                                },
                                None,
                                &mut facts,
                                conjuncts,
                            );
                        }
                        FactProp::Shared(shared) => {
                            flatten_shared(
                                shared,
                                Origin::ImplicationElimination {
                                    implication,
                                    premise: premise_index,
                                },
                                None,
                                &mut facts,
                                conjuncts,
                            );
                        }
                    }
                    for (index, fact) in facts.iter().enumerate().skip(before) {
                        if (needed_premise_tags & proposition_tag_bit(fact.proposition())) != 0 {
                            fact_hashes
                                .insert_if_absent(hash_builder.hash_one(fact.proposition()), index);
                        }
                        if let Proposition::Implication { premise, .. } = fact.proposition() {
                            let premise_bit = proposition_tag_bit(premise.as_ref());
                            if (needed_premise_tags & premise_bit) == 0 {
                                needed_premise_tags |= premise_bit;
                                for (existing_index, existing) in facts[..=index].iter().enumerate()
                                {
                                    if proposition_tag_bit(existing.proposition()) == premise_bit {
                                        fact_hashes.insert_if_absent(
                                            hash_builder.hash_one(existing.proposition()),
                                            existing_index,
                                        );
                                    }
                                }
                            }
                            new_implications.push(index);
                        }
                    }
                    added = true;
                }
                next_pending.extend_from_slice(new_implications);
                std::mem::swap(pending_implications, next_pending);
                if !added || pending_implications.is_empty() {
                    break;
                }
            }
        }
        let declared_count = facts.len();
        // Only the exact integer subjects of an identity compare equal.
        // Keep the original fact so reconstructing this arithmetic premise
        // must cite the scoped identity proof.
        for index in 0..declared_count {
            if let Proposition::DeclarationIdentity(identity) = facts[index].proposition()
                && let Some((_, left, right)) = identity.integer_subjects()
            {
                let equality = Proposition::Equal(left.clone(), right.clone());
                facts.push(Fact {
                    proposition: FactProp::Shared(Arc::new(equality)),
                    origin: Origin::TypedIntegerIdentity { premise: index },
                    proof_cell: ProofCell::new(),
                    axiom: None,
                });
            }
        }
        // A supplied equality can name the application on either side.
        // Orient its proved symmetry for substitution; operation equations
        // keep their original read-to-application direction.
        for index in 0..facts.len() {
            let fact = &facts[index];
            let Proposition::Equal(left, right @ ScalarTerm::Application { .. }) =
                fact.proposition()
            else {
                continue;
            };
            if fact.axiom.is_some() || matches!(left, ScalarTerm::Application { .. }) {
                continue;
            }
            facts.push(Fact {
                proof_cell: ProofCell::new(),
                proposition: FactProp::Shared(Arc::new(Proposition::Equal(
                    right.clone(),
                    left.clone(),
                ))),
                origin: Origin::EqualitySymmetry { premise: index },
                axiom: None,
            });
        }
        scratch.deferred_storage_aliases.clear();
        let mut equations = std::mem::take(&mut scratch.spare_equations);
        equations.reserve(facts.len() / 2);
        // An application's equation is selected only after the value
        // definitions are known, so it cannot close a cycle through them.
        scratch.application_equations.clear();
        for (index, fact) in facts.iter().enumerate() {
            match fact.proposition() {
                Proposition::Equal(subject @ ScalarTerm::Value { .. }, definition) => {
                    let keep = match definition {
                        ScalarTerm::Boolean(_) => fact.axiom.is_some(),
                        semantic_vocabulary::scalar_integer_literal!()
                        | ScalarTerm::IeeeFloatLiteral(_) => true,
                        // An exact scalar copy retains its carrier and value,
                        // including float bits. This is stored-value equality,
                        // not an IEEE comparison or a numeric conversion. The
                        // checked equation already names the immutable read;
                        // join scope is checked against the owning root.
                        ScalarTerm::Value { id: right, .. } => {
                            let ScalarTerm::Value { id: left, .. } = subject else {
                                unreachable!("equation subject matched ScalarTerm::Value");
                            };
                            if fact.axiom.is_none()
                                && left != right
                                && values.is_storage_content(*left)
                                && !values.is_storage_content(*right)
                            {
                                scratch.deferred_storage_aliases.push(index);
                                false
                            } else {
                                true
                            }
                        }
                        // Exact operation definitions retain their selected
                        // integer meaning. A compound scalar equality learned
                        // from an arrival remains a proof premise for bounds.
                        ScalarTerm::DeclarationApplication { .. }
                        | ScalarTerm::Application { .. }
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
                            subject.scalar_type()
                                == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                                || (fact.axiom.is_some()
                                    && matches!(subject.scalar_type(), ScalarType::Integer(_)))
                        }
                    };
                    if keep {
                        equations.push(index);
                    }
                }
                Proposition::Equal(subject @ ScalarTerm::Application { .. }, definition)
                    if subject != definition =>
                {
                    scratch.application_equations.push(index);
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
                | Proposition::ModelSpecificWritten { .. } => {}
            }
        }
        let mut result = Self {
            #[cfg(test)]
            normalization_checks: 0,
            facts,
            equations,
            definitions: ValueRows::default(),
            arrival_equations: std::mem::take(&mut scratch.spare_arrivals),
            arrival_definitions: ValueRows::default(),
            transport: std::mem::take(&mut scratch.spare_transport),
        };
        // Identify implications that are already discharged (their conclusions
        // are already flattened into `result.facts`) or whose simple boolean
        // premise is directly contradicted by an unambiguous boolean literal
        // fact (so normalizing them would only yield a tautology). Skipping
        // them avoids O(N^2) traversal and substitution over large sum-case
        // exclusion tables while leaving the original facts intact in `facts`.
        scratch.inactive_implications.clear();
        if result
            .facts
            .iter()
            .any(|fact| matches!(fact.proposition(), Proposition::Implication { .. }))
        {
            scratch.bool_states.clear();
            for fact in &result.facts {
                if let Proposition::Equal(
                    ScalarTerm::Value {
                        id,
                        scalar_type:
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    },
                    ScalarTerm::Boolean(value),
                ) = fact.proposition()
                {
                    scratch
                        .bool_states
                        .push((*id, if *value { 1u8 } else { 2u8 }));
                }
            }
            if scratch.bool_states.len() > 1 {
                scratch.bool_states.sort_unstable_by_key(|(id, _)| *id);
                let mut write = 0usize;
                for read in 0..scratch.bool_states.len() {
                    let (id, mask) = scratch.bool_states[read];
                    if write > 0 && scratch.bool_states[write - 1].0 == id {
                        scratch.bool_states[write - 1].1 |= mask;
                    } else {
                        scratch.bool_states[write] = (id, mask);
                        write += 1;
                    }
                }
                scratch.bool_states.truncate(write);
            }
            let bool_states = &scratch.bool_states;
            let discharged = &scratch.discharged_implications;
            scratch
                .inactive_implications
                .extend(result.facts.iter().enumerate().map(|(index, fact)| {
                if discharged.get(index).copied().unwrap_or(false) {
                    return true;
                }
                if let Proposition::Implication { premise, .. } = fact.proposition()
                    && let Proposition::Equal(
                        ScalarTerm::Value {
                            id,
                            scalar_type:
                                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        },
                        ScalarTerm::Boolean(expected),
                    ) = premise.as_ref()
                    && let Ok(position) = bool_states.binary_search_by_key(id, |(vid, _)| *vid)
                {
                    let opposite_only = if *expected { 2u8 } else { 1u8 };
                    return bool_states[position].1 == opposite_only;
                }
                false
            }));
        }
        let inactive_implications = std::mem::take(&mut scratch.inactive_implications);
        // Rows for the values these facts name; every other value of the
        // namespace reads as undefined (`ValueRows`). A branch reuses its
        // parent's Arc-backed family directly (any newly introduced value falls
        // through to `ValueRows::overflow`).
        let mut defined = branch
            .as_deref()
            .and_then(BranchPreparation::parent_family)
            .cloned()
            .or_else(|| ValueFamily::compact(values, &mut scratch.compact_family))
            .unwrap_or_else(|| {
                ValueFamily::for_known_with_scratch(
                    values,
                    result
                        .facts
                        .iter()
                        .enumerate()
                        .filter(|&(index, _)| {
                            !inactive_implications.get(index).copied().unwrap_or(false)
                        })
                        .map(|(_, fact)| fact.proposition()),
                    &mut scratch.family_members,
                )
            })
            .definitions(std::mem::take(&mut scratch.spare_definitions));
        for (index, &fact) in result.equations.iter().enumerate() {
            let fact = &result.facts[fact];
            let Proposition::Equal(ScalarTerm::Value { id, .. }, rhs) = fact.proposition() else {
                continue;
            };
            let Some(&existing) = defined.get(*id) else {
                continue;
            };
            let should_set = if let Some(previous) = existing {
                let previous = &result.facts[result.equations[previous]];
                fact.axiom.is_some()
                    && previous.axiom.is_none()
                    && fact.proposition() != previous.proposition()
            } else {
                true
            };
            // Symmetric or mutual value equalities (e.g. `a == b` from a loop
            // entry and `b == a` from a later join) would cycle `defined` and
            // make `check_value_equality_substitution` reject every fact that
            // mentions `a` or `b`. Keep `defined` acyclic; the skipped equality
            // remains in `facts` and both values still normalize to the same root.
            if should_set
                && !would_create_cycle(&result.facts, &result.equations, &defined, *id, rhs)
                && let Some(definition) = defined.get_mut(*id)
            {
                *definition = Some(index);
            }
        }
        for index in 0..result.facts.len() {
            let _ = result.add_literal(index, &mut defined);
        }
        // Keep exact stored contents as the root when a join or contract
        // equates a storage snapshot to an undefined scalar value, while still
        // unfolding the snapshot when the scalar value has its own definition.
        for &index in &scratch.deferred_storage_aliases {
            let Proposition::Equal(
                left @ ScalarTerm::Value { id: left_id, .. },
                right @ ScalarTerm::Value { id: right_id, .. },
            ) = result.facts[index].proposition()
            else {
                continue;
            };
            let left = left.clone();
            let right = right.clone();
            let left_id = *left_id;
            let right_id = *right_id;
            if defined.get(right_id) == Some(&None)
                && !would_create_cycle(&result.facts, &result.equations, &defined, right_id, &left)
            {
                let symmetric = result.facts.len();
                result.facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(Proposition::Equal(right, left))),
                    origin: Origin::EqualitySymmetry { premise: index },
                    axiom: None,
                });
                let equation = result.equations.len();
                result.equations.push(symmetric);
                if let Some(slot) = defined.get_mut(right_id) {
                    *slot = Some(equation);
                }
            } else if defined.get(left_id) == Some(&None)
                && !would_create_cycle(&result.facts, &result.equations, &defined, left_id, &right)
            {
                let equation = result.equations.len();
                result.equations.push(index);
                if let Some(slot) = defined.get_mut(left_id) {
                    *slot = Some(equation);
                }
            }
        }
        // A supplied `v == application` is oriented `application == v` for
        // substitution. When `v` already unfolds to that application, as a
        // read the operation itself defines does, the pair would substitute
        // into each other and no fact naming either could be transported.
        scratch.selected_applications.clear();
        for &index in &scratch.application_equations {
            let Proposition::Equal(subject, definition) = result.facts[index].proposition() else {
                continue;
            };
            let Some(subject) = DefinitionSubject::of(subject) else {
                continue;
            };
            if scratch
                .selected_applications
                .iter()
                .all(|(selected, _)| *selected != subject)
            {
                if application_would_create_cycle(
                    &result.facts,
                    &result.equations,
                    &defined,
                    &scratch.selected_applications,
                    subject,
                    definition,
                ) {
                    continue;
                }
                scratch.selected_applications.push((subject, index));
            }
            result.equations.push(index);
        }
        result.integer_equalities(0, &defined);
        if let Some(scope) = branch.as_deref_mut() {
            scope.begin(assumption_count, declared_count);
            scope.inherit_declared_proofs(&mut result.facts[..declared_count]);
        }
        result.transport = result.normalize(
            context,
            &mut defined,
            scratch,
            values,
            branch,
            &inactive_implications,
        );
        scratch.inactive_implications = inactive_implications;
        result.arrival_definitions(&defined);
        result.definitions = defined;
        result
    }

    /// Prepare `arrival_equations`: a checked premise `v == t`, `t` compound
    /// and not naming `v`, for an integer `v` with no definition. Each value
    /// keeps at most one definition, so transport through them terminates
    /// as it does through `equations`.
    pub(super) fn arrival_definitions(&mut self, defined: &ValueRows<Option<usize>>) {
        let mut extended: Option<ValueRows<Option<usize>>> = None;
        for (index, fact) in self.facts.iter().enumerate() {
            let Proposition::Equal(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(_),
                },
                definition,
            ) = fact.proposition()
            else {
                continue;
            };
            if fact.axiom.is_some()
                || matches!(
                    definition,
                    ScalarTerm::Value { .. }
                        | semantic_vocabulary::scalar_integer_literal!()
                        | ScalarTerm::Boolean(_)
                )
                || defined.get(*id) != Some(&None)
            {
                continue;
            }
            let (current_equations, current_defined) = match &extended {
                Some(table) => (self.arrival_equations.as_slice(), table),
                None => (self.equations.as_slice(), defined),
            };
            if would_create_cycle(
                &self.facts,
                current_equations,
                current_defined,
                *id,
                definition,
            ) {
                continue;
            }
            let table = extended.get_or_insert_with(|| {
                self.arrival_equations.clone_from(&self.equations);
                defined.clone()
            });
            if let Some(slot) = table.get_mut(*id)
                && slot.is_none()
            {
                *slot = Some(self.arrival_equations.len());
                self.arrival_equations.push(index);
            }
        }
        if let Some(table) = extended {
            self.arrival_definitions = table;
        }
    }
}

impl<'source> Known<'source> {
    /// Selected definitions already supply their equality through transport.
    /// Only other integer facts need an embedding view, including guarantees
    /// nested inside a conjunction or retained as an axiom. Definition lookup
    /// uses the prepared value index, not a scan or a proof-tree classification.
    pub(super) fn integer_equalities(&mut self, first: usize, defined: &ValueRows<Option<usize>>) {
        let end = self.facts.len();
        for index in first..end {
            let fact = &self.facts[index];
            if let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = fact.proposition()
                && let Some(Some(definition)) = defined.get(*id)
                && self.facts[self.equations[*definition]].proposition() == fact.proposition()
            {
                continue;
            }
            if let Some(proposition) = integer_equality(fact.proposition()) {
                self.facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(proposition)),
                    origin: Origin::IntegerEquality { premise: index },
                    axiom: None,
                });
            }
        }
    }

    pub(super) fn add_literal(
        &mut self,
        index: usize,
        defined: &mut ValueRows<Option<usize>>,
    ) -> Option<ValueId> {
        let fact = &self.facts[index];
        if !is_branch_fact(fact.proposition()) {
            return None;
        }
        let Proposition::Equal(ScalarTerm::Value { id, .. }, _) = fact.proposition() else {
            return None;
        };
        let definition = defined.get_mut(*id)?;
        if definition.is_some() {
            return None;
        }
        *definition = Some(self.equations.len());
        self.equations.push(index);
        Some(*id)
    }

    /// Connect the remaining operands of a transported integer equality.
    /// They have no definitions left to unfold. Keep exact stored contents
    /// (including immutable `StructuralRead` entry observations) as the root
    /// when a copied or returned value is equal to them.
    pub(super) fn add_integer_alias(
        &mut self,
        index: usize,
        defined: &mut ValueRows<Option<usize>>,
        values: ProofValues<'_>,
    ) -> Option<ValueId> {
        let Proposition::Equal(left, right) = self.facts[index].proposition() else {
            return None;
        };
        if let (
            ScalarTerm::Value {
                id: left_id,
                scalar_type: ScalarType::Integer(_),
            },
            ScalarTerm::Value {
                id: right_id,
                scalar_type: ScalarType::Integer(_),
            },
        ) = (left, right)
        {
            if left_id == right_id
                || defined.get(*left_id) != Some(&None)
                || defined.get(*right_id) != Some(&None)
            {
                return None;
            }
            let order = |id| (!values.is_storage_content(id), id);
            let (id, fact) = if order(*right_id) < order(*left_id) {
                (*left_id, index)
            } else {
                let id = *right_id;
                let reversed = Proposition::Equal(right.clone(), left.clone());
                let fact = self.facts.len();
                self.facts.push(Fact {
                    proof_cell: ProofCell::new(),
                    proposition: FactProp::Shared(Arc::new(reversed)),
                    origin: Origin::EqualitySymmetry { premise: index },
                    axiom: None,
                });
                (id, fact)
            };
            *defined.get_mut(id)? = Some(self.equations.len());
            self.equations.push(fact);
            return Some(id);
        }
        if let (
            ScalarTerm::Value {
                id: value_id,
                scalar_type: ScalarType::Integer(_),
            },
            structural_read @ ScalarTerm::StructuralRead {
                scalar_type: ScalarType::Integer(_),
                ..
            },
        ) = (left, right)
        {
            let value_id = *value_id;
            if defined.get(value_id) != Some(&None)
                || super::flattening::would_create_cycle(
                    &self.facts,
                    &self.equations,
                    defined,
                    value_id,
                    structural_read,
                )
            {
                return None;
            }
            *defined.get_mut(value_id)? = Some(self.equations.len());
            self.equations.push(index);
            return Some(value_id);
        }
        if let (
            structural_read @ ScalarTerm::StructuralRead {
                scalar_type: ScalarType::Integer(_),
                ..
            },
            ScalarTerm::Value {
                id: value_id,
                scalar_type: ScalarType::Integer(_),
            },
        ) = (left, right)
        {
            let value_id = *value_id;
            if defined.get(value_id) != Some(&None)
                || super::flattening::would_create_cycle(
                    &self.facts,
                    &self.equations,
                    defined,
                    value_id,
                    structural_read,
                )
            {
                return None;
            }
            let reversed = Proposition::Equal(right.clone(), left.clone());
            let fact = self.facts.len();
            self.facts.push(Fact {
                proof_cell: ProofCell::new(),
                proposition: FactProp::Shared(Arc::new(reversed)),
                origin: Origin::EqualitySymmetry { premise: index },
                axiom: None,
            });
            *defined.get_mut(value_id)? = Some(self.equations.len());
            self.equations.push(fact);
            return Some(value_id);
        }
        None
    }
}
