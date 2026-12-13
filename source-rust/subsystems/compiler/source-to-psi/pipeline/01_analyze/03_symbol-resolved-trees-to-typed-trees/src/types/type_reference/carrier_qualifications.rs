//! Resolve competing names against the domain applications on a written carrier.

use super::domain_constraints::select_domain_candidates_where;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_state::domain::{
    DomainDefinition, domain_accepts_underlying_carrier, index_parameters,
    indexed_domain_instance_name_with_substitutions, refinement_parent,
};
use crate::source_state::type_identity::IndexIdentityArgument;
use crate::source_state::types::{
    DomainConstraint, TypeConstraintNode, TypeReferenceHandle, TypeReferenceNode,
};
use crate::source_state::{CallableApplication, TypedTrees};
use numerics::arithmetic::ArithmeticDomain;
use source_text::SourceSpan;
use symbols::SymbolHandle;

pub(crate) struct DomainUse<'a> {
    pub(crate) name: &'a str,
    pub(crate) arguments: &'a [TypeReferenceHandle],
    pub(crate) reference: Option<SourceSpan>,
    pub(crate) retained: SymbolHandle,
}

impl<'a> From<&'a DomainConstraint> for DomainUse<'a> {
    fn from(domain: &'a DomainConstraint) -> Self {
        Self {
            name: domain.name.as_str(),
            arguments: &domain.arguments,
            reference: domain
                .source_selection
                .map(|selection| selection.source_span)
                .filter(|span| span.span.start != span.span.end),
            retained: domain.symbol,
        }
    }
}

type Application = (SymbolHandle, Vec<TypeReferenceHandle>);

impl DomainUse<'_> {
    fn candidates(
        &self,
        source: &SymbolResolvedTrees,
        program: &TypedTrees,
        carrier: TypeReferenceHandle,
    ) -> Vec<DomainDefinition> {
        if self.reference.is_none()
            && let Some(retained) = program.domain_definition(self.retained)
        {
            return vec![retained.clone()];
        }
        select_domain_candidates_where(
            source,
            program,
            self.name,
            self.reference,
            self.retained,
            |domain| domain_accepts_underlying_carrier(program, domain, carrier, self.arguments),
        )
    }

    /// A membership expression asks about the actual value. Only its existing
    /// qualifications can satisfy the selected declaration's carrier.
    pub(crate) fn on_operand(
        &self,
        source: &SymbolResolvedTrees,
        program: &mut TypedTrees,
        carrier: TypeReferenceHandle,
    ) -> Vec<DomainDefinition> {
        let plain = program
            .type_reference_table
            .unconstrained_type_reference(carrier);
        let mut candidates = self.candidates(source, program, plain);
        if self.reference.is_none() && self.retained.is_valid() {
            candidates.retain(|domain| {
                domain_accepts_underlying_carrier(program, domain, plain, self.arguments)
            });
        }
        if candidates.iter().any(|domain| {
            domain.target_type.is_valid()
                && matches!(
                    program
                        .type_reference_table
                        .type_reference(domain.target_type),
                    TypeReferenceNode::Constrained { .. }
                )
        }) {
            let available = CarrierQualifications::for_type(source, program, carrier, plain);
            available.retain_possible(source, program, plain, &mut candidates, self.arguments);
        }
        candidates
    }

    fn members(
        &self,
        source: &SymbolResolvedTrees,
        program: &TypedTrees,
        domain: &DomainDefinition,
    ) -> Option<Vec<Application>> {
        if domain.alias.is_none() {
            return Some(vec![(domain.symbol, self.arguments.to_vec())]);
        }
        super::domain_aliases::expand_domain_reference(source, program, domain.symbol, Vec::new())
            .ok()?
            .into_iter()
            .map(|leaf| {
                if let Some((_, indices)) = leaf.application {
                    return Some((leaf.symbol, indices));
                }
                let member = program.domain_definition(leaf.symbol)?;
                index_parameters(program, member)
                    .is_empty()
                    .then_some((member.symbol, Vec::new()))
            })
            .collect()
    }
}

const QUALIFICATION_INLINE_THRESHOLD: usize = 16;

fn qualification_symbol_hash(symbol: SymbolHandle) -> usize {
    use std::hash::BuildHasher;
    arena::BuildIndexHasher.hash_one(symbol) as usize
}

/// Applications that the surrounding entries could supply. Selection removes
/// a candidate only when its declared carrier requires an absent application.
/// Formation and evidence for the selected application are checked downstream.
#[derive(Default)]
pub(crate) struct CarrierQualifications {
    domains: Vec<Application>,
    domain_slots: Vec<Option<usize>>,
    policies: Vec<ArithmeticDomain>,
}

impl CarrierQualifications {
    fn place_domain_slot(slots: &mut [Option<usize>], symbol: SymbolHandle, entry_index: usize) {
        let mask = slots.len() - 1;
        let mut slot_position = qualification_symbol_hash(symbol) & mask;
        while slots[slot_position].is_some() {
            slot_position = (slot_position + 1) & mask;
        }
        slots[slot_position] = Some(entry_index);
    }

    fn rebuild_domain_slots(&mut self, capacity: usize) {
        let mut slots = vec![None; capacity];
        for (entry_index, (symbol, _)) in self.domains.iter().enumerate() {
            Self::place_domain_slot(&mut slots, *symbol, entry_index);
        }
        self.domain_slots = slots;
    }

    fn push_domain(&mut self, symbol: SymbolHandle, indices: Vec<TypeReferenceHandle>) {
        let entry_index = self.domains.len();
        self.domains.push((symbol, indices));
        let domain_count = self.domains.len();
        if domain_count <= QUALIFICATION_INLINE_THRESHOLD {
            return;
        }
        if self.domain_slots.is_empty() {
            let capacity = domain_count
                .saturating_mul(2)
                .max(QUALIFICATION_INLINE_THRESHOLD * 2)
                .next_power_of_two();
            self.rebuild_domain_slots(capacity);
        } else if domain_count.saturating_mul(4) >= self.domain_slots.len().saturating_mul(3) {
            let capacity = self.domain_slots.len().saturating_mul(2);
            self.rebuild_domain_slots(capacity);
        } else {
            Self::place_domain_slot(&mut self.domain_slots, symbol, entry_index);
        }
    }

    fn any_domain_for_symbol(
        &self,
        symbol: SymbolHandle,
        mut predicate: impl FnMut(&[TypeReferenceHandle]) -> bool,
    ) -> bool {
        if self.domain_slots.is_empty() {
            return self
                .domains
                .iter()
                .any(|(supplied, indices)| *supplied == symbol && predicate(indices));
        }
        let mask = self.domain_slots.len() - 1;
        let mut slot_position = qualification_symbol_hash(symbol) & mask;
        while let Some(entry_index) = self.domain_slots[slot_position] {
            let (supplied, indices) = &self.domains[entry_index];
            if *supplied == symbol && predicate(indices) {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
        false
    }
    pub(crate) fn for_type(
        source: &SymbolResolvedTrees,
        program: &mut TypedTrees,
        mut qualified: TypeReferenceHandle,
        carrier: TypeReferenceHandle,
    ) -> Self {
        let mut available = Self::default();
        while let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = *program.type_reference_table.type_reference(qualified)
        {
            let mut domains = Vec::new();
            for node in program.type_reference_table.constraints(constraints) {
                match node {
                    TypeConstraintNode::Domain(domain) => domains.push(domain.clone()),
                    TypeConstraintNode::ArithmeticDomain(policy) => {
                        available.include_policy(*policy)
                    }
                    TypeConstraintNode::Named(_) => {}
                }
            }
            for domain in &domains {
                available.include(source, program, carrier, DomainUse::from(domain));
            }
            qualified = base_type;
        }
        available
    }

    pub(crate) fn include_policy(&mut self, policy: ArithmeticDomain) {
        if !self.policies.contains(&policy) {
            self.policies.push(policy);
        }
    }

    pub(crate) fn include(
        &mut self,
        source: &SymbolResolvedTrees,
        program: &mut TypedTrees,
        carrier: TypeReferenceHandle,
        written: DomainUse<'_>,
    ) {
        for domain in written.candidates(source, program, carrier) {
            let Some(members) = written.members(source, program, &domain) else {
                continue;
            };
            for (mut symbol, indices) in members {
                let Ok(indices) =
                    super::canonical_domain_indices(program, symbol, carrier, indices.into())
                else {
                    continue;
                };
                let mut indices = indices.into_owned();
                while let Some(declaration) = program.domain_definition(symbol) {
                    let Some(parent) = refinement_parent(program, declaration) else {
                        self.push_domain(symbol, indices);
                        break;
                    };
                    self.push_domain(symbol, indices.clone());
                    let parent_symbol = parent.domain_symbol;
                    let mut arguments = program
                        .type_reference_table
                        .type_reference_handles(parent.domain_arguments)
                        .to_vec();
                    let declaration_clone = declaration.clone();
                    if let Ok(Some(implicit)) =
                        crate::source_state::domain::extract_carrier_argument(
                            program,
                            &declaration_clone,
                            carrier,
                        )
                    {
                        indices.insert(0, implicit);
                    }
                    if !substitute_indices(program, symbol, &indices, &mut arguments) {
                        break;
                    }
                    symbol = parent_symbol;
                    indices = arguments;
                }
            }
        }
    }

    pub(crate) fn retain_possible(
        &self,
        source: &SymbolResolvedTrees,
        program: &mut TypedTrees,
        carrier: TypeReferenceHandle,
        candidates: &mut Vec<DomainDefinition>,
        indices: &[TypeReferenceHandle],
    ) {
        candidates.retain(|candidate| {
            let Ok(indices) =
                super::canonical_domain_indices(program, candidate.symbol, carrier, indices.into())
            else {
                return false;
            };
            if !matches!(
                program
                    .type_reference_table
                    .type_reference(candidate.target_type),
                TypeReferenceNode::Constrained { .. }
            ) {
                return true;
            }
            let substitutions = index_parameters(program, candidate)
                .iter()
                .zip(indices.iter())
                .map(|(binder, index)| (binder.symbol, IndexIdentityArgument::TypeArgument(*index)))
                .collect::<Vec<_>>();
            let plain = program
                .type_reference_table
                .unconstrained_type_reference(candidate.target_type);
            let mut target = candidate.target_type;
            while let TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = program.type_reference_table.type_reference(target)
            {
                for node in program.type_reference_table.constraints(*constraints) {
                    if let TypeConstraintNode::ArithmeticDomain(policy) = node
                        && !self.policies.contains(policy)
                    {
                        return false;
                    }
                    if let TypeConstraintNode::Domain(domain) = node {
                        let required = DomainUse::from(domain);
                        let declarations = required.candidates(source, program, plain);
                        if !declarations.is_empty()
                            && !declarations.iter().any(|domain| {
                                required
                                    .members(source, program, domain)
                                    .is_none_or(|members| {
                                        members.iter().all(|(symbol, arguments)| {
                                            self.contains(
                                                program,
                                                *symbol,
                                                arguments,
                                                &substitutions,
                                            )
                                        })
                                    })
                            })
                        {
                            return false;
                        }
                    }
                }
                target = *base_type;
            }
            true
        });
    }

    fn contains(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        arguments: &[TypeReferenceHandle],
        substitutions: &[(SymbolHandle, IndexIdentityArgument<'_>)],
    ) -> bool {
        if !self.any_domain_for_symbol(symbol, |_| true) {
            return false;
        }
        let Some(declaration) = program.domain_definition(symbol) else {
            return false;
        };
        let parameters = index_parameters(program, declaration);
        if parameters.is_empty()
            && arguments.is_empty()
            && self.any_domain_for_symbol(symbol, <[TypeReferenceHandle]>::is_empty)
        {
            return true;
        }
        let expected = indexed_domain_instance_name_with_substitutions(
            program,
            declaration,
            parameters,
            arguments,
            substitutions,
        );
        self.any_domain_for_symbol(symbol, |indices| {
            let supplied = indexed_domain_instance_name_with_substitutions(
                program,
                declaration,
                parameters,
                indices,
                &[],
            );
            match (&expected, supplied) {
                (Ok(expected), Ok(supplied)) => expected == &supplied,
                _ => true,
            }
        })
    }
}

/// The parent names its indices in the child's telescope. Project those
/// operands at the child's application before looking up the parent.
pub(crate) fn substitute_indices(
    program: &mut TypedTrees,
    child: SymbolHandle,
    bindings: &[TypeReferenceHandle],
    arguments: &mut [TypeReferenceHandle],
) -> bool {
    let Some(declaration) = program.domain_definition(child) else {
        return false;
    };
    let parameters = program.domain_type_parameters(declaration);
    if parameters.len() != bindings.len() {
        return false;
    }
    if arguments.is_empty() {
        return true;
    }
    let mut application = CallableApplication::for_type_parameters(
        child,
        parameters.iter().zip(bindings.iter().copied()),
        None,
    );
    for argument in arguments {
        let Ok(applied) = application.type_reference(program, *argument) else {
            return false;
        };
        *argument = applied;
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn carrier_qualifications_indexes_multiple_entries_per_symbol_past_inline_threshold() {
        let mut qual = CarrierQualifications::default();
        for ordinal in 0..40u32 {
            let symbol = SymbolHandle::from_parts(ordinal / 2, 1);
            let arg = TypeReferenceHandle::from_parts(ordinal, 1);
            qual.push_domain(symbol, vec![arg]);
        }
        assert!(!qual.domain_slots.is_empty());
        for ordinal in 0..40u32 {
            let symbol = SymbolHandle::from_parts(ordinal / 2, 1);
            let expected = TypeReferenceHandle::from_parts(ordinal, 1);
            assert!(qual.any_domain_for_symbol(symbol, |indices| indices == [expected]));
        }
        let absent = SymbolHandle::from_parts(99, 1);
        assert!(!qual.any_domain_for_symbol(absent, |_| true));
    }
}
