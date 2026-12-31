// Evaluates observed scalar and byte-sequence predicates to close payload
// domain memberships, and lazily expands terminal SSA scalar expressions.

use super::PayloadMembershipContract;
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
use semantic_vocabulary::ValueId;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralPlaceKind,
};
use std::borrow::{Borrow, Cow};
use terminal_psi::StructuralDomainDeclaration;
#[cfg(test)]
use terminal_psi::StructuralTypeDeclaration;
use terminal_psi::types::descriptor_locations::canonical_path;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadScalarObservation {
    pub path: Vec<DescriptorPathSegment>, // Relative to the contract's carrier root.
    pub value: Option<ScalarTerm>, // Known scalar term at `path`, cleared on conflicting joins.
    pub entry: Option<PayloadEntryScalarIdentity>, // Entry storage identity if `path` still holds an unmodified entry scalar.
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadEntryScalarIdentity {
    pub root: semantic_vocabulary::PlaceId, // Entry place whose initial value this observation tracks.
    pub path: Vec<DescriptorPathSegment>,   // Projection within `root` at machine entry.
    pub scalar_type: ScalarType,            // Declared scalar type at `root` + `path`.
}

impl PayloadScalarObservation {
    pub(crate) fn intersect(retained: &mut Vec<Self>, incoming: &[Self]) -> bool {
        if retained.is_empty() {
            return false;
        }
        if incoming.is_empty() {
            retained.clear();
            return true;
        }
        let mut changed = false;
        retained.retain_mut(|observation| {
            let mut rows = incoming.iter().filter(|row| row.path == observation.path);
            let Some(row) = rows.next() else {
                changed = true;
                return false;
            };
            if rows.next().is_some() {
                changed = true;
                return false;
            }
            if observation.value != row.value && observation.value.take().is_some() {
                changed = true;
            }
            if observation.entry != row.entry && observation.entry.take().is_some() {
                changed = true;
            }
            observation.value.is_some() || observation.entry.is_some()
        });
        changed
    }
}

#[cfg(test)]
#[test]
fn storage_presentations_and_selectors_do_not_become_static_proof_paths() {
    let field = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
    assert_eq!(
        canonical_path(&[DescriptorPathSegment::Field(field)]),
        Some(vec![CanonicalStructuralPathSegment::Field(field)])
    );
    for segment in [
        DescriptorPathSegment::RepresentationView {
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            stored_scalar: None,
        },
        DescriptorPathSegment::RuntimeIndex {
            selector: semantic_vocabulary::ValueId::new(1).unwrap(),
        },
        DescriptorPathSegment::Extent,
    ] {
        assert_eq!(
            canonical_path(&[DescriptorPathSegment::Field(field), segment]),
            None
        );
    }
}

pub(crate) fn observation_type_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    carrier: semantic_vocabulary::StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<ScalarType> {
    let path = types.descriptor_path(carrier, path)?;
    crate::primitive_read_projection_type(types, carrier, &path)
}

pub(crate) fn closable_domains_index(
    domains: &[StructuralDomainDeclaration],
) -> Box<[(semantic_vocabulary::StructuralTypeId, usize)]> {
    let mut entries: Vec<(semantic_vocabulary::StructuralTypeId, usize)> = domains
        .iter()
        .enumerate()
        .filter(|(_, domain)| {
            domain.content_projection.is_none()
                && domain.establishment_routes.is_none()
                && domain.predicate.is_some()
                && domain.required_memberships.is_some()
        })
        .map(|(index, domain)| (domain.carrier, index))
        .collect();
    if entries.len() > 1 && !entries.is_sorted() {
        entries.sort_unstable();
    }
    entries.into_boxed_slice()
}

pub(crate) fn closure_may_change_with_domain_index(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(semantic_vocabulary::StructuralTypeId, usize)],
    contract: &PayloadMembershipContract,
) -> bool {
    if contract
        .qualifications
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
    {
        return true;
    }
    if closable_domains.is_empty() {
        return false;
    }
    let start = closable_domains.partition_point(|&(carrier, _)| carrier < contract.carrier);
    for &(carrier, domain_slot) in &closable_domains[start..] {
        if carrier != contract.carrier {
            break;
        }
        let domain = &domains[domain_slot];
        if !contract.qualifications.contains(&domain.id)
            && introduction_predicate_with_domain_index(
                type_index,
                domains,
                domain_index,
                domain,
                &contract.qualifications,
            )
            .is_some()
        {
            return true;
        }
    }
    false
}

#[inline]
fn sort_dedup_qualifications(qualifications: &mut Vec<semantic_vocabulary::StructuralDomainId>) {
    if qualifications.len() > 1 && !qualifications.windows(2).all(|pair| pair[0] < pair[1]) {
        if !qualifications.is_sorted() {
            qualifications.sort_unstable();
        }
        qualifications.dedup();
    }
}

#[cfg(test)]
pub(crate) fn close(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    contract: &mut PayloadMembershipContract,
) {
    close_with_shared_requirements::<Proposition>(types, domains, contract, &[], None);
}

#[cfg(test)]
pub(crate) fn closure_may_change(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    contract: &PayloadMembershipContract,
) -> bool {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let closable_domains = closable_domains_index(domains);
    closure_may_change_with_domain_index(&type_index, domains, None, &closable_domains, contract)
}

#[cfg(test)]
pub(crate) fn close_with_shared_requirements<Shared: Borrow<Proposition>>(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    contract: &mut PayloadMembershipContract,
    shared: &[Shared],
    edge_predicate: Option<&Proposition>,
) {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    let closable_domains = closable_domains_index(domains);
    close_with_shared_requirements_with_domain_index(
        &type_index,
        domains,
        None,
        &closable_domains,
        contract,
        shared,
        edge_predicate,
    );
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn close_with_shared_requirements_with_domain_index<Shared: Borrow<Proposition>>(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(semantic_vocabulary::StructuralTypeId, usize)],
    contract: &mut PayloadMembershipContract,
    shared: &[Shared],
    edge_predicate: Option<&Proposition>,
) {
    if closable_domains.is_empty() {
        sort_dedup_qualifications(&mut contract.qualifications);
        return;
    }
    let mut requirements = None;
    let empty_context = contract.qualifications.is_empty()
        && contract.scalar_observations.is_empty()
        && contract.scalar_requirements.is_empty()
        && shared.is_empty()
        && edge_predicate.is_none();
    let start = closable_domains.partition_point(|&(carrier, _)| carrier < contract.carrier);
    for (offset, &(carrier, domain_slot)) in closable_domains[start..].iter().enumerate() {
        if carrier != contract.carrier {
            break;
        }
        let domain = &domains[domain_slot];
        if contract.qualifications.contains(&domain.id) {
            continue;
        }
        if empty_context
            && let Some(index) = domain_index
            && let Some(cell) = index.closable_empty_cell(start + offset)
        {
            let holds = *cell.get_or_init(|| {
                let Some(predicate) = introduction_predicate_with_domain_index(
                    type_index,
                    domains,
                    Some(index),
                    domain,
                    &[],
                ) else {
                    return false;
                };
                if predicate.proposition == Proposition::Truth {
                    return true;
                }
                let mut value_types = Vec::new();
                collect_proposition_types(&predicate.proposition, &mut value_types);
                let Ok(context) = PropositionContext::from_value_types_and_places(
                    value_types,
                    [(
                        predicate.subject,
                        StructuralPlaceKind::Parameter { position: 0 },
                    )],
                ) else {
                    return false;
                };
                let checked = proof_admission::check_predicate_denotations_with_value_equalities(
                    &context,
                    &predicate.proposition,
                    &[],
                    &[],
                );
                checked.is_ok_and(|checked| {
                    super::payload_entry::prove(&context, checked.goal(), checked.requirements(), 0)
                        .is_some_and(|proof| checked.check_proof_evidence(&context, &proof).is_ok())
                })
            });
            if holds {
                contract.qualifications.push(domain.id);
            }
            continue;
        }
        let Some(predicate) = introduction_predicate_with_domain_index(
            type_index,
            domains,
            domain_index,
            domain,
            &contract.qualifications,
        ) else {
            continue;
        };
        let requirements = requirements.get_or_insert_with(|| {
            if shared.is_empty() && edge_predicate.is_none() {
                Cow::Borrowed(contract.scalar_requirements.as_slice())
            } else {
                let mut premises = contract.scalar_requirements.clone();
                super::payload_history::extend_canonical_premises(&mut premises, shared);
                if let Some(predicate) = edge_predicate
                    && !premises.contains(predicate)
                {
                    premises.push(predicate.clone());
                }
                Cow::Owned(premises)
            }
        });
        let mut value_types = Vec::new();
        for observation in &contract.scalar_observations {
            if let Some(value) = &observation.value {
                collect_value_types(value, &mut value_types);
            }
        }
        for premise in requirements.iter() {
            collect_proposition_types(premise, &mut value_types);
        }
        let Ok(context) = PropositionContext::from_value_types_and_places(
            value_types,
            [(
                predicate.subject,
                StructuralPlaceKind::Parameter { position: 0 },
            )],
        ) else {
            continue;
        };
        let mut equations = requirements.to_vec();
        for observation in &contract.scalar_observations {
            let Some(value) = &observation.value else {
                continue;
            };
            let Some(path) = canonical_path(&observation.path) else {
                continue;
            };
            let scalar_type = value.scalar_type();
            if observation_type_indexed(type_index, contract.carrier, &observation.path)
                != Some(scalar_type)
            {
                continue;
            }
            let observed = match scalar_type {
                ScalarType::Integer(integer) => {
                    ScalarTerm::integer_field_path(predicate.subject, path, integer)
                }
                ScalarType::BooleanBits(width) => {
                    ScalarTerm::boolean_field_path(predicate.subject, path, width)
                }
                ScalarType::UnsizedBoolean | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => {
                    continue;
                }
            };
            equations.push(Proposition::Equal(observed, value.clone()));
        }
        predicate.proposition.visit_scalar_terms(|term| {
            if let Some(value) =
                observed_byte_predicate_indexed(type_index, contract, predicate.subject, term)
            {
                equations.push(Proposition::Equal(term.clone(), ScalarTerm::Boolean(value)));
            }
        });
        let checked = proof_admission::check_predicate_denotations_with_value_equalities(
            &context,
            &predicate.proposition,
            requirements,
            &equations,
        );
        if checked.is_ok_and(|checked| {
            super::payload_entry::prove(&context, checked.goal(), checked.requirements(), 0)
                .is_some_and(|proof| checked.check_proof_evidence(&context, &proof).is_ok())
        }) {
            contract.qualifications.push(domain.id);
        }
    }
    sort_dedup_qualifications(&mut contract.qualifications);
}

fn collect_value_types(term: &ScalarTerm, output: &mut Vec<(ValueId, ScalarType)>) {
    term.visit_terms(|term| {
        if let ScalarTerm::Value { id, scalar_type } = term {
            output.push((*id, *scalar_type));
        }
    });
}

fn collect_proposition_types(proposition: &Proposition, output: &mut Vec<(ValueId, ScalarType)>) {
    proposition.visit_scalar_terms(|term| {
        if let ScalarTerm::Value { id, scalar_type } = term {
            output.push((*id, *scalar_type));
        }
    });
}

#[cfg(test)]
fn observed_byte_predicate(
    types: &[StructuralTypeDeclaration],
    contract: &PayloadMembershipContract,
    subject: semantic_vocabulary::PlaceId,
    term: &ScalarTerm,
) -> Option<bool> {
    let type_index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
    observed_byte_predicate_indexed(&type_index, contract, subject, term)
}

fn observed_byte_predicate_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    contract: &PayloadMembershipContract,
    subject: semantic_vocabulary::PlaceId,
    term: &ScalarTerm,
) -> Option<bool> {
    let ScalarTerm::ByteSequencePredicate {
        predicate,
        root,
        path,
    } = term
    else {
        return None;
    };
    if *root != subject {
        return None;
    }
    let selected = crate::canonical_structural_path_tip(types, contract.carrier, path)?;
    let terminal_psi::StructuralTypeShape::FixedArray {
        length: terminal_psi::ArrayExtent::Literal(length),
        ..
    } = selected.shape
    else {
        return None;
    };
    if !crate::byte_predicate_carrier(types, selected.id)
        || length > contract.scalar_observations.len() as u64
    {
        return None;
    }
    let mut bytes = Vec::with_capacity(length as usize);
    for index in 0..length {
        let mut element_path = path.clone();
        element_path.push(CanonicalStructuralPathSegment::FixedIndex(index));
        let mut matching = contract.scalar_observations.iter().filter(|observation| {
            canonical_path(&observation.path).as_ref() == Some(&element_path)
        });
        let observation = matching.next()?;
        let observed = observation.value.as_ref()?;
        if matching.next().is_some()
            || observation_type_indexed(types, contract.carrier, &observation.path)
                != Some(observed.scalar_type())
        {
            return None;
        }
        let ScalarTerm::Integer { value, .. } = observed else {
            return None;
        };
        let byte = match value {
            semantic_vocabulary::IntegerValue::Unsigned(value) => u8::try_from(*value).ok()?,
            semantic_vocabulary::IntegerValue::Signed(value) => u8::try_from(*value).ok()?,
        };
        bytes.push(byte);
    }
    Some(predicate.holds_for(&bytes))
}

pub(crate) fn terminal_scalar_literal(
    index: &crate::MachineScalarIndex<'_>,
    value: ValueId,
) -> Option<ScalarTerm> {
    use terminal_psi::OperationKind;
    if let Some(literal) = index
        .definitions(value)
        .find_map(|operation| match operation.kind {
            OperationKind::BooleanConstant { value } => Some(ScalarTerm::Boolean(value)),
            _ => None,
        })
    {
        return Some(literal);
    }
    let (scalar_type, literal) = index.constant_value(value)?;
    let ScalarType::Integer(integer) = scalar_type else {
        return None;
    };
    Some(ScalarTerm::Integer {
        scalar_type: integer,
        value: literal,
    })
}

pub fn scalar_payload_expression(
    value: ValueId,
    origin: &impl Fn(ValueId) -> Option<(ScalarType, Option<ScalarTerm>)>,
) -> Option<ScalarTerm> {
    fn expand(
        term: &mut ScalarTerm,
        origin: &impl Fn(ValueId) -> Option<(ScalarType, Option<ScalarTerm>)>,
        remaining: &mut usize,
        depth: usize,
    ) -> Option<()> {
        if depth > crate::substitution::SCALAR_EXPRESSION_DEPTH {
            return None;
        }
        *remaining = remaining.checked_sub(1)?;
        if let ScalarTerm::Value { id, scalar_type } = term {
            let (actual, denotation) = origin(*id)?;
            if actual != *scalar_type {
                return None;
            }
            if let Some(denotation) = denotation {
                *term = denotation;
                return expand(term, origin, remaining, depth + 1);
            }
            return Some(());
        }
        term.try_visit_operands_mut(|operand| {
            expand(operand, origin, remaining, depth + 1).ok_or(())
        })
        .ok()
    }
    // Terminal and abstract operations both expand to byte-sized truth terms.
    // Retain the typed value when substituting a term would erase its width.
    let typed_origin = |id| {
        let (carrier, denotation) = origin(id)?;
        let denotation =
            denotation.filter(|term| !carrier.is_boolean() || term.scalar_type() == carrier);
        Some((carrier, denotation))
    };
    let (scalar_type, denotation) = typed_origin(value)?;
    let mut remaining = crate::substitution::SCALAR_EXPRESSION_NODES;
    let term = if let Some(denotation) = denotation {
        remaining = remaining.checked_sub(1)?;
        let mut term = denotation;
        expand(&mut term, &typed_origin, &mut remaining, 1)?;
        term
    } else {
        ScalarTerm::value(value, scalar_type)
    };
    Some(term)
}

const STEP_UNCOMPUTED: u32 = u32::MAX;
const STEP_OPAQUE: u32 = u32::MAX - 1;
const STEP_INLINE_LIMIT: usize = 8;

/// Compact per-machine storage for single-step scalar denotations. Keeps up to
/// 8 queried slots inline with zero allocation, and promotes to a 4-byte-per-ID
/// dense index table referencing a packed `Vec<ScalarTerm>` for larger machines.
struct StepDenotations {
    slots: Vec<u32>, // Empty while inline; once promoted, indexed by `type_slot` and holds `terms` index or STEP_* sentinel.
    small: [(u32, u32); STEP_INLINE_LIMIT], // `(slot, tag)` pairs used before promoting to `slots`.
    small_len: u8,   // Active prefix of `small`; reset to 0 after promotion.
    terms: Vec<ScalarTerm>, // Append-only pool of non-opaque step denotations referenced by tag.
}

impl StepDenotations {
    fn new() -> Self {
        Self {
            slots: Vec::new(),
            small: [(0, STEP_UNCOMPUTED); STEP_INLINE_LIMIT],
            small_len: 0,
            terms: Vec::new(),
        }
    }

    fn tag_at(&self, slot: usize) -> u32 {
        if !self.slots.is_empty() {
            return self.slots.get(slot).copied().unwrap_or(STEP_UNCOMPUTED);
        }
        let Ok(slot) = u32::try_from(slot) else {
            return STEP_UNCOMPUTED;
        };
        for &(entry_slot, tag) in &self.small[..self.small_len as usize] {
            if entry_slot == slot {
                return tag;
            }
        }
        STEP_UNCOMPUTED
    }

    fn get(&self, slot: usize) -> Option<Option<&ScalarTerm>> {
        match self.tag_at(slot) {
            STEP_UNCOMPUTED => None,
            STEP_OPAQUE => Some(None),
            term_index => Some(self.terms.get(term_index as usize)),
        }
    }

    fn is_opaque(&self, slot: usize) -> bool {
        self.tag_at(slot) == STEP_OPAQUE
    }

    fn insert(&mut self, slot: usize, total_slots: usize, denotation: Option<ScalarTerm>) {
        let tag = match denotation {
            Some(term) => {
                let term_index = u32::try_from(self.terms.len()).unwrap_or(STEP_OPAQUE);
                if term_index >= STEP_OPAQUE {
                    return;
                }
                self.terms.push(term);
                term_index
            }
            None => STEP_OPAQUE,
        };
        if !self.slots.is_empty() {
            self.slots[slot] = tag;
            return;
        }
        if let Ok(slot_u32) = u32::try_from(slot) {
            let len = self.small_len as usize;
            for entry in &mut self.small[..len] {
                if entry.0 == slot_u32 {
                    entry.1 = tag;
                    return;
                }
            }
            if len < STEP_INLINE_LIMIT {
                self.small[len] = (slot_u32, tag);
                self.small_len += 1;
                return;
            }
        }
        self.slots.resize(total_slots, STEP_UNCOMPUTED);
        for &(entry_slot, entry_tag) in &self.small[..self.small_len as usize] {
            self.slots[entry_slot as usize] = entry_tag;
        }
        self.small_len = 0;
        self.slots[slot] = tag;
    }
}

pub struct TerminalScalarExpressions<'machine> {
    index: crate::MachineScalarIndex<'machine>,
    types: super::FlatIdMap<ValueId, ScalarType>, // Sorted by `ValueId`; its index is the `slot` key for `step_denotations`.
    step_denotations: std::cell::RefCell<StepDenotations>, // Memoized single-step denotations; `RefCell` lets `&self` callers expand on demand.
}

impl<'machine> TerminalScalarExpressions<'machine> {
    pub fn new(machine: &'machine terminal_psi::TerminalMachine) -> Self {
        let (index, types) = crate::MachineScalarIndex::new_with_types(machine);
        Self {
            index,
            types,
            step_denotations: std::cell::RefCell::new(StepDenotations::new()),
        }
    }

    pub fn scalar_types(&self) -> impl Iterator<Item = (ValueId, ScalarType)> + '_ {
        self.types
            .iter()
            .map(|(&value, &scalar_type)| (value, scalar_type))
    }

    // Probe the direct offset from the smallest ValueId first so dense
    // machine-local IDs resolve in O(1) without a binary search.
    fn type_slot(&self, value: ValueId) -> Option<usize> {
        let rows = self.types.as_slice();
        let first = rows.first()?;
        if value < first.0 {
            return None;
        }
        let last_index = rows.len() - 1;
        if value > rows[last_index].0 {
            return None;
        }
        if let Some(offset) = value.get().checked_sub(first.0.get())
            && let Ok(offset) = usize::try_from(offset)
            && let Some(&(candidate, _)) = rows.get(offset)
            && candidate == value
        {
            return Some(offset);
        }
        rows.binary_search_by_key(&value, |(id, _)| *id).ok()
    }

    pub fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        let slot = self.type_slot(value)?;
        Some(self.types.as_slice()[slot].1)
    }

    fn known_non_constant(&self, value: ValueId) -> bool {
        if let Some(slot) = self.type_slot(value)
            && matches!(self.types.as_slice()[slot].1, ScalarType::Integer(_))
            && self.step_denotations.borrow().is_opaque(slot)
        {
            return true;
        }
        self.index.has_no_definition(value) && self.index.block_parameter(value).is_none()
    }

    fn step_denotation_at(
        &self,
        slot: usize,
        value: semantic_vocabulary::ValueId,
        scalar_type: ScalarType,
    ) -> Option<ScalarTerm> {
        if let Some(existing) = self.step_denotations.borrow().get(slot) {
            return existing.cloned();
        }
        let mut defs = self.index.definitions(value);
        let denotation = match defs.next() {
            None => {
                if matches!(scalar_type, ScalarType::Integer(_))
                    && self.index.block_parameter(value).is_some()
                    && let Some((ScalarType::Integer(integer), literal)) =
                        self.index.constant_value(value)
                {
                    Some(ScalarTerm::Integer {
                        scalar_type: integer,
                        value: literal,
                    })
                } else {
                    None
                }
            }
            Some(operation) if defs.next().is_none() => match operation.kind {
                terminal_psi::OperationKind::BooleanConstant { value: literal } => {
                    Some(ScalarTerm::Boolean(literal))
                }
                terminal_psi::OperationKind::IntegerConstant { value: literal } => {
                    if let Some(result) = operation.result.scalar_ref()
                        && result.id == value
                        && let ScalarType::Integer(integer) = result.scalar_type
                        && integer.admits(literal)
                    {
                        Some(ScalarTerm::Integer {
                            scalar_type: integer,
                            value: literal,
                        })
                    } else {
                        None
                    }
                }
                terminal_psi::OperationKind::TrappingInteger { .. } => {
                    if matches!(scalar_type, ScalarType::Integer(_))
                        && let Some((ScalarType::Integer(integer), literal)) =
                            self.index.constant_value(value)
                    {
                        Some(ScalarTerm::Integer {
                            scalar_type: integer,
                            value: literal,
                        })
                    } else {
                        None
                    }
                }
                _ => {
                    let leaf = crate::scalars::scalar_leaf_semantics::goal_free_scalar_leaf_denotation(
                        operation,
                        &self.types,
                    )
                    .ok()
                    .flatten()
                    .or_else(|| {
                        crate::scalars::proof_bearing_scalar::proof_bearing_scalar_leaf_denotation(
                            operation,
                            &self.types,
                        )
                        .ok()
                        .flatten()
                    });
                    if let Some(denotation) = leaf {
                        if matches!(scalar_type, ScalarType::Integer(_))
                            && denotation.visit_value_ids(|dep| !self.known_non_constant(dep))
                            && let Some((ScalarType::Integer(integer), literal)) =
                                self.index.constant_value(value)
                        {
                            Some(ScalarTerm::Integer {
                                scalar_type: integer,
                                value: literal,
                            })
                        } else {
                            Some(denotation)
                        }
                    } else {
                        None
                    }
                }
            },
            Some(first_op) => {
                if let Some(literal) = terminal_scalar_literal(&self.index, value) {
                    Some(literal)
                } else {
                    crate::scalars::scalar_leaf_semantics::goal_free_scalar_leaf_denotation(
                        first_op,
                        &self.types,
                    )
                    .ok()
                    .flatten()
                    .or_else(|| {
                        crate::scalars::proof_bearing_scalar::proof_bearing_scalar_leaf_denotation(
                            first_op,
                            &self.types,
                        )
                        .ok()
                        .flatten()
                    })
                }
            }
        };
        self.step_denotations
            .borrow_mut()
            .insert(slot, self.types.len(), denotation.clone());
        denotation
    }

    /// Expand a scalar through its checked defining operations, retaining opaque SSA leaves.
    pub fn expression(&self, value: semantic_vocabulary::ValueId) -> Option<ScalarTerm> {
        let slot = self.type_slot(value)?;
        let scalar_type = self.types.as_slice()[slot].1;
        Some(
            scalar_payload_expression(value, &|value| {
                let slot = self.type_slot(value)?;
                let scalar_type = self.types.as_slice()[slot].1;
                Some((
                    scalar_type,
                    self.step_denotation_at(slot, value, scalar_type),
                ))
            })
            .unwrap_or_else(|| ScalarTerm::value(value, scalar_type)),
        )
    }
}

pub(crate) fn terminal_scalar_snapshots(
    machine: &terminal_psi::TerminalMachine,
    values: &[ValueId],
) -> Vec<(ValueId, ScalarTerm)> {
    let expressions = TerminalScalarExpressions::new(machine);
    values
        .iter()
        .filter_map(|value| {
            expressions
                .expression(*value)
                .map(|expression| (*value, expression))
        })
        .collect()
}

pub(crate) fn introduction_predicate_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[StructuralDomainDeclaration],
    domain: &StructuralDomainDeclaration,
    supplied: &[semantic_vocabulary::StructuralDomainId],
) -> Option<terminal_psi::StructuralDomainPredicate> {
    introduction_predicate_with_domain_index(types, domains, None, domain, supplied)
}

pub(crate) fn introduction_predicate_with_domain_index(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    domain: &StructuralDomainDeclaration,
    supplied: &[semantic_vocabulary::StructuralDomainId],
) -> Option<terminal_psi::StructuralDomainPredicate> {
    let subject = domain.predicate.as_ref()?.subject;
    let replacement = (subject, Vec::new());
    let mut clauses = Vec::new();
    let mut indexed_missing = Vec::new();
    let missing_rows: &[&StructuralDomainDeclaration] = match domain_index {
        Some(index) => {
            index.missing_membership_requirements_indexed(
                domain,
                supplied,
                &mut indexed_missing,
            )?;
            &indexed_missing
        }
        None => {
            indexed_missing = domain.missing_membership_requirements(domains, supplied)?;
            &indexed_missing
        }
    };
    for &missing in missing_rows {
        if missing.content_projection.is_some() || missing.establishment_routes.is_some() {
            return None;
        }
        let predicate = missing.predicate.as_ref()?;
        if !crate::domain_predicate_is_closed(types, missing.carrier, predicate) {
            return None;
        }
        let proposition = if predicate.subject == subject {
            predicate.proposition.clone()
        } else {
            crate::substitution::substitute_proposition_structural_places_with(
                &predicate.proposition,
                &|id| (id == predicate.subject).then_some(&replacement),
            )
            .ok()?
        };
        if proposition != Proposition::Truth {
            clauses.push(proposition);
        }
    }
    if clauses.len() > 1 && !clauses.windows(2).all(|pair| pair[0] < pair[1]) {
        if !clauses.is_sorted() {
            clauses.sort_unstable();
        }
        clauses.dedup();
    }
    let proposition = match clauses.len() {
        0 => Proposition::Truth,
        1 => clauses.pop()?,
        _ => Proposition::Conjunction(clauses),
    };
    Some(terminal_psi::StructuralDomainPredicate {
        subject,
        proposition,
    })
}

#[cfg(test)]
#[path = "tests/predicates.rs"]
mod tests;
