use super::PayloadMembershipContract;
use crate::descriptors::descriptor_lifetimes::DescriptorPathSegment;
use semantic_vocabulary::ValueId;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, Proposition, PropositionContext, ScalarTerm, ScalarType,
    StructuralPlaceKind,
};
use std::borrow::{Borrow, Cow};
use terminal_psi::types::descriptor_locations::canonical_path;
use terminal_psi::{StructuralDomainDeclaration, StructuralTypeDeclaration};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadScalarObservation {
    pub path: Vec<DescriptorPathSegment>,
    pub value: Option<ScalarTerm>,
    pub entry: Option<PayloadEntryScalarIdentity>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PayloadEntryScalarIdentity {
    pub root: semantic_vocabulary::PlaceId,
    pub path: Vec<DescriptorPathSegment>,
    pub scalar_type: ScalarType,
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

pub(crate) fn observation_type(
    types: &[StructuralTypeDeclaration],
    carrier: semantic_vocabulary::StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<ScalarType> {
    let path = crate::descriptors::descriptor_lifetimes::descriptor_path(types, carrier, path)?;
    crate::primitive_read_projection_type(types.iter(), carrier, &path)
}

pub(crate) fn observation_type_indexed(
    types: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    carrier: semantic_vocabulary::StructuralTypeId,
    path: &[DescriptorPathSegment],
) -> Option<ScalarType> {
    let path = types.descriptor_path(carrier, path)?;
    crate::primitive_read_projection_type(types, carrier, &path)
}

pub(crate) fn close(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    contract: &mut PayloadMembershipContract,
) {
    close_with_shared_requirements::<Proposition>(types, domains, contract, &[], None);
}

pub(crate) fn closure_may_change(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    contract: &PayloadMembershipContract,
) -> bool {
    contract
        .qualifications
        .windows(2)
        .any(|pair| pair[0] >= pair[1])
        || domains.iter().any(|domain| {
            domain.carrier == contract.carrier
                && domain.content_projection.is_none()
                && domain.establishment_routes.is_none()
                && !contract.qualifications.contains(&domain.id)
                && introduction_predicate(types, domains, domain, &contract.qualifications)
                    .is_some()
        })
}

pub(crate) fn close_with_shared_requirements<Shared: Borrow<Proposition>>(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    contract: &mut PayloadMembershipContract,
    shared: &[Shared],
    edge_predicate: Option<&Proposition>,
) {
    let mut requirements = None;
    let mut type_index = None;
    for domain in domains {
        if domain.carrier != contract.carrier
            || domain.content_projection.is_some()
            || domain.establishment_routes.is_some()
            || contract.qualifications.contains(&domain.id)
        {
            continue;
        }
        let Some(predicate) =
            introduction_predicate(types, domains, domain, &contract.qualifications)
        else {
            continue;
        };
        let type_index = type_index.get_or_insert_with(|| {
            crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types)
        });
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
                ScalarType::Boolean => ScalarTerm::boolean_field_path(predicate.subject, path),
                ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => continue,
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
    if contract.qualifications.len() > 1
        && !contract
            .qualifications
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !contract.qualifications.is_sorted() {
            contract.qualifications.sort_unstable();
        }
        contract.qualifications.dedup();
    }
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
        for operand in term.operands_mut() {
            expand(operand, origin, remaining, depth + 1)?;
        }
        Some(())
    }
    let (scalar_type, denotation) = origin(value)?;
    let mut remaining = crate::substitution::SCALAR_EXPRESSION_NODES;
    let term = if let Some(denotation) = denotation {
        remaining = remaining.checked_sub(1)?;
        let mut term = denotation;
        expand(&mut term, origin, &mut remaining, 1)?;
        term
    } else {
        ScalarTerm::value(value, scalar_type)
    };
    Some(term)
}

pub struct TerminalScalarExpressions<'machine> {
    index: crate::MachineScalarIndex<'machine>,
    types: super::FlatIdMap<ValueId, ScalarType>,
    step_denotations: std::cell::RefCell<super::FlatIdMap<ValueId, Option<ScalarTerm>>>,
}

impl<'machine> TerminalScalarExpressions<'machine> {
    pub fn new(machine: &'machine terminal_psi::TerminalMachine) -> Self {
        let types: super::FlatIdMap<_, _> = machine
            .parameters
            .iter()
            .chain(machine.blocks.iter().flat_map(|block| &block.parameters))
            .chain(
                machine
                    .operations()
                    .filter_map(|operation| operation.result.scalar_ref()),
            )
            .map(|value| (value.id, value.scalar_type))
            .collect();
        Self {
            index: crate::MachineScalarIndex::new(machine),
            types,
            step_denotations: std::cell::RefCell::new(super::FlatIdMap::new()),
        }
    }

    pub fn scalar_types(&self) -> impl Iterator<Item = (ValueId, ScalarType)> + '_ {
        self.types
            .iter()
            .map(|(&value, &scalar_type)| (value, scalar_type))
    }

    pub fn scalar_type(&self, value: ValueId) -> Option<ScalarType> {
        self.types.get(&value).copied()
    }

    pub fn unexpanded_operation(
        &self,
        operation: &terminal_psi::Operation,
    ) -> Result<Option<ScalarTerm>, String> {
        use terminal_psi::OperationKind;
        match operation.kind {
            OperationKind::IntegerConstant { value } => {
                let ScalarType::Integer(scalar_type) = operation.result.expect_scalar().scalar_type
                else {
                    return Err("integer literal has a noninteger scalar carrier".into());
                };
                return Ok(Some(ScalarTerm::Integer { scalar_type, value }));
            }
            OperationKind::BooleanConstant { value } => {
                return Ok(Some(ScalarTerm::Boolean(value)));
            }
            OperationKind::ReadScalarApplication { application } => {
                return Ok(Some(ScalarTerm::Application {
                    application,
                    scalar_type: operation.result.expect_scalar().scalar_type,
                }));
            }
            _ => {}
        }
        let equation = match crate::goal_free_scalar_leaf_semantics(operation, &self.types)
            .map_err(|reason| {
                format!("scalar operation has invalid canonical semantics: {reason:?}")
            })? {
            Some(semantics) => Some(semantics.result_equation().clone()),
            None => crate::proof_bearing_scalar_leaf_semantics(operation, &self.types)
                .map_err(|reason| {
                    format!("scalar operation has invalid checked semantics: {reason:?}")
                })?
                .map(|semantics| semantics.result_equation().clone()),
        };
        Ok(match equation {
            Some(mut eq) => {
                if let Proposition::Equal(_, right) = &mut eq {
                    Some(std::mem::replace(right, ScalarTerm::Boolean(false)))
                } else {
                    None
                }
            }
            _ => None,
        })
    }

    fn step_denotation(&self, value: semantic_vocabulary::ValueId) -> Option<ScalarTerm> {
        if let Some(existing) = self.step_denotations.borrow().get(&value) {
            return existing.clone();
        }
        let denotation = if let Some(literal) = terminal_scalar_literal(&self.index, value) {
            Some(literal)
        } else {
            self.index
                .definitions(value)
                .next()
                .and_then(|operation| {
                    crate::goal_free_scalar_leaf_semantics(operation, &self.types)
                        .ok()
                        .flatten()
                        .map(|semantics| semantics.result_equation().clone())
                        .or_else(|| {
                            crate::proof_bearing_scalar_leaf_semantics(operation, &self.types)
                                .ok()
                                .flatten()
                                .map(|semantics| semantics.result_equation().clone())
                        })
                })
                .and_then(|mut equation| match &mut equation {
                    Proposition::Equal(_, right) => {
                        Some(std::mem::replace(right, ScalarTerm::Boolean(false)))
                    }
                    _ => None,
                })
        };
        self.step_denotations
            .borrow_mut()
            .insert(value, denotation.clone());
        denotation
    }

    /// Expand a scalar through its checked defining operations, retaining opaque SSA leaves.
    pub fn expression(&self, value: semantic_vocabulary::ValueId) -> Option<ScalarTerm> {
        scalar_payload_expression(value, &|value| {
            let scalar_type = *self.types.get(&value)?;
            Some((scalar_type, self.step_denotation(value)))
        })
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

pub(crate) fn introduction_predicate(
    types: &[StructuralTypeDeclaration],
    domains: &[StructuralDomainDeclaration],
    domain: &StructuralDomainDeclaration,
    supplied: &[semantic_vocabulary::StructuralDomainId],
) -> Option<terminal_psi::StructuralDomainPredicate> {
    let subject = domain.predicate.as_ref()?.subject;
    let replacement = (subject, Vec::new());
    let mut clauses = Vec::new();
    for missing in domain.missing_membership_requirements(domains, supplied)? {
        if missing.content_projection.is_some() || missing.establishment_routes.is_some() {
            return None;
        }
        let predicate = missing.predicate.as_ref()?;
        if !crate::domain_predicate_is_closed(types.iter(), missing.carrier, predicate) {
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
