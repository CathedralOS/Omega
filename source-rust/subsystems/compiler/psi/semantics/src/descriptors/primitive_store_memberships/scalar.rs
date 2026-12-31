// Converts closed primitive-scalar structural domain predicates into
// `ScalarRefinement`s, intersects receiving restrictions, checks structural/scalar
// theory equivalence, and lifts scalar predicates onto primitive places.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{
    IntegerMathTerm, Proposition, ScalarRefinement, ScalarTerm, ScalarType, StructuralTypeId,
};
use terminal_psi::{
    StructuralDomainDeclaration, StructuralDomainPredicate, StructuralFieldType,
    StructuralTypeShape,
};

pub(crate) fn refinement<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    domain: &StructuralDomainDeclaration,
) -> Option<ScalarRefinement> {
    if domain.content_projection.is_some() {
        return None;
    }
    let carrier = primitive_carrier(types.clone(), domain.carrier)?;
    let predicate = domain.predicate.as_ref()?;
    if !crate::domain_predicate_is_closed(types, domain.carrier, predicate) {
        return None;
    }
    bind_subject(carrier, predicate)
}

pub(crate) fn primitive_carrier<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    carrier: StructuralTypeId,
) -> Option<ScalarType> {
    let declaration = types.unique(carrier)?;
    match declaration.shape {
        StructuralTypeShape::PrimitiveScalar(carrier) => Some(carrier),
        _ => None,
    }
}

// Rewrites references to `predicate.subject` into `ScalarRefinement::SUBJECT`,
// bounded to 4096 AST nodes so pathological predicates fail closed. Rejects
// `Entry`-versioned fields because a store restriction must constrain the
// current value being written.
fn bind_subject(
    carrier: ScalarType,
    predicate: &StructuralDomainPredicate,
) -> Option<ScalarRefinement> {
    enum Pending<'a> {
        Proposition(&'a mut Proposition),
        Scalar(&'a mut ScalarTerm),
        Math(&'a mut IntegerMathTerm),
    }
    let mut proposition = predicate.proposition.clone();
    let mut pending = vec![Pending::Proposition(&mut proposition)];
    let mut remaining = 4096usize;
    while let Some(node) = pending.pop() {
        remaining = remaining.checked_sub(1)?;
        match node {
            Pending::Proposition(proposition) => match proposition {
                Proposition::Truth | Proposition::Falsehood => {}
                semantic_vocabulary::scalar_comparison_operands!(left, right) => {
                    pending.push(Pending::Scalar(right));
                    pending.push(Pending::Scalar(left));
                }
                semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                    pending.push(Pending::Math(right));
                    pending.push(Pending::Math(left));
                }
                Proposition::Conjunction(children) | Proposition::Disjunction(children) => {
                    pending.extend(children.iter_mut().map(Pending::Proposition));
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(Pending::Proposition(conclusion));
                    pending.push(Pending::Proposition(premise));
                }
                _ => return None,
            },
            Pending::Math(term) => match term {
                IntegerMathTerm::Embed(term) => pending.push(Pending::Scalar(term)),
                IntegerMathTerm::MathValue { .. } => return None,
                term => pending.extend(term.operands_mut().into_iter().map(Pending::Math)),
            },
            Pending::Scalar(term) => {
                if term.field_version() == Some(semantic_vocabulary::ContentPlaceVersion::Entry) {
                    return None;
                }
                let observed = match term {
                    ScalarTerm::BooleanField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path,
                        width,
                    } => Some((*root, path.is_empty(), ScalarType::BooleanBits(*width))),
                    ScalarTerm::IntegerField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path,
                        scalar_type,
                    } => Some((*root, path.is_empty(), ScalarType::Integer(*scalar_type))),
                    ScalarTerm::IeeeFloatField {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path,
                        format,
                    } => Some((*root, path.is_empty(), ScalarType::IeeeFloat(*format))),
                    ScalarTerm::StructuralRead {
                        version: semantic_vocabulary::ContentPlaceVersion::Current,
                        root,
                        path,
                        scalar_type,
                    } => Some((*root, path.is_empty(), *scalar_type)),
                    _ => None,
                };
                if let Some((root, whole, actual)) = observed {
                    if root != predicate.subject || !whole || actual != carrier {
                        return None;
                    }
                    *term = ScalarTerm::value(ScalarRefinement::SUBJECT, carrier);
                } else {
                    pending.extend(term.operands_mut().into_iter().map(Pending::Scalar));
                }
            }
        }
    }
    ScalarRefinement::new(carrier, proposition).ok()
}

pub(crate) fn receive(
    receiving: Option<StructuralFieldType>,
    refinement: ScalarRefinement,
) -> Option<Option<StructuralFieldType>> {
    if refinement.predicate() == &Proposition::Truth {
        return Some(receiving);
    }
    if let Some(current) = receiving.as_ref() {
        let required = StructuralFieldType::RefinedScalar(std::sync::Arc::new(refinement.clone()));
        if crate::scalar_field_entails(current, &required) {
            return Some(receiving);
        }
    }
    let mut clauses = vec![refinement.predicate().clone()];
    if let Some(current) = receiving {
        if current.scalar_type() != Some(refinement.carrier()) {
            return None;
        }
        clauses.push(crate::scalar_field_requirement(
            &current,
            ScalarRefinement::SUBJECT,
        )?);
    }
    clauses.sort();
    clauses.dedup();
    let predicate = if clauses.len() == 1 {
        clauses.pop()?
    } else {
        Proposition::Conjunction(clauses)
    };
    Some(Some(StructuralFieldType::RefinedScalar(
        std::sync::Arc::new(ScalarRefinement::new(refinement.carrier(), predicate).ok()?),
    )))
}

pub(crate) fn required_domains<'domain>(
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    root: &'domain StructuralDomainDeclaration,
) -> Option<Vec<&'domain StructuralDomainDeclaration>> {
    if root.required_memberships.as_deref() == Some(&[]) {
        let domain = exactly_one(domains, |domain| {
            domain.carrier == root.carrier && domain.semantic_domain == root.semantic_domain
        })?;
        return Some(vec![domain]);
    }
    let mut pending = vec![(root.semantic_domain, false)];
    let mut active = Vec::new();
    let mut visited = Vec::new();
    let mut result = Vec::new();
    while let Some((semantic_domain, completed)) = pending.pop() {
        if completed {
            if active.pop() != Some(semantic_domain) {
                return None;
            }
            visited.push(semantic_domain);
            continue;
        }
        if active.contains(&semantic_domain) {
            return None;
        }
        if visited.contains(&semantic_domain) {
            continue;
        }
        let domain = exactly_one(domains.clone(), |domain| {
            domain.carrier == root.carrier && domain.semantic_domain == semantic_domain
        })?;
        let required = domain.required_memberships.as_ref()?;
        if !required.windows(2).all(|pair| pair[0] < pair[1]) {
            return None;
        }
        result.push(domain);
        active.push(semantic_domain);
        pending.push((semantic_domain, true));
        pending.extend(required.iter().rev().map(|domain| (*domain, false)));
    }
    Some(result)
}

pub(crate) fn same_theory<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    structural: &'domain StructuralDomainDeclaration,
    scalar: &terminal_psi::ScalarDomainDeclaration,
    catalog: &terminal_psi::ScalarQualificationCatalog,
) -> bool {
    let Some(structural_nodes) = required_domains(domains, structural) else {
        return false;
    };
    let Some(scalar_nodes) = scalar.required_domain_closure(&catalog.domains) else {
        return false;
    };
    structural_nodes.len() == scalar_nodes.len()
        && structural_nodes.iter().all(|structural| {
            let mut matching = scalar_nodes.iter().copied().filter(|domain| {
                domain.semantic_domain == structural.semantic_domain
                    && domain.carrier == scalar.carrier
            });
            let Some(scalar) = matching.next() else {
                return false;
            };
            if matching.next().is_some()
                || structural.required_memberships != scalar.required_memberships
                || !structural
                    .establishment_routes
                    .as_deref()
                    .unwrap_or_default()
                    .windows(2)
                    .all(|pair| pair[0] < pair[1])
                || !scalar
                    .establishment_routes
                    .as_deref()
                    .unwrap_or_default()
                    .windows(2)
                    .all(|pair| pair[0] < pair[1])
                || structural.establishment_routes != scalar.establishment_routes
                || structural.access_policy != scalar.access_policy
            {
                return false;
            }
            let Some(required) = refinement(types.clone(), structural) else {
                return false;
            };
            if required.carrier() != scalar.carrier {
                return false;
            }
            let proposition = match &scalar.predicate {
                Some(predicate) => {
                    let Ok(proposition) =
                        predicate.proposition.clone().remapped_value_ids(|value| {
                            if value == predicate.subject {
                                ScalarRefinement::SUBJECT
                            } else {
                                value
                            }
                        })
                    else {
                        return false;
                    };
                    proposition
                }
                None if scalar.establishment_routes.is_none()
                    && scalar.has_no_required_memberships() =>
                {
                    Proposition::Truth
                }
                None => return false,
            };
            let Ok(actual) = ScalarRefinement::new(scalar.carrier, proposition) else {
                return false;
            };
            let required = StructuralFieldType::RefinedScalar(std::sync::Arc::new(required));
            let actual = StructuralFieldType::RefinedScalar(std::sync::Arc::new(actual));
            crate::scalar_field_entails(&required, &actual)
                && crate::scalar_field_entails(&actual, &required)
        })
}

/// Lift a scalar domain predicate written over an SSA subject value onto an
/// addressable `PrimitiveScalar` place subject (the inverse of `bind_subject`).
pub fn lift_scalar_predicate_to_primitive_place(
    carrier: ScalarType,
    scalar_subject: semantic_vocabulary::ValueId,
    place_subject: semantic_vocabulary::PlaceId,
    proposition: &Proposition,
) -> Result<Proposition, &'static str> {
    let field = match carrier {
        ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: place_subject,
            path: Vec::new(),
            width,
        },
        ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: place_subject,
            path: Vec::new(),
            scalar_type,
        },
        ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: place_subject,
            path: Vec::new(),
            format,
        },
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
            return Err("callable scalar domain cannot be lifted to primitive storage");
        }
    };
    crate::substitution::substitute_proposition_values_with(proposition, &|id| {
        (id == scalar_subject).then_some(&field)
    })
}
