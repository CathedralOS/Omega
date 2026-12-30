// Support module for `content_transformations`: extracts the storage paths
// observed by structural domain predicates and content projections so stores
// and mutable borrows can prove disjointness and preserve domain memberships or
// content claims.

use crate::exactly_one::exactly_one;
use crate::projected_field_declaration;
use crate::structural_paths_may_overlap;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ContentProjectionExpression,
    ContentProjectionScalar, PlaceId, Proposition, ScalarReadProjection, ScalarTerm, ScalarType,
    StructuralTypeId,
};
#[cfg(test)]
use terminal_psi::StructuralTypeDeclaration;
use terminal_psi::{
    StructuralDomainDeclaration, StructuralDomainPredicate, StructuralPathQualification,
    StructuralPathSegment, TerminalIdentityTable,
};

fn visit_field_dependency<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: StructuralTypeId,
    subject: PlaceId,
    root: PlaceId,
    path: &[Segment],
    scalar_type: ScalarType,
    on_dependency: &mut impl FnMut(&[Segment]) -> Option<()>,
) -> Option<()> {
    if root != subject
        || storage_path(types.clone(), carrier, path).is_none()
        || crate::canonical_primitive_read_type(types, carrier, path)? != scalar_type
    {
        return None;
    }
    on_dependency(path)
}

fn visit_term_dependencies<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: StructuralTypeId,
    subject: PlaceId,
    term: &ScalarTerm,
    on_dependency: &mut impl FnMut(&[Segment]) -> Option<()>,
    depth: usize,
) -> Option<()> {
    if depth > 256 {
        return None;
    }
    match term {
        ScalarTerm::Boolean(_) | ScalarTerm::Integer { .. } | ScalarTerm::IeeeFloatLiteral(_) => {
            Some(())
        }
        ScalarTerm::BooleanField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root,
            path,
            width,
        } => visit_field_dependency(
            types,
            carrier,
            subject,
            *root,
            path,
            ScalarType::BooleanBits(*width),
            on_dependency,
        ),
        ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root,
            path,
            scalar_type,
        } => visit_field_dependency(
            types,
            carrier,
            subject,
            *root,
            path,
            ScalarType::Integer(*scalar_type),
            on_dependency,
        ),
        ScalarTerm::IeeeFloatField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root,
            path,
            format,
        } => visit_field_dependency(
            types,
            carrier,
            subject,
            *root,
            path,
            ScalarType::IeeeFloat(*format),
            on_dependency,
        ),
        ScalarTerm::ViewExtent {
            root,
            path,
            scalar_type,
        } => {
            let count = semantic_vocabulary::IntegerType::new(
                semantic_vocabulary::IntegerSign::Unsigned,
                64,
            )
            .expect("u64 is a valid descriptor count type");
            let selected = crate::canonical_structural_path_tip(types, carrier, path)?;
            if *root != subject || *scalar_type != count || !selected.shape.is_view_descriptor() {
                return None;
            }
            // A length depends on this descriptor's stored geometry.
            // Replacing it must invalidate the predicate even though the
            // borrowed payload has separate storage.
            on_dependency(path)
        }
        ScalarTerm::ByteSequencePredicate { root, path, .. } => {
            if *root != subject {
                return None;
            }
            let selected = crate::canonical_structural_path_tip(types.clone(), carrier, path)?;
            if !crate::byte_predicate_carrier(types, selected.id) {
                return None;
            }
            let dependency = if matches!(
                selected.shape,
                terminal_psi::StructuralTypeShape::FixedArray { .. }
            ) {
                path.as_slice()
            } else {
                &[]
            };
            on_dependency(dependency)
        }
        ScalarTerm::StructuralRead {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root,
            path,
            scalar_type,
        } => {
            let resolved_path = path
                .iter()
                .map(|step| match step {
                    ScalarReadProjection::Static(step) => Some(*step),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            visit_field_dependency(
                types,
                carrier,
                subject,
                *root,
                &resolved_path,
                *scalar_type,
                on_dependency,
            )
        }
        semantic_vocabulary::scalar_term_unary_operand!(operand) => {
            visit_term_dependencies(types, carrier, subject, operand, on_dependency, depth + 1)
        }
        semantic_vocabulary::scalar_term_binary_operands!(left, right) => {
            visit_term_dependencies(
                types.clone(),
                carrier,
                subject,
                left,
                on_dependency,
                depth + 1,
            )?;
            visit_term_dependencies(types, carrier, subject, right, on_dependency, depth + 1)
        }
        _ => None,
    }
}

fn visit_predicate_dependencies<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: StructuralTypeId,
    predicate: &StructuralDomainPredicate,
    on_dependency: &mut impl FnMut(&[Segment]) -> Option<()>,
) -> Option<()> {
    fn visit<'a>(
        types: impl crate::StructuralDeclarations<'a>,
        carrier: StructuralTypeId,
        subject: PlaceId,
        clause: &Proposition,
        on_dependency: &mut impl FnMut(&[Segment]) -> Option<()>,
        depth: usize,
    ) -> Option<()> {
        if depth > 256 {
            return None;
        }
        match clause {
            Proposition::Truth | Proposition::Falsehood => Some(()),
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                let mut pending = vec![(left, depth + 1), (right, depth + 1)];
                while let Some((term, depth)) = pending.pop() {
                    if depth > 256 {
                        return None;
                    }
                    match term {
                        semantic_vocabulary::IntegerMathTerm::Embed(scalar) => {
                            visit_term_dependencies(
                                types.clone(),
                                carrier,
                                subject,
                                scalar,
                                on_dependency,
                                depth + 1,
                            )?
                        }
                        semantic_vocabulary::IntegerMathTerm::MathValue { .. } => return None,
                        term => pending.extend(
                            term.operands()
                                .into_iter()
                                .map(|operand| (operand, depth + 1)),
                        ),
                    }
                }
                Some(())
            }
            Proposition::Equal(left, right)
            | Proposition::LessThan(left, right)
            | Proposition::LessOrEqual(left, right)
            | Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                visit_term_dependencies(types.clone(), carrier, subject, left, on_dependency, 0)?;
                visit_term_dependencies(types, carrier, subject, right, on_dependency, 0)
            }
            Proposition::IeeeFloatComparison {
                format,
                left,
                right,
                ..
            } => {
                if depth + 1 > 256 {
                    return None;
                }
                for field in [left, right] {
                    visit_field_dependency(
                        types.clone(),
                        carrier,
                        subject,
                        field.root(),
                        field.path(),
                        ScalarType::IeeeFloat(*format),
                        on_dependency,
                    )?;
                }
                Some(())
            }
            Proposition::Conjunction(clauses) | Proposition::Disjunction(clauses) => {
                for clause in clauses {
                    visit(
                        types.clone(),
                        carrier,
                        subject,
                        clause,
                        on_dependency,
                        depth + 1,
                    )?;
                }
                Some(())
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                visit(
                    types.clone(),
                    carrier,
                    subject,
                    premise,
                    on_dependency,
                    depth + 1,
                )?;
                visit(
                    types,
                    carrier,
                    subject,
                    conclusion,
                    on_dependency,
                    depth + 1,
                )
            }
            Proposition::StructuralCaseMembership {
                subject: observed,
                case,
            } => {
                if observed.root() != subject {
                    return None;
                }
                crate::canonical_structural_path_tip(types, carrier, observed.path())?
                    .shape
                    .sum_cases()?
                    .iter()
                    .any(|declared| declared.id == *case)
                    .then_some(())?;
                on_dependency(observed.path())
            }
            _ => None,
        }
    }
    predicate.proposition.validate().ok()?;
    visit(
        types,
        carrier,
        predicate.subject,
        &predicate.proposition,
        on_dependency,
        0,
    )
}

pub fn domain_predicate_is_closed<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: StructuralTypeId,
    predicate: &StructuralDomainPredicate,
) -> bool {
    visit_predicate_dependencies(types, carrier, predicate, &mut |_| Some(())).is_some()
}

pub fn domain_predicate_observes_no_storage<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: StructuralTypeId,
    predicate: &StructuralDomainPredicate,
) -> bool {
    visit_predicate_dependencies(types, carrier, predicate, &mut |_| None).is_some()
}

fn storage_path<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    carrier: StructuralTypeId,
    path: &[Segment],
) -> Option<Vec<StructuralPathSegment>> {
    if path.contains(&Segment::Referent) {
        return None;
    }
    if let Some((Segment::Field(field), prefix)) = path.split_last() {
        let (sum, case) = match prefix.split_last() {
            Some((Segment::Case(case), sum)) => (sum, Some(*case)),
            _ => (prefix, None),
        };
        let mut storage = crate::canonical_structural_storage_path(types.clone(), carrier, sum)?;
        storage.reserve(usize::from(case.is_some()) + 1);
        storage.extend(case.map(StructuralPathSegment::Case));
        let field = crate::structural::record_field::observed_contract_field_declaration(
            types, carrier, prefix, *field,
        )?;
        storage.push(StructuralPathSegment::Field(field.identity));
        Some(storage)
    } else {
        crate::canonical_structural_storage_path(types, carrier, path)
    }
}

fn visit_scalar_fields(
    scalar: &ContentProjectionScalar,
    field: &mut impl FnMut(&[std::sync::Arc<str>]) -> Option<()>,
    depth: usize,
) -> Option<()> {
    if depth > 256 {
        return None;
    }
    match scalar {
        ContentProjectionScalar::Natural(value) => (!value.is_empty()
            && value.bytes().all(|byte| byte.is_ascii_digit())
            && (value.as_ref() == "0" || !value.starts_with('0')))
        .then_some(()),
        ContentProjectionScalar::Successor(value) => visit_scalar_fields(value, field, depth + 1),
        ContentProjectionScalar::Add(left, right)
        | ContentProjectionScalar::Subtract(left, right)
        | ContentProjectionScalar::Multiply(left, right) => {
            visit_scalar_fields(left, field, depth + 1)?;
            visit_scalar_fields(right, field, depth + 1)
        }
        ContentProjectionScalar::SubjectField(path)
        | ContentProjectionScalar::RuntimeScalarEmbedding(path) => field(path),
    }
}

/// Resolve a content expression's field names against its exact structural carrier.
pub fn content_scalar_path<'a, S: AsRef<str>>(
    types: impl crate::StructuralDeclarations<'a>,
    identities: &TerminalIdentityTable,
    carrier: StructuralTypeId,
    path: &[S],
) -> Option<(Vec<Segment>, ScalarType)> {
    let mut current = carrier;
    let mut canonical = Vec::with_capacity(path.len());
    for (index, identity) in path.iter().enumerate() {
        let declaration = types.unique(current)?;
        let is_leaf = index + 1 == path.len();
        let field = exactly_one(declaration.shape.direct_fields()?.iter(), |field| {
            identities.text(field.identity) == Some(identity.as_ref())
                && (!field.relevance.is_erased()
                    || (is_leaf
                        && matches!(
                            field.field_type,
                            terminal_psi::StructuralFieldType::Erased {
                                scalar: Some(_),
                                ..
                            }
                        )))
        })?;
        canonical.push(Segment::Field(field.id));
        if is_leaf {
            let scalar = match field.field_type {
                terminal_psi::StructuralFieldType::Erased {
                    scalar: Some(scalar_type),
                    ..
                } => scalar_type,
                _ => field.field_type.scalar_type()?,
            };
            return Some((canonical, scalar));
        }
        let terminal_psi::StructuralFieldType::Structural(child) = field.field_type else {
            return None;
        };
        current = child;
    }
    None
}

pub(crate) fn domain_write_is_disjoint<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    identities: &TerminalIdentityTable,
    domain: &StructuralDomainDeclaration,
    write: &[StructuralPathSegment],
) -> bool {
    if write.iter().any(|step| {
        matches!(
            step,
            StructuralPathSegment::Referent | StructuralPathSegment::RepresentationView { .. }
        )
    }) {
        return false;
    }
    let Some(predicate) = &domain.predicate else {
        return false;
    };
    let mut is_disjoint = |path: &[Segment]| {
        storage_path(types.clone(), domain.carrier, path)
            .filter(|dependency| !structural_paths_may_overlap(dependency, write))
            .map(|_| ())
    };
    visit_predicate_dependencies(types.clone(), domain.carrier, predicate, &mut is_disjoint)
        .is_some()
        && visit_content_dependencies(types.clone(), identities, domain, &mut is_disjoint).is_some()
}

fn visit_content_dependencies<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    identities: &TerminalIdentityTable,
    domain: &StructuralDomainDeclaration,
    on_dependency: &mut impl FnMut(&[Segment]) -> Option<()>,
) -> Option<()> {
    if let Some(projection) = &domain.content_projection {
        visit_projection_fields(&projection.expression, |path| {
            let (resolved_path, _) =
                content_scalar_path(types.clone(), identities, domain.carrier, path)?;
            on_dependency(&resolved_path)
        })?;
    }
    Some(())
}

fn visit_projection_fields(
    expression: &ContentProjectionExpression,
    mut field: impl FnMut(&[std::sync::Arc<str>]) -> Option<()>,
) -> Option<()> {
    match expression {
        ContentProjectionExpression::Quantity(scalar) => visit_scalar_fields(scalar, &mut field, 0),
        ContentProjectionExpression::IntervalSet(intervals) => {
            intervals.iter().try_for_each(|(start, end)| {
                visit_scalar_fields(start, &mut field, 0)?;
                visit_scalar_fields(end, &mut field, 0)
            })
        }
    }
}

pub(crate) fn content_observes_no_storage(expression: &ContentProjectionExpression) -> bool {
    visit_projection_fields(expression, |_| None).is_some()
}

fn domain_content_write_is_disjoint<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    identities: &TerminalIdentityTable,
    domain: &StructuralDomainDeclaration,
    write: &[StructuralPathSegment],
) -> bool {
    if domain.content_projection.is_none() {
        return true;
    }
    if write.iter().any(|step| {
        matches!(
            step,
            StructuralPathSegment::Referent | StructuralPathSegment::RepresentationView { .. }
        )
    }) {
        return false;
    }
    visit_content_dependencies(types.clone(), identities, domain, &mut |dependency| {
        storage_path(types.clone(), domain.carrier, dependency)
            .filter(|dependency| !structural_paths_may_overlap(dependency, write))
            .map(|_| ())
    })
    .is_some()
}

fn store_preserves_qualifications<'a, 'q>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a StructuralDomainDeclaration> + Clone,
    identities: &TerminalIdentityTable,
    whole: &[semantic_vocabulary::StructuralDomainId],
    mut projected: impl Iterator<Item = &'q StructuralPathQualification>,
    write: &[StructuralPathSegment],
) -> bool {
    let preserved = |id, path: &[StructuralPathSegment]| {
        let mut matching = domains.clone().filter(|domain| domain.id == id);
        matching.next().is_some_and(|domain| {
            matching.next().is_none()
                && domain_write_is_disjoint(types.clone(), identities, domain, path)
        })
    };
    whole.iter().all(|domain| preserved(*domain, write))
        && projected.all(|row| {
            if !structural_paths_may_overlap(&row.path, write) {
                return true;
            }
            write
                .strip_prefix(row.path.as_ref())
                .is_some_and(|relative| preserved(row.domain, relative))
        })
}

pub(crate) fn store_preserves_domain_content<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a StructuralDomainDeclaration> + Clone,
    identities: &TerminalIdentityTable,
    whole: &[semantic_vocabulary::StructuralDomainId],
    projected: &[StructuralPathQualification],
    write: &[StructuralPathSegment],
) -> bool {
    let preserved = |identity, path: &[StructuralPathSegment]| {
        let mut matching = domains.clone().filter(|domain| domain.id == identity);
        matching.next().is_some_and(|domain| {
            matching.next().is_none()
                && domain_content_write_is_disjoint(types.clone(), identities, domain, path)
        })
    };
    whole.iter().all(|domain| preserved(*domain, write))
        && projected.iter().all(|row| {
            !structural_paths_may_overlap(&row.path, write)
                || write
                    .strip_prefix(row.path.as_ref())
                    .is_some_and(|relative| preserved(row.domain, relative))
        })
}

pub fn scalar_field_store_preserves_domain_content<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a StructuralDomainDeclaration> + Clone,
    identities: &TerminalIdentityTable,
    root: StructuralTypeId,
    whole: &[semantic_vocabulary::StructuralDomainId],
    projected: &[StructuralPathQualification],
    path: &[StructuralPathSegment],
    field: semantic_vocabulary::StructuralFieldId,
) -> bool {
    let Some(declaration) = projected_field_declaration(types.clone(), root, path, field) else {
        return false;
    };
    let mut write = Vec::with_capacity(path.len() + 1);
    write.extend_from_slice(path);
    write.push(StructuralPathSegment::Field(declaration.identity));
    store_preserves_domain_content(types, domains, identities, whole, projected, &write)
}

pub fn reference_preserves_ancestor_qualifications<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a StructuralDomainDeclaration> + Clone,
    identities: &TerminalIdentityTable,
    whole: &[semantic_vocabulary::StructuralDomainId],
    projected: &[StructuralPathQualification],
    path: &[StructuralPathSegment],
    access: terminal_psi::StructuralAccess,
) -> bool {
    if access == terminal_psi::StructuralAccess::SharedBorrow || path.is_empty() {
        return true;
    }
    let ancestors = projected
        .iter()
        .filter(|row| row.path.len() < path.len() && structural_paths_may_overlap(&row.path, path));
    store_preserves_qualifications(types, domains, identities, whole, ancestors, path)
}

pub fn scalar_field_store_preserves_content<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a StructuralDomainDeclaration> + Clone,
    identities: &TerminalIdentityTable,
    root: StructuralTypeId,
    place: PlaceId,
    claims: impl Iterator<Item = &'a terminal_psi::ContentEntryClaim>,
    path: &[StructuralPathSegment],
    field: semantic_vocabulary::StructuralFieldId,
) -> bool {
    let Some(declaration) = projected_field_declaration(types.clone(), root, path, field) else {
        return false;
    };
    let mut write = Vec::with_capacity(path.len() + 1);
    write.extend_from_slice(path);
    write.push(StructuralPathSegment::Field(declaration.identity));
    store_preserves_content(types, domains, identities, root, place, claims, &write)
}

pub fn store_preserves_content<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    domains: impl Iterator<Item = &'a StructuralDomainDeclaration> + Clone,
    identities: &TerminalIdentityTable,
    root: StructuralTypeId,
    place: PlaceId,
    claims: impl Iterator<Item = &'a terminal_psi::ContentEntryClaim>,
    write: &[StructuralPathSegment],
) -> bool {
    let write_has_indirection = write.iter().any(|step| {
        matches!(
            step,
            StructuralPathSegment::Referent | StructuralPathSegment::RepresentationView { .. }
        )
    });
    claims
        .filter(|claim| claim.input.root == place)
        .all(|claim| {
            if claim.projections.is_empty() || write_has_indirection {
                return false;
            }
            let Some(input) = crate::content_transformations::structural_path(
                types.clone(),
                identities,
                root,
                &claim.input.segments,
            ) else {
                return false;
            };
            if !structural_paths_may_overlap(&input, write) {
                return true;
            }
            let Some(relative) = write.strip_prefix(input.as_slice()) else {
                return false;
            };
            let Some(carrier) = crate::runtime_structural_path_tip(types.clone(), root, &input)
            else {
                return false;
            };
            claim.projections.iter().all(|projection| {
                let mut owners = domains.clone().filter(|domain| {
                    domain.content_projection.as_ref().is_some_and(|owner| {
                        owner.identity == projection.projection
                            && owner.algebra == projection.algebra
                    })
                });
                owners.next().is_some_and(|owner| {
                    owners.next().is_none()
                        && owner.carrier == carrier.id
                        && domain_content_write_is_disjoint(
                            types.clone(),
                            identities,
                            owner,
                            relative,
                        )
                })
            })
        })
}

#[cfg(test)]
mod tests;
