// Resolves default domain clauses, zero-initialization support, displayed subject partitions, and
// `Rerooted` predicate substitution bindings.

use super::*;

impl DefaultRequirement {
    /// Resolve the declaration supplying this restoration goal. Only the
    /// type and domain catalogs enter this lookup after the goal is formed.
    pub fn clause(
        &self,
        types: &[StructuralTypeDeclaration],
        domains: &[StructuralDomainDeclaration],
    ) -> Result<Proposition, &'static str> {
        self.clause_with_index(types, None, domains)
    }

    pub(crate) fn clause_with_index(
        &self,
        types: &[StructuralTypeDeclaration],
        type_index: Option<&crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        domains: &[StructuralDomainDeclaration],
    ) -> Result<Proposition, &'static str> {
        match self.origin {
            DefaultClause::Type(position) => {
                let owner = match type_index {
                    Some(index) => index.position(self.carrier),
                    None => types.binary_search_by_key(&self.carrier, |row| row.id).ok(),
                }
                .ok_or("a default requirement names an absent carrier")?;
                types[owner]
                    .requires
                    .get(position)
                    .cloned()
                    .ok_or("a default type clause is absent")
            }
            DefaultClause::Domain(id) => {
                let row = domains
                    .binary_search_by_key(&id, |row| row.id)
                    .ok()
                    .map(|position| &domains[position])
                    .filter(|row| row.carrier == self.carrier)
                    .ok_or("a default domain clause is absent")?;
                default_domain_clause_with_index(types, type_index, row)
            }
        }
    }
}

pub(crate) fn default_domain_clause(
    types: &[StructuralTypeDeclaration],
    domain: &StructuralDomainDeclaration,
) -> Result<Proposition, &'static str> {
    default_domain_clause_with_index(types, None, domain)
}

pub fn default_domain_clause_with_index(
    types: &[StructuralTypeDeclaration],
    type_index: Option<&crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>>,
    domain: &StructuralDomainDeclaration,
) -> Result<Proposition, &'static str> {
    let self_place = PlaceId::new(1).expect("self has a nonzero coordinate");
    let mut clauses = Vec::new();
    if let Some(predicate) = &domain.predicate {
        let mut bindings = DefaultBindings(Rerooted {
            subject: predicate.subject,
            root: self_place,
            referent: false,
        });
        clauses.push(crate::substitution::clauses::substitute_clause(
            &predicate.proposition,
            &mut bindings,
        )?);
    }
    if let Some(predicate) = domain.byte_predicate {
        let owned_index;
        let resolved_index = match type_index {
            Some(index) => index,
            None => {
                owned_index =
                    crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(types);
                &owned_index
            }
        };
        if !crate::byte_predicate_carrier(resolved_index, domain.carrier) {
            return Err("a named byte default has a nonbyte carrier");
        }
        clauses.push(Proposition::Equal(
            ScalarTerm::byte_sequence_predicate(predicate, self_place, Vec::new()),
            ScalarTerm::Boolean(true),
        ));
    }
    if clauses.is_empty() {
        Err("a named default has no predicate clause")
    } else if clauses.len() == 1 {
        Ok(clauses.pop().expect("one predicate"))
    } else {
        Ok(Proposition::Conjunction(clauses))
    }
}

// Validate zero's old storage vocabulary independently of demand pruning:
// an unsupported zero cannot become supported because it owes no clauses.
pub(super) fn zero_defaults_supported(
    types: &[StructuralTypeDeclaration],
    carrier: StructuralTypeId,
) -> bool {
    const WHITE: u8 = 0;
    const GRAY: u8 = 1;
    const BLACK: u8 = 2;

    fn visit(
        types: &[StructuralTypeDeclaration],
        carrier: StructuralTypeId,
        color: &mut [u8],
    ) -> bool {
        let Ok(position) = types.binary_search_by_key(&carrier, |row| row.id) else {
            return false;
        };
        match color[position] {
            BLACK => return true,
            GRAY => return false,
            _ => {}
        }
        let (common, payload) = match &types[position].shape {
            StructuralTypeShape::PrimitiveScalar(_) => {
                color[position] = BLACK;
                return true;
            }
            StructuralTypeShape::AtomicCell(cell) if cell.bounds().is_none() => {
                color[position] = BLACK;
                return true;
            }
            shape
                if shape.is_shared_readable_byte_view()
                    || matches!(
                        shape,
                        StructuralTypeShape::ElementView {
                            access: None | Some(terminal_psi::StructuralAccess::SharedBorrow),
                            ..
                        }
                    ) =>
            {
                color[position] = BLACK;
                return true;
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                if *length == 0 {
                    color[position] = BLACK;
                    return true;
                }
                color[position] = GRAY;
                let supported = visit(types, *element, color);
                if supported {
                    color[position] = BLACK;
                }
                return supported;
            }
            StructuralTypeShape::FixedArray {
                element,
                length:
                    terminal_psi::ArrayExtent::Parameter { .. }
                    | terminal_psi::ArrayExtent::Application(_),
            } => {
                let supported = types
                    .binary_search_by_key(element, |row| row.id)
                    .ok()
                    .map(|position| &types[position])
                    .is_some_and(|element| {
                        element.requires.is_empty()
                            && element.scalar_restriction.is_none()
                            && matches!(element.shape, StructuralTypeShape::PrimitiveScalar(_))
                    });
                if supported {
                    color[position] = BLACK;
                }
                return supported;
            }
            StructuralTypeShape::Record { fields, .. } => (fields.as_slice(), &[][..]),
            shape @ terminal_psi::sum_or_mixed_shape_pattern!() => {
                let Some((selected, _)) = shape.zero_case() else {
                    return false;
                };
                (
                    shape.direct_fields().unwrap_or(&[]),
                    selected.fields.as_slice(),
                )
            }
            _ => return false,
        };
        color[position] = GRAY;
        let supported = common
            .iter()
            .chain(payload)
            .all(|field| match &field.field_type {
                terminal_psi::StructuralFieldType::Scalar(_)
                | terminal_psi::StructuralFieldType::Atomic(_) => true,
                terminal_psi::StructuralFieldType::Structural(nested) => {
                    visit(types, *nested, color)
                }
                field => {
                    let predicates_hold = match field {
                        terminal_psi::StructuralFieldType::ByteSequence(_) => true,
                        terminal_psi::StructuralFieldType::PredicateByteSequence {
                            predicates,
                            ..
                        } => predicates.holds_for(&[]),
                        _ => false,
                    };
                    predicates_hold
                        && matches!(
                            field.byte_sequence_carrier(),
                            Some(terminal_psi::ByteSequenceCarrier::BorrowedView {
                                access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                            })
                        )
                }
            });
        if supported {
            color[position] = BLACK;
        }
        supported
    }

    let mut color = vec![WHITE; types.len()];
    visit(types, carrier, &mut color)
}

pub(crate) fn compute_type_defaults(
    types: &[StructuralTypeDeclaration],
) -> Result<Vec<bool>, &'static str> {
    let mut computed = vec![None; types.len()];
    let mut active = vec![false; types.len()];
    for position in 0..types.len() {
        type_has_defaults(types, position, &mut computed, &mut active)?;
    }
    Ok(computed
        .into_iter()
        .map(|value| value.expect("prepared type"))
        .collect())
}

pub(super) fn type_has_defaults(
    types: &[StructuralTypeDeclaration],
    position: usize,
    computed: &mut [Option<bool>],
    active: &mut [bool],
) -> Result<bool, &'static str> {
    if let Some(value) = computed[position] {
        return Ok(value);
    }
    if std::mem::replace(&mut active[position], true) {
        return Err("recursive inline storage has no finite default inventory");
    }
    let row = &types[position];
    let mut found = !row.requires.is_empty();
    if let StructuralTypeShape::FixedArray { element, .. } = row.shape {
        let child = types
            .binary_search_by_key(&element, |row| row.id)
            .map_err(|_| "an inline default inventory names an absent carrier")?;
        found |= type_has_defaults(types, child, computed, active)?;
    }
    for (_, field) in row.shape.fields_with_case() {
        if let terminal_psi::StructuralFieldType::Structural(nested) = field.field_type {
            let child = types
                .binary_search_by_key(&nested, |row| row.id)
                .map_err(|_| "an inline default inventory names an absent carrier")?;
            found |= type_has_defaults(types, child, computed, active)?;
        }
    }
    active[position] = false;
    computed[position] = Some(found);
    Ok(found)
}

pub(super) struct DefaultBindings(pub(super) Rerooted);

impl crate::substitution::clauses::ClauseBindings for DefaultBindings {
    type Error = &'static str;
    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        self.0.projected_identity(subject)
    }

    fn value(&mut self, id: ValueId, value_type: ScalarType) -> Result<ScalarTerm, Self::Error> {
        self.0.value(id, value_type)
    }
    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != ContentPlaceVersion::Current {
            return Err("a default predicate observes invocation-entry contents");
        }
        self.0.field(version, root, path, value_type)
    }
    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        value_type: IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.0.extent(root, path, value_type)
    }
    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        self.0.byte_predicate(predicate, root, path)
    }
    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        if version != ContentPlaceVersion::Current {
            return Err("a default predicate observes invocation-entry contents");
        }
        self.0.byte_contents(version, root, path)
    }
    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.0.structural_read(version, root, path, value_type)
    }
    fn case(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("a default case predicate requires symbolic rebasing")
    }
    fn case_predicate(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        Ok(Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::with_version(
                version,
                self.0.root,
                self.0.path(root, path)?,
            ),
            case,
        })
    }
}

pub(super) fn domain(
    module: &TerminalModule,
    id: StructuralDomainId,
) -> Option<&StructuralDomainDeclaration> {
    module
        .types
        .structural_domains
        .binary_search_by_key(&id, |domain| domain.id)
        .ok()
        .map(|index| &module.types.structural_domains[index])
}

/// The path segment that names `field` beneath a value of `structural_type`,
/// and beneath `case` for a payload field.
pub(super) fn field_segments(
    module: &TerminalModule,
    structural_type: semantic_vocabulary::StructuralTypeId,
    case: Option<semantic_vocabulary::StructuralCaseId>,
    field: StructuralFieldId,
) -> Option<Vec<StructuralPathSegment>> {
    let declaration = module.structural_type(structural_type)?;
    let (fields, selected_case) = match (&declaration.shape, case) {
        (StructuralTypeShape::Record { fields, .. }, None)
        | (
            StructuralTypeShape::Mixed { fields, .. }
            | StructuralTypeShape::TargetSum { fields, .. },
            None,
        ) => (fields.as_slice(), None),
        (terminal_psi::sum_or_mixed_shape_pattern!(cases), Some(id)) => {
            let case = cases.iter().find(|case| case.id == id)?;
            (case.fields.as_slice(), Some(id))
        }
        _ => return None,
    };
    let declared = fields.iter().find(|candidate| candidate.id == field)?;
    Some(match selected_case {
        Some(id) => vec![
            StructuralPathSegment::Case(id),
            StructuralPathSegment::Field(declared.identity),
        ],
        None => vec![StructuralPathSegment::Field(declared.identity)],
    })
}

/// A byte or content domain, which its own judgment governs (`bytes`,
/// `content_transformations`).
pub(super) fn judged_elsewhere(module: &TerminalModule, id: StructuralDomainId) -> bool {
    domain(module, id).is_some_and(|domain| {
        domain.byte_predicate.is_some() || domain.content_projection.is_some()
    })
}

/// Reports whether every `Case` step in `path` selects that sum's
/// zero-initialized first case.
pub(super) fn zero_active_path(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<bool, &'static str> {
    for (index, step) in path.iter().enumerate() {
        let StructuralPathSegment::Case(case_id) = step else {
            continue;
        };
        let carrier = crate::qualification_path_carrier(types, root, &path[..index])
            .ok_or("a zero-initialized path names an absent carrier")?;
        let declaration = types
            .find(carrier)
            .ok_or("a zero-initialized path names an absent carrier")?;
        if declaration.shape.sum_cases().is_none() {
            return Err("a zero-initialized path names a case on a non-sum carrier");
        }
        if declaration.shape.zero_case().map(|(case, _)| case.id) != Some(*case_id) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Provisioning a zero may open a window for a storage predicate. Every
/// issuer and prerequisite still belongs to this machine and exact path.
pub(super) fn zero_admits(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    root: StructuralTypeId,
    memberships: &Memberships,
    path: &[StructuralPathSegment],
    id: StructuralDomainId,
) -> bool {
    let Some(declared) = domain(module, id) else {
        return false;
    };
    if !declared.complete_predicate_theory || declared.content_projection.is_some() {
        return false;
    }
    if let Some(routes) = &declared.establishment_routes
        && !machine.declaration.as_ref().is_some_and(|issuer| {
            routes
                .iter()
                .any(|route| issuer_route_authorizes(module, machine, issuer, route))
        })
    {
        return false;
    }
    let Some(required) = declared.required_memberships.as_deref() else {
        return false;
    };
    if !required.is_empty() {
        let displayed = memberships.beneath(path);
        if !required.iter().all(|semantic| {
            displayed.whole.iter().any(|shown| {
                domain(module, *shown).is_some_and(|row| {
                    row.semantic_domain == *semantic && row.carrier == declared.carrier
                })
            })
        }) {
            return false;
        }
    }
    // A fixed extent has an obligation at each index. Symbolic extents have
    // no index inventory and can carry only domains without a predicate.
    path.iter().enumerate().all(|(depth, step)| {
        *step != StructuralPathSegment::AllElements
            || crate::qualification_path_carrier(types, root, &path[..depth])
                .and_then(|carrier| module.structural_type(carrier))
                .is_some_and(|ty| {
                    matches!(
                        ty.shape,
                        StructuralTypeShape::FixedArray {
                            length: terminal_psi::ArrayExtent::Literal(_),
                            ..
                        }
                    ) || declared
                        .predicate
                        .as_ref()
                        .is_some_and(|predicate| predicate.proposition == Proposition::Truth)
                })
    })
}

pub(super) fn require_exact(
    places: &Declared<'_>,
    actual: &Memberships,
    expected: &Memberships,
    detail: &'static str,
) -> Judged<()> {
    if actual == expected {
        Ok(())
    } else {
        malformed(places.machine(), detail)
    }
}

/// Every domain a declaration names exists and names the carrier at the place
/// it qualifies.
pub(super) fn validate_declared(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    places: &Declared<'_>,
) -> Judged<()> {
    for (_, root, memberships) in &places.declared {
        let root = *root;
        let rows = memberships.whole.iter().map(|id| (&[][..], *id)).chain(
            memberships
                .projected
                .iter()
                .map(|row| (row.path.as_ref(), row.domain)),
        );
        for (path, id) in rows {
            let Some(declared) = domain(module, id) else {
                return malformed(
                    places.machine(),
                    "a structural place names an absent domain",
                );
            };
            // Byte and content judgments check their predicates separately.
            // Every qualification must still name a valid storage path.
            let Some(carrier) = crate::qualification_path_carrier(types, root, path) else {
                return malformed(
                    places.machine(),
                    "a structural place's domain names an absent path",
                );
            };
            if declared.byte_predicate.is_some() || declared.content_projection.is_some() {
                continue;
            }
            if carrier != declared.carrier {
                return malformed(
                    places.machine(),
                    "a structural place's domain has a different carrier",
                );
            }
        }
    }
    Ok(())
}

/// The domains a place displays on its value, each with whether its `self`
/// stands beneath the place's `Referent` step: its whole-value domains, and
/// a reference's domains on its referent, the memberships beneath that one
/// step (`wiki/spec/language/domains.md`, "Mutable views": "A cast applies
/// to a reference by accounting for the domains displayed on its
/// referent"). Beside them, every other projected membership, which a
/// change passes unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DisplayedSubject {
    Whole,       // Domain applies directly to the place's whole value.
    Referent,    // Domain applies one step beneath the place (`[Referent]`).
    AllElements, // Domain applies to every immediate element of a slice (`[AllElements]`).
}

/// The domains a cast can account for on one place: its whole-value domains,
/// a reference's domains on its referent (`[Referent]`), and a borrowed
/// slice's domains on its immediate elements (`[AllElements]`,
/// `wiki/spec/language/domains.md`, "Slice element domain casts"). Beside
/// them, every other projected membership, which a change passes unchanged.
pub(super) fn displayed(
    memberships: &Memberships,
) -> (
    Vec<(StructuralDomainId, DisplayedSubject)>,
    Vec<&StructuralPathQualification>,
) {
    let mut shown: Vec<_> = memberships
        .whole
        .iter()
        .map(|id| (*id, DisplayedSubject::Whole))
        .collect();
    let mut beneath = Vec::new();
    for row in &memberships.projected {
        if row.path.as_ref() == [StructuralPathSegment::Referent] {
            shown.push((row.domain, DisplayedSubject::Referent));
        } else if row.path.as_ref() == [StructuralPathSegment::AllElements] {
            shown.push((row.domain, DisplayedSubject::AllElements));
        } else {
            beneath.push(row);
        }
    }
    (shown, beneath)
}

/// A structural domain's predicate, written over its subject's plain
/// carrier, restated over the place `root` a cast establishes it on, and
/// beneath that place's `Referent` step when `referent`.
pub(super) struct Rerooted {
    pub(super) subject: PlaceId, // Original placeholder `self` root in the domain predicate.
    pub(super) root: PlaceId,    // Destination place receiving the restated predicate.
    pub(super) referent: bool,   // When true, prepends a `Referent` step to every rebased path.
}

impl Rerooted {
    fn prefixed_path<Step: Clone>(
        &self,
        root: PlaceId,
        path: &[Step],
        referent: Step,
    ) -> Result<Vec<Step>, &'static str> {
        if root != self.subject {
            return Err("a domain predicate observes storage outside its subject");
        }
        let mut result = Vec::with_capacity(path.len() + usize::from(self.referent));
        if self.referent {
            result.push(referent);
        }
        result.extend_from_slice(path);
        Ok(result)
    }

    pub(super) fn path(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Vec<CanonicalStructuralPathSegment>, &'static str> {
        self.prefixed_path(root, path, CanonicalStructuralPathSegment::Referent)
    }
}

impl crate::substitution::clauses::ClauseBindings for Rerooted {
    type Error = &'static str;

    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        Ok(semantic_vocabulary::ProjectedClauseInput {
            root: self.root,
            path: self.prefixed_path(
                subject.root,
                &subject.path,
                semantic_vocabulary::ScalarReadProjection::Referent,
            )?,
        })
    }

    fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, Self::Error> {
        Err("a structural domain predicate names a value")
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let path = self.path(root, path)?;
        let root = self.root;
        Ok(match scalar_type {
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            },
            ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            },
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                return Err("a structural domain predicate observes a non-storable field");
            }
        })
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        Ok(ScalarTerm::ViewExtent {
            path: self.path(root, path)?,
            root: self.root,
            scalar_type,
        })
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        Ok(ScalarTerm::byte_sequence_predicate(
            predicate,
            self.root,
            self.path(root, path)?,
        ))
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
            version,
            root: self.root,
            path: self.prefixed_path(
                root,
                path,
                semantic_vocabulary::ScalarReadProjection::Referent,
            )?,
        })
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        Ok(ScalarTerm::StructuralRead {
            version,
            root: self.root,
            path: self.prefixed_path(
                root,
                path,
                semantic_vocabulary::ScalarReadProjection::Referent,
            )?,
            scalar_type: value_type,
        })
    }

    fn case(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("a structural cast's predicate tests a case")
    }

    fn case_predicate(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        Ok(Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::with_version(
                version,
                self.root,
                self.path(root, path)?,
            ),
            case,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, TerminalIdentityIndex,
    };

    fn test_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn structural_field(id: u64, child: u64) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(child).unwrap()),
            storage: None,
        }
    }

    #[test]
    fn zero_defaults_supported_memoizes_deep_diamond_dag_and_rejects_cycles() {
        // 32-level diamond DAG (2^32 paths from root id=33 down to leaf id=1):
        // without 3-color memoization this takes O(2^32) work.
        let mut types = Vec::with_capacity(33);
        types.push(test_type(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
        ));
        for level in 2u64..=33u64 {
            types.push(test_type(
                level,
                StructuralTypeShape::Record {
                    fields: vec![
                        structural_field(1, level - 1),
                        structural_field(2, level - 1),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ));
        }
        let root = StructuralTypeId::new(33).unwrap();
        assert!(zero_defaults_supported(&types, root));

        // Negative twin 1: making the shared leaf unsupported fails closed across the DAG.
        types[0].shape = StructuralTypeShape::Reference {
            referent: root,
            access: terminal_psi::StructuralAccess::SharedBorrow,
        };
        assert!(!zero_defaults_supported(&types, root));

        // Negative twin 2: a direct cycle back from leaf to root fails closed.
        types[0].shape = StructuralTypeShape::Record {
            fields: vec![structural_field(1, 33)],
            storage: StructuralRecordStorage::Packed,
        };
        assert!(!zero_defaults_supported(&types, root));
    }
}
