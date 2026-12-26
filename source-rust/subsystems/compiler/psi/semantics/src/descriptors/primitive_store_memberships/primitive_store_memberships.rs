// We judge how structural domain memberships constrain primitive stores and
// reads. `IntrinsicMemberships` precomputes a sorted table mapping each closed,
// self-contained scalar domain to every evidence-bearing `StructuralFieldType`
// restriction declared in the view that entails it, turning admission queries
// into binary searches. `primitive_store_restriction` and
// `primitive_store_byte_predicates` combine declared projection restrictions,
// whole-scalar domain refinements (`scalar.rs`), and enclosing `[u8; N]` byte
// predicates (`AsciiOnly` / `NoNul` -> `BoundedInteger`), skipping expiring
// pure-predicate input qualifications and leaving clause-only aggregate domains
// to invariant windows. `primitive_store_preserves_scalar_memberships` and
// `primitive_scalar_memberships` bridge structural domains with
// `ScalarQualificationCatalog` sets.
//
// This module checks only declared restrictions and single-store local bounds;
// it never proves that a runtime value satisfies a predicate or checks
// multi-field invariant-window restoration (the lowered-form checker enforces
// both at store and use sites).

pub(crate) mod scalar;
pub use scalar::lift_scalar_predicate_to_primitive_place;

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{
    BoundedIntegerType, IntegerSign, IntegerType, IntegerValue, StructuralDomainId,
    StructuralTypeId,
};
use terminal_psi::{
    ByteSequencePredicate, ByteSequencePredicateSet, StructuralDomainDeclaration,
    StructuralFieldType, StructuralPathQualification, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape,
};

/// Which whole-scalar domains each declared scalar restriction already
/// entails, prepared once for one exact declaration view. A program prepares
/// it when it is admitted, so asking whether a projection's declared
/// restriction confers a membership costs indexed lookups and no proof
/// search. A restriction answers only for its declaration: it never shows
/// that a stored value satisfies anything, and an actual value is still
/// checked where it is stored or read.
///
/// The plan holds every domain the judgment can accept, keyed by identity.
/// A domain qualifies when its predicate theory is complete, it requires no
/// other membership, has no establishment routes, content projection or byte
/// predicate, and its predicate binds to a closed scalar refinement of its
/// carrier. For each such domain, the plan lists every evidence-bearing
/// restriction declared anywhere in the view (record, mixed and case fields
/// and declaration scalar restrictions) whose scalar type matches and which
/// entails the domain's refinement. A projection's restriction is always one
/// of those declared rows, so a lookup gives the same answer as proving the
/// entailment again.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntrinsicMemberships {
    domains: Vec<IntrinsicDomain>, // Sorted by `id`; duplicate domain IDs in the input view are excluded.
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct IntrinsicDomain {
    id: StructuralDomainId,
    carrier: StructuralTypeId,
    entailed_by: Vec<StructuralFieldType>, // Sorted unique declared restrictions that entail `id`.
}

impl IntrinsicMemberships {
    pub fn prepare<'types, 'domain>(
        types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
        domains: impl Iterator<Item = &'domain StructuralDomainDeclaration>,
    ) -> Self {
        let mut restrictions: Vec<(semantic_vocabulary::ScalarType, &StructuralFieldType)> =
            Vec::new();
        for declaration in types.clone() {
            if let Some(field) = declaration.scalar_restriction.as_ref()
                && crate::scalar_field_requires_evidence(field)
                && let Some(carrier) = field.scalar_type()
            {
                restrictions.push((carrier, field));
            }
            let fields: &[terminal_psi::StructuralFieldDeclaration] = match &declaration.shape {
                StructuralTypeShape::Record { fields, .. }
                | StructuralTypeShape::Mixed { fields, .. }
                | StructuralTypeShape::TargetSum { fields, .. } => fields,
                _ => &[],
            };
            for field in fields
                .iter()
                .chain(
                    declaration
                        .shape
                        .cases()
                        .iter()
                        .flat_map(|case| case.fields.iter()),
                )
                .map(|field| &field.field_type)
            {
                if crate::scalar_field_requires_evidence(field)
                    && let Some(carrier) = field.scalar_type()
                {
                    restrictions.push((carrier, field));
                }
            }
        }
        restrictions.sort();
        restrictions.dedup();
        let mut identities = Vec::new();
        let mut prepared = Vec::new();
        for domain in domains {
            identities.push(domain.id);
            if !domain.complete_predicate_theory
                || !domain.has_no_required_memberships()
                || domain.establishment_routes.is_some()
                || domain.content_projection.is_some()
                || domain.byte_predicate.is_some()
            {
                continue;
            }
            let Some(required) = scalar::refinement(types.clone(), domain) else {
                continue;
            };
            let carrier = required.carrier();
            let required = StructuralFieldType::RefinedScalar(std::sync::Arc::new(required));
            let start = restrictions.partition_point(|&(entry_carrier, _)| entry_carrier < carrier);
            let entailed_by = restrictions[start..]
                .iter()
                .take_while(|&&(entry_carrier, _)| entry_carrier == carrier)
                .filter(|&&(_, restriction)| crate::scalar_field_entails(restriction, &required))
                .map(|&(_, restriction)| restriction.clone())
                .collect();
            prepared.push(IntrinsicDomain {
                id: domain.id,
                carrier: domain.carrier,
                entailed_by,
            });
        }
        // The judgment accepts only an identity declared exactly once.
        if !prepared.is_empty() {
            identities.sort_unstable();
            let mut duplicated = Vec::new();
            for pair in identities.windows(2) {
                if pair[0] == pair[1] && duplicated.last().copied() != Some(pair[0]) {
                    duplicated.push(pair[0]);
                }
            }
            if !duplicated.is_empty() {
                prepared.retain(|domain| duplicated.binary_search(&domain.id).is_err());
            }
            prepared.sort_unstable_by_key(|domain| domain.id);
        }
        Self { domains: prepared }
    }

    /// Whether the restriction declared at `path` under `root` already
    /// places every value there in `membership`, in the view this plan was
    /// prepared from.
    pub fn entails<'types>(
        &self,
        types: impl crate::StructuralDeclarations<'types>,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
        membership: StructuralDomainId,
    ) -> bool {
        let Ok(position) = self
            .domains
            .binary_search_by_key(&membership, |domain| domain.id)
        else {
            return false;
        };
        let domain = &self.domains[position];
        if domain.entailed_by.is_empty()
            || crate::qualification_path_carrier(types.clone(), root, path) != Some(domain.carrier)
        {
            return false;
        }
        crate::primitive_projection_restriction(types.clone(), root, path)
            .or_else(|| {
                crate::primitive_read_field(types, root, path).map(|field| &field.field_type)
            })
            .filter(|field| crate::scalar_field_requires_evidence(field))
            .is_some_and(|restriction| domain.entailed_by.binary_search(restriction).is_ok())
    }
}

pub fn primitive_store_restriction<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    additional_input: &[StructuralPathQualification],
    written: &[StructuralPathSegment],
) -> Option<Option<StructuralFieldType>> {
    let mut scalar = crate::primitive_projection_restriction(types.clone(), root, written).cloned();
    if whole.is_empty() && projected.is_empty() {
        return Some(scalar);
    }
    for domain in whole_scalar_domains(
        types.clone(),
        domains.clone(),
        root,
        whole,
        projected,
        additional_input,
        written,
    )? {
        scalar = scalar::receive(scalar, scalar::refinement(types.clone(), domain)?)?;
    }
    let predicates = enclosing_byte_predicates(
        types.clone(),
        domains,
        root,
        whole,
        projected,
        additional_input,
        written,
    )?;
    // UTF-8 alone imposes no ASCII bound on individual bytes.
    let ascii = predicates.bits() & ByteSequencePredicate::AsciiOnly.mask_bit() != 0;
    let nonzero = predicates.bits() & ByteSequencePredicate::NoNul.mask_bit() != 0;
    if !ascii && !nonzero {
        return Some(scalar);
    }
    if scalar.is_some() {
        return None;
    }
    Some(Some(StructuralFieldType::BoundedInteger(
        std::sync::Arc::new(
            BoundedIntegerType::new(
                IntegerType::new(IntegerSign::Unsigned, 8).ok()?,
                IntegerValue::Unsigned(if nonzero { 1 } else { 0 }),
                IntegerValue::Unsigned(if ascii { 127 } else { 255 }),
            )
            .ok()?,
        ),
    )))
}

fn enclosing_byte_predicates<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    additional_input: &[StructuralPathQualification],
    written: &[StructuralPathSegment],
) -> Option<ByteSequencePredicateSet> {
    if whole.is_empty() && projected.is_empty() {
        return Some(ByteSequencePredicateSet::EMPTY);
    }
    let mut predicates = ByteSequencePredicateSet::EMPTY;
    let memberships = whole
        .iter()
        .map(|domain| (&[][..], *domain))
        .chain(projected.iter().map(|row| (row.path.as_ref(), row.domain)));
    for (path, domain) in memberships {
        if !crate::structural_paths_may_overlap(path, written) {
            continue;
        }
        let resolved_input = match resolve_expiring_input_predicate(
            types.clone(),
            domains.clone(),
            root,
            path,
            domain,
            additional_input,
        ) {
            InputPredicateStatus::Expired => continue,
            InputPredicateStatus::Active(resolved) => resolved,
        };
        let prefix = written.get(..path.len())?;
        StructuralPathQualification::selected_suffix(path, prefix)?;
        let suffix = &written[path.len()..];
        let (carrier_id, declared) = match resolved_input {
            Some(pair) => pair,
            None => {
                let carrier_id = crate::qualification_path_carrier(types.clone(), root, path)?;
                let declared = exact_domain(domains.clone(), carrier_id, domain)?;
                (carrier_id, declared)
            }
        };
        if suffix.is_empty() && scalar::primitive_carrier(types.clone(), carrier_id).is_some() {
            scalar::refinement(types.clone(), declared)?;
            continue;
        }
        // A domain stated only by clauses, `[u8; 3]::Low requires
        // self[0] < 128`, governs no single write: a write inside it opens
        // the owning data type's invariant window, and the checker proves
        // the clauses again before the value is used (dependent_values.md,
        // "Invariant windows").
        if declared.byte_predicate.is_none()
            && declared.content_projection.is_none()
            && declared.establishment_routes.is_none()
            && declared.has_no_required_memberships()
        {
            continue;
        }
        if !matches!(
            suffix,
            [StructuralPathSegment::FixedIndex(_) | StructuralPathSegment::RuntimeIndex { .. }]
        ) {
            return None;
        }
        let carrier = types.find_declaration(carrier_id)?;
        let StructuralTypeShape::FixedArray { element, .. } = carrier.shape else {
            return None;
        };
        let byte = IntegerType::new(IntegerSign::Unsigned, 8).ok()?;
        if types.find_declaration(element)?.shape
            != StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(byte))
        {
            return None;
        }
        let declared =
            crate::byte_qualification_predicates_in(domains.clone(), carrier.id, &[domain])?;
        for predicate in declared.predicates() {
            predicates.insert(predicate);
        }
    }
    Some(predicates)
}

pub fn primitive_store_byte_predicates<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    additional_input: &[StructuralPathQualification],
    written: &[StructuralPathSegment],
) -> Option<ByteSequencePredicateSet> {
    enclosing_byte_predicates(
        types,
        domains,
        root,
        whole,
        projected,
        additional_input,
        written,
    )
}

fn exact_domain<'domain>(
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration>,
    carrier: StructuralTypeId,
    identity: StructuralDomainId,
) -> Option<&'domain StructuralDomainDeclaration> {
    let mut matching = domains.filter(|domain| domain.id == identity);
    let domain = matching.next()?;
    (matching.next().is_none() && domain.carrier == carrier).then_some(domain)
}

fn whole_scalar_domains<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    additional_input: &[StructuralPathQualification],
    written: &[StructuralPathSegment],
) -> Option<Vec<&'domain StructuralDomainDeclaration>> {
    if whole.is_empty() && projected.is_empty() {
        return Some(Vec::new());
    }
    let mut result = Vec::new();
    for (path, identity) in whole
        .iter()
        .map(|identity| (&[][..], *identity))
        .chain(projected.iter().map(|row| (row.path.as_ref(), row.domain)))
    {
        if path.len() != written.len() || !crate::structural_paths_may_overlap(path, written) {
            continue;
        }
        let resolved_input = match resolve_expiring_input_predicate(
            types.clone(),
            domains.clone(),
            root,
            path,
            identity,
            additional_input,
        ) {
            InputPredicateStatus::Expired => continue,
            InputPredicateStatus::Active(resolved) => resolved,
        };
        StructuralPathQualification::selected_suffix(path, written)?;
        let (carrier, resolved_domain) = match resolved_input {
            Some((carrier, domain)) => (carrier, Some(domain)),
            None => (
                crate::qualification_path_carrier(types.clone(), root, path)?,
                None,
            ),
        };
        if scalar::primitive_carrier(types.clone(), carrier).is_some() {
            let domain = match resolved_domain {
                Some(domain) => domain,
                None => exact_domain(domains.clone(), carrier, identity)?,
            };
            result.extend(scalar::required_domains(domains.clone(), domain)?);
        }
    }
    Some(result)
}

pub fn primitive_store_preserves_scalar_memberships<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    catalog: &terminal_psi::ScalarQualificationCatalog,
    root: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    additional_input: &[StructuralPathQualification],
    written: &[StructuralPathSegment],
    value: &terminal_psi::ValueDeclaration,
) -> bool {
    let Some(required) = whole_scalar_domains(
        types.clone(),
        domains.clone(),
        root,
        whole,
        projected,
        additional_input,
        written,
    ) else {
        return false;
    };
    let actual = if value.qualifications.is_empty() {
        &[][..]
    } else {
        let Some(set) = exactly_one(catalog.sets.iter(), |set| set.id == value.qualifications)
        else {
            return false;
        };
        set.domains.as_slice()
    };
    required.into_iter().all(|required| {
        required.establishment_routes.is_none()
            || scalar_domain_matches(
                types.clone(),
                domains.clone(),
                required,
                catalog,
                actual,
                value.scalar_type,
            )
    })
}

fn scalar_domain_matches<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    required: &'domain StructuralDomainDeclaration,
    catalog: &terminal_psi::ScalarQualificationCatalog,
    actual: &[semantic_vocabulary::ScalarDomainId],
    carrier: semantic_vocabulary::ScalarType,
) -> bool {
    let mut matching = catalog.domains.iter().filter(|domain| {
        domain.semantic_domain == required.semantic_domain && domain.carrier == carrier
    });
    let Some(domain) = matching.next() else {
        return false;
    };
    matching.next().is_none()
        && domain
            .missing_membership_requirements(&catalog.domains, actual)
            .is_some_and(|missing| missing.is_empty())
        && scalar::same_theory(types, domains, required, domain, catalog)
}

pub fn primitive_scalar_memberships<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    catalog: &terminal_psi::ScalarQualificationCatalog,
    destination: StructuralTypeId,
    value: &terminal_psi::ValueDeclaration,
) -> Option<Vec<StructuralDomainId>> {
    if scalar::primitive_carrier(types.clone(), destination)? != value.scalar_type {
        return None;
    }
    if value.qualifications.is_empty() {
        return Some(Vec::new());
    }
    let mut sets = catalog
        .sets
        .iter()
        .filter(|set| set.id == value.qualifications);
    let actual = sets.next()?.domains.as_slice();
    if sets.next().is_some() {
        return None;
    }
    let mut memberships = Vec::with_capacity(actual.len());
    for identity in actual {
        let declaration = exactly_one(catalog.domains.iter(), |domain| domain.id == *identity)?;
        if declaration.carrier != value.scalar_type {
            return None;
        }
        let mut matching = domains.clone().filter(|domain| {
            domain.carrier == destination && domain.semantic_domain == declaration.semantic_domain
        });
        let domain = matching.next()?;
        if matching.next().is_some()
            || !scalar_domain_matches(
                types.clone(),
                domains.clone(),
                domain,
                catalog,
                actual,
                value.scalar_type,
            )
        {
            return None;
        }
        memberships.push(domain.id);
    }
    if memberships.len() > 1 {
        memberships.sort_unstable();
        memberships.dedup();
    }
    Some(memberships)
}

enum InputPredicateStatus<'domain> {
    Expired, // Pure-predicate `additional_input` qualification that a write is allowed to drop.
    Active(Option<(StructuralTypeId, &'domain StructuralDomainDeclaration)>), // Still governs the write; carries already-resolved `(carrier, domain)` when checked.
}

fn resolve_expiring_input_predicate<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    membership: StructuralDomainId,
    additional: &[StructuralPathQualification],
) -> InputPredicateStatus<'domain> {
    if additional.is_empty()
        || !additional
            .iter()
            .any(|row| row.domain == membership && row.path.as_ref() == path)
    {
        return InputPredicateStatus::Active(None);
    }
    let Some(carrier) = crate::qualification_path_carrier(types, root, path) else {
        return InputPredicateStatus::Active(None);
    };
    let Some(declared) = exact_domain(domains, carrier, membership) else {
        return InputPredicateStatus::Active(None);
    };
    if declared.is_pure_predicate() {
        InputPredicateStatus::Expired
    } else {
        InputPredicateStatus::Active(Some((carrier, declared)))
    }
}
#[cfg(test)]
mod tests;

#[cfg(test)]
mod target_sum_tests {
    use super::*;
    use semantic_vocabulary::{
        BoundedIntegerType, ContentPlaceVersion, DomainSemanticId, IntegerSign, IntegerType,
        IntegerValue, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, LayoutApplicationId, StructuralDomainPredicate,
        StructuralFieldDeclaration, StructuralMultiplicity, StructuralSumStorage,
        TerminalIdentityIndex,
    };

    #[test]
    fn intrinsic_memberships_collects_target_sum_direct_field_restrictions() {
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u8_scalar = ScalarType::Integer(u8_type);
        let prim_id = StructuralTypeId::new(1).unwrap();
        let target_sum_id = StructuralTypeId::new(2).unwrap();
        let domain_id = StructuralDomainId::new(1).unwrap();
        let field_identity = TerminalIdentityIndex(10);
        let positive = StructuralFieldType::BoundedInteger(std::sync::Arc::new(
            BoundedIntegerType::new(
                u8_type,
                IntegerValue::Unsigned(1),
                IntegerValue::Unsigned(10),
            )
            .unwrap(),
        ));
        let types = [
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: prim_id,
                identity: TerminalIdentityIndex(1),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::PrimitiveScalar(u8_scalar),
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: target_sum_id,
                identity: TerminalIdentityIndex(2),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::TargetSum {
                    storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: Some(prim_id),
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: field_identity,
                        relevance: BindingRelevance::Relevant,
                        field_type: positive,
                        storage: None,
                    }],
                    cases: Vec::new(),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ];
        let subject = PlaceId::new(1).unwrap();
        let domains = [StructuralDomainDeclaration {
            id: domain_id,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(3),
            subject_identity: Default::default(),
            carrier: prim_id,
            complete_predicate_theory: true,
            predicate: Some(StructuralDomainPredicate {
                subject,
                proposition: Proposition::LessOrEqual(
                    ScalarTerm::Integer {
                        scalar_type: u8_type,
                        value: IntegerValue::Unsigned(1),
                    },
                    ScalarTerm::IntegerField {
                        version: ContentPlaceVersion::Current,
                        root: subject,
                        path: Vec::new(),
                        scalar_type: u8_type,
                    },
                ),
            }),
            byte_predicate: None,
            content_projection: None,
            establishment_routes: None,
            required_memberships: Some(Vec::new()),
            access_policy: None,
        }];
        let prepared = IntrinsicMemberships::prepare(types.iter(), domains.iter());
        assert!(prepared.entails(
            types.iter(),
            target_sum_id,
            &[StructuralPathSegment::Field(field_identity)],
            domain_id,
        ));
        assert!(!prepared.entails(types.iter(), target_sum_id, &[], domain_id));
    }
}
