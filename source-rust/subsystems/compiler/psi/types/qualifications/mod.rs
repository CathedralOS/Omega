// Structural and scalar domain qualifications in `Psi`. A domain attaches
// logical predicates, issuer restrictions (`establishment_routes`), content
// projections, and/or access policies to a carrier type without changing its
// runtime representation.
//
// `establishment_routes` uses a deliberate three-state Option: `None` imposes
// no issuer restriction (a pure predicate domain if nothing else restricts it),
// `Some([])` permits nobody, and `Some(routes)` limits establishment to the
// listed callables or boundary requirements. `StructuralPathQualification`
// projects and restores memberships along field/element paths while refusing to
// restore an ancestor membership from a descendant write. Transitive
// requirement-closure walks live in `requirements.rs`, and scalar-side tables
// and numeric entry ranges live in `scalar.rs`.

//! Domain declarations and qualifications on structural and scalar values.

mod requirements;
mod scalar;
pub use scalar::{
    ScalarDomainDeclaration, ScalarDomainEstablishmentRoute, ScalarDomainPredicate,
    ScalarFieldQualification, ScalarFloatRange, ScalarIntegerRange, ScalarPrimitiveQualification,
    ScalarQualificationCatalog, ScalarQualificationCoercion, ScalarQualificationSet,
    ScalarReturnOrigin, ScalarReturnQualification, ScalarReturnSite,
};

use crate::StructuralPathSegment;
use crate::TerminalIdentityIndex;
use record_storage::{Record, RecordError, RecordReader, RecordWriter};
use semantic_vocabulary::{
    ContentAlgebra, ContentProjectionExpression, ContentProjectionIdentity, DomainSemanticId,
    StructuralDomainId, StructuralTypeId,
};
use std::sync::Arc;

/// Keep the same plan while linking its descriptions to this module's
/// checked fields and functions. Erased fields keep their description
/// but have no storage path. These links supply no backing by themselves.
pub type StructuralDomainAccessPlan = access_admission::AccessPlan<
    (
        schema_reflection::SchemaNodeHandle,
        Option<Vec<StructuralPathSegment>>,
    ),
    (
        schema_reflection::CallableDescription,
        StructuralEstablishmentRoute,
    ),
>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralDomainDeclaration {
    pub required_memberships: Option<Vec<DomainSemanticId>>,
    pub complete_predicate_theory: bool,
    pub predicate: Option<StructuralDomainPredicate>,
    pub id: StructuralDomainId,
    pub semantic_domain: DomainSemanticId,
    pub identity: TerminalIdentityIndex,
    pub carrier: StructuralTypeId,
    /// Identity of the complete type selected by this domain, including
    /// lifetime and static arguments. The storage type can erase these
    /// details and cannot stand in for them.
    pub subject_identity: TerminalIdentityIndex,
    pub content_projection: Option<StructuralContentProjection>,
    pub byte_predicate: Option<crate::ByteSequencePredicate>,
    /// None adds no issuer restriction; Some(empty) permits nobody.
    /// This is separate from predicate truth and backing authority.
    pub establishment_routes: Option<Vec<StructuralEstablishmentRoute>>,
    /// Returned rules are independent of predicates and issuance.
    /// They require exact field/caller checks and backing supply.
    pub access_policy: Option<StructuralDomainAccessPlan>,
}

#[cfg(test)]
mod issuer_choice_tests {
    use super::*;

    // Both choices have zero alternative routes, but only an absent
    // issuer restriction can be treated as a pure predicate domain.
    #[test]
    fn explicit_empty_issuance_is_not_an_unrestricted_predicate() {
        let mut domain = StructuralDomainDeclaration {
            subject_identity: Default::default(),
            access_policy: None,
            required_memberships: Some(Vec::new()),
            complete_predicate_theory: true,
            predicate: None,
            id: StructuralDomainId::new(1).unwrap(),
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            carrier: StructuralTypeId::new(1).unwrap(),
            content_projection: None,
            byte_predicate: None,
            establishment_routes: None,
        };
        assert!(domain.is_pure_predicate());
        domain.establishment_routes = Some(Vec::new());
        assert!(!domain.is_pure_predicate());
        assert!(!domain.authorizes_boundary_requirement(TerminalIdentityIndex(2), None));
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralDomainPredicate {
    pub subject: semantic_vocabulary::PlaceId,
    pub proposition: semantic_vocabulary::Proposition,
}

impl StructuralDomainDeclaration {
    pub fn is_pure_predicate(&self) -> bool {
        self.complete_predicate_theory
            && self.has_no_required_memberships()
            && self.establishment_routes.is_none()
            && self.content_projection.is_none()
            && self
                .access_policy
                .as_ref()
                .is_none_or(|plan| plan.issuance.is_none() && !plan.has_operation_rules())
    }

    pub fn carrier_qualified_identity(family: &str, carrier_identity: &str) -> String {
        format!(
            "{}:{family}@{}:{carrier_identity}",
            family.len(),
            carrier_identity.len()
        )
    }

    /// Read length-framed components in emission order. Delimiters inside a
    /// family or a carrier are data, including a carrier-shaped family suffix.
    pub fn carrier_qualified_family<'text>(
        identity: &'text str,
        expected_carrier: &str,
    ) -> Option<&'text str> {
        fn component(text: &str) -> Option<(&str, &str)> {
            let digits = text.bytes().take_while(u8::is_ascii_digit).count();
            let (length, framed) = text.split_at_checked(digits)?;
            // Reject leading zeros (including "0:...") so every component has one canonical framing.
            if length.as_bytes().first() == Some(&b'0') || framed.as_bytes().first() != Some(&b':')
            {
                return None;
            }
            framed
                .get(1..)?
                .split_at_checked(length.parse::<usize>().ok()?)
        }
        let (family, rest) = component(identity)?;
        if rest.as_bytes().first() != Some(&b'@') {
            return None;
        }
        let (carrier, trailing) = component(rest.get(1..)?)?;
        (trailing.is_empty() && carrier == expected_carrier).then_some(family)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StructuralEstablishmentRoute {
    CheckedRequirement {
        declaration: crate::NominalDeclarationIdentity,
        requirement_identity: TerminalIdentityIndex,
    },
    ExactMachine {
        declaration: crate::NominalDeclarationIdentity,
        machine_identity: TerminalIdentityIndex,
    },
    BoundaryRequirement {
        declaration: crate::NominalDeclarationIdentity,
        requirement_identity: TerminalIdentityIndex,
    },
}

impl StructuralEstablishmentRoute {
    pub const fn identity(&self) -> TerminalIdentityIndex {
        match self {
            Self::CheckedRequirement {
                requirement_identity,
                ..
            }
            | Self::BoundaryRequirement {
                requirement_identity,
                ..
            } => *requirement_identity,
            Self::ExactMachine {
                machine_identity, ..
            } => *machine_identity,
        }
    }

    pub const fn declaration(&self) -> &crate::NominalDeclarationIdentity {
        match self {
            Self::CheckedRequirement { declaration, .. }
            | Self::BoundaryRequirement { declaration, .. }
            | Self::ExactMachine { declaration, .. } => declaration,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ResultQualificationEstablishment {
    pub domain: StructuralDomainId,
    pub route: u32,
}

/// `value as +D` or `value as -D` on a structural value: the one
/// successor argument, at `argument_ordinal` of `edge`, whose fresh
/// destination parameter carries a different whole-value domain set
/// than its source place. The change strictly adds or strictly erases
/// whole-value memberships; projected memberships pass unchanged.
/// Each added domain with issuer routes names the route the enclosing
/// callable establishes it by; erasure and route-free additions carry
/// none. An ordinary transfer never implies a change.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralQualificationChange {
    pub machine: semantic_vocabulary::MachineId,
    pub edge: semantic_vocabulary::EdgeId,
    pub argument_ordinal: u32,
    pub source: semantic_vocabulary::PlaceId,
    pub destination: semantic_vocabulary::PlaceId,
    pub establishments: Vec<ResultQualificationEstablishment>,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralContentProjection {
    pub identity: ContentProjectionIdentity,
    pub algebra: ContentAlgebra,
    pub expression: ContentProjectionExpression,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructuralPathQualification {
    /// A projection is immutable once the declaration is formed. A target
    /// placement and its semantic parameter can then share the same path.
    pub path: Arc<[StructuralPathSegment]>,
    pub domain: StructuralDomainId,
}

// Write the path by value. Whether equal paths share an allocation must not
// affect the recorded declaration or require a shared-identity lookup.
impl Record for StructuralPathQualification {
    fn write(&self, output: &mut RecordWriter) -> Result<(), RecordError> {
        output.record(|output| {
            output.record(|output| {
                output.sequence(self.path.len())?;
                StructuralPathSegment::write_slice(&self.path, output)
            })?;
            self.domain.write(output)
        })
    }

    fn read<C>(input: &mut RecordReader<'_, C>) -> Result<Self, RecordError> {
        input.record(|input| {
            Ok(Self {
                path: input.record(|input| {
                    let len = input.sequence::<StructuralPathSegment>()?;
                    let allocation = std::alloc::Layout::array::<StructuralPathSegment>(len)
                        .ok()
                        .and_then(record_storage::shared_allocation_bytes)
                        .ok_or_else(|| input.error("qualification path allocation overflow"))?;
                    input.allocate(allocation)?;
                    StructuralPathSegment::read_arc_slice(len, input)
                })?,
                domain: StructuralDomainId::read(input)?,
            })
        })
    }
}

impl StructuralPathQualification {
    pub fn is_element_membership(&self) -> bool {
        matches!(self.path.first(), Some(StructuralPathSegment::AllElements))
    }
    pub fn selected_suffix<'a>(
        declared: &'a [StructuralPathSegment],
        selected: &[StructuralPathSegment],
    ) -> Option<&'a [StructuralPathSegment]> {
        if declared.len() < selected.len() {
            return None;
        }
        declared
            .iter()
            .zip(selected)
            .all(|(row, selection)| {
                row == selection
                    || matches!(
                        (row, selection),
                        (
                            StructuralPathSegment::AllElements,
                            StructuralPathSegment::FixedIndex(_)
                                | StructuralPathSegment::RuntimeIndex { .. }
                        )
                    )
            })
            .then_some(&declared[selected.len()..])
    }

    /// Replacing a descendant cannot restore a membership on a strict ancestor.
    pub fn is_selection_restorable(
        whole: &[StructuralDomainId],
        projected: &[Self],
        path: &[StructuralPathSegment],
    ) -> bool {
        if path.is_empty() {
            return true;
        }
        whole.is_empty()
            && !projected.iter().any(|row| {
                row.path.len() < path.len()
                    && Self::selected_suffix(&row.path, &path[..row.path.len()]).is_some()
            })
    }

    pub fn select_restorable(
        whole: &[StructuralDomainId],
        projected: &[Self],
        path: &[StructuralPathSegment],
    ) -> Option<(Vec<StructuralDomainId>, Vec<Self>)> {
        Self::is_selection_restorable(whole, projected, path)
            .then(|| Self::select(whole, projected, path))
    }

    pub fn append_under(
        whole: &[StructuralDomainId],
        projected: &[Self],
        prefix: &[StructuralPathSegment],
        destination: &mut Vec<Self>,
    ) {
        destination.reserve(whole.len() + projected.len());
        if !whole.is_empty() {
            let path = Arc::<[StructuralPathSegment]>::from(prefix);
            destination.extend(whole.iter().map(|&domain| Self {
                path: Arc::clone(&path),
                domain,
            }));
        }
        if prefix.is_empty() {
            destination.extend_from_slice(projected);
            return;
        }
        for row in projected {
            let mut path = Vec::with_capacity(prefix.len() + row.path.len());
            path.extend_from_slice(prefix);
            path.extend_from_slice(&row.path);
            destination.push(Self {
                path: path.into(),
                domain: row.domain,
            });
        }
    }

    pub fn select(
        whole: &[StructuralDomainId],
        projected: &[Self],
        path: &[StructuralPathSegment],
    ) -> (Vec<StructuralDomainId>, Vec<Self>) {
        let mut qualifications = if path.is_empty() {
            whole.to_vec()
        } else {
            Vec::new()
        };
        let mut descendants = Vec::new();
        for row in projected {
            if let Some(suffix) = Self::selected_suffix(&row.path, path) {
                if suffix.is_empty() {
                    qualifications.push(row.domain);
                } else if path.is_empty() {
                    descendants.push(row.clone());
                } else {
                    descendants.push(Self {
                        path: suffix.into(),
                        domain: row.domain,
                    });
                }
            }
        }
        if qualifications.len() > 1 {
            if !qualifications.is_sorted() {
                qualifications.sort_unstable();
            }
            qualifications.dedup();
        }
        if descendants.len() > 1 {
            if !descendants.is_sorted() {
                descendants.sort_unstable();
            }
            descendants.dedup();
        }
        (qualifications, descendants)
    }
}

#[cfg(test)]
mod path_tests {
    use super::*;
    use record_storage::{RecordLimits, decode, encode};

    #[test]
    fn projections_share_paths_and_record_them_by_value() {
        let domains = [1, 2].map(|id| StructuralDomainId::new(id).unwrap());
        let path = [
            StructuralPathSegment::FixedIndex(7),
            StructuralPathSegment::Referent,
        ];
        let mut rows = Vec::new();
        StructuralPathQualification::append_under(&domains, &[], &path, &mut rows);
        assert!(Arc::ptr_eq(&rows[0].path, &rows[1].path));

        let (_, copied) = StructuralPathQualification::select(&[], &rows, &[]);
        assert!(Arc::ptr_eq(&rows[0].path, &copied[0].path));
        let (_, nested) = StructuralPathQualification::select(&[], &rows, &path[..1]);
        assert_eq!(nested[0].path.as_ref(), &path[1..]);
        assert_eq!(rows[0].path.as_ref(), &path);

        let limits = RecordLimits::default();
        let by_value: Vec<_> = domains.map(|id| (path.to_vec(), id)).into();
        let bytes = encode(&by_value, limits).unwrap();
        assert_eq!(encode(&rows, limits).unwrap(), bytes);
        assert_eq!(
            decode::<Vec<StructuralPathQualification>>(&bytes, limits).unwrap(),
            rows
        );
    }
}
