// Boundary value carriers and runtime storage-place keys shared across the
// interpreter's embedding and storage layers.
//
// We represent flat aggregate payloads (`TerminalAggregateValue`) as a
// structural type ID, an optional active sum case, and an ordered list of
// canonical leaf paths paired with their logical and stored scalar carriers.
// Inside an active execution, every structural location is addressed by a
// `StructuralRuntimePlace` (`opaque_identity` plus `StructuralPathSegment`
// path). Because a sum case's payload fields can reuse field IDs that also
// appear as record members on the same parent type, field-keyed storage tables
// split keys by `StructuralFieldNamespace` (`Member` vs. `CasePayload`) rather
// than flattening them into one namespace.
//
// This module defines the value carriers and key types only; aggregate schema
// validation and leaf planning live in `aggregates.rs`, and the backing tables
// indexed by these keys live under `crate::storage`.

use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
use terminal_psi::StructuralPathSegment;

pub use terminal_semantics::entry_values::{TerminalScalarValue, TerminalStructuralValue};

pub(crate) fn scalar_contents(value: TerminalScalarValue) -> crate::TerminalStorageContents {
    let stored_scalar = value.scalar_type();
    crate::TerminalStorageContents::Scalar {
        value,
        stored_scalar,
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct TerminalAggregateValue {
    pub structural_type: StructuralTypeId,
    pub result_case: Option<StructuralCaseId>, // `Some` only for sum results; field paths are relative to this case.
    pub fields: Vec<crate::TerminalBoundaryStorageValue>, // Complete, ordered leaf payloads matching the declared schema.
}

impl TerminalAggregateValue {
    /// Plain scalar adapters have the same logical and stored carrier.
    /// Adapters with a packed representation retain its exact stored
    /// carrier directly in the canonical field contents instead.
    pub fn from_scalars(
        structural_type: StructuralTypeId,
        result_case: Option<StructuralCaseId>,
        fields: Vec<(
            Vec<semantic_vocabulary::CanonicalStructuralPathSegment>,
            TerminalScalarValue,
        )>,
    ) -> Self {
        Self {
            structural_type,
            result_case,
            fields: fields
                .into_iter()
                .map(|(path, value)| crate::TerminalBoundaryStorageValue {
                    path,
                    contents: scalar_contents(value),
                })
                .collect(),
        }
    }

    /// Payload paths are relative to the active outer case. A contract uses
    /// the full path from the result place, including that case selection.
    pub(crate) fn case_at_path(
        &self,
        path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
    ) -> Option<StructuralCaseId> {
        use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
        if path.is_empty() {
            return self.result_case;
        }
        let payload = match self.result_case {
            Some(case) => path.strip_prefix(&[Path::Case(case)])?,
            None => path,
        };
        self.fields.iter().find_map(|field| match field.contents {
            crate::TerminalStorageContents::Case(case) if field.path == payload => Some(case),
            crate::TerminalStorageContents::Scalar { .. }
            | crate::TerminalStorageContents::Case(_)
            | crate::TerminalStorageContents::Bytes(_)
            | crate::TerminalStorageContents::Elements { .. } => None,
        })
    }

    pub(crate) fn canonical_contents(&self) -> Vec<crate::TerminalBoundaryStorageValue> {
        use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
        let Some(case) = self.result_case else {
            return self.fields.clone();
        };
        let mut contents = Vec::with_capacity(self.fields.len() + 1);
        contents.push(crate::TerminalBoundaryStorageValue {
            path: Vec::new(),
            contents: crate::TerminalStorageContents::Case(case),
        });
        contents.extend(self.fields.iter().map(|field| {
            let mut path = Vec::with_capacity(field.path.len() + 1);
            path.push(Path::Case(case));
            path.extend_from_slice(&field.path);
            crate::TerminalBoundaryStorageValue {
                path,
                contents: field.contents.clone(),
            }
        }));
        contents
    }
}

pub(crate) mod aggregates;

pub(crate) use aggregates::AggregatePlan;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TerminalStructuralBooleanFieldValue {
    pub argument_index: u32,
    pub path: Vec<StructuralPathSegment>,
    pub field: StructuralFieldId,
    pub value: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TerminalStructuralPrimitiveValue {
    pub argument_index: u32,
    pub value: TerminalScalarValue,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, record_storage::Record)]
pub(crate) struct StructuralRuntimePlace {
    pub(crate) opaque_identity: u64, // Unique allocation or minted-value root ID within an execution.
    pub(crate) path: Vec<StructuralPathSegment>, // Projection path from that root to the addressed sub-place.
}

impl StructuralRuntimePlace {
    pub(crate) fn has_prefix_in<V>(
        rows: &crate::storage::flat_ordered_map::FlatOrderedMap<Self, V>,
        opaque_identity: u64,
        path: &[StructuralPathSegment],
    ) -> bool {
        Self::nearest_prefix_in(rows, opaque_identity, path).is_some()
    }

    /// Return the exact place or its deepest stored ancestor on the same root.
    pub(crate) fn nearest_prefix_in<'rows, V>(
        rows: &'rows crate::storage::flat_ordered_map::FlatOrderedMap<Self, V>,
        opaque_identity: u64,
        path: &[StructuralPathSegment],
    ) -> Option<(&'rows Self, &'rows V)> {
        // Paths sort after their own prefixes. Walking a small map backwards
        // therefore finds the nearest ancestor first without probing each depth.
        if rows.len() <= path.len() {
            return rows.iter().rev().find(|(key, _)| {
                key.opaque_identity == opaque_identity && path.starts_with(&key.path)
            });
        }

        // For larger maps, probe ancestors directly on the borrowed slice with
        // zero heap allocation.
        let mut prefix_len = path.len();
        loop {
            if let Some(entry) = rows.get_key_value_by(|existing| {
                crate::storage::flat_ordered_map::cmp_runtime_place(
                    existing,
                    opaque_identity,
                    &path[..prefix_len],
                )
            }) {
                return Some(entry);
            }
            prefix_len = prefix_len.checked_sub(1)?;
        }
    }
}

// Sum-case payloads share their parent sum's storage home, so strip a trailing
// `Case` segment when addressing the enclosing storage root.
pub(crate) fn structural_storage_path(path: &[StructuralPathSegment]) -> &[StructuralPathSegment] {
    match path.split_last() {
        Some((StructuralPathSegment::Case(_), parent)) => parent,
        _ => path,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum StructuralFieldNamespace {
    Member,
    CasePayload,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct StructuralScalarRuntimeField {
    pub(crate) parent: StructuralRuntimePlace,
    pub(crate) namespace: StructuralFieldNamespace,
    pub(crate) field: StructuralFieldId,
}

impl StructuralScalarRuntimeField {
    pub(crate) fn member(parent: StructuralRuntimePlace, field: StructuralFieldId) -> Self {
        Self {
            parent,
            namespace: StructuralFieldNamespace::Member,
            field,
        }
    }

    pub(crate) fn case_payload(parent: StructuralRuntimePlace, field: StructuralFieldId) -> Self {
        Self {
            parent,
            namespace: StructuralFieldNamespace::CasePayload,
            field,
        }
    }

    pub(crate) fn relocated(&self, parent: StructuralRuntimePlace) -> Self {
        Self {
            parent,
            namespace: self.namespace,
            field: self.field,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct StructuralByteSequenceRuntimeField {
    pub(crate) parent: StructuralRuntimePlace,
    pub(crate) namespace: StructuralFieldNamespace,
    pub(crate) field: StructuralFieldId,
}

impl StructuralByteSequenceRuntimeField {
    pub(crate) fn relocated(&self, parent: StructuralRuntimePlace) -> Self {
        Self {
            parent,
            namespace: self.namespace,
            field: self.field,
        }
    }
}

impl StructuralFieldNamespace {
    pub(crate) fn for_carrier(path: &[StructuralPathSegment]) -> Self {
        if matches!(path.last(), Some(StructuralPathSegment::Case(_))) {
            Self::CasePayload
        } else {
            Self::Member
        }
    }
}

impl From<&TerminalStructuralValue> for StructuralRuntimePlace {
    fn from(value: &TerminalStructuralValue) -> Self {
        Self {
            opaque_identity: value.opaque_identity,
            path: value.path.clone(),
        }
    }
}

pub(crate) fn scalar_from_view(
    target: semantic_vocabulary::ScalarType,
    viewed: terminal_semantics::ScalarViewValue,
) -> Result<TerminalScalarValue, crate::boundary::errors::TerminalInterpretError> {
    use semantic_vocabulary::ScalarType;
    use terminal_semantics::ScalarViewValue;
    match (target, viewed) {
        (ScalarType::Boolean, ScalarViewValue::Boolean(value)) => {
            Ok(TerminalScalarValue::Boolean(value))
        }
        (ScalarType::Integer(scalar_type), ScalarViewValue::Integer(value)) => {
            Ok(TerminalScalarValue::Integer { scalar_type, value })
        }
        (ScalarType::IeeeFloat(_), ScalarViewValue::IeeeFloat(value)) => {
            Ok(TerminalScalarValue::IeeeFloat(value))
        }
        _ => Err(crate::boundary::errors::malformed()),
    }
}

pub(crate) fn scalar_view_value(
    value: &TerminalScalarValue,
) -> Result<terminal_semantics::ScalarViewValue, crate::boundary::errors::TerminalInterpretError> {
    use crate::boundary::errors::{host_address_mixed, malformed, undetermined_nan_bits};
    use terminal_semantics::ScalarViewValue;
    match value {
        TerminalScalarValue::Callable { .. } | TerminalScalarValue::WideInteger { .. } => {
            Err(malformed())
        }
        TerminalScalarValue::HostAddress { .. } => Err(host_address_mixed()),
        TerminalScalarValue::BooleanBits(value, _) => Ok(ScalarViewValue::Boolean(*value)),
        TerminalScalarValue::Integer { value, .. } => Ok(ScalarViewValue::Integer(*value)),
        TerminalScalarValue::IeeeFloat(value) => Ok(ScalarViewValue::IeeeFloat(*value)),
        TerminalScalarValue::UndeterminedNaN(_) => Err(undetermined_nan_bits()),
    }
}

#[cfg(test)]
mod scalar_aggregate_tests {
    use super::*;
    use semantic_vocabulary::{IntegerType, IntegerValue, ScalarType};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
    };

    #[test]
    fn byte_storage_prefix_matches_only_the_same_root_and_path() {
        use StructuralPathSegment::FixedIndex;
        let key = |id, path: Vec<_>| StructuralRuntimePlace {
            opaque_identity: id,
            path,
        };
        let mut rows = crate::storage::flat_ordered_map::FlatOrderedMap::new();
        rows.insert(key(7, vec![FixedIndex(2)]), ());
        let path = [FixedIndex(2), FixedIndex(3)];
        for id in 10..16 {
            for identity in [7, 8] {
                for probe in [&path[..], &path[..1], &path[..0], &path[1..]] {
                    let expected = rows
                        .keys()
                        .any(|row| row.opaque_identity == identity && probe.starts_with(&row.path));
                    assert_eq!(
                        StructuralRuntimePlace::has_prefix_in(&rows, identity, probe),
                        expected
                    );
                }
            }
            rows.insert(key(id, Vec::new()), ());
        }
        rows.insert(key(8, Vec::new()), ());
        assert!(StructuralRuntimePlace::has_prefix_in(&rows, 8, &path));
    }

    #[test]
    fn nearest_prefix_skips_siblings_and_unrelated_roots_in_both_searches() {
        use StructuralPathSegment::FixedIndex;
        let place = |opaque_identity, path| StructuralRuntimePlace {
            opaque_identity,
            path,
        };
        let path = [FixedIndex(2), FixedIndex(3), FixedIndex(4), FixedIndex(5)];
        let mut rows = crate::storage::flat_ordered_map::FlatOrderedMap::from([
            (place(7, Vec::new()), 10),
            (place(7, path[..2].to_vec()), 20),
            (
                place(7, vec![FixedIndex(2), FixedIndex(3), FixedIndex(6)]),
                30,
            ),
            (place(8, path.to_vec()), 40),
        ]);
        for extra_identity in [9, 10] {
            let (owner, value) =
                StructuralRuntimePlace::nearest_prefix_in(&rows, 7, &path).unwrap();
            assert_eq!(owner.path, path[..2]);
            assert_eq!(*value, 20);
            rows.insert(place(extra_identity, Vec::new()), 50);
        }
        let lookup = |identity, probe: &[StructuralPathSegment]| {
            StructuralRuntimePlace::nearest_prefix_in(&rows, identity, probe)
                .map(|(_, value)| *value)
        };
        assert_eq!(lookup(7, &path[..1]), Some(10));
        assert_eq!(lookup(7, &path[..2]), Some(20));
        assert_eq!(lookup(8, &path), Some(40));
        assert_eq!(lookup(8, &path[..2]), None);
    }

    fn integer() -> IntegerType {
        IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64).unwrap()
    }
    fn declaration() -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: StructuralTypeId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: (1..=2)
                    .map(|id| StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(id).unwrap(),
                        identity: TerminalIdentityIndex(id as u32),
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(integer())),
                        storage: None,
                    })
                    .collect(),
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
        }
    }
    fn payload() -> TerminalAggregateValue {
        TerminalAggregateValue::from_scalars(
            StructuralTypeId::new(1).unwrap(),
            None,
            (1..=2)
                .map(|id| {
                    (
                        vec![semantic_vocabulary::CanonicalStructuralPathSegment::Field(
                            StructuralFieldId::new(id).unwrap(),
                        )],
                        TerminalScalarValue::Integer {
                            scalar_type: integer(),
                            value: IntegerValue::Signed(-(id as i128)),
                        },
                    )
                })
                .collect(),
        )
    }
    #[test]
    fn scalar_record_requires_complete_ordered_typed_fields() {
        let record_declaration = declaration();
        let record_payload = payload();
        assert!(
            record_payload
                .validate_scalar_against(&record_declaration, |_| None)
                .is_ok()
        );
        let mut bad = record_payload.clone();
        bad.fields.swap(0, 1);
        assert!(
            bad.validate_scalar_against(&record_declaration, |_| None)
                .is_err()
        );
        let mut bad = record_payload.clone();
        bad.fields.pop();
        assert!(
            bad.validate_scalar_against(&record_declaration, |_| None)
                .is_err()
        );
        let mut bad = record_payload.clone();
        bad.fields.push(record_payload.fields[0].clone());
        assert!(
            bad.validate_scalar_against(&record_declaration, |_| None)
                .is_err()
        );
        let mut bad = record_payload.clone();
        bad.fields[0].contents =
            crate::boundary::values::scalar_contents(TerminalScalarValue::Boolean(true));
        assert!(
            bad.validate_scalar_against(&record_declaration, |_| None)
                .is_err()
        );
        let mut bad = record_payload.clone();
        bad.fields[0].contents =
            crate::boundary::values::scalar_contents(TerminalScalarValue::Integer {
                scalar_type: integer(),
                value: IntegerValue::Signed(i128::MAX),
            });
        assert!(
            bad.validate_scalar_against(&record_declaration, |_| None)
                .is_err()
        );
        let mut bad = record_payload.clone();
        bad.structural_type = StructuralTypeId::new(2).unwrap();
        assert!(
            bad.validate_scalar_against(&record_declaration, |_| None)
                .is_err()
        );
    }
    #[test]
    fn scalar_storage_keeps_the_declared_carrier_and_rejects_overflow() {
        let mut declaration = declaration();
        let stored = ScalarType::Integer(
            IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 8).unwrap(),
        );
        let StructuralTypeShape::Record { fields, .. } = &mut declaration.shape else {
            unreachable!()
        };
        fields[0].storage = Some(semantic_vocabulary::AuthoredFieldStorage::Scalar {
            byte_offset: 0,
            stored_scalar: Some(stored),
        });
        let mut value = payload();
        assert!(
            value
                .validate_scalar_against(&declaration, |_| None)
                .is_err()
        );
        value
            .set_declared_scalar_storage(&declaration, |_| None)
            .unwrap();
        value
            .validate_scalar_against(&declaration, |_| None)
            .unwrap();
        let crate::TerminalStorageContents::Scalar { stored_scalar, .. } = value.fields[0].contents
        else {
            panic!("a scalar field")
        };
        assert_eq!(stored_scalar, stored);
        value.fields[0].contents = crate::TerminalStorageContents::Scalar {
            value: TerminalScalarValue::Integer {
                scalar_type: integer(),
                value: IntegerValue::Signed(-129),
            },
            stored_scalar: stored,
        };
        assert!(
            value
                .validate_scalar_against(&declaration, |_| None)
                .is_err()
        );
        assert!(
            value
                .set_declared_scalar_storage(&declaration, |_| None)
                .is_err()
        );
    }

    #[test]
    fn record_and_sum_discriminators_cannot_be_interchanged() {
        let record = declaration();
        let record_payload = payload();
        let case = StructuralCaseId::new(1).unwrap();
        let mut tagged = record_payload.clone();
        tagged.result_case = Some(case);
        assert!(tagged.validate_scalar_against(&record, |_| None).is_err());
        let StructuralTypeShape::Record { fields, .. } = record.shape.clone() else {
            unreachable!()
        };
        let mut sum = record;
        sum.shape = StructuralTypeShape::Sum {
            cases: vec![terminal_psi::StructuralCaseDeclaration {
                declaration_identity: Default::default(),
                id: case,
                identity: TerminalIdentityIndex(3),
                fields,
            }],
        };
        assert!(
            record_payload
                .validate_scalar_against(&sum, |_| None)
                .is_err()
        );
        assert!(tagged.validate_scalar_against(&sum, |_| None).is_ok());
        tagged.result_case = Some(StructuralCaseId::new(2).unwrap());
        assert!(tagged.validate_scalar_against(&sum, |_| None).is_err());
    }
    #[test]
    fn nested_scalar_record_binds_complete_containing_paths() {
        use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
        let mut child = declaration();
        child.id = StructuralTypeId::new(2).unwrap();
        let mut root = declaration();
        let terminal_psi::StructuralTypeShape::Record { fields, .. } = &mut root.shape else {
            unreachable!()
        };
        fields.truncate(1);
        fields[0].field_type = terminal_psi::StructuralFieldType::Structural(child.id);
        let mut value = payload();
        for field in &mut value.fields {
            field
                .path
                .insert(0, Path::Field(StructuralFieldId::new(1).unwrap()));
        }
        let lookup = |identity| (identity == child.id).then_some(&child);
        assert!(value.validate_scalar_against(&root, lookup).is_ok());
        assert!(value.validate_scalar_against(&root, |_| None).is_err());
        let mut flat = value.clone();
        for field in &mut flat.fields {
            field.path.remove(0);
        }
        assert!(flat.validate_scalar_against(&root, lookup).is_err());
        let mut changed = value.clone();
        changed.fields[0].path[0] = Path::Field(StructuralFieldId::new(2).unwrap());
        assert!(changed.validate_scalar_against(&root, lookup).is_err());
        let mut missing = value.clone();
        missing.fields.pop();
        assert!(missing.validate_scalar_against(&root, lookup).is_err());
        let mut repeated = value.clone();
        repeated.fields[1] = repeated.fields[0].clone();
        assert!(repeated.validate_scalar_against(&root, lookup).is_err());
        let terminal_psi::StructuralTypeShape::Record { fields, .. } = &mut child.shape else {
            unreachable!()
        };
        fields.clear();
        value.fields.clear();
        assert!(
            value
                .validate_scalar_against(&root, |identity| (identity == child.id).then_some(&child))
                .is_ok()
        );
        let terminal_psi::StructuralTypeShape::Record { fields, .. } = &mut child.shape else {
            unreachable!()
        };
        let terminal_psi::StructuralTypeShape::Record {
            fields: root_fields,
            ..
        } = &root.shape
        else {
            unreachable!()
        };
        fields.push(root_fields[0].clone());
        assert!(
            value
                .validate_scalar_against(&root, |identity| (identity == child.id).then_some(&child))
                .is_err()
        );
    }
}
