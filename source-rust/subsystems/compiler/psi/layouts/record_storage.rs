// Target-resolved foreign boundary record storage, opaque carrier lookup, and the `RecordStorageResolver` query trait.

use crate::{
    LayoutApplicationId, StructuralFieldType, StructuralSumStorage, TargetLayoutRealization,
    TerminalModule,
};
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, ScalarApplicationId, ScalarType, StructuralTypeId,
};

pub struct ForeignRecordStorage<'module> {
    pub storage: Option<semantic_vocabulary::AuthoredRecordStorage>,
    // `Some` overrides every live field from the target realization; `None` defers to each field's own declaration storage.
    fields: Option<&'module [crate::TargetLayoutFieldStorage]>,
}

impl ForeignRecordStorage<'_> {
    pub fn field(
        &self,
        field: &crate::StructuralFieldDeclaration,
    ) -> Result<Option<semantic_vocabulary::AuthoredFieldStorage>, String> {
        self.field_ref(field).map(|storage| storage.cloned())
    }

    /// Borrow the target override or, for ordinary records, the declaration's storage.
    pub fn field_ref<'storage>(
        &'storage self,
        field: &'storage crate::StructuralFieldDeclaration,
    ) -> Result<Option<&'storage semantic_vocabulary::AuthoredFieldStorage>, String> {
        let Some(fields) = self.fields else {
            return Ok(field.storage.as_ref());
        };
        let mut matches = fields
            .iter()
            .filter(|candidate| candidate.field == field.id);
        let selected = matches
            .next()
            .ok_or("target boundary layout omitted a live field")?;
        if matches.next().is_some() {
            return Err("target boundary layout repeats a live field".into());
        }
        Ok(Some(&selected.storage))
    }
}

pub fn foreign_record_storage<'module>(
    module: &'module TerminalModule,
    record: StructuralTypeId,
    storage: crate::StructuralRecordStorage,
    target: &str,
) -> Result<ForeignRecordStorage<'module>, String> {
    use crate::StructuralRecordStorage;
    match storage {
        StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily => {
            Ok(ForeignRecordStorage {
                storage: None,
                fields: None,
            })
        }
        StructuralRecordStorage::Authored(storage) => Ok(ForeignRecordStorage {
            storage: Some(storage),
            fields: None,
        }),
        StructuralRecordStorage::TargetLayout(application) => {
            let mut app_matches = module
                .layouts
                .target_layout_applications
                .iter()
                .filter(|candidate| candidate.id == application && candidate.record == record);
            let application = app_matches
                .next()
                .ok_or("boundary record has no exact target layout application")?;
            if app_matches.next().is_some() {
                return Err("boundary record has duplicate target layout applications".into());
            }
            let mut row_matches = application
                .realizations
                .iter()
                .filter(|row| row.target.as_ref() == target);
            let row = row_matches
                .next()
                .ok_or("boundary record has no layout for its selected target")?;
            if row_matches.next().is_some() {
                return Err("boundary record has duplicate layouts for its selected target".into());
            }
            Ok(ForeignRecordStorage {
                storage: Some(row.storage),
                fields: Some(row.fields.as_slice()),
            })
        }
        StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_) => {
            Err("placed data has no ordinary owned boundary storage".into())
        }
    }
}

enum ForeignSumFields<'module> {
    Target(&'module [crate::TargetLayoutFieldStorage]),
    Resolved(&'module layout_plans::ConventionalSumGeometry),
}

pub struct ForeignSumStorage<'module> {
    pub storage: AuthoredRecordStorage,
    pub tag_byte_offset: u64,
    pub tag_byte_size: u64,
    fields: ForeignSumFields<'module>,
}

impl ForeignSumStorage<'_> {
    pub fn field_ref<'storage>(
        &'storage self,
        field: &'storage crate::StructuralFieldDeclaration,
    ) -> Result<Option<&'storage AuthoredFieldStorage>, String> {
        match self.fields {
            ForeignSumFields::Target(fields) => {
                let mut matches = fields
                    .iter()
                    .filter(|candidate| candidate.field == field.id);
                let selected = matches
                    .next()
                    .ok_or("target boundary sum layout omitted a live field")?;
                if matches.next().is_some() {
                    return Err("target boundary sum layout repeats a live field".into());
                }
                if matches!(selected.storage, AuthoredFieldStorage::Fragmented(_)) {
                    return Err("fragmented field has no single foreign boundary offset".into());
                }
                Ok(Some(&selected.storage))
            }
            ForeignSumFields::Resolved(_) => {
                if matches!(field.storage, Some(AuthoredFieldStorage::Fragmented(_))) {
                    return Err("fragmented field has no single foreign boundary offset".into());
                }
                Ok(field.storage.as_ref())
            }
        }
    }

    pub fn common_field_offset_and_storage<'storage>(
        &'storage self,
        ordinal: usize,
        field: &'storage crate::StructuralFieldDeclaration,
    ) -> Result<(u64, Option<&'storage AuthoredFieldStorage>), String> {
        match self.fields {
            ForeignSumFields::Target(_) => {
                let storage = self
                    .field_ref(field)?
                    .ok_or("target boundary sum layout omitted a live field")?;
                let offset = storage
                    .byte_offset()
                    .ok_or("fragmented field has no single foreign boundary offset")?;
                Ok((offset, Some(storage)))
            }
            ForeignSumFields::Resolved(geometry) => {
                let expected_offset = geometry
                    .common_field_offsets
                    .get(ordinal)
                    .copied()
                    .ok_or("resolved boundary sum layout omitted a common field offset")?;
                if let Some(storage) = self.field_ref(field)? {
                    let offset = storage
                        .byte_offset()
                        .ok_or("fragmented field has no single foreign boundary offset")?;
                    if offset != expected_offset {
                        return Err(
                            "resolved boundary sum common field offset disagrees with geometry"
                                .into(),
                        );
                    }
                    Ok((offset, Some(storage)))
                } else {
                    Ok((expected_offset, None))
                }
            }
        }
    }

    pub fn case_field_offset_and_storage<'storage>(
        &'storage self,
        case_ordinal: usize,
        field_ordinal: usize,
        field: &'storage crate::StructuralFieldDeclaration,
    ) -> Result<(u64, Option<&'storage AuthoredFieldStorage>), String> {
        match self.fields {
            ForeignSumFields::Target(_) => {
                let storage = self
                    .field_ref(field)?
                    .ok_or("target boundary sum layout omitted a live field")?;
                let offset = storage
                    .byte_offset()
                    .ok_or("fragmented field has no single foreign boundary offset")?;
                Ok((offset, Some(storage)))
            }
            ForeignSumFields::Resolved(geometry) => {
                let expected_offset = geometry
                    .case_field_offsets
                    .get(case_ordinal)
                    .and_then(|offsets| offsets.get(field_ordinal))
                    .copied()
                    .ok_or("resolved boundary sum layout omitted a case field offset")?;
                if let Some(storage) = self.field_ref(field)? {
                    let offset = storage
                        .byte_offset()
                        .ok_or("fragmented field has no single foreign boundary offset")?;
                    if offset != expected_offset {
                        return Err(
                            "resolved boundary sum case field offset disagrees with geometry"
                                .into(),
                        );
                    }
                    Ok((offset, Some(storage)))
                } else {
                    Ok((expected_offset, None))
                }
            }
        }
    }
}

pub fn foreign_sum_storage<'module>(
    module: &'module TerminalModule,
    sum: StructuralTypeId,
    storage: &'module StructuralSumStorage,
    target: &str,
) -> Result<ForeignSumStorage<'module>, String> {
    match storage {
        StructuralSumStorage::Target(application) => {
            let mut app_matches = module
                .layouts
                .target_layout_applications
                .iter()
                .filter(|candidate| candidate.id == *application && candidate.record == sum);
            let application = app_matches
                .next()
                .ok_or("boundary sum has no exact target layout application")?;
            if app_matches.next().is_some() {
                return Err("boundary sum has duplicate target layout applications".into());
            }
            let mut row_matches = application
                .realizations
                .iter()
                .filter(|row| row.target.as_ref() == target);
            let row = row_matches
                .next()
                .ok_or("boundary sum has no layout for its selected target")?;
            if row_matches.next().is_some() {
                return Err("boundary sum has duplicate layouts for its selected target".into());
            }
            let tagged = row
                .tagged
                .as_ref()
                .ok_or("boundary sum has no tagged layout for its selected target")?;
            if !(1..=8).contains(&tagged.tag_byte_size)
                || tagged
                    .tag_byte_offset
                    .checked_add(tagged.tag_byte_size)
                    .is_none_or(|end| end > row.storage.byte_size)
            {
                return Err("boundary sum tag placement exceeds its target storage".into());
            }
            Ok(ForeignSumStorage {
                storage: row.storage,
                tag_byte_offset: tagged.tag_byte_offset,
                tag_byte_size: tagged.tag_byte_size,
                fields: ForeignSumFields::Target(row.fields.as_slice()),
            })
        }
        StructuralSumStorage::Resolved(geometry) => {
            if geometry.discriminant != layout_plans::SumDiscriminantEncoding::Tagged {
                return Err("boundary sum requires an explicit tagged representation".into());
            }
            if !(1..=8).contains(&geometry.tag.byte_size)
                || geometry
                    .tag_byte_offset
                    .checked_add(geometry.tag.byte_size)
                    .is_none_or(|end| end > geometry.storage.byte_size)
            {
                return Err("boundary sum tag placement exceeds its resolved storage".into());
            }
            Ok(ForeignSumStorage {
                storage: AuthoredRecordStorage {
                    byte_size: geometry.storage.byte_size,
                    byte_alignment: geometry.storage.byte_alignment,
                },
                tag_byte_offset: geometry.tag_byte_offset,
                tag_byte_size: geometry.tag.byte_size,
                fields: ForeignSumFields::Resolved(geometry.as_ref()),
            })
        }
    }
}

pub fn foreign_opaque_carrier<'module>(
    module: &'module TerminalModule,
    declaration: &crate::StructuralTypeDeclaration,
) -> Result<Option<(usize, &'module crate::TerminalOpaqueRepresentation)>, String> {
    let mut matches = module
        .types
        .opaque_representations
        .iter()
        .enumerate()
        .filter(|(_, row)| row.opaque == declaration.id);
    let selected = matches.next();
    if matches.next().is_some() {
        return Err("nominally opaque boundary value has duplicate selected-carrier rows".into());
    }
    if selected.is_none() && declaration.quotient_carrier.is_some() {
        return Err(
            "nominally opaque boundary value requires retained selected-carrier custody".into(),
        );
    }
    Ok(selected)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StorageGeometryError {
    MissingType(StructuralTypeId),
    RecursiveType(StructuralTypeId),
    NestingLimit,
    UnsupportedType(StructuralTypeId),
    UnsupportedScalar(ScalarType),
    UnsupportedField,
    UnsupportedByteSequence(crate::ByteSequenceCarrier),
    UnresolvedExtent(ScalarApplicationId),
    UnresolvedLayout(StructuralTypeId),
    MissingFieldStorage(StructuralTypeId, semantic_vocabulary::StructuralFieldId),
    InvalidRecordStorage(StructuralTypeId),
    Overflow,
    MissingCarrierLayout,
    InvalidCarrierLayout,
    AggregateLayout(layout_plans::AggregateGeometryError),
}

impl std::fmt::Display for StorageGeometryError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "storage geometry: {self:?}")
    }
}
impl std::error::Error for StorageGeometryError {}

pub trait RecordStorageResolver {
    /// A representation consumer can supply its current physical carrier
    /// footprint. Aggregates still use the shared checked field/path walk;
    /// this query only replaces reference and sequence carrier geometry.
    /// `None` retains source geometry, while a physical lookup error must
    /// propagate rather than fall back to a different representation.
    fn carrier_layout(
        &self,
        _owner: StructuralTypeId,
        _carrier: &StructuralFieldType,
    ) -> Result<Option<(u64, u64)>, StorageGeometryError> {
        Ok(None)
    }

    fn realization(
        &self,
        record: StructuralTypeId,
        application: LayoutApplicationId,
    ) -> Result<&TargetLayoutRealization, StorageGeometryError>;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BindingRelevance, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
        TargetLayoutApplication, TargetLayoutFieldStorage, TargetLayoutSchemaArgument,
        TerminalIdentityIndex, TerminalOpaqueRepresentation,
    };
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, IntegerSign, IntegerType, StructuralFieldId,
    };

    #[test]
    fn foreign_record_storage_and_opaque_carrier_reject_duplicate_rows() {
        let record_id = StructuralTypeId::new(1).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let field = StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: field_id,
            identity: TerminalIdentityIndex::ABSENT,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
            storage: None,
        };
        let realization = TargetLayoutRealization {
            schema_argument: TargetLayoutSchemaArgument {
                abi_version: 1,
                fields: Vec::new(),
                retired_field_identities: Vec::new(),
            },
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 4,
            case_tag_alignment: 4,
            little_endian: true,
            storage: AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 4,
            },
            fields: vec![
                TargetLayoutFieldStorage {
                    field: field_id,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 0 },
                },
                TargetLayoutFieldStorage {
                    field: field_id,
                    storage: AuthoredFieldStorage::Direct { byte_offset: 4 },
                },
            ],
            tagged: None,
            overlay_members: Vec::new(),
        };
        let app = TargetLayoutApplication {
            id: LayoutApplicationId(1),
            record: record_id,
            schema: record_id,
            policy_identity: TerminalIdentityIndex::ABSENT,
            plan_identity: TerminalIdentityIndex::ABSENT,
            target_inputs: Vec::new(),
            realizations: vec![realization.clone()],
        };

        // Duplicate field override inside realization is rejected by `field_ref`.
        let mut module = TerminalModule::declarations();
        module.layouts.target_layout_applications.push(app.clone());
        let storage = foreign_record_storage(
            &module,
            record_id,
            StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
            "linux_x86_64",
        )
        .unwrap();
        assert!(storage.field_ref(&field).unwrap_err().contains("repeats"));

        // Duplicate target realization is rejected.
        module.layouts.target_layout_applications[0]
            .realizations
            .push(realization);
        assert!(
            foreign_record_storage(
                &module,
                record_id,
                StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
                "linux_x86_64",
            )
            .err()
            .unwrap()
            .contains("duplicate layouts")
        );

        // Duplicate target layout application is rejected.
        module.layouts.target_layout_applications[0]
            .realizations
            .pop();
        module.layouts.target_layout_applications.push(app);
        assert!(
            foreign_record_storage(
                &module,
                record_id,
                StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
                "linux_x86_64",
            )
            .err()
            .unwrap()
            .contains("duplicate target layout applications")
        );

        // Duplicate opaque representation is rejected.
        let opaque_declaration = StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            requires: Vec::new(),
            id: record_id,
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                fields: Vec::new(),
            },
        };
        let opaque_row = TerminalOpaqueRepresentation {
            opaque: record_id,
            carrier: record_id,
            opaque_storage_identity: TerminalIdentityIndex::ABSENT,
            carrier_storage_identity: TerminalIdentityIndex::ABSENT,
            application: application_identity::opaque_representations::SelectedOpaqueApplication {
                opaque_identity: "pkg::Opaque".into(),
                carrier_identity: "pkg::Carrier".into(),
                conformance_identity: "pkg::Conf".into(),
                application_report_fingerprint: 1,
                conformance_application_commitment: [1u8; 32],
                identity_encoding: vec![1],
                schema_version: 1,
                origin: application_identity::opaque_representations::OpaqueRepresentationApplicationOrigin::NamedConformance,
                lifecycle: application_identity::opaque_representations::OpaqueRepresentationLifecycleDisposition::Inert,
                copy_disposition: application_identity::opaque_representations::OpaqueRepresentationCopyDisposition::PlacementOnly,
                selected_application_commitment: [1u8; 32],
            },
        };
        module
            .types
            .opaque_representations
            .extend([opaque_row.clone(), opaque_row]);
        assert!(
            foreign_opaque_carrier(&module, &opaque_declaration)
                .unwrap_err()
                .contains("duplicate selected-carrier")
        );
    }

    #[test]
    fn foreign_sum_storage_resolves_target_and_resolved_and_fails_closed() {
        use crate::{StructuralSumStorage, TargetTaggedLayout};
        use semantic_vocabulary::{AuthoredBitFragment, AuthoredBitFragments};

        let sum_id = StructuralTypeId::new(10).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let field = StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            id: field_id,
            identity: TerminalIdentityIndex::ABSENT,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
            storage: Some(AuthoredFieldStorage::Direct { byte_offset: 4 }),
        };
        let realization = TargetLayoutRealization {
            schema_argument: TargetLayoutSchemaArgument {
                abi_version: 1,
                fields: Vec::new(),
                retired_field_identities: Vec::new(),
            },
            target: "linux_x86_64".into(),
            pointer_size: 8,
            pointer_alignment: 8,
            case_tag_size: 1,
            case_tag_alignment: 1,
            little_endian: true,
            storage: AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 4,
            },
            fields: vec![TargetLayoutFieldStorage {
                field: field_id,
                storage: AuthoredFieldStorage::Direct { byte_offset: 4 },
            }],
            tagged: Some(TargetTaggedLayout {
                tag_byte_offset: 0,
                tag_byte_size: 1,
                cases: Vec::new(),
            }),
            overlay_members: Vec::new(),
        };
        let app = TargetLayoutApplication {
            id: LayoutApplicationId(7),
            record: sum_id,
            schema: sum_id,
            policy_identity: TerminalIdentityIndex::ABSENT,
            plan_identity: TerminalIdentityIndex::ABSENT,
            target_inputs: Vec::new(),
            realizations: vec![realization.clone()],
        };
        let mut module = TerminalModule::declarations();
        module.layouts.target_layout_applications.push(app);

        // Positive: Target realization resolves tag and field offsets.
        let target_storage = StructuralSumStorage::Target(LayoutApplicationId(7));
        let resolved_target =
            foreign_sum_storage(&module, sum_id, &target_storage, "linux_x86_64").unwrap();
        assert_eq!(resolved_target.tag_byte_offset, 0);
        assert_eq!(resolved_target.tag_byte_size, 1);
        assert_eq!(
            resolved_target
                .case_field_offset_and_storage(0, 0, &field)
                .unwrap()
                .0,
            4
        );

        // Positive: Resolved ConventionalSumGeometry resolves tag and field offsets.
        let geometry = layout_plans::ConventionalSumGeometry {
            tag_byte_offset: 0,
            tag: layout_plans::StorageGeometry {
                byte_size: 1,
                byte_alignment: 1,
            },
            storage: layout_plans::StorageGeometry {
                byte_size: 8,
                byte_alignment: 4,
            },
            common_field_offsets: Vec::new(),
            payload_byte_offset: 4,
            case_field_offsets: vec![vec![4]],
            discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
            case_tag_values: Some(vec![7]),
        };
        let resolved_storage = StructuralSumStorage::Resolved(std::sync::Arc::new(geometry));
        let resolved =
            foreign_sum_storage(&module, sum_id, &resolved_storage, "linux_x86_64").unwrap();
        assert_eq!(
            resolved
                .case_field_offset_and_storage(0, 0, &field)
                .unwrap()
                .0,
            4
        );

        // Negative: missing target realization rejects.
        assert!(
            foreign_sum_storage(&module, sum_id, &target_storage, "windows_x86_64")
                .err()
                .unwrap()
                .contains("no layout for its selected target")
        );

        // Negative: duplicate realization rejects.
        module.layouts.target_layout_applications[0]
            .realizations
            .push(realization.clone());
        assert!(
            foreign_sum_storage(&module, sum_id, &target_storage, "linux_x86_64")
                .err()
                .unwrap()
                .contains("duplicate layouts")
        );
        module.layouts.target_layout_applications[0]
            .realizations
            .pop();

        // Negative: missing `tagged` rejects.
        module.layouts.target_layout_applications[0].realizations[0].tagged = None;
        assert!(
            foreign_sum_storage(&module, sum_id, &target_storage, "linux_x86_64")
                .err()
                .unwrap()
                .contains("no tagged layout")
        );
        module.layouts.target_layout_applications[0].realizations[0].tagged = realization.tagged;

        // Negative: Fragmented payload field rejects.
        module.layouts.target_layout_applications[0].realizations[0].fields[0].storage =
            AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new([AuthoredBitFragment {
                container_byte_offset: 4,
                container_width_bits: 8,
                destination_lsb: 0,
                source_lsb: 0,
                width: 8,
            }]));
        let sum_storage =
            foreign_sum_storage(&module, sum_id, &target_storage, "linux_x86_64").unwrap();
        assert!(
            sum_storage
                .case_field_offset_and_storage(0, 0, &field)
                .unwrap_err()
                .contains("fragmented")
        );
    }
}
