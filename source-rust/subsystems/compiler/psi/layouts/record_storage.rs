// Target-resolved foreign boundary record storage, opaque carrier lookup, and the `RecordStorageResolver` query trait.

use crate::{LayoutApplicationId, StructuralFieldType, TargetLayoutRealization, TerminalModule};
use semantic_vocabulary::{ScalarApplicationId, ScalarType, StructuralTypeId};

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
}
