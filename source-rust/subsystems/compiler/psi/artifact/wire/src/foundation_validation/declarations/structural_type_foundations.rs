// Validates `StructuralTypeDeclaration` shapes, inline carriers, multiplicity and linearity
// constraints, authored record alignments, and non-overlapping field bit extents.

use super::super::require_unique_nonempty_identities;
use crate::codec_error::{CodecError, malformed};
use semantic_vocabulary::AuthoredFieldStorage;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    StructuralFieldType, StructuralMultiplicity, StructuralTypeShape, TerminalModule,
};
use terminal_psi::{StructuralRecordStorage, StructuralTypeDeclaration};

macro_rules! extent {
    ($module:expr => $field:expr => $storage:expr => $size:expr) => {
        validate_authored_field_extent($module, $field, $storage, $size)
    };
}

// Lightweight borrowed view of a module's identity and type tables so shape validation can run
// without owning or borrowing a complete `TerminalModule`.
pub(crate) struct StructuralCatalog<'a> {
    identities: &'a terminal_psi::TerminalIdentityTable,
    pub(crate) structural_types: &'a [StructuralTypeDeclaration],
    pub(crate) structural_referents: &'a [terminal_psi::StructuralReferentIdentity],
}
impl<'a> From<&'a TerminalModule> for StructuralCatalog<'a> {
    fn from(module: &'a TerminalModule) -> Self {
        Self {
            identities: &module.identities,
            structural_types: &module.types.structural_types,
            structural_referents: &module.types.structural_referents,
        }
    }
}
fn has_structural_type(catalog: &StructuralCatalog<'_>, id: StructuralTypeId) -> bool {
    terminal_psi::find_structural_type(catalog.structural_types, id).is_some()
}
fn contains_sorted_structural_type(sorted: &[StructuralTypeId], target: StructuralTypeId) -> bool {
    let Some(&first) = sorted.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = sorted.len() - 1;
    let last = sorted[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    // Fast path for dense 1-based `StructuralTypeId`s before falling back to binary search.
    if let Some(slot) = target
        .get()
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted.get(slot) == Some(&target)
    {
        return true;
    }
    sorted[1..last_index].binary_search(&target).is_ok()
}

pub(crate) fn validate_type_shape(
    module: &TerminalModule,
    declaration: &StructuralTypeDeclaration,
    attachment_storage: &[StructuralTypeId],
) -> Result<(), CodecError> {
    validate_catalog_type_shape(
        &StructuralCatalog::from(module),
        declaration,
        attachment_storage,
        true,
        None,
    )
}

pub(crate) fn validate_catalog_type_shape(
    module: &StructuralCatalog<'_>,
    declaration: &StructuralTypeDeclaration,
    attachment_storage: &[StructuralTypeId],
    little_endian: bool,
    selected: Option<&terminal_psi::TargetLayoutRealization>,
) -> Result<(), CodecError> {
    if matches!(
        declaration.shape,
        StructuralTypeShape::TargetSum {
            storage: terminal_psi::StructuralSumStorage::Resolved(_),
            ..
        }
    ) {
        return malformed("resolved sum storage cannot replace its target policy application");
    }

    terminal_semantics::validate_inline_carriers(module.structural_types, declaration)
        .map_err(|error| CodecError::MalformedStructuralFoundation(error.reason))?;
    if declaration.owns_linear_claim && declaration.multiplicity != StructuralMultiplicity::Linear {
        return malformed("an intrinsic claim requires declared linear multiplicity");
    }
    if declaration.has_erased_lifetimes
        && !matches!(
            declaration.shape,
            StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
        )
    {
        return malformed("erased lifetime custody requires a record, sum, or mixed declaration");
    }
    if let Some(restriction) = &declaration.scalar_restriction {
        let StructuralTypeShape::PrimitiveScalar(carrier) = declaration.shape else {
            return malformed("scalar restriction requires a primitive declaration");
        };
        if !terminal_semantics::scalar_field_requires_evidence(restriction)
            || restriction.scalar_type() != Some(carrier)
        {
            return malformed("scalar restriction differs from its declared carrier");
        }
    }
    validate_field_storage_envelope(&declaration.shape)?;
    match &declaration.shape {
        StructuralTypeShape::TypeParameter => {
            if declaration.declaration_identity != declaration.identity
                || declaration.quotient_carrier.is_some()
                || declaration.scalar_restriction.is_some()
                || declaration.owns_linear_claim
                || declaration.no_code_affine_cleanup
                || declaration.descriptor_cleanup
                || declaration.nominal_cleanup.is_some()
                || !declaration.requires.is_empty()
            {
                return malformed("a type parameter grants no concrete storage or cleanup plan");
            }
        }
        StructuralTypeShape::Opaque | StructuralTypeShape::BorrowingOpaque { .. } => {
            if matches!(
                declaration.shape,
                StructuralTypeShape::BorrowingOpaque { .. }
            ) && (declaration.is_copyable() || declaration.no_code_affine_cleanup)
            {
                return malformed(
                    "an opaque borrower cannot duplicate or silently discard its custody",
                );
            }
            if declaration.quotient_carrier.is_some()
                || declaration.scalar_restriction.is_some()
                || !declaration.requires.is_empty()
            {
                return malformed(
                    "opaque data cannot supply a visible carrier or authored value predicate",
                );
            }
        }
        StructuralTypeShape::Reference { referent, access } => {
            if *access == terminal_psi::StructuralAccess::Owned
                || !(has_structural_type(module, *referent)
                    || module
                        .structural_referents
                        .iter()
                        .any(|identity| identity.id == *referent))
            {
                return malformed(
                    "reference type requires a closed referent identity and borrowed access",
                );
            }
        }
        StructuralTypeShape::PrimitiveScalar(_) => {}
        StructuralTypeShape::AtomicCell(cell) => {
            if !cell.is_supported() || declaration.scalar_restriction.is_some() {
                return malformed("atomic storage has an invalid resident contract");
            }
        }
        StructuralTypeShape::ByteSequence(_) => {}
        StructuralTypeShape::Record { fields, storage } => {
            if let StructuralRecordStorage::Authored(storage) = storage
                && (storage.byte_alignment == 0 || !storage.byte_alignment.is_power_of_two())
            {
                return malformed(
                    "authored record storage requires positive power-of-two alignment",
                );
            }
            require_unique_nonempty_identities(
                module.identities,
                fields.iter().map(|field| field.identity),
                "structural field identity",
            )?;
            let allow_attachment_erased =
                contains_sorted_structural_type(attachment_storage, declaration.id);
            let mut destinations = Vec::new();
            for field in fields {
                match (storage, field.storage.as_ref()) {
                    (StructuralRecordStorage::Authored(_), None)
                        if !field.relevance.is_erased() =>
                    {
                        return malformed("authored record field has no storage interpretation");
                    }
                    (StructuralRecordStorage::Authored(record), Some(field_storage)) => {
                        if field.relevance.is_erased()
                            || field_storage
                                .byte_offset()
                                .is_some_and(|offset| offset > record.byte_size)
                            || field_storage.element_stride() == Some(0)
                        {
                            return malformed(
                                "authored field storage has invalid offset, stride or relevance",
                            );
                        }
                        let extent = extent!(module => field => field_storage => record.byte_size)?;
                        let size = extent.map(|(_, size)| size).or_else(|| {
                            selected
                                .and_then(|row| {
                                    row.schema_argument
                                        .fields
                                        .iter()
                                        .find(|input| input.record_field == field.id)
                                })
                                .map(|input| input.byte_size)
                        });
                        if size.is_some()
                            || matches!(field_storage, AuthoredFieldStorage::Fragmented(_))
                        {
                            let group = selected.and_then(|row| row.overlay_group(field.id));
                            let record_bits = u128::from(record.byte_size) * 8;
                            let bits = field_storage
                                .occupied_bits(size.unwrap_or(0), little_endian)
                                .map_err(CodecError::MalformedStructuralFoundation)?;
                            for (start, end) in bits {
                                if end > record_bits {
                                    return malformed(
                                        "authored field extent exceeds its record storage",
                                    );
                                }
                                destinations.push(layout_plans::overlay::FieldBits {
                                    start,
                                    end,
                                    field: field.id,
                                    group,
                                });
                            }
                        }
                    }
                    (StructuralRecordStorage::Authored(_), None)
                    | (
                        StructuralRecordStorage::Packed
                        | StructuralRecordStorage::FiniteFamily
                        | StructuralRecordStorage::AccessView(_)
                        | StructuralRecordStorage::Accessor(_)
                        | StructuralRecordStorage::TargetLayout(_),
                        _,
                    ) => {}
                }
                validate_field_decl(
                    module,
                    field,
                    allow_attachment_erased,
                    "structural field references an unknown structural type",
                    "erased structural field must use its opaque semantic type identity",
                )?;
            }
            if destinations.len() > 1
                && layout_plans::overlay::conflicting_fields(&mut destinations).is_some()
            {
                return malformed("authored field destination bits overlap");
            }
        }
        StructuralTypeShape::FixedArray { element, .. } => {
            if !has_structural_type(module, *element) {
                return malformed("fixed array references an unknown structural element type");
            }
        }
        StructuralTypeShape::ElementView { element, access } => {
            if *access == Some(terminal_psi::StructuralAccess::Owned) {
                return malformed("element view cannot declare owned backing access");
            }
            if !has_structural_type(module, *element) {
                return malformed("element view references an unknown structural element type");
            }
        }
        StructuralTypeShape::Sum { cases } => {
            if cases.is_empty() {
                return malformed("structural sum must declare at least one case");
            }
            require_unique_nonempty_identities(
                module.identities,
                cases.iter().map(|case| case.identity),
                "structural case identity",
            )?;
            for case in cases {
                require_unique_nonempty_identities(
                    module.identities,
                    case.fields.iter().map(|field| field.identity),
                    "structural case payload field identity",
                )?;
                for field in &case.fields {
                    validate_field_decl(
                        module,
                        field,
                        false,
                        "structural case payload references an unknown structural type",
                        "erased structural case payload must use its opaque semantic type identity",
                    )?;
                }
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            if cases.is_empty() {
                return malformed("mixed structural type must declare at least one case");
            }
            require_unique_nonempty_identities(
                module.identities,
                fields.iter().map(|field| field.identity),
                "mixed structural field identity",
            )?;
            require_unique_nonempty_identities(
                module.identities,
                cases.iter().map(|case| case.identity),
                "mixed structural case identity",
            )?;
            for case in cases {
                require_unique_nonempty_identities(
                    module.identities,
                    case.fields.iter().map(|field| field.identity),
                    "mixed structural case payload field identity",
                )?;
            }
            for field in fields
                .iter()
                .chain(cases.iter().flat_map(|case| &case.fields))
            {
                validate_field_decl(
                    module,
                    field,
                    false,
                    "mixed structural field references an unknown structural type",
                    "erased mixed structural field must use its opaque semantic type identity",
                )?;
            }
        }
    }
    Ok(())
}

fn validate_field_decl(
    module: &StructuralCatalog<'_>,
    field: &terminal_psi::StructuralFieldDeclaration,
    allow_attachment_erased: bool,
    unknown_msg: &'static str,
    erased_msg: &'static str,
) -> Result<(), CodecError> {
    match &field.field_type {
        StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
            if field.field_type.atomic_scalar_type().is_none() =>
        {
            malformed("atomic field requires a fixed integer or Boolean cell")
        }
        StructuralFieldType::Structural(field_type)
            if !has_structural_type(module, *field_type) =>
        {
            malformed(unknown_msg)
        }
        StructuralFieldType::Erased { type_identity, .. }
            if type_identity.is_absent() || module.identities.text(*type_identity).is_none() =>
        {
            malformed("opaque structural field type requires a nonempty module identity")
        }
        StructuralFieldType::Erased { .. }
            if !field.relevance.is_erased() && !allow_attachment_erased =>
        {
            malformed("provider-backed attachment specialization is incomplete")
        }
        // Erased fields retain a normalized type identity, even for byte sequences.
        StructuralFieldType::Erased { .. } => Ok(()),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_) => {
            if field.relevance.is_erased() {
                malformed(erased_msg)
            } else {
                Ok(())
            }
        }
    }
}

fn validate_authored_field_extent(
    module: &StructuralCatalog<'_>,
    field: &terminal_psi::StructuralFieldDeclaration,
    storage: &AuthoredFieldStorage,
    record_size: u64,
) -> Result<Option<(u64, u64)>, CodecError> {
    terminal_semantics::authored_field_storage_extent(
        module.structural_types.iter(),
        field,
        storage,
        record_size,
        |child| terminal_semantics::reference_storage_layout(module.structural_types.iter(), child),
    )
    .map_err(CodecError::MalformedStructuralFoundation)
}

fn validate_field_storage_envelope(shape: &StructuralTypeShape) -> Result<(), CodecError> {
    if matches!(
        shape,
        StructuralTypeShape::Record {
            storage: StructuralRecordStorage::Authored(_) | StructuralRecordStorage::AccessView(_),
            ..
        }
    ) {
        return Ok(());
    }
    let direct_storage = shape
        .direct_fields()
        .is_some_and(|fields| fields.iter().any(|field| field.storage.is_some()));
    let case_storage = match shape {
        StructuralTypeShape::Sum { cases }
        | StructuralTypeShape::Mixed { cases, .. }
        | StructuralTypeShape::TargetSum { cases, .. } => cases
            .iter()
            .flat_map(|case| &case.fields)
            .any(|field| field.storage.is_some()),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => false,
    };
    if direct_storage || case_storage {
        return malformed("field storage requires an authored record envelope");
    }
    Ok(())
}

#[cfg(test)]
mod authored_storage_envelope_tests {
    use semantic_vocabulary::{
        AuthoredBitFragment, AuthoredBitFragments, IntegerSign, IntegerType, MachineId,
        StructuralTypeId,
    };
    use terminal_psi::{
        ArrayExtent, StructuralTypeDeclaration, TerminalIdentityIndex, TerminalModule,
    };

    use super::{validate_authored_field_extent, validate_field_storage_envelope};
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, ScalarType, StructuralCaseId,
        StructuralFieldId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralCaseDeclaration, StructuralFieldDeclaration,
        StructuralFieldType, StructuralRecordStorage, StructuralTypeShape,
    };

    fn erased_field(field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            relevance: BindingRelevance::Erased,
            field_type,
            storage: None,
        }
    }

    #[test]
    fn byte_sequence_fields_require_runtime_relevance() {
        use terminal_psi::{ByteSequenceCarrier, ByteSequencePredicateSet};

        let module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        let catalog = super::StructuralCatalog::from(&module);
        let carrier = ByteSequenceCarrier::BoundedOwned { capacity: 16 };
        for field_type in [
            StructuralFieldType::ByteSequence(carrier),
            StructuralFieldType::PredicateByteSequence {
                carrier,
                predicates: ByteSequencePredicateSet::from_bits(1).unwrap(),
            },
        ] {
            let mut field = erased_field(field_type);
            let result = super::validate_field_decl(&catalog, &field, false, "unknown", "erased");
            assert!(matches!(
                result,
                Err(super::CodecError::MalformedStructuralFoundation("erased"))
            ));
            field.relevance = BindingRelevance::Relevant;
            super::validate_field_decl(&catalog, &field, false, "unknown", "erased").unwrap();
        }
    }

    #[test]
    fn erased_field_types_require_a_live_module_identity() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module.identities = crate::semantic_module::entry_tests::identity_table(2);
        let catalog = super::StructuralCatalog::from(&module);
        for scalar in [None, Some(ScalarType::Boolean)] {
            for index in [2, 0, 3, u32::MAX] {
                let field = erased_field(StructuralFieldType::Erased {
                    type_identity: TerminalIdentityIndex(index),
                    scalar,
                });
                let result =
                    super::validate_field_decl(&catalog, &field, false, "unknown", "erased");
                assert_eq!(result.is_ok(), index == 2, "{index} {scalar:?}: {result:?}");
            }
        }
    }

    #[test]
    fn field_geometry_requires_the_record_envelope_in_every_field_roster() {
        let field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(1).expect("field identity"),
            identity: TerminalIdentityIndex(291),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Boolean),
            storage: Some(AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new(
                [AuthoredBitFragment {
                    container_byte_offset: 0,
                    container_width_bits: 8,
                    destination_lsb: 0,
                    source_lsb: 0,
                    width: 1,
                }],
            ))),
        };
        let case = StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(1).expect("case identity"),
            identity: TerminalIdentityIndex(826),
            fields: vec![field.clone()],
        };
        for shape in [
            StructuralTypeShape::Record {
                fields: vec![field.clone()],
                storage: StructuralRecordStorage::Packed,
            },
            StructuralTypeShape::Sum {
                cases: vec![case.clone()],
            },
            StructuralTypeShape::Mixed {
                fields: vec![field.clone()],
                cases: Vec::new(),
            },
            StructuralTypeShape::Mixed {
                fields: Vec::new(),
                cases: vec![case],
            },
        ] {
            assert!(validate_field_storage_envelope(&shape).is_err());
        }
        let authored = StructuralTypeShape::Record {
            fields: vec![field],
            storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                byte_size: 1,
                byte_alignment: 1,
            }),
        };
        assert!(validate_field_storage_envelope(&authored).is_ok());
    }

    #[test]
    fn a_whole_field_and_a_low_transfer_byte_overlap_according_to_the_target() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module.identities = crate::semantic_module::entry_tests::identity_table(3);
        let field = |id, storage| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            )),
            storage: Some(storage),
        };
        let low =
            AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new([AuthoredBitFragment {
                container_byte_offset: 0,
                container_width_bits: 16,
                destination_lsb: 0,
                source_lsb: 0,
                width: 8,
            }]));
        for (little, low_byte) in [(true, 0), (false, 1)] {
            for whole in [low_byte, 1 - low_byte] {
                let received = StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    requires: Vec::new(),
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    no_code_affine_cleanup: false,
                    multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    id: StructuralTypeId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(3),
                    shape: StructuralTypeShape::Record {
                        storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                            byte_size: 2,
                            byte_alignment: 1,
                        }),
                        fields: vec![
                            field(1, low.clone()),
                            field(2, AuthoredFieldStorage::Direct { byte_offset: whole }),
                        ],
                    },
                };
                let result = super::validate_catalog_type_shape(
                    &super::StructuralCatalog::from(&module),
                    &received,
                    &[],
                    little,
                    None,
                );
                if whole == low_byte {
                    assert!(
                        result
                            .unwrap_err()
                            .to_string()
                            .contains("destination bits overlap")
                    );
                } else {
                    result.expect("the other byte in the transfer container is disjoint");
                }
            }
        }
    }

    #[test]
    fn contiguous_fields_must_fit_the_whole_footprint() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).expect("entry"));
        let scalar_type = StructuralTypeId::new(1).expect("scalar type");
        let integer =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("signed integer"));
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                id: scalar_type,
                identity: TerminalIdentityIndex(77),
                shape: StructuralTypeShape::PrimitiveScalar(integer),
            });
        let field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(1).expect("field"),
            identity: TerminalIdentityIndex(291),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(scalar_type),
            storage: None,
        };
        for storage in [
            AuthoredFieldStorage::Scalar {
                byte_offset: 0,
                stored_scalar: None,
            },
            AuthoredFieldStorage::Direct { byte_offset: 0 },
        ] {
            assert!(
                extent!(&super::StructuralCatalog::from(&module) => &field => &storage => 1)
                    .is_err()
            );
            assert!(
                extent!(&super::StructuralCatalog::from(&module) => &field => &storage => 8)
                    .is_ok()
            );
        }
        let offset = AuthoredFieldStorage::Direct {
            byte_offset: u64::MAX - 3,
        };
        assert!(
            extent!(&super::StructuralCatalog::from(&module) => &field => &offset => u64::MAX)
                .is_err()
        );
        for (sign, bits, matches) in [
            (IntegerSign::Signed, 64, true),
            (IntegerSign::Signed, 8, false),
            (IntegerSign::Unsigned, 64, false),
        ] {
            let storage = AuthoredFieldStorage::Scalar {
                byte_offset: 0,
                stored_scalar: Some(ScalarType::Integer(IntegerType::new(sign, bits).unwrap())),
            };
            let result =
                extent!(&super::StructuralCatalog::from(&module) => &field => &storage => 8);
            assert_eq!(result.is_ok(), matches);
        }
    }

    #[test]
    fn repeated_fields_require_aligned_nonoverlapping_bounded_extents() {
        let mut module = TerminalModule::for_entry(MachineId::new(1).expect("entry"));
        let element = StructuralTypeId::new(1).expect("element");
        let array = StructuralTypeId::new(2).expect("array");
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                id: element,
                identity: TerminalIdentityIndex(599),
                shape: StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Signed, 64).expect("signed integer"),
                )),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Affine,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                id: array,
                identity: TerminalIdentityIndex(941),
                shape: StructuralTypeShape::FixedArray {
                    element,
                    length: ArrayExtent::Literal(2),
                },
            });
        let field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(1).expect("field"),
            identity: TerminalIdentityIndex(535),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(array),
            storage: None,
        };
        let storage = AuthoredFieldStorage::Repeated {
            byte_offset: 0,
            element_stride: 8,
        };
        assert!(
            extent!(&super::StructuralCatalog::from(&module) => &field => &storage => 16).is_ok()
        );
        assert!(
            extent!(&super::StructuralCatalog::from(&module) => &field => &storage => 15).is_err()
        );
        for storage in [
            AuthoredFieldStorage::Repeated {
                byte_offset: 0,
                element_stride: 1,
            },
            AuthoredFieldStorage::Repeated {
                byte_offset: 4,
                element_stride: 8,
            },
        ] {
            assert!(
                extent!(&super::StructuralCatalog::from(&module) => &field => &storage => 24)
                    .is_err()
            );
        }
        module.types.structural_types[1].shape = StructuralTypeShape::FixedArray {
            element,
            length: ArrayExtent::Literal(u64::MAX),
        };
        assert!(
            extent!(&super::StructuralCatalog::from(&module) => &field => &storage => u64::MAX)
                .is_err()
        );
    }
}
