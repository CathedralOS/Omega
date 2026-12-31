// Unit tests for `initialize_record` and `private_entry_ram_identity_pair`, covering record requirements, bounded/refined integers, mutable-field restrictions, and zero-padding bitset boundaries.

use super::*;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, DomainSemanticId, PlaceId, Proposition,
    QualifiedScalarType, ScalarQualificationSetId, StructuralDomainId, StructuralFieldId,
};
use terminal_psi::{
    BindingRelevance, ScalarFieldQualification, StructuralDomainDeclaration,
    StructuralFieldDeclaration, StructuralMultiplicity, StructuralRecordStorage,
    StructuralTypeDeclaration, TerminalIdentityIndex, TerminalModule,
};

fn record(types: &[StructuralFieldType], requires: Vec<Proposition>) -> TerminalModule {
    let mut module = TerminalModule::declarations();
    let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
    let identity = identities.intern("EntryRecord");
    let fields = types
        .iter()
        .enumerate()
        .map(|(position, field_type)| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(position as u64 + 1).unwrap(),
            identity: identities.intern(&format!("field_{position}")),
            relevance: BindingRelevance::Relevant,
            field_type: field_type.clone(),
            storage: None,
        })
        .collect();
    module.identities = identities.build();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(1).unwrap(),
            identity,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires,
        });
    module
}

#[test]
fn entry_bytes_must_establish_the_selected_records_own_requirements() {
    let first = StructuralFieldId::new(1).unwrap();
    let second = StructuralFieldId::new(2).unwrap();
    let observed = |field| ScalarTerm::BooleanField {
        version: ContentPlaceVersion::Current,
        root: PlaceId::new(1).unwrap(),
        path: vec![CanonicalStructuralPathSegment::Field(field)],
        width: semantic_vocabulary::BooleanWidth::BYTE,
    };
    let mut module = record(
        &[
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ],
        vec![Proposition::Equal(observed(first), observed(second))],
    );
    let id = module.types.structural_types[0].id;
    // A named domain on this carrier is an independent qualification.
    // It is never asserted by this unqualified record's initializer.
    module
        .types
        .structural_domains
        .push(StructuralDomainDeclaration {
            id: StructuralDomainId::new(1).unwrap(),
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: TerminalIdentityIndex(3),
            carrier: id,
            subject_identity: TerminalIdentityIndex(0),
            complete_predicate_theory: true,
            predicate: None,
            byte_predicate: None,
            content_projection: None,
            establishment_routes: Some(Vec::new()),
            required_memberships: None,
            access_policy: None,
        });
    fn decode(
        module: &TerminalModule,
        bytes: &[u8],
    ) -> Result<Vec<PrivateEntryRamScalarInitialization>, String> {
        initialize_record(
            module,
            &terminal_codec::ClosedTypeCatalog::default(),
            &module.types.structural_types,
            &module.types.structural_types[0],
            &[],
            bytes,
        )
    }
    let fields = decode(&module, &[1, 1]).unwrap();
    assert_eq!(fields.len(), 2);
    assert_eq!(fields[0].value, ScalarTerm::Boolean(true));
    assert_eq!(fields[1].byte_offset, 1);
    assert_eq!(
        decode(&module, &[1, 0]).unwrap_err(),
        "the decoded fields violate the record requirement"
    );
    assert!(decode(&module, &[2, 2]).is_err());

    let domain = semantic_vocabulary::ScalarDomainId::new(2).unwrap();
    let set = ScalarQualificationSetId::new(1);
    module
        .types
        .scalar_qualifications
        .domains
        .push(terminal_psi::ScalarDomainDeclaration {
            id: domain,
            carrier: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            semantic_domain: DomainSemanticId::new(2).unwrap(),
            identity: TerminalIdentityIndex(4),
            required_memberships: None,
            predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: None,
        });
    module
        .types
        .scalar_qualifications
        .sets
        .push(terminal_psi::ScalarQualificationSet {
            id: set,
            domains: vec![domain],
        });
    module
        .types
        .scalar_qualifications
        .fields
        .push(ScalarFieldQualification {
            field: second,
            value_type: QualifiedScalarType {
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                qualifications: set,
                secrecy: Default::default(),
            },
        });
    assert_eq!(
        decode(&module, &[1, 1]).unwrap_err(),
        "private entry RAM does not establish a declared scalar field domain"
    );
}

#[test]
fn entry_integer_bytes_must_satisfy_the_field_range_and_refinement() {
    use semantic_vocabulary::{BoundedIntegerType, IntegerType, ScalarRefinement};
    let integer = IntegerType::new(IntegerSign::Signed, 8).unwrap();
    let scalar = ScalarType::Integer(integer);
    let literal = |n| ScalarTerm::Integer {
        scalar_type: integer,
        value: IntegerValue::Signed(n),
    };
    let bounded =
        BoundedIntegerType::new(integer, IntegerValue::Signed(-2), IntegerValue::Signed(9))
            .unwrap();
    let exact = ScalarRefinement::new(
        scalar,
        Proposition::Equal(
            ScalarTerm::value(ScalarRefinement::SUBJECT, scalar),
            literal(-3),
        ),
    )
    .unwrap();
    let module = record(
        &[
            StructuralFieldType::BoundedInteger(std::sync::Arc::new(bounded)),
            StructuralFieldType::RefinedScalar(std::sync::Arc::new(exact)),
        ],
        vec![],
    );
    let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let module = closed.module();
    let decode = |bytes: &[u8]| {
        initialize_record(
            module,
            closed.closed_types(),
            &module.types.structural_types,
            &module.types.structural_types[0],
            &[],
            bytes,
        )
    };
    for field in [1, 2] {
        assert_eq!(
            initialize_record(
                module,
                closed.closed_types(),
                &module.types.structural_types,
                &module.types.structural_types[0],
                &[StructuralFieldId::new(field).unwrap()],
                &[9, (-3i8) as u8]
            )
            .unwrap_err(),
            "a private entry write needs proof that it preserves the field declaration"
        );
    }
    for endpoint in [-2i8, 9] {
        let decoded = decode(&[endpoint as u8, (-3i8) as u8]).unwrap();
        assert_eq!(decoded[0].value, literal(i128::from(endpoint)));
        assert_eq!(decoded[1].value, literal(-3));
    }
    for bytes in [[(-3i8) as u8, (-3i8) as u8], [10, (-3i8) as u8], [9, 3]] {
        assert_eq!(
            decode(&bytes).unwrap_err(),
            "private entry RAM initializer violates its declaration"
        );
    }
}

#[test]
fn an_entry_loan_preserves_every_field_its_record_requirement_reads() {
    let flag = StructuralFieldType::Scalar(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    let id = |number| StructuralFieldId::new(number).unwrap();
    let field = |number| ScalarTerm::BooleanField {
        version: ContentPlaceVersion::Current,
        root: PlaceId::new(1).unwrap(),
        path: vec![CanonicalStructuralPathSegment::Field(id(number))],
        width: semantic_vocabulary::BooleanWidth::BYTE,
    };
    let module = record(
        &[flag.clone(), flag.clone(), flag],
        vec![Proposition::Equal(field(1), field(2))],
    );
    let decode = |changing: &[u64]| {
        initialize_record(
            &module,
            &terminal_codec::ClosedTypeCatalog::default(),
            &module.types.structural_types,
            &module.types.structural_types[0],
            &changing.iter().copied().map(id).collect::<Vec<_>>(),
            &[1, 1, 0],
        )
    };
    assert!(decode(&[3]).is_ok());
    for number in [1, 2] {
        assert_eq!(
            decode(&[number]).unwrap_err(),
            "a private entry write needs proof that it preserves the record requirement"
        );
    }
}

#[test]
fn identity_pair_clamps_minimum_and_checks_overflow() {
    let empty = TerminalModule::declarations();
    assert_eq!(private_entry_ram_identity_pair(&empty, 0), Some((2, 3)));
    assert_eq!(private_entry_ram_identity_pair(&empty, 1), Some((4, 5)));
    assert_eq!(private_entry_ram_identity_pair(&empty, usize::MAX), None);
}

#[test]
fn padding_zero_check_spans_bitset_word_boundaries() {
    use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage};
    let mut module = record(
        &[
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ],
        vec![],
    );
    if let StructuralTypeShape::Record { fields, storage } =
        &mut module.types.structural_types[0].shape
    {
        *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 72,
            byte_alignment: 8,
        });
        fields[0].storage = Some(AuthoredFieldStorage::Scalar {
            byte_offset: 0,
            stored_scalar: None,
        });
        fields[1].storage = Some(AuthoredFieldStorage::Scalar {
            byte_offset: 65,
            stored_scalar: None,
        });
    }
    let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let module = closed.module();
    let mut bytes = vec![0u8; 72];
    bytes[0] = 1;
    bytes[65] = 1;
    let decoded = initialize_record(
        module,
        closed.closed_types(),
        &module.types.structural_types,
        &module.types.structural_types[0],
        &[],
        &bytes,
    )
    .unwrap();
    assert_eq!(decoded.len(), 2);
    assert_eq!(decoded[0].byte_offset, 0);
    assert_eq!(decoded[1].byte_offset, 65);

    // Corrupt a padding byte in the second 64-byte bitset word (offset 70).
    bytes[70] = 0xAA;
    assert_eq!(
        initialize_record(
            module,
            closed.closed_types(),
            &module.types.structural_types,
            &module.types.structural_types[0],
            &[],
            &bytes,
        )
        .unwrap_err(),
        "private entry RAM padding must be initialized to canonical zero"
    );
}

#[test]
fn stored_boolean_carrier_cannot_masquerade_for_integer_field() {
    use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage, IntegerType};
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let mut module = record(
        &[StructuralFieldType::Scalar(ScalarType::Integer(u8_type))],
        vec![],
    );
    if let StructuralTypeShape::Record { fields, storage } =
        &mut module.types.structural_types[0].shape
    {
        *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 1,
            byte_alignment: 1,
        });
        fields[0].storage = Some(AuthoredFieldStorage::Scalar {
            byte_offset: 0,
            stored_scalar: Some(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        });
    }
    let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let module = closed.module();
    let error = initialize_record(
        module,
        closed.closed_types(),
        &module.types.structural_types,
        &module.types.structural_types[0],
        &[],
        &[1],
    )
    .expect_err("stored boolean carrier must not decode an integer logical field");
    assert_eq!(error, "private entry RAM codec changes scalar class");
}

#[test]
fn stored_integer_and_boolean_width_mismatch_rejected() {
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, BooleanWidth, IntegerType,
    };
    let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let mut module = record(
        &[StructuralFieldType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ))],
        vec![],
    );
    if let StructuralTypeShape::Record { fields, storage } =
        &mut module.types.structural_types[0].shape
    {
        *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 4,
        });
        fields[0].storage = Some(AuthoredFieldStorage::Scalar {
            byte_offset: 0,
            stored_scalar: Some(ScalarType::BooleanBits(BooleanWidth::new(32).unwrap())),
        });
    }
    let closed = terminal_codec::ClosedTerminalModule::new(module).unwrap();
    let module = closed.module();
    // Logical Boolean is 1-byte while stored BooleanBits is U32 (4 bytes): rejected cleanly.
    assert!(
        initialize_record(
            module,
            closed.closed_types(),
            &module.types.structural_types,
            &module.types.structural_types[0],
            &[],
            &[1, 0, 0, 0],
        )
        .is_err()
    );

    // Logical u8 stored in u16 (widened integer carrier) decodes validly when value fits u8,
    // and rejects out-of-range values cleanly.
    let u16_type = IntegerType::new(IntegerSign::Unsigned, 16).unwrap();
    let mut widened = record(
        &[StructuralFieldType::Scalar(ScalarType::Integer(u8_type))],
        vec![],
    );
    if let StructuralTypeShape::Record { fields, storage } =
        &mut widened.types.structural_types[0].shape
    {
        *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 2,
            byte_alignment: 2,
        });
        fields[0].storage = Some(AuthoredFieldStorage::Scalar {
            byte_offset: 0,
            stored_scalar: Some(ScalarType::Integer(u16_type)),
        });
    }
    let closed_widened = terminal_codec::ClosedTerminalModule::new(widened).unwrap();
    let widened = closed_widened.module();
    assert!(
        initialize_record(
            widened,
            closed_widened.closed_types(),
            &widened.types.structural_types,
            &widened.types.structural_types[0],
            &[],
            &[42, 0],
        )
        .is_ok()
    );
    assert!(
        initialize_record(
            widened,
            closed_widened.closed_types(),
            &widened.types.structural_types,
            &widened.types.structural_types[0],
            &[],
            &[0, 1],
        )
        .is_err()
    );
}

#[test]
fn private_entry_ram_rejects_additional_input_qualifications_and_ambiguous_schemas() {
    let mut parameter = terminal_psi::StructuralParameterDeclaration {
        place: PlaceId::new(1).unwrap(),
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: terminal_psi::StructuralAccess::SharedBorrow,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
    };
    assert!(parameter_allows_private_entry_ram(&parameter));

    parameter
        .additional_input_qualifications
        .push(terminal_psi::StructuralPathQualification {
            path: [].into(),
            domain: StructuralDomainId::new(1).unwrap(),
        });
    assert!(
        !parameter_allows_private_entry_ram(&parameter),
        "additional input qualifications cannot be established from raw private entry RAM"
    );

    let module = record(
        &[StructuralFieldType::Scalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ))],
        vec![],
    );
    let schema = module.types.structural_types[0].clone();
    assert_eq!(
        unique_schema_declaration(std::slice::from_ref(&schema), schema.id),
        Some(&schema)
    );
    assert_eq!(
        unique_schema_declaration(&[schema.clone(), schema.clone()], schema.id),
        None,
        "duplicate schema declarations must fail closed"
    );
}

#[test]
fn initialize_record_rejects_erased_lifetimes_cleanup_quotient_and_duplicate_field_ids() {
    let base = record(
        &[
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ],
        vec![],
    );
    let catalog = terminal_codec::ClosedTypeCatalog::default();

    let mut erased_lifetimes = base.clone();
    erased_lifetimes.types.structural_types[0].has_erased_lifetimes = true;
    assert_eq!(
        initialize_record(
            &erased_lifetimes,
            &catalog,
            &erased_lifetimes.types.structural_types,
            &erased_lifetimes.types.structural_types[0],
            &[],
            &[1, 1],
        )
        .unwrap_err(),
        "private entry RAM requires checked no-code cleanup custody"
    );

    let mut nominal_cleanup = base.clone();
    nominal_cleanup.types.structural_types[0].nominal_cleanup =
        Some(terminal_psi::NominalCleanupSelection {
            declaration: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
            cleanup_machine: Some(semantic_vocabulary::MachineId::new(1).unwrap()),
            authorized_consumers: vec![semantic_vocabulary::MachineId::new(1).unwrap()],
        });
    assert_eq!(
        initialize_record(
            &nominal_cleanup,
            &catalog,
            &nominal_cleanup.types.structural_types,
            &nominal_cleanup.types.structural_types[0],
            &[],
            &[1, 1],
        )
        .unwrap_err(),
        "private entry RAM requires checked no-code cleanup custody"
    );

    let mut quotient = base.clone();
    quotient.types.structural_types[0].quotient_carrier = Some(StructuralTypeId::new(9).unwrap());
    assert_eq!(
        initialize_record(
            &quotient,
            &catalog,
            &quotient.types.structural_types,
            &quotient.types.structural_types[0],
            &[],
            &[1, 1],
        )
        .unwrap_err(),
        "private entry RAM does not establish declaration predicates"
    );

    let mut duplicate_field_id = base;
    if let StructuralTypeShape::Record { fields, storage } =
        &mut duplicate_field_id.types.structural_types[0].shape
    {
        *storage = StructuralRecordStorage::Authored(semantic_vocabulary::AuthoredRecordStorage {
            byte_size: 2,
            byte_alignment: 1,
        });
        fields[0].storage = Some(semantic_vocabulary::AuthoredFieldStorage::Scalar {
            byte_offset: 0,
            stored_scalar: None,
        });
        fields[1].storage = Some(semantic_vocabulary::AuthoredFieldStorage::Scalar {
            byte_offset: 1,
            stored_scalar: None,
        });
        fields[1].id = fields[0].id;
    }
    assert_eq!(
        initialize_record(
            &duplicate_field_id,
            &catalog,
            &duplicate_field_id.types.structural_types,
            &duplicate_field_id.types.structural_types[0],
            &[],
            &[1, 1],
        )
        .unwrap_err(),
        "private entry RAM record repeats a field identity"
    );
}
