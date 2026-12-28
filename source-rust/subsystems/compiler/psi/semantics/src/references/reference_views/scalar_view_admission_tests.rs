// Unit tests for byte-view reborrow access ceilings and scalar reference
// view admission rules.

use super::*;
use semantic_vocabulary::{IntegerSign, IntegerType, StructuralTypeId};
use terminal_psi::{StructuralFieldType, TerminalIdentityIndex};

fn integer(sign: IntegerSign, bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(sign, bits).expect("fixed integer"))
}

fn primitive(raw: u64, scalar: ScalarType) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(raw).expect("type identity"),
        identity: TerminalIdentityIndex(raw as u32),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::PrimitiveScalar(scalar),
    }
}

#[test]
fn byte_view_reborrows_require_source_authority_and_respect_every_ceiling() {
    use StructuralAccess::{MutableBorrow, Owned, SharedBorrow, WriteOnlyBorrow};
    let view = |access| {
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access,
        })
    };
    let modes = [Owned, SharedBorrow, MutableBorrow, WriteOnlyBorrow];
    let ceilings = [
        None,
        Some(Owned),
        Some(SharedBorrow),
        Some(MutableBorrow),
        Some(WriteOnlyBorrow),
    ];
    for requested in modes {
        for granted in modes {
            for occurrence in ceilings {
                for source in ceilings {
                    for destination in ceilings {
                        let limits = [occurrence, source, destination];
                        let expected = requested.admits(granted)
                            && (source.is_some() || occurrence.is_some())
                            && limits
                                .into_iter()
                                .flatten()
                                .all(|limit| requested.admits_referent(limit));
                        assert_eq!(
                            descriptor_reborrow_shapes_match(
                                &view(source),
                                granted,
                                occurrence,
                                &view(destination),
                                requested
                            ),
                            expected,
                            "{granted:?} -> {requested:?} with {limits:?}"
                        );
                    }
                }
            }
        }
    }
}

// `@mutable pair.start as @mutable u32` over an i32 field: every bit pattern is
// valid in both carriers, so every borrow access admits the view, but an
// owned value is never reinterpreted in place.
#[test]
fn equal_width_integer_views_admit_every_borrow() {
    let signed = integer(IntegerSign::Signed, 32);
    let unsigned = integer(IntegerSign::Unsigned, 32);
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        assert!(scalar_reference_view_admits(access, signed, unsigned));
        assert!(scalar_reference_view_admits(access, unsigned, signed));
    }
    assert!(!scalar_reference_view_admits(
        StructuralAccess::Owned,
        signed,
        unsigned
    ));
}

// Every bool reads as a valid u8, but a u8 write of 2 would leave invalid
// bool storage: only the direction the view's operations need is admitted.
#[test]
fn one_way_views_admit_only_the_operations_they_keep_valid() {
    let byte = integer(IntegerSign::Unsigned, 8);
    let boolean = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    assert!(scalar_reference_view_admits(
        StructuralAccess::SharedBorrow,
        boolean,
        byte
    ));
    assert!(!scalar_reference_view_admits(
        StructuralAccess::MutableBorrow,
        boolean,
        byte
    ));
    assert!(!scalar_reference_view_admits(
        StructuralAccess::WriteOnlyBorrow,
        boolean,
        byte
    ));
    assert!(scalar_reference_view_admits(
        StructuralAccess::WriteOnlyBorrow,
        byte,
        boolean
    ));
    assert!(!scalar_reference_view_admits(
        StructuralAccess::SharedBorrow,
        byte,
        boolean
    ));
}

#[test]
fn borrowed_fields_present_only_admitted_scalar_views() {
    let signed = StructuralFieldType::Scalar(integer(IntegerSign::Signed, 32));
    let unsigned = primitive(7, integer(IntegerSign::Unsigned, 32));
    assert_eq!(
        borrowed_field_presentation(&signed, StructuralAccess::MutableBorrow, Some(&unsigned)),
        Some(StructuralFieldType::Structural(unsigned.id))
    );
    let boolean = StructuralFieldType::Scalar(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    ));
    let byte = primitive(8, integer(IntegerSign::Unsigned, 8));
    assert_eq!(
        borrowed_field_presentation(&boolean, StructuralAccess::SharedBorrow, Some(&byte)),
        Some(StructuralFieldType::Structural(byte.id))
    );
    assert_eq!(
        borrowed_field_presentation(&boolean, StructuralAccess::MutableBorrow, Some(&byte)),
        Some(boolean)
    );
}

#[test]
fn nested_canonical_byte_view_fails_closed_for_mutable_and_write_only_borrows() {
    use language_core::BindingRelevance;
    use semantic_vocabulary::StructuralFieldId;
    use terminal_psi::{
        ByteSequenceCarrier, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralPathSegment,
    };

    let mut holder = primitive(1, integer(IntegerSign::Unsigned, 8));
    let mut byte_view = primitive(2, integer(IntegerSign::Unsigned, 8));
    let field_id = StructuralFieldId::new(1).expect("field id");
    holder.shape = StructuralTypeShape::Record {
        storage: terminal_psi::StructuralRecordStorage::Packed,
        fields: vec![StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: field_id,
            identity: TerminalIdentityIndex(1),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(byte_view.id),
            inline_carrier: None,
            storage: None,
        }],
    };
    byte_view.shape =
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None });
    let types = vec![holder, byte_view];
    let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    let nested_index_path = [
        StructuralPathSegment::Field(TerminalIdentityIndex(1)),
        StructuralPathSegment::FixedIndex(0),
    ];

    assert!(reference_source_projection_accessible(
        &index,
        types[0].id,
        StructuralMultiplicity::Affine,
        StructuralAccess::MutableBorrow,
        &nested_index_path,
        StructuralAccess::SharedBorrow,
    ));
    assert!(!reference_source_projection_accessible(
        &index,
        types[0].id,
        StructuralMultiplicity::Affine,
        StructuralAccess::MutableBorrow,
        &nested_index_path,
        StructuralAccess::MutableBorrow,
    ));
    assert!(!reference_source_projection_accessible(
        &index,
        types[0].id,
        StructuralMultiplicity::Affine,
        StructuralAccess::MutableBorrow,
        &nested_index_path,
        StructuralAccess::WriteOnlyBorrow,
    ));
}

#[test]
fn plain_storage_rejects_access_view_and_accessor_records() {
    use language_core::BindingRelevance;
    use semantic_vocabulary::{AuthoredRecordStorage, StructuralFieldId};
    use terminal_psi::{StructuralFieldDeclaration, StructuralRecordStorage};

    let u32_scalar = integer(IntegerSign::Unsigned, 32);
    let make_record = |raw, storage| {
        let mut decl = primitive(raw, u32_scalar);
        decl.shape = StructuralTypeShape::Record {
            storage,
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                id: StructuralFieldId::new(raw).expect("field id"),
                identity: TerminalIdentityIndex(raw as u32),
                relevance: BindingRelevance::Relevant,
                field_type: StructuralFieldType::Scalar(u32_scalar),
                inline_carrier: None,
                storage: None,
            }],
        };
        decl
    };
    let authored = AuthoredRecordStorage {
        byte_size: 4,
        byte_alignment: 4,
    };
    let types = vec![
        make_record(1, StructuralRecordStorage::Packed),
        make_record(2, StructuralRecordStorage::Authored(authored)),
        make_record(3, StructuralRecordStorage::AccessView(authored)),
        make_record(4, StructuralRecordStorage::Accessor(authored)),
    ];
    let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);
    assert!(plain_storage(&index, types[0].id, &mut Vec::new()));
    assert!(plain_storage(&index, types[1].id, &mut Vec::new()));
    assert!(!plain_storage(&index, types[2].id, &mut Vec::new()));
    assert!(!plain_storage(&index, types[3].id, &mut Vec::new()));
}

#[test]
fn borrowed_field_presentation_refuses_linear_or_requires_scalar_targets() {
    use semantic_vocabulary::Proposition;

    let signed = StructuralFieldType::Scalar(integer(IntegerSign::Signed, 32));
    let mut requires_target = primitive(10, integer(IntegerSign::Unsigned, 32));
    requires_target.requires.push(Proposition::Truth);
    let mut linear_target = primitive(11, integer(IntegerSign::Unsigned, 32));
    linear_target.owns_linear_claim = true;

    assert_eq!(
        borrowed_field_presentation(
            &signed,
            StructuralAccess::MutableBorrow,
            Some(&requires_target),
        ),
        Some(signed.clone())
    );
    assert_eq!(
        borrowed_field_presentation(
            &signed,
            StructuralAccess::SharedBorrow,
            Some(&linear_target),
        ),
        Some(signed)
    );
}

#[test]
fn reference_referent_compatible_enforces_scalar_invariants_directionally() {
    use semantic_vocabulary::{BoundedIntegerType, IntegerValue, Proposition};

    let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).expect("u32");
    let u32_scalar = ScalarType::Integer(u32_type);
    let bounded = BoundedIntegerType::new(
        u32_type,
        IntegerValue::Unsigned(1),
        IntegerValue::Unsigned(10),
    )
    .expect("bounded u32");

    let plain = primitive(1, u32_scalar);
    let mut bounded_declaration = primitive(2, u32_scalar);
    bounded_declaration.scalar_restriction = Some(StructuralFieldType::BoundedInteger(
        std::sync::Arc::new(bounded),
    ));
    let mut requires_declaration = primitive(3, u32_scalar);
    requires_declaration.requires.push(Proposition::Truth);
    let mut linear_declaration = primitive(4, u32_scalar);
    linear_declaration.owns_linear_claim = true;

    let types = vec![
        plain,
        bounded_declaration,
        requires_declaration,
        linear_declaration,
    ];
    let index = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(&types);

    // Same type identity always stays compatible.
    assert!(reference_referent_compatible(
        &index,
        types[1].id,
        types[1].id,
        StructuralAccess::MutableBorrow,
    ));

    // Weakening a restricted source: shared reads are valid, writes are not.
    for restricted in [types[1].id, types[2].id, types[3].id] {
        assert!(reference_referent_compatible(
            &index,
            restricted,
            types[0].id,
            StructuralAccess::SharedBorrow,
        ));
        assert!(!reference_referent_compatible(
            &index,
            restricted,
            types[0].id,
            StructuralAccess::MutableBorrow,
        ));
        assert!(!reference_referent_compatible(
            &index,
            restricted,
            types[0].id,
            StructuralAccess::WriteOnlyBorrow,
        ));
    }

    // Strengthening an unrestricted source: reads/mutable views are forbidden;
    // write-only views stay valid only for non-linear targets.
    for restricted in [types[1].id, types[2].id] {
        assert!(!reference_referent_compatible(
            &index,
            types[0].id,
            restricted,
            StructuralAccess::SharedBorrow,
        ));
        assert!(!reference_referent_compatible(
            &index,
            types[0].id,
            restricted,
            StructuralAccess::MutableBorrow,
        ));
        assert!(reference_referent_compatible(
            &index,
            types[0].id,
            restricted,
            StructuralAccess::WriteOnlyBorrow,
        ));
    }
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        assert!(!reference_referent_compatible(
            &index,
            types[0].id,
            types[3].id,
            access,
        ));
    }
}
