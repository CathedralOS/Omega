// Unit tests for byte-carrier record decoding (`byte_record`) and mutable byte-descriptor leaf-copy boundaries (`leaf_copy`).
use super::*;
use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
use crate::engine::calls::frames::tests::empty_program;
use crate::storage::scalar_storage::ScalarCell;
use semantic_vocabulary::{BoundedIntegerType, PlaceId, StructuralFieldId};
use std::sync::Arc;
use terminal_psi::{
    ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralOperationResult,
    StructuralRecordStorage, StructuralTypeDeclaration,
};

const BYTE: u64 = 1;
const ARRAY: u64 = 2;
const RECORD: u64 = 3;

fn ty(id: u64) -> StructuralTypeId {
    StructuralTypeId::new(id).unwrap()
}

fn byte_type() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 8).unwrap()
}

fn declaration(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty(id),
        identity: terminal_psi::TerminalIdentityIndex(0),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
    }
}

fn field(id: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(id).unwrap(),
        identity: terminal_psi::TerminalIdentityIndex(id as u32),
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

/// Executes the copy of `record { digit: u8 in 0..=9, raw: u8 }` from
/// `bytes` at `start` and returns the published fields.
fn copy(
    bytes: &[u8],
    start: u64,
    qualifications: Vec<StructuralDomainId>,
    configure: impl FnOnce(&mut terminal_psi::TerminalModule),
) -> Result<(ScalarCell, ScalarCell), TerminalInterpretError> {
    let digit = StructuralFieldType::BoundedInteger(std::sync::Arc::new(
        BoundedIntegerType::new(
            byte_type(),
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(9),
        )
        .unwrap(),
    ));
    let mut program = empty_program();
    let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
    module.types.structural_types = vec![
        declaration(
            BYTE,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(byte_type())),
        ),
        declaration(
            ARRAY,
            StructuralTypeShape::FixedArray {
                element: ty(BYTE),
                length: ArrayExtent::Literal(bytes.len() as u64),
            },
        ),
        declaration(
            RECORD,
            StructuralTypeShape::Record {
                fields: vec![
                    field(1, digit),
                    field(
                        2,
                        StructuralFieldType::Scalar(ScalarType::Integer(byte_type())),
                    ),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    configure(module);
    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();
    let array = execution.local_structural_identities.allocate().unwrap();
    execution
        .structural_byte_storage
        .insert(
            StructuralRuntimePlace {
                opaque_identity: array,
                path: Vec::new(),
            },
            StructuralByteArrayStorage::new(
                ty(ARRAY),
                ByteSequenceView::new(ByteSequenceStorage::copy(bytes, None).unwrap()),
                None,
            ),
        )
        .unwrap();
    let source = PlaceId::new(8).unwrap();
    execution
        .structural_values
        .insert(
            source,
            TerminalStructuralValue::minted(array, ty(ARRAY), Vec::new()),
        )
        .unwrap();
    let result = StructuralOperationResult {
        place: PlaceId::new(9).unwrap(),
        structural_type: ty(RECORD),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: qualifications.into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    };
    let destination = result.place;
    let operation = terminal_psi::Operation::unsuspended(
        semantic_vocabulary::OperationId::new(1).unwrap(),
        terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(result)),
        OperationKind::StructuralLeafCopy {
            source,
            path: vec![StructuralPathSegment::FixedIndex(start)],
        },
    );
    if let Err(error) = execution.execute_structural_leaf_copy(&operation) {
        assert!(!execution.structural_values.contains_key(&destination));
        assert!(execution.structural_scalar_fields.keys().next().is_none());
        return Err(error);
    }
    let copied = StructuralRuntimePlace::from(execution.structural_value(destination)?);
    let read = |id| {
        execution
            .structural_scalar_fields
            .get(&StructuralScalarRuntimeField::member(
                copied.clone(),
                StructuralFieldId::new(id).unwrap(),
            ))
            .cloned()
            .unwrap()
    };
    Ok((read(1), read(2)))
}

fn byte(value: u128) -> ScalarCell {
    ScalarCell::Local(TerminalScalarValue::Integer {
        scalar_type: byte_type(),
        value: IntegerValue::Unsigned(value),
    })
}

#[test]
fn byte_carrier_copy_reads_fields_within_their_declared_range() {
    assert_eq!(
        copy(&[9, 200, 0, 0], 0, Vec::new(), |_| {}).unwrap(),
        (byte(9), byte(200))
    );
}

#[test]
fn byte_carrier_copy_preserves_the_high_byte_of_wide_fields() {
    use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage};

    for width in [72, 128] {
        let integer = IntegerType::new(IntegerSign::Unsigned, width).unwrap();
        let expected = (1u128 << (width - 1)) | 0x1234;
        let mut bytes = [0u8; 18];
        bytes[1] = 9;
        bytes[2..].copy_from_slice(&expected.to_le_bytes());
        let result = copy(&bytes, 1, Vec::new(), |module| {
            let record = module.types.structural_types.last_mut().unwrap();
            let StructuralTypeShape::Record { fields, storage } = &mut record.shape else {
                unreachable!()
            };
            *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
                byte_size: 17,
                byte_alignment: 1,
            });
            for (index, field) in fields.iter_mut().enumerate() {
                field.storage = Some(AuthoredFieldStorage::Scalar {
                    byte_offset: index as u64,
                    stored_scalar: None,
                });
            }
            fields[1].field_type = StructuralFieldType::Scalar(ScalarType::Integer(integer));
        });
        let wide_field = ScalarCell::Local(TerminalScalarValue::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(expected),
        });
        assert_eq!(result.unwrap(), (byte(9), wide_field));
    }
}

#[test]
fn byte_carrier_copy_refuses_a_byte_outside_a_bounded_field() {
    // Only the bounded field changes: 10 is outside `0..=9`.
    assert!(copy(&[10, 200, 0, 0], 0, Vec::new(), |_| {}).is_err());
}

#[test]
fn byte_carrier_copy_refuses_a_domain_the_bytes_cannot_establish() {
    let domain = StructuralDomainId::new(1).unwrap();
    assert!(copy(&[9, 200, 0, 0], 0, vec![domain], |_| {}).is_err());
}

#[test]
fn byte_carrier_copy_checks_the_record_requirement_on_the_decoded_fields() {
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, Proposition, ScalarTerm,
    };

    // Both fields accept either input on its own. The record also requires digit <= raw.
    let field = |id| ScalarTerm::IntegerField {
        version: ContentPlaceVersion::Current,
        root: PlaceId::new(1).unwrap(),
        path: vec![CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(id).unwrap(),
        )],
        scalar_type: byte_type(),
    };
    let within = Proposition::LessOrEqual(field(1), field(2));
    let require_order = |module: &mut terminal_psi::TerminalModule| {
        module.types.structural_types.last_mut().unwrap().requires = vec![within.clone()];
    };
    assert_eq!(
        copy(&[9, 9, 0, 0], 0, vec![], require_order).unwrap(),
        (byte(9), byte(9))
    );
    assert!(matches!(
        copy(&[9, 8, 0, 0], 0, vec![], require_order),
        Err(TerminalInterpretError::StructuralContentsResultInvalid {
            reason: "the decoded fields violate the record requirement"
        })
    ));
}

#[test]
fn byte_carrier_copy_refuses_a_named_domain_on_a_scalar_field() {
    use semantic_vocabulary::{
        DomainSemanticId, QualifiedScalarType, ScalarDomainId, ScalarQualificationSetId,
    };
    use terminal_psi::{ScalarDomainDeclaration, ScalarFieldQualification, ScalarQualificationSet};

    let result = copy(&[9, 9, 0, 0], 0, vec![], |module| {
        let catalog = &mut module.types.scalar_qualifications;
        let domain = ScalarDomainId::new(1).unwrap();
        let set = ScalarQualificationSetId::new(1);
        let carrier = ScalarType::Integer(byte_type());
        catalog.domains.push(ScalarDomainDeclaration {
            id: domain,
            carrier,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity: terminal_psi::TerminalIdentityIndex(0),
            required_memberships: None,
            predicate: None,
            establishment_routes: Some(Vec::new()),
            access_policy: None,
        });
        catalog.sets.push(ScalarQualificationSet {
            id: set,
            domains: vec![domain],
        });
        catalog.fields.push(ScalarFieldQualification {
            field: StructuralFieldId::new(2).unwrap(),
            value_type: QualifiedScalarType {
                scalar_type: carrier,
                qualifications: set,
                secrecy: Default::default(),
            },
        });
    });
    assert!(matches!(
        result,
        Err(TerminalInterpretError::UnsupportedSemanticVariant(
            "raw bytes do not establish a declared scalar field domain"
        ))
    ));
}

#[test]
fn byte_carrier_copy_requires_room_for_the_records_trailing_padding() {
    use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage};

    fn padded(module: &mut terminal_psi::TerminalModule) {
        let record = module.types.structural_types.last_mut().unwrap();
        let StructuralTypeShape::Record { fields, storage } = &mut record.shape else {
            unreachable!()
        };
        *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 1,
        });
        for (offset, field) in fields.iter_mut().enumerate() {
            field.storage = Some(AuthoredFieldStorage::Scalar {
                byte_offset: offset as u64,
                stored_scalar: None,
            });
        }
    }
    let bytes = [9, 8, 7, 6];
    assert_eq!(copy(&bytes, 0, vec![], padded).unwrap(), (byte(9), byte(8)));
    assert!(matches!(
        copy(&bytes, 1, vec![], padded).unwrap_err(),
        TerminalInterpretError::StructuralContentsResultInvalid {
            reason: "the byte array does not contain the complete record footprint"
        }
    ));
}

#[test]
fn shared_byte_view_reborrow_from_structural_mutable_descriptor_succeeds() {
    use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage;

    const VIEW: u64 = 4;

    let mut program = empty_program();
    let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
    module.types.structural_types = vec![
        declaration(
            BYTE,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(byte_type())),
        ),
        declaration(
            ARRAY,
            StructuralTypeShape::FixedArray {
                element: ty(BYTE),
                length: ArrayExtent::Literal(4),
            },
        ),
        declaration(
            VIEW,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
        ),
    ];
    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();

    let backing_id = execution.local_structural_identities.allocate().unwrap();
    let backing_val = TerminalStructuralValue::minted(backing_id, ty(VIEW), Vec::new());
    let backing_place = StructuralRuntimePlace::from(&backing_val);
    execution
        .structural_byte_storage
        .insert(
            backing_place.clone(),
            StructuralByteArrayStorage::new(
                ty(ARRAY),
                ByteSequenceView::new(ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap()),
                None,
            ),
        )
        .unwrap();

    let source_id = execution.local_structural_identities.allocate().unwrap();
    let source_val = TerminalStructuralValue::minted(source_id, ty(VIEW), Vec::new());
    let source_place = PlaceId::new(8).unwrap();
    execution
        .structural_values
        .insert(source_place, source_val.clone())
        .unwrap();
    execution
        .live_affine_frontier
        .insert(terminal_psi::StructuralAffineDiscard {
            place: source_place,
            structural_type: ty(VIEW),
            path: Vec::new(),
        });
    execution
        .structural_byte_descriptors
        .insert(
            StructuralRuntimePlace::from(&source_val),
            ByteSequenceBinding::MutableArray {
                array: ArrayStorage::from(backing_place),
                array_type: ty(ARRAY),
                offset: 0,
                length: 4,
                referent: backing_val,
                descriptor_home: Some(source_val),
            },
        )
        .unwrap();

    let dest_place = PlaceId::new(9).unwrap();
    let result = StructuralOperationResult {
        place: dest_place,
        structural_type: ty(VIEW),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    };
    let operation = terminal_psi::Operation::unsuspended(
        semantic_vocabulary::OperationId::new(1).unwrap(),
        terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(result)),
        OperationKind::StructuralLeafCopy {
            source: source_place,
            path: Vec::new(),
        },
    );
    execution.execute_structural_leaf_copy(&operation).unwrap();
    let copied = execution.byte_sequence_values.require(&dest_place).unwrap();
    assert_eq!(copied.immutable().unwrap().bytes(), &[1, 2, 3, 4]);
}

#[test]
fn record_leaf_copy_still_refuses_nested_mutable_byte_descriptor() {
    use crate::boundary::structural_inputs::byte_arrays::storage::ArrayStorage;

    const MUT_VIEW: u64 = 4;
    const HOLDER: u64 = 5;

    let mut program = empty_program();
    let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
    module.types.structural_types = vec![
        declaration(
            BYTE,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(byte_type())),
        ),
        declaration(
            ARRAY,
            StructuralTypeShape::FixedArray {
                element: ty(BYTE),
                length: ArrayExtent::Literal(4),
            },
        ),
        declaration(
            MUT_VIEW,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        ),
        declaration(
            HOLDER,
            StructuralTypeShape::Record {
                fields: vec![field(1, StructuralFieldType::Structural(ty(MUT_VIEW)))],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();

    let backing_id = execution.local_structural_identities.allocate().unwrap();
    let backing_val = TerminalStructuralValue::minted(backing_id, ty(ARRAY), Vec::new());
    let backing_place = StructuralRuntimePlace::from(&backing_val);
    execution
        .structural_byte_storage
        .insert(
            backing_place.clone(),
            StructuralByteArrayStorage::new(
                ty(ARRAY),
                ByteSequenceView::new(ByteSequenceStorage::copy(&[1, 2, 3, 4], None).unwrap()),
                None,
            ),
        )
        .unwrap();

    let holder_id = execution.local_structural_identities.allocate().unwrap();
    let holder_val = TerminalStructuralValue::minted(holder_id, ty(HOLDER), Vec::new());
    let holder_place = PlaceId::new(8).unwrap();
    execution
        .structural_values
        .insert(holder_place, holder_val.clone())
        .unwrap();
    let mut field_home = holder_val;
    field_home.path.push(StructuralPathSegment::Field(
        terminal_psi::TerminalIdentityIndex(1),
    ));
    execution
        .structural_byte_descriptors
        .insert(
            StructuralRuntimePlace::from(&field_home),
            ByteSequenceBinding::MutableArray {
                array: ArrayStorage::from(backing_place),
                array_type: ty(ARRAY),
                offset: 0,
                length: 4,
                referent: backing_val,
                descriptor_home: Some(field_home),
            },
        )
        .unwrap();

    let dest_place = PlaceId::new(9).unwrap();
    let result = StructuralOperationResult {
        place: dest_place,
        structural_type: ty(HOLDER),
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        qualification_establishments: Vec::new().into(),
        claims: Vec::new().into(),
    };
    let operation = terminal_psi::Operation::unsuspended(
        semantic_vocabulary::OperationId::new(1).unwrap(),
        terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(result)),
        OperationKind::StructuralLeafCopy {
            source: holder_place,
            path: Vec::new(),
        },
    );
    assert!(execution.execute_structural_leaf_copy(&operation).is_err());
}
