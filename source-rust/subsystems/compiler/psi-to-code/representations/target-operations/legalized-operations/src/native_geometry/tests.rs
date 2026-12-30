// Unit tests for `NativeGeometry`, `NativeGeometries` catalog sharing, and storage/projection layout rules.

use super::{NativeGeometries, NativeGeometry, StorageLayoutInputs};
use crate::structural_inputs::structural_reference_input as geometry;
use calling_conventions::ValueShape;
use semantic_vocabulary::{
    AuthoredRecordStorage, IntegerSign, IntegerType, ScalarType, StructuralTypeId,
};
use terminal_psi::{
    ArrayExtent, StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalIdentityIndex,
};

fn declaration(id: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(u64::from(id)).unwrap(),
        identity: TerminalIdentityIndex(id),
        shape,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    }
}

#[test]
fn a_package_witness_and_an_execution_owner_keep_their_own_layouts() {
    let target = target::NativeTarget::linux_x64();
    let witness = declaration(1, StructuralTypeShape::Opaque);
    let reference = declaration(
        2,
        StructuralTypeShape::Reference {
            referent: witness.id,
            access: terminal_psi::StructuralAccess::SharedBorrow,
        },
    );
    let mut owner = declaration(
        3,
        StructuralTypeShape::BorrowingOpaque {
            lifetime_count: std::num::NonZeroU32::MIN,
        },
    );
    owner.owns_linear_claim = true;
    owner.multiplicity = terminal_psi::StructuralMultiplicity::Linear;
    let witnesses = [witness.id];
    let homes = [runtime_abi::ExecutionOwnerHome::for_target(owner.id, target).unwrap()];
    let mut other_owner = owner.clone();
    other_owner.id = StructuralTypeId::new(4).unwrap();
    let rows = [witness, reference, owner, other_owner];
    let package = StorageLayoutInputs {
        package_witnesses: &witnesses,
        ..Default::default()
    };
    let both = StorageLayoutInputs {
        execution_owners: &homes,
        ..package
    };
    let geometries = NativeGeometries::new(
        [(rows.as_slice(), package), (rows.as_slice(), both)].into_iter(),
        target,
    )
    .unwrap();
    let package_only = geometries.get(&rows, package).unwrap();
    let with_owner = geometries.get(&rows, both).unwrap();
    assert_eq!(package_only.shape(rows[1].id).unwrap().byte_size, 16);
    assert!(package_only.shape(rows[2].id).is_err());
    assert_eq!(with_owner.shape(rows[1].id).unwrap().byte_size, 16);
    let owner_shape = ValueShape::integer(8, 8);
    assert_eq!(with_owner.shape(rows[2].id), Ok(owner_shape));
    assert_eq!(
        geometry::owned_storage_shape(rows[2].id, with_owner),
        Some(owner_shape)
    );
    assert_eq!(
        geometry::owned_storage_shape(rows[2].id, package_only),
        None
    );
    assert_eq!(geometry::owned_storage_shape(rows[0].id, with_owner), None);
    assert_eq!(geometry::owned_storage_shape(rows[3].id, with_owner), None);
}

#[test]
fn copied_declarations_can_have_distinct_package_reference_layouts() {
    let witness = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let declarations = [
        declaration(1, StructuralTypeShape::Opaque),
        declaration(
            2,
            StructuralTypeShape::Reference {
                referent: witness,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
        ),
    ];
    let witnesses = [witness];
    let raw = StorageLayoutInputs::default();
    let package = StorageLayoutInputs {
        package_witnesses: &witnesses,
        ..raw
    };
    let catalogs = NativeGeometries::new(
        [
            (declarations.as_slice(), raw),
            (declarations.as_slice(), package),
        ]
        .into_iter(),
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    assert_eq!(
        catalogs
            .get(&declarations, raw)
            .unwrap()
            .shape(reference)
            .unwrap()
            .byte_size,
        8
    );
    assert_eq!(
        catalogs
            .get(&declarations, package)
            .unwrap()
            .shape(reference)
            .unwrap()
            .byte_size,
        16
    );
}

#[test]
fn shared_declarations_keep_distinct_owned_storage_bounds() {
    let element = StructuralTypeId::new(1).unwrap();
    let owned = StructuralTypeId::new(2).unwrap();
    let rows = vec![
        declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
        ),
        declaration(
            2,
            StructuralTypeShape::ElementView {
                element,
                access: None,
            },
        ),
    ];
    let small = [(owned, 1)];
    let large = [(owned, 5)];
    let small = StorageLayoutInputs {
        owned_sequences: &small,
        ..Default::default()
    };
    let large = StorageLayoutInputs {
        owned_sequences: &large,
        ..Default::default()
    };
    let prepared = NativeGeometries::new(
        [
            (rows.as_slice(), small),
            (rows.as_slice(), large),
            (rows.as_slice(), small),
        ]
        .into_iter(),
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    assert_eq!(prepared.catalogs.len(), 2);
    assert_eq!(
        prepared.get(&rows, small).unwrap().shape(owned).unwrap(),
        ValueShape::integer(16, 8)
    );
    assert_eq!(
        prepared.get(&rows, large).unwrap().shape(owned).unwrap(),
        ValueShape::integer(32, 8)
    );
    assert_eq!(
        prepared
            .get(&rows, small)
            .unwrap()
            .storage_region(owned, &[])
            .unwrap()
            .byte_length,
        16
    );
    assert_eq!(
        prepared
            .get(&rows, large)
            .unwrap()
            .storage_region(owned, &[])
            .unwrap()
            .byte_length,
        32
    );
    assert!(
        prepared
            .get(&rows, StorageLayoutInputs::default())
            .is_none()
    );
}

#[test]
fn native_geometry_preparation_shares_catalogs_without_eager_layout_rejection() {
    let root = StructuralTypeId::new(1).unwrap();
    let deferred = StructuralTypeId::new(2).unwrap();
    let declarations = [
        declaration(
            1,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 32,
                    byte_alignment: 16,
                }),
            },
        ),
        declaration(
            2,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::TargetLayout(terminal_psi::LayoutApplicationId(
                    1,
                )),
            },
        ),
    ];
    let prepared = NativeGeometries::new(
        [
            (declarations.as_slice(), StorageLayoutInputs::default()),
            (declarations.as_slice(), StorageLayoutInputs::default()),
        ]
        .into_iter(),
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let shared = super::FrozenNativeGeometries::new(
        std::iter::repeat_n((declarations.as_slice(), StorageLayoutInputs::default()), 4),
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    assert_eq!(shared.layouts.len(), 1);
    std::thread::scope(|scope| {
        for _worker in 0..4 {
            scope.spawn(|| {
                let shared_geometry = shared
                    .get(&declarations, StorageLayoutInputs::default())
                    .unwrap();
                let resolver =
                    NativeGeometry::new(&declarations, target::NativeTarget::linux_x64()).unwrap();
                for id in [root, deferred, StructuralTypeId::new(3).unwrap()] {
                    assert_eq!(shared_geometry.shape(id), resolver.shape(id));
                    assert_eq!(
                        shared_geometry.owned_sequence(id),
                        resolver.owned_sequence(id)
                    );
                    assert_eq!(
                        shared_geometry.scalar_storage_type(id),
                        resolver.scalar_storage_type(id)
                    );
                    assert_eq!(
                        shared_geometry
                            .formal_storage_shape(id, terminal_psi::StructuralAccess::SharedBorrow),
                        resolver
                            .formal_storage_shape(id, terminal_psi::StructuralAccess::SharedBorrow)
                    );
                }
            });
        }
    });
    assert_eq!(prepared.catalogs.len(), 1);
    let first = prepared
        .get(&declarations, StorageLayoutInputs::default())
        .unwrap();
    assert!(std::ptr::eq(
        first,
        prepared
            .get(&declarations, StorageLayoutInputs::default())
            .unwrap()
    ));
    assert_eq!(
        geometry::shape(root, first),
        Some(ValueShape::integer(32, 16))
    );
    assert_eq!(geometry::shape(deferred, first), None);
    assert_eq!(
        geometry::shape(root, first),
        Some(ValueShape::integer(32, 16))
    );
    assert!(
        NativeGeometry::new(
            &[declarations[0].clone(), declarations[0].clone()],
            target::NativeTarget::linux_x64()
        )
        .is_err()
    );
}

#[test]
fn native_geometry_storage_does_not_grant_scalar_instruction_support() {
    let narrow = StructuralTypeId::new(1).unwrap();
    let narrow_array = StructuralTypeId::new(2).unwrap();
    let wide = StructuralTypeId::new(3).unwrap();
    let wide_array = StructuralTypeId::new(4).unwrap();
    let narrow_carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap());
    let wide_carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let declarations = [
        declaration(1, StructuralTypeShape::PrimitiveScalar(narrow_carrier)),
        declaration(
            2,
            StructuralTypeShape::FixedArray {
                element: narrow,
                length: ArrayExtent::Literal(3),
            },
        ),
        declaration(3, StructuralTypeShape::PrimitiveScalar(wide_carrier)),
        declaration(
            4,
            StructuralTypeShape::FixedArray {
                element: wide,
                length: ArrayExtent::Literal(3),
            },
        ),
    ];
    let prepared = NativeGeometry::new(&declarations, target::NativeTarget::linux_x64()).unwrap();
    // Widths <= 64 bits fit a single register and support primitive array operations.
    assert_eq!(
        geometry::shape(narrow, &prepared),
        Some(ValueShape::integer(2, 2))
    );
    assert_eq!(
        geometry::scalar_shape(narrow_carrier),
        Some(ValueShape::integer(2, 2))
    );
    assert_eq!(
        geometry::primitive_array_shape(narrow_array, &prepared),
        Some(ValueShape::integer(6, 2))
    );
    // Widths > 64 bits have storage geometry without granting single-register scalar support.
    assert_eq!(
        geometry::shape(wide, &prepared),
        Some(ValueShape::integer(16, 8))
    );
    assert_eq!(
        geometry::shape(wide_array, &prepared),
        Some(ValueShape::integer(48, 8))
    );
    assert_eq!(geometry::scalar_shape(wide_carrier), None);
    assert_eq!(geometry::primitive_array_shape(wide_array, &prepared), None);
}

#[test]
fn native_geometry_projection_keeps_the_authored_array_footprint() {
    use semantic_vocabulary::{AuthoredFieldStorage, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralPathSegment,
    };
    let root = StructuralTypeId::new(1).unwrap();
    let array = StructuralTypeId::new(2).unwrap();
    let element = StructuralTypeId::new(3).unwrap();
    let field = StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        id: StructuralFieldId::new(1).unwrap(),
        identity: TerminalIdentityIndex(4),
        relevance: BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(array),
        inline_carrier: None,
        storage: Some(AuthoredFieldStorage::Repeated {
            byte_offset: 8,
            element_stride: 8,
        }),
    };
    let mut declarations = [
        declaration(
            1,
            StructuralTypeShape::Record {
                fields: vec![field.clone()],
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 32,
                    byte_alignment: 8,
                }),
            },
        ),
        declaration(
            2,
            StructuralTypeShape::FixedArray {
                element,
                length: ArrayExtent::Literal(3),
            },
        ),
        declaration(
            3,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
        ),
    ];
    let path = [
        StructuralPathSegment::Field(field.identity),
        StructuralPathSegment::FixedIndex(2),
    ];
    {
        let prepared =
            NativeGeometry::new(&declarations, target::NativeTarget::linux_x64()).unwrap();
        assert_eq!(
            geometry::field_storage_shape(&field, &prepared, root),
            Some(ValueShape::integer(24, 4))
        );
        assert_eq!(
            geometry::project(root, &path, &prepared),
            Some((element, 24))
        );
    }
    let StructuralTypeShape::Record { fields, .. } = &mut declarations[0].shape else {
        unreachable!()
    };
    fields[0].storage = Some(AuthoredFieldStorage::Repeated {
        byte_offset: 8,
        element_stride: 3,
    });
    let prepared = NativeGeometry::new(&declarations, target::NativeTarget::linux_x64()).unwrap();
    assert!(geometry::project(root, &path, &prepared).is_none());
}

#[test]
fn native_descriptor_projection_resolves_an_exact_inline_carrier() {
    use semantic_vocabulary::{AuthoredFieldStorage, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration,
        StructuralFieldType, StructuralPathSegment,
    };

    let root = StructuralTypeId::new(1).unwrap();
    let authored = StructuralTypeId::new(2).unwrap();
    let ownerless = StructuralTypeId::new(3).unwrap();
    let wrong = StructuralTypeId::new(4).unwrap();
    let missing = StructuralTypeId::new(5).unwrap();
    let identity = TerminalIdentityIndex(5);
    let path = [StructuralPathSegment::Field(identity)];
    let borrowed = ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    };
    let mut declarations = [
        declaration(
            1,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralFieldId::new(1).unwrap(),
                    identity,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::ByteSequence(borrowed),
                    inline_carrier: Some(authored),
                    storage: Some(AuthoredFieldStorage::Direct { byte_offset: 8 }),
                }],
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 24,
                    byte_alignment: 8,
                }),
            },
        ),
        declaration(2, StructuralTypeShape::ByteSequence(borrowed)),
        declaration(
            3,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None }),
        ),
        declaration(
            4,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedView {
                access: Some(StructuralAccess::SharedBorrow),
                capacity: 5,
            }),
        ),
    ];

    for (inline_carrier, expected) in [
        (Some(authored), Some(authored)),
        (None, Some(ownerless)),
        (Some(wrong), None),
        (Some(missing), None),
    ] {
        let StructuralTypeShape::Record { fields, .. } = &mut declarations[0].shape else {
            unreachable!()
        };
        fields[0].inline_carrier = inline_carrier;
        let prepared =
            NativeGeometry::new(&declarations, target::NativeTarget::linux_x64()).unwrap();
        let projection = geometry::descriptor_source_geometry(root, &path, &prepared);
        assert_eq!(
            projection.as_ref().map(|geometry| geometry.selected),
            expected
        );
        if let Some(geometry) = projection {
            assert_eq!(geometry.byte_offset, 8);
            assert!(geometry.readable);
        }
    }
}
