// Verify runtime selector retention, opaque referent forwarding, byte-element loan carriers, and placed-container offsets.

use super::*;
use semantic_vocabulary::{AuthoredFieldStorage, AuthoredRecordStorage, StructuralFieldId};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
    TerminalIdentityIndex,
};

#[test]
fn runtime_selector_geometry_retains_each_bound_and_proof_key() {
    let inner = StructuralTypeId::new(2).unwrap();
    let byte = StructuralTypeId::new(3).unwrap();
    let types = [
        StructuralTypeShape::FixedArray {
            element: inner,
            length: terminal_psi::ArrayExtent::Literal(5),
        },
        StructuralTypeShape::FixedArray {
            element: byte,
            length: terminal_psi::ArrayExtent::Literal(7),
        },
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap(),
        )),
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            capacity: 13,
        }),
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
            access: Some(StructuralAccess::SharedBorrow),
        }),
        StructuralTypeShape::Reference {
            referent: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::SharedBorrow,
        },
        StructuralTypeShape::FixedArray {
            element: StructuralTypeId::new(6).unwrap(),
            length: terminal_psi::ArrayExtent::Literal(3),
        },
    ]
    .into_iter()
    .enumerate()
    .map(|(position, shape)| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: StructuralTypeId::new(position as u64 + 1).unwrap(),
        identity: TerminalIdentityIndex(position as u32 + 1),
        shape,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    })
    .collect::<Vec<_>>();
    let declarations = StructuralLayouts::new(&types).unwrap();
    let selectors = [
        RuntimeIndex {
            index: semantic_vocabulary::ValueId::new(8).unwrap(),
            stride: 7,
            extent: Some(5),
            obligation: semantic_vocabulary::ObligationId::new(18).unwrap(),
        },
        RuntimeIndex {
            index: semantic_vocabulary::ValueId::new(9).unwrap(),
            stride: 1,
            extent: Some(7),
            obligation: semantic_vocabulary::ObligationId::new(19).unwrap(),
        },
    ];
    let path = selectors.map(|selector| StructuralPathSegment::RuntimeIndex {
        index: selector.index,
        obligation: selector.obligation,
    });
    let (_, _, _, indices) = runtime_projection(types[0].id, &path, &declarations).unwrap();
    assert_eq!(indices, selectors);
    assert_eq!(
        reference_formation_indices(types[0].id, None, &path, &declarations).unwrap(),
        selectors
    );
    let through_reference = [
        StructuralPathSegment::Referent,
        path[0].clone(),
        path[1].clone(),
    ];
    assert_eq!(
        reference_formation_indices(types[5].id, None, &through_reference, &declarations).unwrap(),
        selectors
    );
    let slice = [
        StructuralPathSegment::Referent,
        path[0].clone(),
        StructuralPathSegment::FixedRange { start: 1, end: 3 },
    ];
    assert_eq!(
        reference_formation_indices(types[5].id, None, &slice, &declarations).unwrap(),
        selectors[..1]
    );
    let descriptor = [path[0].clone(), StructuralPathSegment::Referent];
    assert_eq!(
        reference_formation_indices(types[6].id, None, &descriptor, &declarations).unwrap(),
        [RuntimeIndex {
            stride: 8,
            extent: Some(3),
            ..selectors[0]
        }]
    );
    let repeated_selector = [
        selectors[0],
        RuntimeIndex {
            index: selectors[0].index,
            ..selectors[1]
        },
    ];
    let repeated_path = repeated_selector.map(|selector| StructuralPathSegment::RuntimeIndex {
        index: selector.index,
        obligation: selector.obligation,
    });
    let (_, _, _, indices) =
        runtime_projection(types[0].id, &repeated_path, &declarations).unwrap();
    assert_eq!(
        indices, repeated_selector,
        "equal selector values do not collapse distinct bounds or proof occurrences"
    );
    for (carrier, extent) in [(types[3].id, Some(13)), (types[4].id, None)] {
        let (_, _, _, indices) = runtime_projection(carrier, &path[1..], &declarations).unwrap();
        assert_eq!(
            indices,
            [RuntimeIndex {
                extent,
                ..selectors[1]
            }]
        );
    }
}

#[test]
fn forwarding_an_opaque_referent_requires_no_backing_layout() {
    let opaque = StructuralTypeId::new(1).unwrap();
    let reference = StructuralTypeId::new(2).unwrap();
    let declarations = [
        (opaque, StructuralTypeShape::Opaque),
        (
            reference,
            StructuralTypeShape::Reference {
                referent: opaque,
                access: StructuralAccess::MutableBorrow,
            },
        ),
    ]
    .map(|(id, shape)| StructuralTypeDeclaration {
        id,
        shape,
        declaration_identity: Default::default(),
        identity: Default::default(),
        quotient_carrier: None,
        requires: Vec::new(),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    });
    let layouts = StructuralLayouts::new(&declarations).unwrap();
    let path = [StructuralPathSegment::Referent];
    let project = |endpoint| {
        reference_referent_projection(
            reference,
            &path,
            StructuralAccess::MutableBorrow,
            endpoint,
            &layouts,
        )
    };
    let (selected, transport, offset, indices) =
        project(ReferenceEndpoint::BorrowedArgument(opaque)).unwrap();
    assert_eq!(
        (selected, transport, offset),
        (opaque, ValueShape::integer(8, 8), 0)
    );
    assert!(indices.is_empty());
    assert!(project(ReferenceEndpoint::Storage(Some(opaque))).is_err());
    assert!(project(ReferenceEndpoint::BorrowedArgument(reference)).is_err());
}

#[test]
fn typed_byte_element_loan_retains_exact_expected_carrier() {
    let integer =
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .unwrap();
    let types = [
        StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            capacity: 6,
        }),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)),
        StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer)),
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    ]
    .into_iter()
    .enumerate()
    .map(|(position, shape)| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: StructuralTypeId::new(position as u64 + 1).unwrap(),
        identity: TerminalIdentityIndex(position as u32 + 1),
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        quotient_carrier: None,
        scalar_restriction: None,
        shape,
    })
    .collect::<Vec<_>>();
    let declarations = StructuralLayouts::new(&types).unwrap();
    let root = types[0].id;
    let path = [StructuralPathSegment::FixedIndex(2)];
    let (selected, _, offset, _) = reference_referent_projection(
        root,
        &path,
        StructuralAccess::SharedBorrow,
        ReferenceEndpoint::Storage(Some(types[2].id)),
        &declarations,
    )
    .unwrap();
    assert_eq!(selected, types[2].id);
    assert_eq!(offset, 10);
    for wrong in [types[3].id, StructuralTypeId::new(99).unwrap()] {
        assert!(
            reference_referent_projection(
                root,
                &path,
                StructuralAccess::SharedBorrow,
                ReferenceEndpoint::Storage(Some(wrong)),
                &declarations
            )
            .is_err()
        );
    }
}

#[test]
fn placed_container_geometry_preserves_offset_without_scalar_authority() {
    let root = StructuralTypeId::new(1).unwrap();
    let accessor = StructuralTypeId::new(2).unwrap();
    let field = StructuralFieldId::new(1).unwrap();
    let accessor_declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: accessor,
        identity: TerminalIdentityIndex(2),
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Record {
            fields: vec![],
            storage: StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                byte_size: 4,
                byte_alignment: 1,
            }),
        },
    };
    let root_declaration = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: root,
        identity: TerminalIdentityIndex(1),
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Affine,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape: StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                inline_carrier: None,
                id: field,
                identity: TerminalIdentityIndex(3),
                relevance: terminal_psi::BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(accessor),
                storage: Some(AuthoredFieldStorage::Direct { byte_offset: 4 }),
            }],
            storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                byte_size: 8,
                byte_alignment: 4,
            }),
        },
    };
    let declarations = StructuralLayouts::new([&root_declaration, &accessor_declaration]).unwrap();
    let (selected, shape, offset, indices) = runtime_projection(
        root,
        &[StructuralPathSegment::Field(TerminalIdentityIndex(3))],
        &declarations,
    )
    .unwrap();
    assert_eq!(selected, accessor);
    assert_eq!(shape, ValueShape::integer(4, 1));
    assert_eq!(offset, 4);
    assert!(indices.is_empty());
    assert!(
        primitive_leaf_projection(
            root,
            &[StructuralPathSegment::Field(TerminalIdentityIndex(3))],
            &declarations
        )
        .is_none()
    );
    assert!(!terminal_semantics::zeroed_structural_shape(
        declarations.values().copied(),
        root
    ));
    assert!(!terminal_semantics::zeroed_structural_shape(
        declarations.values().copied(),
        accessor
    ));
}
