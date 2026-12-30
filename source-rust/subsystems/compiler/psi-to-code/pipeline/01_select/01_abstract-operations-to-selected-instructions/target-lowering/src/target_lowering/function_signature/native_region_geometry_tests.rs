// Unit tests verifying structural call signatures, native region window
// alignment/sizing rules, and borrowed storage layout capture.

use super::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::StructuralTypeCatalog;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, IntegerSign, IntegerType, ScalarType,
    StructuralCaseId, StructuralFieldId, StructuralTypeId,
};
use terminal_psi::{
    ArrayExtent, BindingRelevance, StructuralAccess, StructuralCaseDeclaration,
    StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};
use verified_optimization_input::borrowed_storage::AdmittedBorrowedStorage;

#[test]
fn an_opaque_formal_transports_only_its_borrowed_pointer() {
    use super::structural_signature::StructuralCallSignature;
    use calling_conventions::{ValueShape, terminal_layout::StructuralLayouts};

    let declaration = declaration(1, StructuralTypeShape::Opaque);
    let layouts = StructuralLayouts::new([&declaration]).unwrap();
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
        StructuralAccess::WriteOnlyBorrow,
    ] {
        let signature = StructuralCallSignature::derive(
            &[],
            [(id(1), access)],
            None,
            &layouts,
            calling_conventions::CallingPolicy::SystemVAMD64,
        )
        .unwrap();
        assert_eq!(signature.structural_shapes(), &[ValueShape::integer(8, 8)]);
    }
    assert!(
        StructuralCallSignature::derive(
            &[],
            [(id(1), StructuralAccess::Owned)],
            None,
            &layouts,
            calling_conventions::CallingPolicy::SystemVAMD64,
        )
        .is_err()
    );
}

#[test]
fn direct_byte_views_use_one_descriptor_address_including_x9() {
    use super::structural_signature::StructuralCallSignature;
    use calling_conventions::{
        CallingPolicy, MachineRegister, ValueLocation, ValueShape,
        terminal_layout::StructuralLayouts,
    };

    let views = [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
    ]
    .map(|access| {
        declaration(
            if access == StructuralAccess::SharedBorrow {
                1
            } else {
                2
            },
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BorrowedView {
                access: Some(access),
            }),
        )
    });
    let layouts = StructuralLayouts::new(&views).unwrap();
    let x64 = StructuralCallSignature::derive(
        &[],
        [
            (id(1), StructuralAccess::SharedBorrow),
            (id(2), StructuralAccess::MutableBorrow),
        ],
        None,
        &layouts,
        CallingPolicy::SystemVAMD64,
    )
    .unwrap();
    let windows = x64.plan(target::NativeTarget::windows_x64(), true).unwrap();
    let linux = x64.plan(target::NativeTarget::linux_x64(), true).unwrap();
    assert!(windows.parameters.iter().all(|parameter| {
        parameter.shape == ValueShape::integer(16, 8)
            && parameter.locations.len() == 2
            && parameter
                .locations
                .iter()
                .all(|location| location.direct_register().is_some())
    }));
    assert!(
        linux
            .parameters
            .iter()
            .all(|parameter| parameter.shape == ValueShape::borrowed_reference(16, 8))
    );
    let word = ValueShape::integer(8, 8);
    let signature = StructuralCallSignature::derive(
        &[word; 6],
        [
            (id(1), StructuralAccess::SharedBorrow),
            (id(1), StructuralAccess::SharedBorrow),
            (id(2), StructuralAccess::MutableBorrow),
        ],
        Some(word),
        &layouts,
        CallingPolicy::Aapcs64,
    )
    .unwrap();
    let ordinary = signature
        .plan(target::NativeTarget::linux_arm64(), false)
        .unwrap();
    let private = signature
        .plan(target::NativeTarget::linux_arm64(), true)
        .unwrap();
    assert_eq!(ordinary.parameters[..6], private.parameters[..6]);
    assert!(private.uses_extended_aarch64_inputs());
    assert!(
        private
            .parameters
            .iter()
            .flat_map(|parameter| &parameter.locations)
            .all(|location| location.direct_register().is_some())
    );
    for (view, register) in private.parameters[6..].iter().zip([6, 7, 9]) {
        assert_eq!(
            view.locations,
            [ValueLocation::indirect(
                calling_conventions::IndirectPointerLocation::Register(MachineRegister::Aarch64X(
                    register
                )),
                None,
                16,
                8,
            )]
        );
    }
    assert!(matches!(
        ordinary.parameters[8].locations.as_slice(),
        [ValueLocation::Indirect {
            pointer: calling_conventions::IndirectPointerLocation::Stack {
                stack_byte_offset: 0,
                ..
            },
            ..
        }]
    ));
}

fn id(raw: u64) -> StructuralTypeId {
    StructuralTypeId::new(raw).unwrap()
}

fn integer(bits: u16) -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
}

fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id: id(raw),
        identity: TerminalIdentityIndex(raw as u32),
        shape,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    }
}

fn field(raw: u32, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
    StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: StructuralFieldId::new(u64::from(raw)).unwrap(),
        identity: TerminalIdentityIndex(raw),
        relevance: BindingRelevance::Relevant,
        field_type,
        storage: None,
    }
}

// The unchanged external 32/31 control has an unrelated sum before its
// byte field and a selected 16-byte record plus 16-byte tail in the view.
fn explicit_window_catalog() -> StructuralTypeCatalog {
    let rows = vec![
        declaration(1, StructuralTypeShape::PrimitiveScalar(integer(8))),
        declaration(
            2,
            StructuralTypeShape::FixedArray {
                element: id(1),
                length: ArrayExtent::Literal(32),
            },
        ),
        declaration(
            3,
            StructuralTypeShape::FixedArray {
                element: id(1),
                length: ArrayExtent::Literal(16),
            },
        ),
        declaration(
            4,
            StructuralTypeShape::Sum {
                cases: (1..=2)
                    .map(|raw| StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(raw).unwrap(),
                        identity: TerminalIdentityIndex(raw as u32),
                        fields: Vec::new(),
                    })
                    .collect(),
            },
        ),
        declaration(
            5,
            StructuralTypeShape::Record {
                fields: [0, 8]
                    .into_iter()
                    .enumerate()
                    .map(|(position, byte_offset)| StructuralFieldDeclaration {
                        storage: Some(AuthoredFieldStorage::Direct { byte_offset }),
                        ..field(
                            position as u32 + 1,
                            StructuralFieldType::Scalar(integer(64)),
                        )
                    })
                    .collect(),
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                }),
            },
        ),
        declaration(
            6,
            StructuralTypeShape::Record {
                fields: vec![
                    field(1, StructuralFieldType::Structural(id(5))),
                    field(2, StructuralFieldType::Structural(id(3))),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            7,
            StructuralTypeShape::Record {
                fields: vec![
                    field(1, StructuralFieldType::Structural(id(4))),
                    field(2, StructuralFieldType::Scalar(integer(64))),
                    field(3, StructuralFieldType::Structural(id(2))),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            8,
            StructuralTypeShape::Reference {
                referent: id(6),
                access: StructuralAccess::SharedBorrow,
            },
        ),
    ];
    StructuralTypeCatalog::new(rows, Vec::new())
}

fn window(end: u64) -> [StructuralPathSegment; 2] {
    [
        StructuralPathSegment::Field(TerminalIdentityIndex(3)),
        StructuralPathSegment::FixedRange { start: 0, end },
    ]
}

#[test]
fn explicit_record_window_uses_native_sum_geometry() {
    let catalog = explicit_window_catalog();
    let types = StructuralTypeLookup::new(
        &catalog,
        target::TargetProfile::LinuxX64
            .native_realization()
            .unwrap(),
        None,
        &[],
    )
    .unwrap();
    assert!(types.storage_region_source_compatible(id(7), &window(32), id(8), None));
}

#[test]
fn a_short_window_cannot_supply_the_complete_explicit_record() {
    let catalog = explicit_window_catalog();
    let types = StructuralTypeLookup::new(
        &catalog,
        target::TargetProfile::LinuxX64
            .native_realization()
            .unwrap(),
        None,
        &[],
    )
    .unwrap();
    assert!(!types.storage_region_source_compatible(id(7), &window(31), id(8), None));
}

fn whole_field_catalog(byte_length: u64, misaligned: bool) -> StructuralTypeCatalog {
    let mut rows = explicit_window_catalog()
        .iter()
        .cloned()
        .collect::<Vec<_>>();
    let bytes = rows.iter_mut().find(|row| row.id == id(2)).unwrap();
    let StructuralTypeShape::FixedArray { length, .. } = &mut bytes.shape else {
        panic!("whole-field control lost its byte array");
    };
    *length = ArrayExtent::Literal(byte_length);
    if misaligned {
        let receiver = rows.iter_mut().find(|row| row.id == id(7)).unwrap();
        let StructuralTypeShape::Record { fields, .. } = &mut receiver.shape else {
            panic!("whole-field control lost its enclosing record");
        };
        fields.insert(2, field(4, StructuralFieldType::Scalar(integer(8))));
    }
    StructuralTypeCatalog::new(rows, Vec::new())
}

fn whole_field() -> [StructuralPathSegment; 1] {
    [StructuralPathSegment::Field(TerminalIdentityIndex(3))]
}

#[test]
fn a_whole_byte_field_uses_its_enclosing_native_geometry() {
    let catalog = whole_field_catalog(32, false);
    let types = lookup(&catalog);
    assert_eq!(byte_offset(&types), 16);
    assert!(types.storage_region_source_compatible(id(7), &whole_field(), id(8), None));
}

#[test]
fn a_short_whole_byte_field_cannot_supply_the_complete_record() {
    let catalog = whole_field_catalog(31, false);
    let types = lookup(&catalog);
    assert_eq!(byte_offset(&types), 16);
    assert!(!types.storage_region_source_compatible(id(7), &whole_field(), id(8), None));
}

#[test]
fn a_misaligned_whole_byte_field_cannot_supply_the_complete_record() {
    let catalog = whole_field_catalog(32, true);
    let types = lookup(&catalog);
    assert_eq!(byte_offset(&types), 17);
    assert_eq!(types.shape(id(7)).unwrap().alignment, 8);
    assert_eq!(types.shape(id(6)).unwrap().alignment, 8);
    assert!(!types.storage_region_source_compatible(id(7), &whole_field(), id(8), None));
}

fn carrier_catalog(
    first: StructuralFieldType,
    middle: StructuralFieldType,
) -> StructuralTypeCatalog {
    let mut catalog = explicit_window_catalog();
    let rows = catalog.make_mut();
    rows.extend([
        declaration(9, StructuralTypeShape::PrimitiveScalar(integer(32))),
        declaration(
            10,
            StructuralTypeShape::Reference {
                referent: id(9),
                access: StructuralAccess::SharedBorrow,
            },
        ),
        declaration(
            11,
            StructuralTypeShape::Reference {
                referent: id(5),
                access: StructuralAccess::SharedBorrow,
            },
        ),
        declaration(
            12,
            StructuralTypeShape::ElementView {
                element: id(9),
                access: None,
            },
        ),
        declaration(
            13,
            StructuralTypeShape::ElementView {
                element: id(9),
                access: Some(StructuralAccess::SharedBorrow),
            },
        ),
        declaration(
            14,
            StructuralTypeShape::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
                capacity: 13,
            }),
        ),
        declaration(
            15,
            StructuralTypeShape::FixedArray {
                element: id(1),
                length: ArrayExtent::Literal(11),
            },
        ),
    ]);
    rows[5].shape = StructuralTypeShape::Record {
        fields: vec![StructuralFieldDeclaration {
            storage: Some(AuthoredFieldStorage::Direct { byte_offset: 0 }),
            ..field(1, StructuralFieldType::Structural(id(2)))
        }],
        storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 32,
            byte_alignment: 16,
        }),
    };
    rows[6].shape = StructuralTypeShape::Record {
        fields: vec![
            field(1, first),
            field(2, middle),
            field(3, StructuralFieldType::Structural(id(2))),
            // A direct integer field has the selected field alignment 16;
            // a primitive structural child has standalone alignment 8.
            field(4, StructuralFieldType::Scalar(integer(128))),
        ],
        storage: StructuralRecordStorage::Packed,
    };
    catalog
}

fn lookup(catalog: &StructuralTypeCatalog) -> StructuralTypeLookup<'_> {
    StructuralTypeLookup::new(
        catalog,
        target::TargetProfile::LinuxX64
            .native_realization()
            .unwrap(),
        None,
        &[],
    )
    .unwrap()
}

fn byte_offset(types: &StructuralTypeLookup<'_>) -> u32 {
    crate::target_lowering::structural_layout::runtime_storage_projection(
        id(7),
        &[StructuralPathSegment::Field(TerminalIdentityIndex(3))],
        types,
    )
    .unwrap()
    .2
}

#[test]
fn slice_element_addresses_use_the_formals_borrowed_backing() {
    use crate::target_lowering::LoweringError;
    use crate::target_lowering::structural_layout::storage_address_indices;
    use calling_conventions::terminal_layout::TerminalLayoutError;
    use legalized_operations::structural_inputs::structural_reference_input::{
        RuntimeElement, storage_address_geometry_at,
    };

    let catalog = StructuralTypeCatalog::new(
        vec![
            declaration(1, StructuralTypeShape::PrimitiveScalar(integer(32))),
            declaration(
                2,
                StructuralTypeShape::ElementView {
                    element: id(1),
                    access: None,
                },
            ),
            declaration(
                3,
                StructuralTypeShape::ElementView {
                    element: id(1),
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
        ],
        Vec::new(),
    );
    let types = StructuralTypeLookup::new(
        &catalog,
        target::TargetProfile::MacosArm64
            .native_realization()
            .unwrap(),
        None,
        &[],
    )
    .unwrap();
    let index = semantic_vocabulary::ValueId::new(1).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let mut parameter = crate::test_support::parameter(id(2));
    for access in [
        StructuralAccess::SharedBorrow,
        StructuralAccess::MutableBorrow,
    ] {
        parameter.access = access;
        for (selector, offset, expected) in [
            (StructuralPathSegment::FixedIndex(2), 8, vec![]),
            (
                StructuralPathSegment::RuntimeIndex { index, obligation },
                0,
                vec![RuntimeElement {
                    index,
                    obligation,
                    stride: 4,
                    extent: None,
                }],
            ),
        ] {
            let path = &[selector];
            let indices = storage_address_indices(id(2), Some(&parameter), path, &types).unwrap();
            let address =
                storage_address_geometry_at(id(2), Some(&parameter), path, types.projections())
                    .unwrap();
            assert_eq!(indices, expected);
            assert_eq!(address.elements, indices);
            assert!(address.uses_borrowed_backing);
            assert_eq!(address.byte_offset, offset);
            assert_eq!(address.region_element_end, Some(offset + 4));
            let view = storage_address_geometry_at(id(3), None, path, types.projections()).unwrap();
            assert_eq!(view.region_element_end, address.region_element_end);
            assert_eq!(view.byte_offset, address.byte_offset);
            assert_eq!(view.elements, address.elements);
            assert_eq!(address.pointer_slots.len(), 1);
            assert_eq!(address.pointer_slots[0].byte_offset, 0);
        }
    }
    parameter.access = StructuralAccess::Owned;
    let path = &[StructuralPathSegment::FixedIndex(2)];
    assert!(matches!(
        storage_address_indices(id(2), Some(&parameter), path, &types),
        Err(LoweringError::NativeStructuralLayout(
            TerminalLayoutError::UnclosedOwnedSequence(owner)
        )) if owner == id(2)
    ));
    assert!(
        storage_address_geometry_at(id(2), Some(&parameter), path, types.projections()).is_none()
    );
}

#[test]
fn physical_reference_width_determines_region_alignment() {
    for profile in [
        target::TargetProfile::LinuxX64,
        target::TargetProfile::LinuxArm64,
        target::TargetProfile::MacosArm64,
        target::TargetProfile::WindowsX64,
    ] {
        for (carrier, width, offset, compatible) in [(10, 16, 24, false), (11, 8, 16, true)] {
            let catalog = carrier_catalog(
                StructuralFieldType::Structural(id(carrier)),
                StructuralFieldType::Scalar(integer(64)),
            );
            let types = StructuralTypeLookup::new(
                &catalog,
                profile.native_realization().unwrap(),
                None,
                &[],
            )
            .unwrap();
            assert_eq!(types.shape(id(carrier)).unwrap().byte_size, width);
            assert_eq!(types.shape(id(7)).unwrap().alignment, 16);
            assert_eq!(byte_offset(&types), offset);
            assert_eq!(
                types.storage_region_source_compatible(id(7), &window(32), id(8), None),
                compatible,
                "{profile:?}, reference {carrier}"
            );
            assert!(!types.storage_region_source_compatible(id(7), &window(31), id(8), None));
        }
    }
}

#[test]
fn owned_sequences_keep_inline_geometry_in_reference_regions() {
    for (carrier, width, offset, compatible) in [(12, 24, 32, true), (13, 16, 24, false)] {
        let catalog = carrier_catalog(
            StructuralFieldType::Structural(id(carrier)),
            StructuralFieldType::Scalar(integer(64)),
        )
        .with_owned_sequence_bounds(vec![(id(12), 3)]);
        let types = lookup(&catalog);
        assert_eq!(types.shape(id(carrier)).unwrap().byte_size, width);
        assert_eq!(byte_offset(&types), offset);
        assert_eq!(
            types.storage_region_source_compatible(id(7), &window(32), id(8), None),
            compatible
        );
    }
}

#[test]
fn inline_owned_bytes_do_not_gain_trailing_padding() {
    for carrier in [
        StructuralFieldType::Structural(id(14)),
        StructuralFieldType::ByteSequence(terminal_psi::ByteSequenceCarrier::BoundedOwned {
            capacity: 13,
        }),
    ] {
        let catalog = carrier_catalog(carrier.clone(), StructuralFieldType::Structural(id(15)));
        let types = lookup(&catalog);
        assert_eq!(types.field_shape(&carrier, id(7)).unwrap().byte_size, 21);
        assert_eq!(byte_offset(&types), 32);
        assert!(types.storage_region_source_compatible(id(7), &window(32), id(8), None));
        assert!(!types.storage_region_source_compatible(id(7), &window(31), id(8), None));
    }
}

#[test]
fn unavailable_physical_layout_cannot_fall_back_to_a_descriptor() {
    for bounds in [
        vec![],
        vec![(id(13), 3)],
        vec![(id(12), 1), (id(12), 3)],
        vec![(id(12), u64::MAX)],
    ] {
        let mut catalog = carrier_catalog(
            StructuralFieldType::Structural(id(12)),
            StructuralFieldType::Scalar(integer(64)),
        );
        // A source descriptor of 16 bytes would appear to fit this align-8
        // window. Missing physical inline storage must still refuse.
        let StructuralTypeShape::Record { storage, .. } = &mut catalog.make_mut()[5].shape else {
            unreachable!()
        };
        *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
            byte_size: 32,
            byte_alignment: 8,
        });
        let catalog = catalog.with_owned_sequence_bounds(bounds);
        let types = lookup(&catalog);
        assert!(types.shape(id(12)).is_err());
        assert!(!types.storage_region_source_compatible(id(7), &window(32), id(8), None));
    }
    let mut catalog = explicit_window_catalog();
    let StructuralTypeShape::Record { storage, .. } = &mut catalog.make_mut()[5].shape else {
        unreachable!()
    };
    *storage = StructuralRecordStorage::TargetLayout(terminal_psi::LayoutApplicationId(77));
    let types = lookup(&catalog);
    assert!(types.shape(id(6)).is_err());
    assert!(!types.storage_region_source_compatible(id(7), &window(32), id(8), None));
}

#[test]
fn physical_size_does_not_establish_target_validity_or_source_alignment() {
    for invalid in [
        StructuralFieldType::Structural(id(10)),
        StructuralFieldType::Atomic(integer(64)),
    ] {
        let mut catalog = carrier_catalog(
            StructuralFieldType::Structural(id(11)),
            StructuralFieldType::Scalar(integer(64)),
        );
        let StructuralTypeShape::Record { fields, .. } = &mut catalog.make_mut()[5].shape else {
            unreachable!()
        };
        *fields = vec![StructuralFieldDeclaration {
            storage: Some(AuthoredFieldStorage::Direct { byte_offset: 0 }),
            ..field(1, invalid)
        }];
        let types = lookup(&catalog);
        assert_eq!(types.shape(id(6)).unwrap().byte_size, 32);
        assert!(!types.storage_region_source_compatible(id(7), &window(32), id(8), None));
    }
    let mut catalog = explicit_window_catalog();
    let StructuralTypeShape::Record { fields, storage } = &mut catalog.make_mut()[5].shape else {
        unreachable!()
    };
    for (field, byte_offset) in fields.iter_mut().zip([0, 16]) {
        field.storage = Some(AuthoredFieldStorage::Direct { byte_offset });
    }
    *storage = StructuralRecordStorage::Authored(AuthoredRecordStorage {
        byte_size: 32,
        byte_alignment: 16,
    });
    let types = lookup(&catalog);
    assert_eq!(types.shape(id(7)).unwrap().alignment, 8);
    assert!(!types.storage_region_source_compatible(id(7), &window(32), id(8), None));
    assert!(!types.storage_region_source_compatible(
        id(7),
        &[
            StructuralPathSegment::Field(TerminalIdentityIndex(3)),
            StructuralPathSegment::FixedRange {
                start: 0,
                end: u64::MAX
            },
        ],
        id(8),
        None
    ));
}

fn reference_result_plan(result: StructuralTypeId) -> abstract_operations::AbstractOperationPlan {
    let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
    let reference = |referent| StructuralTypeShape::Reference {
        referent,
        access: StructuralAccess::SharedBorrow,
    };
    let catalog = StructuralTypeCatalog::from(vec![
        declaration(1, StructuralTypeShape::PrimitiveScalar(scalar)),
        declaration(2, reference(id(1))),
        declaration(
            3,
            StructuralTypeShape::Record {
                fields: vec![
                    field(1, StructuralFieldType::Scalar(scalar)),
                    field(2, StructuralFieldType::Scalar(scalar)),
                ],
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(4, reference(id(3))),
        declaration(5, StructuralTypeShape::Opaque),
        declaration(6, reference(id(5))),
        declaration(7, reference(id(99))),
        declaration(8, StructuralTypeShape::PrimitiveScalar(integer(64))),
    ]);
    let boundary = terminal_psi::BoundaryMachineDeclaration {
        id: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
        declaration: None,
        numeric_intrinsic: None,
        role: terminal_psi::BoundaryDeclarationRole::Callable,
        kind: semantic_vocabulary::BoundaryRequirementKind::Trait,
        completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
        unconditional_termination: false,
        identity: TerminalIdentityIndex(1),
        owner: terminal_psi::NominalDeclarationIdentity::new(TerminalIdentityIndex(1)),
        attachment: None,
        parameter_order: Vec::new(),
        scalar_parameters: Vec::new(),
        crash_routes: Vec::new(),
        structural_parameters: Vec::new(),
        result: terminal_psi::BoundaryMachineResult::Structural(
            terminal_psi::BoundaryStructuralResultDeclaration {
                structural_type: result,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            },
        ),
        result_reference_regions: Vec::new(),
        result_lifetimes: Some(vec![terminal_psi::DeclaredResultLifetime {
            inputs: Vec::new(),
            results: vec![Vec::new()],
        }]),
        requires: Vec::new(),
        normal_qualifications: Vec::new(),
        membership_requires: Vec::new(),
        membership_ensures: Vec::new(),
        scalar_domain_requirements: Vec::new(),
        scalar_requires: Vec::new(),
        scalar_ensures: Vec::new(),
        reference_outputs: Vec::new(),
        program_local_root_introductions: Vec::new(),
        content_guarantees: Vec::new(),
        fixed_service_reach: Vec::new(),
        service_reach_is_installation_bound: false,
        owning_service: None,
        published_service_ceiling: Vec::new(),
        published_synchronous_entries: Vec::new(),
    };
    // This geometry-only helper reads the boundary/type inventory, not
    // PSI identity. The raw test plan never enters admission or lowering.
    abstract_operations::AbstractOperationPlan {
        psi: terminal_psi::TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
        },
        entry: semantic_vocabulary::MachineId::new(1).unwrap(),
        structural_types: catalog,
        boundary_machines: vec![boundary],
        provider_candidates: Vec::new(),
        callables: Default::default(),
        identities: Default::default(),
        proved_value_ranges: Default::default(),
        functions: Vec::new(),
    }
}

#[test]
fn provider_reference_capture_retains_each_declared_referent_recipe() {
    for (root, referent, bytes, alignment, fields) in [(2, 1, 4, 4, 1), (4, 3, 8, 4, 2)] {
        let plan = reference_result_plan(id(root));
        let storage = AdmittedBorrowedStorage::from_plan(&plan).unwrap();
        let layouts = storage.layouts();
        assert_eq!(
            layouts
                .iter()
                .map(|layout| layout.structural_type)
                .collect::<Vec<_>>(),
            vec![id(referent), id(root)]
        );
        let backing = layouts
            .iter()
            .find(|layout| layout.structural_type == id(referent))
            .unwrap();
        assert_eq!(
            (backing.byte_size, backing.alignment, backing.fields().len()),
            (bytes, alignment, fields)
        );
        assert!(backing.opaque_regions().is_empty());
        assert!(layouts.iter().all(|layout| layout.structural_type != id(8)));
    }
}

#[test]
fn provider_reference_capture_does_not_invent_unavailable_referent_layouts() {
    for (root, expected) in [(6, vec![id(6)]), (7, Vec::new())] {
        let plan = reference_result_plan(id(root));
        let storage = AdmittedBorrowedStorage::from_plan(&plan).unwrap();
        let layouts = storage.layouts();
        assert_eq!(
            layouts
                .iter()
                .map(|layout| layout.structural_type)
                .collect::<Vec<_>>(),
            expected
        );
    }
}

#[test]
fn record_slice_loans_keep_the_descriptor_separate_from_the_element() {
    use crate::target_lowering::control_flow::borrowed_calls::{loan_derivation, projected_loan};
    use semantic_vocabulary::{ObligationId, ValueId};
    use target_vocabulary::StructuralArgumentDerivation;
    use terminal_psi::StructuralArgument;

    let entry = declaration(
        1,
        StructuralTypeShape::Record {
            fields: (1..=12)
                .map(|name| field(name, StructuralFieldType::Scalar(integer(64))))
                .collect(),
            storage: StructuralRecordStorage::Packed,
        },
    );
    let view = declaration(
        2,
        StructuralTypeShape::ElementView {
            element: entry.id,
            access: Some(StructuralAccess::SharedBorrow),
        },
    );
    let pages = declaration(
        3,
        StructuralTypeShape::Record {
            fields: vec![
                field(13, StructuralFieldType::Scalar(integer(64))),
                field(14, StructuralFieldType::Structural(view.id)),
            ],
            storage: StructuralRecordStorage::Packed,
        },
    );
    let catalog = StructuralTypeCatalog::new(vec![entry, view, pages], Vec::new());
    let types = StructuralTypeLookup::new(
        &catalog,
        target::TargetProfile::MacosArm64
            .native_realization()
            .unwrap(),
        None,
        &[],
    )
    .unwrap();
    let mut root = crate::test_support::parameter(id(3));
    let index = ValueId::new(1).unwrap();
    let obligation = ObligationId::new(1).unwrap();
    for access in [StructuralAccess::Owned, StructuralAccess::SharedBorrow] {
        root.access = access;
        for (selector, offset) in [
            (StructuralPathSegment::FixedIndex(0), 0),
            (StructuralPathSegment::FixedIndex(2), 192),
            (StructuralPathSegment::RuntimeIndex { index, obligation }, 0),
        ] {
            let mut argument = StructuralArgument {
                place: root.place,
                access: StructuralAccess::SharedBorrow,
                path: vec![
                    StructuralPathSegment::Field(TerminalIdentityIndex(14)),
                    selector,
                ]
                .into(),
            };
            let geometry = projected_loan(&root, &argument, id(1), &types).unwrap();
            let StructuralArgumentDerivation::IndirectLoan(slots) =
                loan_derivation(&argument, geometry.pointer_slots)
            else {
                panic!("slice element must load the descriptor pointer");
            };
            assert_eq!(slots.len(), 1);
            assert_eq!(slots[0].byte_offset, 8);
            assert_eq!(slots[0].indices, 0..0);
            assert_eq!(geometry.byte_offset, offset);
            if matches!(
                argument.path.last(),
                Some(StructuralPathSegment::RuntimeIndex { .. })
            ) {
                assert_eq!(geometry.elements.len(), 1);
                assert_eq!(geometry.elements[0].index, index);
                assert_eq!(geometry.elements[0].obligation, obligation);
                assert_eq!(geometry.elements[0].stride, 96);
            } else {
                assert!(geometry.elements.is_empty());
            }
            argument.access = StructuralAccess::MutableBorrow;
            assert!(projected_loan(&root, &argument, id(1), &types).is_none());
        }
    }
}
