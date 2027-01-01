// Tests for `calling_storage`: deep/sparse extent traversal, opaque carrier extents, target-layout scalar overrides, callback-slot memoization across parameters, and cycle detection.

use super::*;
use semantic_vocabulary::{
    AuthoredFieldStorage, AuthoredRecordStorage, ScalarType, StructuralFieldId,
};
use terminal_psi::{
    ArrayExtent, StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
    StructuralTypeDeclaration, TargetLayoutApplication, TargetLayoutFieldStorage,
    TargetLayoutRealization, TargetLayoutSchemaArgument, TerminalIdentityIndex,
};

fn identity(value: u64) -> StructuralTypeId {
    StructuralTypeId::new(value).unwrap()
}

fn declaration(value: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        id: identity(value),
        identity: TerminalIdentityIndex::ABSENT,
        shape,
        quotient_carrier: None,
        owns_linear_claim: false,
        multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    }
}

fn array_module() -> TerminalModule {
    let mut module = TerminalModule::declarations();
    module.types.structural_types = vec![
        declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        declaration(
            2,
            StructuralTypeShape::FixedArray {
                element: identity(1),
                length: ArrayExtent::Application(ScalarApplicationId::new(1).unwrap()),
            },
        ),
    ];
    module
}

#[test]
fn boundary_tag_requires_a_single_case_without_payload_storage() {
    let mut module = TerminalModule::declarations();
    let case = terminal_psi::StructuralCaseDeclaration {
        declaration_identity: Default::default(),
        id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
        identity: TerminalIdentityIndex::ABSENT,
        fields: vec![StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(1).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            relevance: terminal_psi::BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(identity(1)),
            storage: None,
        }],
    };
    module.types.structural_types = vec![
        declaration(
            1,
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
        ),
        declaration(
            2,
            StructuralTypeShape::Sum {
                cases: vec![case.clone()],
            },
        ),
    ];
    assert!(
        module.types.structural_types[1]
            .shape
            .sole_case_tag(|id| module.structural_type(id))
            .is_some()
    );
    module.types.structural_types[0].shape = StructuralTypeShape::PrimitiveScalar(
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
    );
    assert!(
        module.types.structural_types[1]
            .shape
            .sole_case_tag(|id| module.structural_type(id))
            .is_none()
    );
    let mut other = case.clone();
    other.id = semantic_vocabulary::StructuralCaseId::new(2).unwrap();
    module.types.structural_types[1].shape = StructuralTypeShape::Sum {
        cases: vec![case, other],
    };
    assert!(
        module.types.structural_types[1]
            .shape
            .sole_case_tag(|id| module.structural_type(id))
            .is_none()
    );
}

#[test]
fn finite_storage_depth_is_not_a_new_foreign_dependency_limit() {
    let mut module = array_module();
    for value in 3..=131 {
        module.types.structural_types.push(declaration(
            value,
            StructuralTypeShape::FixedArray {
                element: identity(value - 1),
                length: ArrayExtent::Literal(1),
            },
        ));
    }
    assert_eq!(
        foreign_storage_extent_dependencies(&module, [identity(131)], "macos_arm64").unwrap(),
        [ScalarApplicationId::new(1).unwrap()]
    );
}

#[test]
fn sparse_foreign_extents_follow_catalog_rows_across_visit_blocks() {
    let mut module = TerminalModule::declarations();
    let type_id = |position: u64| (position + 1) * 1_000_003;
    let array = |position, child| {
        declaration(
            type_id(position),
            StructuralTypeShape::FixedArray {
                element: identity(type_id(child)),
                length: ArrayExtent::Application(ScalarApplicationId::new(position + 1).unwrap()),
            },
        )
    };
    let leaf = declaration(
        type_id(0),
        StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        )),
    );
    module.types.structural_types.push(leaf);
    for position in 1..=64 {
        module
            .types
            .structural_types
            .push(array(position, position - 1));
    }
    // An unfinished catalog can be out of order. The first and last
    // physical slots share a bit index in different visit blocks.
    module.types.structural_types.swap(0, 64);
    let roots = [
        identity(type_id(64)),
        identity(type_id(63)),
        identity(type_id(64)),
    ];
    let expected: Vec<_> = (2..=65)
        .map(|value| ScalarApplicationId::new(value).unwrap())
        .collect();
    assert_eq!(
        foreign_storage_extent_dependencies(&module, roots, "linux_x86_64").unwrap(),
        expected
    );
    for child in [0, 64] {
        module.types.structural_types[64] = array(0, child);
        assert!(
            foreign_storage_extent_dependencies(&module, roots, "linux_x86_64")
                .unwrap_err()
                .contains("recursive by-value")
        );
    }
    module.types.structural_types[64] = array(0, 65);
    assert!(
        foreign_storage_extent_dependencies(&module, roots, "linux_x86_64")
            .unwrap_err()
            .contains("no canonical storage declaration")
    );
}

#[test]
fn selected_opaque_carrier_owes_its_actual_array_extent() {
    use application_identity::opaque_representations::*;
    let mut module = array_module();
    module.types.structural_types.push(declaration(
        3,
        StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: StructuralRecordStorage::Packed,
        },
    ));
    let encoding = b"dependency-query-selection".to_vec();
    let (report, conformance) =
        application_identity::conformance_identity::source_identity_commitments(&encoding);
    let lifecycle = OpaqueRepresentationLifecycleDisposition::Inert;
    let copy = OpaqueRepresentationCopyDisposition::PlacementOnly;
    let origin = OpaqueRepresentationApplicationOrigin::NamedConformance;
    module
        .types
        .opaque_representations
        .push(terminal_psi::TerminalOpaqueRepresentation {
            opaque: identity(3),
            carrier: identity(2),
            opaque_storage_identity: TerminalIdentityIndex::ABSENT,
            carrier_storage_identity: TerminalIdentityIndex::ABSENT,
            application: SelectedOpaqueApplication {
                opaque_identity: "Opaque".into(),
                carrier_identity: "Array".into(),
                conformance_identity: "Selected".into(),
                application_report_fingerprint: report,
                conformance_application_commitment: conformance,
                identity_encoding: encoding,
                schema_version: OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION,
                origin,
                lifecycle,
                copy_disposition: copy,
                selected_application_commitment: selected_application_commitment(
                    conformance,
                    lifecycle,
                    copy,
                    origin,
                ),
            },
        });
    assert_eq!(
        foreign_storage_extent_dependencies(&module, [identity(3)], "macos_arm64").unwrap(),
        [ScalarApplicationId::new(1).unwrap()]
    );
}

fn target_array_module() -> TerminalModule {
    let mut module = array_module();
    let field = StructuralFieldId::new(1).unwrap();
    let application = terminal_psi::LayoutApplicationId(1);
    module.types.structural_types.push(declaration(
        3,
        StructuralTypeShape::Record {
            fields: vec![StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                id: field,
                identity: TerminalIdentityIndex::ABSENT,
                inline_carrier: None,
                relevance: terminal_psi::BindingRelevance::Relevant,
                field_type: StructuralFieldType::Structural(identity(2)),
                storage: None,
            }],
            storage: StructuralRecordStorage::TargetLayout(application),
        },
    ));
    module
        .layouts
        .target_layout_applications
        .push(TargetLayoutApplication {
            id: application,
            record: identity(3),
            schema: identity(3),
            policy_identity: TerminalIdentityIndex::ABSENT,
            plan_identity: TerminalIdentityIndex::ABSENT,
            target_inputs: Vec::new(),
            realizations: vec![TargetLayoutRealization {
                overlay_members: Vec::new(),
                tagged: None,
                schema_argument: TargetLayoutSchemaArgument {
                    abi_version: 4,
                    fields: Vec::new(),
                    retired_field_identities: Vec::new(),
                },
                target: "macos_arm64".into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 4,
                case_tag_alignment: 4,
                little_endian: true,
                storage: AuthoredRecordStorage {
                    byte_size: 1,
                    byte_alignment: 1,
                },
                fields: vec![TargetLayoutFieldStorage {
                    field,
                    storage: AuthoredFieldStorage::Scalar {
                        byte_offset: 0,
                        stored_scalar: Some(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )),
                    },
                }],
            }],
        });
    module
}

#[test]
fn foreign_field_storage_borrows_the_selected_row() {
    let module = target_array_module();
    let StructuralTypeShape::Record { fields, storage } = &module.types.structural_types[2].shape
    else {
        unreachable!()
    };
    let mut field = fields[0].clone();
    let realization = &module.layouts.target_layout_applications[0].realizations[0];
    let target = foreign_record_storage(&module, identity(3), *storage, "macos_arm64").unwrap();
    let ordinary = foreign_record_storage(
        &module,
        identity(3),
        StructuralRecordStorage::Authored(realization.storage),
        "macos_arm64",
    )
    .unwrap();
    assert!(ordinary.field_ref(&field).unwrap().is_none());
    field.storage = Some(AuthoredFieldStorage::Direct { byte_offset: 8 });
    assert!(std::ptr::eq(
        ordinary.field_ref(&field).unwrap().unwrap(),
        field.storage.as_ref().unwrap(),
    ));
    assert!(std::ptr::eq(
        target.field_ref(&field).unwrap().unwrap(),
        &realization.fields[0].storage,
    ));
    assert_eq!(
        target.field(&field).unwrap().as_ref(),
        target.field_ref(&field).unwrap()
    );
}

#[test]
fn target_stored_scalar_does_not_demand_the_logical_child_extent() {
    let module = target_array_module();
    assert!(
        foreign_storage_extent_dependencies(&module, [identity(3)], "macos_arm64")
            .unwrap()
            .is_empty()
    );
    assert!(foreign_storage_extent_dependencies(&module, [identity(3)], "linux_x86_64").is_err());
}

#[test]
fn validate_all_target_fields_before_descending_into_invalid_children() {
    let mut module = target_array_module();
    let StructuralTypeShape::Record { fields, .. } = &mut module.types.structural_types[2].shape
    else {
        unreachable!()
    };
    fields[0].field_type = StructuralFieldType::Structural(identity(999));
    let mut missing = fields[0].clone();
    missing.id = StructuralFieldId::new(2).unwrap();
    fields.push(missing);
    module.layouts.target_layout_applications[0].realizations[0].fields[0].storage =
        AuthoredFieldStorage::Direct { byte_offset: 0 };
    assert_eq!(
        foreign_storage_extent_dependencies(&module, [identity(3)], "macos_arm64").unwrap_err(),
        "target boundary layout omitted a live field"
    );
}

#[test]
fn nested_target_masks_preserve_fields_across_word_boundaries() {
    let mut module = target_array_module();
    let mut parent = module.types.structural_types[2].clone();
    parent.id = identity(4);
    let StructuralTypeShape::Record { fields, storage } = &mut parent.shape else {
        unreachable!()
    };
    let mut layout = module.layouts.target_layout_applications[0].clone();
    layout.record = parent.id;
    layout.id = terminal_psi::LayoutApplicationId(2);
    *storage = StructuralRecordStorage::TargetLayout(layout.id);
    let placements = &mut layout.realizations[0].fields;
    fields[0].field_type = StructuralFieldType::Structural(identity(3));
    placements[0].storage = AuthoredFieldStorage::Direct { byte_offset: 0 };
    for value in 2..=65 {
        let mut field = fields[0].clone();
        field.id = StructuralFieldId::new(value).unwrap();
        field.field_type = StructuralFieldType::Structural(identity(2));
        placements.push(TargetLayoutFieldStorage {
            field: field.id,
            storage: AuthoredFieldStorage::Scalar {
                byte_offset: value - 1,
                stored_scalar: Some(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            },
        });
        fields.push(field);
    }
    module.types.structural_types.push(parent);
    module.layouts.target_layout_applications.push(layout);
    let dependencies = |module: &TerminalModule| {
        foreign_storage_extent_dependencies(module, [identity(4)], "macos_arm64").unwrap()
    };
    assert!(dependencies(&module).is_empty());
    module.layouts.target_layout_applications[1].realizations[0].fields[64].storage =
        AuthoredFieldStorage::Direct { byte_offset: 64 };
    assert_eq!(
        dependencies(&module),
        [ScalarApplicationId::new(1).unwrap()]
    );
}

fn callback_module() -> TerminalModule {
    use terminal_psi::{NativeLayoutRealization, native_layouts::PrivateCallbackSlotSelection};
    let mut module = array_module();
    let absent = TerminalIdentityIndex::ABSENT;
    let mut callback = NativeLayoutRealization::default();
    let encoding = b"record-callback";
    let (application_report_fingerprint, application_commitment) =
        application_identity::conformance_identity::source_identity_commitments(encoding);
    callback.report.private_callback_demands.push(
        layout_plans::PrivateCallbackLayoutDemandReport {
            slot_identity: "test::Callback".into(),
            layout_subject_identity: "test::Record".into(),
            callback_requirement_identity: "test::Callback::call".into(),
            placements: vec![layout_plans::LayoutPlacementReport::At { offset: 0 }],
            slot_application: PrivateCallbackSlotSelection {
                declaration_identity: "test::Callback".into(),
                trait_identity: "core::layout::PrivateCallbackSlot".into(),
                semantic_identity: "test::Record".into(),
                layout_identity: "test::Layout".into(),
                requirement_identity: "test::Callback::call".into(),
                application_report_fingerprint,
                application_commitment,
                application_encoding: encoding.as_slice().into(),
            },
        },
    );
    module.layouts.native_layouts.insert(
        identity(3),
        absent,
        TerminalIdentityIndex(1),
        absent,
        [],
        [callback],
    );
    module.types.structural_types.push(declaration(
        3,
        StructuralTypeShape::Record {
            fields: Vec::new(),
            storage: StructuralRecordStorage::Packed,
        },
    ));
    module
}

#[test]
fn calling_extents_preserve_shared_callback_answers_across_parameters() {
    use terminal_psi::{
        CallingAbiDeclaration, CallingAbiParameter, CallingAbiStorage, CallingSignatureTelescope,
    };
    let mut module = callback_module();
    let absent = TerminalIdentityIndex::ABSENT;
    let signature = CallingSignatureId::new(1).unwrap();
    let target = "linux_x86_64";
    // Only record 5 reaches both an array and a private callback.
    for value in [4, 5, 6] {
        module
            .layouts
            .native_layouts
            .insert(identity(value), absent, absent, absent, [], []);
        let field = |index, child| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(index).unwrap(),
            identity: absent,
            inline_carrier: None,
            relevance: terminal_psi::BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(identity(child)),
            storage: None,
        };
        let fields = match value {
            4 => vec![field(1, 3)],
            5 => vec![field(1, 4), field(2, 2)],
            _ => vec![field(1, 2)],
        };
        module.types.structural_types.push(declaration(
            value,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        ));
    }
    let mut parameters = vec![
        CallingAbiParameter {
            structural_type: identity(2),
            access: StructuralAccess::SharedBorrow,
            callback_backing: Some(identity(6)),
        };
        65
    ];
    parameters[0].callback_backing = Some(identity(4));
    parameters[63].callback_backing = Some(identity(4));
    parameters[64].callback_backing = Some(identity(5));
    module
        .interfaces
        .calling_abi_signatures
        .push(CallingAbiDeclaration {
            id: signature,
            requirement_identity: absent,
            declaring_application: absent,
            operands: Vec::new(),
            formals: Vec::new(),
            default_eligible: false,
            physical_owner: Ok(semantic_vocabulary::CallingDeclarationOwner::BoundaryTrait),
            storage: Ok(CallingAbiStorage {
                parameters,
                result: None,
                telescope: CallingSignatureTelescope {
                    parameters: Vec::new(),
                    binders: Vec::new(),
                    direct_callbacks: Vec::new(),
                },
            }),
        });
    assert_eq!(
        calling_abi_extent_dependencies(&module, signature, target).unwrap(),
        [ScalarApplicationId::new(1).unwrap()]
    );
    let storage = module.interfaces.calling_abi_signatures[0]
        .storage
        .as_mut()
        .unwrap();
    storage.parameters[64].callback_backing = Some(identity(6));
    assert!(
        calling_abi_extent_dependencies(&module, signature, target)
            .unwrap()
            .is_empty()
    );
    let storage = module.interfaces.calling_abi_signatures[0]
        .storage
        .as_mut()
        .unwrap();
    storage.parameters[0].access = StructuralAccess::Owned;
    assert_eq!(
        calling_abi_extent_dependencies(&module, signature, target).unwrap(),
        [ScalarApplicationId::new(1).unwrap()]
    );
    let storage = module.interfaces.calling_abi_signatures[0]
        .storage
        .as_mut()
        .unwrap();
    storage.result = Some(identity(999));
    storage.parameters[64].callback_backing = Some(identity(998));
    assert_eq!(
        calling_abi_extent_dependencies(&module, signature, target).unwrap_err(),
        "callback backing root has no retained storage declaration"
    );
}

#[test]
fn callback_storage_distinguishes_deep_paths_from_back_edges() {
    let mut module = callback_module();
    let absent = TerminalIdentityIndex::ABSENT;
    let target = "linux_x86_64";
    for value in 4..=133 {
        let child = if value == 133 { 1 } else { value + 1 };
        module
            .layouts
            .native_layouts
            .insert(identity(value), absent, absent, absent, [], []);
        module.types.structural_types.push(declaration(
            value,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: absent,
                    inline_carrier: None,
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(identity(child)),
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        ));
    }
    let root = identity(4);
    assert!(!callback_storage_has_slots(&module, target, root).unwrap());
    for (child, expected) in [
        (
            root,
            "canonical callback storage has a recursive inline record path",
        ),
        (
            identity(134),
            "callback inline field has no retained storage declaration",
        ),
    ] {
        let StructuralTypeShape::Record { fields, .. } =
            &mut module.types.structural_types.last_mut().unwrap().shape
        else {
            unreachable!()
        };
        fields[0].field_type = StructuralFieldType::Structural(child);
        assert_eq!(
            callback_storage_has_slots(&module, target, root).unwrap_err(),
            expected
        );
    }

    let StructuralTypeShape::Record { fields, .. } =
        &mut module.types.structural_types.last_mut().unwrap().shape
    else {
        unreachable!()
    };
    fields[0].field_type = StructuralFieldType::Structural(identity(3));
    assert!(callback_storage_has_slots(&module, target, root).unwrap());
}

#[test]
fn wide_boundary_records_visit_every_child_in_field_order() {
    let mut module = callback_module();
    let absent = TerminalIdentityIndex::ABSENT;
    let target = "linux_x86_64";
    let root = identity(4000);
    module
        .layouts
        .native_layouts
        .insert(root, absent, absent, absent, [], []);
    for width in [128, 256] {
        for position in [0, width - 1] {
            let mut fields: Vec<_> = (0..width)
                .map(|index| StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralFieldId::new(index as u64 + 1).unwrap(),
                    identity: TerminalIdentityIndex::ABSENT,
                    inline_carrier: None,
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(identity(1)),
                    storage: None,
                })
                .collect();
            fields[position].field_type = StructuralFieldType::Structural(identity(2));
            module.types.structural_types.push(declaration(
                root.get(),
                StructuralTypeShape::Record {
                    fields,
                    storage: StructuralRecordStorage::Packed,
                },
            ));
            assert_eq!(
                foreign_storage_extent_dependencies(&module, [root], target).unwrap(),
                [ScalarApplicationId::new(1).unwrap()]
            );
            assert!(!callback_storage_has_slots(&module, target, root).unwrap());

            for child in [identity(3), root, identity(9999)] {
                let StructuralTypeShape::Record { fields, .. } =
                    &mut module.types.structural_types.last_mut().unwrap().shape
                else {
                    unreachable!()
                };
                fields[position].field_type = StructuralFieldType::Structural(child);
                let result = callback_storage_has_slots(&module, target, root);
                if child == identity(3) {
                    assert!(result.unwrap());
                } else {
                    assert!(result.is_err());
                    assert!(foreign_storage_extent_dependencies(&module, [root], target).is_err());
                }
            }
            module.types.structural_types.pop();
        }
    }
}

#[test]
fn target_sum_extent_dependencies_walk_common_and_case_fields_and_fail_closed() {
    use semantic_vocabulary::{
        AuthoredBitFragment, AuthoredBitFragments, IntegerSign, IntegerType, StructuralCaseId,
    };
    use terminal_psi::{StructuralCaseDeclaration, StructuralSumStorage, TargetTaggedLayout};

    let mut module = array_module();
    let second_extent = ScalarApplicationId::new(2).unwrap();
    module.types.structural_types.push(declaration(
        3,
        StructuralTypeShape::FixedArray {
            element: identity(1),
            length: ArrayExtent::Application(second_extent),
        },
    ));
    let common_field = StructuralFieldId::new(10).unwrap();
    let case_field = StructuralFieldId::new(11).unwrap();
    let sum_id = identity(4);
    let application = terminal_psi::LayoutApplicationId(9);
    let make_field = |id, child| StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: TerminalIdentityIndex::ABSENT,
        inline_carrier: None,
        relevance: terminal_psi::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(child),
        storage: None,
    };
    let common = vec![make_field(common_field, identity(2))];
    let cases = vec![
        StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(1).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            fields: Vec::new(),
        },
        StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(2).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            fields: vec![make_field(case_field, identity(3))],
        },
    ];
    module.types.structural_types.push(declaration(
        4,
        StructuralTypeShape::TargetSum {
            fields: common.clone(),
            cases: cases.clone(),
            storage: StructuralSumStorage::Target(application),
        },
    ));
    module
        .layouts
        .target_layout_applications
        .push(TargetLayoutApplication {
            id: application,
            record: sum_id,
            schema: sum_id,
            policy_identity: TerminalIdentityIndex::ABSENT,
            plan_identity: TerminalIdentityIndex::ABSENT,
            target_inputs: Vec::new(),
            realizations: vec![TargetLayoutRealization {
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
                    byte_size: 16,
                    byte_alignment: 8,
                },
                fields: vec![
                    TargetLayoutFieldStorage {
                        field: common_field,
                        storage: AuthoredFieldStorage::Direct { byte_offset: 1 },
                    },
                    TargetLayoutFieldStorage {
                        field: case_field,
                        storage: AuthoredFieldStorage::Direct { byte_offset: 8 },
                    },
                ],
                tagged: Some(TargetTaggedLayout {
                    tag_byte_offset: 0,
                    tag_byte_size: 1,
                    cases: Vec::new(),
                }),
                overlay_members: Vec::new(),
            }],
        });

    // Positive: collects extents from both common fields and case payloads.
    assert_eq!(
        foreign_storage_extent_dependencies(&module, [sum_id], "linux_x86_64").unwrap(),
        [ScalarApplicationId::new(1).unwrap(), second_extent]
    );

    // Positive: target stored-scalar override skips following that child's extent.
    module.layouts.target_layout_applications[0].realizations[0].fields[1].storage =
        AuthoredFieldStorage::Scalar {
            byte_offset: 8,
            stored_scalar: Some(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )),
        };
    assert_eq!(
        foreign_storage_extent_dependencies(&module, [sum_id], "linux_x86_64").unwrap(),
        [ScalarApplicationId::new(1).unwrap()]
    );
    module.layouts.target_layout_applications[0].realizations[0].fields[1].storage =
        AuthoredFieldStorage::Direct { byte_offset: 8 };

    // Negative: missing target realization rejects.
    assert!(
        foreign_storage_extent_dependencies(&module, [sum_id], "windows_x86_64")
            .unwrap_err()
            .contains("no layout for its selected target")
    );

    // Negative: Fragmented payload field rejects.
    module.layouts.target_layout_applications[0].realizations[0].fields[1].storage =
        AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new([AuthoredBitFragment {
            container_byte_offset: 8,
            container_width_bits: 8,
            destination_lsb: 0,
            source_lsb: 0,
            width: 8,
        }]));
    assert!(
        foreign_storage_extent_dependencies(&module, [sum_id], "linux_x86_64")
            .unwrap_err()
            .contains("fragmented")
    );
    module.layouts.target_layout_applications[0].realizations[0].fields[1].storage =
        AuthoredFieldStorage::Direct { byte_offset: 8 };

    // Negative: recursive by-value TargetSum payload rejects.
    let StructuralTypeShape::TargetSum {
        cases: sum_cases, ..
    } = &mut module.types.structural_types[3].shape
    else {
        unreachable!()
    };
    sum_cases[1].fields[0].field_type = StructuralFieldType::Structural(sum_id);
    assert!(
        foreign_storage_extent_dependencies(&module, [sum_id], "linux_x86_64")
            .unwrap_err()
            .contains("recursive by-value")
    );

    // Negative: bare unlaid-out Sum and Mixed with payloads still reject.
    module.types.structural_types.push(declaration(
        5,
        StructuralTypeShape::Sum {
            cases: cases.clone(),
        },
    ));
    module.types.structural_types.push(declaration(
        6,
        StructuralTypeShape::Mixed {
            fields: common,
            cases,
        },
    ));
    for bare in [identity(5), identity(6)] {
        assert!(
            foreign_storage_extent_dependencies(&module, [bare], "linux_x86_64")
                .unwrap_err()
                .contains("case data is not yet classifiable")
        );
    }
}
